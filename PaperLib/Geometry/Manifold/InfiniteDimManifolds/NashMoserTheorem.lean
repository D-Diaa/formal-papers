/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.InfiniteDimManifolds.TameFrechetSpaces
public import PaperLib.Analysis.Calculus.BastianiCalculus
public import PaperLib.Geometry.Lie.FrechetManifold

import PaperLib.Geometry.Manifold.InfiniteDimManifolds.NashMoserEstimates
import PaperLib.Geometry.Manifold.InfiniteDimManifolds.NashMoserIteration
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Tame Smooth Calculus, Tame Manifolds, and the Nash–Moser Inverse Function Theorem

Universe-polymorphic calculus of Michal–Bastiani tame smooth maps, tame Fréchet manifolds and
submanifolds, a complete proof under standard Lean axioms of Hamilton's Nash–Moser inverse function
theorem, and standard-axiom witnesses and sharpness counterexamples.

## Main declarations

- `TameFrechet.IsTameSmoothOn.contDiffOn`, `TameFrechet.IsTameSmoothOn.comp`,
  `TameFrechet.isTameSmoothOn_of_open_cover`: calculus and locality of tame smooth maps.
- `TameFrechet.tameSmoothPregroupoid`, `TameFrechet.tameSmoothGroupoid`,
  `TameFrechet.IsTameFrechetManifold`, `TameFrechet.IsTameSmooth`,
  `TameFrechet.IsTameSubmanifold`: tame Fréchet manifolds, morphisms, and submanifolds.
- `TameFrechet.hamilton_nashMoser_inverse_function`,
  `TameFrechet.hamilton_nashMoser_open_range`,
  `TameFrechet.hamilton_nashMoser_exists_local_inverse`: Hamilton's Nash–Moser inverse function
  theorem and local inverse corollaries, proved under standard Lean axioms.
- `TameFrechet.sigmaSpace_real_tame_witness`, `TameFrechet.doubleIndexShift`,
  `TameFrechet.not_isTameLinearMap_doubleIndex_sigmaSpace`,
  `TameFrechet.not_isTameMapOn_doubleIndex_sigmaSpace`,
  `TameFrechet.hamilton_nashMoser_base_case_sigmaSpace`,
  `TameFrechet.not_local_inverse_sq_real`: standard-axiom positive and negative witnesses.

## References

- R. S. Hamilton, *The Inverse Function Theorem of Nash and Moser*, Bull. Amer. Math. Soc. (N.S.)
  **7** (1982), no. 1, 65–222, Part III, Theorem 1.1.1, p. 172,
  DOI `10.1090/S0273-0979-1982-15004-2`.
-/

public section

open Filter Set Topology OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Topology

namespace TameFrechet

universe u₀ u v w

/-! ### Calculus of tame smooth maps -/

section TameSmoothProperties

private lemma tame_est_mono {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] {C : ℝ} (hC : 0 ≤ C) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (n : ℕ) (x : E) :
    C * (1 + grade (n + r₁) x) ≤ C * (1 + grade (n + r₂) x) :=
  mul_le_mul_of_nonneg_left (add_le_add_right (grade_mono (Nat.add_le_add_left hr n) x) 1) hC

private lemma tame_est_comp {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (_ : 0 ≤ C₂) (m : ℕ) (x : E) :
    C₁ * (1 + C₂ * (1 + grade m x)) ≤ C₁ * (1 + C₂) * (1 + grade m x) := by
  have h0 : 0 ≤ grade m x := grade_nonneg m x
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hC₁

private theorem isTameSmoothNatOn_isTameMapOn :
    ∀ {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
      {m : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      {P : E → F} {U : Set E}, IsTameSmoothNatOn m P U → IsTameMapOn P U
  | _, _, _, _, _, 0, _, _, _, _, _, _, _, hP => isTameSmoothNatOn_zero.mp hP
  | _, _, _, _, _, _ + 1, _, _, _, _, _, _, _, hP => (isTameSmoothNatOn_succ.mp hP).1

private theorem isTameSmoothNatOn_of_succ {F : Type v} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      {P : E → F} {U : Set E}, IsTameSmoothNatOn (m + 1) P U → IsTameSmoothNatOn m P U := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ hP
    exact isTameSmoothNatOn_zero.mpr (isTameSmoothNatOn_succ.mp hP).1
  | succ _ ih =>
    intro _ _ _ _ _ _ _ hP
    obtain ⟨hmap, dP, hdP, hd⟩ := isTameSmoothNatOn_succ.mp hP
    exact isTameSmoothNatOn_succ.mpr ⟨hmap, dP, hdP, ih hd⟩

private theorem isTameMapOn_continuousOn {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P : E → F} {U : Set E} (hP : IsTameMapOn P U) :
    ContinuousOn P U :=
  (isTameMapOn_iff.mp hP).1

private theorem isTameMapOn_exists_estimate {E : Type u} {F : Type v} [AddCommGroup E]
    [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] {P : E → F} {U : Set E} (hP : IsTameMapOn P U)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ x₀ ∈ V ∧ ∃ r b : ℕ, IsTameEstimateOn r b P V :=
  (isTameMapOn_iff.mp hP).2 x₀ hx₀

private theorem isTameSmoothNatOn_contDiffOnNat {F : Type v} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      {P : E → F} {U : Set E}, IsTameSmoothNatOn m P U → BastianiDiff.ContDiffOnNat m P U := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ hP
    exact BastianiDiff.contDiffOnNat_zero.mpr
      (isTameMapOn_continuousOn (isTameSmoothNatOn_zero.mp hP))
  | succ _ ih =>
    intro _ _ _ _ _ _ _ hP
    obtain ⟨hmap, dP, hdP, hd⟩ := isTameSmoothNatOn_succ.mp hP
    exact BastianiDiff.contDiffOnNat_succ.mpr
      ⟨isTameMapOn_continuousOn hmap, dP, hdP, ih hd⟩

/-- Every `IsTameSmoothOn P U` map is Michal–Bastiani $C^\infty$ (`BastianiDiff.ContDiffOn ⊤`). -/
theorem IsTameSmoothOn.contDiffOn {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P : E → F} {U : Set E} (hP : IsTameSmoothOn P U) :
    BastianiDiff.ContDiffOn ⊤ P U :=
  BastianiDiff.contDiffOn_top_iff.mpr fun m ↦
    isTameSmoothNatOn_contDiffOnNat (isTameSmoothOn_iff.mp hP m)

/-- Every `IsTameSmoothOn P U` map is a tame map (`IsTameMapOn P U`). -/
theorem IsTameSmoothOn.isTameMapOn {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P : E → F} {U : Set E} (hP : IsTameSmoothOn P U) :
    IsTameMapOn P U :=
  isTameSmoothNatOn_zero.mp (isTameSmoothOn_iff.mp hP 0)

/-- Every `IsTameSmoothOn P U` map is continuous on `U`. -/
theorem IsTameSmoothOn.continuousOn {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P : E → F} {U : Set E} (hP : IsTameSmoothOn P U) :
    ContinuousOn P U :=
  isTameMapOn_continuousOn hP.isTameMapOn

/-- Any domain `U` carrying `IsTameSmoothOn P U` is open. -/
theorem IsTameSmoothOn.isOpen {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P : E → F} {U : Set E} (hP : IsTameSmoothOn P U) :
    IsOpen U :=
  hP.isTameMapOn.isOpen

private theorem isTameSmoothNatOn_mono {F : Type v} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      {P : E → F} (U V : Set E),
      IsTameSmoothNatOn m P U → IsOpen V → V ⊆ U → IsTameSmoothNatOn m P V := by
  have hmapMono : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
      [GradedFrechetSpace E] {P : E → F} (U V : Set E),
      IsTameMapOn P U → IsOpen V → V ⊆ U → IsTameMapOn P V := fun _ V hP hVo hVU ↦
    isTameMapOn_iff.mpr ⟨(isTameMapOn_continuousOn hP).mono hVU, fun x₀ hx₀ ↦
      let ⟨W, _, hWo, hxW, r, b, hEst⟩ := isTameMapOn_exists_estimate hP (hVU hx₀)
      ⟨W ∩ V, inter_subset_right, hWo.inter hVo, ⟨hxW, hx₀⟩, r, b, hEst.mono inter_subset_left⟩⟩
  induction m with
  | zero =>
    intro _ _ _ _ _ _ U V hP hVo hVU
    exact isTameSmoothNatOn_zero.mpr (hmapMono U V (isTameSmoothNatOn_zero.mp hP) hVo hVU)
  | succ _ ih =>
    intro _ _ _ _ _ _ U V hP hVo hVU
    obtain ⟨hmap, dP, hdP, hd⟩ := isTameSmoothNatOn_succ.mp hP
    exact isTameSmoothNatOn_succ.mpr ⟨hmapMono U V hmap hVo hVU, dP, fun x hx ↦ hdP x (hVU hx),
      ih (U ×ˢ Set.univ) (V ×ˢ Set.univ) hd (hVo.prod isOpen_univ) (prod_mono hVU Subset.rfl)⟩

/-- Restriction of `IsTameSmoothOn` to an open subset `V ⊆ U`. -/
theorem IsTameSmoothOn.mono {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P : E → F} {U V : Set E}
    (hP : IsTameSmoothOn P U) (hVo : IsOpen V) (hVU : V ⊆ U) : IsTameSmoothOn P V :=
  isTameSmoothOn_iff.mpr fun m ↦ isTameSmoothNatOn_mono U V (isTameSmoothOn_iff.mp hP m) hVo hVU

private theorem isTameSmoothNatOn_congr {F : Type v} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      {P Q : E → F} {U : Set E},
      IsTameSmoothNatOn m P U → (∀ x ∈ U, Q x = P x) → IsTameSmoothNatOn m Q U := by
  have hmapCongr : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
      [GradedFrechetSpace E] {P Q : E → F} {U : Set E},
      IsTameMapOn P U → (∀ x ∈ U, Q x = P x) → IsTameMapOn Q U := fun hP hPQ ↦
    isTameMapOn_iff.mpr ⟨(isTameMapOn_continuousOn hP).congr hPQ, fun x₀ hx₀ ↦
      let ⟨V, hVU, hVo, hxV, r, b, hEst⟩ := isTameMapOn_exists_estimate hP hx₀
      ⟨V, hVU, hVo, hxV, r, b, isTameEstimateOn_iff.mpr fun n hn ↦
        let ⟨C, hC, hb⟩ := isTameEstimateOn_iff.mp hEst n hn
        ⟨C, hC, fun x hx ↦ by rw [hPQ x (hVU hx)]; exact hb x hx⟩⟩⟩
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _ hP hPQ
    exact isTameSmoothNatOn_zero.mpr (hmapCongr (isTameSmoothNatOn_zero.mp hP) hPQ)
  | succ _ _ =>
    intro E _ _ _ _ _ _ U hP hPQ
    obtain ⟨hmap, dP, hdP, hd⟩ := isTameSmoothNatOn_succ.mp hP
    have _ : IsUniformAddGroup E := IsFrechetSpace.isUniformAddGroup ℝ (E := E)
    have _ := (withSeminorms_grade (E := E)).continuousSMul
    have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
    have _ := (withSeminorms_grade (E := F)).continuousSMul
    refine isTameSmoothNatOn_succ.mpr
      ⟨hmapCongr hmap hPQ, dP, fun x hx ↦ (hdP x hx).congr_of_eventuallyEq ?_, hd⟩
    filter_upwards [hmap.isOpen.mem_nhds hx] with y hy using hPQ y hy

/-- Pointwise congruence for `IsTameSmoothOn`. -/
theorem IsTameSmoothOn.congr {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P Q : E → F} {U : Set E}
    (hP : IsTameSmoothOn P U) (hPQ : ∀ x ∈ U, Q x = P x) : IsTameSmoothOn Q U :=
  isTameSmoothOn_iff.mpr fun m ↦ isTameSmoothNatOn_congr (isTameSmoothOn_iff.mp hP m) hPQ

private theorem isTameSmoothNatOn_const {F : Type v} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] (m : ℕ) (c : F) :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      (U : Set E), IsOpen U → IsTameSmoothNatOn m (fun _ : E ↦ c) U := by
  have hmapConst : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
      [GradedFrechetSpace E] (U : Set E), IsOpen U → ∀ d : F, IsTameMapOn (fun _ : E ↦ d) U :=
    fun U hU d ↦ isTameMapOn_iff.mpr ⟨continuousOn_const, fun x₀ hx₀ ↦
      ⟨U, Subset.rfl, hU, hx₀, 0, 0, isTameEstimateOn_iff.mpr fun n _ ↦
        ⟨grade n d, grade_nonneg n d, fun x _ ↦
          le_mul_of_one_le_right (grade_nonneg n d) (by linarith [grade_nonneg (n + 0) x])⟩⟩⟩
  induction m generalizing c with
  | zero => intro _ _ _ _ _ U hU; exact isTameSmoothNatOn_zero.mpr (hmapConst U hU c)
  | succ _ ih =>
    intro E _ _ _ _ U hU
    have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
    have _ := (withSeminorms_grade (E := F)).continuousSMul
    exact isTameSmoothNatOn_succ.mpr ⟨hmapConst U hU c, fun _ ↦ 0, fun x _ ↦ .const c x,
      by simpa using ih (0 : F) (U ×ˢ Set.univ) (hU.prod isOpen_univ)⟩

/-- Constant maps are tame smooth on any open set `U`. -/
theorem isTameSmoothOn_const {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {U : Set E} (hU : IsOpen U) (c : F) :
    IsTameSmoothOn (fun _ : E ↦ c) U :=
  isTameSmoothOn_iff.mpr fun m ↦ isTameSmoothNatOn_const m c U hU

private theorem isTameSmoothNatOn_of_isTameLinearMap {F : Type v} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] (m : ℕ) :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      (U : Set E), IsOpen U → ∀ {L : E →ₗ[ℝ] F}, IsTameLinearMap L → IsTameSmoothNatOn m L U := by
  have hmapLin : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
      [GradedFrechetSpace E] (U : Set E), IsOpen U → ∀ {L : E →ₗ[ℝ] F},
      IsTameLinearMap L → IsTameMapOn L U := by
    intro _ _ _ _ _ U hU L hL
    refine isTameMapOn_iff.mpr ⟨hL.continuous.continuousOn, fun x₀ hx₀ ↦ ?_⟩
    rcases isTameLinearMap_iff.mp hL with ⟨r, b, hL⟩
    exact ⟨U, Subset.rfl, hU, hx₀, r, b, isTameEstimateOn_iff.mpr fun n hn ↦
      let ⟨C, hC, hb⟩ := isTameLinearMapOf_iff.mp hL n hn
      ⟨C, hC, fun x _ ↦ (hb x).trans (mul_le_mul_of_nonneg_left (by linarith) hC)⟩⟩
  induction m with
  | zero => intro _ _ _ _ _ U hU _ hL; exact isTameSmoothNatOn_zero.mpr (hmapLin U hU hL)
  | succ _ ih =>
    intro E _ _ _ _ U hU L hL
    have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
    have _ := (withSeminorms_grade (E := F)).continuousSMul
    exact isTameSmoothNatOn_succ.mpr ⟨hmapLin U hU hL, fun _ ↦ hL.toCLM, fun x _ ↦ .clm hL.toCLM x,
      ih (U ×ˢ Set.univ) (hU.prod isOpen_univ) (hL.comp isTameLinearMap_snd)⟩

/-- Every tame linear map `L : E →ₗ[ℝ] F` is tame smooth on any open set `U`. -/
theorem isTameSmoothOn_of_isTameLinearMap {E : Type u} {F : Type v} [AddCommGroup E]
    [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] {U : Set E} (hU : IsOpen U)
    {L : E →ₗ[ℝ] F} (hL : IsTameLinearMap L) : IsTameSmoothOn L U :=
  isTameSmoothOn_iff.mpr fun m ↦ isTameSmoothNatOn_of_isTameLinearMap m U hU hL

private theorem isTameMapOn_add {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P Q : E → F} {U : Set E}
    (hP : IsTameMapOn P U) (hQ : IsTameMapOn Q U) :
    IsTameMapOn (fun x ↦ P x + Q x) U := by
  have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
  refine isTameMapOn_iff.mpr
    ⟨(isTameMapOn_continuousOn hP).add (isTameMapOn_continuousOn hQ), fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V₁, hV₁U, hV₁o, hxV₁, r₁, b₁, hE₁⟩ := isTameMapOn_exists_estimate hP hx₀
  obtain ⟨V₂, _, hV₂o, hxV₂, r₂, b₂, hE₂⟩ := isTameMapOn_exists_estimate hQ hx₀
  refine ⟨V₁ ∩ V₂, inter_subset_left.trans hV₁U, hV₁o.inter hV₂o, ⟨hxV₁, hxV₂⟩,
    max r₁ r₂, max b₁ b₂, isTameEstimateOn_iff.mpr fun n hn ↦ ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := isTameEstimateOn_iff.mp hE₁ n ((le_max_left b₁ b₂).trans hn)
  obtain ⟨C₂, hC₂, hb₂⟩ := isTameEstimateOn_iff.mp hE₂ n ((le_max_right b₁ b₂).trans hn)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ⟨hx₁, hx₂⟩ ↦ ?_⟩
  calc grade n (P x + Q x) ≤ grade n (P x) + grade n (Q x) := grade_add_le n (P x) (Q x)
    _ ≤ C₁ * (1 + grade (n + r₁) x) + C₂ * (1 + grade (n + r₂) x) :=
      add_le_add (hb₁ x hx₁) (hb₂ x hx₂)
    _ ≤ C₁ * (1 + grade (n + max r₁ r₂) x) + C₂ * (1 + grade (n + max r₁ r₂) x) :=
      add_le_add (tame_est_mono hC₁ (le_max_left r₁ r₂) n x)
        (tame_est_mono hC₂ (le_max_right r₁ r₂) n x)
    _ = (C₁ + C₂) * (1 + grade (n + max r₁ r₂) x) := (add_mul _ _ _).symm

private theorem isTameSmoothNatOn_add {F : Type v} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      {P Q : E → F} {U : Set E},
      IsTameSmoothNatOn m P U → IsTameSmoothNatOn m Q U →
        IsTameSmoothNatOn m (fun x ↦ P x + Q x) U := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _ hP hQ
    exact isTameSmoothNatOn_zero.mpr
      (isTameMapOn_add (isTameSmoothNatOn_zero.mp hP) (isTameSmoothNatOn_zero.mp hQ))
  | succ _ ih =>
    intro E _ _ _ _ P Q U hP hQ
    obtain ⟨hPmap, dP, hdP, hPd⟩ := isTameSmoothNatOn_succ.mp hP
    obtain ⟨hQmap, dQ, hdQ, hQd⟩ := isTameSmoothNatOn_succ.mp hQ
    have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
    have _ := (withSeminorms_grade (E := F)).continuousSMul
    exact isTameSmoothNatOn_succ.mpr ⟨isTameMapOn_add hPmap hQmap, fun x ↦ dP x + dQ x,
      fun x hx ↦ (hdP x hx).add (hdQ x hx), ih hPd hQd⟩

/-- Sum of two tame smooth maps on `U` is tame smooth on `U`. -/
theorem IsTameSmoothOn.add {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P Q : E → F} {U : Set E}
    (hP : IsTameSmoothOn P U) (hQ : IsTameSmoothOn Q U) :
    IsTameSmoothOn (fun x ↦ P x + Q x) U :=
  isTameSmoothOn_iff.mpr fun m ↦
    isTameSmoothNatOn_add (isTameSmoothOn_iff.mp hP m) (isTameSmoothOn_iff.mp hQ m)

private theorem isTameSmoothNatOn_smul_const {F : Type v} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] (c : ℝ) {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      {P : E → F} {U : Set E},
      IsTameSmoothNatOn m P U → IsTameSmoothNatOn m (fun x ↦ c • P x) U := by
  have hmapSmul : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
      [GradedFrechetSpace E] {P : E → F} {U : Set E},
      IsTameMapOn P U → IsTameMapOn (fun x ↦ c • P x) U := by
    intro _ _ _ _ _ P U hP
    have _ := (withSeminorms_grade (E := F)).continuousSMul
    refine isTameMapOn_iff.mpr
      ⟨continuousOn_const.smul (isTameMapOn_continuousOn hP), fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨V, hVU, hVo, hxV, r, b, hEst⟩ := isTameMapOn_exists_estimate hP hx₀
    refine ⟨V, hVU, hVo, hxV, r, b, isTameEstimateOn_iff.mpr fun n hn ↦ ?_⟩
    obtain ⟨C, hC, hb⟩ := isTameEstimateOn_iff.mp hEst n hn
    exact ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x hx ↦ by
      rw [grade_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg c)⟩
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ hP
    exact isTameSmoothNatOn_zero.mpr (hmapSmul (isTameSmoothNatOn_zero.mp hP))
  | succ _ ih =>
    intro E _ _ _ _ P U hP
    obtain ⟨hmap, dP, hdP, hd⟩ := isTameSmoothNatOn_succ.mp hP
    have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
    have _ := (withSeminorms_grade (E := F)).continuousSMul
    exact isTameSmoothNatOn_succ.mpr
      ⟨hmapSmul hmap, fun x ↦ c • dP x, fun x hx ↦ (hdP x hx).const_smul c, ih hd⟩

/-- Constant scalar multiple of a tame smooth map on `U` is tame smooth on `U`. -/
theorem IsTameSmoothOn.smul_const {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] (c : ℝ) {P : E → F} {U : Set E} (hP : IsTameSmoothOn P U) :
    IsTameSmoothOn (fun x ↦ c • P x) U :=
  isTameSmoothOn_iff.mpr fun m ↦ isTameSmoothNatOn_smul_const c (isTameSmoothOn_iff.mp hP m)

/-- Negation of a tame smooth map on `U` is tame smooth on `U`. -/
theorem IsTameSmoothOn.neg {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P : E → F} {U : Set E} (hP : IsTameSmoothOn P U) :
    IsTameSmoothOn (fun x ↦ -P x) U := by simpa using hP.smul_const (-1)

/-- Difference of two tame smooth maps on `U` is tame smooth on `U`. -/
theorem IsTameSmoothOn.sub {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {P Q : E → F} {U : Set E}
    (hP : IsTameSmoothOn P U) (hQ : IsTameSmoothOn Q U) :
    IsTameSmoothOn (fun x ↦ P x - Q x) U := by simpa [sub_eq_add_neg] using hP.add hQ.neg

private theorem isTameMapOn_prodMk {E : Type u} {F : Type v} {G : Type w}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    [AddCommGroup G] [Module ℝ G] [UniformSpace G] [GradedFrechetSpace G]
    {P : E → F} {Q : E → G} {U : Set E}
    (hP : IsTameMapOn P U) (hQ : IsTameMapOn Q U) :
    IsTameMapOn (fun x ↦ (P x, Q x)) U := by
  refine isTameMapOn_iff.mpr
    ⟨(isTameMapOn_continuousOn hP).prodMk (isTameMapOn_continuousOn hQ), fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V₁, hV₁U, hV₁o, hxV₁, r₁, b₁, hE₁⟩ := isTameMapOn_exists_estimate hP hx₀
  obtain ⟨V₂, _, hV₂o, hxV₂, r₂, b₂, hE₂⟩ := isTameMapOn_exists_estimate hQ hx₀
  refine ⟨V₁ ∩ V₂, inter_subset_left.trans hV₁U, hV₁o.inter hV₂o, ⟨hxV₁, hxV₂⟩,
    max r₁ r₂, max b₁ b₂, isTameEstimateOn_iff.mpr fun n hn ↦ ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := isTameEstimateOn_iff.mp hE₁ n ((le_max_left b₁ b₂).trans hn)
  obtain ⟨C₂, hC₂, hb₂⟩ := isTameEstimateOn_iff.mp hE₂ n ((le_max_right b₁ b₂).trans hn)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ⟨hx₁, hx₂⟩ ↦ ?_⟩
  calc grade n (P x, Q x) = grade n (P x) + grade n (Q x) := rfl
    _ ≤ C₁ * (1 + grade (n + r₁) x) + C₂ * (1 + grade (n + r₂) x) :=
      add_le_add (hb₁ x hx₁) (hb₂ x hx₂)
    _ ≤ C₁ * (1 + grade (n + max r₁ r₂) x) + C₂ * (1 + grade (n + max r₁ r₂) x) :=
      add_le_add (tame_est_mono hC₁ (le_max_left r₁ r₂) n x)
        (tame_est_mono hC₂ (le_max_right r₁ r₂) n x)
    _ = (C₁ + C₂) * (1 + grade (n + max r₁ r₂) x) := (add_mul _ _ _).symm

private theorem isTameSmoothNatOn_prodMk {F : Type v} {G : Type w}
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    [AddCommGroup G] [Module ℝ G] [UniformSpace G] [GradedFrechetSpace G] {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      {P : E → F} {Q : E → G} {U : Set E},
      IsTameSmoothNatOn m P U → IsTameSmoothNatOn m Q U →
        IsTameSmoothNatOn m (fun x ↦ (P x, Q x)) U := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _ hP hQ
    exact isTameSmoothNatOn_zero.mpr
      (isTameMapOn_prodMk (isTameSmoothNatOn_zero.mp hP) (isTameSmoothNatOn_zero.mp hQ))
  | succ _ ih =>
    intro E _ _ _ _ P Q U hP hQ
    obtain ⟨hPmap, dP, hdP, hPd⟩ := isTameSmoothNatOn_succ.mp hP
    obtain ⟨hQmap, dQ, hdQ, hQd⟩ := isTameSmoothNatOn_succ.mp hQ
    have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
    have _ := (withSeminorms_grade (E := F)).continuousSMul
    have _ : IsUniformAddGroup G := IsFrechetSpace.isUniformAddGroup ℝ (E := G)
    have _ := (withSeminorms_grade (E := G)).continuousSMul
    exact isTameSmoothNatOn_succ.mpr ⟨isTameMapOn_prodMk hPmap hQmap, fun x ↦ (dP x).prod (dQ x),
      fun x hx ↦ (hdP x hx).prodMk (hdQ x hx),
        by simpa only [ContinuousLinearMap.prod_apply] using ih hPd hQd⟩

/-- Binary product pairing of two tame smooth maps on `U` is tame smooth on `U`. -/
theorem IsTameSmoothOn.prodMk {E : Type u} {F : Type v} {G : Type w}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    [AddCommGroup G] [Module ℝ G] [UniformSpace G] [GradedFrechetSpace G]
    {P : E → F} {Q : E → G} {U : Set E}
    (hP : IsTameSmoothOn P U) (hQ : IsTameSmoothOn Q U) :
    IsTameSmoothOn (fun x ↦ (P x, Q x)) U :=
  isTameSmoothOn_iff.mpr fun m ↦
    isTameSmoothNatOn_prodMk (isTameSmoothOn_iff.mp hP m) (isTameSmoothOn_iff.mp hQ m)

private theorem isTameMapOn_comp_tameLinearMap {E₀ : Type u₀} {E : Type u} {F : Type v}
    [AddCommGroup E₀] [Module ℝ E₀] [UniformSpace E₀] [GradedFrechetSpace E₀]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    (A : E₀ →ₗ[ℝ] E) (hA : IsTameLinearMap A) {P : E → F} {U₀ : Set E₀} {U : Set E}
    (hU₀ : IsOpen U₀) (hP : IsTameMapOn P U) (hMaps : MapsTo A U₀ U) :
    IsTameMapOn (fun x ↦ P (A x)) U₀ := by
  have hAc : Continuous A := hA.continuous
  refine isTameMapOn_iff.mpr
    ⟨(isTameMapOn_continuousOn hP).comp hAc.continuousOn hMaps, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V, _, hVo, hxV, rP, bP, hEP⟩ := isTameMapOn_exists_estimate hP (hMaps hx₀)
  rcases isTameLinearMap_iff.mp hA with ⟨rA, bA, hA⟩
  refine ⟨U₀ ∩ A ⁻¹' V, inter_subset_left, hU₀.inter (hVo.preimage hAc),
    ⟨hx₀, hxV⟩, rP + rA, max bP bA, isTameEstimateOn_iff.mpr fun n hn ↦ ?_⟩
  obtain ⟨CP, hCP, hbP⟩ := isTameEstimateOn_iff.mp hEP n ((le_max_left bP bA).trans hn)
  obtain ⟨CA, hCA, hbA⟩ :=
    isTameLinearMapOf_iff.mp hA (n + rP)
      (((le_max_right bP bA).trans hn).trans (Nat.le_add_right n rP))
  refine ⟨CP * (1 + CA), mul_nonneg hCP (by linarith), fun x ⟨_, hxAV⟩ ↦ ?_⟩
  calc grade n (P (A x)) ≤ CP * (1 + grade (n + rP) (A x)) := hbP (A x) hxAV
    _ ≤ CP * (1 + CA * grade (n + rP + rA) x) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (hbA x) 1) hCP
    _ ≤ CP * (1 + CA * (1 + grade (n + rP + rA) x)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (by linarith [grade_nonneg (n + rP + rA) x]) hCA) 1) hCP
    _ ≤ CP * (1 + CA) * (1 + grade (n + (rP + rA)) x) := by
      rw [← add_assoc]; exact tame_est_comp hCP hCA (n + rP + rA) x

private theorem isTameSmoothNatOn_comp_tameLinearMap {F : Type v} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] {m : ℕ} :
    ∀ {E₀ : Type u₀} {E : Type u} [AddCommGroup E₀] [Module ℝ E₀] [UniformSpace E₀]
      [GradedFrechetSpace E₀] [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      (A : E₀ →ₗ[ℝ] E), IsTameLinearMap A → ∀ {P : E → F} {U₀ : Set E₀} {U : Set E},
      IsOpen U₀ → IsTameSmoothNatOn m P U → MapsTo A U₀ U →
        IsTameSmoothNatOn m (fun x ↦ P (A x)) U₀ := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ A hA _ _ _ hU₀ hP hMaps
    exact isTameSmoothNatOn_zero.mpr
      (isTameMapOn_comp_tameLinearMap A hA hU₀ (isTameSmoothNatOn_zero.mp hP) hMaps)
  | succ _ ih =>
    intro E₀ E _ _ _ _ _ _ _ _ A hA P U₀ U hU₀ hP hMaps
    obtain ⟨hmap, dP, hdP, hd⟩ := isTameSmoothNatOn_succ.mp hP
    have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
    have _ := (withSeminorms_grade (E := F)).continuousSMul
    refine isTameSmoothNatOn_succ.mpr ⟨isTameMapOn_comp_tameLinearMap A hA hU₀ hmap hMaps,
      fun x ↦ (dP (A x)).comp hA.toCLM, fun x hx ↦ (hdP (A x) (hMaps hx)).comp_clm hA.toCLM, ?_⟩
    simpa [LinearMap.prodMap_apply] using
      ih (A.prodMap A) ((hA.comp isTameLinearMap_fst).prod (hA.comp isTameLinearMap_snd))
        (hU₀.prod isOpen_univ) hd (fun p hp ↦ ⟨hMaps hp.1, trivial⟩)

/-- Precomposition of a tame smooth map with a tame linear map is tame smooth. -/
theorem IsTameSmoothOn.comp_tameLinearMap {E₀ : Type u₀} {E : Type u} {F : Type v}
    [AddCommGroup E₀] [Module ℝ E₀] [UniformSpace E₀] [GradedFrechetSpace E₀]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    (A : E₀ →ₗ[ℝ] E) (hA : IsTameLinearMap A) {P : E → F} {U₀ : Set E₀} {U : Set E}
    (hU₀ : IsOpen U₀) (hP : IsTameSmoothOn P U) (hMaps : MapsTo A U₀ U) :
    IsTameSmoothOn (fun x ↦ P (A x)) U₀ :=
  isTameSmoothOn_iff.mpr fun m ↦
    isTameSmoothNatOn_comp_tameLinearMap A hA hU₀ (isTameSmoothOn_iff.mp hP m) hMaps

private theorem isTameMapOn_comp {E : Type u} {F : Type v} {G : Type w}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    [AddCommGroup G] [Module ℝ G] [UniformSpace G] [GradedFrechetSpace G]
    {Q : F → G} {P : E → F} {U : Set E} {W : Set F}
    (hQ : IsTameMapOn Q W) (hP : IsTameMapOn P U) (hMaps : MapsTo P U W) :
    IsTameMapOn (Q ∘ P) U := by
  refine isTameMapOn_iff.mpr
    ⟨(isTameMapOn_continuousOn hQ).comp (isTameMapOn_continuousOn hP) hMaps, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨W₁, _, hW₁o, hxW₁, rQ, bQ, hEQ⟩ := isTameMapOn_exists_estimate hQ (hMaps hx₀)
  obtain ⟨V₁, hV₁U, hV₁o, hxV₁, rP, bP, hEP⟩ := isTameMapOn_exists_estimate hP hx₀
  refine ⟨V₁ ∩ (U ∩ P ⁻¹' W₁), inter_subset_left.trans hV₁U,
    hV₁o.inter ((isTameMapOn_continuousOn hP).isOpen_inter_preimage hP.isOpen hW₁o),
    ⟨hxV₁, hx₀, hxW₁⟩, rQ + rP, max bQ bP, isTameEstimateOn_iff.mpr fun n hn ↦ ?_⟩
  obtain ⟨CQ, hCQ, hbQ⟩ := isTameEstimateOn_iff.mp hEQ n ((le_max_left bQ bP).trans hn)
  obtain ⟨CP, hCP, hbP⟩ :=
    isTameEstimateOn_iff.mp hEP (n + rQ)
      (((le_max_right bQ bP).trans hn).trans (Nat.le_add_right n rQ))
  refine ⟨CQ * (1 + CP), mul_nonneg hCQ (by linarith), fun x ⟨hxV₁', _, hxPW₁⟩ ↦ ?_⟩
  calc grade n ((Q ∘ P) x) ≤ CQ * (1 + grade (n + rQ) (P x)) := hbQ (P x) hxPW₁
    _ ≤ CQ * (1 + CP * (1 + grade (n + rQ + rP) x)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (hbP x hxV₁') 1) hCQ
    _ ≤ CQ * (1 + CP) * (1 + grade (n + (rQ + rP)) x) := by
      rw [← add_assoc]; exact tame_est_comp hCQ hCP (n + rQ + rP) x

private theorem isTameSmoothNatOn_comp {G : Type w} [AddCommGroup G] [Module ℝ G]
    [UniformSpace G] [GradedFrechetSpace G] {m : ℕ} :
    ∀ {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
      [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
      {Q : F → G} {P : E → F} {U : Set E} {W : Set F},
      IsTameSmoothNatOn m Q W → IsTameSmoothNatOn m P U → MapsTo P U W →
        IsTameSmoothNatOn m (Q ∘ P) U := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hP hMaps
    exact isTameSmoothNatOn_zero.mpr
      (isTameMapOn_comp (isTameSmoothNatOn_zero.mp hQ) (isTameSmoothNatOn_zero.mp hP) hMaps)
  | succ _ ih =>
    intro E F _ _ _ _ _ _ _ _ Q P U W hQ hP hMaps
    obtain ⟨hQmap, dQ, hdQ, hQd⟩ := isTameSmoothNatOn_succ.mp hQ
    obtain ⟨hPmap, dP, hdP, hPd⟩ := isTameSmoothNatOn_succ.mp hP
    have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
    have _ := (withSeminorms_grade (E := F)).continuousSMul
    have _ : IsUniformAddGroup G := IsFrechetSpace.isUniformAddGroup ℝ (E := G)
    have _ := (withSeminorms_grade (E := G)).continuousSMul
    refine isTameSmoothNatOn_succ.mpr ⟨isTameMapOn_comp hQmap hPmap hMaps,
      fun x ↦ (dQ (P x)).comp (dP x),
      fun x hx ↦ BastianiDiff.HasDirectionalDerivAt.comp
        (hQmap.isOpen.mem_nhds (hMaps hx)) (hdP x hx) hdQ
        (isTameMapOn_continuousOn (isTameSmoothNatOn_isTameMapOn hQd)), ?_⟩
    have hPfst := isTameSmoothNatOn_comp_tameLinearMap (LinearMap.fst ℝ E E) isTameLinearMap_fst
      (hPmap.isOpen.prod isOpen_univ) (isTameSmoothNatOn_of_succ hP)
      (fun p hp ↦ hp.1)
    simpa [Function.comp_def] using
      ih hQd (isTameSmoothNatOn_prodMk hPfst hPd) (fun p hp ↦ ⟨hMaps hp.1, trivial⟩)

/-- Composition of tame smooth maps on open domains is tame smooth. -/
theorem IsTameSmoothOn.comp {E : Type u} {F : Type v} {G : Type w}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    [AddCommGroup G] [Module ℝ G] [UniformSpace G] [GradedFrechetSpace G]
    {Q : F → G} {P : E → F} {U : Set E} {W : Set F}
    (hQ : IsTameSmoothOn Q W) (hP : IsTameSmoothOn P U) (hMaps : MapsTo P U W) :
    IsTameSmoothOn (Q ∘ P) U :=
  isTameSmoothOn_iff.mpr fun m ↦
    isTameSmoothNatOn_comp (isTameSmoothOn_iff.mp hQ m) (isTameSmoothOn_iff.mp hP m) hMaps

private theorem isTameMapOn_of_open_cover {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    {f : E → F} {u : Set E} (hu : IsOpen u)
    (hloc : ∀ x ∈ u, ∃ v, IsOpen v ∧ x ∈ v ∧ IsTameMapOn f (u ∩ v)) :
    IsTameMapOn f u := by
  refine isTameMapOn_iff.mpr ⟨?_, fun x₀ hx₀ ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro ⟨x, hx⟩
    obtain ⟨v, hv_open, hxv, hf_uv⟩ := hloc x hx
    exact ((isTameMapOn_continuousOn hf_uv).continuousAt
      ((hu.inter hv_open).mem_nhds ⟨hx, hxv⟩)).comp continuousAt_subtype_val
  · obtain ⟨v, _, hxv, hf_uv⟩ := hloc x₀ hx₀
    obtain ⟨W, hWuv, hWo, hxW, r, b, hEst⟩ := isTameMapOn_exists_estimate hf_uv ⟨hx₀, hxv⟩
    exact ⟨W, hWuv.trans inter_subset_left, hWo, hxW, r, b, hEst⟩

private theorem isTameSmoothNatOn_of_open_cover {F : Type v} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
      {f : E → F} {u : Set E},
      IsOpen u → (∀ x ∈ u, ∃ v, IsOpen v ∧ x ∈ v ∧ IsTameSmoothNatOn m f (u ∩ v)) →
        IsTameSmoothNatOn m f u := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ hu hloc
    exact isTameSmoothNatOn_zero.mpr (isTameMapOn_of_open_cover hu fun x hx ↦
      let ⟨v, hv, hxv, hf⟩ := hloc x hx; ⟨v, hv, hxv, isTameSmoothNatOn_zero.mp hf⟩)
  | succ m ih =>
    intro E _ _ _ _ f u hu hloc
    have hmap : IsTameMapOn f u := isTameMapOn_of_open_cover hu fun x hx ↦
      let ⟨v, hv, hxv, hf_uv⟩ := hloc x hx; ⟨v, hv, hxv, isTameSmoothNatOn_isTameMapOn hf_uv⟩
    classical
    have hex : ∀ x : E, x ∈ u →
        ∃ (v : Set E) (dfx : E → E →L[ℝ] F), IsOpen v ∧ x ∈ v ∧
          (∀ y ∈ u ∩ v, BastianiDiff.HasDirectionalDerivAt f (dfx y) y) ∧
          IsTameSmoothNatOn m (fun p : E × E ↦ dfx p.1 p.2) ((u ∩ v) ×ˢ Set.univ) := by
      intro x hx
      obtain ⟨v, hv_open, hxv, hf_uv⟩ := hloc x hx
      obtain ⟨_, dfx, hdfx, hsx⟩ := isTameSmoothNatOn_succ.mp hf_uv
      exact ⟨v, dfx, hv_open, hxv, hdfx, hsx⟩
    let df : E → E →L[ℝ] F := fun x ↦
      if hx : x ∈ u then (hex x hx).choose_spec.choose x else 0
    have hdf_at : ∀ {x : E} (hx : x ∈ u), BastianiDiff.HasDirectionalDerivAt f (df x) x := by
      intro x hx
      have hv_spec := (hex x hx).choose_spec.choose_spec
      have hdf_eq_x : df x = (hex x hx).choose_spec.choose x := by
        dsimp only [df]; rw [dite_eq_left hx]
      rw [hdf_eq_x]; exact hv_spec.2.2.1 x ⟨hx, hv_spec.2.1⟩
    have _ : IsUniformAddGroup E := IsFrechetSpace.isUniformAddGroup ℝ (E := E)
    have _ := (withSeminorms_grade (E := E)).continuousSMul
    have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
    have _ := (withSeminorms_grade (E := F)).continuousSMul
    have _ : T2Space F := IsFrechetSpace.t2Space ℝ (E := F)
    refine isTameSmoothNatOn_succ.mpr ⟨hmap, df, fun x hx ↦ hdf_at hx,
      ih (hu.prod isOpen_univ) fun p hp ↦ ?_⟩
    obtain ⟨v, dfx, hv_open, hp1v, hdfx, hsx⟩ := hex p.1 hp.1
    refine ⟨v ×ˢ Set.univ, hv_open.prod isOpen_univ, ⟨hp1v, trivial⟩, ?_⟩
    have hset : (u ×ˢ (Set.univ : Set E)) ∩ (v ×ˢ (Set.univ : Set E)) =
        (u ∩ v) ×ˢ (Set.univ : Set E) := by ext ⟨_, _⟩; simp
    rw [hset]
    exact isTameSmoothNatOn_congr hsx fun q hq ↦ by rw [(hdf_at hq.1.1).unique (hdfx q.1 hq.1)]

/-- Open-cover locality for `IsTameSmoothOn`. -/
theorem isTameSmoothOn_of_open_cover {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {f : E → F} {u : Set E} (hu : IsOpen u)
    (hloc : ∀ x ∈ u, ∃ v, IsOpen v ∧ x ∈ v ∧ IsTameSmoothOn f (u ∩ v)) :
    IsTameSmoothOn f u :=
  isTameSmoothOn_iff.mpr fun m ↦ isTameSmoothNatOn_of_open_cover hu fun x hx ↦
    let ⟨v, hv, hxv, hf⟩ := hloc x hx; ⟨v, hv, hxv, isTameSmoothOn_iff.mp hf m⟩

end TameSmoothProperties

/-! ### Tame Fréchet manifolds, tame smooth maps, and tame submanifolds -/

section TameManifolds

section TameGroupoid

/-- The `Pregroupoid` of Michal–Bastiani tame smooth maps on a graded Fréchet space `E`. -/
def tameSmoothPregroupoid (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] : Pregroupoid E where
  property f s := IsTameSmoothOn f s
  comp := fun hf hg _ _ huv ↦ hg.comp (hf.mono huv inter_subset_left) fun _ hx ↦ hx.2
  id_mem := isTameSmoothOn_of_isTameLinearMap isOpen_univ isTameLinearMap_id
  locality := fun hu hloc ↦ isTameSmoothOn_of_open_cover hu hloc
  congr := fun _ hgf hf ↦ hf.congr hgf

/-- The `StructureGroupoid` of tame smooth local diffeomorphisms on a graded Fréchet space `E`. -/
def tameSmoothGroupoid (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] : StructureGroupoid E :=
  (tameSmoothPregroupoid E).groupoid

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]

/-- Membership characterization for `tameSmoothGroupoid E`. -/
@[simp, grind =] theorem mem_tameSmoothGroupoid_iff {e : OpenPartialHomeomorph E E} :
    e ∈ tameSmoothGroupoid E ↔ IsTameSmoothOn e e.source ∧ IsTameSmoothOn e.symm e.target :=
  Iff.rfl

/-- `tameSmoothGroupoid E` is closed under restriction to open subsets. -/
instance instClosedUnderRestrictionTameSmoothGroupoid :
    ClosedUnderRestriction (tameSmoothGroupoid E) := by
  refine ⟨fun {e} he s _ ↦ ?_⟩
  rw [mem_tameSmoothGroupoid_iff] at he ⊢
  rw [OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.restr_target,
    OpenPartialHomeomorph.restr_symm_apply]
  exact ⟨he.1.mono (e.open_source.inter isOpen_interior) inter_subset_left,
    he.2.mono (e.symm.continuousOn.isOpen_inter_preimage e.open_target isOpen_interior)
      inter_subset_left⟩

end TameGroupoid

section TameManifoldDef

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]

/-- A **tame Fréchet manifold** modeled on a graded Fréchet space `E` is a `ChartedSpace E M`
whose chart transition maps belong to `tameSmoothGroupoid E`. -/
class IsTameFrechetManifold (M : Type*) [TopologicalSpace M] [ChartedSpace E M] : Prop where
  /-- All chart transition maps belong to `tameSmoothGroupoid E`. -/
  hasGroupoid : HasGroupoid M (tameSmoothGroupoid E)

attribute [instance 100] IsTameFrechetManifold.hasGroupoid

/-- Every graded Fréchet space `E` is a tame Fréchet manifold modeled on itself. -/
instance instIsTameFrechetManifoldSelf : IsTameFrechetManifold E E where
  hasGroupoid := inferInstance

/-- Every tame Fréchet manifold is in particular a Michal–Bastiani smooth Fréchet manifold. -/
theorem IsTameFrechetManifold.toIsSmoothFrechetManifold (M : Type*) [TopologicalSpace M]
    [ChartedSpace E M] [hM : IsTameFrechetManifold E M] :
    FrechetLie.IsSmoothFrechetManifold E M :=
  ⟨⟨fun he he' ↦ by
    have hmem := mem_tameSmoothGroupoid_iff.mp (hM.hasGroupoid.compatible he he')
    exact FrechetLie.mem_bastianiSmoothGroupoid_iff.mpr ⟨hmem.1.contDiffOn, hmem.2.contDiffOn⟩⟩⟩

end TameManifoldDef

section ManifoldSmoothMaps

/-- A map `f : M → N` between charted spaces modeled on graded Fréchet spaces `E` and `F` is
**tame smooth** if at every point `x : M` it is continuous at `x` and admits an open chart
neighborhood `U` around `x` on which `(chartAt F (f x)) ∘ f ∘ (chartAt E x).symm` is
`IsTameSmoothOn` on `(chartAt E x) '' U`. -/
def IsTameSmooth (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (f : M → N) : Prop :=
  ∀ x : M, ContinuousAt f x ∧
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt E x).source ∧
      MapsTo f U (chartAt F (f x)).source ∧
      IsTameSmoothOn ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm) ((chartAt E x) '' U)

/-- Definitional unfolding of `IsTameSmooth`. -/
theorem isTameSmooth_def (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] (F : Type*) [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (f : M → N) :
    IsTameSmooth E F f = (∀ x : M, ContinuousAt f x ∧
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt E x).source ∧
        MapsTo f U (chartAt F (f x)).source ∧
        IsTameSmoothOn ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm) ((chartAt E x) '' U)) :=
  propext Iff.rfl

/-- Equivalence characterization of `IsTameSmooth`. -/
@[simp, grind =] theorem isTameSmooth_iff (E : Type*) [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] (F : Type*) [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] {f : M → N} :
    IsTameSmooth E F f ↔ ∀ x : M, ContinuousAt f x ∧
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt E x).source ∧
        MapsTo f U (chartAt F (f x)).source ∧
        IsTameSmoothOn ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm) ((chartAt E x) '' U) :=
  Iff.rfl

/-- Every tame smooth map between manifolds is continuous. -/
theorem IsTameSmooth.continuous {E F M N : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} (hf : IsTameSmooth E F f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf x).1

/-- Every tame smooth map between manifolds is Michal–Bastiani smooth. -/
theorem IsTameSmooth.toIsSmooth {E F M N : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} (hf : IsTameSmooth E F f) : FrechetLie.IsSmooth E F f := by
  have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
  have _ := (withSeminorms_grade (E := F)).continuousSMul
  rw [FrechetLie.isSmooth_iff]
  intro x
  obtain ⟨hc, U, hUo, hxU, hUsrc, hUmaps, hUtame⟩ := hf x
  exact ⟨hc, U, hUo, hxU, subset_inter hUsrc hUmaps, hUtame.contDiffOn⟩

/-- On model spaces `E` and `F`, `IsTameSmooth E F f` is equivalent to `IsTameSmoothOn f Set.univ`.
-/
theorem isTameSmooth_vectorSpace_iff {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    {f : E → F} : IsTameSmooth E F f ↔ IsTameSmoothOn f Set.univ := by
  refine ⟨fun hf ↦ isTameSmoothOn_of_open_cover isOpen_univ fun x _ ↦ ?_, fun hf x ↦ ?_⟩
  · obtain ⟨_, U, hUo, hxU, _, _, hUtame⟩ := hf x
    have himg : (chartAt E x) '' U = U := by
      simp [chartAt, OpenPartialHomeomorph.refl_apply]
    rw [himg] at hUtame
    exact ⟨U, hUo, hxU, hUtame.mono (isOpen_univ.inter hUo) inter_subset_right⟩
  · refine ⟨hf.continuousOn.continuousAt Filter.univ_mem, Set.univ, isOpen_univ, trivial,
      Subset.rfl, fun _ _ ↦ trivial, ?_⟩
    simpa [chartAt, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm] using hf

end ManifoldSmoothMaps

section TameSubmanifolds

/-- A subset `S : Set M` of a charted space modeled on `E` is a **tame submanifold**
(Hamilton 1982, Part II, §2.3) if every `x ∈ S` admits a tame direct-sum splitting
`ψ : E ≃ₗ[ℝ] E₁ × E₂` into tame Fréchet spaces and a tame atlas chart `φ` around `x`
flattening `S` onto `E₁ × {0}`. -/
def IsTameSubmanifold {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (S : Set M) : Prop :=
  ∀ x ∈ S, ∃ (E₁ E₂ : Type u) (_ : AddCommGroup E₁) (_ : Module ℝ E₁) (_ : UniformSpace E₁)
    (_ : GradedFrechetSpace E₁) (_ : IsTameFrechetSpace E₁)
    (_ : AddCommGroup E₂) (_ : Module ℝ E₂) (_ : UniformSpace E₂)
    (_ : GradedFrechetSpace E₂) (_ : IsTameFrechetSpace E₂)
    (ψ : E ≃ₗ[ℝ] E₁ × E₂) (φ : OpenPartialHomeomorph M E),
    IsTameLinearMap ψ.toLinearMap ∧ IsTameLinearMap ψ.symm.toLinearMap ∧
    φ ∈ StructureGroupoid.maximalAtlas M (tameSmoothGroupoid E) ∧
    x ∈ φ.source ∧
    (∀ y ∈ φ.source, y ∈ S ↔ (ψ (φ y)).2 = 0)

/-- Definitional unfolding of `IsTameSubmanifold`. -/
theorem isTameSubmanifold_def {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (S : Set M) :
    IsTameSubmanifold (E := E) S =
      (∀ x ∈ S, ∃ (E₁ E₂ : Type u) (_ : AddCommGroup E₁) (_ : Module ℝ E₁) (_ : UniformSpace E₁)
        (_ : GradedFrechetSpace E₁) (_ : IsTameFrechetSpace E₁)
        (_ : AddCommGroup E₂) (_ : Module ℝ E₂) (_ : UniformSpace E₂)
        (_ : GradedFrechetSpace E₂) (_ : IsTameFrechetSpace E₂)
        (ψ : E ≃ₗ[ℝ] E₁ × E₂) (φ : OpenPartialHomeomorph M E),
        IsTameLinearMap ψ.toLinearMap ∧ IsTameLinearMap ψ.symm.toLinearMap ∧
        φ ∈ StructureGroupoid.maximalAtlas M (tameSmoothGroupoid E) ∧
        x ∈ φ.source ∧
        (∀ y ∈ φ.source, y ∈ S ↔ (ψ (φ y)).2 = 0)) :=
  propext Iff.rfl

/-- The whole manifold `Set.univ : Set M` is a tame submanifold of any tame Fréchet manifold. -/
theorem isTameSubmanifold_univ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] [hE : IsTameFrechetSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsTameFrechetManifold E M] :
    IsTameSubmanifold (E := E) (Set.univ : Set M) := by
  obtain ⟨B, _, _, _, _⟩ := hE.tame_retract
  let E₂ := (⊥ : Submodule ℝ B)
  have _ : CompleteSpace E₂ := (isClosed_singleton (x := (0 : B))).completeSpace_coe
  let gE₂ : GradedFrechetSpace E₂ := GradedFrechetSpace.ofBanach E₂
  have hT₂ : IsTameFrechetSpace E₂ := isTameFrechetSpace_of_banach E₂
  let ψ : E ≃ₗ[ℝ] E × E₂ :=
    { toFun := fun v ↦ (v, 0)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, z⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 z)
      map_add' := fun _ _ ↦ Prod.ext rfl (by simp)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp) }
  have hψ₁ : IsTameLinearMap ψ.toLinearMap :=
    isTameLinearMap_iff.mpr ⟨0, 0, isTameLinearMapOf_iff.mpr fun n _ ↦ ⟨1, zero_le_one, fun v ↦ by
      change grade n v + @grade E₂ _ _ _ gE₂ n (0 : E₂) ≤ 1 * grade (n + 0) v
      rw [@grade_zero E₂ _ _ _ gE₂ n]; simp⟩⟩
  have hψ₂ : IsTameLinearMap ψ.symm.toLinearMap :=
    isTameLinearMap_iff.mpr ⟨0, 0, isTameLinearMapOf_iff.mpr fun n _ ↦
      ⟨1, zero_le_one, fun ⟨v, z⟩ ↦ by
        change grade n v ≤ 1 * (grade (n + 0) v + @grade E₂ _ _ _ gE₂ n z)
        rw [one_mul, add_zero]; exact le_add_of_nonneg_right (@grade_nonneg E₂ _ _ _ gE₂ n z)⟩⟩
  intro x _
  exact ⟨E, E₂, inferInstance, inferInstance, inferInstance, inferInstance, hE,
    inferInstance, inferInstance, inferInstance, gE₂, hT₂, ψ, chartAt E x,
    hψ₁, hψ₂, StructureGroupoid.chart_mem_maximalAtlas _ x, mem_chart_source E x,
    fun y _ ↦ ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ trivial⟩⟩

/-- For any tame Fréchet spaces `E₁, E₂ : Type u`, the coordinate slice `E₁ ×ˢ ({0} : Set E₂)` is
a tame submanifold of `E₁ × E₂`. -/
theorem isTameSubmanifold_prod_zero {E₁ E₂ : Type u} [AddCommGroup E₁] [Module ℝ E₁]
    [UniformSpace E₁] [GradedFrechetSpace E₁] [IsTameFrechetSpace E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [UniformSpace E₂] [GradedFrechetSpace E₂]
    [IsTameFrechetSpace E₂] :
    IsTameSubmanifold (E := E₁ × E₂) ((Set.univ : Set E₁) ×ˢ ({0} : Set E₂)) := fun x _ ↦
  ⟨E₁, E₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearEquiv.refl ℝ (E₁ × E₂), OpenPartialHomeomorph.refl (E₁ × E₂),
    isTameLinearMap_id, isTameLinearMap_id,
    StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ (StructureGroupoid.id_mem _),
    trivial, fun y _ ↦ by simp⟩

end TameSubmanifolds

end TameManifolds

/-! ### Hamilton's Nash–Moser inverse function theorem -/

section NashMoserInverseFunction

private lemma isTameSmoothOn_local_inverse_bootstrap
    {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    {U W : Set E} (hW : IsOpen W) {Q : E → E} (hQ_map : IsTameMapOn Q W) (hMapsQ : MapsTo Q W U)
    {V : E → E → E} (hV : IsTameSmoothOn (fun p : E × E ↦ V p.1 p.2) (U ×ˢ Set.univ))
    (hdQ : ∀ y ∈ W, ∃ dQ : E →L[ℝ] E,
      (∀ h : E, dQ h = V (Q y) h) ∧ BastianiDiff.HasDirectionalDerivAt Q dQ y) :
    IsTameSmoothOn Q W := by
  classical
  let dQ : E → E →L[ℝ] E := fun y ↦ if hy : y ∈ W then Classical.choose (hdQ y hy) else 0
  have hdQ_spec : ∀ y ∈ W, (∀ h : E, dQ y h = V (Q y) h) ∧
      BastianiDiff.HasDirectionalDerivAt Q (dQ y) y := fun y hy ↦ by
    simp only [dQ, hy, ↓reduceDIte]
    exact Classical.choose_spec (hdQ y hy)
  refine isTameSmoothOn_iff.mpr fun m ↦ ?_
  induction m with
  | zero => exact isTameSmoothNatOn_zero.mpr hQ_map
  | succ m ih =>
    refine isTameSmoothNatOn_succ.mpr ⟨hQ_map, dQ, fun y hy ↦ (hdQ_spec y hy).2, ?_⟩
    have hfst : IsTameSmoothNatOn m (fun p : E × E ↦ Q p.1) (W ×ˢ Set.univ) :=
      isTameSmoothNatOn_comp_tameLinearMap (LinearMap.fst ℝ E E) isTameLinearMap_fst
        (hW.prod isOpen_univ) ih (fun p hp ↦ hp.1)
    have hsnd : IsTameSmoothNatOn m (fun p : E × E ↦ p.2) (W ×ˢ Set.univ) :=
      isTameSmoothNatOn_of_isTameLinearMap m (W ×ˢ Set.univ) (hW.prod isOpen_univ)
        isTameLinearMap_snd
    have hcomp : IsTameSmoothNatOn m (fun p : E × E ↦ V (Q p.1) p.2) (W ×ˢ Set.univ) :=
      isTameSmoothNatOn_comp (isTameSmoothOn_iff.mp hV m)
        (isTameSmoothNatOn_prodMk hfst hsnd) (fun p hp ↦ ⟨hMapsQ hp.1, trivial⟩)
    exact isTameSmoothNatOn_congr hcomp fun p hp ↦ (hdQ_spec p.1 hp.1).1 p.2

/-- **Hamilton's Nash–Moser Inverse Function Theorem** (Hamilton 1982, *The Inverse Function
Theorem of Nash and Moser*, Bull. Amer. Math. Soc. (N.S.) **7** (1982), no. 1, 65–222,
Part III, Theorem 1.1.1, p. 172): if `P : U ⊆ E → F` is a smooth tame map between tame Fréchet
spaces whose directional derivative `dP x : E →L[ℝ] F` admits a two-sided inverse `V x : F → E`
for all `x ∈ U` such that `(x, h) ↦ V x h` is smooth tame on `U × F`, then `P` is locally
invertible near any `x₀ ∈ U` with a smooth tame local inverse. -/
theorem hamilton_nashMoser_inverse_function
    {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] [IsTameFrechetSpace E]
    {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] [IsTameFrechetSpace F]
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    {P : E → F} (hP : IsTameSmoothOn P U)
    (dP : E → E →L[ℝ] F)
    (hdP : ∀ x ∈ U, BastianiDiff.HasDirectionalDerivAt P (dP x) x)
    (V : E → F → E)
    (hV_right : ∀ x ∈ U, ∀ h : F, dP x (V x h) = h)
    (hV_left : ∀ x ∈ U, ∀ v : E, V x (dP x v) = v)
    (hV_tame : IsTameSmoothOn (fun p : E × F ↦ V p.1 p.2) (U ×ˢ Set.univ)) :
    ∃ e : OpenPartialHomeomorph E F,
      x₀ ∈ e.source ∧ e.source ⊆ U ∧ (∀ x ∈ e.source, e x = P x) ∧
        IsTameSmoothOn e.symm e.target := by
  have _ : IsUniformAddGroup E := IsFrechetSpace.isUniformAddGroup ℝ (E := E)
  have _ := (withSeminorms_grade (E := E)).continuousSMul
  have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
  have _ := (withSeminorms_grade (E := F)).continuousSMul
  have _ : T2Space F := IsFrechetSpace.t2Space ℝ (E := F)
  have _ := IsTameFrechetSpace.tame_retract (E := F)
  -- Step 1: Tame linearity of dP x₀ and V x₀
  have hA₀_tame : IsTameLinearMap (dP x₀).toLinearMap := by
    obtain ⟨_, dP', hdP', hmap_dP'⟩ := isTameSmoothNatOn_succ.mp (isTameSmoothOn_iff.mp hP 1)
    have heq : dP x₀ = dP' x₀ := (hdP x₀ hx₀).unique (hdP' x₀ hx₀)
    exact PaperLib.TameFrechet.isTameLinearMap_of_isTameMapOn_prod_slice hx₀
      (isTameSmoothNatOn_zero.mp hmap_dP') (dP x₀).toLinearMap (fun h ↦ by simp [heq])
  let B₀ : F →ₗ[ℝ] E :=
    { toFun := fun h ↦ V x₀ h
      map_add' := fun h₁ h₂ ↦ by
        rw [← hV_left x₀ hx₀ (V x₀ h₁ + V x₀ h₂), map_add, hV_right x₀ hx₀, hV_right x₀ hx₀]
      map_smul' := fun c h ↦ by
        simp only [RingHom.id_apply]
        rw [← hV_left x₀ hx₀ (c • V x₀ h), map_smul, hV_right x₀ hx₀] }
  have hB₀_tame : IsTameLinearMap B₀ :=
    PaperLib.TameFrechet.isTameLinearMap_of_isTameMapOn_prod_slice hx₀
      hV_tame.isTameMapOn B₀ (fun _ ↦ rfl)
  -- Step 2: Shift and normalize to P₁ : U₁ ⊆ E → E with P₁ 0 = 0
  let U₁ : Set E := (fun x : E ↦ x₀ + x) ⁻¹' U
  have hU₁ : IsOpen U₁ := hU.preimage (continuous_const.add continuous_id)
  have h0U₁ : (0 : E) ∈ U₁ := by simpa [U₁] using hx₀
  let P₁ : E → E := fun x ↦ B₀ (P (x₀ + x) - P x₀)
  let dP₁ : E → E →L[ℝ] E := fun x ↦ hB₀_tame.toCLM.comp (dP (x₀ + x))
  let V₁ : E → E → E := fun x h ↦ V (x₀ + x) (dP x₀ h)
  have hP₁0 : P₁ 0 = 0 := by simp [P₁]
  have hP₁_smooth : IsTameSmoothOn P₁ U₁ := by
    have hshift : IsTameSmoothOn (fun x : E ↦ x₀ + x) U₁ :=
      (isTameSmoothOn_const hU₁ x₀).add (isTameSmoothOn_of_isTameLinearMap hU₁ isTameLinearMap_id)
    have hPsh : IsTameSmoothOn (fun x : E ↦ P (x₀ + x) - P x₀) U₁ :=
      (hP.comp hshift (fun _ hx ↦ hx)).sub (isTameSmoothOn_const hU₁ (P x₀))
    exact (isTameSmoothOn_of_isTameLinearMap isOpen_univ hB₀_tame).comp hPsh (fun _ _ ↦ trivial)
  have hdP₁ : ∀ x ∈ U₁, BastianiDiff.HasDirectionalDerivAt P₁ (dP₁ x) x := by
    intro x hx
    have hsh : BastianiDiff.HasDirectionalDerivAt (fun z : E ↦ P (x₀ + z) - P x₀)
        (dP (x₀ + x)) x := by
      rw [BastianiDiff.hasDirectionalDerivAt_iff_tendsto]
      intro h
      have h0 := BastianiDiff.hasDirectionalDerivAt_iff_tendsto.mp (hdP (x₀ + x) hx) h
      simpa only [add_assoc, sub_sub_sub_cancel_right] using h0
    exact hsh.clm_comp hB₀_tame.toCLM
  have hV₁_right : ∀ x ∈ U₁, ∀ h : E, dP₁ x (V₁ x h) = h := fun x hx h ↦ by
    change B₀ (dP (x₀ + x) (V (x₀ + x) (dP x₀ h))) = h
    rw [hV_right (x₀ + x) hx]; exact hV_left x₀ hx₀ h
  have hV₁_left : ∀ x ∈ U₁, ∀ v : E, V₁ x (dP₁ x v) = v := fun x hx v ↦ by
    change V (x₀ + x) (dP x₀ (V x₀ (dP (x₀ + x) v))) = v
    rw [hV_right x₀ hx₀]; exact hV_left (x₀ + x) hx v
  have hV₁_smooth : IsTameSmoothOn (fun p : E × E ↦ V₁ p.1 p.2) (U₁ ×ˢ Set.univ) := by
    have h1 : IsTameSmoothOn (fun p : E × E ↦ x₀ + p.1) (U₁ ×ˢ Set.univ) :=
      (isTameSmoothOn_const (hU₁.prod isOpen_univ) x₀).add
        (isTameSmoothOn_of_isTameLinearMap (hU₁.prod isOpen_univ) isTameLinearMap_fst)
    have h2 : IsTameSmoothOn (fun p : E × E ↦ dP x₀ p.2) (U₁ ×ˢ Set.univ) :=
      isTameSmoothOn_of_isTameLinearMap (hU₁.prod isOpen_univ) (hA₀_tame.comp isTameLinearMap_snd)
    exact hV_tame.comp (h1.prodMk h2) (fun p hp ↦ ⟨hp.1, trivial⟩)
  -- Step 3: Lift from E to SigmaSpace B via tame retract
  obtain ⟨B, _, _, _, L, M, hL, hM, hML⟩ := IsTameFrechetSpace.tame_retract (E := E)
  let Us : Set (SigmaSpace B) := M ⁻¹' U₁
  have hUs : IsOpen Us := hU₁.preimage hM.continuous
  have h0Us : (0 : SigmaSpace B) ∈ Us := by simpa [Us] using h0U₁
  let Ps : SigmaSpace B → SigmaSpace B := fun z ↦ L (P₁ (M z)) + (z - L (M z))
  let dPs : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B := fun z ↦
    hL.toCLM.comp ((dP₁ (M z)).comp hM.toCLM) +
      (ContinuousLinearMap.id ℝ (SigmaSpace B) - hL.toCLM.comp hM.toCLM)
  let Vs : SigmaSpace B → SigmaSpace B → SigmaSpace B := fun z k ↦
    L (V₁ (M z) (M k)) + (k - L (M k))
  have hPs0 : Ps 0 = 0 := by simp [Ps, hP₁0]
  have hPs_smooth : IsTameSmoothOn Ps Us :=
    ((isTameSmoothOn_of_isTameLinearMap isOpen_univ hL).comp
      (hP₁_smooth.comp_tameLinearMap M hM hUs (fun _ hz ↦ hz)) (fun _ _ ↦ trivial)).add
      ((isTameSmoothOn_of_isTameLinearMap hUs isTameLinearMap_id).sub
        (isTameSmoothOn_of_isTameLinearMap hUs (hL.comp hM)))
  have hdPs : ∀ z ∈ Us, BastianiDiff.HasDirectionalDerivAt Ps (dPs z) z := fun z hz ↦
    (((hdP₁ (M z) hz).comp_clm hM.toCLM).clm_comp hL.toCLM).add
      ((BastianiDiff.HasDirectionalDerivAt.clm (.id ℝ (SigmaSpace B)) z).sub
        (BastianiDiff.HasDirectionalDerivAt.clm (hL.toCLM.comp hM.toCLM) z))
  have hVs_right : ∀ z ∈ Us, ∀ k : SigmaSpace B, dPs z (Vs z k) = k := fun z hz k ↦ by
    have hMV : M (Vs z k) = V₁ (M z) (M k) := by
      simp only [Vs, map_add, map_sub, hML, sub_self, add_zero]
    change L (dP₁ (M z) (M (Vs z k))) + (Vs z k - L (M (Vs z k))) = k
    rw [hMV, hV₁_right (M z) hz (M k)]
    dsimp only [Vs]; abel
  have hVs_left : ∀ z ∈ Us, ∀ w : SigmaSpace B, Vs z (dPs z w) = w := fun z hz w ↦ by
    have hMdP : M (dPs z w) = dP₁ (M z) (M w) := by
      change M (L (dP₁ (M z) (M w)) + (w - L (M w))) = dP₁ (M z) (M w)
      simp only [map_add, map_sub, hML, sub_self, add_zero]
    dsimp only [Vs]
    rw [hMdP, hV₁_left (M z) hz (M w)]
    change L (M w) + (L (dP₁ (M z) (M w)) + (w - L (M w)) - L (dP₁ (M z) (M w))) = w
    abel
  have hVs_smooth : IsTameSmoothOn (fun p : SigmaSpace B × SigmaSpace B ↦ Vs p.1 p.2)
      (Us ×ˢ Set.univ) := by
    have hMM : IsTameLinearMap (M.prodMap M) :=
      (hM.comp isTameLinearMap_fst).prod (hM.comp isTameLinearMap_snd)
    have h1 := (isTameSmoothOn_of_isTameLinearMap isOpen_univ hL).comp
      (hV₁_smooth.comp_tameLinearMap (M.prodMap M) hMM (hUs.prod isOpen_univ)
        (fun p hp ↦ ⟨hp.1, trivial⟩)) (fun _ _ ↦ trivial)
    have h2 := (isTameSmoothOn_of_isTameLinearMap (hUs.prod isOpen_univ) isTameLinearMap_snd).sub
      (isTameSmoothOn_of_isTameLinearMap (hUs.prod isOpen_univ)
        ((hL.comp hM).comp isTameLinearMap_snd))
    exact h1.add h2
  -- Step 4: Nash–Moser iteration on SigmaSpace B and smoothness bootstrap
  obtain ⟨Us₀, Ws₀, Qs, hUs₀, h0Us₀, hUs₀_sub, hWs₀, h0Ws₀, hQs_map, hMapsPs, hMapsQs,
    hQsPs, hPsQs, hdQs⟩ :=
    PaperLib.TameFrechet.nashMoser_sigmaSpace_local_inverse hUs h0Us hPs0 hPs_smooth hdPs
      hVs_right hVs_left hVs_smooth
  have hQs_smooth : IsTameSmoothOn Qs Ws₀ :=
    isTameSmoothOn_local_inverse_bootstrap hWs₀ hQs_map (hMapsQs.mono_right hUs₀_sub) hVs_smooth
      hdQs
  -- Step 5: Pull back local inverse to E
  let U₁₀ : Set E := L ⁻¹' Us₀
  let W₁₀ : Set E := L ⁻¹' Ws₀
  let Q₁ : E → E := fun y ↦ M (Qs (L y))
  have hU₁₀ : IsOpen U₁₀ := hUs₀.preimage hL.continuous
  have hW₁₀ : IsOpen W₁₀ := hWs₀.preimage hL.continuous
  have h0U₁₀ : (0 : E) ∈ U₁₀ := by simpa [U₁₀] using h0Us₀
  have h0W₁₀ : (0 : E) ∈ W₁₀ := by simpa [W₁₀] using h0Ws₀
  have hU₁₀_sub : U₁₀ ⊆ U₁ := fun x hx ↦ by
    have h := hUs₀_sub hx; simpa [Us, hML] using h
  have hPsL : ∀ x : E, Ps (L x) = L (P₁ x) := fun x ↦ by simp [Ps, hML]
  have hMapsP₁ : MapsTo P₁ U₁₀ W₁₀ := fun x hx ↦ by
    change L (P₁ x) ∈ Ws₀; rw [← hPsL x]; exact hMapsPs hx
  have hP₁Q₁ : ∀ y ∈ W₁₀, P₁ (Q₁ y) = y := fun y hy ↦ by
    have h1 : Ps (Qs (L y)) = L y := hPsQs (L y) hy
    have hM1 := congr_arg M h1
    simpa [Ps, Q₁, hML] using hM1
  have hMapsQ₁ : MapsTo Q₁ W₁₀ U₁₀ := fun y hy ↦ by
    have h1 : Ps (Qs (L y)) = L y := hPsQs (L y) hy
    have h2 : P₁ (Q₁ y) = y := hP₁Q₁ y hy
    have h3 : L (Q₁ y) = Qs (L y) := by
      have : L (P₁ (Q₁ y)) + (Qs (L y) - L (Q₁ y)) = L y := h1
      rw [h2] at this
      have hsub : Qs (L y) - L (Q₁ y) = 0 := by
        simpa using congr_arg (fun a ↦ a - L y) this
      exact (sub_eq_zero.mp hsub).symm
    change L (Q₁ y) ∈ Us₀; rw [h3]; exact hMapsQs hy
  have hQ₁P₁ : ∀ x ∈ U₁₀, Q₁ (P₁ x) = x := fun x hx ↦ by
    change M (Qs (L (P₁ x))) = x
    rw [← hPsL x, hQsPs (L x) hx, hML]
  have hQ₁_smooth : IsTameSmoothOn Q₁ W₁₀ :=
    (isTameSmoothOn_of_isTameLinearMap isOpen_univ hM).comp
      (hQs_smooth.comp_tameLinearMap L hL hW₁₀ (fun _ hy ↦ hy)) (fun _ _ ↦ trivial)
  -- Step 6: Pull back to (E, F) and assemble OpenPartialHomeomorph
  let U₀ : Set E := (fun x : E ↦ x - x₀) ⁻¹' U₁₀
  let W₀ : Set F := (fun y : F ↦ B₀ (y - P x₀)) ⁻¹' W₁₀
  let Q : F → E := fun y ↦ x₀ + Q₁ (B₀ (y - P x₀))
  have hU₀ : IsOpen U₀ := hU₁₀.preimage (continuous_id.sub continuous_const)
  have hW₀ : IsOpen W₀ :=
    hW₁₀.preimage (hB₀_tame.continuous.comp (continuous_id.sub continuous_const))
  have hx₀U₀ : x₀ ∈ U₀ := by simpa [U₀] using h0U₁₀
  have hU₀_sub : U₀ ⊆ U := fun x hx ↦ by
    have h := hU₁₀_sub hx; simpa [U₁, add_sub_cancel] using h
  have hMapsP : MapsTo P U₀ W₀ := fun x hx ↦ by
    have h1 := hMapsP₁ hx
    simpa [W₀, P₁, add_sub_cancel] using h1
  have hMapsQ : MapsTo Q W₀ U₀ := fun y hy ↦ by
    change x₀ + Q₁ (B₀ (y - P x₀)) - x₀ ∈ U₁₀
    rw [add_sub_cancel_left]; exact hMapsQ₁ hy
  have hQP : ∀ x ∈ U₀, Q (P x) = x := fun x hx ↦ by
    have h1 := hQ₁P₁ (x - x₀) hx
    have h2 : B₀ (P x - P x₀) = P₁ (x - x₀) := by simp [P₁, add_sub_cancel]
    change x₀ + Q₁ (B₀ (P x - P x₀)) = x
    rw [h2, h1, add_sub_cancel]
  have hPQ : ∀ y ∈ W₀, P (Q y) = y := fun y hy ↦ by
    have h1 : B₀ (P (Q y) - P x₀) = B₀ (y - P x₀) := by
      have h2 := hP₁Q₁ (B₀ (y - P x₀)) hy
      simpa [P₁, Q] using h2
    have h3 := congr_arg (dP x₀) h1
    change dP x₀ (V x₀ (P (Q y) - P x₀)) = dP x₀ (V x₀ (y - P x₀)) at h3
    rw [hV_right x₀ hx₀, hV_right x₀ hx₀] at h3
    exact sub_left_inj.mp h3
  have hQ_smooth : IsTameSmoothOn Q W₀ := by
    have hlin : IsTameSmoothOn (fun y : F ↦ B₀ (y - P x₀)) W₀ :=
      (isTameSmoothOn_of_isTameLinearMap isOpen_univ hB₀_tame).comp
        ((isTameSmoothOn_of_isTameLinearMap hW₀ isTameLinearMap_id).sub
          (isTameSmoothOn_const hW₀ (P x₀))) (fun _ _ ↦ trivial)
    exact (isTameSmoothOn_const hW₀ x₀).add (hQ₁_smooth.comp hlin (fun _ hy ↦ hy))
  refine ⟨{
      toFun := P
      invFun := Q
      source := U₀
      target := W₀
      map_source' := hMapsP
      map_target' := hMapsQ
      left_inv' := hQP
      right_inv' := hPQ
      open_source := hU₀
      open_target := hW₀
      continuousOn_toFun := hP.continuousOn.mono hU₀_sub
      continuousOn_invFun := hQ_smooth.continuousOn },
    hx₀U₀, hU₀_sub, fun _ _ ↦ rfl, hQ_smooth⟩

/-- Open-mapping corollary of Hamilton's Nash–Moser theorem: the image `P '' U` is a
neighborhood of `P x₀`. -/
theorem hamilton_nashMoser_open_range
    {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] [IsTameFrechetSpace E]
    {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] [IsTameFrechetSpace F]
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    {P : E → F} (hP : IsTameSmoothOn P U)
    (dP : E → E →L[ℝ] F)
    (hdP : ∀ x ∈ U, BastianiDiff.HasDirectionalDerivAt P (dP x) x)
    (V : E → F → E)
    (hV_right : ∀ x ∈ U, ∀ h : F, dP x (V x h) = h)
    (hV_left : ∀ x ∈ U, ∀ v : E, V x (dP x v) = v)
    (hV_tame : IsTameSmoothOn (fun p : E × F ↦ V p.1 p.2) (U ×ˢ Set.univ)) :
    P '' U ∈ 𝓝 (P x₀) := by
  obtain ⟨e, hx₀e, heU, heP, _⟩ :=
    hamilton_nashMoser_inverse_function hU hx₀ hP dP hdP V hV_right hV_left hV_tame
  refine Filter.mem_of_superset
    (e.open_target.mem_nhds (by rw [← heP x₀ hx₀e]; exact e.map_source hx₀e)) fun y hy ↦ ?_
  refine ⟨e.symm y, heU (e.map_target hy), ?_⟩
  rw [← heP (e.symm y) (e.map_target hy), e.right_inv hy]

/-- Explicit local inverse function corollary of Hamilton's Nash–Moser theorem unpacking open
neighborhoods `U₀ ⊆ U` of `x₀` and `W₀` of `P x₀` together with a smooth tame inverse `Q : F →
  E`. -/
theorem hamilton_nashMoser_exists_local_inverse
    {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] [IsTameFrechetSpace E]
    {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] [IsTameFrechetSpace F]
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    {P : E → F} (hP : IsTameSmoothOn P U)
    (dP : E → E →L[ℝ] F)
    (hdP : ∀ x ∈ U, BastianiDiff.HasDirectionalDerivAt P (dP x) x)
    (V : E → F → E)
    (hV_right : ∀ x ∈ U, ∀ h : F, dP x (V x h) = h)
    (hV_left : ∀ x ∈ U, ∀ v : E, V x (dP x v) = v)
    (hV_tame : IsTameSmoothOn (fun p : E × F ↦ V p.1 p.2) (U ×ˢ Set.univ)) :
    ∃ (U₀ : Set E) (W₀ : Set F) (Q : F → E),
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∧ IsOpen W₀ ∧ P x₀ ∈ W₀ ∧
      IsTameSmoothOn P U₀ ∧ IsTameSmoothOn Q W₀ ∧
      MapsTo P U₀ W₀ ∧ MapsTo Q W₀ U₀ ∧
      (∀ x ∈ U₀, Q (P x) = x) ∧ (∀ y ∈ W₀, P (Q y) = y) := by
  obtain ⟨e, hx₀e, heU, heP, heSymm⟩ :=
    hamilton_nashMoser_inverse_function hU hx₀ hP dP hdP V hV_right hV_left hV_tame
  refine ⟨e.source, e.target, e.symm, e.open_source, hx₀e, heU, e.open_target,
    by rw [← heP x₀ hx₀e]; exact e.map_source hx₀e, hP.mono e.open_source heU, heSymm,
    fun x hx ↦ by rw [← heP x hx]; exact e.map_source hx, fun y hy ↦ e.map_target hy,
    fun x hx ↦ by rw [← heP x hx]; exact e.left_inv hx,
    fun y hy ↦ by rw [← heP (e.symm y) (e.map_target hy)]; exact e.right_inv hy⟩

end NashMoserInverseFunction

/-! ### Standard-axiom witnesses and sharpness counterexamples -/

section Witnesses

private theorem sigmaSpace_finset_sum_apply {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ι : Type*} (s : Finset ι) (f : ι → SigmaSpace B) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Positive non-degenerate carrier witness: `SigmaSpace ℝ` is nontrivial, infinite-dimensional,
tame Fréchet, and admits a smoothing operator family under standard Lean axioms. -/
theorem sigmaSpace_real_tame_witness :
    Nontrivial (SigmaSpace ℝ) ∧ ¬ Module.Finite ℝ (SigmaSpace ℝ) ∧
      IsTameFrechetSpace (SigmaSpace ℝ) ∧ Nonempty (SmoothingFamily (SigmaSpace ℝ)) := by
  refine ⟨⟨⟨SigmaSpace.single ℝ 0 1, 0, fun h ↦ by
    have h0 := congr_arg (fun a : SigmaSpace ℝ ↦ a 0) h; simp at h0⟩⟩,
    fun hfin ↦ ?_, inferInstance, exists_smoothingFamily_sigmaSpace ℝ⟩
  let N := Module.finrank ℝ (SigmaSpace ℝ)
  have hv : LinearIndependent ℝ (fun i : Fin (N + 1) ↦ SigmaSpace.single ℝ i.1 1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congr_arg (fun a : SigmaSpace ℝ ↦ a i.1) hc
    simp only [sigmaSpace_finset_sum_apply, SigmaSpace.smul_apply, SigmaSpace.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, SigmaSpace.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [Fin.val_injective.ne hji.symm]
    · intro hiMem; exact False.elim (hiMem (Finset.mem_univ i))
  have hle := hv.fintype_card_le_finrank
  simp [N] at hle

/-- The index-doubling shift `(doubleIndexShift a) (2 * m) = a m`,
`(doubleIndexShift a) (2 * m + 1) = 0` on `SigmaSpace ℝ`, which is continuous (even Bastiani
$C^\infty$) yet not tame. -/
@[expose] def doubleIndexShift : SigmaSpace ℝ →ₗ[ℝ] SigmaSpace ℝ where
  toFun a :=
    ⟨fun k ↦ if Even k then a (k / 2) else 0, fun n ↦ by
      have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) :=
        fun _ _ h ↦ Nat.mul_left_cancel two_pos h
      have hcomp : Summable ((fun k : ℕ ↦ Real.exp ((n : ℝ) * k) *
          ‖if Even k then a (k / 2) else 0‖) ∘ fun m : ℕ ↦ 2 * m) := by
        have hsum : ((fun k : ℕ ↦ Real.exp ((n : ℝ) * k) *
              ‖if Even k then a (k / 2) else 0‖) ∘ fun m : ℕ ↦ 2 * m) =
              fun m : ℕ ↦ Real.exp (((2 * n : ℕ) : ℝ) * m) * ‖a m‖ := by
          ext m
          simp only [Function.comp_apply, even_two_mul m, ↓reduceIte,
            Nat.mul_div_right _ two_pos]
          push_cast; ring_nf
        rw [hsum]; exact a.summable_norm (2 * n)
      exact (hinj.summable_iff fun k hk ↦ by
        have hne : ¬ Even k := fun ⟨m, hm⟩ ↦ hk ⟨m, by dsimp; omega⟩
        simp [hne]).mp hcomp⟩
  map_add' a b := SigmaSpace.ext_of_forall fun k ↦ by
    change (if Even k then a (k / 2) + b (k / 2) else 0) =
      (if Even k then a (k / 2) else 0) + (if Even k then b (k / 2) else 0)
    split_ifs <;> simp
  map_smul' c a := SigmaSpace.ext_of_forall fun k ↦ by
    change (if Even k then c • a (k / 2) else 0) = c • (if Even k then a (k / 2) else 0)
    split_ifs <;> simp

private theorem doubleIndexShift_apply (a : SigmaSpace ℝ) (k : ℕ) :
    doubleIndexShift a k = if Even k then a (k / 2) else 0 := rfl

private theorem grade_doubleIndexShift (n : ℕ) (a : SigmaSpace ℝ) :
    grade n (doubleIndexShift a) = grade (2 * n) a := by
  rw [SigmaSpace.grade_eq, SigmaSpace.grade_eq, sigmaSeminorm_apply, sigmaSeminorm_apply]
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) :=
    fun _ _ h ↦ Nat.mul_left_cancel two_pos h
  rw [← hinj.tsum_eq (f := fun k : ℕ ↦ Real.exp ((n : ℝ) * k) * ‖doubleIndexShift a k‖)
    fun k hk ↦ by
      by_contra hne
      simp only [Function.mem_support, ne_eq] at hk
      apply hk
      have hne' : ¬ Even k := fun ⟨m, hm⟩ ↦ hne ⟨m, by dsimp; omega⟩
      simp [doubleIndexShift_apply, hne']]
  congr 1; ext m
  simp only [doubleIndexShift_apply, even_two_mul m, ↓reduceIte, Nat.mul_div_right _ two_pos]
  push_cast; ring_nf

/-- Negative carrier sharpness witness 1: `doubleIndexShift : SigmaSpace ℝ →ₗ[ℝ] SigmaSpace ℝ`
is continuous yet fails `IsTameLinearMap` for every degree shift `r` and base `b`. -/
theorem not_isTameLinearMap_doubleIndex_sigmaSpace :
    Continuous doubleIndexShift ∧ ¬ IsTameLinearMap doubleIndexShift := by
  refine ⟨(withSeminorms_grade (E := SigmaSpace ℝ)).continuous_of_isBounded
    (withSeminorms_grade (E := SigmaSpace ℝ)) doubleIndexShift fun n ↦ ⟨{2 * n}, 1, fun a ↦ by
      simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
      exact (grade_doubleIndexShift n a).le⟩, fun hTame ↦ ?_⟩
  rcases isTameLinearMap_iff.mp hTame with ⟨r, b, hTame⟩
  let n : ℕ := max b (r + 1)
  obtain ⟨C, _, hbound⟩ := isTameLinearMapOf_iff.mp hTame n (le_max_left b (r + 1))
  have hnr : n + r + 1 ≤ 2 * n := by have := le_max_right b (r + 1); omega
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hexp : Real.exp (m : ℝ) ≤ C := by
    have h1 := hbound (SigmaSpace.single ℝ m 1)
    rw [grade_doubleIndexShift, SigmaSpace.grade_eq, SigmaSpace.grade_eq,
      SigmaSpace.sigmaSeminorm_single, SigmaSpace.sigmaSeminorm_single, norm_one, mul_one,
      mul_one] at h1
    have hle : Real.exp (m : ℝ) * Real.exp (((n + r : ℕ) : ℝ) * m) ≤
        Real.exp (((2 * n : ℕ) : ℝ) * m) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hcast : (m : ℝ) + ((n + r : ℕ) : ℝ) * m = ((n + r + 1 : ℕ) : ℝ) * m := by
        push_cast; ring
      rw [hcast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnr) (Nat.cast_nonneg m)
    have hpos : 0 < Real.exp (((n + r : ℕ) : ℝ) * m) := Real.exp_pos _
    nlinarith
  linarith [Real.add_one_le_exp (m : ℝ)]

/-- Negative carrier sharpness witness 2: `doubleIndexShift` is globally Michal–Bastiani $C^\infty$
yet fails `IsTameMapOn` even on every open neighborhood of `0` in `SigmaSpace ℝ`. -/
theorem not_isTameMapOn_doubleIndex_sigmaSpace :
    BastianiDiff.ContDiff ⊤ (doubleIndexShift : SigmaSpace ℝ → SigmaSpace ℝ) ∧
      ¬ IsTameMapOn (doubleIndexShift : SigmaSpace ℝ → SigmaSpace ℝ) Set.univ := by
  refine ⟨BastianiDiff.ContDiff.clm ⟨doubleIndexShift,
    not_isTameLinearMap_doubleIndex_sigmaSpace.1⟩, fun hMap ↦ ?_⟩
  obtain ⟨V, _, hVo, hxV, r, b, hEst⟩ := isTameMapOn_exists_estimate hMap trivial
  obtain ⟨K, δ, hδ, hBall⟩ := exists_grade_ball_subset (hVo.mem_nhds hxV)
  let n : ℕ := max b (K + r + 1)
  obtain ⟨C, _, hbound⟩ := isTameEstimateOn_iff.mp hEst n (le_max_left b _)
  have hnKr : K + r + 1 ≤ n := le_max_right b _
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 / δ) * C * (1 + δ / 2))
  let a : SigmaSpace ℝ := ((δ / 2) * Real.exp (-((K : ℝ) * m))) • SigmaSpace.single ℝ m 1
  have hcoeff : 0 < (δ / 2) * Real.exp (-((K : ℝ) * m)) := mul_pos (by linarith) (Real.exp_pos _)
  have haV : a ∈ V := hBall (by
    simp only [Set.mem_ofPred_eq, a, grade_smul, abs_of_pos hcoeff]
    rw [SigmaSpace.grade_eq, SigmaSpace.sigmaSeminorm_single, norm_one, mul_one,
      mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith)
  have h1 := hbound a haV
  have hga : grade (n + r) a ≤ (δ / 2) * Real.exp (((n + r : ℕ) : ℝ) * m) := by
    rw [grade_smul, abs_of_pos hcoeff, SigmaSpace.grade_eq, SigmaSpace.sigmaSeminorm_single,
      norm_one, mul_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc Real.exp (-((K : ℝ) * m)) * Real.exp (((n + r : ℕ) : ℝ) * m)
        ≤ 1 * Real.exp (((n + r : ℕ) : ℝ) * m) :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (Real.exp_pos _).le
      _ = Real.exp (((n + r : ℕ) : ℝ) * m) := one_mul _
  have hda : (δ / 2) * Real.exp (-((K : ℝ) * m)) * Real.exp (((2 * n : ℕ) : ℝ) * m) =
      grade n (doubleIndexShift a) := by
    rw [grade_doubleIndexShift, grade_smul, abs_of_pos hcoeff, SigmaSpace.grade_eq,
      SigmaSpace.sigmaSeminorm_single, norm_one, mul_one]
  have hlower : (δ / 2) * Real.exp (m : ℝ) * Real.exp (((n + r : ℕ) : ℝ) * m) ≤
      grade n (doubleIndexShift a) := by
    rw [← hda, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    have h2K : K ≤ 2 * n := by omega
    have hsub : ((2 * n - K : ℕ) : ℝ) + (K : ℝ) = ((2 * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel h2K
    have hcast1 : (m : ℝ) + ((n + r : ℕ) : ℝ) * m = ((n + r + 1 : ℕ) : ℝ) * m := by
      push_cast; ring
    have hcast2 : -((K : ℝ) * m) + ((2 * n : ℕ) : ℝ) * m = ((2 * n - K : ℕ) : ℝ) * m := by
      rw [← hsub]; ring
    rw [hcast1, hcast2]
    have hle_nat : n + r + 1 ≤ 2 * n - K := by omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_nat) (Nat.cast_nonneg m)
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((grade_nonneg n (doubleIndexShift a)).trans h1) (by linarith [grade_nonneg (n + r) a])
  have hupper : grade n (doubleIndexShift a) ≤
      C * (1 + δ / 2) * Real.exp (((n + r : ℕ) : ℝ) * m) := by
    calc grade n (doubleIndexShift a) ≤ C * (1 + grade (n + r) a) := h1
      _ ≤ C * (Real.exp (((n + r : ℕ) : ℝ) * m) +
          (δ / 2) * Real.exp (((n + r : ℕ) : ℝ) * m)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (Real.one_le_exp (by positivity)) hga) hC0
      _ = C * (1 + δ / 2) * Real.exp (((n + r : ℕ) : ℝ) * m) := by ring
  have hpos_e : 0 < Real.exp (((n + r : ℕ) : ℝ) * m) := Real.exp_pos _
  have hexp_le : (δ / 2) * Real.exp (m : ℝ) ≤ C * (1 + δ / 2) := by nlinarith
  have hm_lt : (m : ℝ) < Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
  have hcontra : (m : ℝ) ≤ (2 / δ) * C * (1 + δ / 2) := by
    calc (m : ℝ) ≤ Real.exp (m : ℝ) := hm_lt.le
      _ = (2 / δ) * ((δ / 2) * Real.exp (m : ℝ)) := by field_simp
      _ ≤ (2 / δ) * (C * (1 + δ / 2)) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (2 / δ) * C * (1 + δ / 2) := by ring
  linarith

/-- Positive Nash–Moser base-case witness under standard Lean axioms: on the infinite-dimensional
tame Fréchet space `SigmaSpace ℝ`, the affine map `P x = (2 : ℝ) • x + single ℝ 0 1` satisfies all
hypotheses of `hamilton_nashMoser_inverse_function` and admits an explicit global tame smooth
`OpenPartialHomeomorph` inverse without invoking `hamilton_nashMoser_inverse_function`. -/
theorem hamilton_nashMoser_base_case_sigmaSpace :
    let P : SigmaSpace ℝ → SigmaSpace ℝ := fun x ↦ (2 : ℝ) • x + SigmaSpace.single ℝ 0 1
    let dP : SigmaSpace ℝ → SigmaSpace ℝ →L[ℝ] SigmaSpace ℝ :=
      fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ (SigmaSpace ℝ)
    let V : SigmaSpace ℝ → SigmaSpace ℝ → SigmaSpace ℝ := fun _ h ↦ (2⁻¹ : ℝ) • h
    IsTameSmoothOn P Set.univ ∧
      (∀ x ∈ (Set.univ : Set (SigmaSpace ℝ)), BastianiDiff.HasDirectionalDerivAt P (dP x) x) ∧
      (∀ x ∈ (Set.univ : Set (SigmaSpace ℝ)), ∀ h, dP x (V x h) = h) ∧
      (∀ x ∈ (Set.univ : Set (SigmaSpace ℝ)), ∀ v, V x (dP x v) = v) ∧
      IsTameSmoothOn (fun p : SigmaSpace ℝ × SigmaSpace ℝ ↦ V p.1 p.2)
        (Set.univ ×ˢ Set.univ) ∧
      ∃ e : OpenPartialHomeomorph (SigmaSpace ℝ) (SigmaSpace ℝ),
        (0 : SigmaSpace ℝ) ∈ e.source ∧ e.source ⊆ Set.univ ∧ (∀ x ∈ e.source, e x = P x) ∧
          IsTameSmoothOn e.symm e.target := by
  intro P dP V
  have hP : IsTameSmoothOn P Set.univ :=
    (isTameSmoothOn_of_isTameLinearMap isOpen_univ (isTameLinearMap_id.smul 2)).add
      (isTameSmoothOn_const isOpen_univ (SigmaSpace.single ℝ 0 1))
  have hdP : ∀ x : SigmaSpace ℝ, BastianiDiff.HasDirectionalDerivAt P (dP x) x := fun x ↦ by
    simpa [P, dP] using
      ((BastianiDiff.HasDirectionalDerivAt.id x).const_smul (2 : ℝ)).add
        (BastianiDiff.HasDirectionalDerivAt.const (SigmaSpace.single ℝ 0 1) x)
  let Q : SigmaSpace ℝ → SigmaSpace ℝ := fun y ↦ (2⁻¹ : ℝ) • (y - SigmaSpace.single ℝ 0 1)
  have hQ_cont : ContinuousOn Q Set.univ :=
    ((continuous_const : Continuous (fun _ : SigmaSpace ℝ ↦ (2⁻¹ : ℝ))).smul
      ((continuous_id : Continuous (fun y : SigmaSpace ℝ ↦ y)).sub
        continuous_const)).continuousOn
  have hQP : LeftInvOn Q P (Set.univ ∩ P ⁻¹' Set.univ) :=
    fun x (_ : x ∈ Set.univ ∩ P ⁻¹' Set.univ) ↦ by simp [P, Q, smul_smul]
  have hPQ : LeftInvOn P Q (Set.univ ∩ Q ⁻¹' Set.univ) :=
    fun y (_ : y ∈ Set.univ ∩ Q ⁻¹' Set.univ) ↦ by simp [P, Q, smul_smul]
  let e : OpenPartialHomeomorph (SigmaSpace ℝ) (SigmaSpace ℝ) :=
    hP.continuousOn.toOpenPartialHomeomorph hQ_cont isOpen_univ isOpen_univ hQP hPQ
  have he_src : e.source = Set.univ := by
    dsimp only [e]; rw [ContinuousOn.toOpenPartialHomeomorph_source]; ext x; simp
  have he_tgt : e.target = Set.univ := by
    dsimp only [e]; rw [ContinuousOn.toOpenPartialHomeomorph_target]; ext y; simp
  have hQ_tame : IsTameSmoothOn Q Set.univ :=
    ((isTameSmoothOn_of_isTameLinearMap isOpen_univ isTameLinearMap_id).sub
      (isTameSmoothOn_const isOpen_univ (SigmaSpace.single ℝ 0 1))).smul_const 2⁻¹
  refine ⟨hP, fun x _ ↦ hdP x,
    fun _ _ h ↦ by simp [dP, V, smul_smul], fun _ _ v ↦ by simp [dP, V, smul_smul],
    isTameSmoothOn_of_isTameLinearMap (isOpen_univ.prod isOpen_univ)
      ((isTameLinearMap_id.smul 2⁻¹).comp isTameLinearMap_snd),
    e, by simp [he_src], by simp [he_src],
    fun x _ ↦ by dsimp only [e]; rw [ContinuousOn.coe_toOpenPartialHomeomorph], ?_⟩
  rw [he_tgt]
  exact hQ_tame.congr fun y _ ↦ by
    dsimp only [e]; rw [ContinuousOn.coe_toOpenPartialHomeomorph_symm]

private theorem isTameMapOn_of_continuousOn_banach {E : Type u} {B : Type v}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {f : E → B} {U : Set E} (hU : IsOpen U) (hf : ContinuousOn f U) :
    @IsTameMapOn E B _ _ _ _ _ _ _ (GradedFrechetSpace.ofBanach B) f U := by
  let instGB := GradedFrechetSpace.ofBanach B
  refine (isTameMapOn_iff (F := B)).mpr ⟨hf, fun x₀ hx₀ ↦
    ⟨U ∩ f ⁻¹' Metric.ball (f x₀) 1, inter_subset_left,
      hf.isOpen_inter_preimage hU Metric.isOpen_ball, ⟨hx₀, Metric.mem_ball_self zero_lt_one⟩,
      0, 0, isTameEstimateOn_iff.mpr fun n _ ↦ ⟨‖f x₀‖ + 1, by positivity, fun x ⟨_, hxB⟩ ↦ ?_⟩⟩⟩
  rw [GradedFrechetSpace.ofBanach_grade]
  have hnorm : ‖f x‖ ≤ ‖f x₀‖ + 1 := by
    have hadd : ‖f x‖ ≤ ‖f x₀‖ + ‖f x - f x₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le (f x₀) (f x - f x₀)
    have hball : ‖f x - f x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hxB
    linarith
  have h1 : (1 : ℝ) ≤ 1 + grade (n + 0) x := le_add_of_nonneg_right (grade_nonneg (n + 0) x)
  calc ‖f x‖ ≤ ‖f x₀‖ + 1 := hnorm
    _ = (‖f x₀‖ + 1) * 1 := (mul_one _).symm
    _ ≤ (‖f x₀‖ + 1) * (1 + grade (n + 0) x) := mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem isTameSmoothNatOn_of_contDiffOn_banach {B : Type v} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {m : ℕ} :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [GradedFrechetSpace E] {f : E → B} {s : Set E},
      IsOpen s → _root_.ContDiffOn ℝ (m : WithTop ℕ∞) f s →
        @IsTameSmoothNatOn B _ _ _ (GradedFrechetSpace.ofBanach B) m E _ _ _ _ f s := by
  induction m with
  | zero =>
    intro E _ _ _ _ f s hs hf
    let _ := GradedFrechetSpace.ofBanach B
    exact isTameSmoothNatOn_zero.mpr (isTameMapOn_of_continuousOn_banach hs hf.continuousOn)
  | succ m ih =>
    intro E _ _ _ _ f s hs hf
    let _ := GradedFrechetSpace.ofBanach B
    have hf_succ : _root_.ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) f s := by exact_mod_cast hf
    obtain ⟨hdiff, _, hfderiv⟩ := (contDiffOn_succ_iff_fderiv_of_isOpen hs).mp hf_succ
    refine isTameSmoothNatOn_succ.mpr ⟨isTameMapOn_of_continuousOn_banach hs hf.continuousOn,
      fderiv ℝ f, fun x hx ↦ BastianiDiff.HasDirectionalDerivAt.of_hasFDerivAt
        (hdiff.differentiableAt (hs.mem_nhds hx)).hasFDerivAt, ?_⟩
    have h1 : _root_.ContDiffOn ℝ (m : WithTop ℕ∞) (fun p : E × E ↦ fderiv ℝ f p.1)
        (s ×ˢ Set.univ) := hfderiv.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
    exact ih (hs.prod isOpen_univ) (h1.clm_apply contDiff_snd.contDiffOn)

/-- Hypothesis-sharpness counterexample for Nash–Moser under standard Lean axioms: `P x = x ^ 2`
on `ℝ` is globally tame smooth (`IsTameSmoothOn P Set.univ`), yet its derivative `dP 0 = 0` is
not surjective and no `OpenPartialHomeomorph ℝ ℝ` agrees with `P` on a neighborhood of `0`. -/
theorem not_local_inverse_sq_real :
    let _ := GradedFrechetSpace.ofBanach ℝ
    let P : ℝ → ℝ := fun x ↦ x ^ 2
    let dP : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ
    IsTameSmoothOn P Set.univ ∧
      (∀ x : ℝ, BastianiDiff.HasDirectionalDerivAt P (dP x) x) ∧
      (¬ ∃ v : ℝ, dP 0 v = 1) ∧
      (¬ ∃ e : OpenPartialHomeomorph ℝ ℝ, (0 : ℝ) ∈ e.source ∧ ∀ x ∈ e.source, e x = P x) := by
  intro _ P dP
  have hP_cd : _root_.ContDiff ℝ ⊤ P := by
    change _root_.ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 2)
    exact (contDiff_id : _root_.ContDiff ℝ ⊤ (id : ℝ → ℝ)).pow 2
  refine ⟨isTameSmoothOn_iff.mpr fun m ↦ isTameSmoothNatOn_of_contDiffOn_banach isOpen_univ
      (hP_cd.contDiffOn.of_le le_top),
    fun x ↦ BastianiDiff.HasDirectionalDerivAt.of_hasFDerivAt ?_,
    fun ⟨v, hv⟩ ↦ by simp [dP] at hv, fun ⟨e, hx0, heP⟩ ↦ ?_⟩
  · have hder : (x • ContinuousLinearMap.id ℝ ℝ + x • ContinuousLinearMap.id ℝ ℝ) =
        (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [two_mul]
    have hmul : HasFDerivAt (fun t : ℝ ↦ t * t) ((2 * x) • ContinuousLinearMap.id ℝ ℝ) x := by
      rw [← hder]; exact (hasFDerivAt_id x).mul (hasFDerivAt_id x)
    simpa [P, sq] using hmul
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp e.open_source 0 hx0
  have hpos : (0 : ℝ) < δ / 2 := by linarith
  have ht : δ / 2 ∈ e.source := hBall (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith)
  have hnt : -(δ / 2) ∈ e.source := hBall (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hpos]; linarith)
  have heq : e (δ / 2) = e (-(δ / 2)) := by
    rw [heP (δ / 2) ht, heP (-(δ / 2)) hnt]; simp [P]
  linarith [e.injOn ht hnt heq]

end Witnesses

end TameFrechet

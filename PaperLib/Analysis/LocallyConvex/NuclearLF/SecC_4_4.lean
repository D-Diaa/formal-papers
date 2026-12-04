/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.PettisIntegral
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.QuasiComplete
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.WeilFormula
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.WeilFormulaL1
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.PettisWeil
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Fubini's Theorem and Weil's Integral Formula for Pettis Integrals

This module aggregates the locally convex Pettis integration, Pettis–Fubini, quasi-complete
compact-support integration, and scalar/Banach/Pettis Weil integral formula infrastructure from
Section C.4.4, together with concrete non-vacuity witnesses on non-normable Fréchet spaces
(such as the Schwartz space `𝓢(ℝ, ℂ)` and countable products `ℕ → ℂ`) and non-compact locally
compact groups (`Multiplicative ℝ × Multiplicative ℝ`).

## Submodules

* `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.PettisIntegral`: weak integrals in
  `(E')*`, Pettis integrals in `E`, Hahn–Banach point separation, Pettis–Fubini's theorem for
  `s`-finite and `σ`-compact product measures, and completed-measure transfers.
* `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.QuasiComplete`: compactness of closed
  convex and closed convex circled hulls in quasi-complete locally convex spaces, mean-value
  existence of Pettis integrals for compactly supported continuous functions, continuity and
  compact support of parametric Pettis integrals, and compact-support Pettis–Fubini in `E`.
* `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.WeilFormula`: left-coset averaging
  `quotientAvg`, surjectivity on `C_c(G, ℝ)`, modular-character compatibility (necessity and
  sufficiency), canonical regular `G`-invariant quotient Radon measure `quotientRadonMeasure`,
  uniqueness, and Banach-space Weil's integral formula on `C_c(G, B)`.
* `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.WeilFormulaL1`: Polish structure and
  quotient Borel σ-algebra on locally compact second-countable groups, Tonelli–Weil formula,
  `L¹` integrability criterion, and Banach-space `L¹` Weil's integral formula.
* `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.PettisWeil`: Pettis coset averaging
  `pettisQuotientAvg`, unique descent to `G ⧸ H` via left-invariance and Hahn–Banach, Pettis–Weil's
  integral formula in `(E')*` and in `E`, continuity and compact support of Pettis coset averages
  in quasi-complete spaces, and canonical `quotientRadonMeasure` / abelian specializations.

## Non-vacuity checks

* `MeasureTheory.pettisFubini_nonvacuity_schwartz`: verifies all hypotheses and conclusions of
  `pettisIntegral_prod_fubini_of_hasCompactSupport` on any compactly supported continuous
  function `ℝ × ℝ → 𝓢(ℝ, ℂ)` into the infinite-dimensional non-normable nuclear Fréchet space of
  complex Schwartz functions, with Lebesgue measure on `ℝ`, together with
  `MeasureTheory.pettisFubini_exists_nonzero_schwartz` exhibiting a concrete nonzero witness with
  nonzero Pettis integral.
* `MeasureTheory.pettisWeil_nonvacuity_schwartz`: verifies all hypotheses and conclusions of
  `pettisIntegral_weil_of_commGroup_hasCompactSupport` on the non-compact locally compact
  second-countable abelian group `G = Multiplicative ℝ × Multiplicative ℝ`, closed non-compact
  subgroup `H = {p | p.1 = 1}`, and the non-normable Fréchet space `𝓢(ℝ, ℂ)`, together with
  `MeasureTheory.pettisWeil_exists_nonzero_schwartz` exhibiting a concrete nonzero witness with
  nonzero Pettis integral.
* `MeasureTheory.weakIntegral_prod_fubini_completion_nonvacuity_pi`: verifies
  `weakIntegral_prod_fubini_completion_of_sigmaCompact` on the non-normable Fréchet product space
  `ℕ → ℂ` with completed Lebesgue measure on `ℝ × ℝ`, together with
  `MeasureTheory.weakIntegral_prod_fubini_completion_exists_nonzero_pi` exhibiting a concrete
  nonzero witness with nonzero weak integral.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology SchwartzMap

namespace MeasureTheory

open PaperLib.MeasureTheory

section NonVacuity

private lemma schwartz_complete_check : CompleteSpace 𝓢(ℝ, ℂ) := inferInstance

private lemma schwartz_quasiComplete_check : QuasiCompleteSpace ℝ 𝓢(ℝ, ℂ) := inferInstance

private lemma schwartz_locallyConvex_check : LocallyConvexSpace ℝ 𝓢(ℝ, ℂ) := inferInstance

/-- Local convexity of the countable complex Fréchet product `ℕ → ℂ` over `ℝ`. -/
theorem pi_nat_complex_locallyConvex : LocallyConvexSpace ℝ (ℕ → ℂ) :=
  (withSeminorms_pi fun _ : ℕ ↦ norm_withSeminorms ℝ ℂ).toLocallyConvexSpace

/-- Non-vacuity witness for `pettisIntegral_prod_fubini_of_hasCompactSupport` on the
infinite-dimensional non-normable nuclear Fréchet space `𝓢(ℝ, ℂ)` over `ℂ` and `(ℝ × ℝ, volume)`:
for any continuous compactly supported `f : ℝ × ℝ → 𝓢(ℝ, ℂ)`, `f`, its slices, and its iterated
integrals all have Pettis integrals in `𝓢(ℝ, ℂ)` and coincide. -/
theorem pettisFubini_nonvacuity_schwartz {f : ℝ × ℝ → 𝓢(ℝ, ℂ)} (hf : Continuous f)
    (hsupp : HasCompactSupport f) :
    HasPettisIntegral ℂ f (volume.prod volume) ∧
      pettisIntegral ℂ f (volume.prod volume) =
        pettisIntegral ℂ (fun x ↦ pettisIntegral ℂ (fun y ↦ f (x, y)) volume) volume ∧
      pettisIntegral ℂ f (volume.prod volume) =
        pettisIntegral ℂ (fun y ↦ pettisIntegral ℂ (fun x ↦ f (x, y)) volume) volume := by
  have h := pettisIntegral_prod_fubini_of_hasCompactSupport (𝕜 := ℂ)
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hf hsupp
  exact ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Explicit nonzero witness for `pettisIntegral_prod_fubini_of_hasCompactSupport` on
`(ℝ × ℝ, volume)` into `𝓢(ℝ, ℂ)` with nonzero Pettis integral. -/
theorem pettisFubini_exists_nonzero_schwartz :
    ∃ f : ℝ × ℝ → 𝓢(ℝ, ℂ),
      Continuous f ∧ HasCompactSupport f ∧
      HasPettisIntegral ℂ f (volume.prod volume) ∧
      pettisIntegral ℂ f (volume.prod volume) ≠ 0 ∧
      pettisIntegral ℂ f (volume.prod volume) =
        pettisIntegral ℂ (fun x ↦ pettisIntegral ℂ (fun y ↦ f (x, y)) volume) volume ∧
      pettisIntegral ℂ f (volume.prod volume) =
        pettisIntegral ℂ (fun y ↦ pettisIntegral ℂ (fun x ↦ f (x, y)) volume) volume := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let e0 : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) one_pos
  have he0_ne : e0 0 ≠ 0 := by
    simp [e0, SchwartzMap.gaussian_apply]
  let f : ℝ × ℝ → 𝓢(ℝ, ℂ) := fun p ↦ b p • e0
  have hf_cont : Continuous f :=
    b.continuous.smul continuous_const
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport fun p hp ↦
      subset_tsupport (b : ℝ × ℝ → ℝ) fun h0 ↦ hp (by simp [f, h0])
  have hf_main := pettisFubini_nonvacuity_schwartz hf_cont hf_supp
  let eval0 : StrongDual ℂ 𝓢(ℝ, ℂ) :=
    SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (D := ℝ) (E := ℂ) (G := ℂ)
      (fun g ↦ g 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      ⟨{0}, 1, zero_le_one, fun g ↦ by simpa using SchwartzMap.norm_le_seminorm ℂ g 0⟩
  have hne : pettisIntegral ℂ f (volume.prod volume) ≠ 0 := by
    intro hzero
    have hev : eval0 (pettisIntegral ℂ f (volume.prod volume)) = 0 := by
      rw [hzero, map_zero]
    rw [apply_pettisIntegral hf_main.1 eval0] at hev
    have hfun : (fun p : ℝ × ℝ ↦ eval0 (f p)) = fun p ↦ (b p : ℂ) * e0 0 := by
      ext p
      change (b p • e0) 0 = (b p : ℂ) * e0 0
      rw [smul_apply, Complex.real_smul]
    rw [hfun, integral_mul_const] at hev
    have hb_pos : 0 < ∫ p : ℝ × ℝ, b p ∂(volume.prod volume) :=
      b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero b.hasCompactSupport b.nonneg'
        (by
          have h1 : b (0 : ℝ × ℝ) = 1 :=
            b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
          linarith)
    have hc_eq : (∫ p : ℝ × ℝ, (b p : ℂ) ∂(volume.prod volume)) =
        ((∫ p : ℝ × ℝ, b p ∂(volume.prod volume) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hc_eq] at hev
    rcases mul_eq_zero.mp hev with hc0 | he00
    · exact hb_pos.ne' (Complex.ofReal_eq_zero.mp hc0)
    · exact he0_ne he00
  exact ⟨f, hf_cont, hf_supp, hf_main.1, hne, hf_main.2.1, hf_main.2.2⟩

/-- Non-vacuity witness for `weakIntegral_prod_fubini_completion_of_sigmaCompact` on the
non-normable Fréchet space `ℕ → ℂ` with completed Lebesgue measure on `ℝ × ℝ`: any continuous
compactly supported `f : ℝ × ℝ → (ℕ → ℂ)` satisfies the completed-measure Pettis–Fubini
identities. -/
theorem weakIntegral_prod_fubini_completion_nonvacuity_pi {f : ℝ × ℝ → (ℕ → ℂ)}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    weakIntegral ℂ (fun p : NullMeasurableSpace (ℝ × ℝ) (volume.prod volume) ↦ f p)
        (volume.prod volume).completion =
      weakIntegral ℂ
        (fun y : NullMeasurableSpace ℝ volume ↦
          pettisIntegral ℂ (fun x : NullMeasurableSpace ℝ volume ↦ f (x, y)) volume.completion)
        volume.completion ∧
      weakIntegral ℂ
        (fun y : NullMeasurableSpace ℝ volume ↦
          pettisIntegral ℂ (fun x : NullMeasurableSpace ℝ volume ↦ f (x, y)) volume.completion)
        volume.completion =
      weakIntegral ℂ
        (fun x : NullMeasurableSpace ℝ volume ↦
          pettisIntegral ℂ (fun y : NullMeasurableSpace ℝ volume ↦ f (x, y)) volume.completion)
        volume.completion := by
  have : LocallyConvexSpace ℝ (ℕ → ℂ) := pi_nat_complex_locallyConvex
  have hf_w : IsWeaklyIntegrable ℂ
      (fun p : NullMeasurableSpace (ℝ × ℝ) (volume.prod volume) ↦ f p)
      (volume.prod volume).completion :=
    isWeaklyIntegrable_completion_iff.mpr (hf.isWeaklyIntegrable_of_hasCompactSupport hsupp)
  have hfy : ∀ x : ℝ, HasPettisIntegral ℂ
      (fun y : NullMeasurableSpace ℝ volume ↦ f (x, y)) volume.completion := fun x ↦ by
    have hsupp_y : HasCompactSupport (fun y : ℝ ↦ f (x, y)) :=
      HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_snd) fun y hy ↦
        ⟨(x, y), subset_tsupport f hy, rfl⟩
    exact hasPettisIntegral_completion_iff.mpr
      ((hf.comp (continuous_const.prodMk continuous_id)).hasPettisIntegral_of_hasCompactSupport
        hsupp_y)
  have hfx : ∀ y : ℝ, HasPettisIntegral ℂ
      (fun x : NullMeasurableSpace ℝ volume ↦ f (x, y)) volume.completion := fun y ↦ by
    have hsupp_x : HasCompactSupport (fun x : ℝ ↦ f (x, y)) :=
      HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_fst) fun x hx ↦
        ⟨(x, y), subset_tsupport f hx, rfl⟩
    exact hasPettisIntegral_completion_iff.mpr
      ((hf.comp (continuous_id.prodMk continuous_const)).hasPettisIntegral_of_hasCompactSupport
        hsupp_x)
  have h := weakIntegral_prod_fubini_completion_of_sigmaCompact hf_w hfy hfx
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Explicit nonzero witness for `weakIntegral_prod_fubini_completion_of_sigmaCompact` on the
non-normable Fréchet space `ℕ → ℂ` with completed Lebesgue measure on `ℝ × ℝ`, showing the weak
integral is nonzero in `(E')*`. -/
theorem weakIntegral_prod_fubini_completion_exists_nonzero_pi :
    let : LocallyConvexSpace ℝ (ℕ → ℂ) := pi_nat_complex_locallyConvex
    ∃ f : ℝ × ℝ → (ℕ → ℂ),
      Continuous f ∧ HasCompactSupport f ∧
      IsWeaklyIntegrable ℂ (fun p : NullMeasurableSpace (ℝ × ℝ) (volume.prod volume) ↦ f p)
        (volume.prod volume).completion ∧
      weakIntegral ℂ (fun p : NullMeasurableSpace (ℝ × ℝ) (volume.prod volume) ↦ f p)
        (volume.prod volume).completion ≠ 0 ∧
      weakIntegral ℂ (fun p : NullMeasurableSpace (ℝ × ℝ) (volume.prod volume) ↦ f p)
          (volume.prod volume).completion =
        weakIntegral ℂ
          (fun y : NullMeasurableSpace ℝ volume ↦
            pettisIntegral ℂ (fun x : NullMeasurableSpace ℝ volume ↦ f (x, y)) volume.completion)
          volume.completion ∧
      weakIntegral ℂ
          (fun y : NullMeasurableSpace ℝ volume ↦
            pettisIntegral ℂ (fun x : NullMeasurableSpace ℝ volume ↦ f (x, y)) volume.completion)
          volume.completion =
        weakIntegral ℂ
          (fun x : NullMeasurableSpace ℝ volume ↦
            pettisIntegral ℂ (fun y : NullMeasurableSpace ℝ volume ↦ f (x, y)) volume.completion)
          volume.completion := by
  let : LocallyConvexSpace ℝ (ℕ → ℂ) := pi_nat_complex_locallyConvex
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let e0 : ℕ → ℂ := fun _ ↦ 1
  let f : ℝ × ℝ → (ℕ → ℂ) := fun p ↦ (b p : ℂ) • e0
  have hf_cont : Continuous f :=
    Continuous.smul (Complex.continuous_ofReal.comp b.continuous) continuous_const
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport fun p hp ↦
      subset_tsupport (b : ℝ × ℝ → ℝ) fun h0 ↦ hp (by simp [f, h0])
  have hf_w : IsWeaklyIntegrable ℂ
      (fun p : NullMeasurableSpace (ℝ × ℝ) (volume.prod volume) ↦ f p)
      (volume.prod volume).completion :=
    isWeaklyIntegrable_completion_iff.mpr (hf_cont.isWeaklyIntegrable_of_hasCompactSupport hf_supp)
  have hmain := weakIntegral_prod_fubini_completion_nonvacuity_pi hf_cont hf_supp
  let eval0 : StrongDual ℂ (ℕ → ℂ) := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ℕ ↦ ℂ) 0
  have hne : weakIntegral ℂ (fun p : NullMeasurableSpace (ℝ × ℝ) (volume.prod volume) ↦ f p)
      (volume.prod volume).completion ≠ 0 := by
    intro hzero
    have hev : weakIntegral ℂ (fun p : NullMeasurableSpace (ℝ × ℝ) (volume.prod volume) ↦ f p)
        (volume.prod volume).completion eval0 = 0 := by
      rw [hzero, LinearMap.zero_apply]
    rw [weakIntegral_completion_eq f,
      weakIntegral_apply (hf_cont.isWeaklyIntegrable_of_hasCompactSupport hf_supp)] at hev
    have hfun : (fun p : ℝ × ℝ ↦ eval0 (f p)) = fun p ↦ ((b p : ℝ) : ℂ) := by
      ext p
      simp [f, eval0, e0]
    have hc_eq : (∫ p : ℝ × ℝ, ((b p : ℝ) : ℂ) ∂(volume.prod volume)) =
        ((∫ p : ℝ × ℝ, b p ∂(volume.prod volume) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hfun, hc_eq] at hev
    have hb_pos : 0 < ∫ p : ℝ × ℝ, b p ∂(volume.prod volume) :=
      b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero b.hasCompactSupport b.nonneg'
        (by
          have h1 : b (0 : ℝ × ℝ) = 1 :=
            b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
          linarith)
    exact hb_pos.ne' (Complex.ofReal_eq_zero.mp hev)
  exact ⟨f, hf_cont, hf_supp, hf_w, hne, hmain.1, hmain.2⟩

/-- Non-vacuity witness for `pettisIntegral_weil_of_commGroup_hasCompactSupport` on the non-compact
locally compact second-countable abelian group `G = Multiplicative ℝ × Multiplicative ℝ`, closed
non-compact subgroup `H = {p | p.1 = 1}`, and the infinite-dimensional non-normable nuclear Fréchet
space `𝓢(ℝ, ℂ)`. -/
theorem pettisWeil_nonvacuity_schwartz :
    let G := Multiplicative ℝ × Multiplicative ℝ
    let : MeasurableSpace G := borel G
    have : BorelSpace G := ⟨rfl⟩
    let H : Subgroup G :=
      { carrier := {p : G | p.1 = 1}
        mul_mem' := fun {a b} ha hb ↦ by
          change a.1 * b.1 = 1
          rw [show a.1 = 1 from ha, show b.1 = 1 from hb, one_mul]
        one_mem' := rfl
        inv_mem' := fun {a} ha ↦ by
          change a.1⁻¹ = 1
          rw [show a.1 = 1 from ha, inv_one] }
    have : IsClosed (H : Set G) := isClosed_eq continuous_fst continuous_const
    have : LocallyCompactSpace H := IsClosed.locallyCompactSpace ‹IsClosed (H : Set G)›
    have : BorelSpace (G ⧸ H) :=
      borelSpace_quotientGroup_of_locallyCompact_secondCountable G H
    ∀ {f : G → 𝓢(ℝ, ℂ)}, Continuous f → HasCompactSupport f →
      ∃ ν : Measure (G ⧸ H),
        ν.IsHaarMeasure ∧
        IsWeilQuotientMeasure (Measure.haar : Measure G) (Measure.haar : Measure H) ν ∧
        HasPettisIntegral ℂ f (Measure.haar : Measure G) ∧
        HasPettisIntegral ℂ (pettisQuotientAvg ℂ (Measure.haar : Measure H) f) ν ∧
        pettisIntegral ℂ (pettisQuotientAvg ℂ (Measure.haar : Measure H) f) ν =
          pettisIntegral ℂ f (Measure.haar : Measure G) := by
  intro G _ _ H _ _ _ f hf hsupp
  exact pettisIntegral_weil_of_commGroup_hasCompactSupport (𝕜 := ℂ)
    (Measure.haar : Measure G) (Measure.haar : Measure H) hf hsupp

/-- Explicit nonzero witness for `pettisIntegral_weil_of_commGroup_hasCompactSupport` on
`G = Multiplicative ℝ × Multiplicative ℝ`, `H = {p | p.1 = 1}`, into `𝓢(ℝ, ℂ)` with nonzero
Pettis integral. -/
theorem pettisWeil_exists_nonzero_schwartz :
    let G := Multiplicative ℝ × Multiplicative ℝ
    let : MeasurableSpace G := borel G
    have : BorelSpace G := ⟨rfl⟩
    let H : Subgroup G :=
      { carrier := {p : G | p.1 = 1}
        mul_mem' := fun {a b} ha hb ↦ by
          change a.1 * b.1 = 1
          rw [show a.1 = 1 from ha, show b.1 = 1 from hb, one_mul]
        one_mem' := rfl
        inv_mem' := fun {a} ha ↦ by
          change a.1⁻¹ = 1
          rw [show a.1 = 1 from ha, inv_one] }
    have : IsClosed (H : Set G) := isClosed_eq continuous_fst continuous_const
    have : LocallyCompactSpace H := IsClosed.locallyCompactSpace ‹IsClosed (H : Set G)›
    have : BorelSpace (G ⧸ H) :=
      borelSpace_quotientGroup_of_locallyCompact_secondCountable G H
    ∃ f : G → 𝓢(ℝ, ℂ),
      Continuous f ∧ HasCompactSupport f ∧
      ∃ ν : Measure (G ⧸ H),
        ν.IsHaarMeasure ∧
        IsWeilQuotientMeasure (Measure.haar : Measure G) (Measure.haar : Measure H) ν ∧
        HasPettisIntegral ℂ f (Measure.haar : Measure G) ∧
        pettisIntegral ℂ f (Measure.haar : Measure G) ≠ 0 ∧
        HasPettisIntegral ℂ (pettisQuotientAvg ℂ (Measure.haar : Measure H) f) ν ∧
        pettisIntegral ℂ (pettisQuotientAvg ℂ (Measure.haar : Measure H) f) ν =
          pettisIntegral ℂ f (Measure.haar : Measure G) := by
  intro G _ _ H _ _ _
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let toPair : G ≃ₜ ℝ × ℝ :=
    { toFun := fun g ↦ (Multiplicative.toAdd g.1, Multiplicative.toAdd g.2)
      invFun := fun p ↦ (Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.prodMk continuous_snd
      continuous_invFun := continuous_fst.prodMk continuous_snd }
  let e0 : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) one_pos
  have he0_ne : e0 0 ≠ 0 := by
    simp [e0, SchwartzMap.gaussian_apply]
  let f : G → 𝓢(ℝ, ℂ) := fun g ↦ b (toPair g) • e0
  have hf_cont : Continuous f :=
    (b.continuous.comp toPair.continuous).smul continuous_const
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (b.hasCompactSupport.comp_homeomorph toPair)
      fun g hg ↦ subset_tsupport (fun x ↦ b (toPair x)) fun h0 ↦ hg (by simp [f, h0])
  obtain ⟨ν, hν_haar, hν_weil, hf_p, havg_p, heq⟩ :=
    pettisWeil_nonvacuity_schwartz hf_cont hf_supp
  let eval0 : StrongDual ℂ 𝓢(ℝ, ℂ) :=
    SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (D := ℝ) (E := ℂ) (G := ℂ)
      (fun g ↦ g 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      ⟨{0}, 1, zero_le_one, fun g ↦ by
        simpa [SchwartzMap.schwartzSeminormFamily_apply_zero] using
          SchwartzMap.norm_le_seminorm ℂ g 0⟩
  have hne : pettisIntegral ℂ f (Measure.haar : Measure G) ≠ 0 := by
    intro hzero
    have hev : eval0 (pettisIntegral ℂ f (Measure.haar : Measure G)) = 0 := by
      rw [hzero, map_zero]
    rw [apply_pettisIntegral hf_p eval0] at hev
    have hfun : (fun g : G ↦ eval0 (f g)) = fun g ↦ (b (toPair g) : ℂ) * e0 0 := by
      ext g
      change (b (toPair g) • e0) 0 = (b (toPair g) : ℂ) * e0 0
      rw [smul_apply, Complex.real_smul]
    rw [hfun, integral_mul_const] at hev
    have h1_ne : (b (toPair (1 : G))) ≠ 0 := by
      have h1 : b (toPair (1 : G)) = 1 :=
        b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
      linarith
    have hb_pos : 0 < ∫ g : G, b (toPair g) ∂(Measure.haar : Measure G) :=
      (b.continuous.comp toPair.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (b.hasCompactSupport.comp_homeomorph toPair) (fun g ↦ b.nonneg' (toPair g))
        (x := (1 : G)) h1_ne
    have hc_eq : (∫ g : G, (b (toPair g) : ℂ) ∂(Measure.haar : Measure G)) =
        ((∫ g : G, b (toPair g) ∂(Measure.haar : Measure G) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hc_eq] at hev
    rcases mul_eq_zero.mp hev with hc0 | he00
    · exact hb_pos.ne' (Complex.ofReal_eq_zero.mp hc0)
    · exact he0_ne he00
  exact ⟨f, hf_cont, hf_supp, ν, hν_haar, hν_weil, hf_p, hne, havg_p, heq⟩

end NonVacuity

end MeasureTheory

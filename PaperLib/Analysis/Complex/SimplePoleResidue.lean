/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Complex
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Simple-Pole Residue Calculus on `ℂ`

This module defines the meromorphic simple-pole residue predicate
`PaperLib.Complex.HasSimplePoleResidueAt` on `ℂ`, bridges it to `TauCeti.Contour.residue` and
Mathlib's `meromorphicOrderAt`, and establishes its basic complex-analytic calculus under standard
Lean axioms:

1. **Definition, residue bridge, and meromorphic order**: `HasSimplePoleResidueAt F s₀ R` requires
   both `MeromorphicAt F s₀` and `(s - s₀) * F s → R` along `𝓝[≠] s₀`, excluding non-meromorphic
   functions and characterizing `meromorphicOrderAt F s₀ ≥ -1` together with
   `TauCeti.Contour.residue F s₀ = R` (with exact order `-1` when `R ≠ 0`).
2. **Base producers, uniqueness, and linearity**: verified for `(s - s₀)⁻¹`, `c / (s - s₀)`,
   analytic functions (residue `0`), and punctured Laurent decompositions `R / (s - s₀) + H s`
   with `H` analytic at `s₀`, together with uniqueness, scalar multiplication, negation, addition,
   and subtraction.
3. **Analytic multipliers, quotients, affine substitution, and finite products**: product and
   quotient rules against functions analytic at `s₀`, affine substitution `s ↦ F (a * s + b)`
   (`a ≠ 0`), punctured-germ congruence, and residue factorization for
   `(F s / d s) * ∏ v ∈ S, G v s`.

## Main declarations

* `PaperLib.Complex.HasSimplePoleResidueAt`,
  `PaperLib.Complex.hasSimplePoleResidueAt_iff`,
  `PaperLib.Complex.hasSimplePoleResidueAt_residue_eq`,
  `PaperLib.Complex.hasSimplePoleResidueAt_meromorphicOrderAt_ge_neg_one`,
  `PaperLib.Complex.hasSimplePoleResidueAt_meromorphicOrderAt_eq_neg_one`,
  `PaperLib.Complex.hasSimplePoleResidueAt_of_meromorphicOrderAt_ge_neg_one`,
  `PaperLib.Complex.hasSimplePoleResidueAt_iff_meromorphicOrderAt_and_residue`,
  `PaperLib.Complex.not_hasSimplePoleResidueAt_of_not_meromorphicAt`
* `PaperLib.Complex.hasSimplePoleResidueAt_inv_sub`,
  `PaperLib.Complex.hasSimplePoleResidueAt_div_sub`,
  `PaperLib.Complex.hasSimplePoleResidueAt_of_analyticAt`,
  `PaperLib.Complex.hasSimplePoleResidueAt_of_laurent`
* `PaperLib.Complex.hasSimplePoleResidueAt_unique`,
  `PaperLib.Complex.hasSimplePoleResidueAt_const_mul`,
  `PaperLib.Complex.hasSimplePoleResidueAt_mul_const`,
  `PaperLib.Complex.hasSimplePoleResidueAt_neg`,
  `PaperLib.Complex.hasSimplePoleResidueAt_add`,
  `PaperLib.Complex.hasSimplePoleResidueAt_sub`
* `PaperLib.Complex.hasSimplePoleResidueAt_mul_analyticAt`,
  `PaperLib.Complex.hasSimplePoleResidueAt_analyticAt_mul`,
  `PaperLib.Complex.hasSimplePoleResidueAt_div_analyticAt`,
  `PaperLib.Complex.hasSimplePoleResidueAt_mul_finset_prod_analyticAt`,
  `PaperLib.Complex.hasSimplePoleResidueAt_congr`,
  `PaperLib.Complex.hasSimplePoleResidueAt_comp_affine`,
  `PaperLib.Complex.hasSimplePoleResidueAt_comp_add_const`,
  `PaperLib.Complex.hasSimplePoleResidueAt_div_mul_finset_prod`

## References

* J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., Springer, 1978,
  doi:10.1007/978-1-4612-6313-5.
* S. Lang, *Complex Analysis*, 4th ed., Springer, 1999, doi:10.1007/978-1-4757-3083-8.
* T. W. Gamelin, *Complex Analysis*, Springer, 2001, doi:10.1007/978-0-387-21607-2.
-/

public section

namespace PaperLib.Complex

open Filter
open scoped Topology

/-- Meromorphic simple-pole residue predicate: `F : ℂ → ℂ` is meromorphic at `s₀` with at worst a
simple pole of residue `R`, meaning `MeromorphicAt F s₀` and `(s - s₀) * F s → R` along `𝓝[≠] s₀`.
-/
def HasSimplePoleResidueAt (F : ℂ → ℂ) (s₀ R : ℂ) : Prop :=
  MeromorphicAt F s₀ ∧ Tendsto (fun s : ℂ ↦ (s - s₀) * F s) (𝓝[≠] s₀) (𝓝 R)

/-- Characterization of `HasSimplePoleResidueAt`. -/
theorem hasSimplePoleResidueAt_iff {F : ℂ → ℂ} {s₀ R : ℂ} :
    HasSimplePoleResidueAt F s₀ R ↔
      MeromorphicAt F s₀ ∧ Tendsto (fun s : ℂ ↦ (s - s₀) * F s) (𝓝[≠] s₀) (𝓝 R) :=
  Iff.rfl

/-- Extract meromorphicity from `HasSimplePoleResidueAt`. -/
theorem hasSimplePoleResidueAt_meromorphicAt {F : ℂ → ℂ} {s₀ R : ℂ}
    (h : HasSimplePoleResidueAt F s₀ R) : MeromorphicAt F s₀ :=
  h.1

/-- Extract the punctured-neighborhood limit `(s - s₀) * F s → R` from `HasSimplePoleResidueAt`. -/
theorem hasSimplePoleResidueAt_tendsto {F : ℂ → ℂ} {s₀ R : ℂ}
    (h : HasSimplePoleResidueAt F s₀ R) :
    Tendsto (fun s : ℂ ↦ (s - s₀) * F s) (𝓝[≠] s₀) (𝓝 R) :=
  h.2

/-- Bridge to `TauCeti.Contour.residue`: if `HasSimplePoleResidueAt F s₀ R`, then
`TauCeti.Contour.residue F s₀ = R`. -/
theorem hasSimplePoleResidueAt_residue_eq {F : ℂ → ℂ} {s₀ R : ℂ}
    (h : HasSimplePoleResidueAt F s₀ R) :
    TauCeti.Contour.residue F s₀ = R :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul h.1 h.2

/-- If `HasSimplePoleResidueAt F s₀ R`, then `F` has meromorphic order at least `-1` at `s₀`. -/
theorem hasSimplePoleResidueAt_meromorphicOrderAt_ge_neg_one {F : ℂ → ℂ} {s₀ R : ℂ}
    (h : HasSimplePoleResidueAt F s₀ R) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt F s₀ := by
  have hlin : MeromorphicAt (fun s : ℂ ↦ s - s₀) s₀ :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hmul_mero : MeromorphicAt (fun s : ℂ ↦ (s - s₀) * F s) s₀ := hlin.mul h.1
  have hnonneg : 0 ≤ meromorphicOrderAt (fun s : ℂ ↦ (s - s₀) * F s) s₀ :=
    (tendsto_nhds_iff_meromorphicOrderAt_nonneg hmul_mero).mp ⟨R, h.2⟩
  have hord_mul :
      meromorphicOrderAt (fun s : ℂ ↦ (s - s₀) * F s) s₀ =
        meromorphicOrderAt (fun s : ℂ ↦ s - s₀) s₀ + meromorphicOrderAt F s₀ :=
    meromorphicOrderAt_mul hlin h.1
  rw [hord_mul, meromorphicOrderAt_id_sub_const] at hnonneg
  cases hord : meromorphicOrderAt F s₀ with
  | top => exact le_top
  | coe n =>
    rw [hord] at hnonneg
    have hn : (-1 : ℤ) ≤ n := by
      have h0 : (0 : ℤ) ≤ 1 + n := by exact_mod_cast hnonneg
      linarith
    exact WithTop.coe_le_coe.mpr hn

/-- If `HasSimplePoleResidueAt F s₀ R` with nonzero residue `R ≠ 0`, then `F` has an exact simple
pole (`meromorphicOrderAt F s₀ = -1`) at `s₀`. -/
theorem hasSimplePoleResidueAt_meromorphicOrderAt_eq_neg_one {F : ℂ → ℂ} {s₀ R : ℂ}
    (h : HasSimplePoleResidueAt F s₀ R) (hR : R ≠ 0) :
    meromorphicOrderAt F s₀ = -1 := by
  have hge := hasSimplePoleResidueAt_meromorphicOrderAt_ge_neg_one h
  have hlin : MeromorphicAt (fun s : ℂ ↦ s - s₀) s₀ :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hmul_mero : MeromorphicAt (fun s : ℂ ↦ (s - s₀) * F s) s₀ := hlin.mul h.1
  have hnot_nonneg : ¬ (0 ≤ meromorphicOrderAt F s₀) := by
    intro h0
    have hpos : 0 < meromorphicOrderAt (fun s : ℂ ↦ (s - s₀) * F s) s₀ := by
      change 0 < meromorphicOrderAt ((fun s : ℂ ↦ s - s₀) * F) s₀
      rw [meromorphicOrderAt_mul hlin h.1, meromorphicOrderAt_id_sub_const]
      exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 1) (add_le_add_right h0 1)
    have ht0 : Tendsto (fun s : ℂ ↦ (s - s₀) * F s) (𝓝[≠] s₀) (𝓝 0) :=
      (tendsto_zero_iff_meromorphicOrderAt_pos hmul_mero).mpr hpos
    exact hR (tendsto_nhds_unique h.2 ht0)
  cases hord : meromorphicOrderAt F s₀ with
  | top =>
    exfalso
    exact hnot_nonneg (hord ▸ le_top)
  | coe n =>
    rw [hord] at hge hnot_nonneg
    have hn1 : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp hge
    have hn0 : ¬ ((0 : ℤ) ≤ n) := fun h0 ↦ hnot_nonneg (WithTop.coe_le_coe.mpr h0)
    have hneq : n = -1 := by omega
    rw [hneq]
    rfl

/-- Converse bridge: any function meromorphic at `s₀` with `meromorphicOrderAt F s₀ ≥ -1` satisfies
`HasSimplePoleResidueAt F s₀ (TauCeti.Contour.residue F s₀)`. -/
theorem hasSimplePoleResidueAt_of_meromorphicOrderAt_ge_neg_one {F : ℂ → ℂ} {s₀ : ℂ}
    (hF : MeromorphicAt F s₀) (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt F s₀) :
    HasSimplePoleResidueAt F s₀ (TauCeti.Contour.residue F s₀) :=
  ⟨hF, TauCeti.Contour.tendsto_sub_mul_nhds_residue hF hord⟩

/-- Exact equivalence between `HasSimplePoleResidueAt` and `meromorphicOrderAt ≥ -1` paired with
`TauCeti.Contour.residue`. -/
theorem hasSimplePoleResidueAt_iff_meromorphicOrderAt_and_residue {F : ℂ → ℂ} {s₀ R : ℂ} :
    HasSimplePoleResidueAt F s₀ R ↔
      MeromorphicAt F s₀ ∧ (-1 : WithTop ℤ) ≤ meromorphicOrderAt F s₀ ∧
        TauCeti.Contour.residue F s₀ = R := by
  constructor
  · intro h
    exact ⟨h.1, hasSimplePoleResidueAt_meromorphicOrderAt_ge_neg_one h,
      hasSimplePoleResidueAt_residue_eq h⟩
  · rintro ⟨hF, hord, rfl⟩
    exact hasSimplePoleResidueAt_of_meromorphicOrderAt_ge_neg_one hF hord

/-- Non-meromorphic functions cannot satisfy `HasSimplePoleResidueAt`. -/
theorem not_hasSimplePoleResidueAt_of_not_meromorphicAt {F : ℂ → ℂ} {s₀ R : ℂ}
    (h : ¬ MeromorphicAt F s₀) : ¬ HasSimplePoleResidueAt F s₀ R :=
  fun hres ↦ h hres.1

/-- Unconditional simple-pole residue producer: `(s - s₀)⁻¹` has simple-pole residue `1` at `s₀`.
-/
theorem hasSimplePoleResidueAt_inv_sub (s₀ : ℂ) :
    HasSimplePoleResidueAt (fun s : ℂ ↦ (s - s₀)⁻¹) s₀ 1 := by
  refine ⟨(analyticAt_id.sub analyticAt_const).meromorphicAt.fun_inv, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  exact (mul_inv_cancel₀ hsub).symm

/-- Unconditional simple-pole residue producer: `c / (s - s₀)` has simple-pole residue `c` at `s₀`.
-/
theorem hasSimplePoleResidueAt_div_sub (s₀ c : ℂ) :
    HasSimplePoleResidueAt (fun s : ℂ ↦ c / (s - s₀)) s₀ c := by
  refine ⟨(analyticAt_const.meromorphicAt).div (analyticAt_id.sub analyticAt_const).meromorphicAt,
    ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  exact (mul_div_cancel₀ c hsub).symm

/-- Any function analytic at `s₀` has simple-pole residue `0` at `s₀`. -/
theorem hasSimplePoleResidueAt_of_analyticAt {F : ℂ → ℂ} {s₀ : ℂ}
    (hF : AnalyticAt ℂ F s₀) : HasSimplePoleResidueAt F s₀ 0 := by
  refine ⟨hF.meromorphicAt, ?_⟩
  have hsub : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℂ ↦ s - s₀) s₀ := continuousAt_id.sub continuousAt_const
    simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hFt : Tendsto F (𝓝[≠] s₀) (𝓝 (F s₀)) :=
    hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hsub.mul hFt

/-- A punctured Laurent decomposition `F s = R / (s - s₀) + H s` on `𝓝[≠] s₀` with `H` analytic
at `s₀` implies `HasSimplePoleResidueAt F s₀ R`. -/
theorem hasSimplePoleResidueAt_of_laurent {F H : ℂ → ℂ} {s₀ R : ℂ}
    (hlaurent : ∀ᶠ s in 𝓝[≠] s₀, F s = R / (s - s₀) + H s)
    (hH : AnalyticAt ℂ H s₀) :
    HasSimplePoleResidueAt F s₀ R := by
  have hmodel : MeromorphicAt (fun s : ℂ ↦ R / (s - s₀) + H s) s₀ :=
    (hasSimplePoleResidueAt_div_sub s₀ R).1.add hH.meromorphicAt
  refine ⟨hmodel.congr (by filter_upwards [hlaurent] with s hs; exact hs.symm), ?_⟩
  have hev : (fun s : ℂ ↦ (s - s₀) * F s) =ᶠ[𝓝[≠] s₀]
      fun s : ℂ ↦ R + (s - s₀) * H s := by
    filter_upwards [hlaurent, self_mem_nhdsWithin] with s hs hne
    have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hne
    rw [hs, mul_add, mul_div_cancel₀ R hsub]
  have hsub0 : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℂ ↦ s - s₀) s₀ := continuousAt_id.sub continuousAt_const
    simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hH' : Tendsto H (𝓝[≠] s₀) (𝓝 (H s₀)) :=
    hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℂ ↦ R + (s - s₀) * H s) (𝓝[≠] s₀) (𝓝 R) := by
    simpa using tendsto_const_nhds.add (hsub0.mul hH')
  exact hlim.congr' hev.symm

/-- Uniqueness of the simple-pole residue at `s₀ ∈ ℂ`. -/
theorem hasSimplePoleResidueAt_unique {F : ℂ → ℂ} {s₀ R₁ R₂ : ℂ}
    (h₁ : HasSimplePoleResidueAt F s₀ R₁) (h₂ : HasSimplePoleResidueAt F s₀ R₂) :
    R₁ = R₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- Left constant scalar multiplication of a simple-pole residue. -/
theorem hasSimplePoleResidueAt_const_mul {F : ℂ → ℂ} {s₀ R : ℂ} (c : ℂ)
    (h : HasSimplePoleResidueAt F s₀ R) :
    HasSimplePoleResidueAt (fun s ↦ c * F s) s₀ (c * R) := by
  refine ⟨(analyticAt_const.meromorphicAt).mul h.1, ?_⟩
  have hmul : Tendsto (fun s : ℂ ↦ c * ((s - s₀) * F s)) (𝓝[≠] s₀) (𝓝 (c * R)) :=
    h.2.const_mul c
  refine hmul.congr fun s ↦ ?_
  ring

/-- Right constant scalar multiplication of a simple-pole residue. -/
theorem hasSimplePoleResidueAt_mul_const {F : ℂ → ℂ} {s₀ R : ℂ} (c : ℂ)
    (h : HasSimplePoleResidueAt F s₀ R) :
    HasSimplePoleResidueAt (fun s ↦ F s * c) s₀ (R * c) := by
  simpa [mul_comm] using hasSimplePoleResidueAt_const_mul c h

/-- Negation of a simple-pole residue. -/
theorem hasSimplePoleResidueAt_neg {F : ℂ → ℂ} {s₀ R : ℂ}
    (h : HasSimplePoleResidueAt F s₀ R) :
    HasSimplePoleResidueAt (fun s ↦ -F s) s₀ (-R) := by
  simpa using hasSimplePoleResidueAt_const_mul (-1) h

/-- Sum of two functions with simple-pole residues at `s₀`. -/
theorem hasSimplePoleResidueAt_add {F₁ F₂ : ℂ → ℂ} {s₀ R₁ R₂ : ℂ}
    (h₁ : HasSimplePoleResidueAt F₁ s₀ R₁) (h₂ : HasSimplePoleResidueAt F₂ s₀ R₂) :
    HasSimplePoleResidueAt (fun s ↦ F₁ s + F₂ s) s₀ (R₁ + R₂) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  refine (h₁.2.add h₂.2).congr fun s ↦ ?_
  ring

/-- Difference of two functions with simple-pole residues at `s₀`. -/
theorem hasSimplePoleResidueAt_sub {F₁ F₂ : ℂ → ℂ} {s₀ R₁ R₂ : ℂ}
    (h₁ : HasSimplePoleResidueAt F₁ s₀ R₁) (h₂ : HasSimplePoleResidueAt F₂ s₀ R₂) :
    HasSimplePoleResidueAt (fun s ↦ F₁ s - F₂ s) s₀ (R₁ - R₂) := by
  refine ⟨h₁.1.sub h₂.1, ?_⟩
  refine (h₁.2.sub h₂.2).congr fun s ↦ ?_
  ring

/-- Multiplying a function with simple-pole residue `R` at `s₀` by a function analytic at `s₀`
multiplies the residue by `G s₀`. -/
theorem hasSimplePoleResidueAt_mul_analyticAt {F G : ℂ → ℂ} {s₀ R : ℂ}
    (hF : HasSimplePoleResidueAt F s₀ R) (hG : AnalyticAt ℂ G s₀) :
    HasSimplePoleResidueAt (fun s ↦ F s * G s) s₀ (R * G s₀) := by
  refine ⟨hF.1.mul hG.meromorphicAt, ?_⟩
  have hG' : Tendsto G (𝓝[≠] s₀) (𝓝 (G s₀)) :=
    hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (hF.2.mul hG').congr fun s ↦ ?_
  ring

/-- Multiplying on the left by a function analytic at `s₀` multiplies the residue by `G s₀`. -/
theorem hasSimplePoleResidueAt_analyticAt_mul {G F : ℂ → ℂ} {s₀ R : ℂ}
    (hG : AnalyticAt ℂ G s₀) (hF : HasSimplePoleResidueAt F s₀ R) :
    HasSimplePoleResidueAt (fun s ↦ G s * F s) s₀ (G s₀ * R) := by
  simpa [mul_comm] using hasSimplePoleResidueAt_mul_analyticAt hF hG

/-- Dividing a function with simple-pole residue `R` at `s₀` by a function analytic and nonzero at
`s₀` divides the residue by `G s₀`. -/
theorem hasSimplePoleResidueAt_div_analyticAt {F G : ℂ → ℂ} {s₀ R : ℂ}
    (hF : HasSimplePoleResidueAt F s₀ R) (hG : AnalyticAt ℂ G s₀) (hG_ne : G s₀ ≠ 0) :
    HasSimplePoleResidueAt (fun s ↦ F s / G s) s₀ (R / G s₀) := by
  refine ⟨hF.1.div hG.meromorphicAt, ?_⟩
  have hG' : Tendsto G (𝓝[≠] s₀) (𝓝 (G s₀)) :=
    hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (hF.2.div hG' hG_ne).congr fun s ↦ ?_
  dsimp only [Pi.div_apply]
  ring

private theorem analyticAt_finset_prod_complex {ι : Type*} (S : Finset ι) {s₀ : ℂ}
    {f : ι → ℂ → ℂ} (hf : ∀ v ∈ S, AnalyticAt ℂ (f v) s₀) :
    AnalyticAt ℂ (fun s ↦ ∏ v ∈ S, f v s) s₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a t ha ih =>
    have hfun : (fun s ↦ ∏ v ∈ insert a t, f v s) = fun s ↦ f a s * ∏ v ∈ t, f v s := by
      ext s; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun v hv ↦ hf v (Finset.mem_insert_of_mem hv))

/-- Multiplying a function with simple-pole residue `R` at `s₀` by a finite product of functions
analytic at `s₀` multiplies the residue by `∏ v ∈ S, G v s₀`. -/
theorem hasSimplePoleResidueAt_mul_finset_prod_analyticAt {ι : Type*} (S : Finset ι)
    {F : ℂ → ℂ} {G : ι → ℂ → ℂ} {s₀ R : ℂ}
    (hF : HasSimplePoleResidueAt F s₀ R) (hG : ∀ v ∈ S, AnalyticAt ℂ (G v) s₀) :
    HasSimplePoleResidueAt (fun s ↦ F s * ∏ v ∈ S, G v s) s₀ (R * ∏ v ∈ S, G v s₀) :=
  hasSimplePoleResidueAt_mul_analyticAt hF (analyticAt_finset_prod_complex S hG)

/-- Congruence of `HasSimplePoleResidueAt` for functions agreeing on a punctured neighborhood of
`s₀`. -/
theorem hasSimplePoleResidueAt_congr {F₁ F₂ : ℂ → ℂ} {s₀ R : ℂ}
    (heq : ∀ᶠ s in 𝓝[≠] s₀, F₁ s = F₂ s) (h : HasSimplePoleResidueAt F₁ s₀ R) :
    HasSimplePoleResidueAt F₂ s₀ R := by
  refine ⟨h.1.congr heq, ?_⟩
  refine h.2.congr' ?_
  filter_upwards [heq] with s hs
  rw [hs]

/-- Non-degenerate complex affine substitution `s ↦ a * s + b` (`a ≠ 0`) rescales the
simple-pole residue by `a⁻¹`. -/
theorem hasSimplePoleResidueAt_comp_affine {F : ℂ → ℂ} {s₀ a b R : ℂ} (ha : a ≠ 0)
    (h : HasSimplePoleResidueAt F (a * s₀ + b) R) :
    HasSimplePoleResidueAt (fun s : ℂ ↦ F (a * s + b)) s₀ (R / a) := by
  have haff : AnalyticAt ℂ (fun s : ℂ ↦ a * s + b) s₀ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  refine ⟨MeromorphicAt.comp_analyticAt (f := F) h.1 haff, ?_⟩
  have hmap : Tendsto (fun s : ℂ ↦ a * s + b) (𝓝[≠] s₀) (𝓝[≠] (a * s₀ + b)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s : ℂ ↦ a * s + b) s₀ := haff.continuousAt
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs heq
      apply hs
      exact mul_left_cancel₀ ha (add_right_cancel heq)
  have hcomp := (h.2.comp hmap).const_mul a⁻¹
  rw [mul_comm a⁻¹ R, ← div_eq_mul_inv] at hcomp
  refine hcomp.congr fun s ↦ ?_
  dsimp only [Function.comp_apply]
  calc a⁻¹ * ((a * s + b - (a * s₀ + b)) * F (a * s + b))
      = (a⁻¹ * a) * ((s - s₀) * F (a * s + b)) := by ring
    _ = (s - s₀) * F (a * s + b) := by rw [inv_mul_cancel₀ ha, one_mul]

/-- Translation invariance of simple-pole residues under `s ↦ s + c`. -/
theorem hasSimplePoleResidueAt_comp_add_const {F : ℂ → ℂ} {s₀ c R : ℂ}
    (h : HasSimplePoleResidueAt F (s₀ + c) R) :
    HasSimplePoleResidueAt (fun s : ℂ ↦ F (s + c)) s₀ R := by
  have h' : HasSimplePoleResidueAt F (1 * s₀ + c) R := by simpa using h
  simpa using hasSimplePoleResidueAt_comp_affine one_ne_zero h'

/-- Punctured-neighborhood residue factorization: if `Z s = (F s / d s) * ∏ v ∈ S, G v s` on
`𝓝[≠] s₀`, `F` has simple-pole residue `R_F` at `s₀`, `d` is analytic and nonzero at `s₀`, and each
`G v` (`v ∈ S`) is analytic at `s₀`, then `Z` has simple-pole residue
`(R_F / d s₀) * ∏ v ∈ S, G v s₀` at `s₀`. -/
theorem hasSimplePoleResidueAt_div_mul_finset_prod {ι : Type*} (S : Finset ι)
    {Z F d : ℂ → ℂ} {G : ι → ℂ → ℂ} {s₀ R_F : ℂ}
    (hfac : ∀ᶠ s in 𝓝[≠] s₀, Z s = (F s / d s) * ∏ v ∈ S, G v s)
    (hF : HasSimplePoleResidueAt F s₀ R_F) (hd_an : AnalyticAt ℂ d s₀) (hd_ne : d s₀ ≠ 0)
    (hG_an : ∀ v ∈ S, AnalyticAt ℂ (G v) s₀) :
    HasSimplePoleResidueAt Z s₀ ((R_F / d s₀) * ∏ v ∈ S, G v s₀) := by
  have hquot : HasSimplePoleResidueAt (fun s ↦ F s / d s) s₀ (R_F / d s₀) :=
    hasSimplePoleResidueAt_div_analyticAt hF hd_an hd_ne
  have hrhs :
      HasSimplePoleResidueAt (fun s ↦ (F s / d s) * ∏ v ∈ S, G v s) s₀
        ((R_F / d s₀) * ∏ v ∈ S, G v s₀) :=
    hasSimplePoleResidueAt_mul_finset_prod_analyticAt S hquot hG_an
  exact hasSimplePoleResidueAt_congr (by filter_upwards [hfac] with s hs; exact hs.symm) hrhs

/-! ### Ground Witness and Sharpness Counterexample -/

private example :
    HasSimplePoleResidueAt (fun s : ℂ ↦ (2 : ℂ) / (s - 1)) 1 2 ∧
      meromorphicOrderAt (fun s : ℂ ↦ (2 : ℂ) / (s - 1)) 1 = -1 ∧
      TauCeti.Contour.residue (fun s : ℂ ↦ (2 : ℂ) / (s - 1)) 1 = 2 := by
  have hres := hasSimplePoleResidueAt_div_sub (1 : ℂ) (2 : ℂ)
  exact ⟨hres,
    hasSimplePoleResidueAt_meromorphicOrderAt_eq_neg_one hres (by norm_num),
    hasSimplePoleResidueAt_residue_eq hres⟩

private example :
    Tendsto (fun s : ℂ ↦ (s - 0) * (s⁻¹ + (s.re : ℂ))) (𝓝[≠] 0) (𝓝 1) ∧
      ¬ HasSimplePoleResidueAt (fun s : ℂ ↦ s⁻¹ + (s.re : ℂ)) 0 1 := by
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun s : ℂ ↦ (s - 0) * s⁻¹) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (hasSimplePoleResidueAt_inv_sub 0).2
    have h2 : Tendsto (fun s : ℂ ↦ (s - 0) * (s.re : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℂ ↦ (s - 0) * (s.re : ℂ)) 0 :=
        (continuousAt_id.sub continuousAt_const).mul
          (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [mul_add] using h1.add h2
  · refine not_hasSimplePoleResidueAt_of_not_meromorphicAt fun hm ↦ ?_
    have hm_re : MeromorphicAt (fun s : ℂ ↦ (s.re : ℂ)) 0 := by
      have hinv : MeromorphicAt (fun s : ℂ ↦ s⁻¹) 0 := analyticAt_id.meromorphicAt.fun_inv
      refine (hm.sub hinv).congr ?_
      filter_upwards with s
      simp
    have hdiff : DifferentiableAt ℂ (fun s : ℂ ↦ (s.re : ℂ)) 0 :=
      (hm_re.analyticAt
        (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt).differentiableAt
    have hsl := hdiff.hasDerivAt.tendsto_slope_zero
    have hreal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
    have himag : Tendsto (fun t : ℝ ↦ (t : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) 0 :=
          Complex.continuous_ofReal.continuousAt.mul continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
    have hlim1 : deriv (fun s : ℂ ↦ (s.re : ℂ)) 0 = 1 := by
      refine tendsto_nhds_unique (hsl.comp hreal) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [Complex.ofReal_ne_zero.mpr ht]
    have hlim0 : deriv (fun s : ℂ ↦ (s.re : ℂ)) 0 = 0 := by
      refine tendsto_nhds_unique (hsl.comp himag) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp
    rw [hlim0] at hlim1
    exact zero_ne_one hlim1

end PaperLib.Complex

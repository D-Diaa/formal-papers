/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.List.Forall2
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Inductive Top-Shift Elimination and Isobaric Strong Multiplicity One

Following H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
representations II*, Amer. J. Math. **103** (1981), §4, Theorem 4.4 (pp. 807–814), this module
formalizes complex-analytic continuation uniqueness across finite pole sets, exact pole-multiplicity
formulas for shifted Rankin–Selberg products at dominant real shifts, the inductive elimination of
top real shifts across arbitrary complex shift strata, an unconditional three-summand `GL₁` polar
witness, and a sharp boundary-zero counterexample on `Re(z) = 1`.

## Main declarations

- `IsobaricMultiplicityOne.TopShift.eqOn_compl_of_eqOn_rightHalfPlane`,
  `IsobaricMultiplicityOne.TopShift.eventuallyEq_nhdsNE_of_eqOn_rightHalfPlane`,
  `IsobaricMultiplicityOne.TopShift.meromorphicAt_iff_of_eqOn_rightHalfPlane`,
  `IsobaricMultiplicityOne.TopShift.meromorphicOrderAt_eq_of_eqOn_rightHalfPlane`
- `IsobaricMultiplicityOne.TopShift.IsRankinSelbergKernel`,
  `IsobaricMultiplicityOne.TopShift.shiftedProduct`,
  `IsobaricMultiplicityOne.TopShift.finShiftedProduct`,
  `IsobaricMultiplicityOne.TopShift.summandMultiplicity`,
  `IsobaricMultiplicityOne.TopShift.meromorphicOrderAt_shiftedRankinProduct_one`,
  `IsobaricMultiplicityOne.TopShift.meromorphicOrderAt_shiftedProduct_one_eq_neg_countP`
- `IsobaricMultiplicityOne.TopShift.exists_mem_max_re`,
  `IsobaricMultiplicityOne.TopShift.summandMultiplicity_eq_of_topShift_order_eq`,
  `IsobaricMultiplicityOne.TopShift.exists_perm_forall₂_of_topShift_order_eq_of_re_eq`,
  `IsobaricMultiplicityOne.TopShift.exists_perm_forall₂_of_shiftedProduct_meromorphicOrder_eq`,
  `IsobaricMultiplicityOne.TopShift.exists_perm_equiv_of_shiftedProduct_meromorphicOrder_eq`,
  `IsobaricMultiplicityOne.TopShift.perm_of_shiftedProduct_meromorphicOrder_eq`,
  `IsobaricMultiplicityOne.TopShift.exists_equiv_of_fin_isobaric_match`,
  `IsobaricMultiplicityOne.TopShift.exists_equiv_of_isobaric_rankinSelberg_eq`,
  `IsobaricMultiplicityOne.TopShift.exists_equiv_of_eqOn_rightHalfPlane`
- `IsobaricMultiplicityOne.TopShift.kroneckerPolarFactor`,
  `IsobaricMultiplicityOne.TopShift.gl1WitnessSummands`,
  `IsobaricMultiplicityOne.TopShift.flawedBoundaryFactor`,
  `IsobaricMultiplicityOne.TopShift.flawedSummandsLeft`,
  `IsobaricMultiplicityOne.TopShift.flawedSummandsRight`,
  `IsobaricMultiplicityOne.TopShift.shiftedProduct_flawedSummands_eq`,
  `IsobaricMultiplicityOne.TopShift.not_exists_equiv_flawedSummands`
-/

public section

namespace PaperLib.IsobaricMultiplicityOne.TopShift

/-! ### 1. Analytic continuation uniqueness across finite pole sets -/

private lemma one_lt_rank_real_complex : 1 < Module.rank ℝ ℂ := by
  rw [← Complex.basisOneI.mk_eq_rank'']
  simp

private lemma isPreconnected_compl_finset (P : Finset ℂ) :
    IsPreconnected (P : Set ℂ)ᶜ :=
  (P.finite_toSet.countable.isConnected_compl_of_one_lt_rank
    one_lt_rank_real_complex).isPreconnected

/-- Two functions `f g : ℂ → ℂ` analytic outside a finite set `P : Finset ℂ` that agree on an open
right half-plane `{z : ℂ | M < z.re}` agree at every point outside `P`. -/
theorem eqOn_compl_of_eqOn_rightHalfPlane {f g : ℂ → ℂ} (P : Finset ℂ)
    (hf : ∀ z ∉ P, AnalyticAt ℂ f z) (hg : ∀ z ∉ P, AnalyticAt ℂ g z)
    {M : ℝ} (hfg : Set.EqOn f g {z : ℂ | M < z.re}) :
    Set.EqOn f g (P : Set ℂ)ᶜ := by
  let x₀ : ℝ := max (M + 1) (1 + ∑ p ∈ P, ‖p‖)
  let w₀ : ℂ := (x₀ : ℂ)
  have hx₀_gt_M : M < x₀ := by
    have hle : M + 1 ≤ x₀ := le_max_left _ _
    linarith
  have hw₀_re : M < w₀.re := by
    simpa [w₀] using hx₀_gt_M
  have hw₀_notMem : w₀ ∈ (P : Set ℂ)ᶜ := by
    intro hw₀P
    have hw₀P' : w₀ ∈ P := hw₀P
    have hle_sum : ‖w₀‖ ≤ ∑ p ∈ P, ‖p‖ :=
      Finset.single_le_sum (fun p _ ↦ norm_nonneg p) hw₀P'
    have hsum_nonneg : 0 ≤ ∑ p ∈ P, ‖p‖ :=
      Finset.sum_nonneg (fun p _ ↦ norm_nonneg p)
    have hx₀_ge : 1 + ∑ p ∈ P, ‖p‖ ≤ x₀ := le_max_right _ _
    have hx₀_nonneg : 0 ≤ x₀ := by linarith
    have hnorm_w₀ : ‖w₀‖ = x₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx₀_nonneg]
    linarith
  have hopen_rhp : IsOpen {z : ℂ | M < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hev : f =ᶠ[nhds w₀] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | M < z.re}, hopen_rhp.mem_nhds hw₀_re, fun z hz ↦ hfg hz⟩
  have hf_nhd : AnalyticOnNhd ℂ f (P : Set ℂ)ᶜ := fun z hz ↦ hf z hz
  have hg_nhd : AnalyticOnNhd ℂ g (P : Set ℂ)ᶜ := fun z hz ↦ hg z hz
  exact hf_nhd.eqOn_of_preconnected_of_eventuallyEq hg_nhd
    (isPreconnected_compl_finset P) hw₀_notMem hev

/-- Two functions `f g : ℂ → ℂ` analytic outside a finite pole set `P : Finset ℂ` that agree on a
right half-plane `{z : ℂ | M < z.re}` agree eventually on the punctured neighborhood of every point
`z₀ : ℂ`. -/
theorem eventuallyEq_nhdsNE_of_eqOn_rightHalfPlane {f g : ℂ → ℂ} (P : Finset ℂ)
    (hf : ∀ z ∉ P, AnalyticAt ℂ f z) (hg : ∀ z ∉ P, AnalyticAt ℂ g z)
    {M : ℝ} (hfg : Set.EqOn f g {z : ℂ | M < z.re}) (z₀ : ℂ) :
    f =ᶠ[nhdsWithin z₀ {z₀}ᶜ] g := by
  classical
  have heq_compl : Set.EqOn f g (P : Set ℂ)ᶜ :=
    eqOn_compl_of_eqOn_rightHalfPlane P hf hg hfg
  have hclosed : IsClosed ((P.erase z₀ : Finset ℂ) : Set ℂ) :=
    (P.erase z₀).finite_toSet.isClosed
  have hz₀_mem : z₀ ∈ ((P.erase z₀ : Finset ℂ) : Set ℂ)ᶜ := by
    simp
  have hnhds : ((P.erase z₀ : Finset ℂ) : Set ℂ)ᶜ ∈ nhds z₀ :=
    hclosed.isOpen_compl.mem_nhds hz₀_mem
  have hnhdsNE : ((P.erase z₀ : Finset ℂ) : Set ℂ)ᶜ ∈ nhdsWithin z₀ {z₀}ᶜ :=
    nhdsWithin_le_nhds hnhds
  filter_upwards [hnhdsNE, self_mem_nhdsWithin] with z hz_erase hz_ne
  apply heq_compl
  intro hzP
  apply hz_erase
  exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hz_ne, hzP⟩)

/-- Meromorphicity at every `z₀ : ℂ` is preserved under right-half-plane agreement of functions
analytic outside a finite pole set `P : Finset ℂ`. -/
theorem meromorphicAt_iff_of_eqOn_rightHalfPlane {f g : ℂ → ℂ} (P : Finset ℂ)
    (hf : ∀ z ∉ P, AnalyticAt ℂ f z) (hg : ∀ z ∉ P, AnalyticAt ℂ g z)
    {M : ℝ} (hfg : Set.EqOn f g {z : ℂ | M < z.re}) (z₀ : ℂ) :
    MeromorphicAt f z₀ ↔ MeromorphicAt g z₀ := by
  have hev := eventuallyEq_nhdsNE_of_eqOn_rightHalfPlane P hf hg hfg z₀
  exact ⟨fun h ↦ h.congr hev, fun h ↦ h.congr hev.symm⟩

/-- Meromorphic continuation uniqueness of orders: if `f g : ℂ → ℂ` are analytic outside a finite
set `P : Finset ℂ` and agree on `{z : ℂ | M < z.re}`, then `meromorphicOrderAt f z₀` equals
`meromorphicOrderAt g z₀` for every `z₀ : ℂ`. -/
theorem meromorphicOrderAt_eq_of_eqOn_rightHalfPlane {f g : ℂ → ℂ} (P : Finset ℂ)
    (hf : ∀ z ∉ P, AnalyticAt ℂ f z) (hg : ∀ z ∉ P, AnalyticAt ℂ g z)
    {M : ℝ} (hfg : Set.EqOn f g {z : ℂ | M < z.re}) (z₀ : ℂ) :
    meromorphicOrderAt f z₀ = meromorphicOrderAt g z₀ :=
  meromorphicOrderAt_congr (eventuallyEq_nhdsNE_of_eqOn_rightHalfPlane P hf hg hfg z₀)

/-! ### 2. Rankin–Selberg polar kernels, shifted products, and pole multiplicity -/

/-- Predicate asserting that `L : Rep → Rep → ℂ → ℂ` satisfies the JPSS and Jacquet–Shalika
polar-and-nonvanishing axioms relative to `rel : Rep → Rep → Prop`: each `L τ π` is meromorphic on
`ℂ`, has a simple pole (`meromorphicOrderAt = -1`) at `z = 1` when `rel τ π`, and has order `0`
(holomorphic and nonvanishing) on `{z : ℂ | 1 ≤ z.re}` whenever `¬ (rel τ π ∧ z = 1)`. -/
@[expose]
def IsRankinSelbergKernel {Rep : Type*} (rel : Rep → Rep → Prop)
    (L : Rep → Rep → ℂ → ℂ) : Prop :=
  (∀ τ π : Rep, Meromorphic (L τ π)) ∧
    (∀ τ π : Rep, rel τ π → meromorphicOrderAt (L τ π) 1 = (-1 : ℤ)) ∧
    ∀ (τ π : Rep) (z : ℂ), 1 ≤ z.re → ¬ (rel τ π ∧ z = 1) →
      meromorphicOrderAt (L τ π) z = (0 : ℤ)

/-- Definitional equality for `IsRankinSelbergKernel`. -/
theorem isRankinSelbergKernel_def {Rep : Type*} (rel : Rep → Rep → Prop)
    (L : Rep → Rep → ℂ → ℂ) :
    IsRankinSelbergKernel rel L =
      ((∀ τ π : Rep, Meromorphic (L τ π)) ∧
        (∀ τ π : Rep, rel τ π → meromorphicOrderAt (L τ π) 1 = (-1 : ℤ)) ∧
        ∀ (τ π : Rep) (z : ℂ), 1 ≤ z.re → ¬ (rel τ π ∧ z = 1) →
          meromorphicOrderAt (L τ π) z = (0 : ℤ)) :=
  rfl

/-- Logical unfolding equivalence for `IsRankinSelbergKernel`. -/
@[grind =]
theorem isRankinSelbergKernel_iff {Rep : Type*} {rel : Rep → Rep → Prop}
    {L : Rep → Rep → ℂ → ℂ} :
    IsRankinSelbergKernel rel L ↔
      (∀ τ π : Rep, Meromorphic (L τ π)) ∧
        (∀ τ π : Rep, rel τ π → meromorphicOrderAt (L τ π) 1 = (-1 : ℤ)) ∧
        ∀ (τ π : Rep) (z : ℂ), 1 ≤ z.re → ¬ (rel τ π ∧ z = 1) →
          meromorphicOrderAt (L τ π) z = (0 : ℤ) :=
  Iff.rfl

/-- Global meromorphicity of `L τ π` extracted from `IsRankinSelbergKernel`. -/
theorem IsRankinSelbergKernel.meromorphic {Rep : Type*} {rel : Rep → Rep → Prop}
    {L : Rep → Rep → ℂ → ℂ} (h : IsRankinSelbergKernel rel L) (τ π : Rep) :
    Meromorphic (L τ π) :=
  h.1 τ π

/-- Pointwise meromorphicity of `L τ π` at `z : ℂ` extracted from `IsRankinSelbergKernel`. -/
theorem IsRankinSelbergKernel.meromorphicAt {Rep : Type*} {rel : Rep → Rep → Prop}
    {L : Rep → Rep → ℂ → ℂ} (h : IsRankinSelbergKernel rel L) (τ π : Rep) (z : ℂ) :
    MeromorphicAt (L τ π) z :=
  h.1 τ π z

/-- Simple pole (`meromorphicOrderAt = -1`) at `z = 1` when `rel τ π`. -/
theorem IsRankinSelbergKernel.meromorphicOrderAt_one_of_rel {Rep : Type*}
    {rel : Rep → Rep → Prop} {L : Rep → Rep → ℂ → ℂ}
    (h : IsRankinSelbergKernel rel L) {τ π : Rep} (hrel : rel τ π) :
    meromorphicOrderAt (L τ π) 1 = (-1 : ℤ) :=
  h.2.1 τ π hrel

/-- Order `0` on `{z : ℂ | 1 ≤ z.re}` away from the diagonal simple pole `rel τ π ∧ z = 1`. -/
theorem IsRankinSelbergKernel.meromorphicOrderAt_eq_zero {Rep : Type*}
    {rel : Rep → Rep → Prop} {L : Rep → Rep → ℂ → ℂ}
    (h : IsRankinSelbergKernel rel L) {τ π : Rep} {z : ℂ}
    (hre : 1 ≤ z.re) (hnot : ¬ (rel τ π ∧ z = 1)) :
    meromorphicOrderAt (L τ π) z = (0 : ℤ) :=
  h.2.2 τ π z hre hnot

/-- Centered shifted Rankin–Selberg product `(summands.map fun p ↦ L τ p.1 (z + (w - p.2))).prod`
associated to a list `summands : List (Rep × ℂ)` and a test pair `(τ, w) : Rep × ℂ`. -/
@[expose]
def shiftedProduct {Rep : Type*} (L : Rep → Rep → ℂ → ℂ)
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ) (z : ℂ) : ℂ :=
  (summands.map fun p ↦ L τ p.1 (z + (w - p.2))).prod

/-- Definitional unfolding of `shiftedProduct`. -/
theorem shiftedProduct_def {Rep : Type*} (L : Rep → Rep → ℂ → ℂ)
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ) :
    shiftedProduct L summands τ w =
      fun z ↦ (summands.map fun p ↦ L τ p.1 (z + (w - p.2))).prod :=
  rfl

/-- `shiftedProduct` on the empty summand list evaluates to `1`. -/
@[simp, grind =]
theorem shiftedProduct_nil {Rep : Type*} (L : Rep → Rep → ℂ → ℂ)
    (τ : Rep) (w z : ℂ) :
    shiftedProduct L [] τ w z = 1 :=
  rfl

/-- `shiftedProduct` on a `cons` list splits off the leading shifted factor. -/
@[simp, grind =]
theorem shiftedProduct_cons {Rep : Type*} (L : Rep → Rep → ℂ → ℂ)
    (p : Rep × ℂ) (summands : List (Rep × ℂ)) (τ : Rep) (w z : ℂ) :
    shiftedProduct L (p :: summands) τ w z =
      L τ p.1 (z + (w - p.2)) * shiftedProduct L summands τ w z := by
  simp [shiftedProduct]

/-- `shiftedProduct` converts list concatenation into pointwise multiplication. -/
@[simp]
theorem shiftedProduct_append {Rep : Type*} (L : Rep → Rep → ℂ → ℂ)
    (s₁ s₂ : List (Rep × ℂ)) (τ : Rep) (w z : ℂ) :
    shiftedProduct L (s₁ ++ s₂) τ w z =
      shiftedProduct L s₁ τ w z * shiftedProduct L s₂ τ w z := by
  simp [shiftedProduct, List.map_append, List.prod_append]

/-- Uncentered indexed shifted product `∏ i : Fin r, L τ (π i) (z - s i)`. -/
@[expose]
def finShiftedProduct {Rep : Type*} {r : ℕ} (L : Rep → Rep → ℂ → ℂ)
    (π : Fin r → Rep) (s : Fin r → ℂ) (τ : Rep) (z : ℂ) : ℂ :=
  ∏ i : Fin r, L τ (π i) (z - s i)

/-- Definitional unfolding of `finShiftedProduct`. -/
theorem finShiftedProduct_def {Rep : Type*} {r : ℕ} (L : Rep → Rep → ℂ → ℂ)
    (π : Fin r → Rep) (s : Fin r → ℂ) (τ : Rep) :
    finShiftedProduct L π s τ = fun z ↦ ∏ i : Fin r, L τ (π i) (z - s i) :=
  rfl

/-- Pointwise evaluation of `finShiftedProduct`. -/
@[simp, grind =]
theorem finShiftedProduct_apply {Rep : Type*} {r : ℕ} (L : Rep → Rep → ℂ → ℂ)
    (π : Fin r → Rep) (s : Fin r → ℂ) (τ : Rep) (z : ℂ) :
    finShiftedProduct L π s τ z = ∏ i : Fin r, L τ (π i) (z - s i) :=
  rfl

/-- Evaluating `shiftedProduct` on `List.ofFn (fun i ↦ (π i, s i))` agrees with translating
`finShiftedProduct` by `w`. -/
theorem shiftedProduct_ofFn {Rep : Type*} {r : ℕ} (L : Rep → Rep → ℂ → ℂ)
    (π : Fin r → Rep) (s : Fin r → ℂ) (τ : Rep) (w z : ℂ) :
    shiftedProduct L (List.ofFn fun i : Fin r ↦ (π i, s i)) τ w z =
      finShiftedProduct L π s τ (z + w) := by
  rw [shiftedProduct, List.map_ofFn, finShiftedProduct]
  have hfn :
      ((fun p : Rep × ℂ ↦ L τ p.1 (z + (w - p.2))) ∘ fun i : Fin r ↦ (π i, s i)) =
        fun i : Fin r ↦ L τ (π i) (z + w - s i) := by
    funext i
    simp [add_sub_assoc]
  rw [hfn, Fin.prod_ofFn]

/-- Exact multiplicity of a shifted summand `(τ, w)` up to `rel` inside `summands`. -/
@[expose]
noncomputable def summandMultiplicity {Rep : Type*} (rel : Rep → Rep → Prop)
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ) : ℕ :=
  summands.countP fun p ↦ @decide (rel τ p.1 ∧ p.2 = w) (Classical.propDecidable _)

/-- Definitional unfolding of `summandMultiplicity`. -/
theorem summandMultiplicity_def {Rep : Type*} (rel : Rep → Rep → Prop)
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ) :
    summandMultiplicity rel summands τ w =
      summands.countP fun p ↦ @decide (rel τ p.1 ∧ p.2 = w) (Classical.propDecidable _) :=
  rfl

/-- Multiplicity in the empty list is `0`. -/
@[simp, grind =]
theorem summandMultiplicity_nil {Rep : Type*} (rel : Rep → Rep → Prop)
    (τ : Rep) (w : ℂ) :
    summandMultiplicity rel [] τ w = 0 :=
  rfl

/-- Cons-step for `summandMultiplicity` when the head matches `(τ, w)` up to `rel`. -/
theorem summandMultiplicity_cons_of_match {Rep : Type*} {rel : Rep → Rep → Prop}
    {p : Rep × ℂ} {summands : List (Rep × ℂ)} {τ : Rep} {w : ℂ}
    (h : rel τ p.1 ∧ p.2 = w) :
    summandMultiplicity rel (p :: summands) τ w =
      summandMultiplicity rel summands τ w + 1 := by
  simp [summandMultiplicity, h]

/-- Cons-step for `summandMultiplicity` when the head does not match `(τ, w)` up to `rel`. -/
theorem summandMultiplicity_cons_of_not_match {Rep : Type*} {rel : Rep → Rep → Prop}
    {p : Rep × ℂ} {summands : List (Rep × ℂ)} {τ : Rep} {w : ℂ}
    (h : ¬ (rel τ p.1 ∧ p.2 = w)) :
    summandMultiplicity rel (p :: summands) τ w =
      summandMultiplicity rel summands τ w := by
  simp [summandMultiplicity, h]

/-- `summandMultiplicity` is additive across list concatenation. -/
@[simp]
theorem summandMultiplicity_append {Rep : Type*} (rel : Rep → Rep → Prop)
    (s₁ s₂ : List (Rep × ℂ)) (τ : Rep) (w : ℂ) :
    summandMultiplicity rel (s₁ ++ s₂) τ w =
      summandMultiplicity rel s₁ τ w + summandMultiplicity rel s₂ τ w := by
  simp [summandMultiplicity, List.countP_append]

/-- Pointwise meromorphicity of `shiftedProduct L summands τ w` at every `z : ℂ`. -/
theorem meromorphicAt_shiftedProduct {Rep : Type*} {L : Rep → Rep → ℂ → ℂ}
    (hmero : ∀ τ π : Rep, Meromorphic (L τ π))
    (summands : List (Rep × ℂ)) (τ : Rep) (w z : ℂ) :
    MeromorphicAt (shiftedProduct L summands τ w) z := by
  induction summands with
  | nil =>
    have hfn : shiftedProduct L [] τ w = fun _ ↦ (1 : ℂ) := rfl
    rw [hfn]
    exact MeromorphicAt.const 1 z
  | cons p rest ih =>
    have hfn :
        shiftedProduct L (p :: rest) τ w =
          (fun u ↦ L τ p.1 (u + (w - p.2))) * shiftedProduct L rest τ w := by
      funext u
      exact shiftedProduct_cons L p rest τ w u
    rw [hfn]
    have han : AnalyticAt ℂ (fun u : ℂ ↦ u + (w - p.2)) z :=
      analyticAt_id.add analyticAt_const
    have hhead : MeromorphicAt (fun u ↦ L τ p.1 (u + (w - p.2))) z :=
      MeromorphicAt.comp_analyticAt (f := L τ p.1) (g := fun u : ℂ ↦ u + (w - p.2))
        (hmero τ p.1 (z + (w - p.2))) han
    exact hhead.mul ih

/-- Global meromorphicity of `shiftedProduct L summands τ w` on `ℂ`. -/
theorem meromorphic_shiftedProduct {Rep : Type*} {L : Rep → Rep → ℂ → ℂ}
    (hmero : ∀ τ π : Rep, Meromorphic (L τ π))
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ) :
    Meromorphic (shiftedProduct L summands τ w) :=
  fun z ↦ meromorphicAt_shiftedProduct hmero summands τ w z

/-- Cons-step additivity of `meromorphicOrderAt` for `shiftedProduct` at any `z : ℂ`. -/
theorem meromorphicOrderAt_shiftedProduct_cons {Rep : Type*} {L : Rep → Rep → ℂ → ℂ}
    (hmero : ∀ τ π : Rep, Meromorphic (L τ π))
    (p : Rep × ℂ) (summands : List (Rep × ℂ)) (τ : Rep) (w z : ℂ) :
    meromorphicOrderAt (shiftedProduct L (p :: summands) τ w) z =
      meromorphicOrderAt (L τ p.1) (z + (w - p.2)) +
        meromorphicOrderAt (shiftedProduct L summands τ w) z := by
  have hfn :
      shiftedProduct L (p :: summands) τ w =
        (fun u ↦ L τ p.1 (u + (w - p.2))) * shiftedProduct L summands τ w := by
    funext u
    exact shiftedProduct_cons L p summands τ w u
  have han : AnalyticAt ℂ (fun u : ℂ ↦ u + (w - p.2)) z :=
    analyticAt_id.add analyticAt_const
  have hhead : MeromorphicAt (fun u ↦ L τ p.1 (u + (w - p.2))) z :=
    MeromorphicAt.comp_analyticAt (f := L τ p.1) (g := fun u : ℂ ↦ u + (w - p.2))
      (hmero τ p.1 (z + (w - p.2))) han
  have htail : MeromorphicAt (shiftedProduct L summands τ w) z :=
    meromorphicAt_shiftedProduct hmero summands τ w z
  rw [hfn, meromorphicOrderAt_mul hhead htail,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]

/-- Append additivity of `meromorphicOrderAt` for `shiftedProduct` at any `z : ℂ`. -/
theorem meromorphicOrderAt_shiftedProduct_append {Rep : Type*} {L : Rep → Rep → ℂ → ℂ}
    (hmero : ∀ τ π : Rep, Meromorphic (L τ π))
    (s₁ s₂ : List (Rep × ℂ)) (τ : Rep) (w z : ℂ) :
    meromorphicOrderAt (shiftedProduct L (s₁ ++ s₂) τ w) z =
      meromorphicOrderAt (shiftedProduct L s₁ τ w) z +
        meromorphicOrderAt (shiftedProduct L s₂ τ w) z := by
  have hfn :
      shiftedProduct L (s₁ ++ s₂) τ w =
        shiftedProduct L s₁ τ w * shiftedProduct L s₂ τ w := by
    funext u
    exact shiftedProduct_append L s₁ s₂ τ w u
  rw [hfn]
  exact meromorphicOrderAt_mul
    (meromorphicAt_shiftedProduct hmero s₁ τ w z)
    (meromorphicAt_shiftedProduct hmero s₂ τ w z)

/-- `shiftedProduct` is invariant as a function on `ℂ` under permutations of `summands`. -/
theorem shiftedProduct_perm_eq {Rep : Type*} (L : Rep → Rep → ℂ → ℂ)
    {s₁ s₂ : List (Rep × ℂ)} (hperm : s₁.Perm s₂) (τ : Rep) (w : ℂ) :
    shiftedProduct L s₁ τ w = shiftedProduct L s₂ τ w := by
  funext z
  exact (hperm.map fun p ↦ L τ p.1 (z + (w - p.2))).prod_eq

/-- Every factor `L τ π` of a `RankinSelbergKernel` has finite meromorphic order (`≠ ⊤`) at every
point `z : ℂ` (in particular, `L τ π` never vanishes identically on a neighborhood of any point). -/
theorem meromorphicOrderAt_ne_top_of_kernel {Rep : Type*} {rel : Rep → Rep → Prop}
    {L : Rep → Rep → ℂ → ℂ} (hL : IsRankinSelbergKernel rel L) (τ π : Rep) (z : ℂ) :
    meromorphicOrderAt (L τ π) z ≠ ⊤ := by
  have htwo_re : (1 : ℝ) ≤ (2 : ℂ).re := by norm_num
  have htwo_ne : ¬ (rel τ π ∧ (2 : ℂ) = 1) := by
    rintro ⟨_, h21⟩
    norm_num at h21
  have htwo_ord : meromorphicOrderAt (L τ π) 2 = (0 : ℤ) :=
    hL.meromorphicOrderAt_eq_zero htwo_re htwo_ne
  have htwo_ne_top : meromorphicOrderAt (L τ π) 2 ≠ ⊤ := by
    rw [htwo_ord]
    exact WithTop.coe_ne_top
  exact (hL.meromorphic τ π).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ (2 : ℂ)) (Set.mem_univ z) htwo_ne_top

/-- Positivity characterization of `summandMultiplicity`. -/
theorem summandMultiplicity_pos_iff {Rep : Type*} {rel : Rep → Rep → Prop}
    {summands : List (Rep × ℂ)} {τ : Rep} {w : ℂ} :
    0 < summandMultiplicity rel summands τ w ↔
      ∃ p ∈ summands, rel τ p.1 ∧ p.2 = w := by
  rw [summandMultiplicity, List.countP_pos_iff]
  simp

/-- Permutation invariance of `summandMultiplicity`. -/
theorem summandMultiplicity_perm_eq {Rep : Type*} (rel : Rep → Rep → Prop)
    {s₁ s₂ : List (Rep × ℂ)} (hperm : s₁.Perm s₂) (τ : Rep) (w : ℂ) :
    summandMultiplicity rel s₁ τ w = summandMultiplicity rel s₂ τ w :=
  hperm.countP_eq _

/-- Equivalence-class invariance of `summandMultiplicity` in the test representation `τ`. -/
theorem summandMultiplicity_congr_left {Rep : Type*} {rel : Rep → Rep → Prop}
    (hequiv : Equivalence rel) (summands : List (Rep × ℂ)) {τ₁ τ₂ : Rep}
    (hτ : rel τ₁ τ₂) (w : ℂ) :
    summandMultiplicity rel summands τ₁ w = summandMultiplicity rel summands τ₂ w := by
  induction summands with
  | nil => rfl
  | cons p rest ih =>
    by_cases hm : rel τ₁ p.1 ∧ p.2 = w
    · have hm₂ : rel τ₂ p.1 ∧ p.2 = w := ⟨hequiv.trans (hequiv.symm hτ) hm.1, hm.2⟩
      rw [summandMultiplicity_cons_of_match hm, summandMultiplicity_cons_of_match hm₂, ih]
    · have hm₂ : ¬ (rel τ₂ p.1 ∧ p.2 = w) := by
        rintro ⟨hr₂, hw⟩
        exact hm ⟨hequiv.trans hτ hr₂, hw⟩
      rw [summandMultiplicity_cons_of_not_match hm, summandMultiplicity_cons_of_not_match hm₂, ih]

/-- Exact pole-multiplicity formula at a dominant real shift: if `L` satisfies the JPSS simple-pole
and Jacquet–Shalika `Re(z) ≥ 1` order-zero hypotheses and `∀ p ∈ summands, p.2.re ≤ w.re`, then
`meromorphicOrderAt (shiftedProduct L summands τ w) 1 = - (summandMultiplicity rel summands τ w)`.
-/
theorem meromorphicOrderAt_shiftedRankinProduct_one {Rep : Type*}
    (rel : Rep → Rep → Prop) (L : Rep → Rep → ℂ → ℂ)
    (hmero : ∀ τ π : Rep, Meromorphic (L τ π))
    (hpole : ∀ τ π : Rep, rel τ π → meromorphicOrderAt (L τ π) 1 = (-1 : ℤ))
    (hzero : ∀ (τ π : Rep) (z : ℂ), 1 ≤ z.re → ¬ (rel τ π ∧ z = 1) →
      meromorphicOrderAt (L τ π) z = (0 : ℤ))
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ)
    (hdom : ∀ p ∈ summands, p.2.re ≤ w.re) :
    meromorphicOrderAt (shiftedProduct L summands τ w) 1 =
      ((- (summandMultiplicity rel summands τ w : ℤ)) : ℤ) := by
  induction summands with
  | nil =>
    have hfn : shiftedProduct L [] τ w = fun _ ↦ (1 : ℂ) := rfl
    rw [hfn, summandMultiplicity_nil, meromorphicOrderAt_const]
    simp
  | cons p rest ih =>
    have hp_le : p.2.re ≤ w.re := hdom p List.mem_cons_self
    have hrest_dom : ∀ q ∈ rest, q.2.re ≤ w.re :=
      fun q hq ↦ hdom q (List.mem_cons_of_mem p hq)
    rw [meromorphicOrderAt_shiftedProduct_cons hmero p rest τ w 1, ih hrest_dom]
    have hre_ge : 1 ≤ (1 + (w - p.2)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re]
      linarith
    by_cases hm : rel τ p.1 ∧ p.2 = w
    · have hz_eq : (1 : ℂ) + (w - p.2) = 1 := by
        rw [hm.2, sub_self, add_zero]
      rw [hz_eq, hpole τ p.1 hm.1, summandMultiplicity_cons_of_match hm, ← WithTop.coe_add]
      congr 1
      omega
    · have hnot_pole : ¬ (rel τ p.1 ∧ (1 : ℂ) + (w - p.2) = 1) := by
        rintro ⟨hrel_p, hz_one⟩
        have hsub : p.2 = w := by linear_combination -hz_one
        exact hm ⟨hrel_p, hsub⟩
      rw [hzero τ p.1 (1 + (w - p.2)) hre_ge hnot_pole,
        summandMultiplicity_cons_of_not_match hm, ← WithTop.coe_add]
      congr 1
      omega

/-- Decidable `List.countP` formulation of `meromorphicOrderAt_shiftedRankinProduct_one`. -/
theorem meromorphicOrderAt_shiftedProduct_one_eq_neg_countP {Rep : Type*}
    (rel : Rep → Rep → Prop) (L : Rep → Rep → ℂ → ℂ)
    (hmero : ∀ τ π : Rep, Meromorphic (L τ π))
    (hpole : ∀ τ π : Rep, rel τ π → meromorphicOrderAt (L τ π) 1 = (-1 : ℤ))
    (hzero : ∀ (τ π : Rep) (z : ℂ), 1 ≤ z.re → ¬ (rel τ π ∧ z = 1) →
      meromorphicOrderAt (L τ π) z = (0 : ℤ))
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ)
    [DecidablePred fun p : Rep × ℂ ↦ rel τ p.1 ∧ p.2 = w]
    (hdom : ∀ p ∈ summands, p.2.re ≤ w.re) :
    meromorphicOrderAt (shiftedProduct L summands τ w) 1 =
      ((- (summands.countP (fun p ↦ decide (rel τ p.1 ∧ p.2 = w)) : ℤ)) : ℤ) := by
  rw [meromorphicOrderAt_shiftedRankinProduct_one rel L hmero hpole hzero summands τ w hdom]
  have hcnt :
      summandMultiplicity rel summands τ w =
        summands.countP (fun p ↦ decide (rel τ p.1 ∧ p.2 = w)) := by
    rw [summandMultiplicity]
    congr 1
    funext p
    by_cases hp : rel τ p.1 ∧ p.2 = w
    · simp [hp]
    · simp [hp]
  rw [hcnt]

/-- Bundled `IsRankinSelbergKernel` wrapper for `meromorphicOrderAt_shiftedRankinProduct_one`. -/
theorem IsRankinSelbergKernel.meromorphicOrderAt_shiftedProduct_one {Rep : Type*}
    {rel : Rep → Rep → Prop} {L : Rep → Rep → ℂ → ℂ}
    (hL : IsRankinSelbergKernel rel L)
    (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ)
    (hdom : ∀ p ∈ summands, p.2.re ≤ w.re) :
    meromorphicOrderAt (shiftedProduct L summands τ w) 1 =
      ((- (summandMultiplicity rel summands τ w : ℤ)) : ℤ) :=
  meromorphicOrderAt_shiftedRankinProduct_one rel L hL.1 hL.2.1 hL.2.2 summands τ w hdom

/-! ### 3. Inductive top-shift elimination and isobaric strong multiplicity one -/

private lemma withTop_int_add_left_cancel {c x y : WithTop ℤ} (hc : c ≠ ⊤)
    (h : c + x = c + y) : x = y := by
  obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.mp hc
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe n =>
      rw [WithTop.add_top, ← WithTop.coe_add] at h
      exact absurd h.symm WithTop.coe_ne_top
  | coe k =>
    cases y with
    | top =>
      rw [WithTop.add_top, ← WithTop.coe_add] at h
      exact absurd h WithTop.coe_ne_top
    | coe n =>
      rw [← WithTop.coe_add, ← WithTop.coe_add] at h
      have hmn : m + k = m + n := WithTop.coe_inj.mp h
      exact congrArg WithTop.some (add_left_cancel hmn)

/-- Every nonempty finite list of shifted summands attains a maximum real shift `max_p p.2.re`. -/
theorem exists_mem_max_re {Rep : Type*} {summands : List (Rep × ℂ)}
    (hne : summands ≠ []) :
    ∃ p₀ ∈ summands, ∀ p ∈ summands, p.2.re ≤ p₀.2.re := by
  induction summands with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨a, List.mem_singleton_self a, ?_⟩
      intro p hp
      rw [List.mem_singleton.mp hp]
    | cons b tail =>
      obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := ih (List.cons_ne_nil b tail)
      rcases le_total a.2.re p₀.2.re with hle | hge
      · refine ⟨p₀, List.mem_cons_of_mem a hp₀_mem, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp_rest
        · exact hle
        · exact hp₀_max p hp_rest
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp_rest
        · exact le_rfl
        · exact le_trans (hp₀_max p hp_rest) hge

/-- Matching `meromorphicOrderAt · 1` at a dominant real shift `(τ, w)` forces equal summand
multiplicities `summandMultiplicity rel summands₁ τ w = summandMultiplicity rel summands₂ τ w`. -/
theorem summandMultiplicity_eq_of_topShift_order_eq {Rep : Type*}
    {rel : Rep → Rep → Prop} {L : Rep → Rep → ℂ → ℂ}
    (hL : IsRankinSelbergKernel rel L)
    {summands₁ summands₂ : List (Rep × ℂ)} {τ : Rep} {w : ℂ}
    (hdom₁ : ∀ p ∈ summands₁, p.2.re ≤ w.re)
    (hdom₂ : ∀ q ∈ summands₂, q.2.re ≤ w.re)
    (hord : meromorphicOrderAt (shiftedProduct L summands₁ τ w) 1 =
      meromorphicOrderAt (shiftedProduct L summands₂ τ w) 1) :
    summandMultiplicity rel summands₁ τ w = summandMultiplicity rel summands₂ τ w := by
  rw [hL.meromorphicOrderAt_shiftedProduct_one summands₁ τ w hdom₁,
    hL.meromorphicOrderAt_shiftedProduct_one summands₂ τ w hdom₂] at hord
  have hint : - (summandMultiplicity rel summands₁ τ w : ℤ) =
      - (summandMultiplicity rel summands₂ τ w : ℤ) :=
    WithTop.coe_inj.mp hord
  omega

/-- Single-stratum (tempered / unitary-axis) elimination: when all shifts in `summands₁` and
`summands₂` share a common real part `σ₀ : ℝ`, dominant-shift order equality at `z = 1` alone
yields a permutation of `summands₁` matching `summands₂` entrywise under `rel` and shift equality
(without requiring `rel`-invariance of `L` inside the critical strip). -/
theorem exists_perm_forall₂_of_topShift_order_eq_of_re_eq {Rep : Type*}
    {rel : Rep → Rep → Prop} (hequiv : Equivalence rel)
    {L : Rep → Rep → ℂ → ℂ} (hL : IsRankinSelbergKernel rel L)
    {σ₀ : ℝ} {summands₁ summands₂ : List (Rep × ℂ)}
    (hre₁ : ∀ p ∈ summands₁, p.2.re = σ₀)
    (hre₂ : ∀ q ∈ summands₂, q.2.re = σ₀)
    (hord : ∀ (τ : Rep) (w : ℂ),
      (∀ p ∈ summands₁, p.2.re ≤ w.re) →
      (∀ q ∈ summands₂, q.2.re ≤ w.re) →
      meromorphicOrderAt (shiftedProduct L summands₁ τ w) 1 =
        meromorphicOrderAt (shiftedProduct L summands₂ τ w) 1) :
    ∃ s' : List (Rep × ℂ),
      summands₁.Perm s' ∧
        List.Forall₂ (fun p q ↦ rel p.1 q.1 ∧ p.2 = q.2) s' summands₂ := by
  induction summands₁ generalizing summands₂ with
  | nil =>
    cases summands₂ with
    | nil =>
      exact ⟨[], List.Perm.nil, List.Forall₂.nil⟩
    | cons q rest₂ =>
      have hq_re : q.2.re = σ₀ := hre₂ q List.mem_cons_self
      have hdom₁ : ∀ p ∈ ([] : List (Rep × ℂ)), p.2.re ≤ q.2.re := by simp
      have hdom₂ : ∀ r ∈ q :: rest₂, r.2.re ≤ q.2.re := by
        intro r hr
        rw [hre₂ r hr, hq_re]
      have hmult := summandMultiplicity_eq_of_topShift_order_eq hL hdom₁ hdom₂
        (hord q.1 q.2 hdom₁ hdom₂)
      have hpos : 0 < summandMultiplicity rel (q :: rest₂) q.1 q.2 :=
        summandMultiplicity_pos_iff.mpr ⟨q, List.mem_cons_self, hequiv.refl q.1, rfl⟩
      rw [summandMultiplicity_nil] at hmult
      omega
  | cons p₁ rest₁ ih =>
    have hp₁_re : p₁.2.re = σ₀ := hre₁ p₁ List.mem_cons_self
    have hdom₁ : ∀ p ∈ p₁ :: rest₁, p.2.re ≤ p₁.2.re := by
      intro p hp
      rw [hre₁ p hp, hp₁_re]
    have hdom₂ : ∀ q ∈ summands₂, q.2.re ≤ p₁.2.re := by
      intro q hq
      rw [hre₂ q hq, hp₁_re]
    have hmult := summandMultiplicity_eq_of_topShift_order_eq hL hdom₁ hdom₂
      (hord p₁.1 p₁.2 hdom₁ hdom₂)
    have hpos₁ : 0 < summandMultiplicity rel (p₁ :: rest₁) p₁.1 p₁.2 :=
      summandMultiplicity_pos_iff.mpr ⟨p₁, List.mem_cons_self, hequiv.refl p₁.1, rfl⟩
    have hpos₂ : 0 < summandMultiplicity rel summands₂ p₁.1 p₁.2 := by omega
    obtain ⟨p₂, hp₂_mem, hp₁₂_rel, hp₂_snd⟩ := summandMultiplicity_pos_iff.mp hpos₂
    obtain ⟨a₂, b₂, rfl⟩ := List.mem_iff_append.mp hp₂_mem
    have hperm₂ : (a₂ ++ p₂ :: b₂).Perm (p₂ :: (a₂ ++ b₂)) := List.perm_middle
    have hre₁' : ∀ p ∈ rest₁, p.2.re = σ₀ :=
      fun p hp ↦ hre₁ p (List.mem_cons_of_mem p₁ hp)
    have hre₂' : ∀ q ∈ a₂ ++ b₂, q.2.re = σ₀ := by
      intro q hq
      apply hre₂ q
      rcases List.mem_append.mp hq with hqa | hqb
      · exact List.mem_append_left _ hqa
      · exact List.mem_append_right _ (List.mem_cons_of_mem p₂ hqb)
    have hord' : ∀ (τ : Rep) (w : ℂ),
        (∀ p ∈ rest₁, p.2.re ≤ w.re) →
        (∀ q ∈ a₂ ++ b₂, q.2.re ≤ w.re) →
        meromorphicOrderAt (shiftedProduct L rest₁ τ w) 1 =
          meromorphicOrderAt (shiftedProduct L (a₂ ++ b₂) τ w) 1 := by
      intro τ w hd₁ hd₂
      by_cases hw : σ₀ ≤ w.re
      · have hd_full₁ : ∀ p ∈ p₁ :: rest₁, p.2.re ≤ w.re := by
          intro p hp
          rw [hre₁ p hp]
          exact hw
        have hd_full₂ : ∀ q ∈ a₂ ++ p₂ :: b₂, q.2.re ≤ w.re := by
          intro q hq
          rw [hre₂ q hq]
          exact hw
        have heq_full := hord τ w hd_full₁ hd_full₂
        rw [shiftedProduct_perm_eq L hperm₂ τ w,
          meromorphicOrderAt_shiftedProduct_cons hL.1,
          meromorphicOrderAt_shiftedProduct_cons hL.1] at heq_full
        have hhead_eq :
            meromorphicOrderAt (L τ p₁.1) (1 + (w - p₁.2)) =
              meromorphicOrderAt (L τ p₂.1) (1 + (w - p₂.2)) := by
          rw [hp₂_snd]
          have hre_z : 1 ≤ (1 + (w - p₁.2)).re := by
            simp only [Complex.add_re, Complex.one_re, Complex.sub_re, hp₁_re]
            linarith
          by_cases hpole_case : rel τ p₁.1 ∧ (1 : ℂ) + (w - p₁.2) = 1
          · have hpole_case₂ : rel τ p₂.1 ∧ (1 : ℂ) + (w - p₁.2) = 1 :=
              ⟨hequiv.trans hpole_case.1 hp₁₂_rel, hpole_case.2⟩
            rw [hpole_case.2, hL.meromorphicOrderAt_one_of_rel hpole_case.1,
              hL.meromorphicOrderAt_one_of_rel hpole_case₂.1]
          · have hpole_case₂ : ¬ (rel τ p₂.1 ∧ (1 : ℂ) + (w - p₁.2) = 1) := by
              rintro ⟨hr₂, hz⟩
              exact hpole_case ⟨hequiv.trans hr₂ (hequiv.symm hp₁₂_rel), hz⟩
            rw [hL.meromorphicOrderAt_eq_zero hre_z hpole_case,
              hL.meromorphicOrderAt_eq_zero hre_z hpole_case₂]
        rw [hhead_eq] at heq_full
        exact withTop_int_add_left_cancel
          (meromorphicOrderAt_ne_top_of_kernel hL τ p₂.1 (1 + (w - p₂.2))) heq_full
      · cases rest₁ with
        | nil =>
          cases h₂_eq : a₂ ++ b₂ with
          | nil => rfl
          | cons r₀ tail₂ =>
            have hr₀_re : r₀.2.re = σ₀ := hre₂' r₀ (h₂_eq ▸ List.mem_cons_self)
            have hr₀_le : r₀.2.re ≤ w.re := hd₂ r₀ (h₂_eq ▸ List.mem_cons_self)
            linarith
        | cons r₀ tail₁ =>
          have hr₀_re : r₀.2.re = σ₀ := hre₁' r₀ List.mem_cons_self
          have hr₀_le : r₀.2.re ≤ w.re := hd₁ r₀ List.mem_cons_self
          linarith
    obtain ⟨s'_rest, hperm_rest, hrel_rest⟩ := ih hre₁' hre₂' hord'
    let l₁ := List.take a₂.length s'_rest
    let l₂ := List.drop a₂.length s'_rest
    have hl_split : l₁ ++ l₂ = s'_rest := List.take_append_drop a₂.length s'_rest
    have hl₁_rel : List.Forall₂ (fun p q ↦ rel p.1 q.1 ∧ p.2 = q.2) l₁ a₂ :=
      List.forall₂_take_append s'_rest a₂ b₂ hrel_rest
    have hl₂_rel : List.Forall₂ (fun p q ↦ rel p.1 q.1 ∧ p.2 = q.2) l₂ b₂ :=
      List.forall₂_drop_append s'_rest a₂ b₂ hrel_rest
    refine ⟨l₁ ++ p₁ :: l₂, ?_, ?_⟩
    · have hp_cons : (p₁ :: rest₁).Perm (p₁ :: (l₁ ++ l₂)) := by
        rw [hl_split]
        exact hperm_rest.cons p₁
      exact hp_cons.trans List.perm_middle.symm
    · exact List.rel_append hl₁_rel
        (List.Forall₂.cons ⟨hp₁₂_rel, hp₂_snd.symm⟩ hl₂_rel)

private def liftFinEquiv {n m : ℕ} (σ : Fin n ≃ Fin m) : Fin (n + 1) ≃ Fin (m + 1) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv := Fin.cases rfl (fun k ↦ by simp)
  right_inv := Fin.cases rfl (fun k ↦ by simp)

private lemma exists_permFinEquiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[σ i] := by
  induction h with
  | nil => exact ⟨Equiv.refl (Fin 0), fun i ↦ Fin.elim0 i⟩
  | cons _ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨liftFinEquiv σ, Fin.cases rfl (fun k ↦ hσ k)⟩
  | swap x y l =>
    let i₀ : Fin (l.length + 2) := ⟨0, Nat.zero_lt_succ _⟩
    let i₁ : Fin (l.length + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    refine ⟨Equiv.swap i₀ i₁, Fin.cases ?_ (Fin.cases ?_ ?_)⟩
    · change (y :: x :: l)[i₀] = (x :: y :: l)[Equiv.swap i₀ i₁ i₀]
      rw [Equiv.swap_apply_left i₀ i₁]
      rfl
    · change (y :: x :: l)[i₁] = (x :: y :: l)[Equiv.swap i₀ i₁ i₁]
      rw [Equiv.swap_apply_right i₀ i₁]
      rfl
    · intro k
      have hne₀ : k.succ.succ ≠ i₀ := fun h0 ↦ Nat.succ_ne_zero _ (congrArg Fin.val h0)
      have hne₁ : k.succ.succ ≠ i₁ := by
        intro h1
        have hv : k.val + 2 = 1 := congrArg Fin.val h1
        omega
      change (y :: x :: l)[k.succ.succ] = (x :: y :: l)[Equiv.swap i₀ i₁ k.succ.succ]
      rw [Equiv.swap_apply_of_ne_of_ne hne₀ hne₁]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁
    obtain ⟨σ₂, hσ₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₁ i).trans (hσ₂ (σ₁ i))⟩

private lemma exists_perm_forall₂_aux {Rep : Type*}
    {rel : Rep → Rep → Prop} (hequiv : Equivalence rel)
    {L : Rep → Rep → ℂ → ℂ} (hL : IsRankinSelbergKernel rel L)
    (hrel_ord : ∀ (τ π₁ π₂ : Rep) (z : ℂ), rel π₁ π₂ →
      meromorphicOrderAt (L τ π₁) z = meromorphicOrderAt (L τ π₂) z) :
    ∀ (n : ℕ) (summands₁ summands₂ : List (Rep × ℂ)),
      summands₁.length + summands₂.length = n →
      (∀ (τ : Rep) (w : ℂ),
        meromorphicOrderAt (shiftedProduct L summands₁ τ w) 1 =
          meromorphicOrderAt (shiftedProduct L summands₂ τ w) 1) →
      ∃ s' : List (Rep × ℂ),
        summands₁.Perm s' ∧
          List.Forall₂ (fun p q ↦ rel p.1 q.1 ∧ p.2 = q.2) s' summands₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro summands₁ summands₂ hlen hord
    by_cases hempty : summands₁ ++ summands₂ = []
    · have hs₁ : summands₁ = [] := (List.append_eq_nil_iff.mp hempty).1
      have hs₂ : summands₂ = [] := (List.append_eq_nil_iff.mp hempty).2
      subst hs₁
      subst hs₂
      exact ⟨[], List.Perm.nil, List.Forall₂.nil⟩
    · obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := exists_mem_max_re hempty
      have hdom₁ : ∀ p ∈ summands₁, p.2.re ≤ p₀.2.re :=
        fun p hp ↦ hp₀_max p (List.mem_append_left _ hp)
      have hdom₂ : ∀ q ∈ summands₂, q.2.re ≤ p₀.2.re :=
        fun q hq ↦ hp₀_max q (List.mem_append_right _ hq)
      have hmult := summandMultiplicity_eq_of_topShift_order_eq hL hdom₁ hdom₂
        (hord p₀.1 p₀.2)
      have hpos_both :
          0 < summandMultiplicity rel summands₁ p₀.1 p₀.2 ∧
            0 < summandMultiplicity rel summands₂ p₀.1 p₀.2 := by
        rcases List.mem_append.mp hp₀_mem with hm₁ | hm₂
        · have hp₁ : 0 < summandMultiplicity rel summands₁ p₀.1 p₀.2 :=
            summandMultiplicity_pos_iff.mpr ⟨p₀, hm₁, hequiv.refl p₀.1, rfl⟩
          exact ⟨hp₁, hmult ▸ hp₁⟩
        · have hp₂ : 0 < summandMultiplicity rel summands₂ p₀.1 p₀.2 :=
            summandMultiplicity_pos_iff.mpr ⟨p₀, hm₂, hequiv.refl p₀.1, rfl⟩
          exact ⟨hmult.symm ▸ hp₂, hp₂⟩
      obtain ⟨p₁, hp₁_mem, hp₁_rel, hp₁_snd⟩ := summandMultiplicity_pos_iff.mp hpos_both.1
      obtain ⟨p₂, hp₂_mem, hp₂_rel, hp₂_snd⟩ := summandMultiplicity_pos_iff.mp hpos_both.2
      have hp₁₂_rel : rel p₁.1 p₂.1 := hequiv.trans (hequiv.symm hp₁_rel) hp₂_rel
      have hp₁₂_snd : p₁.2 = p₂.2 := hp₁_snd.trans hp₂_snd.symm
      obtain ⟨a₁, b₁, rfl⟩ := List.mem_iff_append.mp hp₁_mem
      obtain ⟨a₂, b₂, rfl⟩ := List.mem_iff_append.mp hp₂_mem
      let rest₁ := a₁ ++ b₁
      let rest₂ := a₂ ++ b₂
      have hperm₁ : (a₁ ++ p₁ :: b₁).Perm (p₁ :: rest₁) := List.perm_middle
      have hperm₂ : (a₂ ++ p₂ :: b₂).Perm (p₂ :: rest₂) := List.perm_middle
      have hlen_lt : rest₁.length + rest₂.length < n := by
        have hl₁ : (a₁ ++ p₁ :: b₁).length = rest₁.length + 1 := by
          simp [rest₁]
          omega
        have hl₂ : (a₂ ++ p₂ :: b₂).length = rest₂.length + 1 := by
          simp [rest₂]
          omega
        omega
      have hord_rest : ∀ (τ : Rep) (w : ℂ),
          meromorphicOrderAt (shiftedProduct L rest₁ τ w) 1 =
            meromorphicOrderAt (shiftedProduct L rest₂ τ w) 1 := by
        intro τ w
        have heq := hord τ w
        rw [shiftedProduct_perm_eq L hperm₁ τ w, shiftedProduct_perm_eq L hperm₂ τ w,
          meromorphicOrderAt_shiftedProduct_cons hL.1,
          meromorphicOrderAt_shiftedProduct_cons hL.1] at heq
        have hhead_eq :
            meromorphicOrderAt (L τ p₁.1) (1 + (w - p₁.2)) =
              meromorphicOrderAt (L τ p₂.1) (1 + (w - p₂.2)) := by
          rw [hp₁₂_snd]
          exact hrel_ord τ p₁.1 p₂.1 (1 + (w - p₂.2)) hp₁₂_rel
        rw [hhead_eq] at heq
        exact withTop_int_add_left_cancel
          (meromorphicOrderAt_ne_top_of_kernel hL τ p₂.1 (1 + (w - p₂.2))) heq
      obtain ⟨s'_rest, hperm_rest, hrel_rest⟩ :=
        ih (rest₁.length + rest₂.length) hlen_lt rest₁ rest₂ rfl hord_rest
      let l₁ := List.take a₂.length s'_rest
      let l₂ := List.drop a₂.length s'_rest
      have hl_split : l₁ ++ l₂ = s'_rest := List.take_append_drop a₂.length s'_rest
      have hl₁_rel : List.Forall₂ (fun p q ↦ rel p.1 q.1 ∧ p.2 = q.2) l₁ a₂ :=
        List.forall₂_take_append s'_rest a₂ b₂ hrel_rest
      have hl₂_rel : List.Forall₂ (fun p q ↦ rel p.1 q.1 ∧ p.2 = q.2) l₂ b₂ :=
        List.forall₂_drop_append s'_rest a₂ b₂ hrel_rest
      refine ⟨l₁ ++ p₁ :: l₂, ?_, ?_⟩
      · have hp_cons : (p₁ :: rest₁).Perm (p₁ :: (l₁ ++ l₂)) := by
          rw [hl_split]
          exact hperm_rest.cons p₁
        exact hperm₁.trans (hp_cons.trans List.perm_middle.symm)
      · exact List.rel_append hl₁_rel
          (List.Forall₂.cons ⟨hp₁₂_rel, hp₁₂_snd⟩ hl₂_rel)

/-- Master inductive top-shift elimination (`List.Perm` + `List.Forall₂` form): if `L` is a
Rankin–Selberg polar kernel whose meromorphic orders are invariant under `rel` in the second
representation argument, and `shiftedProduct L summands₁ τ w` and `shiftedProduct L summands₂ τ w`
have equal meromorphic order at `1` for all `(τ, w)`, then `summands₁` permutes onto a list aligned
entrywise with `summands₂` up to `rel` and shift equality. -/
theorem exists_perm_forall₂_of_shiftedProduct_meromorphicOrder_eq {Rep : Type*}
    {rel : Rep → Rep → Prop} (hequiv : Equivalence rel)
    {L : Rep → Rep → ℂ → ℂ} (hL : IsRankinSelbergKernel rel L)
    (hrel_ord : ∀ (τ π₁ π₂ : Rep) (z : ℂ), rel π₁ π₂ →
      meromorphicOrderAt (L τ π₁) z = meromorphicOrderAt (L τ π₂) z)
    {summands₁ summands₂ : List (Rep × ℂ)}
    (hord : ∀ (τ : Rep) (w : ℂ),
      meromorphicOrderAt (shiftedProduct L summands₁ τ w) 1 =
        meromorphicOrderAt (shiftedProduct L summands₂ τ w) 1) :
    ∃ s' : List (Rep × ℂ),
      summands₁.Perm s' ∧
        List.Forall₂ (fun p q ↦ rel p.1 q.1 ∧ p.2 = q.2) s' summands₂ :=
  exists_perm_forall₂_aux hequiv hL hrel_ord (summands₁.length + summands₂.length)
    summands₁ summands₂ rfl hord

/-- Master inductive top-shift elimination (`Fin`-bijection form): equality of meromorphic orders
at `1` of `shiftedProduct L summands₁ τ w` and `shiftedProduct L summands₂ τ w` across `(τ, w)`
forces `summands₁.length = summands₂.length` and an explicit bijection
`σ : Fin summands₁.length ≃ Fin summands₂.length` matching representations up to `rel` and shifts
up to equality. -/
theorem exists_perm_equiv_of_shiftedProduct_meromorphicOrder_eq {Rep : Type*}
    {rel : Rep → Rep → Prop} (hequiv : Equivalence rel)
    {L : Rep → Rep → ℂ → ℂ} (hL : IsRankinSelbergKernel rel L)
    (hrel_ord : ∀ (τ π₁ π₂ : Rep) (z : ℂ), rel π₁ π₂ →
      meromorphicOrderAt (L τ π₁) z = meromorphicOrderAt (L τ π₂) z)
    {summands₁ summands₂ : List (Rep × ℂ)}
    (hord : ∀ (τ : Rep) (w : ℂ),
      meromorphicOrderAt (shiftedProduct L summands₁ τ w) 1 =
        meromorphicOrderAt (shiftedProduct L summands₂ τ w) 1) :
    summands₁.length = summands₂.length ∧
      ∃ σ : Fin summands₁.length ≃ Fin summands₂.length,
        ∀ i : Fin summands₁.length,
          rel (summands₁[i]).1 (summands₂[σ i]).1 ∧
            (summands₁[i]).2 = (summands₂[σ i]).2 := by
  obtain ⟨s', hperm, hrel₂⟩ :=
    exists_perm_forall₂_of_shiftedProduct_meromorphicOrder_eq hequiv hL hrel_ord hord
  have hlen_s' : s'.length = summands₂.length := hrel₂.length_eq
  have hlen_tot : summands₁.length = summands₂.length := hperm.length_eq.trans hlen_s'
  obtain ⟨σ₀, hσ₀⟩ := exists_permFinEquiv hperm
  let σ : Fin summands₁.length ≃ Fin summands₂.length := σ₀.trans (finCongr hlen_s')
  refine ⟨hlen_tot, σ, ?_⟩
  intro i
  have heq_i : summands₁[i] = s'[σ₀ i] := hσ₀ i
  have hlt₂ : (σ₀ i).val < summands₂.length := hlen_s' ▸ (σ₀ i).isLt
  have hget := hrel₂.get (σ₀ i).isLt hlt₂
  have hidx₂ : (⟨(σ₀ i).val, hlt₂⟩ : Fin summands₂.length) = σ i := Fin.ext rfl
  rw [hidx₂] at hget
  have hget_eq : s'.get (σ₀ i) = s'[σ₀ i] := rfl
  have hget_eq₂ : summands₂.get (σ i) = summands₂[σ i] := rfl
  rw [hget_eq, hget_eq₂, ← heq_i] at hget
  exact hget

/-- Specialization of `exists_perm_forall₂_of_shiftedProduct_meromorphicOrder_eq` when `rel` is
equality `Eq`: `summands₁.Perm summands₂` holds unconditionally with no auxiliary `rel`-invariance
hypothesis. -/
theorem perm_of_shiftedProduct_meromorphicOrder_eq {Rep : Type*}
    {L : Rep → Rep → ℂ → ℂ} (hL : IsRankinSelbergKernel Eq L)
    {summands₁ summands₂ : List (Rep × ℂ)}
    (hord : ∀ (τ : Rep) (w : ℂ),
      meromorphicOrderAt (shiftedProduct L summands₁ τ w) 1 =
        meromorphicOrderAt (shiftedProduct L summands₂ τ w) 1) :
    summands₁.Perm summands₂ := by
  have heq : Equivalence (Eq : Rep → Rep → Prop) := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  have hrel_ord : ∀ (τ π₁ π₂ : Rep) (z : ℂ), π₁ = π₂ →
      meromorphicOrderAt (L τ π₁) z = meromorphicOrderAt (L τ π₂) z := by
    rintro τ π₁ _ z rfl
    rfl
  obtain ⟨s', hperm, hrel₂⟩ :=
    exists_perm_forall₂_of_shiftedProduct_meromorphicOrder_eq heq hL hrel_ord hord
  have hs'_eq : s' = summands₂ := by
    apply List.ext_get hrel₂.length_eq
    intro n hn₁ hn₂
    exact Prod.ext (hrel₂.get hn₁ hn₂).1 (hrel₂.get hn₁ hn₂).2
  rwa [hs'_eq] at hperm

/-- Indexed `Fin r₁` / `Fin r₂` form of top-shift elimination under meromorphic-order `rel`
invariance. -/
theorem exists_equiv_of_fin_isobaric_match {Rep : Type*} {r₁ r₂ : ℕ}
    {rel : Rep → Rep → Prop} (hequiv : Equivalence rel)
    {L : Rep → Rep → ℂ → ℂ} (hL : IsRankinSelbergKernel rel L)
    (hrel_ord : ∀ (τ π₁ π₂ : Rep) (z : ℂ), rel π₁ π₂ →
      meromorphicOrderAt (L τ π₁) z = meromorphicOrderAt (L τ π₂) z)
    {π₁ : Fin r₁ → Rep} {s₁ : Fin r₁ → ℂ}
    {π₂ : Fin r₂ → Rep} {s₂ : Fin r₂ → ℂ}
    (hord : ∀ (τ : Rep) (w : ℂ),
      meromorphicOrderAt (shiftedProduct L (List.ofFn fun i ↦ (π₁ i, s₁ i)) τ w) 1 =
        meromorphicOrderAt (shiftedProduct L (List.ofFn fun j ↦ (π₂ j, s₂ j)) τ w) 1) :
    ∃ σ : Fin r₁ ≃ Fin r₂, ∀ i : Fin r₁, rel (π₁ i) (π₂ (σ i)) ∧ s₁ i = s₂ (σ i) := by
  let l₁ := List.ofFn fun i : Fin r₁ ↦ (π₁ i, s₁ i)
  let l₂ := List.ofFn fun j : Fin r₂ ↦ (π₂ j, s₂ j)
  obtain ⟨_, σ₀, hσ₀⟩ :=
    exists_perm_equiv_of_shiftedProduct_meromorphicOrder_eq hequiv hL hrel_ord hord
  have hl₁ : l₁.length = r₁ := List.length_ofFn
  have hl₂ : l₂.length = r₂ := List.length_ofFn
  let σ : Fin r₁ ≃ Fin r₂ := (finCongr hl₁.symm).trans (σ₀.trans (finCongr hl₂))
  refine ⟨σ, ?_⟩
  intro i
  let idx₁ : Fin l₁.length := finCongr hl₁.symm i
  have hi := hσ₀ idx₁
  have hget₁ : l₁[idx₁] = (π₁ i, s₁ i) := by
    simp [l₁, idx₁]
  have hget₂ : l₂[σ₀ idx₁] = (π₂ (σ i), s₂ (σ i)) := by
    change (List.ofFn fun j : Fin r₂ ↦ (π₂ j, s₂ j))[σ₀ idx₁] =
      (π₂ ⟨(σ₀ idx₁).val, _⟩, s₂ ⟨(σ₀ idx₁).val, _⟩)
    simp
  rw [hget₁, hget₂] at hi
  exact hi

/-- Isobaric Strong Multiplicity One (`Fin r₁ ≃ Fin r₂` form) for Rankin–Selberg polar kernels
invariant under `rel` (`rel π₁ π₂ → L τ π₁ = L τ π₂`). -/
theorem exists_equiv_of_isobaric_rankinSelberg_eq {Rep : Type*} {r₁ r₂ : ℕ}
    {rel : Rep → Rep → Prop} (hequiv : Equivalence rel)
    {L : Rep → Rep → ℂ → ℂ} (hL : IsRankinSelbergKernel rel L)
    (hrel_eq : ∀ (τ π₁ π₂ : Rep), rel π₁ π₂ → L τ π₁ = L τ π₂)
    {π₁ : Fin r₁ → Rep} {s₁ : Fin r₁ → ℂ}
    {π₂ : Fin r₂ → Rep} {s₂ : Fin r₂ → ℂ}
    (hord : ∀ (τ : Rep) (w : ℂ),
      meromorphicOrderAt (fun z ↦ finShiftedProduct L π₁ s₁ τ (z + w)) 1 =
        meromorphicOrderAt (fun z ↦ finShiftedProduct L π₂ s₂ τ (z + w)) 1) :
    ∃ σ : Fin r₁ ≃ Fin r₂, ∀ i : Fin r₁, rel (π₁ i) (π₂ (σ i)) ∧ s₁ i = s₂ (σ i) := by
  have hrel_ord : ∀ (τ πa πb : Rep) (z : ℂ), rel πa πb →
      meromorphicOrderAt (L τ πa) z = meromorphicOrderAt (L τ πb) z := by
    intro τ πa πb z hr
    rw [hrel_eq τ πa πb hr]
  apply exists_equiv_of_fin_isobaric_match hequiv hL hrel_ord
  intro τ w
  have hfn₁ :
      shiftedProduct L (List.ofFn fun i ↦ (π₁ i, s₁ i)) τ w =
        fun z ↦ finShiftedProduct L π₁ s₁ τ (z + w) :=
    funext (shiftedProduct_ofFn L π₁ s₁ τ w)
  have hfn₂ :
      shiftedProduct L (List.ofFn fun j ↦ (π₂ j, s₂ j)) τ w =
        fun z ↦ finShiftedProduct L π₂ s₂ τ (z + w) :=
    funext (shiftedProduct_ofFn L π₂ s₂ τ w)
  rw [hfn₁, hfn₂]
  exact hord τ w

/-- If each factor `L τ p.1` in `summands` is analytic outside a finite pole set on `ℂ`, then
`shiftedProduct L summands τ w` is analytic outside a finite pole set on `ℂ`. -/
theorem exists_finset_analyticAt_shiftedProduct {Rep : Type*}
    (L : Rep → Rep → ℂ → ℂ) (summands : List (Rep × ℂ)) (τ : Rep) (w : ℂ)
    (han : ∀ p ∈ summands, ∃ P : Finset ℂ, ∀ z ∉ P, AnalyticAt ℂ (L τ p.1) z) :
    ∃ Q : Finset ℂ, ∀ z ∉ Q, AnalyticAt ℂ (shiftedProduct L summands τ w) z := by
  classical
  induction summands with
  | nil =>
    refine ⟨∅, ?_⟩
    intro z _
    have hfn : shiftedProduct L [] τ w = fun _ ↦ (1 : ℂ) := rfl
    rw [hfn]
    exact analyticAt_const
  | cons p rest ih =>
    obtain ⟨P₁, hP₁⟩ := han p List.mem_cons_self
    obtain ⟨Q₂, hQ₂⟩ := ih (fun q hq ↦ han q (List.mem_cons_of_mem p hq))
    let Q := (P₁.image fun u ↦ u - (w - p.2)) ∪ Q₂
    refine ⟨Q, ?_⟩
    intro z hzQ
    have hz_not_img : z ∉ P₁.image (fun u ↦ u - (w - p.2)) :=
      fun h ↦ hzQ (Finset.mem_union_left Q₂ h)
    have hz_not_Q₂ : z ∉ Q₂ :=
      fun h ↦ hzQ (Finset.mem_union_right _ h)
    have hshift_not_P₁ : z + (w - p.2) ∉ P₁ := by
      intro hmem
      apply hz_not_img
      refine Finset.mem_image.mpr ⟨z + (w - p.2), hmem, ?_⟩
      ring
    have hfn :
        shiftedProduct L (p :: rest) τ w =
          (fun u ↦ L τ p.1 (u + (w - p.2))) * shiftedProduct L rest τ w :=
      funext (shiftedProduct_cons L p rest τ w)
    rw [hfn]
    have hg_an : AnalyticAt ℂ (fun u : ℂ ↦ u + (w - p.2)) z :=
      analyticAt_id.add analyticAt_const
    have hhead : AnalyticAt ℂ ((L τ p.1) ∘ (fun u : ℂ ↦ u + (w - p.2))) z :=
      AnalyticAt.comp (hP₁ (z + (w - p.2)) hshift_not_P₁) hg_an
    exact hhead.mul (hQ₂ z hz_not_Q₂)

/-- End-to-end Isobaric Strong Multiplicity One from right-half-plane Euler-product agreement: if
each `L τ π` is analytic outside a finite pole set, satisfies `IsRankinSelbergKernel rel L` and
`rel`-invariance, and for every `τ : Rep` the shifted products `finShiftedProduct L π₁ s₁ τ` and
`finShiftedProduct L π₂ s₂ τ` agree on some right half-plane `{z : ℂ | M < z.re}`, then there
exists `σ : Fin r₁ ≃ Fin r₂` matching `(π₁ i, s₁ i)` with `(π₂ (σ i), s₂ (σ i))` up to `rel`. -/
theorem exists_equiv_of_eqOn_rightHalfPlane {Rep : Type*} {r₁ r₂ : ℕ}
    {rel : Rep → Rep → Prop} (hequiv : Equivalence rel)
    {L : Rep → Rep → ℂ → ℂ} (hL : IsRankinSelbergKernel rel L)
    (han : ∀ τ π : Rep, ∃ P : Finset ℂ, ∀ z ∉ P, AnalyticAt ℂ (L τ π) z)
    (hrel_eq : ∀ (τ π₁ π₂ : Rep), rel π₁ π₂ → L τ π₁ = L τ π₂)
    {π₁ : Fin r₁ → Rep} {s₁ : Fin r₁ → ℂ}
    {π₂ : Fin r₂ → Rep} {s₂ : Fin r₂ → ℂ}
    (hrhp : ∀ τ : Rep, ∃ M : ℝ,
      Set.EqOn (finShiftedProduct L π₁ s₁ τ) (finShiftedProduct L π₂ s₂ τ)
        {z : ℂ | M < z.re}) :
    ∃ σ : Fin r₁ ≃ Fin r₂, ∀ i : Fin r₁, rel (π₁ i) (π₂ (σ i)) ∧ s₁ i = s₂ (σ i) := by
  classical
  apply exists_equiv_of_isobaric_rankinSelberg_eq hequiv hL hrel_eq
  intro τ w
  let l₁ := List.ofFn fun i : Fin r₁ ↦ (π₁ i, s₁ i)
  let l₂ := List.ofFn fun j : Fin r₂ ↦ (π₂ j, s₂ j)
  obtain ⟨Q₁, hQ₁⟩ := exists_finset_analyticAt_shiftedProduct L l₁ τ w
    (fun p _ ↦ han τ p.1)
  obtain ⟨Q₂, hQ₂⟩ := exists_finset_analyticAt_shiftedProduct L l₂ τ w
    (fun q _ ↦ han τ q.1)
  obtain ⟨M, hM⟩ := hrhp τ
  have hfn₁ : shiftedProduct L l₁ τ w = fun z ↦ finShiftedProduct L π₁ s₁ τ (z + w) :=
    funext (shiftedProduct_ofFn L π₁ s₁ τ w)
  have hfn₂ : shiftedProduct L l₂ τ w = fun z ↦ finShiftedProduct L π₂ s₂ τ (z + w) :=
    funext (shiftedProduct_ofFn L π₂ s₂ τ w)
  rw [← hfn₁, ← hfn₂]
  refine meromorphicOrderAt_eq_of_eqOn_rightHalfPlane (Q₁ ∪ Q₂)
    (fun z hz ↦ hQ₁ z (fun h ↦ hz (Finset.mem_union_left Q₂ h)))
    (fun z hz ↦ hQ₂ z (fun h ↦ hz (Finset.mem_union_right Q₁ h)))
    (M := M - w.re) ?_ 1
  intro z hz
  rw [hfn₁, hfn₂]
  apply hM
  change M - w.re < z.re at hz
  change M < (z + w).re
  rw [Complex.add_re]
  linarith

/-! ### 4. Unconditional `GL₁` polar witness and `Re(z) = 1` boundary-zero sharpness -/

private lemma meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (han : AnalyticAt ℂ f z) (hne : f z ≠ 0) :
    meromorphicOrderAt f z = (0 : ℤ) := by
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne, ENat.map_zero]
  rfl

/-- Canonical diagonal polar Rankin–Selberg kernel `(z - 1)⁻¹` on matching characters `χ₁ = χ₂`
and `1` on distinct characters `χ₁ ≠ χ₂`. -/
@[expose]
noncomputable def kroneckerPolarFactor {α : Type*} [DecidableEq α]
    (χ₁ χ₂ : α) (z : ℂ) : ℂ :=
  if χ₁ = χ₂ then (z - 1)⁻¹ else 1

/-- Definitional unfolding of `kroneckerPolarFactor`. -/
theorem kroneckerPolarFactor_def {α : Type*} [DecidableEq α] (χ₁ χ₂ : α) (z : ℂ) :
    kroneckerPolarFactor χ₁ χ₂ z = if χ₁ = χ₂ then (z - 1)⁻¹ else 1 :=
  rfl

/-- Diagonal evaluation of `kroneckerPolarFactor`: `(z - 1)⁻¹`. -/
@[simp, grind =]
theorem kroneckerPolarFactor_self {α : Type*} [DecidableEq α] (χ : α) (z : ℂ) :
    kroneckerPolarFactor χ χ z = (z - 1)⁻¹ := by
  simp [kroneckerPolarFactor]

/-- Off-diagonal evaluation of `kroneckerPolarFactor`: `1`. -/
@[simp, grind =]
theorem kroneckerPolarFactor_of_ne {α : Type*} [DecidableEq α] {χ₁ χ₂ : α}
    (hne : χ₁ ≠ χ₂) (z : ℂ) :
    kroneckerPolarFactor χ₁ χ₂ z = 1 := by
  simp [kroneckerPolarFactor, hne]

/-- `kroneckerPolarFactor χ₁ χ₂` is complex-analytic outside `({1} : Finset ℂ)`. -/
theorem analyticAt_kroneckerPolarFactor {α : Type*} [DecidableEq α]
    (χ₁ χ₂ : α) {z : ℂ} (hz : z ∉ ({1} : Finset ℂ)) :
    AnalyticAt ℂ (kroneckerPolarFactor χ₁ χ₂) z := by
  have hzne : z ≠ 1 := by simpa using hz
  by_cases hχ : χ₁ = χ₂
  · subst hχ
    rw [funext (kroneckerPolarFactor_self χ₁)]
    exact (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hzne)
  · rw [funext (kroneckerPolarFactor_of_ne hχ)]
    exact analyticAt_const

/-- Unconditional producer: `kroneckerPolarFactor` satisfies `IsRankinSelbergKernel Eq` on any
type `α` with `[DecidableEq α]`. -/
theorem isRankinSelbergKernel_kroneckerPolarFactor {α : Type*} [DecidableEq α] :
    IsRankinSelbergKernel (Eq : α → α → Prop) kroneckerPolarFactor := by
  refine ⟨fun χ₁ χ₂ ↦ ?_, fun χ₁ χ₂ hχ ↦ ?_, fun χ₁ χ₂ z _ hnot ↦ ?_⟩
  · by_cases hχ : χ₁ = χ₂
    · subst hχ
      rw [funext (kroneckerPolarFactor_self χ₁)]
      exact (Meromorphic.id.sub (Meromorphic.const 1)).inv
    · rw [funext (kroneckerPolarFactor_of_ne hχ)]
      exact Meromorphic.const 1
  · subst hχ
    have hfn : kroneckerPolarFactor χ₁ χ₁ = (fun w : ℂ ↦ w - 1)⁻¹ :=
      funext (kroneckerPolarFactor_self χ₁)
    rw [hfn, meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
    rfl
  · by_cases hχ : χ₁ = χ₂
    · subst hχ
      have hzne : z ≠ 1 := fun hz ↦ hnot ⟨rfl, hz⟩
      have hz_not : z ∉ ({1} : Finset ℂ) := by simpa using hzne
      have han : AnalyticAt ℂ (kroneckerPolarFactor χ₁ χ₁) z :=
        analyticAt_kroneckerPolarFactor χ₁ χ₁ hz_not
      have hne : kroneckerPolarFactor χ₁ χ₁ z ≠ 0 := by
        rw [kroneckerPolarFactor_self]
        exact inv_ne_zero (sub_ne_zero.mpr hzne)
      exact meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero han hne
    · rw [funext (kroneckerPolarFactor_of_ne hχ), meromorphicOrderAt_const]
      simp

/-- Non-tautology witness: the constant kernel `1` fails `IsRankinSelbergKernel Eq` on any
inhabited carrier `α`. -/
theorem not_isRankinSelbergKernel_const_one {α : Type*} [Nonempty α] :
    ¬ IsRankinSelbergKernel (Eq : α → α → Prop) (fun _ _ _ ↦ (1 : ℂ)) := by
  intro h
  obtain ⟨χ⟩ := ‹Nonempty α›
  have hord := h.meromorphicOrderAt_one_of_rel (rfl : χ = χ)
  rw [meromorphicOrderAt_const] at hord
  simp at hord

/-- Concrete three-summand `GL₁` isobaric configuration on `Fin 3` with distinct real shifts
`{2, -1}` and distinct imaginary parts `{1, 0, -1}`. -/
@[expose]
noncomputable def gl1WitnessSummands : List (Fin 3 × ℂ) :=
  [(0, 2 + Complex.I), (1, -1), (0, 2 - Complex.I)]

/-- Definitional unfolding of `gl1WitnessSummands`. -/
theorem gl1WitnessSummands_def :
    gl1WitnessSummands = [(0, 2 + Complex.I), (1, -1), (0, 2 - Complex.I)] :=
  rfl

/-- At the dominant shift `(0, 2 + I)`, `shiftedProduct kroneckerPolarFactor gl1WitnessSummands`
has a simple pole (`meromorphicOrderAt = -1`) at `z = 1`. -/
theorem meromorphicOrderAt_gl1WitnessSummands_top :
    meromorphicOrderAt
        (shiftedProduct kroneckerPolarFactor gl1WitnessSummands 0 (2 + Complex.I)) 1 =
      (-1 : ℤ) := by
  have hdom : ∀ p ∈ gl1WitnessSummands, p.2.re ≤ (2 + Complex.I).re := by
    intro p hp
    simp only [gl1WitnessSummands, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp
    · norm_num
    · simp
  rw [isRankinSelbergKernel_kroneckerPolarFactor.meromorphicOrderAt_shiftedProduct_one
    gl1WitnessSummands 0 (2 + Complex.I) hdom]
  have hne_mid : ¬ ((0 : Fin 3) = 1 ∧ (-1 : ℂ) = 2 + Complex.I) := by
    rintro ⟨h01, _⟩
    exact absurd h01 Fin.zero_ne_one
  have hne_last : ¬ ((0 : Fin 3) = 0 ∧ (2 - Complex.I : ℂ) = 2 + Complex.I) := by
    rintro ⟨_, heq⟩
    have him := congrArg Complex.im heq
    simp at him
    linarith
  have hm₁ : (0 : Fin 3) = 0 ∧ (2 + Complex.I : ℂ) = 2 + Complex.I := ⟨rfl, rfl⟩
  rw [gl1WitnessSummands, summandMultiplicity_cons_of_match hm₁,
    summandMultiplicity_cons_of_not_match hne_mid,
    summandMultiplicity_cons_of_not_match hne_last,
    summandMultiplicity_nil]
  rfl

/-- Concrete `GL₁` right-half-plane uniqueness instantiation: any indexed family `(π₂, s₂)` whose
shifted `kroneckerPolarFactor` product agrees on right half-planes with `gl1WitnessSummands`
is matched bijectively with `gl1WitnessSummands`. -/
theorem exists_equiv_of_gl1WitnessSummands_eqOn_rightHalfPlane {r₂ : ℕ}
    {π₂ : Fin r₂ → Fin 3} {s₂ : Fin r₂ → ℂ}
    (hrhp : ∀ τ : Fin 3, ∃ M : ℝ,
      Set.EqOn
        (finShiftedProduct kroneckerPolarFactor
          (fun i : Fin 3 ↦ (gl1WitnessSummands[i]).1)
          (fun i : Fin 3 ↦ (gl1WitnessSummands[i]).2) τ)
        (finShiftedProduct kroneckerPolarFactor π₂ s₂ τ)
        {z : ℂ | M < z.re}) :
    ∃ σ : Fin 3 ≃ Fin r₂,
      ∀ i : Fin 3,
        (gl1WitnessSummands[i]).1 = π₂ (σ i) ∧
          (gl1WitnessSummands[i]).2 = s₂ (σ i) := by
  refine exists_equiv_of_eqOn_rightHalfPlane ⟨Eq.refl, Eq.symm, Eq.trans⟩
    isRankinSelbergKernel_kroneckerPolarFactor
    (fun τ π ↦ ⟨{1}, fun z hz ↦ analyticAt_kroneckerPolarFactor τ π hz⟩)
    (fun τ _ _ h ↦ congrArg (kroneckerPolarFactor τ) h)
    hrhp

/-- Sharpness counterexample kernel on `Bool`: has the exact JPSS simple pole `(z - 1)⁻¹` on the
diagonal `τ = π` and order `0` on the entire open half-plane `{z : ℂ | 1 < z.re}`, but has simple
zeros `z - (1 ± I)` on the boundary line `Re(z) = 1`. -/
@[expose]
noncomputable def flawedBoundaryFactor (τ π : Bool) (z : ℂ) : ℂ :=
  match τ, π with
  | true, true => (z - 1)⁻¹
  | false, false => (z - 1)⁻¹
  | true, false => z - (1 + Complex.I)
  | false, true => z - (1 - Complex.I)

/-- Definitional unfolding of `flawedBoundaryFactor`. -/
theorem flawedBoundaryFactor_def (τ π : Bool) (z : ℂ) :
    flawedBoundaryFactor τ π z =
      match τ, π with
      | true, true => (z - 1)⁻¹
      | false, false => (z - 1)⁻¹
      | true, false => z - (1 + Complex.I)
      | false, true => z - (1 - Complex.I) :=
  rfl

/-- Every entry of `flawedBoundaryFactor` is meromorphic on `ℂ`. -/
theorem meromorphic_flawedBoundaryFactor (τ π : Bool) :
    Meromorphic (flawedBoundaryFactor τ π) := by
  cases τ
  · cases π
    · exact (Meromorphic.id.sub (Meromorphic.const 1)).inv
    · exact Meromorphic.id.sub (Meromorphic.const (1 - Complex.I))
  · cases π
    · exact Meromorphic.id.sub (Meromorphic.const (1 + Complex.I))
    · exact (Meromorphic.id.sub (Meromorphic.const 1)).inv

/-- Every entry of `flawedBoundaryFactor` is complex-analytic outside `({1} : Finset ℂ)`. -/
theorem analyticAt_flawedBoundaryFactor (τ π : Bool) {z : ℂ}
    (hz : z ∉ ({1} : Finset ℂ)) :
    AnalyticAt ℂ (flawedBoundaryFactor τ π) z := by
  have hzne : z ≠ 1 := by simpa using hz
  cases τ
  · cases π
    · exact (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hzne)
    · exact analyticAt_id.sub analyticAt_const
  · cases π
    · exact analyticAt_id.sub analyticAt_const
    · exact (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hzne)

/-- `flawedBoundaryFactor` satisfies the diagonal JPSS simple-pole law `meromorphicOrderAt = -1`
at `z = 1`. -/
theorem meromorphicOrderAt_flawedBoundaryFactor_diag_one (τ : Bool) :
    meromorphicOrderAt (flawedBoundaryFactor τ τ) 1 = (-1 : ℤ) := by
  cases τ
  · have hfn : flawedBoundaryFactor false false = (fun w : ℂ ↦ w - 1)⁻¹ := rfl
    rw [hfn, meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
    rfl
  · have hfn : flawedBoundaryFactor true true = (fun w : ℂ ↦ w - 1)⁻¹ := rfl
    rw [hfn, meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
    rfl

/-- On the open right half-plane `{z : ℂ | 1 < z.re}`, every entry of `flawedBoundaryFactor` is
holomorphic and nonvanishing (`meromorphicOrderAt = 0`). -/
theorem meromorphicOrderAt_flawedBoundaryFactor_gt_one (τ π : Bool) {z : ℂ}
    (hz : 1 < z.re) :
    meromorphicOrderAt (flawedBoundaryFactor τ π) z = (0 : ℤ) := by
  have hzne1 : z ≠ 1 := by
    intro heq
    rw [heq] at hz
    norm_num at hz
  have hz_not : z ∉ ({1} : Finset ℂ) := by simpa using hzne1
  have han : AnalyticAt ℂ (flawedBoundaryFactor τ π) z :=
    analyticAt_flawedBoundaryFactor τ π hz_not
  apply meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero han
  cases τ
  · cases π
    · exact inv_ne_zero (sub_ne_zero.mpr hzne1)
    · refine sub_ne_zero.mpr (fun heq ↦ ?_)
      rw [heq] at hz
      simp at hz
  · cases π
    · refine sub_ne_zero.mpr (fun heq ↦ ?_)
      rw [heq] at hz
      simp at hz
    · exact inv_ne_zero (sub_ne_zero.mpr hzne1)

/-- Boundary violation on `Re(z) = 1`: `flawedBoundaryFactor true false` has a simple zero
(`meromorphicOrderAt = +1`) at `z = 1 + I`. -/
theorem meromorphicOrderAt_flawedBoundaryFactor_one_add_I :
    meromorphicOrderAt (flawedBoundaryFactor true false) (1 + Complex.I) = (1 : ℤ) := by
  have hfn : flawedBoundaryFactor true false = fun z : ℂ ↦ z - (1 + Complex.I) := rfl
  rw [hfn, meromorphicOrderAt_id_sub_const]
  rfl

/-- Because of the boundary zero at `1 + I`, `flawedBoundaryFactor` violates
`IsRankinSelbergKernel Eq`. -/
theorem not_isRankinSelbergKernel_flawedBoundaryFactor :
    ¬ IsRankinSelbergKernel (Eq : Bool → Bool → Prop) flawedBoundaryFactor := by
  intro h
  have hre : 1 ≤ (1 + Complex.I).re := by simp
  have hnot : ¬ ((true : Bool) = false ∧ (1 + Complex.I : ℂ) = 1) :=
    fun ⟨htf, _⟩ ↦ Bool.noConfusion htf
  have hzero := h.meromorphicOrderAt_eq_zero hre hnot
  rw [meromorphicOrderAt_flawedBoundaryFactor_one_add_I] at hzero
  exact absurd (WithTop.coe_inj.mp hzero) (by omega)

/-- Three-summand left configuration for the boundary-zero cancellation counterexample. -/
@[expose]
noncomputable def flawedSummandsLeft : List (Bool × ℂ) :=
  [(true, 0), (false, -Complex.I), (true, 0)]

/-- Definitional unfolding of `flawedSummandsLeft`. -/
theorem flawedSummandsLeft_def :
    flawedSummandsLeft = [(true, 0), (false, -Complex.I), (true, 0)] :=
  rfl

/-- One-summand right configuration for the boundary-zero cancellation counterexample. -/
@[expose]
def flawedSummandsRight : List (Bool × ℂ) :=
  [(true, 0)]

/-- Definitional unfolding of `flawedSummandsRight`. -/
theorem flawedSummandsRight_def :
    flawedSummandsRight = [(true, 0)] :=
  rfl

/-- Exact global functional identity of the boundary-zero sharpness counterexample: for every
`τ : Bool` and `w : ℂ`, `shiftedProduct flawedBoundaryFactor flawedSummandsLeft τ w` and
`shiftedProduct flawedBoundaryFactor flawedSummandsRight τ w` are identically equal everywhere on
`ℂ`, because the zero at `1 ± I` cancels the shifted simple pole `(z - 1)⁻¹`. -/
theorem shiftedProduct_flawedSummands_eq (τ : Bool) (w : ℂ) :
    shiftedProduct flawedBoundaryFactor flawedSummandsLeft τ w =
      shiftedProduct flawedBoundaryFactor flawedSummandsRight τ w := by
  funext z
  cases τ
  · simp only [flawedSummandsLeft, flawedSummandsRight, shiftedProduct_cons, shiftedProduct_nil,
      flawedBoundaryFactor, sub_zero, sub_neg_eq_add, mul_one]
    have halg : z + w - (1 - Complex.I) = z + (w + Complex.I) - 1 := by ring
    rw [halg]
    by_cases hu : z + (w + Complex.I) - 1 = 0
    · rw [hu]
      simp
    · rw [inv_mul_cancel₀ hu, mul_one]
  · simp only [flawedSummandsLeft, flawedSummandsRight, shiftedProduct_cons, shiftedProduct_nil,
      flawedBoundaryFactor, sub_zero, sub_neg_eq_add, mul_one]
    have halg : z + (w + Complex.I) - (1 + Complex.I) = z + w - 1 := by ring
    rw [halg]
    by_cases hu : z + w - 1 = 0
    · rw [hu]
      simp
    · rw [mul_inv_cancel₀ hu, mul_one]

/-- Despite having identical shifted Rankin–Selberg products everywhere on `ℂ`,
`flawedSummandsLeft` (length `3`) and `flawedSummandsRight` (length `1`) admit no index bijection
`Fin flawedSummandsLeft.length ≃ Fin flawedSummandsRight.length`. -/
theorem not_exists_equiv_flawedSummands :
    ¬ ∃ _ : Fin flawedSummandsLeft.length ≃ Fin flawedSummandsRight.length, True := by
  rintro ⟨σ, -⟩
  have hcard := Fintype.card_congr σ
  simp [flawedSummandsLeft, flawedSummandsRight] at hcard

end PaperLib.IsobaricMultiplicityOne.TopShift

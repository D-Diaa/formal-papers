/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finner's Inequality on Product Probability Spaces

This module proves **Finner's inequality** (Finner, 1992) under standard Lean axioms: the
generalized Hölder inequality for products of functions depending on arbitrary subsets of
coordinates in a finite product of probability spaces:
$$
\int_{\prod_{i \in \iota} \Omega_i} \prod_{j \in s} \lvert f_j(\omega|_{A_j})\rvert\,
  \mathrm{d}\mu(\omega)
\le \prod_{j \in s} \Bigl(\int_{\prod_{i \in A_j} \Omega_i} \lvert f_j(y)\rvert^{p_j}\,
  \mathrm{d}\mu_{A_j}(y)\Bigr)^{1 / p_j},
$$
whenever $p_j > 0$ for $j \in s$ and $\sum_{j \in s : i \in A_j} p_j^{-1} \le 1$ for every
coordinate $i \in \iota$.

## Main results

- `PaperLib.MeasureTheory.measurePreserving_finsetRestrict`: restricting a product of probability
  measures to a coordinate finset `A : Finset ι` via `Finset.restrict` is measure-preserving.
- `PaperLib.MeasureTheory.lintegral_prod_finsetRestrict_rpow_le`: extended `ℝ≥0∞` Finner
  inequality in weight form ($\prod_{j \in s} f_j(\omega|_{A_j})^{w_j}$ with $w_j \ge 0$ and
  $\sum_{j : i \in A_j} w_j \le 1$).
- `PaperLib.MeasureTheory.lintegral_prod_finsetRestrict_le`: extended `ℝ≥0∞` Finner inequality in
  $L^{p_j}$-exponent form ($\prod_{j \in s} g_j(\omega|_{A_j})$ with $p_j > 0$ and
  $\sum_{j : i \in A_j} p_j^{-1} \le 1$).
- `PaperLib.MeasureTheory.integrable_prod_finsetRestrict_of_integrable_rpow`: automatic Bochner
  integrability of the product $\prod_{j \in s} g_j(\omega|_{A_j})$ from $L^{p_j}$-integrability
  of the factors.
- `PaperLib.MeasureTheory.integral_prod_finsetRestrict_abs_le`,
  `PaperLib.MeasureTheory.abs_integral_prod_finsetRestrict_le`,
  `PaperLib.MeasureTheory.integral_prod_finsetRestrict_le_of_nonneg`: real Bochner Finner
  inequalities.

## Implementation notes

The proof proceeds by induction on the number of coordinates via Tonelli's theorem and
multivariable Hölder's inequality (`ENNReal.lintegral_mul_prod_norm_pow_le`), after reindexing
the finite coordinate type to `Fin (Fintype.card ι)`.

## References

- H. Finner, "A generalization of Hölder's inequality and some probability inequalities",
  *Ann. Probab.* **20**(4) (1992), 1893–1901, `doi:10.1214/aop/1176989534`.
- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**,
  American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/014`.
- A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, New York, 2011, `doi:10.1007/978-0-387-68276-1`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Finset

namespace PaperLib.MeasureTheory

/-! ### 1. Coordinate Restriction on Finite Product Probability Spaces -/

section FinsetRestrict

/-- Restricting a finite product of probability measures to a subset `A : Finset ι` of coordinates
via `Finset.restrict` is measure-preserving. -/
theorem measurePreserving_finsetRestrict {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (A : Finset ι) :
    MeasurePreserving (A.restrict (π := Ω)) (Measure.pi μ) (Measure.pi fun i : A ↦ μ i.1) := by
  classical
  let hMp := measurePreserving_piEquivPiSubtypeProd μ (fun i ↦ i ∈ A)
  have hcomp : (A.restrict (π := Ω)) =
      Prod.fst ∘ ⇑(MeasurableEquiv.piEquivPiSubtypeProd Ω (fun i ↦ i ∈ A)) := rfl
  rw [hcomp]
  convert measurePreserving_fst.comp hMp

end FinsetRestrict

/-! ### 2. Extended Lebesgue (`ℝ≥0∞`) Finner Inequality -/

section LIntegralFinner

universe u v

private abbrev succ0 (n : ℕ) : Fin n → Fin (n + 1) := (0 : Fin (n + 1)).succAbove

private lemma succ0_injective (n : ℕ) : Function.Injective (succ0 n) :=
  Fin.succAbove_right_injective

private lemma succ0_ne_zero {n : ℕ} (k : Fin n) : succ0 n k ≠ 0 :=
  Fin.succAbove_ne 0 k

private def pred0 {n : ℕ} (i : Fin (n + 1)) (hi : i ≠ 0) : Fin n :=
  i.pred hi

private lemma succ0_pred0 {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    succ0 n (pred0 i hi) = i := by
  simp [succ0, pred0, Fin.succ_pred]

private lemma pred0_succ0 {n : ℕ} (k : Fin n) :
    pred0 (succ0 n k) (succ0_ne_zero k) = k := by
  simp [succ0, pred0]

private abbrev succSplitEquiv {n : ℕ} (A : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∉ A) :
    (A.preimage (succ0 n) (succ0_injective n).injOn) ≃ A where
  toFun k := ⟨succ0 n k.1, Finset.mem_preimage.mp k.2⟩
  invFun i :=
    ⟨pred0 i.1 (fun h ↦ h0 (h ▸ i.2)), by
      rw [Finset.mem_preimage, succ0_pred0]
      exact i.2⟩
  left_inv k := by
    rcases k with ⟨k, hk⟩
    ext
    simp [pred0, succ0]
  right_inv i := by
    rcases i with ⟨i, hi⟩
    ext
    simp [pred0, succ0, Fin.succ_pred]

private abbrev succOptionEquiv {n : ℕ} (A : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∈ A) :
    Option (A.preimage (succ0 n) (succ0_injective n).injOn) ≃ A where
  toFun
    | none => ⟨0, h0⟩
    | some k => ⟨succ0 n k.1, Finset.mem_preimage.mp k.2⟩
  invFun i :=
    if h : i.1 = 0 then none
    else some ⟨pred0 i.1 h, by rw [Finset.mem_preimage, succ0_pred0]; exact i.2⟩
  left_inv x := by
    rcases x with _ | ⟨k, hk⟩
    · simp
    · simp [pred0, succ0, Fin.succAbove_zero]
  right_inv i := by
    rcases i with ⟨i, hi⟩
    by_cases h : i = 0
    · simp [h]
    · simp [h, pred0, succ0, Fin.succAbove_zero, Fin.succ_pred]

private lemma piOptionEquivProd_apply {δ : Type*} {α : Option δ → Type*}
    [∀ i, MeasurableSpace (α i)] (f : ∀ o : Option δ, α o) :
    MeasurableEquiv.piOptionEquivProd α f = (fun k ↦ f (some k), f none) := by
  have h1 : ∀ i : δ ⊕ Unit,
      (MeasurableEquiv.piCongrLeft α (Equiv.optionEquivSumPUnit δ).symm).symm f i =
        f ((Equiv.optionEquivSumPUnit δ).symm i) := fun i ↦ by
    have hap :=
      (MeasurableEquiv.piCongrLeft α (Equiv.optionEquivSumPUnit δ).symm).apply_symm_apply f
    have happ := MeasurableEquiv.piCongrLeft_apply_apply (Equiv.optionEquivSumPUnit δ).symm
      ((MeasurableEquiv.piCongrLeft α (Equiv.optionEquivSumPUnit δ).symm).symm f) i
    rw [hap] at happ
    exact happ.symm
  exact Prod.ext (funext fun k ↦ h1 (Sum.inl k)) (h1 (Sum.inr ()))

private lemma piOptionEquivProd_symm_none {δ : Type*} {α : Option δ → Type*}
    [∀ i, MeasurableSpace (α i)] (z : ∀ i : δ, α (some i)) (x₀ : α none) :
    (MeasurableEquiv.piOptionEquivProd α).symm (z, x₀) none = x₀ := by
  have h := (MeasurableEquiv.piOptionEquivProd α).apply_symm_apply (z, x₀)
  rw [piOptionEquivProd_apply] at h
  exact (Prod.mk.inj h).2

private lemma piOptionEquivProd_symm_some {δ : Type*} {α : Option δ → Type*}
    [∀ i, MeasurableSpace (α i)] (z : ∀ i : δ, α (some i)) (x₀ : α none) (k : δ) :
    (MeasurableEquiv.piOptionEquivProd α).symm (z, x₀) (some k) = z k := by
  have h := (MeasurableEquiv.piOptionEquivProd α).apply_symm_apply (z, x₀)
  rw [piOptionEquivProd_apply] at h
  exact congrFun (Prod.mk.inj h).1 k

private lemma piOptionEquivProd_comp_succOptionEquiv_measurePreserving {n : ℕ}
    {Ω : Fin (n + 1) → Type u} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∈ A) :
    MeasurePreserving
      ((MeasurableEquiv.piOptionEquivProd
        (fun o : Option (A.preimage (succ0 n) (succ0_injective n).injOn) ↦
          Ω (succOptionEquiv A h0 o).1)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun i : A ↦ Ω i.1) (succOptionEquiv A h0)))
      ((Measure.pi fun k : A.preimage (succ0 n) (succ0_injective n).injOn ↦
          μ (succ0 n k.1)).prod (μ 0))
      (Measure.pi fun i : A ↦ μ i.1) := by
  let B := A.preimage (succ0 n) (succ0_injective n).injOn
  let e := succOptionEquiv A h0
  let φ₁ : (((k : B) → Ω (succ0 n k.1)) × Ω 0) ≃ᵐ ((o : Option B) → Ω (e o).1) :=
    (MeasurableEquiv.piOptionEquivProd (fun o : Option B ↦ Ω (e o).1)).symm
  let φ₂ : ((o : Option B) → Ω (e o).1) ≃ᵐ ((i : A) → Ω i.1) :=
    MeasurableEquiv.piCongrLeft (fun i : A ↦ Ω i.1) e
  have h1 : MeasurePreserving φ₁
      ((Measure.pi fun k : B ↦ μ (succ0 n k.1)).prod (μ 0))
      (Measure.pi fun o : Option B ↦ μ (e o).1) :=
    ⟨φ₁.measurable, Measure.pi_map_piOptionEquivProd (fun o : Option B ↦ μ (e o).1)⟩
  have h2 : MeasurePreserving φ₂
      (Measure.pi fun o : Option B ↦ μ (e o).1)
      (Measure.pi fun i : A ↦ μ i.1) :=
    measurePreserving_piCongrLeft (fun i : A ↦ μ i.1) e
  exact h2.comp h1

private lemma restrict_piFinSuccAbove_of_notMem {n : ℕ}
    {Ω : Fin (n + 1) → Type u} [∀ i, MeasurableSpace (Ω i)]
    (A : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∉ A)
    (x₀ : Ω 0) (η : ∀ k : Fin n, Ω (succ0 n k)) :
    A.restrict ((MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η)) =
      (MeasurableEquiv.piCongrLeft (fun i : A ↦ Ω i.1) (succSplitEquiv A h0))
        ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η) := by
  ext ⟨i, hi⟩
  have hne : i ≠ 0 := fun h ↦ h0 (h ▸ hi)
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
  have h1 : (MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η) (succ0 n k) = η k := by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_apply_succAbove 0 x₀ η k
  have h2 :
      (MeasurableEquiv.piCongrLeft (fun i : A ↦ Ω i.1) (succSplitEquiv A h0))
        ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η)
        (succSplitEquiv A h0 ⟨k, Finset.mem_preimage.mpr hi⟩) = η k :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun i : A ↦ Ω i.1) (succSplitEquiv A h0)
      ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η)
      ⟨k, Finset.mem_preimage.mpr hi⟩
  exact h1.trans h2.symm

private lemma restrict_piFinSuccAbove_of_mem {n : ℕ}
    {Ω : Fin (n + 1) → Type u} [∀ i, MeasurableSpace (Ω i)]
    (A : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∈ A)
    (x₀ : Ω 0) (η : ∀ k : Fin n, Ω (succ0 n k)) :
    A.restrict ((MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η)) =
      ((MeasurableEquiv.piOptionEquivProd
        (fun o : Option (A.preimage (succ0 n) (succ0_injective n).injOn) ↦
          Ω (succOptionEquiv A h0 o).1)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun i : A ↦ Ω i.1) (succOptionEquiv A h0)))
        ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η, x₀) := by
  ext ⟨i, hi⟩
  by_cases hiz : i = 0
  · subst hiz
    have h1 : (MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η) 0 = x₀ := by
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.insertNth_apply_same 0 x₀ η
    have h2 :
        (MeasurableEquiv.piCongrLeft (fun i : A ↦ Ω i.1) (succOptionEquiv A h0))
          ((MeasurableEquiv.piOptionEquivProd
            (fun o : Option (A.preimage (succ0 n) (succ0_injective n).injOn) ↦
              Ω (succOptionEquiv A h0 o).1)).symm
            ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η, x₀))
          (succOptionEquiv A h0 none) =
          (MeasurableEquiv.piOptionEquivProd
            (fun o : Option (A.preimage (succ0 n) (succ0_injective n).injOn) ↦
              Ω (succOptionEquiv A h0 o).1)).symm
            ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η, x₀)
            none :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun i : A ↦ Ω i.1)
        (succOptionEquiv A h0) _ none
    have h3 :
        (MeasurableEquiv.piOptionEquivProd
          (fun o : Option (A.preimage (succ0 n) (succ0_injective n).injOn) ↦
            Ω (succOptionEquiv A h0 o).1)).symm
          ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η, x₀)
          none = x₀ :=
      piOptionEquivProd_symm_none
        (α := fun o : Option (A.preimage (succ0 n) (succ0_injective n).injOn) ↦
          Ω (succOptionEquiv A h0 o).1)
        ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η) x₀
    exact h1.trans (h2.trans h3).symm
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hiz
    have h1 : (MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η) (succ0 n k) = η k := by
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.insertNth_apply_succAbove 0 x₀ η k
    have h2 :
        (MeasurableEquiv.piCongrLeft (fun i : A ↦ Ω i.1) (succOptionEquiv A h0))
          ((MeasurableEquiv.piOptionEquivProd
            (fun o : Option (A.preimage (succ0 n) (succ0_injective n).injOn) ↦
              Ω (succOptionEquiv A h0 o).1)).symm
            ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η, x₀))
          (succOptionEquiv A h0 (some ⟨k, Finset.mem_preimage.mpr hi⟩)) =
          (MeasurableEquiv.piOptionEquivProd
            (fun o : Option (A.preimage (succ0 n) (succ0_injective n).injOn) ↦
              Ω (succOptionEquiv A h0 o).1)).symm
            ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η, x₀)
            (some ⟨k, Finset.mem_preimage.mpr hi⟩) :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun i : A ↦ Ω i.1)
        (succOptionEquiv A h0) _ _
    have h3 :
        (MeasurableEquiv.piOptionEquivProd
          (fun o : Option (A.preimage (succ0 n) (succ0_injective n).injOn) ↦
            Ω (succOptionEquiv A h0 o).1)).symm
          ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η, x₀)
          (some ⟨k, Finset.mem_preimage.mpr hi⟩) = η k :=
      piOptionEquivProd_symm_some
        (α := fun o : Option (A.preimage (succ0 n) (succ0_injective n).injOn) ↦
          Ω (succOptionEquiv A h0 o).1)
        ((A.preimage (succ0 n) (succ0_injective n).injOn).restrict η) x₀
        ⟨k, Finset.mem_preimage.mpr hi⟩
    exact h1.trans (h2.trans h3).symm

private lemma lintegral_prod_fin_rpow_le {κ : Type v} (n : ℕ) :
    ∀ {Ω : Fin n → Type u} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (s : Finset κ) (A : κ → Finset (Fin n)) (w : κ → ℝ)
      (_ : ∀ j ∈ s, 0 ≤ w j) (_ : ∀ i : Fin n, ∑ j ∈ s with i ∈ A j, w j ≤ 1)
      (f : ∀ j : κ, ((i : A j) → Ω i.1) → ℝ≥0∞)
      (_ : ∀ j ∈ s, AEMeasurable (f j) (Measure.pi fun i : A j ↦ μ i.1)),
      ∫⁻ ω, ∏ j ∈ s, f j ((A j).restrict ω) ^ w j ∂(Measure.pi μ) ≤
        ∏ j ∈ s, (∫⁻ y, f j y ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ w j := by
  classical
  induction n with
  | zero =>
    -- Step 1: Base case (`n = 0`), where every coordinate space is a Dirac singleton.
    intro Ω _ μ _ s A w _ _ f _
    have hdirac : Measure.pi μ = Measure.dirac isEmptyElim := Measure.pi_of_empty μ
    rw [hdirac, lintegral_dirac]
    refine le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)
    have hsubEmpty : IsEmpty (A j) := ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i⟩
    have hdiracA : (Measure.pi fun i : A j ↦ μ i.1) = Measure.dirac isEmptyElim :=
      Measure.pi_of_empty (fun i : A j ↦ μ i.1)
    rw [hdiracA, lintegral_dirac, Subsingleton.elim ((A j).restrict isEmptyElim) isEmptyElim]
  | succ n ih =>
    -- Step 2: Replace each a.e.-measurable factor with a strictly measurable representative.
    intro Ω _ μ _ s A w hw_nn hw_le f hf
    let F : ∀ j : κ, ((i : A j) → Ω i.1) → ℝ≥0∞ := fun j ↦
      if hj : j ∈ s then (hf j hj).mk (f j) else fun _ ↦ 1
    have hF_meas : ∀ j ∈ s, Measurable (F j) := fun j hj ↦ by
      simpa [F, hj] using (hf j hj).measurable_mk
    have hF_ae : ∀ j ∈ s, f j =ᵐ[Measure.pi fun i : A j ↦ μ i.1] F j := fun j hj ↦ by
      simpa [F, hj] using (hf j hj).ae_eq_mk
    have hF_lhs_ae : (fun ω ↦ ∏ j ∈ s, f j ((A j).restrict ω) ^ w j) =ᵐ[Measure.pi μ]
        (fun ω ↦ ∏ j ∈ s, F j ((A j).restrict ω) ^ w j) := by
      have hcoord : ∀ j : s,
          (fun ω ↦ f j.1 ((A j.1).restrict ω) ^ w j.1) =ᵐ[Measure.pi μ]
            (fun ω ↦ F j.1 ((A j.1).restrict ω) ^ w j.1) := fun j ↦ by
        have hcomp := (measurePreserving_finsetRestrict μ (A j.1)).quasiMeasurePreserving.ae_eq_comp
          (hF_ae j.1 j.2)
        filter_upwards [hcomp] with ω hω
        exact congrArg (· ^ w j.1) hω
      filter_upwards [Filter.eventually_all.mpr hcoord] with ω hω
      exact Finset.prod_congr rfl fun j hj ↦ hω ⟨j, hj⟩
    have hF_rhs : ∏ j ∈ s, (∫⁻ y, f j y ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ w j =
        ∏ j ∈ s, (∫⁻ y, F j y ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ w j :=
      Finset.prod_congr rfl fun j hj ↦ congrArg (· ^ w j) (lintegral_congr_ae (hF_ae j hj))
    rw [lintegral_congr_ae hF_lhs_ae, hF_rhs]
    -- Step 3: Split off coordinate `0` via Tonelli and partition factors into `s₀` and `s₁`.
    let Ω' : Fin n → Type u := fun k ↦ Ω (succ0 n k)
    let μ' : ∀ k, Measure (Ω' k) := fun k ↦ μ (succ0 n k)
    let B : κ → Finset (Fin n) := fun j ↦ (A j).preimage (succ0 n) (succ0_injective n).injOn
    have hmp0 := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← hmp0.map_eq, lintegral_map]
    · rw [lintegral_prod_symm]
      swap
      · refine Measurable.aemeasurable ?_
        exact Finset.measurable_fun_prod s fun j hj ↦
          ((hF_meas j hj).comp (Finset.measurable_restrict (A j))
            |>.comp (MeasurableEquiv.piFinSuccAbove Ω 0).symm.measurable).pow_const _
      let s₀ := s.filter (fun j ↦ (0 : Fin (n + 1)) ∈ A j)
      let s₁ := s.filter (fun j ↦ (0 : Fin (n + 1)) ∉ A j)
      have hs_disj : Disjoint s₀ s₁ :=
        Finset.disjoint_filter.mpr fun _ _ h0 h0' ↦ h0' h0
      have hs_union : s₀ ∪ s₁ = s := Finset.filter_union_filter_not_eq _ s
      let gMem : ∀ j : κ, Ω 0 → ((k : B j) → Ω' k.1) → ℝ≥0∞ := fun j x₀ z ↦
        if h0 : (0 : Fin (n + 1)) ∈ A j then
          F j (((MeasurableEquiv.piOptionEquivProd
            (fun o : Option (B j) ↦ Ω (succOptionEquiv (A j) h0 o).1)).symm.trans
            (MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1) (succOptionEquiv (A j) h0)))
            (z, x₀))
        else 1
      let gNotMem : ∀ j : κ, ((k : B j) → Ω' k.1) → ℝ≥0∞ := fun j z ↦
        if h0 : (0 : Fin (n + 1)) ∉ A j then
          F j ((MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1) (succSplitEquiv (A j) h0)) z)
        else 1
      let G : ∀ j : κ, ((k : B j) → Ω' k.1) → ℝ≥0∞ := fun j z ↦
        if (0 : Fin (n + 1)) ∈ A j then ∫⁻ x₀, gMem j x₀ z ∂(μ 0) else gNotMem j z
      have hgMem_meas : ∀ j ∈ s, Measurable (fun p : ((k : B j) → Ω' k.1) × Ω 0 ↦ gMem j p.2 p.1) :=
        fun j hj ↦ by
          by_cases h0 : (0 : Fin (n + 1)) ∈ A j
          · simp only [gMem, h0, ↓reduceDIte]
            have hcomp : (fun p : ((k : B j) → Ω' k.1) × Ω 0 ↦
                F j (((MeasurableEquiv.piOptionEquivProd
                  (fun o : Option (B j) ↦ Ω (succOptionEquiv (A j) h0 o).1)).symm.trans
                  (MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1) (succOptionEquiv (A j) h0)))
                  (p.1, p.2))) =
                F j ∘ ⇑((MeasurableEquiv.piOptionEquivProd
                  (fun o : Option (B j) ↦ Ω (succOptionEquiv (A j) h0 o).1)).symm.trans
                  (MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1)
                    (succOptionEquiv (A j) h0))) := rfl
            rw [hcomp]
            exact (hF_meas j hj).comp (MeasurableEquiv.measurable _)
          · simp only [gMem, h0, ↓reduceDIte]
            exact measurable_const
      have hG_meas : ∀ j ∈ s, Measurable (G j) := fun j hj ↦ by
        by_cases h0 : (0 : Fin (n + 1)) ∈ A j
        · simp only [G, h0, ↓reduceIte]
          exact (hgMem_meas j hj).lintegral_prod_right'
        · have hG_eq : G j = fun z ↦ F j ((MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1)
              (succSplitEquiv (A j) h0)) z) := funext fun z ↦ by
            dsimp only [G]
            rw [ite_eq_right h0]
            dsimp only [gNotMem]
            rw [dite_eq_left h0]
          rw [hG_eq]
          exact (hF_meas j hj).comp (MeasurableEquiv.measurable _)
      -- Step 4: Bound the inner coordinate-`0` integral via multivariable Hölder on `s₀`.
      have hpoint : ∀ η : ∀ k : Fin n, Ω' k,
          (∫⁻ x₀, ∏ j ∈ s,
              F j ((A j).restrict ((MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η))) ^ w j
              ∂(μ 0)) ≤
            ∏ j ∈ s, G j ((B j).restrict η) ^ w j := by
        intro η
        have hfactor_s1 : ∀ x₀ : Ω 0,
            (∏ j ∈ s₁,
                F j ((A j).restrict ((MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η))) ^ w j) =
              ∏ j ∈ s₁, G j ((B j).restrict η) ^ w j := by
          intro x₀
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have h0 : (0 : Fin (n + 1)) ∉ A j := (Finset.mem_filter.mp hj).2
          dsimp only [G]
          rw [ite_eq_right h0]
          dsimp only [gNotMem]
          rw [dite_eq_left h0, restrict_piFinSuccAbove_of_notMem (A j) h0 x₀ η]
        have hfactor_s0 : ∀ x₀ : Ω 0,
            (∏ j ∈ s₀,
                F j ((A j).restrict ((MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η))) ^ w j) =
              ∏ j ∈ s₀, gMem j x₀ ((B j).restrict η) ^ w j := by
          intro x₀
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have h0 : (0 : Fin (n + 1)) ∈ A j := (Finset.mem_filter.mp hj).2
          simp only [gMem, h0, ↓reduceDIte]
          rw [restrict_piFinSuccAbove_of_mem (A j) h0 x₀ η]
        have hint_eq :
            (∫⁻ x₀, ∏ j ∈ s,
                F j ((A j).restrict ((MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η))) ^ w j
                ∂(μ 0)) =
              (∏ j ∈ s₁, G j ((B j).restrict η) ^ w j) *
                ∫⁻ x₀, ∏ j ∈ s₀, gMem j x₀ ((B j).restrict η) ^ w j ∂(μ 0) := by
          have hprod : ∀ x₀ : Ω 0,
              (∏ j ∈ s,
                  F j ((A j).restrict ((MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η))) ^ w j) =
                (∏ j ∈ s₁, G j ((B j).restrict η) ^ w j) *
                  ∏ j ∈ s₀, gMem j x₀ ((B j).restrict η) ^ w j := fun x₀ ↦ by
            rw [← hs_union, Finset.prod_union hs_disj, mul_comm, hfactor_s1 x₀, hfactor_s0 x₀]
          simp_rw [hprod]
          exact lintegral_const_mul _ (Finset.measurable_fun_prod s₀ fun j hj ↦
            (((hgMem_meas j (Finset.mem_filter.mp hj).1).comp
              (measurable_const.prodMk measurable_id)).pow_const _))
        rw [hint_eq]
        have hq_nn : 0 ≤ 1 - ∑ j ∈ s₀, w j := sub_nonneg.mpr (hw_le 0)
        have hholder :
            ∫⁻ x₀, ∏ j ∈ s₀, gMem j x₀ ((B j).restrict η) ^ w j ∂(μ 0) ≤
              ∏ j ∈ s₀, (∫⁻ x₀, gMem j x₀ ((B j).restrict η) ∂(μ 0)) ^ w j := by
          have hraw := ENNReal.lintegral_mul_prod_norm_pow_le (μ := μ 0) s₀
            (g := (1 : Ω 0 → ℝ≥0∞))
            (f := fun j x₀ ↦ gMem j x₀ ((B j).restrict η))
            aemeasurable_const
            (fun j hj ↦ ((hgMem_meas j (Finset.mem_filter.mp hj).1).comp
              (measurable_const.prodMk measurable_id)).aemeasurable)
            (1 - ∑ j ∈ s₀, w j)
            (sub_add_cancel 1 _) hq_nn (fun j hj ↦ hw_nn j (Finset.mem_filter.mp hj).1)
          simpa only [Pi.one_apply, ENNReal.one_rpow, one_mul, lintegral_one, measure_univ]
            using hraw
        calc
          (∏ j ∈ s₁, G j ((B j).restrict η) ^ w j) *
              ∫⁻ x₀, ∏ j ∈ s₀, gMem j x₀ ((B j).restrict η) ^ w j ∂(μ 0)
            ≤ (∏ j ∈ s₁, G j ((B j).restrict η) ^ w j) *
                ∏ j ∈ s₀, (∫⁻ x₀, gMem j x₀ ((B j).restrict η) ∂(μ 0)) ^ w j :=
              mul_le_mul_of_nonneg_left hholder (by positivity)
          _ = (∏ j ∈ s₀, G j ((B j).restrict η) ^ w j) *
                ∏ j ∈ s₁, G j ((B j).restrict η) ^ w j := by
              rw [mul_comm]
              congr 1
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have h0 : (0 : Fin (n + 1)) ∈ A j := (Finset.mem_filter.mp hj).2
              simp [G, h0]
          _ = ∏ j ∈ s, G j ((B j).restrict η) ^ w j := by
              rw [← hs_union, Finset.prod_union hs_disj]
      -- Step 5: Apply the induction hypothesis on the remaining `n` coordinates and Tonelli.
      calc
        ∫⁻ η, ∫⁻ x₀,
            ∏ j ∈ s,
              F j ((A j).restrict ((MeasurableEquiv.piFinSuccAbove Ω 0).symm (x₀, η))) ^ w j
            ∂(μ 0) ∂(Measure.pi μ')
          ≤ ∫⁻ η, ∏ j ∈ s, G j ((B j).restrict η) ^ w j ∂(Measure.pi μ') :=
            lintegral_mono hpoint
        _ ≤ ∏ j ∈ s, (∫⁻ z, G j z ∂(Measure.pi fun k : B j ↦ μ' k.1)) ^ w j := by
            refine ih μ' s B w hw_nn (fun k ↦ ?_) G (fun j hj ↦ (hG_meas j hj).aemeasurable)
            have hfilter :
                (s.filter fun j ↦ k ∈ B j) = s.filter fun j ↦ succ0 n k ∈ A j := by
              ext j; simp only [Finset.mem_filter, B, Finset.mem_preimage]
            rw [hfilter]
            exact hw_le (succ0 n k)
        _ = ∏ j ∈ s, (∫⁻ y, F j y ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ w j := by
            refine Finset.prod_congr rfl fun j hj ↦ congrArg (· ^ w j) ?_
            by_cases h0 : (0 : Fin (n + 1)) ∈ A j
            · let φj := (MeasurableEquiv.piOptionEquivProd
                  (fun o : Option (B j) ↦ Ω (succOptionEquiv (A j) h0 o).1)).symm.trans
                  (MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1) (succOptionEquiv (A j) h0))
              have hG_eq : ∀ z : (k : B j) → Ω' k.1,
                  G j z = ∫⁻ x₀, F j (φj (z, x₀)) ∂(μ 0) := fun z ↦ by
                dsimp only [G]
                rw [ite_eq_left h0]
                dsimp only [gMem]
                simp_rw [dite_eq_left h0]
                rfl
              simp_rw [hG_eq]
              have hlp :
                  ∫⁻ p : ((k : B j) → Ω' k.1) × Ω 0, F j (φj p)
                    ∂((Measure.pi fun k : B j ↦ μ' k.1).prod (μ 0)) =
                    ∫⁻ z, ∫⁻ x₀, F j (φj (z, x₀)) ∂(μ 0) ∂(Measure.pi fun k : B j ↦ μ' k.1) :=
                lintegral_prod _ ((hF_meas j hj).comp (MeasurableEquiv.measurable _)).aemeasurable
              have hmpj := piOptionEquivProd_comp_succOptionEquiv_measurePreserving μ (A j) h0
              exact hlp.symm.trans
                (hmpj.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) (F j))
            · have hG_eq : ∀ z : (k : B j) → Ω' k.1,
                  G j z = F j ((MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1)
                    (succSplitEquiv (A j) h0)) z) := fun z ↦ by
                dsimp only [G]
                rw [ite_eq_right h0]
                dsimp only [gNotMem]
                rw [dite_eq_left h0]
              simp_rw [hG_eq]
              have hmpj : MeasurePreserving
                  (MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1) (succSplitEquiv (A j) h0))
                  (Measure.pi fun k : B j ↦ μ' k.1)
                  (Measure.pi fun i : A j ↦ μ i.1) :=
                measurePreserving_piCongrLeft (fun i : A j ↦ μ i.1) (succSplitEquiv (A j) h0)
              exact hmpj.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) (F j)
    · exact Finset.measurable_fun_prod s fun j hj ↦
        ((hF_meas j hj).comp (Finset.measurable_restrict (A j))).pow_const _
    · exact hmp0.measurable

/-- **Finner's inequality** (`ℝ≥0∞` weight form): on a finite product of probability spaces
`(Ω i, μ i)`, for a finite family `s : Finset κ` of factors depending on coordinate subsets
`A j : Finset ι` with nonnegative weights `w j ≥ 0` satisfying `∑ j ∈ s with i ∈ A j, w j ≤ 1`
for every coordinate `i : ι`,
`∫⁻ ω, ∏ j ∈ s, f j ((A j).restrict ω) ^ w j ∂(Measure.pi μ) ≤`
`∏ j ∈ s, (∫⁻ y, f j y ∂μ_{A j}) ^ w j`. -/
theorem lintegral_prod_finsetRestrict_rpow_le
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset κ) (A : κ → Finset ι) (w : κ → ℝ)
    (hw_nn : ∀ j ∈ s, 0 ≤ w j)
    (hw_le : ∀ i : ι, ∑ j ∈ s with i ∈ A j, w j ≤ 1)
    (f : ∀ j : κ, ((i : A j) → Ω i.1) → ℝ≥0∞)
    (hf : ∀ j ∈ s, AEMeasurable (f j) (Measure.pi fun i : A j ↦ μ i.1)) :
    ∫⁻ ω, ∏ j ∈ s, f j ((A j).restrict ω) ^ w j ∂(Measure.pi μ) ≤
      ∏ j ∈ s, (∫⁻ y, f j y ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ w j := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Ω' : Fin (Fintype.card ι) → Type _ := fun k ↦ Ω (e k)
  let μ' : ∀ k, Measure (Ω' k) := fun k ↦ μ (e k)
  let B : κ → Finset (Fin (Fintype.card ι)) := fun j ↦ (A j).preimage e e.injective.injOn
  let ψ := MeasurableEquiv.piCongrLeft Ω e
  have hmp : MeasurePreserving ψ (Measure.pi μ') (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hcomp_prod :
      ∫⁻ ω, ∏ j ∈ s, f j ((A j).restrict ω) ^ w j ∂(Measure.pi μ) =
        ∫⁻ η, ∏ j ∈ s,
            (f j ∘ ⇑(MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1)
              (e.restrictPreimageFinset (A j)))) ((B j).restrict η) ^ w j ∂(Measure.pi μ') := by
    rw [← hmp.lintegral_comp_emb ψ.measurableEmbedding
      (fun ω ↦ ∏ j ∈ s, f j ((A j).restrict ω) ^ w j)]
    refine lintegral_congr fun η ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2
    exact congrFun (Finset.restrict_comp_piCongrLeft (A j) e) η
  rw [hcomp_prod]
  have hle := lintegral_prod_fin_rpow_le (Fintype.card ι) μ' s B w hw_nn (fun k ↦ ?_)
    (fun j ↦ f j ∘ ⇑(MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1)
      (e.restrictPreimageFinset (A j))))
    (fun j hj ↦ ?_)
  · refine hle.trans_eq (Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ w j) ?_)
    let φj := MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1) (e.restrictPreimageFinset (A j))
    have hmpj : MeasurePreserving φj
        (Measure.pi fun k : B j ↦ μ' k.1)
        (Measure.pi fun i : A j ↦ μ i.1) :=
      measurePreserving_piCongrLeft (fun i : A j ↦ μ i.1) (e.restrictPreimageFinset (A j))
    exact hmpj.lintegral_comp_emb φj.measurableEmbedding (f j)
  · have hfilt : (s.filter fun j ↦ k ∈ B j) = s.filter fun j ↦ e k ∈ A j := by
      ext j; simp [B, Finset.mem_preimage]
    rw [hfilt]
    exact hw_le (e k)
  · have hmpj : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun i : A j ↦ Ω i.1) (e.restrictPreimageFinset (A j)))
        (Measure.pi fun k : B j ↦ μ' k.1)
        (Measure.pi fun i : A j ↦ μ i.1) :=
      measurePreserving_piCongrLeft (fun i : A j ↦ μ i.1) (e.restrictPreimageFinset (A j))
    exact (hf j hj).comp_quasiMeasurePreserving hmpj.quasiMeasurePreserving

/-- **Finner's inequality** (`ℝ≥0∞` $L^{p_j}$-norm form): for `p j > 0` satisfying
`∑ j ∈ s with i ∈ A j, (p j)⁻¹ ≤ 1` for every coordinate `i : ι`,
`∫⁻ ω, ∏ j ∈ s, g j ((A j).restrict ω) ∂(Measure.pi μ) ≤`
`∏ j ∈ s, (∫⁻ y, g j y ^ p j ∂μ_{A j}) ^ (p j)⁻¹`. -/
theorem lintegral_prod_finsetRestrict_le
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset κ) (A : κ → Finset ι) (p : κ → ℝ)
    (hp_pos : ∀ j ∈ s, 0 < p j)
    (hp_sum : ∀ i : ι, ∑ j ∈ s with i ∈ A j, (p j)⁻¹ ≤ 1)
    (g : ∀ j : κ, ((i : A j) → Ω i.1) → ℝ≥0∞)
    (hg : ∀ j ∈ s, AEMeasurable (g j) (Measure.pi fun i : A j ↦ μ i.1)) :
    ∫⁻ ω, ∏ j ∈ s, g j ((A j).restrict ω) ∂(Measure.pi μ) ≤
      ∏ j ∈ s, (∫⁻ y, g j y ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹ := by
  have hw_nn : ∀ j ∈ s, 0 ≤ (p j)⁻¹ := fun j hj ↦ (inv_pos.mpr (hp_pos j hj)).le
  have hle := lintegral_prod_finsetRestrict_rpow_le μ s A (fun j ↦ (p j)⁻¹) hw_nn hp_sum
    (fun j y ↦ g j y ^ p j) (fun j hj ↦ (hg j hj).pow_const (p j))
  refine le_trans ?_ hle
  refine le_of_eq (lintegral_congr fun ω ↦ Finset.prod_congr rfl fun j hj ↦ ?_)
  exact (ENNReal.rpow_rpow_inv (hp_pos j hj).ne' (x := g j ((A j).restrict ω))).symm

end LIntegralFinner

/-! ### 3. Real Bochner Integral Finner Inequality -/

section BochnerFinner

private lemma ofReal_abs_rpow_eq {α : Type*} (h : α → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    (fun y ↦ (ENNReal.ofReal |h y|) ^ p) = fun y ↦ ENNReal.ofReal (|h y| ^ p) :=
  funext fun y ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (h y)) hp

private lemma lintegral_ofReal_abs_rpow_inv_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} {p : ℝ} (hp : 0 < p)
    (hh : Integrable (fun y ↦ |h y| ^ p) μ) :
    (∫⁻ y, (ENNReal.ofReal |h y|) ^ p ∂μ) ^ p⁻¹ < ⊤ := by
  rw [ofReal_abs_rpow_eq h hp.le]
  have hfi := hh.hasFiniteIntegral
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] at hfi
  have habs : (fun y ↦ ENNReal.ofReal (|h y| ^ p)) =
      fun y ↦ ENNReal.ofReal |(|h y| ^ p)| := funext fun y ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [habs]
  exact ENNReal.rpow_lt_top_of_nonneg (inv_pos.mpr hp).le hfi.ne

private lemma aemeasurable_ofReal_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : AEStronglyMeasurable h μ) :
    AEMeasurable (fun y ↦ ENNReal.ofReal |h y|) μ :=
  (continuous_abs.comp_aestronglyMeasurable hh).aemeasurable.ennreal_ofReal

private lemma prod_ofReal_abs_eq {κ α : Type*} (s : Finset κ) (h : κ → α → ℝ) (x : α) :
    (∏ j ∈ s, ENNReal.ofReal |h j x|) = ENNReal.ofReal (∏ j ∈ s, |h j x|) :=
  (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ abs_nonneg _).symm

/-- Automatic Bochner integrability of a product of coordinate-restricted functions
`ω ↦ ∏ j ∈ s, g j ((A j).restrict ω)` whenever `|g j| ^ p j` is integrable on `μ_{A j}`
for `p j > 0` with `∑ j ∈ s with i ∈ A j, (p j)⁻¹ ≤ 1`. -/
theorem integrable_prod_finsetRestrict_of_integrable_rpow
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset κ) (A : κ → Finset ι) (p : κ → ℝ)
    (hp_pos : ∀ j ∈ s, 0 < p j)
    (hp_sum : ∀ i : ι, ∑ j ∈ s with i ∈ A j, (p j)⁻¹ ≤ 1)
    (g : ∀ j : κ, ((i : A j) → Ω i.1) → ℝ)
    (hg_meas : ∀ j ∈ s, AEStronglyMeasurable (g j) (Measure.pi fun i : A j ↦ μ i.1))
    (hg_int : ∀ j ∈ s, Integrable (fun y ↦ |g j y| ^ p j) (Measure.pi fun i : A j ↦ μ i.1)) :
    Integrable (fun ω ↦ ∏ j ∈ s, g j ((A j).restrict ω)) (Measure.pi μ) := by
  have haesm : AEStronglyMeasurable (fun ω ↦ ∏ j ∈ s, g j ((A j).restrict ω)) (Measure.pi μ) := by
    refine Finset.aestronglyMeasurable_fun_prod s fun j hj ↦ ?_
    exact (hg_meas j hj).comp_quasiMeasurePreserving
      (measurePreserving_finsetRestrict μ (A j)).quasiMeasurePreserving
  refine ⟨haesm, ?_⟩
  simp only [HasFiniteIntegral]
  have hen : (fun ω ↦ ‖∏ j ∈ s, g j ((A j).restrict ω)‖ₑ) =
      fun ω ↦ ∏ j ∈ s, ENNReal.ofReal |g j ((A j).restrict ω)| := by
    ext ω
    simp only [Real.eNorm_eq_ofReal_abs, Finset.abs_prod]
    exact (prod_ofReal_abs_eq s (fun j ω ↦ g j ((A j).restrict ω)) ω).symm
  rw [hen]
  have hfin := lintegral_prod_finsetRestrict_le μ s A p hp_pos hp_sum
    (fun j y ↦ ENNReal.ofReal |g j y|) fun j hj ↦ aemeasurable_ofReal_abs (hg_meas j hj)
  exact lt_of_le_of_lt hfin (ENNReal.prod_lt_top fun j hj ↦
    lintegral_ofReal_abs_rpow_inv_lt_top (hp_pos j hj) (hg_int j hj))

/-- **Finner's inequality** (real Bochner integral of product of absolute values):
`∫ ω, ∏ j ∈ s, |g j ((A j).restrict ω)| ∂(Measure.pi μ) ≤`
`∏ j ∈ s, (∫ y, |g j y| ^ p j ∂μ_{A j}) ^ (p j)⁻¹`. -/
theorem integral_prod_finsetRestrict_abs_le
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset κ) (A : κ → Finset ι) (p : κ → ℝ)
    (hp_pos : ∀ j ∈ s, 0 < p j)
    (hp_sum : ∀ i : ι, ∑ j ∈ s with i ∈ A j, (p j)⁻¹ ≤ 1)
    (g : ∀ j : κ, ((i : A j) → Ω i.1) → ℝ)
    (hg_meas : ∀ j ∈ s, AEStronglyMeasurable (g j) (Measure.pi fun i : A j ↦ μ i.1))
    (hg_int : ∀ j ∈ s, Integrable (fun y ↦ |g j y| ^ p j) (Measure.pi fun i : A j ↦ μ i.1)) :
    ∫ ω, ∏ j ∈ s, |g j ((A j).restrict ω)| ∂(Measure.pi μ) ≤
      ∏ j ∈ s, (∫ y, |g j y| ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹ := by
  have hint_prod : Integrable (fun ω ↦ ∏ j ∈ s, |g j ((A j).restrict ω)|) (Measure.pi μ) :=
    integrable_prod_finsetRestrict_of_integrable_rpow μ s A p hp_pos hp_sum
      (fun j y ↦ |g j y|)
      (fun j hj ↦ continuous_abs.comp_aestronglyMeasurable (hg_meas j hj))
      (fun j hj ↦ by simpa [abs_abs] using hg_int j hj)
  have hfin := lintegral_prod_finsetRestrict_le μ s A p hp_pos hp_sum
    (fun j y ↦ ENNReal.ofReal |g j y|) fun j hj ↦ aemeasurable_ofReal_abs (hg_meas j hj)
  have hle_top :
      ∏ j ∈ s, (∫⁻ y, (ENNReal.ofReal |g j y|) ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹ ≠
        ⊤ :=
    ne_of_lt (ENNReal.prod_lt_top fun j hj ↦
      lintegral_ofReal_abs_rpow_inv_lt_top (hp_pos j hj) (hg_int j hj))
  have htoReal := ENNReal.toReal_mono hle_top hfin
  have hlhs :
      (∫⁻ ω, ∏ j ∈ s, ENNReal.ofReal |g j ((A j).restrict ω)| ∂(Measure.pi μ)).toReal =
        ∫ ω, ∏ j ∈ s, |g j ((A j).restrict ω)| ∂(Measure.pi μ) := by
    have h_eq : (fun ω ↦ ∏ j ∈ s, ENNReal.ofReal |g j ((A j).restrict ω)|) =
        fun ω ↦ ENNReal.ofReal (∏ j ∈ s, |g j ((A j).restrict ω)|) :=
      funext fun ω ↦ prod_ofReal_abs_eq s (fun j ω ↦ g j ((A j).restrict ω)) ω
    rw [h_eq, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ Finset.prod_nonneg fun j _ ↦ abs_nonneg _)
      hint_prod.aestronglyMeasurable]
  have hrhs :
      (∏ j ∈ s, (∫⁻ y, (ENNReal.ofReal |g j y|) ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^
        (p j)⁻¹).toReal =
        ∏ j ∈ s, (∫ y, |g j y| ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹ := by
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [← ENNReal.toReal_rpow]
    congr 1
    rw [ofReal_abs_rpow_eq (g j) (hp_pos j hj).le, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hg_int j hj).aestronglyMeasurable]
  rw [← hlhs, ← hrhs]
  exact htoReal

/-- **Finner's inequality** (signed Bochner integral bound):
`|∫ ω, ∏ j ∈ s, g j ((A j).restrict ω) ∂(Measure.pi μ)| ≤`
`∏ j ∈ s, (∫ y, |g j y| ^ p j ∂μ_{A j}) ^ (p j)⁻¹`. -/
theorem abs_integral_prod_finsetRestrict_le
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset κ) (A : κ → Finset ι) (p : κ → ℝ)
    (hp_pos : ∀ j ∈ s, 0 < p j)
    (hp_sum : ∀ i : ι, ∑ j ∈ s with i ∈ A j, (p j)⁻¹ ≤ 1)
    (g : ∀ j : κ, ((i : A j) → Ω i.1) → ℝ)
    (hg_meas : ∀ j ∈ s, AEStronglyMeasurable (g j) (Measure.pi fun i : A j ↦ μ i.1))
    (hg_int : ∀ j ∈ s, Integrable (fun y ↦ |g j y| ^ p j) (Measure.pi fun i : A j ↦ μ i.1)) :
    |∫ ω, ∏ j ∈ s, g j ((A j).restrict ω) ∂(Measure.pi μ)| ≤
      ∏ j ∈ s, (∫ y, |g j y| ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹ := by
  calc
    |∫ ω, ∏ j ∈ s, g j ((A j).restrict ω) ∂(Measure.pi μ)|
      ≤ ∫ ω, |∏ j ∈ s, g j ((A j).restrict ω)| ∂(Measure.pi μ) :=
        abs_integral_le_integral_abs
    _ = ∫ ω, ∏ j ∈ s, |g j ((A j).restrict ω)| ∂(Measure.pi μ) := by
        simp_rw [Finset.abs_prod]
    _ ≤ ∏ j ∈ s, (∫ y, |g j y| ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹ :=
        integral_prod_finsetRestrict_abs_le μ s A p hp_pos hp_sum g hg_meas hg_int

/-- **Finner's inequality** for nonnegative real functions:
`∫ ω, ∏ j ∈ s, g j ((A j).restrict ω) ∂(Measure.pi μ) ≤`
`∏ j ∈ s, (∫ y, g j y ^ p j ∂μ_{A j}) ^ (p j)⁻¹`. -/
theorem integral_prod_finsetRestrict_le_of_nonneg
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset κ) (A : κ → Finset ι) (p : κ → ℝ)
    (hp_pos : ∀ j ∈ s, 0 < p j)
    (hp_sum : ∀ i : ι, ∑ j ∈ s with i ∈ A j, (p j)⁻¹ ≤ 1)
    (g : ∀ j : κ, ((i : A j) → Ω i.1) → ℝ)
    (hg_nn : ∀ j ∈ s, ∀ y, 0 ≤ g j y)
    (hg_meas : ∀ j ∈ s, AEStronglyMeasurable (g j) (Measure.pi fun i : A j ↦ μ i.1))
    (hg_int : ∀ j ∈ s, Integrable (fun y ↦ g j y ^ p j) (Measure.pi fun i : A j ↦ μ i.1)) :
    ∫ ω, ∏ j ∈ s, g j ((A j).restrict ω) ∂(Measure.pi μ) ≤
      ∏ j ∈ s, (∫ y, g j y ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹ := by
  have hg_int_abs : ∀ j ∈ s,
      Integrable (fun y ↦ |g j y| ^ p j) (Measure.pi fun i : A j ↦ μ i.1) :=
    fun j hj ↦ (hg_int j hj).congr (Eventually.of_forall fun y ↦ by
      dsimp only; rw [abs_of_nonneg (hg_nn j hj y)])
  have h := integral_prod_finsetRestrict_abs_le μ s A p hp_pos hp_sum g hg_meas hg_int_abs
  have hlhs : (fun ω ↦ ∏ j ∈ s, g j ((A j).restrict ω)) =
      fun ω ↦ ∏ j ∈ s, |g j ((A j).restrict ω)| := funext fun ω ↦
    Finset.prod_congr rfl fun j hj ↦ (abs_of_nonneg (hg_nn j hj _)).symm
  have hrhs : (∏ j ∈ s, (∫ y, |g j y| ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹) =
      ∏ j ∈ s, (∫ y, g j y ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹ :=
    Finset.prod_congr rfl fun j hj ↦ congrArg (· ^ (p j)⁻¹)
      (integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [abs_of_nonneg (hg_nn j hj y)]))
  rw [hlhs, ← hrhs]
  exact h

end BochnerFinner

/-! ### 4. Sharpness Witness -/

section Witnesses

/- Probability-measure sharpness witness: when a factor measure is not normalized to a probability
measure (here `μ 0 = 2 • dirac true`), the unused-capacity inequality `∑ w_j < 1` breaks Finner's
inequality even for `s = ∅` (or `p = 2` on `{0}`): `∫⁻ f = 2 > √2 = (∫⁻ f^2)^(1/2)`. -/
private theorem finner_probability_sharpness_witness :
    ∃ (μ : Fin 1 → Measure Bool) (A : Fin 1 → Finset (Fin 1)) (p : Fin 1 → ℝ)
      (f : ∀ j : Fin 1, ((i : A j) → Bool) → ℝ≥0∞),
      (∀ j, 0 < p j) ∧
      (∀ i : Fin 1, ∑ j ∈ (Finset.univ : Finset (Fin 1)) with i ∈ A j, (p j)⁻¹ ≤ 1) ∧
      (∀ j, AEMeasurable (f j) (Measure.pi fun i : A j ↦ μ i.1)) ∧
      ∏ j : Fin 1, (∫⁻ y, f j y ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹ <
        ∫⁻ ω, ∏ j : Fin 1, f j ((A j).restrict ω) ∂(Measure.pi μ) := by
  let μ₀ : Measure Bool := (2 : ℝ≥0∞) • Measure.dirac true
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  let μ : Fin 1 → Measure Bool := fun _ ↦ μ₀
  let A : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
  let p : Fin 1 → ℝ := fun _ ↦ 2
  let f : ∀ j : Fin 1, ((i : A j) → Bool) → ℝ≥0∞ := fun _ _ ↦ 1
  refine ⟨μ, A, p, f, fun _ ↦ by norm_num, ?_, fun _ ↦ aemeasurable_const, ?_⟩
  · intro i; rw [Finset.sum_filter]; fin_cases i; simp [A, p]; norm_num
  · have hlhs : ∫⁻ ω, ∏ j : Fin 1, f j ((A j).restrict ω) ∂(Measure.pi μ) = 2 := by
      simp only [f, Finset.prod_const_one, lintegral_const, Measure.pi_univ]
      simp [μ, μ₀]
    have hrhs : ∏ j : Fin 1, (∫⁻ y, f j y ^ p j ∂(Measure.pi fun i : A j ↦ μ i.1)) ^ (p j)⁻¹ =
        (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      simp only [f, ENNReal.one_rpow, lintegral_const, Measure.pi_univ, Fin.prod_univ_one]
      simp [μ, μ₀, p]
    rw [hlhs, hrhs]
    have hlt : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) < (2 : ℝ≥0∞) ^ (1 : ℝ) :=
      ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) (by norm_num)
    simpa using hlt

end Witnesses

end PaperLib.MeasureTheory

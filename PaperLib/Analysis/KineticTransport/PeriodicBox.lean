/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Spatial Box Geometry, Operators, and Integration by Parts

In Lean with standard axioms, periodic spatial box geometry and integration-by-parts calculus on
$[0, L]^d \subseteq \mathbb{R}^d$:

1. Closed and half-open boxes (`KineticTransport.periodicBox`,
   `KineticTransport.periodicHalfOpenBox`), compactness, Borel measurability, Lebesgue volume
   `L ^ d`, and null boundary equivalence.
2. Box periodicity (`KineticTransport.IsBoxPeriodic`) with algebraic and Fréchet-derivative
   closure.
3. Coordinate-direction translation invariance, vanishing of periodic directional derivatives, and
   periodic product integration by parts.
4. Spatial differential operators (`KineticTransport.spatialGrad`, `KineticTransport.spatialDiv`,
   `KineticTransport.spatialLaplacian`), the periodic divergence theorem, Green's identity,
   Dirichlet energy identity, and 1D periodic interval-integral helpers.

## Main declarations

* `KineticTransport.periodicBox`, `KineticTransport.periodicHalfOpenBox`,
  `KineticTransport.volume_periodicBox`, `KineticTransport.IsBoxPeriodic`.
* `KineticTransport.spatialGrad`, `KineticTransport.spatialDiv`,
  `KineticTransport.spatialLaplacian`, `KineticTransport.setIntegral_periodicBox_div_eq_zero`,
  `KineticTransport.setIntegral_periodicBox_mul_div_eq_neg_inner_grad`,
  `KineticTransport.setIntegral_periodicBox_mul_neg_laplacian_eq_inner_grad`,
  `KineticTransport.setIntegral_periodicBox_norm_sq_spatialGrad_eq`.
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

section PeriodicBoxAndIBP

/-- Closed $d$-dimensional periodic box $[0, L]^d \subseteq \mathbb{R}^d$. -/
def periodicBox (d : ℕ) (L : ℝ) : Set (Ed(d)) := {x | ∀ i : Fin d, x i ∈ Icc 0 L}

/-- Definitional unfolding of `periodicBox`. -/
theorem periodicBox_def (d : ℕ) (L : ℝ) :
    periodicBox d L = {x : Ed(d) | ∀ i : Fin d, x i ∈ Icc 0 L} := rfl

/-- Membership characterization for `periodicBox`. -/
@[simp, grind =]
theorem mem_periodicBox_iff (d : ℕ) (L : ℝ) (x : Ed(d)) :
    x ∈ periodicBox d L ↔ ∀ i : Fin d, x i ∈ Icc 0 L := Iff.rfl

/-- Half-open fundamental periodic box $[0, L)^d \subseteq \mathbb{R}^d$. -/
def periodicHalfOpenBox (d : ℕ) (L : ℝ) : Set (Ed(d)) := {x | ∀ i : Fin d, x i ∈ Ico 0 L}

/-- Definitional unfolding of `periodicHalfOpenBox`. -/
theorem periodicHalfOpenBox_def (d : ℕ) (L : ℝ) :
    periodicHalfOpenBox d L = {x : Ed(d) | ∀ i : Fin d, x i ∈ Ico 0 L} := rfl

/-- Membership characterization for `periodicHalfOpenBox`. -/
@[simp, grind =]
theorem mem_periodicHalfOpenBox_iff (d : ℕ) (L : ℝ) (x : Ed(d)) :
    x ∈ periodicHalfOpenBox d L ↔ ∀ i : Fin d, x i ∈ Ico 0 L := Iff.rfl

/-- The half-open periodic box is contained in the closed periodic box. -/
theorem periodicHalfOpenBox_subset_periodicBox (d : ℕ) (L : ℝ) :
    periodicHalfOpenBox d L ⊆ periodicBox d L :=
  fun _ hx i ↦ Ico_subset_Icc_self (hx i)

/-- The origin lies in `periodicBox d L` whenever `0 ≤ L`. -/
theorem zero_mem_periodicBox {d : ℕ} {L : ℝ} (hL : 0 ≤ L) : (0 : Ed(d)) ∈ periodicBox d L :=
  fun _ ↦ ⟨le_rfl, hL⟩

/-- The origin lies in `periodicHalfOpenBox d L` whenever `0 < L`. -/
theorem zero_mem_periodicHalfOpenBox {d : ℕ} {L : ℝ} (hL : 0 < L) :
    (0 : Ed(d)) ∈ periodicHalfOpenBox d L :=
  fun _ ↦ ⟨le_rfl, hL⟩

/-- `periodicBox d L` is compact for every dimension `d` and side length `L`. -/
theorem isCompact_periodicBox (d : ℕ) (L : ℝ) : IsCompact (periodicBox d L) := by
  let e : Ed(d) ≃ₜ (Fin d → ℝ) := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hpre : periodicBox d L = e ⁻¹' (Set.pi univ fun _ : Fin d ↦ Icc (0 : ℝ) L) := by
    ext x
    simp only [mem_periodicBox_iff, mem_preimage, mem_univ_pi]
    rfl
  rw [hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- `periodicBox d L` is closed. -/
theorem isClosed_periodicBox (d : ℕ) (L : ℝ) : IsClosed (periodicBox d L) :=
  (isCompact_periodicBox d L).isClosed

/-- `periodicBox d L` is Borel measurable. -/
theorem measurableSet_periodicBox (d : ℕ) (L : ℝ) : MeasurableSet (periodicBox d L) :=
  (isClosed_periodicBox d L).measurableSet

/-- `periodicHalfOpenBox d L` is Borel measurable. -/
theorem measurableSet_periodicHalfOpenBox (d : ℕ) (L : ℝ) :
    MeasurableSet (periodicHalfOpenBox d L) := by
  have heq : periodicHalfOpenBox d L = ⋂ i : Fin d, {x : Ed(d) | x i ∈ Ico 0 L} := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

/-- `periodicBox d L` has finite Lebesgue measure. -/
theorem measure_periodicBox_lt_top (d : ℕ) (L : ℝ) : volume (periodicBox d L) < ⊤ :=
  (isCompact_periodicBox d L).measure_lt_top

/-- `periodicHalfOpenBox d L` has finite Lebesgue measure. -/
theorem measure_periodicHalfOpenBox_lt_top (d : ℕ) (L : ℝ) :
    volume (periodicHalfOpenBox d L) < ⊤ :=
  (measure_mono (periodicHalfOpenBox_subset_periodicBox d L)).trans_lt
    (measure_periodicBox_lt_top d L)

/-- Lebesgue volume of `periodicBox d L` for `0 ≤ L` is `ENNReal.ofReal (L ^ d)`. -/
theorem volume_periodicBox {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    volume (periodicBox d L) = ENNReal.ofReal (L ^ d) := by
  have hpre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) L) =
      periodicBox d L := by
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_periodicBox_iff]
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_pow hL]

/-- Real Lebesgue volume of `periodicBox d L` for `0 ≤ L` is `L ^ d`. -/
theorem volume_real_periodicBox {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    volume.real (periodicBox d L) = L ^ d := by
  rw [Measure.real, volume_periodicBox hL, ENNReal.toReal_ofReal (pow_nonneg hL d)]

/-- Each coordinate hyperplane `{x : Ed(d) | x i = c}` has zero Lebesgue measure. -/
theorem volume_coord_eq_zero (d : ℕ) (i : Fin d) (c : ℝ) :
    volume {x : Ed(d) | x i = c} = 0 := by
  let K : Submodule ℝ (Ed(d)) := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  have hK_lt : K < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
    simp [K] at hmem
  have hK0 : volume (K : Set (Ed(d))) = 0 := Measure.addHaar_submodule volume K hK_lt.ne
  have hpre : (fun x : Ed(d) ↦ x + (-c) • EuclideanSpace.single i (1 : ℝ)) ⁻¹' (K : Set (Ed(d))) =
      {x : Ed(d) | x i = c} := by
    ext x
    simp [K, LinearMap.mem_ker, add_neg_eq_zero]
  have hmp := measurePreserving_add_right (volume : Measure (Ed(d)))
    ((-c) • EuclideanSpace.single i 1)
  rw [← hpre, hmp.measure_preimage K.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet]
  exact hK0

/-- `periodicHalfOpenBox d L` and `periodicBox d L` agree up to a null set. -/
theorem periodicHalfOpenBox_ae_eq_periodicBox {d : ℕ} {L : ℝ} :
    periodicHalfOpenBox d L =ᵐ[volume] periodicBox d L := by
  have hdiff_sub : periodicBox d L \ periodicHalfOpenBox d L ⊆
      ⋃ i : Fin d, {x : Ed(d) | x i = L} := by
    intro x hx
    simp only [Set.mem_sdiff, mem_periodicBox_iff, mem_periodicHalfOpenBox_iff, not_forall] at hx
    obtain ⟨i, hi⟩ := hx.2
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hmem := hx.1 i
    exact le_antisymm hmem.2 (not_lt.mp fun hlt ↦ hi ⟨hmem.1, hlt⟩)
  have hdiff0 : volume (periodicBox d L \ periodicHalfOpenBox d L) = 0 :=
    measure_mono_null hdiff_sub (measure_iUnion_null fun i ↦ volume_coord_eq_zero d i L)
  have hsub0 : volume (periodicHalfOpenBox d L \ periodicBox d L) = 0 := by
    rw [sdiff_eq_empty.mpr (periodicHalfOpenBox_subset_periodicBox d L), measure_empty]
  rw [ae_eq_set]
  exact ⟨hsub0, hdiff0⟩

/-- Integrating over `periodicBox d L` equals integrating over `periodicHalfOpenBox d L`. -/
theorem setIntegral_periodicBox_eq_periodicHalfOpenBox {d : ℕ} {L : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Ed(d) → E) :
    ∫ x in periodicBox d L, g x = ∫ x in periodicHalfOpenBox d L, g x :=
  setIntegral_congr_set (periodicHalfOpenBox_ae_eq_periodicBox (d := d) (L := L)).symm

/-- Periodicity with period `L` along every coordinate axis of `Ed(d)`. -/
def IsBoxPeriodic {α : Type*} (d : ℕ) (L : ℝ) (g : Ed(d) → α) : Prop :=
  ∀ (x : Ed(d)) (i : Fin d), g (x + L • EuclideanSpace.single i 1) = g x

/-- Definitional unfolding of `IsBoxPeriodic`. -/
theorem isBoxPeriodic_def {α : Type*} (d : ℕ) (L : ℝ) (g : Ed(d) → α) :
    IsBoxPeriodic d L g =
      ∀ (x : Ed(d)) (i : Fin d), g (x + L • EuclideanSpace.single i 1) = g x := rfl

/-- Characterization of `IsBoxPeriodic`. -/
@[simp, grind =]
theorem isBoxPeriodic_iff {α : Type*} (d : ℕ) (L : ℝ) (g : Ed(d) → α) :
    IsBoxPeriodic d L g ↔
      ∀ (x : Ed(d)) (i : Fin d), g (x + L • EuclideanSpace.single i 1) = g x := Iff.rfl

/-- Constant functions are box-periodic. -/
theorem isBoxPeriodic_const {α : Type*} (d : ℕ) (L : ℝ) (c : α) :
    IsBoxPeriodic d L (fun _ ↦ c) := fun _ _ ↦ rfl

section BoxPeriodicClosure

variable {d : ℕ} {L : ℝ}

/-- Addition preserves `IsBoxPeriodic`. -/
theorem IsBoxPeriodic.add {α : Type*} [Add α] {f g : Ed(d) → α} (hf : IsBoxPeriodic d L f)
    (hg : IsBoxPeriodic d L g) : IsBoxPeriodic d L (fun x ↦ f x + g x) :=
  fun x i ↦ by dsimp only; rw [hf x i, hg x i]

/-- Negation preserves `IsBoxPeriodic`. -/
theorem IsBoxPeriodic.neg {α : Type*} [Neg α] {f : Ed(d) → α} (hf : IsBoxPeriodic d L f) :
    IsBoxPeriodic d L (fun x ↦ -f x) :=
  fun x i ↦ by dsimp only; rw [hf x i]

/-- Subtraction preserves `IsBoxPeriodic`. -/
theorem IsBoxPeriodic.sub {α : Type*} [Sub α] {f g : Ed(d) → α} (hf : IsBoxPeriodic d L f)
    (hg : IsBoxPeriodic d L g) : IsBoxPeriodic d L (fun x ↦ f x - g x) :=
  fun x i ↦ by dsimp only; rw [hf x i, hg x i]

/-- Pointwise multiplication preserves `IsBoxPeriodic`. -/
theorem IsBoxPeriodic.mul {α : Type*} [Mul α] {f g : Ed(d) → α} (hf : IsBoxPeriodic d L f)
    (hg : IsBoxPeriodic d L g) : IsBoxPeriodic d L (fun x ↦ f x * g x) :=
  fun x i ↦ by dsimp only; rw [hf x i, hg x i]

/-- Scalar multiplication preserves `IsBoxPeriodic`. -/
theorem IsBoxPeriodic.smul {R α : Type*} [SMul R α] {c : Ed(d) → R} {f : Ed(d) → α}
    (hc : IsBoxPeriodic d L c) (hf : IsBoxPeriodic d L f) :
    IsBoxPeriodic d L (fun x ↦ c x • f x) :=
  fun x i ↦ by dsimp only; rw [hc x i, hf x i]

/-- Pointwise inner product preserves `IsBoxPeriodic`. -/
theorem IsBoxPeriodic.inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ed(d) → E} (hf : IsBoxPeriodic d L f) (hg : IsBoxPeriodic d L g) :
    IsBoxPeriodic d L (fun x ↦ ⟪f x, g x⟫) :=
  fun x i ↦ by dsimp only; rw [hf x i, hg x i]

/-- Post-composition preserves `IsBoxPeriodic`. -/
theorem IsBoxPeriodic.comp {α β : Type*} (h : α → β) {f : Ed(d) → α}
    (hf : IsBoxPeriodic d L f) : IsBoxPeriodic d L (fun x ↦ h (f x)) :=
  fun x i ↦ by dsimp only; rw [hf x i]

/-- Fréchet derivative preserves `IsBoxPeriodic`. -/
theorem IsBoxPeriodic.fderiv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ed(d) → E} (hf : IsBoxPeriodic d L f) : IsBoxPeriodic d L (fderiv ℝ f) := by
  intro x i
  exact Function.Periodic.fderiv (fun y ↦ hf y i) x

/-- Directional Fréchet derivative preserves `IsBoxPeriodic`. -/
theorem IsBoxPeriodic.fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ed(d) → E} (hf : IsBoxPeriodic d L f) (w : Ed(d)) :
    IsBoxPeriodic d L (fun x ↦ fderiv ℝ f x w) := fun x i ↦ by
  dsimp only
  rw [hf.fderiv_periodic x i]

end BoxPeriodicClosure

/-- Translation invariance of the periodic box integral along coordinate directions for
`h ∈ Ioo 0 L`. -/
private theorem setIntegral_periodicHalfOpenBox_add_smul_single_Ioo {d : ℕ} {L h : ℝ}
    (hh0 : 0 < h) (hhL : h < L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Ed(d) → E} (hg_per : IsBoxPeriodic d L g) (hg_int : IntegrableOn g (periodicBox d L))
    (i : Fin d) :
    ∫ x in periodicHalfOpenBox d L, g (x + h • EuclideanSpace.single i 1) =
      ∫ x in periodicHalfOpenBox d L, g x := by
  let e : Ed(d) := EuclideanSpace.single i 1
  let D := periodicHalfOpenBox d L
  let D₁ : Set (Ed(d)) := {x ∈ D | x i < L - h}
  let D₂ : Set (Ed(d)) := {x ∈ D | L - h ≤ x i}
  let E₁ : Set (Ed(d)) := {y ∈ D | h ≤ y i}
  let E₂ : Set (Ed(d)) := {y ∈ D | y i < h}
  have hD_meas : MeasurableSet D := measurableSet_periodicHalfOpenBox d L
  have hproj : Measurable (fun x : Ed(d) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hD₁_meas : MeasurableSet D₁ := hD_meas.inter (measurableSet_lt hproj measurable_const)
  have hD₂_meas : MeasurableSet D₂ := hD_meas.inter (measurableSet_le measurable_const hproj)
  have hE₁_meas : MeasurableSet E₁ := hD_meas.inter (measurableSet_le measurable_const hproj)
  have hE₂_meas : MeasurableSet E₂ := hD_meas.inter (measurableSet_lt hproj measurable_const)
  have hD_union : D₁ ∪ D₂ = D := by
    ext x
    simp only [D₁, D₂, mem_union, mem_sep_iff]
    exact ⟨fun hx ↦ hx.elim And.left And.left,
      fun hx ↦ (lt_or_ge (x i) (L - h)).imp (fun hlt ↦ ⟨hx, hlt⟩) fun hge ↦ ⟨hx, hge⟩⟩
  have hE_union : E₁ ∪ E₂ = D := by
    ext y
    simp only [E₁, E₂, mem_union, mem_sep_iff]
    exact ⟨fun hy ↦ hy.elim And.left And.left,
      fun hy ↦ (le_or_gt h (y i)).imp (fun hle ↦ ⟨hy, hle⟩) fun hgt ↦ ⟨hy, hgt⟩⟩
  have hD_disj : Disjoint D₁ D₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ not_le.mpr h1.2 h2.2
  have hE_disj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun y h1 h2 ↦ not_lt.mpr h1.2 h2.2
  have he_i : e i = 1 := by simp [e]
  have he_ne : ∀ {j : Fin d}, j ≠ i → e j = 0 := fun {j} hj ↦ by
    dsimp [e]; exact Pi.single_eq_of_ne hj 1
  have hpre₁ : (fun x ↦ x + h • e) ⁻¹' E₁ = D₁ := by
    ext x
    simp only [E₁, D₁, D, mem_preimage, mem_periodicHalfOpenBox_iff]
    constructor
    · rintro ⟨hx, hge⟩
      have hi1 : (x + h • e) i = x i + h := by simp [he_i]
      have hx' : 0 ≤ x i + h ∧ x i + h < L := hi1 ▸ hx i
      have hge' : h ≤ x i + h := hi1 ▸ hge
      refine ⟨fun j ↦ ?_, by linarith⟩
      by_cases hji : j = i
      · subst hji; exact ⟨by linarith, by linarith⟩
      · have hj1 : (x + h • e) j = x j := by simp [he_ne hji]
        exact hj1 ▸ hx j
    · rintro ⟨hx, hlt⟩
      have hi1 : (x + h • e) i = x i + h := by simp [he_i]
      refine ⟨fun j ↦ ?_, by rw [hi1]; linarith [(hx i).1]⟩
      by_cases hji : j = i
      · subst hji; rw [hi1]; exact ⟨by linarith [(hx j).1], by linarith⟩
      · have hj1 : (x + h • e) j = x j := by simp [he_ne hji]
        rw [hj1]; exact hx j
  have hpre₂ : (fun x ↦ x + (h - L) • e) ⁻¹' E₂ = D₂ := by
    ext x
    simp only [E₂, D₂, D, mem_preimage, mem_periodicHalfOpenBox_iff]
    constructor
    · rintro ⟨hx, hlt⟩
      have hi1 : (x + (h - L) • e) i = x i + (h - L) := by simp [he_i]
      have hx' : 0 ≤ x i + (h - L) ∧ x i + (h - L) < L := hi1 ▸ hx i
      have hlt' : x i + (h - L) < h := hi1 ▸ hlt
      refine ⟨fun j ↦ ?_, by linarith⟩
      by_cases hji : j = i
      · subst hji; exact ⟨by linarith, by linarith⟩
      · have hj1 : (x + (h - L) • e) j = x j := by simp [he_ne hji]
        exact hj1 ▸ hx j
    · rintro ⟨hx, hge⟩
      have hi1 : (x + (h - L) • e) i = x i + (h - L) := by simp [he_i]
      refine ⟨fun j ↦ ?_, by rw [hi1]; linarith [(hx i).2]⟩
      by_cases hji : j = i
      · subst hji; rw [hi1]; exact ⟨by linarith, by linarith [(hx j).2]⟩
      · have hj1 : (x + (h - L) • e) j = x j := by simp [he_ne hji]
        rw [hj1]; exact hx j
  have hgD : IntegrableOn g D := hg_int.mono_set (periodicHalfOpenBox_subset_periodicBox d L)
  have hgE₁ : IntegrableOn g E₁ := hgD.mono_set fun _ h ↦ h.1
  have hgE₂ : IntegrableOn g E₂ := hgD.mono_set fun _ h ↦ h.1
  have mp₁ := measurePreserving_add_right (volume : Measure (Ed(d))) (h • e)
  have emb₁ := measurableEmbedding_addRight (h • e)
  have mp₂ := measurePreserving_add_right (volume : Measure (Ed(d))) ((h - L) • e)
  have emb₂ := measurableEmbedding_addRight ((h - L) • e)
  have hint₁ : IntegrableOn (fun x ↦ g (x + h • e)) D₁ := by
    rw [← hpre₁]; exact (mp₁.integrableOn_comp_preimage emb₁).mpr hgE₁
  have hshift_eq : ∀ x, g (x + h • e) = g (x + (h - L) • e) := fun x ↦ by
    have heq : x + h • e = (x + (h - L) • e) + L • e := by
      rw [add_assoc, ← add_smul, sub_add_cancel]
    rw [heq, hg_per]
  have hint₂' : IntegrableOn (fun x ↦ g (x + (h - L) • e)) D₂ := by
    rw [← hpre₂]; exact (mp₂.integrableOn_comp_preimage emb₂).mpr hgE₂
  have hint₂ : IntegrableOn (fun x ↦ g (x + h • e)) D₂ := by
    simpa only [hshift_eq] using hint₂'
  have hI₁ : ∫ x in D₁, g (x + h • e) = ∫ y in E₁, g y := by
    rw [← hpre₁]; exact mp₁.setIntegral_preimage_emb emb₁ g E₁
  have hI₂ : ∫ x in D₂, g (x + h • e) = ∫ y in E₂, g y := by
    simp_rw [hshift_eq]; rw [← hpre₂]; exact mp₂.setIntegral_preimage_emb emb₂ g E₂
  change ∫ x in D, g (x + h • e) = ∫ x in D, g x
  nth_rw 1 [← hD_union]
  rw [setIntegral_union hD_disj hD₂_meas hint₁ hint₂, hI₁, hI₂,
    ← setIntegral_union hE_disj hE₂_meas hgE₁ hgE₂, hE_union]

/-- Translation invariance of the periodic box integral along coordinate directions for
`h ∈ Ioo (-L) L`. -/
theorem setIntegral_periodicBox_add_smul_single {d : ℕ} {L h : ℝ}
    (hh1 : -L < h) (hh2 : h < L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Ed(d) → E} (hg_per : IsBoxPeriodic d L g) (hg_int : IntegrableOn g (periodicBox d L))
    (i : Fin d) :
    ∫ x in periodicBox d L, g (x + h • EuclideanSpace.single i 1) =
      ∫ x in periodicBox d L, g x := by
  rw [setIntegral_periodicBox_eq_periodicHalfOpenBox,
    setIntegral_periodicBox_eq_periodicHalfOpenBox]
  rcases lt_trichotomy h 0 with hh_neg | rfl | hh_pos
  · have hper' : ∀ x, g (x + h • EuclideanSpace.single i 1) =
        g (x + (h + L) • EuclideanSpace.single i 1) := fun x ↦ by
      rw [show x + (h + L) • EuclideanSpace.single i (1 : ℝ) =
        (x + h • EuclideanSpace.single i 1) + L • EuclideanSpace.single i 1 by
        rw [add_assoc, ← add_smul], hg_per]
    simp_rw [hper']
    exact setIntegral_periodicHalfOpenBox_add_smul_single_Ioo (by linarith) (by linarith)
      hg_per hg_int i
  · simp
  · exact setIntegral_periodicHalfOpenBox_add_smul_single_Ioo hh_pos hh2 hg_per hg_int i

/-- Vanishing of the integral of a periodic directional derivative over `periodicBox d L`
(proved via translation invariance and differentiation under the integral sign). -/
theorem setIntegral_periodicBox_fderiv_single_eq_zero {d : ℕ} {L : ℝ} (hL : 0 < L)
    {g : Ed(d) → ℝ} (hg : ContDiff ℝ 1 g) (hg_per : IsBoxPeriodic d L g) (i : Fin d) :
    ∫ x in periodicBox d L, fderiv ℝ g x (EuclideanSpace.single i 1) = 0 := by
  let e : Ed(d) := EuclideanSpace.single i 1
  let F : ℝ → ℝ := fun h ↦ ∫ x in periodicBox d L, g (x + h • e)
  have hg_int : IntegrableOn g (periodicBox d L) :=
    hg.continuous.continuousOn.integrableOn_compact (isCompact_periodicBox d L)
  have hF_const : F =ᶠ[𝓝 0] fun _ ↦ ∫ x in periodicBox d L, g x := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hL) hL] with h hh
    exact setIntegral_periodicBox_add_smul_single hh.1 hh.2 hg_per hg_int i
  have hderiv0 : HasDerivAt F 0 0 := (hasDerivAt_const 0 _).congr_of_eventuallyEq hF_const
  let μ : Measure (Ed(d)) := volume.restrict (periodicBox d L)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using measure_periodicBox_lt_top d L⟩
  let s : Set ℝ := closedBall (0 : ℝ) (L / 2)
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := closedBall_mem_nhds 0 (half_pos hL)
  have hcont_fd : Continuous fun p : ℝ × Ed(d) ↦ fderiv ℝ g (p.2 + p.1 • e) e :=
    ((hg.continuous_fderiv one_ne_zero).comp
      (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) (L / 2)).prod
    (isCompact_periodicBox d L)).exists_bound_of_continuousOn hcont_fd.continuousOn
  have hbound : ∀ᵐ x ∂μ, ∀ h ∈ s, ‖fderiv ℝ g (x + h • e) e‖ ≤ C := by
    filter_upwards [ae_restrict_mem (measurableSet_periodicBox d L)] with x hx h hh
    exact hC (h, x) ⟨hh, hx⟩
  have hderiv_int : HasDerivAt F (∫ x in periodicBox d L, fderiv ℝ g x e) 0 := by
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun h x ↦ g (x + h • e)) (F' := fun h x ↦ fderiv ℝ g (x + h • e) e)
      (bound := fun _ ↦ C) hs_nhds
      (Eventually.of_forall fun h ↦ by
        have hc : Continuous (fun x : Ed(d) ↦ g (x + h • e)) :=
          hg.continuous.comp (continuous_id.add continuous_const)
        exact hc.aestronglyMeasurable)
      (by simpa only [zero_smul, add_zero] using hg_int.integrable)
      (hcont_fd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      hbound (integrable_const C)
      (Eventually.of_forall fun x h _ ↦
        ((hg.differentiable one_ne_zero (x + h • e)).hasFDerivAt.comp_hasDerivAt h
          (((hasDerivAt_id h).smul_const e).const_add x)).congr_deriv (by simp))
    simpa [F, μ] using hres.2
  exact hderiv_int.unique hderiv0

/-- Periodic integration by parts along a single coordinate direction on `periodicBox d L`. -/
theorem setIntegral_periodicBox_mul_fderiv_eq_neg {d : ℕ} {L : ℝ} (hL : 0 < L)
    {u v : Ed(d) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_per : IsBoxPeriodic d L u) (hv_per : IsBoxPeriodic d L v) (i : Fin d) :
    ∫ x in periodicBox d L, u x * fderiv ℝ v x (EuclideanSpace.single i 1) =
      -∫ x in periodicBox d L, fderiv ℝ u x (EuclideanSpace.single i 1) * v x := by
  let e : Ed(d) := EuclideanSpace.single i 1
  have h0 := setIntegral_periodicBox_fderiv_single_eq_zero hL (hu.mul hv) (hu_per.mul hv_per) i
  have hsum : (fun x ↦ fderiv ℝ (fun y ↦ u y * v y) x e) =
      fun x ↦ u x * fderiv ℝ v x e + fderiv ℝ u x e * v x := funext fun x ↦ by
    rw [fderiv_fun_mul (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hK := isCompact_periodicBox d L
  have hint1 : IntegrableOn (fun x ↦ u x * fderiv ℝ v x e) (periodicBox d L) :=
    (hu.continuous.mul ((hv.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).continuousOn.integrableOn_compact hK
  have hint2 : IntegrableOn (fun x ↦ fderiv ℝ u x e * v x) (periodicBox d L) :=
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hv.continuous).continuousOn.integrableOn_compact hK
  rw [hsum, integral_add hint1 hint2] at h0
  linarith

/-- Spatial gradient $\nabla_x \varphi(x) \in \mathbb{R}^d$ in standard coordinates. -/
def spatialGrad (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) : Ed(d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `spatialGrad`. -/
theorem spatialGrad_def (d : ℕ) (φ : Ed(d) → ℝ) :
    spatialGrad d φ = fun x ↦
      (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) :=
  rfl

/-- Coordinate application lemma for `spatialGrad`. -/
@[simp, grind =]
theorem spatialGrad_apply (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) (i : Fin d) :
    spatialGrad d φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := rfl

/-- `spatialGrad d φ x` equals Mathlib's `gradient φ x`. -/
theorem spatialGrad_eq_gradient (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) :
    spatialGrad d φ x = gradient φ x := by
  ext i
  have h1 : fderiv ℝ φ x (EuclideanSpace.single i 1) =
      ⟪gradient φ x, EuclideanSpace.single i 1⟫ := by
    rw [← toDual_gradient (𝕜 := ℝ) (F := Ed(d)), InnerProductSpace.toDual_apply_apply]
  rw [spatialGrad_apply, h1, EuclideanSpace.inner_single_right]
  simp

/-- Inner product of `spatialGrad d φ x` with any vector `w` equals `fderiv ℝ φ x w`. -/
theorem inner_spatialGrad_eq_fderiv (d : ℕ) (φ : Ed(d) → ℝ) (x w : Ed(d)) :
    ⟪spatialGrad d φ x, w⟫ = fderiv ℝ φ x w := by
  rw [spatialGrad_eq_gradient, inner_gradient_left]

/-- Periodicity of `spatialGrad`. -/
theorem IsBoxPeriodic.spatialGrad {d : ℕ} {L : ℝ} {φ : Ed(d) → ℝ}
    (hφ : IsBoxPeriodic d L φ) : IsBoxPeriodic d L (spatialGrad d φ) := by
  intro x j
  ext i
  simp only [spatialGrad_apply]
  exact hφ.fderiv_apply (EuclideanSpace.single i 1) x j

/-- Regularity of `spatialGrad` for `C^{m+1}` scalar functions. -/
theorem contDiff_spatialGrad {d : ℕ} {m n : WithTop ℕ∞} {φ : Ed(d) → ℝ}
    (hφ : ContDiff ℝ n φ) (hmn : m + 1 ≤ n) : ContDiff ℝ m (spatialGrad d φ) := by
  rw [show spatialGrad d φ = gradient φ from funext (spatialGrad_eq_gradient d φ)]
  exact (InnerProductSpace.toDual ℝ (Ed(d))).symm.contDiff.comp (hφ.fderiv_right hmn)

/-- Spatial divergence $\nabla_x \cdot F(x) = \sum_{i=1}^d \partial_{x_i} F_i(x)$. -/
def spatialDiv (d : ℕ) (F : Ed(d) → Ed(d)) (x : Ed(d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `spatialDiv`. -/
theorem spatialDiv_def (d : ℕ) (F : Ed(d) → Ed(d)) :
    spatialDiv d F = fun x ↦
      ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := rfl

/-- Pointwise evaluation lemma for `spatialDiv`. -/
@[simp, grind =]
theorem spatialDiv_apply (d : ℕ) (F : Ed(d) → Ed(d)) (x : Ed(d)) :
    spatialDiv d F x = ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := rfl

/-- Coordinate Fréchet derivative agrees with coordinate projection of `fderiv`. -/
theorem fderiv_coord_apply {d : ℕ} {F : Ed(d) → Ed(d)} {x : Ed(d)}
    (hF : DifferentiableAt ℝ F x) (i : Fin d) (w : Ed(d)) :
    fderiv ℝ (fun y ↦ F y i) x w = fderiv ℝ F x w i := by
  have hc := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  exact congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L w) hc

/-- `spatialDiv` equals the sum of diagonal inner products of `fderiv ℝ F x`. -/
theorem spatialDiv_eq_sum_inner_fderiv {d : ℕ} {F : Ed(d) → Ed(d)} {x : Ed(d)}
    (hF : DifferentiableAt ℝ F x) :
    spatialDiv d F x =
      ∑ i : Fin d, ⟪fderiv ℝ F x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_coord_apply hF i, EuclideanSpace.inner_single_right]
  simp

/-- Periodicity of `spatialDiv`. -/
theorem IsBoxPeriodic.spatialDiv {d : ℕ} {L : ℝ} {F : Ed(d) → Ed(d)}
    (hF : IsBoxPeriodic d L F) : IsBoxPeriodic d L (spatialDiv d F) := by
  intro x j
  simp only [spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (hF.comp (fun v : Ed(d) ↦ v i)).fderiv_apply (EuclideanSpace.single i 1) x j

/-- Regularity of `spatialDiv` for `C^{m+1}` vector fields. -/
theorem contDiff_spatialDiv {d : ℕ} {m n : WithTop ℕ∞} {F : Ed(d) → Ed(d)}
    (hF : ContDiff ℝ n F) (hmn : m + 1 ≤ n) : ContDiff ℝ m (spatialDiv d F) := by
  refine ContDiff.sum fun i _ ↦ ?_
  have hFi : ContDiff ℝ n (fun y ↦ F y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
  exact (hFi.fderiv_right hmn).clm_apply contDiff_const

/-- Spatial Laplacian $\Delta_x \varphi(x) = \sum_{i=1}^d \partial_{x_i}^2 \varphi(x)$. -/
def spatialLaplacian (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1)

/-- Definitional unfolding of `spatialLaplacian`. -/
theorem spatialLaplacian_def (d : ℕ) (φ : Ed(d) → ℝ) :
    spatialLaplacian d φ = fun x ↦
      ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := rfl

/-- Pointwise evaluation lemma for `spatialLaplacian`. -/
@[simp, grind =]
theorem spatialLaplacian_apply (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) :
    spatialLaplacian d φ x =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := rfl

/-- Divergence of the spatial gradient equals the spatial Laplacian. -/
theorem spatialDiv_spatialGrad_eq_spatialLaplacian (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) :
    spatialDiv d (spatialGrad d φ) x = spatialLaplacian d φ x := rfl

/-- Periodicity of `spatialLaplacian`. -/
theorem IsBoxPeriodic.spatialLaplacian {d : ℕ} {L : ℝ} {φ : Ed(d) → ℝ}
    (hφ : IsBoxPeriodic d L φ) : IsBoxPeriodic d L (spatialLaplacian d φ) :=
  hφ.spatialGrad.spatialDiv

/-- Periodic divergence theorem: the box integral of `spatialDiv d F` vanishes. -/
theorem setIntegral_periodicBox_div_eq_zero {d : ℕ} {L : ℝ} (hL : 0 < L)
    {F : Ed(d) → Ed(d)} (hF : ContDiff ℝ 1 F) (hF_per : IsBoxPeriodic d L F) :
    ∫ x in periodicBox d L, spatialDiv d F x = 0 := by
  have hK := isCompact_periodicBox d L
  have hint : ∀ i ∈ Finset.univ, IntegrableOn
      (fun x ↦ fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)) (periodicBox d L) :=
    fun i _ ↦ ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact hK
  simp_rw [spatialDiv_apply]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun i _ ↦ setIntegral_periodicBox_fderiv_single_eq_zero hL
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF) (hF_per.comp (fun v : Ed(d) ↦ v i)) i

/-- Periodic integration by parts pairing scalar `u` with `spatialDiv d F`. -/
theorem setIntegral_periodicBox_mul_div_eq_neg_inner_grad {d : ℕ} {L : ℝ} (hL : 0 < L)
    {u : Ed(d) → ℝ} {F : Ed(d) → Ed(d)} (hu : ContDiff ℝ 1 u) (hF : ContDiff ℝ 1 F)
    (hu_per : IsBoxPeriodic d L u) (hF_per : IsBoxPeriodic d L F) :
    ∫ x in periodicBox d L, u x * spatialDiv d F x =
      -∫ x in periodicBox d L, ⟪spatialGrad d u x, F x⟫ := by
  have hK := isCompact_periodicBox d L
  have huFi : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ F y i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
  have hint1 : ∀ i ∈ Finset.univ, IntegrableOn
      (fun x ↦ u x * fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1))
      (periodicBox d L) := fun i _ ↦
    (hu.continuous.mul (((huFi i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).continuousOn.integrableOn_compact hK
  have hint2 : ∀ i ∈ Finset.univ, IntegrableOn
      (fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) * F x i) (periodicBox d L) := fun i _ ↦
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        hF.continuous)).continuousOn.integrableOn_compact hK
  have hlhs : ∫ x in periodicBox d L, u x * spatialDiv d F x =
      ∑ i : Fin d, ∫ x in periodicBox d L,
        u x * fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
    simp_rw [spatialDiv_apply, Finset.mul_sum]
    exact integral_finsetSum _ hint1
  have hrhs : ∫ x in periodicBox d L, ⟪spatialGrad d u x, F x⟫ =
      ∑ i : Fin d, ∫ x in periodicBox d L,
        fderiv ℝ u x (EuclideanSpace.single i 1) * F x i := by
    simp_rw [PiLp.inner_apply, spatialGrad_apply, RCLike.inner_apply, conj_trivial,
      mul_comm (F _ _)]
    exact integral_finsetSum _ hint2
  rw [hlhs, hrhs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact setIntegral_periodicBox_mul_fderiv_eq_neg hL hu (huFi i) hu_per
    (hF_per.comp (fun v : Ed(d) ↦ v i)) i

/-- Periodic Green's identity: $\int_{[0, L]^d} u (-\Delta v) = \int_{[0, L]^d} \langle \nabla u,
\nabla v\rangle$. -/
theorem setIntegral_periodicBox_mul_neg_laplacian_eq_inner_grad {d : ℕ} {L : ℝ} (hL : 0 < L)
    {u v : Ed(d) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hu_per : IsBoxPeriodic d L u) (hv_per : IsBoxPeriodic d L v) :
    ∫ x in periodicBox d L, u x * (-spatialLaplacian d v x) =
      ∫ x in periodicBox d L, ⟪spatialGrad d u x, spatialGrad d v x⟫ := by
  have h1 := setIntegral_periodicBox_mul_div_eq_neg_inner_grad hL hu
    (contDiff_spatialGrad hv (by norm_num)) hu_per hv_per.spatialGrad
  simp_rw [spatialDiv_spatialGrad_eq_spatialLaplacian] at h1
  rw [show (fun x ↦ u x * (-spatialLaplacian d v x)) =
      fun x ↦ -(u x * spatialLaplacian d v x) from funext fun _ ↦ by ring,
    integral_neg, h1, neg_neg]

/-- Periodic Dirichlet energy identity: $\int_{[0, L]^d} \|\nabla v\|^2 =
\int_{[0, L]^d} v (-\Delta v)$. -/
theorem setIntegral_periodicBox_norm_sq_spatialGrad_eq {d : ℕ} {L : ℝ} (hL : 0 < L)
    {v : Ed(d) → ℝ} (hv : ContDiff ℝ 2 v) (hv_per : IsBoxPeriodic d L v) :
    ∫ x in periodicBox d L, ‖spatialGrad d v x‖ ^ 2 =
      ∫ x in periodicBox d L, v x * (-spatialLaplacian d v x) := by
  have h := setIntegral_periodicBox_mul_neg_laplacian_eq_inner_grad hL
    (hv.of_le (by norm_num)) hv hv_per hv_per
  simpa only [real_inner_self_eq_norm_sq] using h.symm

/-- 1D periodic derivative integral vanishes on `[0, L]`. -/
theorem intervalIntegral_deriv_eq_zero_of_periodic {L : ℝ} {g : ℝ → ℝ}
    (hg_per : Function.Periodic g L) (hg_diff : Differentiable ℝ g)
    (hg'_int : IntervalIntegrable (deriv g) volume 0 L) :
    ∫ x in (0 : ℝ)..L, deriv g x = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg_diff x) hg'_int]
  have hL0 : g L = g 0 := by simpa using hg_per 0
  linarith

/-- 1D periodic integration by parts on `[0, L]`. -/
theorem intervalIntegral_mul_deriv_eq_neg_of_periodic {L : ℝ} {u v : ℝ → ℝ}
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ∫ x in (0 : ℝ)..L, u x * deriv v x = -∫ x in (0 : ℝ)..L, deriv u x * v x := by
  have hu' : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hv' : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hderiv : deriv (u * v) = deriv u * v + u * deriv v := funext fun x ↦
    deriv_mul (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)
  have h0 := intervalIntegral_deriv_eq_zero_of_periodic (hu_per.mul hv_per)
    ((hu.differentiable one_ne_zero).mul (hv.differentiable one_ne_zero))
    (by rw [hderiv]; exact ((hu'.mul hv.continuous).add
      (hu.continuous.mul hv')).intervalIntegrable (μ := volume) 0 L)
  rw [hderiv] at h0
  simp only [Pi.add_apply] at h0
  rw [intervalIntegral.integral_add
    ((hu'.mul hv.continuous).intervalIntegrable (μ := volume) 0 L)
    ((hu.continuous.mul hv').intervalIntegrable (μ := volume) 0 L)] at h0
  simp only [Pi.mul_apply] at h0
  linarith

end PeriodicBoxAndIBP

end KineticTransport

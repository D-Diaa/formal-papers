module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.Compactness.Compact

/-!
# Liouville's Theorem for Integrable Harmonic Functions on Euclidean Space

This module defines canonical Lebesgue measure `euclideanVolume d` and the Euclidean Laplacian
on `EuclideanSpace ℝ (Fin d)` via iterated coordinate derivatives, establishing Green's second
identity on hyperrectangles and Liouville's rigidity theorem for nonnegative integrable harmonic
functions on `ℝ^d` (`d ≥ 1`).

## Main declarations

* `Analysis.EllipticPDE.euclideanVolume`: canonical Lebesgue measure on `EuclideanSpace ℝ (Fin d)`
  obtained by pushing forward product Lebesgue measure on `Fin d → ℝ`.
* `Analysis.EllipticPDE.coordPartial`: coordinate partial derivative `∂_{e_i} u(x)` along the
  `i`-th standard Euclidean basis vector.
* `Analysis.EllipticPDE.laplacianEuclidean`: Euclidean Laplacian `Δ u(x) = ∑ i, ∂_{e_i}^2 u(x)`.
* `Analysis.EllipticPDE.IsHarmonicOnUniv`: predicate asserting that `u` on
  `EuclideanSpace ℝ (Fin d)` is `C^2` and satisfies `Δ u = 0` everywhere on `ℝ^d`.
* `Analysis.EllipticPDE.integral_laplacian_mul_eq_of_zero_boundary`: Green's second identity
  `∫ x in Icc a b, Δ u x * φ x ∂(euclideanVolume (n + 1)) =`
  `∫ x in Icc a b, u x * Δ φ x ∂(euclideanVolume (n + 1))` when `φ` and its first coordinate
  partial derivatives vanish on the boundary faces of `Icc a b`.
* `Analysis.EllipticPDE.harmonic_eq_zero_of_nonneg_integrable`: any nonnegative
  `L^1(euclideanVolume (n + 1))` harmonic function on `ℝ^(n + 1)` vanishes identically.
* `Analysis.EllipticPDE.not_exists_pos_integrable_harmonic`: no strictly positive integrable
  harmonic function exists on `ℝ^(n + 1)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff

namespace Analysis.EllipticPDE

private def lpEquiv (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv

/-- Canonical Lebesgue measure on `EuclideanSpace ℝ (Fin d)`, defined as the pushforward of
product Lebesgue measure on `Fin d → ℝ`. -/
def euclideanVolume (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (lpEquiv d).symm volume

/-- Coordinate partial derivative `∂_{e_i} u(x)` of a scalar function `u` on
`EuclideanSpace ℝ (Fin d)` along the `i`-th standard basis vector `EuclideanSpace.single i 1`. -/
def coordPartial {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- The Euclidean Laplacian `Δ u(x) = ∑ i : Fin d, ∂_{e_i}(∂_{e_i} u)(x)` on
`EuclideanSpace ℝ (Fin d)`. -/
def laplacianEuclidean {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, coordPartial (coordPartial u i) i x

/-- A function `u : EuclideanSpace ℝ (Fin d) → ℝ` is harmonic on `ℝ^d` if it is `C^2` and its
Euclidean Laplacian vanishes identically. -/
def IsHarmonicOnUniv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ x : EuclideanSpace ℝ (Fin d), laplacianEuclidean u x = 0

theorem euclideanVolume_def (d : ℕ) :
    euclideanVolume d = Measure.map (WithLp.toLp 2) volume := by
  unfold euclideanVolume
  congr 1

theorem coordPartial_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial u i x = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  simp [coordPartial]

theorem laplacianEuclidean_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    laplacianEuclidean u x = ∑ i : Fin d, coordPartial (coordPartial u i) i x := by
  simp [laplacianEuclidean]

theorem isHarmonicOnUniv_iff {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHarmonicOnUniv u ↔ ContDiff ℝ 2 u ∧ ∀ x, laplacianEuclidean u x = 0 := by
  simp [IsHarmonicOnUniv]

instance (d : ℕ) : Measure.IsOpenPosMeasure (euclideanVolume d) :=
  (lpEquiv d).symm.continuous.isOpenPosMeasure_map (lpEquiv d).symm.surjective

instance (d : ℕ) : SigmaFinite (euclideanVolume d) :=
  (lpEquiv d).symm.toHomeomorph.measurableEmbedding.sigmaFinite_map

section CalculusHelpers

private lemma measurePreserving_lpEquiv (d : ℕ) :
    MeasurePreserving (lpEquiv d) (euclideanVolume d) volume := by
  have hemp : MeasurePreserving (lpEquiv d).symm volume (euclideanVolume d) :=
    ⟨(lpEquiv d).symm.continuous.measurable, rfl⟩
  simpa using hemp.symm (lpEquiv d).symm.toHomeomorph.toMeasurableEquiv

private lemma continuous_integrableOn_Icc_euclidean {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (a b : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn f (Icc a b) (euclideanVolume d) := by
  let eL := lpEquiv d
  have hIcc : eL ⁻¹' Icc (eL a) (eL b) = Icc a b := by
    ext x; simp only [mem_preimage, mem_Icc]; rfl
  have hcomp_eq : ((fun y : Fin d → ℝ ↦ f (eL.symm y)) ∘ eL) = f := by
    ext x; simp
  rw [← hIcc, ← hcomp_eq]
  refine ((measurePreserving_lpEquiv d).integrableOn_comp_preimage
    eL.toHomeomorph.measurableEmbedding).mpr ?_
  exact (hf.comp eL.symm.continuous).integrableOn_Icc

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {d : ℕ}
    (f : Fin d → α → ℝ) (hf : ∀ i : Fin d, Continuous (f i)) :
    Continuous (fun x : α ↦ ∑ i : Fin d, f i x) := by
  have hS : ∀ S : Finset (Fin d), Continuous (fun x : α ↦ ∑ i ∈ S, f i x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a S ha ih =>
      have heq : (fun x : α ↦ ∑ i ∈ insert a S, f i x) =
          (fun x ↦ f a x + ∑ i ∈ S, f i x) := by
        ext x; rw [Finset.sum_insert ha]
      rw [heq]
      exact (hf a).add ih
  exact hS Finset.univ

private lemma integrableOn_sum_finset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {d : ℕ} (f : Fin d → α → ℝ)
    (hf : ∀ i : Fin d, IntegrableOn (f i) s μ) (S : Finset (Fin d)) :
    IntegrableOn (fun x : α ↦ ∑ i ∈ S, f i x) s μ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b T hb ihT =>
    have heqT : (fun x : α ↦ ∑ i ∈ insert b T, f i x) =
        (fun x ↦ f b x + ∑ i ∈ T, f i x) := by
      ext x; rw [Finset.sum_insert hb]
    rw [heqT]
    exact (hf b).add ihT

private lemma setIntegral_sum_univ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {d : ℕ} (f : Fin d → α → ℝ)
    (hf : ∀ i : Fin d, IntegrableOn (f i) s μ) :
    ∫ x in s, ∑ i : Fin d, f i x ∂μ = ∑ i : Fin d, ∫ x in s, f i x ∂μ := by
  have hS : ∀ S : Finset (Fin d),
      ∫ x in s, ∑ i ∈ S, f i x ∂μ = ∑ i ∈ S, ∫ x in s, f i x ∂μ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have heq : (fun x : α ↦ ∑ i ∈ insert a S, f i x) =
          (fun x ↦ f a x + ∑ i ∈ S, f i x) := by
        ext x; rw [Finset.sum_insert ha]
      rw [heq, integral_add (hf a) (integrableOn_sum_finset f hf S), ih, Finset.sum_insert ha]
  exact hS Finset.univ

private lemma contDiff_coordPartial {d : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (n + 1) u) (i : Fin d) :
    ContDiff ℝ n (coordPartial u i) :=
  (ContDiff.fderiv_right hu le_rfl).clm_apply contDiff_const

private lemma contDiff_deriv_real {m : WithTop ℕ∞} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (m + 1) g) :
    ContDiff ℝ m (deriv g) := by
  have heq : deriv g = fun s : ℝ ↦ fderiv ℝ g s 1 := by
    ext s
    have hd : DifferentiableAt ℝ g s :=
      (hg.of_le (le_add_of_nonneg_left bot_le)).differentiable one_ne_zero s
    exact hd.hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (ContDiff.fderiv_right hg le_rfl).clm_apply contDiff_const

private lemma differentiable_coordPartial {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin d) :
    Differentiable ℝ (coordPartial u i) :=
  (contDiff_coordPartial (n := 1) hu i).differentiable one_ne_zero

private lemma coordPartial_add {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y ↦ u y + v y) i x = coordPartial u i x + coordPartial v i x := by
  have hadd : fderiv ℝ (fun y ↦ u y + v y) x = fderiv ℝ u x + fderiv ℝ v x :=
    ((hu x).hasFDerivAt.add (hv x).hasFDerivAt).fderiv
  simp only [coordPartial_def, hadd, add_apply]

private lemma coordPartial_mul {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y ↦ u y * v y) i x =
      coordPartial u i x * v x + u x * coordPartial v i x := by
  have hmul : fderiv ℝ (fun y ↦ u y * v y) x = u x • fderiv ℝ v x + v x • fderiv ℝ u x :=
    ((hu x).hasFDerivAt.mul (hv x).hasFDerivAt).fderiv
  simp only [coordPartial_def, hmul, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma coordPartial_const {d : ℕ} (c : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) i x = 0 := by
  simp [coordPartial_def]

private lemma coordPartial_const_mul {d : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y ↦ c * u y) i x = c * coordPartial u i x := by
  rw [coordPartial_mul (differentiable_const c) hu, coordPartial_const, zero_mul, zero_add]

private lemma laplacian_const_mul {d : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin d)) :
    laplacianEuclidean (fun y ↦ c * u y) x = c * laplacianEuclidean u x := by
  have hud : Differentiable ℝ u := (hu.of_le (by norm_num)).differentiable one_ne_zero
  simp only [laplacianEuclidean_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : coordPartial (fun y ↦ c * u y) i = fun y ↦ c * coordPartial u i y :=
    funext (coordPartial_const_mul c hud i)
  rw [heq, coordPartial_const_mul c (differentiable_coordPartial hu i)]

private lemma coordPartial_of_eventuallyEq {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : u =ᶠ[nhds x] v) (i : Fin d) :
    coordPartial u i x = coordPartial v i x := by
  simp only [coordPartial_def, h.fderiv_eq]

private lemma laplacian_of_eventuallyEq {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : u =ᶠ[nhds x] v) :
    laplacianEuclidean u x = laplacianEuclidean v x := by
  simp only [laplacianEuclidean_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine coordPartial_of_eventuallyEq ?_ i
  exact (h.fderiv (𝕜 := ℝ)).mono fun y hy ↦ by simp only [coordPartial_def, hy]

private def coordCLM {d : ℕ} (k : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp (lpEquiv d).toContinuousLinearMap

private lemma coordCLM_apply {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordCLM k x = x.ofLp k :=
  rfl

private lemma coordPartial_coord_apply {d : ℕ} (j i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j) i x = if j = i then 1 else 0 := by
  have hlin : (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j) = coordCLM j := rfl
  simp only [coordPartial_def, hlin, ContinuousLinearMap.fderiv]
  simp [coordCLM_apply, EuclideanSpace.single]

private lemma coordPartial_norm_sq {d : ℕ} (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) i x = 2 * x.ofLp i := by
  simp only [coordPartial_def, fderiv_norm_sq_apply]
  simp [EuclideanSpace.inner_single_right]

private lemma laplacian_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    laplacianEuclidean (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x = 2 * (d : ℝ) := by
  simp only [laplacianEuclidean_def]
  have h1 : ∀ i : Fin d,
      coordPartial (coordPartial (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) i) i x = 2 := by
    intro i
    have heq : coordPartial (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) i =
        fun y ↦ 2 * y.ofLp i := funext (coordPartial_norm_sq i)
    rw [heq]
    change coordPartial (fun y ↦ 2 * coordCLM i y) i x = 2
    rw [coordPartial_const_mul 2 (coordCLM i).differentiable]
    change 2 * coordPartial (fun y ↦ y.ofLp i) i x = 2
    rw [coordPartial_coord_apply]
    simp
  simp [h1, mul_comm]

end CalculusHelpers

section GreenIdentity

/-- Integration by parts for a single coordinate partial derivative on a hyperrectangle `Icc a b`
when `f` vanishes on the `i`-th front and back faces. -/
private lemma integral_coordPartial_eq_zero_of_zero_faces {n : ℕ}
    (a b : EuclideanSpace ℝ (Fin (n + 1))) (hle : a ≤ b)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin (n + 1))
    (hfront : ∀ y ∈ Icc (a.ofLp ∘ i.succAbove) (b.ofLp ∘ i.succAbove),
      f ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (i.insertNth (b.ofLp i) y)) = 0)
    (hback : ∀ y ∈ Icc (a.ofLp ∘ i.succAbove) (b.ofLp ∘ i.succAbove),
      f ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (i.insertNth (a.ofLp i) y)) = 0) :
    ∫ x in Icc a b, coordPartial f i x ∂(euclideanVolume (n + 1)) = 0 := by
  let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) := lpEquiv (n + 1)
  have he_ord : ∀ x y : EuclideanSpace ℝ (Fin (n + 1)), eL x ≤ eL y ↔ x ≤ y := fun _ _ ↦ Iff.rfl
  have he_vol : MeasurePreserving eL (euclideanVolume (n + 1)) volume :=
    measurePreserving_lpEquiv (n + 1)
  have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
  have hIcc : eL ⁻¹' Icc (eL a) (eL b) = Icc a b := by
    ext x; simp only [mem_preimage, mem_Icc, he_ord]
  have hchange : ∫ x in Icc a b, coordPartial f i x ∂(euclideanVolume (n + 1)) =
      ∫ y in Icc (eL a) (eL b), coordPartial f i (eL.symm y) := by
    rw [← hIcc, ← he_vol.setIntegral_preimage_emb he_emb
      (fun y ↦ coordPartial f i (eL.symm y)) (Icc (eL a) (eL b))]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [hchange]
  let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j x ↦ if j = i then f (eL.symm x) else 0
  let g' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun j x ↦ if j = i then (fderiv ℝ f (eL.symm x)).comp eL.symm.toContinuousLinearMap else 0
  have hcont : Continuous (fun x : Fin (n + 1) → ℝ ↦ coordPartial f i (eL.symm x)) :=
    ((ContDiff.fderiv_right (m := 0) (n := 1) hf le_rfl).continuous.clm_apply
      continuous_const).comp eL.symm.continuous
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (eL a) (eL b) ((he_ord _ _).2 hle) g g' ∅ countable_empty
    (fun j ↦ by
      by_cases hj : j = i
      · subst hj
        have hcont_f : Continuous (fun x : Fin (n + 1) → ℝ ↦ f (eL.symm x)) :=
          hf.continuous.comp eL.symm.continuous
        simpa [g] using hcont_f.continuousOn
      · have hgj : g j = fun _ ↦ 0 := by ext y; simp [g, hj]
        rw [hgj]
        exact continuousOn_const)
    (fun x _ j ↦ by
      by_cases hj : j = i
      · subst hj
        have hcomp_f : HasFDerivAt (fun z : Fin (n + 1) → ℝ ↦ f (eL.symm z))
            ((fderiv ℝ f (eL.symm x)).comp eL.symm.toContinuousLinearMap) x :=
          (hf.differentiable one_ne_zero (eL.symm x)).hasFDerivAt.comp x eL.symm.hasFDerivAt
        simpa [g, g'] using hcomp_f
      · simp [g, g', hj, hasFDerivAt_const])
    (by
      have hsum_eq : (fun x : Fin (n + 1) → ℝ ↦ ∑ j : Fin (n + 1), g' j x (Pi.single j 1)) =
          fun x ↦ coordPartial f i (eL.symm x) := by
        ext x
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp only [g', ↓reduceIte, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, coordPartial_def]
          congr 1
        · intro j _ hji; simp [g', hji]
      rw [hsum_eq]
      exact hcont.integrableOn_Icc)
  have hsum_eq : (∫ x in Icc (eL a) (eL b), coordPartial f i (eL.symm x)) =
      ∫ x in Icc (eL a) (eL b), ∑ j : Fin (n + 1), g' j x (Pi.single j 1) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [g', ↓reduceIte, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, coordPartial_def]
      congr 1
    · intro j _ hji; simp [g', hji]
  rw [hsum_eq, hdiv]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp only [g, ↓reduceIte]
    change (∫ x in Icc (a.ofLp ∘ j.succAbove) (b.ofLp ∘ j.succAbove),
        f ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (j.insertNth (b.ofLp j) x))) -
      (∫ x in Icc (a.ofLp ∘ j.succAbove) (b.ofLp ∘ j.succAbove),
        f ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (j.insertNth (a.ofLp j) x))) = 0
    rw [setIntegral_congr_fun measurableSet_Icc (fun y hy ↦ hfront y hy),
      setIntegral_congr_fun measurableSet_Icc (fun y hy ↦ hback y hy)]
    simp
  · simp [g, hj]

/-- **Green's second identity** on a hyperrectangle `Icc a b` in `EuclideanSpace ℝ (Fin d)`
(`d = n + 1`): if `u` and `φ` are `C^2` and both `φ` and its first coordinate partial derivatives
vanish on all boundary faces of `Icc a b`, then
`∫ x in Icc a b, Δ u x * φ x ∂(euclideanVolume (n + 1)) =`
`∫ x in Icc a b, u x * Δ φ x ∂(euclideanVolume (n + 1))`. -/
theorem integral_laplacian_mul_eq_of_zero_boundary {n : ℕ}
    (a b : EuclideanSpace ℝ (Fin (n + 1))) (hle : a ≤ b)
    {u φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hφ_face : ∀ (i : Fin (n + 1)),
      ∀ y ∈ Icc (a.ofLp ∘ i.succAbove) (b.ofLp ∘ i.succAbove),
        φ ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (i.insertNth (b.ofLp i) y)) = 0 ∧
        φ ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (i.insertNth (a.ofLp i) y)) = 0)
    (hgrad_face : ∀ (i : Fin (n + 1)),
      ∀ y ∈ Icc (a.ofLp ∘ i.succAbove) (b.ofLp ∘ i.succAbove),
        coordPartial φ i
          ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (i.insertNth (b.ofLp i) y)) = 0 ∧
        coordPartial φ i
          ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (i.insertNth (a.ofLp i) y)) = 0) :
    ∫ x in Icc a b, laplacianEuclidean u x * φ x ∂(euclideanVolume (n + 1)) =
      ∫ x in Icc a b, u x * laplacianEuclidean φ x ∂(euclideanVolume (n + 1)) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hudiff : Differentiable ℝ u := hu1.differentiable one_ne_zero
  have hφdiff : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
  have hterm : ∀ i : Fin (n + 1),
      ∫ x in Icc a b, coordPartial (coordPartial u i) i x * φ x ∂(euclideanVolume (n + 1)) =
        ∫ x in Icc a b, u x * coordPartial (coordPartial φ i) i x ∂(euclideanVolume (n + 1)) := by
    intro i
    have hui1 : ContDiff ℝ 1 (coordPartial u i) := contDiff_coordPartial (n := 1) hu i
    have hφi1 : ContDiff ℝ 1 (coordPartial φ i) := contDiff_coordPartial (n := 1) hφ i
    have h1 : ∫ x in Icc a b, coordPartial (fun y ↦ coordPartial u i y * φ y) i x
        ∂(euclideanVolume (n + 1)) = 0 := by
      refine integral_coordPartial_eq_zero_of_zero_faces a b hle _ (hui1.mul hφ1) i ?_ ?_
      · intro y hy; dsimp only; rw [(hφ_face i y hy).1, mul_zero]
      · intro y hy; dsimp only; rw [(hφ_face i y hy).2, mul_zero]
    have h2 : ∫ x in Icc a b, coordPartial (fun y ↦ u y * coordPartial φ i y) i x
        ∂(euclideanVolume (n + 1)) = 0 := by
      refine integral_coordPartial_eq_zero_of_zero_faces a b hle _ (hu1.mul hφi1) i ?_ ?_
      · intro y hy; dsimp only; rw [(hgrad_face i y hy).1, mul_zero]
      · intro y hy; dsimp only; rw [(hgrad_face i y hy).2, mul_zero]
    have heq1 : (fun x ↦ coordPartial (fun y ↦ coordPartial u i y * φ y) i x) =
        (fun x ↦ coordPartial (coordPartial u i) i x * φ x +
          coordPartial u i x * coordPartial φ i x) :=
      funext (coordPartial_mul (differentiable_coordPartial hu i) hφdiff i)
    have heq2 : (fun x ↦ coordPartial (fun y ↦ u y * coordPartial φ i y) i x) =
        (fun x ↦ coordPartial u i x * coordPartial φ i x +
          u x * coordPartial (coordPartial φ i) i x) :=
      funext (coordPartial_mul hudiff (differentiable_coordPartial hφ i) i)
    rw [heq1] at h1
    rw [heq2] at h2
    have hint_a := continuous_integrableOn_Icc_euclidean
      ((contDiff_coordPartial (n := 0) hui1 i).continuous.mul hφ1.continuous) a b
    have hint_b := continuous_integrableOn_Icc_euclidean
      (hui1.continuous.mul hφi1.continuous) a b
    have hint_c := continuous_integrableOn_Icc_euclidean
      (hu1.continuous.mul (contDiff_coordPartial (n := 0) hφi1 i).continuous) a b
    rw [integral_add (f := fun x ↦ coordPartial (coordPartial u i) i x * φ x)
      (g := fun x ↦ coordPartial u i x * coordPartial φ i x) hint_a hint_b] at h1
    rw [integral_add (f := fun x ↦ coordPartial u i x * coordPartial φ i x)
      (g := fun x ↦ u x * coordPartial (coordPartial φ i) i x) hint_b hint_c] at h2
    linarith
  have hsum_lhs : (fun x ↦ laplacianEuclidean u x * φ x) =
      (fun x ↦ ∑ i : Fin (n + 1), coordPartial (coordPartial u i) i x * φ x) := by
    ext x; simp [laplacianEuclidean_def, Finset.sum_mul]
  have hsum_rhs : (fun x ↦ u x * laplacianEuclidean φ x) =
      (fun x ↦ ∑ i : Fin (n + 1), u x * coordPartial (coordPartial φ i) i x) := by
    ext x; simp [laplacianEuclidean_def, Finset.mul_sum]
  rw [hsum_lhs, hsum_rhs]
  rw [setIntegral_sum_univ (fun i x ↦ coordPartial (coordPartial u i) i x * φ x) (fun i ↦
    continuous_integrableOn_Icc_euclidean
      ((contDiff_coordPartial (n := 0) (contDiff_coordPartial (n := 1) hu i) i).continuous.mul
        hφ1.continuous) a b)]
  rw [setIntegral_sum_univ (fun i x ↦ u x * coordPartial (coordPartial φ i) i x) (fun i ↦
    continuous_integrableOn_Icc_euclidean
      (hu1.continuous.mul
        (contDiff_coordPartial (n := 0) (contDiff_coordPartial (n := 1) hφ i) i).continuous) a b)]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

end GreenIdentity

section Liouville

/-- Standard `C^∞` cutoff function on `ℝ` equal to `1` on `[-1/2, 1/2]` and `0` outside
`(-3/2, 3/2)`. -/
private def standardBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma standardBump1D_contDiff (n : ℕ∞) :
    ContDiff ℝ n (standardBump1D : ℝ → ℝ) :=
  standardBump1D.contDiff

private lemma standardBump1D_eq_one {s : ℝ} (hs : |s| ≤ 1 / 2) :
    (standardBump1D : ℝ → ℝ) s = 1 := by
  refine standardBump1D.one_of_mem_closedBall ?_
  simpa [standardBump1D, Real.norm_eq_abs] using hs

private lemma standardBump1D_eq_zero {s : ℝ} (hs : 3 / 2 ≤ |s|) :
    (standardBump1D : ℝ → ℝ) s = 0 := by
  refine standardBump1D.zero_of_le_dist ?_
  simpa [standardBump1D, Real.norm_eq_abs] using hs

private lemma standardBump1D_eventuallyEq_one {s : ℝ} (hs : |s| < 1 / 2) :
    (standardBump1D : ℝ → ℝ) =ᶠ[nhds s] fun _ ↦ 1 := by
  have hopen : IsOpen {t : ℝ | |t| < 1 / 2} := isOpen_lt continuous_abs continuous_const
  exact Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) fun t ht ↦
    standardBump1D_eq_one (le_of_lt ht)

private lemma standardBump1D_eventuallyEq_zero {s : ℝ} (hs : 3 / 2 < |s|) :
    (standardBump1D : ℝ → ℝ) =ᶠ[nhds s] fun _ ↦ 0 := by
  have hopen : IsOpen {t : ℝ | 3 / 2 < |t|} := isOpen_lt continuous_const continuous_abs
  exact Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) fun t ht ↦
    standardBump1D_eq_zero (le_of_lt ht)

private def bump1D : ℝ → ℝ := standardBump1D

private lemma bump1D_contDiff (n : ℕ∞) : ContDiff ℝ n bump1D :=
  standardBump1D_contDiff n

private lemma exists_bound_standardBump1D_derivs :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ,
      |deriv bump1D s| ≤ M ∧
      |deriv (deriv bump1D) s| ≤ M := by
  have hc1 : Continuous (deriv bump1D) :=
    (contDiff_deriv_real (m := 1) (bump1D_contDiff 2)).continuous
  have hc2 : Continuous (deriv (deriv bump1D)) :=
    (contDiff_deriv_real (m := 1) (contDiff_deriv_real (m := 2) (bump1D_contDiff 3))).continuous
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-2 : ℝ) 2) hc1.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-2 : ℝ) 2) hc2.continuousOn
  refine ⟨max 0 (max M₁ M₂), le_max_left _ _, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (-2 : ℝ) 2
  · refine ⟨?_, ?_⟩
    · have h1 : |deriv bump1D s| ≤ M₁ := by
        simpa [Real.norm_eq_abs] using hM₁ s hs
      exact h1.trans ((le_max_left M₁ M₂).trans (le_max_right 0 _))
    · have h2 : |deriv (deriv bump1D) s| ≤ M₂ := by
        simpa [Real.norm_eq_abs] using hM₂ s hs
      exact h2.trans ((le_max_right M₁ M₂).trans (le_max_right 0 _))
  · have habs : 3 / 2 < |s| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hlt | hgt
      · linarith [neg_abs_le s]
      · linarith [le_abs_self s]
    have hev0 : bump1D =ᶠ[nhds s] fun _ ↦ 0 :=
      standardBump1D_eventuallyEq_zero habs
    have hd1 : deriv bump1D =ᶠ[nhds s] fun _ ↦ 0 :=
      hev0.deriv.mono fun t ht ↦ by simp [ht]
    have hd2 : deriv (deriv bump1D) s = 0 := by
      rw [hd1.deriv_eq]; simp
    rw [hev0.deriv_eq, hd2]
    simp

/-- Tensor-product cutoff `χ_R(x) = ∏ i, φ(x_i / R)` on `EuclideanSpace ℝ (Fin d)`. -/
private def tensorCutoff {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, bump1D (x.ofLp i / R)

private lemma contDiff_finset_prod_standardBump {d : ℕ} (R : ℝ) (S : Finset (Fin d)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∏ i ∈ S, bump1D (x.ofLp i / R)) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using contDiff_const
  | @insert a S ha ih =>
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i ∈ insert a S, bump1D (x.ofLp i / R)) =
        (fun x ↦ bump1D (x.ofLp a / R) *
          ∏ i ∈ S, bump1D (x.ofLp i / R)) := by
      ext x; rw [Finset.prod_insert ha]
    rw [heq]
    exact ((bump1D_contDiff 2).comp ((coordCLM a).contDiff.div_const R)).mul ih

private lemma contDiff_tensorCutoff {d : ℕ} (R : ℝ) :
    ContDiff ℝ 2 (tensorCutoff (d := d) R) :=
  contDiff_finset_prod_standardBump R Finset.univ

private lemma tensorCutoff_eventuallyEq_one {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, |x.ofLp i| < R / 2) :
    tensorCutoff R =ᶠ[nhds x] fun _ ↦ 1 := by
  have hev : ∀ i : Fin d, ∀ᶠ y in nhds x, bump1D (y.ofLp i / R) = 1 := by
    intro i
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i / R) x :=
      ((coordCLM i).continuous.div_const R).continuousAt
    have hlt : |x.ofLp i / R| < 1 / 2 := by
      rw [abs_div, abs_of_pos hR, div_lt_div_iff₀ hR (by norm_num : (0 : ℝ) < 2)]
      linarith [hx i]
    exact hcont.eventually (standardBump1D_eventuallyEq_one hlt)
  rw [Filter.eventuallyEq_iff_exists_mem]
  obtain ⟨U, hU, hmem⟩ := (Filter.eventually_all.mpr hev).exists_mem
  exact ⟨U, hU, fun y hy ↦ Finset.prod_eq_one fun i _ ↦ hmem y hy i⟩

private lemma tensorCutoff_eventuallyEq_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hx : 3 * R / 2 < |x.ofLp i|) :
    tensorCutoff R =ᶠ[nhds x] fun _ ↦ 0 := by
  have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i / R) x :=
    ((coordCLM i).continuous.div_const R).continuousAt
  have hgt : 3 / 2 < |x.ofLp i / R| := by
    rw [abs_div, abs_of_pos hR, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hR]
    linarith
  exact (hcont.eventually (standardBump1D_eventuallyEq_zero hgt)).mono fun y hy ↦
    Finset.prod_eq_zero (Finset.mem_univ i) hy

private lemma tensorCutoff_deriv_bounds {d : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ x : EuclideanSpace ℝ (Fin d),
      |tensorCutoff R x| ≤ C ∧
      (∀ i : Fin d, |coordPartial (tensorCutoff R) i x| ≤ R⁻¹ * C) ∧
      (∀ i : Fin d, |coordPartial (coordPartial (tensorCutoff R) i) i x| ≤ R⁻¹ ^ 2 * C) := by
  obtain ⟨M, hM, hMb⟩ := exists_bound_standardBump1D_derivs
  let B := max 1 M
  have hB1 : 1 ≤ B := le_max_left 1 M
  have hBM : M ≤ B := le_max_right 1 M
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hφ_cd1 : ContDiff ℝ 1 bump1D := bump1D_contDiff 1
  have hφ_cd2 : ContDiff ℝ 2 bump1D := bump1D_contDiff 2
  have hf_le : ∀ s : ℝ, |bump1D s| ≤ B := fun s ↦ by
    unfold bump1D
    rw [abs_of_nonneg standardBump1D.nonneg]
    exact standardBump1D.le_one.trans hB1
  refine ⟨((d : ℝ) + 1) * B ^ (d + 1), by positivity, fun {R} hR1 x ↦ ?_⟩
  have hR : 0 < R := by linarith
  have hprod_le : ∀ (S : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin d)),
      |∏ k ∈ S, bump1D (y.ofLp k / R)| ≤ B ^ d := by
    intro S y
    rw [Finset.abs_prod]
    have hprod_B : ∏ k ∈ S, |bump1D (y.ofLp k / R)| ≤ ∏ _k ∈ S, B := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hf_le _) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hB_pos.le
    calc
      ∏ k ∈ S, |bump1D (y.ofLp k / R)| ≤ ∏ _k ∈ S, B := hprod_B
      _ = B ^ S.card := by simp
      _ ≤ B ^ d := pow_le_pow_right₀ hB1 (le_trans (Finset.card_le_univ S) (by simp))
  have hcoord_f : ∀ (k i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      coordPartial (fun z : EuclideanSpace ℝ (Fin d) ↦ bump1D (z.ofLp k / R)) i y =
        if k = i then R⁻¹ * deriv bump1D (y.ofLp k / R) else 0 := by
    intro k i y
    have hcomp : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) ↦ bump1D (z.ofLp k / R))
        ((deriv bump1D (y.ofLp k / R)) • ((coordCLM k).smulRight R⁻¹)) y := by
      have h1 : HasDerivAt bump1D (deriv bump1D (y.ofLp k / R)) (y.ofLp k / R) :=
        ((hφ_cd1.differentiable one_ne_zero) _).hasDerivAt
      have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp k / R)
          ((coordCLM k).smulRight R⁻¹) y := by
        have hlin : (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp k / R) =
            (coordCLM k).smulRight R⁻¹ := by
          ext z; simp [div_eq_mul_inv, coordCLM_apply]
        rw [hlin]
        exact ((coordCLM k).smulRight R⁻¹).hasFDerivAt
      exact h1.comp_hasFDerivAt y h2
    rw [coordPartial_def, hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, coordCLM_apply, smul_eq_mul]
    have hsingle : (EuclideanSpace.single i (1 : ℝ)).ofLp k = if k = i then 1 else 0 := by
      simp [EuclideanSpace.single]
    rw [hsingle]
    split_ifs with h1
    · ring
    · ring
  have hdiff_k : ∀ k : Fin d, Differentiable ℝ
      (fun z : EuclideanSpace ℝ (Fin d) ↦ bump1D (z.ofLp k / R)) := by
    intro k
    have hlin : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp k / R) :=
      ((coordCLM k).smulRight R⁻¹).differentiable
    exact (hφ_cd1.differentiable one_ne_zero).comp hlin
  have hdiff_prod : ∀ S : Finset (Fin d), Differentiable ℝ
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ k ∈ S, bump1D (z.ofLp k / R)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [differentiable_const]
    | @insert a S ha ih =>
      have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∏ k ∈ insert a S, bump1D (z.ofLp k / R)) =
          (fun z ↦ bump1D (z.ofLp a / R) * ∏ k ∈ S, bump1D (z.ofLp k / R)) := by
        ext z; rw [Finset.prod_insert ha]
      rw [heq]
      exact (hdiff_k a).mul ih
  have hprod_deriv : ∀ (S : Finset (Fin d)) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      coordPartial (fun z ↦ ∏ k ∈ S, bump1D (z.ofLp k / R)) i y =
        ∑ k ∈ S, coordPartial (fun z ↦ bump1D (z.ofLp k / R)) i y *
          ∏ m ∈ S.erase k, bump1D (y.ofLp m / R) := by
    intro S i
    induction S using Finset.induction_on with
    | empty =>
      intro y; simp [coordPartial_const]
    | @insert a S ha ih =>
      intro y
      have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∏ k ∈ insert a S, bump1D (z.ofLp k / R)) =
          (fun z ↦ bump1D (z.ofLp a / R) * ∏ k ∈ S, bump1D (z.ofLp k / R)) := by
        ext z; rw [Finset.prod_insert ha]
      rw [heq, coordPartial_mul (hdiff_k a) (hdiff_prod S),
        ih y, Finset.sum_insert ha, Finset.erase_insert ha]
      have herase : ∀ k ∈ S,
          ∏ m ∈ (insert a S).erase k, bump1D (y.ofLp m / R) =
            bump1D (y.ofLp a / R) * ∏ m ∈ S.erase k, bump1D (y.ofLp m / R) := by
        intro k hk
        have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      simp only [Finset.mul_sum]
      rw [add_left_cancel_iff]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [herase k hk]; ring
  have hfirst : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      coordPartial (tensorCutoff R) i y =
        R⁻¹ * deriv bump1D (y.ofLp i / R) *
          ∏ k ∈ Finset.univ.erase i, bump1D (y.ofLp k / R) := by
    intro i y
    unfold tensorCutoff
    rw [hprod_deriv Finset.univ i y, Finset.sum_eq_single i]
    · rw [hcoord_f i i y]; simp
    · intro k _ hki
      rw [hcoord_f k i y]; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsecond : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      coordPartial (coordPartial (tensorCutoff R) i) i y =
        R⁻¹ ^ 2 * deriv (deriv bump1D) (y.ofLp i / R) *
          ∏ k ∈ Finset.univ.erase i, bump1D (y.ofLp k / R) := by
    intro i y
    rw [funext (hfirst i)]
    have hd_comp : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) ↦ deriv bump1D (z.ofLp i / R))
        ((deriv (deriv bump1D) (y.ofLp i / R)) • ((coordCLM i).smulRight R⁻¹)) y := by
      have h1 : HasDerivAt (deriv bump1D)
          (deriv (deriv bump1D) (y.ofLp i / R)) (y.ofLp i / R) :=
        ((contDiff_deriv_real (m := 1) hφ_cd2).differentiable one_ne_zero _).hasDerivAt
      have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i / R)
          ((coordCLM i).smulRight R⁻¹) y := by
        have hlin : (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i / R) =
            (coordCLM i).smulRight R⁻¹ := by
          ext z; simp [div_eq_mul_inv, coordCLM_apply]
        rw [hlin]
        exact ((coordCLM i).smulRight R⁻¹).hasFDerivAt
      exact h1.comp_hasFDerivAt y h2
    have hdiff_d : Differentiable ℝ
        (fun z : EuclideanSpace ℝ (Fin d) ↦ deriv bump1D (z.ofLp i / R)) := by
      have hlin : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i / R) :=
        ((coordCLM i).smulRight R⁻¹).differentiable
      exact ((contDiff_deriv_real (m := 1) hφ_cd2).differentiable one_ne_zero).comp hlin
    have hdiff_p : Differentiable ℝ
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∏ k ∈ Finset.univ.erase i, bump1D (z.ofLp k / R)) :=
      hdiff_prod (Finset.univ.erase i)
    have hp_zero : coordPartial
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∏ k ∈ Finset.univ.erase i, bump1D (z.ofLp k / R)) i y = 0 := by
      rw [hprod_deriv]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [hcoord_f k i y]; simp [hki]
    have hmul_assoc : (fun z : EuclideanSpace ℝ (Fin d) ↦
        R⁻¹ * deriv bump1D (z.ofLp i / R) *
          ∏ k ∈ Finset.univ.erase i, bump1D (z.ofLp k / R)) =
        (fun z ↦ R⁻¹ * (deriv bump1D (z.ofLp i / R) *
          ∏ k ∈ Finset.univ.erase i, bump1D (z.ofLp k / R))) := by
      ext z; ring
    have hcmul := coordPartial_const_mul
      (u := fun z : EuclideanSpace ℝ (Fin d) ↦
        deriv bump1D (z.ofLp i / R) * ∏ k ∈ Finset.univ.erase i, bump1D (z.ofLp k / R))
      R⁻¹ (hdiff_d.mul hdiff_p) i y
    have hprod_step := coordPartial_mul hdiff_d hdiff_p i y
    rw [hmul_assoc, hcmul, hprod_step, hp_zero, mul_zero, add_zero]
    have hd_coord : coordPartial
        (fun z : EuclideanSpace ℝ (Fin d) ↦ deriv bump1D (z.ofLp i / R)) i y =
        R⁻¹ * deriv (deriv bump1D) (y.ofLp i / R) := by
      rw [coordPartial_def, hd_comp.fderiv]
      simp [coordCLM_apply, mul_comm]
    rw [hd_coord]; ring
  have hinv_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  refine ⟨?_, ?_, ?_⟩
  · have h0 : |tensorCutoff R x| ≤ B ^ d := hprod_le Finset.univ x
    calc
      |tensorCutoff R x| ≤ B ^ d := h0
      _ ≤ 1 * B ^ (d + 1) := by
        rw [one_mul]; exact pow_le_pow_right₀ hB1 (Nat.le_succ d)
      _ ≤ ((d : ℝ) + 1) * B ^ (d + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) d]
  · intro i
    rw [hfirst i x, abs_mul, abs_mul, abs_of_nonneg hinv_nn]
    calc
      R⁻¹ * |deriv bump1D (x.ofLp i / R)| *
          |∏ k ∈ Finset.univ.erase i, bump1D (x.ofLp k / R)|
        ≤ R⁻¹ * B * B ^ d := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ((hMb (x.ofLp i / R)).1.trans hBM) hinv_nn)
            (hprod_le _ x) (abs_nonneg _) (by positivity)
      _ = R⁻¹ * (1 * B ^ (d + 1)) := by ring
      _ ≤ R⁻¹ * (((d : ℝ) + 1) * B ^ (d + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hinv_nn
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) d]
  · intro i
    rw [hsecond i x, abs_mul, abs_mul, abs_pow, abs_of_nonneg hinv_nn]
    calc
      R⁻¹ ^ 2 * |deriv (deriv bump1D) (x.ofLp i / R)| *
          |∏ k ∈ Finset.univ.erase i, bump1D (x.ofLp k / R)|
        ≤ R⁻¹ ^ 2 * B * B ^ d := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left ((hMb (x.ofLp i / R)).2.trans hBM) (sq_nonneg R⁻¹))
            (hprod_le _ x) (abs_nonneg _) (by positivity)
      _ = R⁻¹ ^ 2 * (1 * B ^ (d + 1)) := by ring
      _ ≤ R⁻¹ ^ 2 * (((d : ℝ) + 1) * B ^ (d + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R⁻¹)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) d]

/-- Scale-normalized quadratic cutoff `ψ_R(x) = R⁻² * χ_R(x) * ‖x‖^2`. -/
private def scaledWeightedCutoff {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  R⁻¹ ^ 2 * (tensorCutoff R x * ‖x‖ ^ 2)

private lemma contDiff_scaledWeightedCutoff {d : ℕ} (R : ℝ) :
    ContDiff ℝ 2 (scaledWeightedCutoff (d := d) R) :=
  contDiff_const.mul ((contDiff_tensorCutoff R).mul (contDiff_norm_sq ℝ))

private lemma laplacian_scaledWeightedCutoff_inner {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, |x.ofLp i| < R / 2) :
    laplacianEuclidean (scaledWeightedCutoff R) x = R⁻¹ ^ 2 * (2 * (d : ℝ)) := by
  have hev : scaledWeightedCutoff R =ᶠ[nhds x]
      fun y : EuclideanSpace ℝ (Fin d) ↦ R⁻¹ ^ 2 * ‖y‖ ^ 2 :=
    (tensorCutoff_eventuallyEq_one hR hx).mono fun y hy ↦ by simp [scaledWeightedCutoff, hy]
  rw [laplacian_of_eventuallyEq hev, laplacian_const_mul _ (contDiff_norm_sq ℝ), laplacian_norm_sq]

private lemma laplacian_scaledWeightedCutoff_bound {d : ℕ} :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ x : EuclideanSpace ℝ (Fin d),
      |laplacianEuclidean (scaledWeightedCutoff R) x| ≤ R⁻¹ ^ 2 * K := by
  obtain ⟨C, hC, hCb⟩ := tensorCutoff_deriv_bounds (d := d)
  let K := (d : ℝ) * (4 * (d : ℝ) * C + 8 * C + 2 * C)
  refine ⟨K, by positivity, fun {R} hR1 x ↦ ?_⟩
  have hR : 0 < R := by linarith
  by_cases hx : ∃ i : Fin d, 3 * R / 2 < |x.ofLp i|
  · obtain ⟨i, hi⟩ := hx
    have hev : scaledWeightedCutoff R =ᶠ[nhds x] fun _ ↦ 0 :=
      (tensorCutoff_eventuallyEq_zero hR i hi).mono fun y hy ↦ by simp [scaledWeightedCutoff, hy]
    have hzero : laplacianEuclidean (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
      have hcp : ∀ j : Fin d, coordPartial (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) j =
          fun _ ↦ 0 := by
        intro j; ext y; simp [coordPartial_def]
      simp [laplacianEuclidean_def, hcp, coordPartial_def]
    rw [laplacian_of_eventuallyEq hev, hzero, abs_zero]
    positivity
  · push Not at hx
    have hcoord_le : ∀ i : Fin d, |x.ofLp i| ≤ 2 * R := fun i ↦ by linarith [hx i]
    have hnorm_sq_le : ‖x‖ ^ 2 ≤ 4 * (d : ℝ) * R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, (2 * R) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have h2R : 0 ≤ 2 * R := by positivity
          have habs : |x.ofLp i| ≤ |2 * R| := by rw [abs_of_nonneg h2R]; exact hcoord_le i
          exact sq_le_sq.mpr habs
        _ = (d : ℝ) * (2 * R) ^ 2 := by simp
        _ = 4 * (d : ℝ) * R ^ 2 := by ring
    have hdiff_χ : Differentiable ℝ (tensorCutoff (d := d) R) :=
      ((contDiff_tensorCutoff R).of_le (by norm_num)).differentiable one_ne_zero
    have hdiff_χi : ∀ i : Fin d, Differentiable ℝ (coordPartial (tensorCutoff (d := d) R) i) :=
      fun i ↦ differentiable_coordPartial (contDiff_tensorCutoff R) i
    have hdiff_ns : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) :=
      (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero
    have hinv_nn : 0 ≤ R⁻¹ ^ 2 := by positivity
    unfold scaledWeightedCutoff
    rw [laplacian_const_mul _ ((contDiff_tensorCutoff R).mul (contDiff_norm_sq ℝ)),
      abs_mul, abs_of_nonneg hinv_nn]
    refine mul_le_mul_of_nonneg_left ?_ hinv_nn
    rw [laplacianEuclidean_def]
    calc
      |∑ i : Fin d, coordPartial (coordPartial (fun y ↦ tensorCutoff R y * ‖y‖ ^ 2) i) i x|
        ≤ ∑ i : Fin d, |coordPartial (coordPartial (fun y ↦ tensorCutoff R y * ‖y‖ ^ 2) i) i x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (4 * (d : ℝ) * C + 8 * C + 2 * C) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : coordPartial
              (fun y : EuclideanSpace ℝ (Fin d) ↦ tensorCutoff R y * ‖y‖ ^ 2) i =
              fun y ↦ coordPartial (tensorCutoff R) i y * ‖y‖ ^ 2 +
                tensorCutoff R y * (2 * coordCLM i y) := by
            ext y
            rw [coordPartial_mul hdiff_χ hdiff_ns i y, coordPartial_norm_sq i y, coordCLM_apply]
          have htermB : coordPartial (fun z ↦ tensorCutoff R z * (2 * coordCLM i z)) i x =
              coordPartial (tensorCutoff R) i x * (2 * x.ofLp i) + tensorCutoff R x * 2 := by
            have hstepB := coordPartial_mul (u := tensorCutoff R) (v := fun z ↦ 2 * coordCLM i z)
              hdiff_χ ((differentiable_const 2).mul (coordCLM i).differentiable) i x
            rw [hstepB, coordPartial_const_mul 2 (coordCLM i).differentiable]
            change coordPartial (tensorCutoff R) i x * (2 * coordCLM i x) +
              tensorCutoff R x * (2 * coordPartial (fun z ↦ z.ofLp i) i x) = _
            rw [coordPartial_coord_apply]
            simp [coordCLM_apply]
          have h2 : coordPartial
              (coordPartial (fun y : EuclideanSpace ℝ (Fin d) ↦ tensorCutoff R y * ‖y‖ ^ 2) i) i x =
              coordPartial (coordPartial (tensorCutoff R) i) i x * ‖x‖ ^ 2 +
              2 * coordPartial (tensorCutoff R) i x * (2 * x.ofLp i) +
              tensorCutoff R x * 2 := by
            rw [h1]
            let fA : EuclideanSpace ℝ (Fin d) → ℝ :=
              fun z ↦ coordPartial (tensorCutoff R) i z * ‖z‖ ^ 2
            let fB : EuclideanSpace ℝ (Fin d) → ℝ :=
              fun z ↦ tensorCutoff R z * (2 * coordCLM i z)
            have hfA : Differentiable ℝ fA := (hdiff_χi i).mul hdiff_ns
            have hfB : Differentiable ℝ fB :=
              hdiff_χ.mul ((differentiable_const 2).mul (coordCLM i).differentiable)
            change coordPartial (fun y ↦ fA y + fB y) i x = _
            rw [coordPartial_add hfA hfB i x]
            dsimp only [fA, fB]
            rw [coordPartial_mul (hdiff_χi i) hdiff_ns, coordPartial_norm_sq i x, htermB]
            ring
          rw [h2]
          have hRinv_cancel : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
          have hRinv2_cancel : R⁻¹ ^ 2 * R ^ 2 = 1 := by
            rw [← mul_pow, hRinv_cancel, one_pow]
          have ht1 : |coordPartial (coordPartial (tensorCutoff R) i) i x * ‖x‖ ^ 2| ≤
              4 * (d : ℝ) * C := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
            calc
              |coordPartial (coordPartial (tensorCutoff R) i) i x| * ‖x‖ ^ 2
                ≤ (R⁻¹ ^ 2 * C) * (4 * (d : ℝ) * R ^ 2) :=
                  mul_le_mul ((hCb hR1 x).2.2 i) hnorm_sq_le (sq_nonneg ‖x‖) (by positivity)
              _ = 4 * (d : ℝ) * C * (R⁻¹ ^ 2 * R ^ 2) := by ring
              _ = 4 * (d : ℝ) * C := by rw [hRinv2_cancel, mul_one]
          have ht2 : |2 * coordPartial (tensorCutoff R) i x * (2 * x.ofLp i)| ≤ 8 * C := by
            rw [abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            calc
              2 * |coordPartial (tensorCutoff R) i x| * (2 * |x.ofLp i|)
                ≤ 2 * (R⁻¹ * C) * (2 * (2 * R)) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left ((hCb hR1 x).2.1 i) (by norm_num))
                    (mul_le_mul_of_nonneg_left (hcoord_le i) (by norm_num)) (by positivity)
                    (by positivity)
              _ = 8 * C * (R⁻¹ * R) := by ring
              _ = 8 * C := by rw [hRinv_cancel, mul_one]
          have ht3 : |tensorCutoff R x * 2| ≤ 2 * C := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            calc
              |tensorCutoff R x| * 2 ≤ C * 2 :=
                mul_le_mul_of_nonneg_right (hCb hR1 x).1 (by norm_num)
              _ = 2 * C := by ring
          calc
            |coordPartial (coordPartial (tensorCutoff R) i) i x * ‖x‖ ^ 2 +
                2 * coordPartial (tensorCutoff R) i x * (2 * x.ofLp i) + tensorCutoff R x * 2|
              ≤ |coordPartial (coordPartial (tensorCutoff R) i) i x * ‖x‖ ^ 2 +
                  2 * coordPartial (tensorCutoff R) i x * (2 * x.ofLp i)| +
                |tensorCutoff R x * 2| :=
                abs_add_le _ _
            _ ≤ |coordPartial (coordPartial (tensorCutoff R) i) i x * ‖x‖ ^ 2| +
                  |2 * coordPartial (tensorCutoff R) i x * (2 * x.ofLp i)| +
                |tensorCutoff R x * 2| := by
                linarith [abs_add_le (coordPartial (coordPartial (tensorCutoff R) i) i x * ‖x‖ ^ 2)
                  (2 * coordPartial (tensorCutoff R) i x * (2 * x.ofLp i))]
            _ ≤ 4 * (d : ℝ) * C + 8 * C + 2 * C := by linarith
      _ = K := by simp [K]; ring

/-- **Liouville's theorem for nonnegative integrable harmonic functions**: if `d = n + 1 ≥ 1` and
`u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ` is `C^2`, harmonic on `ℝ^(n + 1)`, nonnegative, and
integrable with respect to `euclideanVolume (n + 1)`, then `u` vanishes identically. -/
theorem harmonic_eq_zero_of_nonneg_integrable {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hharm : IsHarmonicOnUniv u) (hnonneg : ∀ x, 0 ≤ u x)
    (hint : Integrable u (euclideanVolume (n + 1))) :
    ∀ x : EuclideanSpace ℝ (Fin (n + 1)), u x = 0 := by
  let d := n + 1
  obtain ⟨hu2, hlap⟩ := hharm
  obtain ⟨K, hK, hKb⟩ := laplacian_scaledWeightedCutoff_bound (d := d)
  let box : ℝ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun r ↦ Icc ((WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ -r)
      ((WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ r)
  have hbox_mem : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ box r ↔ ∀ i : Fin d, |x.ofLp i| ≤ r := by
    intro r x
    simp only [box, mem_Icc, abs_le]
    exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  have hstep : ∀ R : ℝ, 1 ≤ R →
      2 * (d : ℝ) * (∫ x in box (R / 4), u x ∂(euclideanVolume d)) ≤
        K * ((∫ x, u x ∂(euclideanVolume d)) - ∫ x in box (R / 4), u x ∂(euclideanVolume d)) := by
    intro R hR1
    have hR : 0 < R := by linarith
    let a : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ -(2 * R)
    let b : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 2 * R
    have hle : a ≤ b := fun i ↦ by
      change -(2 * R) ≤ 2 * R
      linarith
    have hface : ∀ (i : Fin d) (y : Fin n → ℝ),
        scaledWeightedCutoff R
          ((WithLp.equiv 2 (Fin d → ℝ)).symm (i.insertNth (b.ofLp i) y)) = 0 ∧
        scaledWeightedCutoff R
          ((WithLp.equiv 2 (Fin d → ℝ)).symm (i.insertNth (a.ofLp i) y)) = 0 ∧
        coordPartial (scaledWeightedCutoff R) i
          ((WithLp.equiv 2 (Fin d → ℝ)).symm (i.insertNth (b.ofLp i) y)) = 0 ∧
        coordPartial (scaledWeightedCutoff R) i
          ((WithLp.equiv 2 (Fin d → ℝ)).symm (i.insertNth (a.ofLp i) y)) = 0 := by
      intro i y
      let xb := (WithLp.equiv 2 (Fin d → ℝ)).symm (i.insertNth (b.ofLp i) y)
      let xa := (WithLp.equiv 2 (Fin d → ℝ)).symm (i.insertNth (a.ofLp i) y)
      have hxb_i : 3 * R / 2 < |xb.ofLp i| := by
        have : xb.ofLp i = 2 * R := by simp [xb, b]
        rw [this, abs_of_pos (by positivity)]
        linarith
      have hxa_i : 3 * R / 2 < |xa.ofLp i| := by
        have : xa.ofLp i = -(2 * R) := by simp [xa, a]
        rw [this, abs_neg, abs_of_pos (by positivity)]
        linarith
      have hevb : scaledWeightedCutoff R =ᶠ[nhds xb] fun _ ↦ 0 :=
        (tensorCutoff_eventuallyEq_zero hR i hxb_i).mono
          fun z hz ↦ by simp [scaledWeightedCutoff, hz]
      have heva : scaledWeightedCutoff R =ᶠ[nhds xa] fun _ ↦ 0 :=
        (tensorCutoff_eventuallyEq_zero hR i hxa_i).mono
          fun z hz ↦ by simp [scaledWeightedCutoff, hz]
      refine ⟨hevb.eq_of_nhds, heva.eq_of_nhds, ?_, ?_⟩
      · rw [coordPartial_of_eventuallyEq hevb i, coordPartial_const]
      · rw [coordPartial_of_eventuallyEq heva i, coordPartial_const]
    have hgreen := integral_laplacian_mul_eq_of_zero_boundary a b hle hu2
      (contDiff_scaledWeightedCutoff R)
      (fun i y _ ↦ ⟨(hface i y).1, (hface i y).2.1⟩)
      (fun i y _ ↦ ⟨(hface i y).2.2.1, (hface i y).2.2.2⟩)
    have hlhs0 : ∫ x in Icc a b, laplacianEuclidean u x * scaledWeightedCutoff R x
        ∂(euclideanVolume d) = 0 := by
      simp [hlap]
    rw [hlhs0] at hgreen
    have hsub : box (R / 4) ⊆ Icc a b := by
      intro x hx
      rw [hbox_mem] at hx
      change x ∈ box (2 * R)
      rw [hbox_mem]
      intro i; linarith [hx i]
    have hcont_lap : Continuous (laplacianEuclidean (scaledWeightedCutoff (d := d) R)) := by
      unfold laplacianEuclidean
      exact continuous_sum_univ _ fun i ↦
        (contDiff_coordPartial (n := 0)
          (contDiff_coordPartial (n := 1) (contDiff_scaledWeightedCutoff R) i) i).continuous
    have hint_box : IntegrableOn (fun x ↦ u x * laplacianEuclidean (scaledWeightedCutoff R) x)
        (Icc a b) (euclideanVolume d) :=
      continuous_integrableOn_Icc_euclidean (hu2.continuous.mul hcont_lap) a b
    have hsplit := setIntegral_union (s := box (R / 4)) (t := Icc a b \ box (R / 4))
      disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Icc)
      (hint_box.mono_set hsub) (hint_box.mono_set sdiff_subset)
    rw [union_sdiff_cancel hsub, ← hgreen] at hsplit
    have hinner : ∫ x in box (R / 4), u x * laplacianEuclidean (scaledWeightedCutoff R) x
        ∂(euclideanVolume d) =
        R⁻¹ ^ 2 * (2 * (d : ℝ)) * ∫ x in box (R / 4), u x ∂(euclideanVolume d) := by
      have hcongr : ∀ x ∈ box (R / 4),
          u x * laplacianEuclidean (scaledWeightedCutoff R) x =
            R⁻¹ ^ 2 * (2 * (d : ℝ)) * u x := by
        intro x hx
        rw [hbox_mem] at hx
        rw [laplacian_scaledWeightedCutoff_inner hR (fun i ↦ by linarith [hx i])]
        ring
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul]
    have houter : -(∫ x in Icc a b \ box (R / 4),
        u x * laplacianEuclidean (scaledWeightedCutoff R) x ∂(euclideanVolume d)) ≤
        R⁻¹ ^ 2 * K * ((∫ x, u x ∂(euclideanVolume d)) -
          ∫ x in box (R / 4), u x ∂(euclideanVolume d)) := by
      have hle_abs : -(∫ x in Icc a b \ box (R / 4),
          u x * laplacianEuclidean (scaledWeightedCutoff R) x ∂(euclideanVolume d)) ≤
          ∫ x in Icc a b \ box (R / 4), R⁻¹ ^ 2 * K * u x ∂(euclideanVolume d) := by
        calc
          -(∫ x in Icc a b \ box (R / 4),
              u x * laplacianEuclidean (scaledWeightedCutoff R) x ∂(euclideanVolume d))
            ≤ ‖∫ x in Icc a b \ box (R / 4),
                u x * laplacianEuclidean (scaledWeightedCutoff R) x ∂(euclideanVolume d)‖ := by
              rw [Real.norm_eq_abs]; exact neg_le_abs _
          _ ≤ ∫ x in Icc a b \ box (R / 4),
                ‖u x * laplacianEuclidean (scaledWeightedCutoff R) x‖ ∂(euclideanVolume d) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in Icc a b \ box (R / 4), R⁻¹ ^ 2 * K * u x ∂(euclideanVolume d) := by
              refine setIntegral_mono_on (hint_box.mono_set sdiff_subset).norm
                ((hint.integrableOn).const_mul _) (measurableSet_Icc.diff measurableSet_Icc)
                fun x _ ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg x)]
              calc
                u x * |laplacianEuclidean (scaledWeightedCutoff R) x|
                  ≤ u x * (R⁻¹ ^ 2 * K) :=
                    mul_le_mul_of_nonneg_left (hKb hR1 x) (hnonneg x)
                _ = R⁻¹ ^ 2 * K * u x := by ring
      have hmono_set : ∫ x in Icc a b \ box (R / 4), R⁻¹ ^ 2 * K * u x ∂(euclideanVolume d) ≤
          ∫ x in univ \ box (R / 4), R⁻¹ ^ 2 * K * u x ∂(euclideanVolume d) := by
        refine setIntegral_mono_set ((hint.integrableOn).const_mul _)
          (ae_of_all _ fun x ↦ by positivity [hnonneg x])
          (Eventually.of_forall (sdiff_subset_sdiff_left (subset_univ _)))
      have huniv_diff : ∫ x in univ \ box (R / 4), R⁻¹ ^ 2 * K * u x ∂(euclideanVolume d) =
          R⁻¹ ^ 2 * K * ((∫ x, u x ∂(euclideanVolume d)) -
            ∫ x in box (R / 4), u x ∂(euclideanVolume d)) := by
        rw [integral_const_mul,
          setIntegral_sdiff measurableSet_Icc hint.integrableOn (subset_univ _),
          setIntegral_univ]
      linarith
    have hRinv2_pos : 0 < R⁻¹ ^ 2 := by positivity
    have hcomb : R⁻¹ ^ 2 * (2 * (d : ℝ) * ∫ x in box (R / 4), u x ∂(euclideanVolume d)) ≤
        R⁻¹ ^ 2 * (K * ((∫ x, u x ∂(euclideanVolume d)) -
          ∫ x in box (R / 4), u x ∂(euclideanVolume d))) := by
      linarith
    exact le_of_mul_le_mul_left hcomb hRinv2_pos
  have hmono : Monotone (fun k : ℕ ↦ box (((k + 1 : ℕ) : ℝ) / 4)) := by
    intro j k hjk x hx
    rw [hbox_mem] at hx ⊢
    intro i
    have hjk' : ((j + 1 : ℕ) : ℝ) / 4 ≤ ((k + 1 : ℕ) : ℝ) / 4 := by gcongr
    exact (hx i).trans hjk'
  have hunion : (⋃ k : ℕ, box (((k + 1 : ℕ) : ℝ) / 4)) = univ := by
    ext x
    simp only [mem_iUnion, hbox_mem, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_ge (4 * ∑ i : Fin d, |x.ofLp i|)
    refine ⟨N, fun i ↦ ?_⟩
    have hle_sum : |x.ofLp i| ≤ ∑ j : Fin d, |x.ofLp j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (x.ofLp j)) (Finset.mem_univ i)
    have hN' : 4 * ∑ j : Fin d, |x.ofLp j| ≤ ((N + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    linarith
  have htend : Tendsto (fun k : ℕ ↦ ∫ x in box (((k + 1 : ℕ) : ℝ) / 4), u x ∂(euclideanVolume d))
      atTop (nhds (∫ x, u x ∂(euclideanVolume d))) := by
    rw [← setIntegral_univ, ← hunion]
    exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Icc) hmono
      (by rw [hunion]; exact hint.integrableOn)
  have hlim : 2 * (d : ℝ) * ∫ x, u x ∂(euclideanVolume d) ≤ 0 := by
    have hseq : ∀ k : ℕ,
        2 * (d : ℝ) * (∫ x in box (((k + 1 : ℕ) : ℝ) / 4), u x ∂(euclideanVolume d)) ≤
          K * ((∫ x, u x ∂(euclideanVolume d)) -
            ∫ x in box (((k + 1 : ℕ) : ℝ) / 4), u x ∂(euclideanVolume d)) := by
      intro k
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact hstep ((k + 1 : ℕ) : ℝ) hk1
    have ht1 : Tendsto (fun k : ℕ ↦
        2 * (d : ℝ) * ∫ x in box (((k + 1 : ℕ) : ℝ) / 4), u x ∂(euclideanVolume d))
        atTop (nhds (2 * (d : ℝ) * ∫ x, u x ∂(euclideanVolume d))) :=
      htend.const_mul _
    have ht2 : Tendsto (fun k : ℕ ↦
        K * ((∫ x, u x ∂(euclideanVolume d)) -
          ∫ x in box (((k + 1 : ℕ) : ℝ) / 4), u x ∂(euclideanVolume d)))
        atTop (nhds 0) := by
      have hsub_tend : Tendsto (fun k : ℕ ↦
          (∫ x, u x ∂(euclideanVolume d)) -
            ∫ x in box (((k + 1 : ℕ) : ℝ) / 4), u x ∂(euclideanVolume d)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := ∫ x, u x ∂(euclideanVolume d))).sub htend
      simpa using hsub_tend.const_mul K
    exact le_of_tendsto_of_tendsto' ht1 ht2 hseq
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hint_nonpos : ∫ x, u x ∂(euclideanVolume d) ≤ 0 := nonpos_of_mul_nonpos_right hlim hd_pos
  have hint_zero : ∫ x, u x ∂(euclideanVolume d) = 0 :=
    le_antisymm hint_nonpos (integral_nonneg hnonneg)
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hint_zero
  intro x
  exact congrFun ((hu2.continuous.ae_eq_iff_eq (euclideanVolume d) continuous_const).mp hae) x

/-- Corollary: there is no strictly positive integrable harmonic function on `ℝ^(n + 1)`
(`n + 1 ≥ 1`). -/
theorem not_exists_pos_integrable_harmonic {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hharm : IsHarmonicOnUniv u) (hpos : ∀ x, 0 < u x)
    (hint : Integrable u (euclideanVolume (n + 1))) : False := by
  have hzero := harmonic_eq_zero_of_nonneg_integrable hharm (fun x ↦ (hpos x).le) hint
  linarith [hpos 0, hzero 0]

end Liouville

end Analysis.EllipticPDE

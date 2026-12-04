/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P2.DiscreteSchwartz
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P2.EuclideanLpSeminorms
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P2.TorusSchwartz
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Schwartz–Bruhat Space on Elementary Abelian Lie Groups (Model Carrier & Operators)

This module defines the model elementary abelian Lie group
`ModelGroup m n r F = (Fin m → ℝ) × UnitAddTorus (Fin n) × (Fin r → ℤ) × F`, its canonical product
Haar measure `modelHaarMeasure`, mixed multi-index partial derivatives `elemPartialDeriv`, the
Schwartz–Bruhat space `ElemSchwartz m n r F` of smooth rapidly decreasing complex-valued functions,
factor slices, pure tensors, and monomial-differential operators `elemMonomialOp`.

## Main declarations

* Model group and canonical Haar measure: `SchwartzBruhat.ModelGroup`,
  `SchwartzBruhat.modelHaarMeasure`, `SchwartzBruhat.instSigmaFiniteModelHaarMeasure`,
  `SchwartzBruhat.borelSpace_modelGroup`, `SchwartzBruhat.isAddHaarMeasure_modelHaarMeasure`,
  `SchwartzBruhat.lintegral_modelHaarMeasure`, `SchwartzBruhat.integral_modelHaarMeasure`.
* Smoothness and mixed partial derivatives: `SchwartzBruhat.ElemSmooth`,
  `SchwartzBruhat.elemRealLineDeriv`, `SchwartzBruhat.elemTorusLineDeriv`,
  `SchwartzBruhat.elemRealPartialDeriv`, `SchwartzBruhat.elemTorusPartialDeriv`,
  `SchwartzBruhat.elemPartialDeriv`,
  `SchwartzBruhat.elemRealPartialDeriv_comm_elemTorusPartialDeriv`,
  `SchwartzBruhat.elemPartialDeriv_elemPartialDeriv`, `SchwartzBruhat.ElemSmooth.measurable`.
* Carrier, slices, pure tensors, and operators: `SchwartzBruhat.ElemSchwartz`,
  `SchwartzBruhat.ElemSchwartz.torusSlice`, `SchwartzBruhat.ElemSchwartz.realSlice`,
  `SchwartzBruhat.ElemSchwartz.pureTensor`,
  `SchwartzBruhat.ElemSchwartz.elemPartialDeriv_pureTensor`,
  `SchwartzBruhat.nontrivial_elemSchwartz`, `SchwartzBruhat.elemPartialDerivLM`,
  `SchwartzBruhat.elemMonomialOp`.

## Source correspondence

* Model elementary abelian Lie groups
  $\mathbb{R}^m \times \mathbb{T}^n \times \mathbb{Z}^r \times F$, product Haar measures,
  mixed partial derivatives, and the model Schwartz–Bruhat space
  $\mathcal{S}(\mathbb{R}^m \times \mathbb{T}^n \times \mathbb{Z}^r \times F)$ used in
  Proposition D.1.10.6.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal LineDeriv NNReal SchwartzMap

namespace SchwartzBruhat

/-! ### 1. Canonical model group and product Haar measure -/

section ModelGroupHaar

/-- The canonical elementary abelian Lie group `ℝ^m × 𝕋^n × ℤ^r × F`. -/
abbrev ModelGroup (m n r : ℕ) (F : Type*) :=
  (Fin m → ℝ) × UnitAddTorus (Fin n) × (Fin r → ℤ) × F

/-- The canonical product Haar measure on `ModelGroup m n r F`. -/
noncomputable def modelHaarMeasure (m n r : ℕ) (F : Type*) [MeasurableSpace F] :
    Measure (ModelGroup m n r F) :=
  (volume : Measure (Fin m → ℝ)).prod
    ((volume : Measure (UnitAddTorus (Fin n))).prod
      ((Measure.count : Measure (Fin r → ℤ)).prod (Measure.count : Measure F)))

/-- Definitional unfolding of `modelHaarMeasure`. -/
theorem modelHaarMeasure_def (m n r : ℕ) (F : Type*) [MeasurableSpace F] :
    modelHaarMeasure m n r F =
      (volume : Measure (Fin m → ℝ)).prod
        ((volume : Measure (UnitAddTorus (Fin n))).prod
          ((Measure.count : Measure (Fin r → ℤ)).prod (Measure.count : Measure F))) := rfl

/-- `modelHaarMeasure m n r F` is `σ`-finite whenever `F` is countable with measurable
singletons. -/
instance instSigmaFiniteModelHaarMeasure (m n r : ℕ) (F : Type*)
    [Countable F] [MeasurableSpace F] [MeasurableSingletonClass F] :
    SigmaFinite (modelHaarMeasure m n r F) := by unfold modelHaarMeasure; infer_instance

/-- `ModelGroup m n r F` is a Borel space whenever `F` is countable discrete Borel. -/
theorem borelSpace_modelGroup (m n r : ℕ) (F : Type*)
    [Countable F] [TopologicalSpace F] [DiscreteTopology F] [MeasurableSpace F] [BorelSpace F] :
    BorelSpace (ModelGroup m n r F) := by
  have _ : IsClosed (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) :=
    (AddSubgroup.zmultiples (1 : ℝ)).isClosed_of_discreteTopology
  have _ : BorelSpace UnitAddCircle :=
    QuotientAddGroup.borelSpace (N := AddSubgroup.zmultiples (1 : ℝ))
  have _ : SecondCountableTopology UnitAddCircle :=
    QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology
  infer_instance

private lemma isAddHaarMeasure_count_discrete {G : Type*} [AddGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] :
    Measure.IsAddHaarMeasure (Measure.count : Measure G) where
  lt_top_of_isCompact K hK := by
    have hfin := hK.finite_of_discrete
    rw [Measure.count_apply_finite' hfin hfin.measurableSet]; exact ENNReal.natCast_lt_top _
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    exact (lt_of_lt_of_le zero_lt_one (by
      simpa [Measure.count_singleton'] using
        measure_mono (Set.singleton_subset_iff.mpr hx) (μ := Measure.count))).ne'

/-- The canonical product measure `modelHaarMeasure m n r F` is an additive Haar measure on
`ModelGroup m n r F`. -/
theorem isAddHaarMeasure_modelHaarMeasure (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [Countable F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F] :
    Measure.IsAddHaarMeasure (modelHaarMeasure m n r F) := by
  have _ : BorelSpace (ModelGroup m n r F) := borelSpace_modelGroup m n r F
  have _ : IsClosed (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) :=
    (AddSubgroup.zmultiples (1 : ℝ)).isClosed_of_discreteTopology
  have _ : BorelSpace UnitAddCircle :=
    QuotientAddGroup.borelSpace (N := AddSubgroup.zmultiples (1 : ℝ))
  have _ : SecondCountableTopology UnitAddCircle :=
    QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology
  have _ : Measure.IsAddHaarMeasure (volume : Measure (UnitAddTorus (Fin n))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  have _ : Measure.IsAddHaarMeasure (Measure.count : Measure (Fin r → ℤ)) :=
    isAddHaarMeasure_count_discrete
  have _ : Measure.IsAddHaarMeasure (Measure.count : Measure F) := isAddHaarMeasure_count_discrete
  unfold modelHaarMeasure; exact Measure.prod.instIsAddHaarMeasure _ _

/-- Fubini–Tonelli formula for Lebesgue integrals with respect to `modelHaarMeasure m n r F`. -/
theorem lintegral_modelHaarMeasure {m n r : ℕ} {F : Type*}
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {g : ModelGroup m n r F → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂modelHaarMeasure m n r F =
      ∫⁻ x : Fin m → ℝ, ∫⁻ z : UnitAddTorus (Fin n), ∑' a : Fin r → ℤ, ∑ b : F, g (x, z, a, b) := by
  unfold modelHaarMeasure
  rw [lintegral_prod _ hg.aemeasurable]; refine lintegral_congr fun x ↦ ?_
  have hgx : Measurable fun q : UnitAddTorus (Fin n) × (Fin r → ℤ) × F ↦ g (x, q) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hgx.aemeasurable]; refine lintegral_congr fun z ↦ ?_
  have hgxz : Measurable fun q : (Fin r → ℤ) × F ↦ g (x, z, q) :=
    hgx.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hgxz.aemeasurable, lintegral_count]
  exact tsum_congr fun a ↦ by rw [lintegral_count, tsum_fintype]

/-- Fubini formula for Bochner integrals with respect to `modelHaarMeasure m n r F`. -/
theorem integral_modelHaarMeasure {m n r : ℕ} {F : Type*}
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ModelGroup m n r F → E} (hg : Integrable g (modelHaarMeasure m n r F)) :
    ∫ p, g p ∂modelHaarMeasure m n r F =
      ∫ x : Fin m → ℝ, ∫ z : UnitAddTorus (Fin n), ∑' a : Fin r → ℤ, ∑ b : F, g (x, z, a, b) := by
  unfold modelHaarMeasure at hg ⊢; rw [integral_prod _ hg]
  refine integral_congr_ae ?_; filter_upwards [hg.prod_right_ae] with x hx
  rw [integral_prod _ hx]; refine integral_congr_ae ?_; filter_upwards [hx.prod_right_ae] with z hz
  rw [integral_prod _ hz, integral_countable hz.integral_prod_left]
  exact tsum_congr fun a ↦ by simp [Measure.real]

end ModelGroupHaar

/-! ### 2. Smoothness and mixed partial derivatives on `ModelGroup m n r F` -/

section PartialDerivatives

/-- Smoothness on `ModelGroup m n r F`: for every `(a, b)`, the lift
`(x, y) ↦ f (x, fun j ↦ (y j : UnitAddCircle), a, b)` is `C^∞`. -/
def ElemSmooth {m n r : ℕ} {F : Type*} (f : ModelGroup m n r F → ℂ) : Prop :=
  ∀ (a : Fin r → ℤ) (b : F),
    ContDiff ℝ (∞ : ℕ∞ω)
      (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦ f (q.1, fun j ↦ (q.2 j : UnitAddCircle), a, b))

/-- Coordinate directional derivative along the `i`-th real coordinate of `ModelGroup m n r F`. -/
noncomputable def elemRealLineDeriv {m n r : ℕ} {F : Type*} (i : Fin m)
    (f : ModelGroup m n r F → ℂ) (p : ModelGroup m n r F) : ℂ :=
  deriv (fun t : ℝ ↦ f (p.1 + t • Pi.single i (1 : ℝ), p.2)) 0

/-- Coordinate directional derivative along the `j`-th torus coordinate of `ModelGroup m n r F`. -/
noncomputable def elemTorusLineDeriv {m n r : ℕ} {F : Type*} (j : Fin n)
    (f : ModelGroup m n r F → ℂ) (p : ModelGroup m n r F) : ℂ :=
  UnitAddTorus.lineDeriv (fun z ↦ f (p.1, z, p.2.2)) (Pi.single j (1 : ℝ)) p.2.1

/-- Multi-index partial derivative along `Fin m → ℝ` on `ModelGroup m n r F`. -/
noncomputable def elemRealPartialDeriv {m n r : ℕ} {F : Type*} (β : Fin m → ℕ)
    (f : ModelGroup m n r F → ℂ) : ModelGroup m n r F → ℂ :=
  Fin.foldl m (fun g i ↦ (elemRealLineDeriv i)^[β i] g) f

/-- Multi-index partial derivative along `UnitAddTorus (Fin n)` on `ModelGroup m n r F`. -/
noncomputable def elemTorusPartialDeriv {m n r : ℕ} {F : Type*} (μ : Fin n → ℕ)
    (f : ModelGroup m n r F → ℂ) : ModelGroup m n r F → ℂ :=
  Fin.foldl n (fun g j ↦ (elemTorusLineDeriv j)^[μ j] g) f

/-- Combined multi-index partial derivative `∂_x^β ∂_z^μ` on `ModelGroup m n r F`. -/
noncomputable def elemPartialDeriv {m n r : ℕ} {F : Type*} (β : Fin m → ℕ) (μ : Fin n → ℕ)
    (f : ModelGroup m n r F → ℂ) : ModelGroup m n r F → ℂ :=
  elemRealPartialDeriv β (elemTorusPartialDeriv μ f)

/-- Definitional unfolding of `elemPartialDeriv`. -/
theorem elemPartialDeriv_def {m n r : ℕ} {F : Type*} (β : Fin m → ℕ) (μ : Fin n → ℕ)
    (f : ModelGroup m n r F → ℂ) :
    elemPartialDeriv β μ f = elemRealPartialDeriv β (elemTorusPartialDeriv μ f) := rfl

private abbrev elemLift {m n r : ℕ} {F : Type*} (f : ModelGroup m n r F → ℂ)
    (a : Fin r → ℤ) (b : F) : (Fin m → ℝ) × (Fin n → ℝ) → ℂ :=
  fun q ↦ f (q.1, fun j ↦ (q.2 j : UnitAddCircle), a, b)

private lemma eq_of_elemLift_eq {m n r : ℕ} {F : Type*} {f g : ModelGroup m n r F → ℂ}
    (h : ∀ a b, elemLift f a b = elemLift g a b) : f = g := by
  funext ⟨x, z, a, b⟩; obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  exact congrFun (h a b) (x, y)

private lemma elemLift_elemRealLineDeriv {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (i : Fin m) (a : Fin r → ℤ) (b : F) :
    elemLift (elemRealLineDeriv i f) a b =
      fun q ↦ fderiv ℝ (elemLift f a b) q (Pi.single i (1 : ℝ), 0) := by
  funext ⟨x, y⟩
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod 0
  have h1 : HasFDerivAt (fun x' : Fin m → ℝ ↦ (x', y)) L x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x)
  have hcomp : HasFDerivAt ((elemLift f a b) ∘ fun x' : Fin m → ℝ ↦ (x', y))
      ((fderiv ℝ (elemLift f a b) (x, y)).comp L) x :=
    ((hf a b).differentiable (by simp) (x, y)).hasFDerivAt.comp x h1
  have hld : lineDeriv ℝ (fun x' ↦ elemLift f a b (x', y)) x (Pi.single i (1 : ℝ)) =
      fderiv ℝ (fun x' ↦ elemLift f a b (x', y)) x (Pi.single i (1 : ℝ)) :=
    hcomp.differentiableAt.lineDeriv_eq_fderiv
  change lineDeriv ℝ (fun x' ↦ elemLift f a b (x', y)) x (Pi.single i (1 : ℝ)) = _
  rw [hld, show (fun x' ↦ elemLift f a b (x', y)) = (elemLift f a b) ∘ fun x' ↦ (x', y) from rfl,
    hcomp.fderiv]; rfl

private lemma elemLift_elemTorusLineDeriv {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (j : Fin n) (a : Fin r → ℤ) (b : F) :
    elemLift (elemTorusLineDeriv j f) a b =
      fun q ↦ fderiv ℝ (elemLift f a b) q (0, Pi.single j (1 : ℝ)) := by
  funext ⟨x, y⟩
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) × (Fin n → ℝ) :=
    (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ))
  have h1 : HasFDerivAt (fun y' : Fin n → ℝ ↦ (x, y')) L y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
  have hcomp : HasFDerivAt ((elemLift f a b) ∘ fun y' : Fin n → ℝ ↦ (x, y'))
      ((fderiv ℝ (elemLift f a b) (x, y)).comp L) y :=
    ((hf a b).differentiable (by simp) (x, y)).hasFDerivAt.comp y h1
  have hd : elemLift (elemTorusLineDeriv j f) a b (x, y) =
      fderiv ℝ (fun y' ↦ elemLift f a b (x, y')) y (Pi.single j (1 : ℝ)) :=
    UnitAddTorus.lineDeriv_coe y (Pi.single j (1 : ℝ)) hcomp.differentiableAt
  rw [hd, show (fun y' ↦ elemLift f a b (x, y')) = (elemLift f a b) ∘ fun y' ↦ (x, y') from rfl,
    hcomp.fderiv]; rfl

/-- The zero function is smooth on `ModelGroup m n r F`. -/
theorem elemSmooth_zero {m n r : ℕ} {F : Type*} : ElemSmooth (0 : ModelGroup m n r F → ℂ) :=
  fun _ _ ↦ contDiff_const

/-- Smoothness on `ModelGroup m n r F` is closed under addition. -/
theorem ElemSmooth.add {m n r : ℕ} {F : Type*} {f g : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (hg : ElemSmooth g) : ElemSmooth (f + g) := fun a b ↦ (hf a b).add (hg a b)

/-- Smoothness on `ModelGroup m n r F` is closed under negation. -/
theorem ElemSmooth.neg {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) : ElemSmooth (-f) := fun a b ↦ (hf a b).neg

/-- Smoothness on `ModelGroup m n r F` is closed under subtraction. -/
theorem ElemSmooth.sub {m n r : ℕ} {F : Type*} {f g : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (hg : ElemSmooth g) : ElemSmooth (f - g) := fun a b ↦ (hf a b).sub (hg a b)

/-- Smoothness on `ModelGroup m n r F` is closed under complex scalar multiplication. -/
theorem ElemSmooth.smul {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (c : ℂ) : ElemSmooth (c • f) := fun a b ↦ (hf a b).const_smul c

/-- Real coordinate derivatives preserve `ElemSmooth`. -/
theorem ElemSmooth.elemRealLineDeriv {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (i : Fin m) : ElemSmooth (SchwartzBruhat.elemRealLineDeriv i f) :=
  fun a b ↦ by
    change ContDiff ℝ (∞ : ℕ∞ω) (elemLift (SchwartzBruhat.elemRealLineDeriv i f) a b)
    rw [elemLift_elemRealLineDeriv hf i a b]
    exact (contDiff_infty_iff_fderiv.mp (hf a b)).2.clm_apply contDiff_const

/-- Torus coordinate derivatives preserve `ElemSmooth`. -/
theorem ElemSmooth.elemTorusLineDeriv {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (j : Fin n) : ElemSmooth (SchwartzBruhat.elemTorusLineDeriv j f) :=
  fun a b ↦ by
    change ContDiff ℝ (∞ : ℕ∞ω) (elemLift (SchwartzBruhat.elemTorusLineDeriv j f) a b)
    rw [elemLift_elemTorusLineDeriv hf j a b]
    exact (contDiff_infty_iff_fderiv.mp (hf a b)).2.clm_apply contDiff_const

private lemma lineDeriv_lift_comm {m n r : ℕ} {F : Type*}
    {D₁ D₂ : (ModelGroup m n r F → ℂ) → (ModelGroup m n r F → ℂ)}
    (v₁ v₂ : (Fin m → ℝ) × (Fin n → ℝ))
    (h1 : ∀ g, ElemSmooth g → ∀ a b, elemLift (D₁ g) a b = fun q ↦ fderiv ℝ (elemLift g a b) q v₁)
    (h2 : ∀ g, ElemSmooth g → ∀ a b, elemLift (D₂ g) a b = fun q ↦ fderiv ℝ (elemLift g a b) q v₂)
    (hP1 : ∀ g, ElemSmooth g → ElemSmooth (D₁ g)) (hP2 : ∀ g, ElemSmooth g → ElemSmooth (D₂ g))
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) : D₁ (D₂ f) = D₂ (D₁ f) := by
  refine eq_of_elemLift_eq fun a b ↦ ?_
  rw [h1 _ (hP2 f hf), h2 _ (hP1 f hf), h2 _ hf, h1 _ hf]; funext q
  have hd : DifferentiableAt ℝ (fderiv ℝ (elemLift f a b)) q :=
    ((hf a b).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero q
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (((hf a b).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt.isSymmSndFDerivAt
    (by simp)).eq v₁ v₂

private lemma lineDeriv_lift_linear {m n r : ℕ} {F : Type*}
    (D : (ModelGroup m n r F → ℂ) → (ModelGroup m n r F → ℂ))
    (v : (Fin m → ℝ) × (Fin n → ℝ))
    (hD : ∀ g, ElemSmooth g → ∀ a b, elemLift (D g) a b = fun q ↦ fderiv ℝ (elemLift g a b) q v)
    (h0 : D 0 = 0) :
    (D 0 = 0) ∧ (∀ f g, ElemSmooth f → ElemSmooth g → D (f + g) = D f + D g) ∧
    (∀ (c : ℂ) f, ElemSmooth f → D (c • f) = c • D f) := by
  refine ⟨h0, fun f g hf hg ↦ eq_of_elemLift_eq fun a b ↦ ?_,
    fun c f hf ↦ eq_of_elemLift_eq fun a b ↦ ?_⟩
  · rw [hD _ (hf.add hg) a b]; funext q
    rw [show elemLift (f + g) a b = elemLift f a b + elemLift g a b from rfl,
      fderiv_add ((hf a b).differentiable (by simp) q) ((hg a b).differentiable (by simp) q),
      add_apply]
    exact congrFun (hD f hf a b) q ▸ congrFun (hD g hg a b) q ▸ rfl
  · rw [hD _ (hf.smul c) a b]; funext q
    rw [show elemLift (c • f) a b = c • elemLift f a b from rfl,
      fderiv_const_smul ((hf a b).differentiable (by simp) q), smul_apply]
    exact congrFun (hD f hf a b) q ▸ rfl

private lemma iterate_pres {α : Type*} {P : α → Prop} {T : α → α}
    (hT : ∀ x, P x → P (T x)) (k : ℕ) {x : α} (hx : P x) : P (T^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hT _ ih

private lemma iterate_comm_single {α : Type*} {P : α → Prop} {S T : α → α}
    (hT : ∀ x, P x → P (T x)) (hcomm : ∀ x, P x → S (T x) = T (S x))
    (k : ℕ) {x : α} (hx : P x) : S (T^[k] x) = T^[k] (S x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hcomm _ (iterate_pres hT k hx), ih]

private lemma foldl_pres {α : Type*} {P : α → Prop} {k : ℕ} {T : Fin k → α → α}
    (hT : ∀ i x, P x → P (T i x)) (α₁ : Fin k → ℕ) {x : α} (hx : P x) :
    P (Fin.foldl k (fun acc i ↦ (T i)^[α₁ i] acc) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    exact iterate_pres (hT (Fin.last k)) _ (ih (fun i ↦ hT i.castSucc) (fun i ↦ α₁ i.castSucc))

private lemma foldl_comm_single {α : Type*} {P : α → Prop} {k : ℕ} {S : α → α}
    {T : Fin k → α → α} (hT : ∀ i x, P x → P (T i x))
    (hcomm : ∀ i x, P x → S (T i x) = T i (S x)) (α₁ : Fin k → ℕ) {x : α} (hx : P x) :
    S (Fin.foldl k (fun acc i ↦ (T i)^[α₁ i] acc) x) =
      Fin.foldl k (fun acc i ↦ (T i)^[α₁ i] acc) (S x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    rw [iterate_comm_single (hT (Fin.last k)) (hcomm (Fin.last k)) _
      (foldl_pres (fun i ↦ hT i.castSucc) (fun i ↦ α₁ i.castSucc) hx),
      ih (fun i ↦ hT i.castSucc) (fun i ↦ hcomm i.castSucc) (fun i ↦ α₁ i.castSucc)]

private lemma foldl_comm_foldl {α : Type*} {P : α → Prop} {k₁ k₂ : ℕ}
    {S : Fin k₁ → α → α} {T : Fin k₂ → α → α}
    (hS : ∀ i x, P x → P (S i x)) (hT : ∀ j x, P x → P (T j x))
    (hcomm : ∀ i j x, P x → S i (T j x) = T j (S i x))
    (α₁ : Fin k₁ → ℕ) (α₂ : Fin k₂ → ℕ) {x : α} (hx : P x) :
    Fin.foldl k₁ (fun acc i ↦ (S i)^[α₁ i] acc)
        (Fin.foldl k₂ (fun acc j ↦ (T j)^[α₂ j] acc) x) =
      Fin.foldl k₂ (fun acc j ↦ (T j)^[α₂ j] acc)
        (Fin.foldl k₁ (fun acc i ↦ (S i)^[α₁ i] acc) x) := by
  induction k₁ with
  | zero => simp
  | succ k₁ ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
      ih (fun i ↦ hS i.castSucc) (fun i ↦ hcomm i.castSucc) (fun i ↦ α₁ i.castSucc)]
    exact (iterate_comm_single (hT := fun _ h ↦ hS (Fin.last k₁) _ h)
      (hcomm := fun _ hy ↦ (foldl_comm_single hT (hcomm (Fin.last k₁)) α₂ hy).symm)
      (α₁ (Fin.last k₁))
      (foldl_pres (fun i ↦ hS i.castSucc) (fun i ↦ α₁ i.castSucc) hx)).symm

private lemma foldl_add_comp {α : Type*} {P : α → Prop} {k : ℕ} {T : Fin k → α → α}
    (hT : ∀ i x, P x → P (T i x)) (hcomm : ∀ i j x, P x → T i (T j x) = T j (T i x))
    (α₁ α₂ : Fin k → ℕ) {x : α} (hx : P x) :
    Fin.foldl k (fun acc i ↦ (T i)^[α₁ i] acc) (Fin.foldl k (fun acc i ↦ (T i)^[α₂ i] acc) x) =
      Fin.foldl k (fun acc i ↦ (T i)^[(α₁ + α₂) i] acc) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
    have hpull := iterate_comm_single
      (S := fun y ↦ Fin.foldl k (fun acc i ↦ (T i.castSucc)^[α₁ i.castSucc] acc) y)
      (hT := hT (Fin.last k))
      (hcomm := fun _ hy ↦ (foldl_comm_single (fun i ↦ hT i.castSucc)
        (fun i ↦ hcomm (Fin.last k) i.castSucc) (fun i ↦ α₁ i.castSucc) hy).symm)
      (α₂ (Fin.last k)) (foldl_pres (fun i ↦ hT i.castSucc) (fun i ↦ α₂ i.castSucc) hx)
    rw [hpull, ← Function.iterate_add_apply, Pi.add_apply,
      ih (fun i ↦ hT i.castSucc) (fun i j ↦ hcomm i.castSucc j.castSucc)
        (fun i ↦ α₁ i.castSucc) (fun i ↦ α₂ i.castSucc)]; rfl

private lemma foldl_zero_idx {α : Type*} {k : ℕ} (T : Fin k → α → α) (x : α) :
    Fin.foldl k (fun acc i ↦ (T i)^[(0 : Fin k → ℕ) i] acc) x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Fin.foldl_succ_last]; simpa using ih (fun i ↦ T i.castSucc)

private lemma foldl_single_idx {α : Type*} {k : ℕ} (T : Fin k → α → α)
    (i₀ : Fin k) (c : ℕ) (x : α) :
    Fin.foldl k (fun acc i ↦ (T i)^[(Pi.single i₀ c : Fin k → ℕ) i] acc) x = (T i₀)^[c] x := by
  classical
  induction k with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i₀
    · simp only [Pi.single_eq_same]
      have h0 : (fun acc (i : Fin k) ↦
            (T i.castSucc)^[(Pi.single (Fin.last k) c : Fin (k + 1) → ℕ) i.castSucc] acc) =
          (fun acc (i : Fin k) ↦ (T i.castSucc)^[(0 : Fin k → ℕ) i] acc) :=
        funext fun _ ↦ funext fun i ↦ by simp [(Fin.castSucc_lt_last i).ne]
      rw [h0, foldl_zero_idx]
    · simp only [Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne', Function.iterate_zero, id_eq]
      have hcast : (fun acc (i : Fin k) ↦
            (T i.castSucc)^[(Pi.single j.castSucc c : Fin (k + 1) → ℕ) i.castSucc] acc) =
          (fun acc (i : Fin k) ↦ (T i.castSucc)^[(Pi.single j c : Fin k → ℕ) i] acc) :=
        funext fun _ ↦ funext fun i ↦ by by_cases hij : i = j <;> simp [hij, Fin.castSucc_inj]
      rw [hcast]; exact ih (fun i ↦ T i.castSucc) j

private lemma foldl_linear {α : Type*} [AddCommGroup α] [Module ℂ α] {P : α → Prop}
    {k : ℕ} {T : Fin k → α → α} (hT : ∀ i x, P x → P (T i x)) (hT0 : ∀ i, T i 0 = 0)
    (hTadd : ∀ i x y, P x → P y → T i (x + y) = T i x + T i y)
    (hTsmul : ∀ i (c : ℂ) x, P x → T i (c • x) = c • T i x) (α₁ : Fin k → ℕ) :
    (Fin.foldl k (fun acc i ↦ (T i)^[α₁ i] acc) 0 = 0) ∧
    (∀ x y, P x → P y → Fin.foldl k (fun acc i ↦ (T i)^[α₁ i] acc) (x + y) =
      Fin.foldl k (fun acc i ↦ (T i)^[α₁ i] acc) x +
        Fin.foldl k (fun acc i ↦ (T i)^[α₁ i] acc) y) ∧
    (∀ (c : ℂ) x, P x → Fin.foldl k (fun acc i ↦ (T i)^[α₁ i] acc) (c • x) =
      c • Fin.foldl k (fun acc i ↦ (T i)^[α₁ i] acc) x) := by
  have hiter : ∀ {S : α → α} (hS : ∀ x, P x → P (S x)) (h0 : S 0 = 0)
      (hadd : ∀ x y, P x → P y → S (x + y) = S x + S y)
      (hsmul : ∀ (c : ℂ) x, P x → S (c • x) = c • S x) (d : ℕ),
      S^[d] 0 = 0 ∧ (∀ x y, P x → P y → S^[d] (x + y) = S^[d] x + S^[d] y) ∧
        (∀ (c : ℂ) x, P x → S^[d] (c • x) = c • S^[d] x) := by
    intro S hS h0 hadd hsmul d; induction d with
    | zero => exact ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    | succ d ih =>
      refine ⟨by rw [Function.iterate_succ_apply', ih.1, h0], fun x y hx hy ↦ ?_, fun c x hx ↦ ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih.2.1 x y hx hy,
          hadd _ _ (iterate_pres hS d hx) (iterate_pres hS d hy)]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2.2 c x hx,
          hsmul c _ (iterate_pres hS d hx)]
  induction k with
  | zero => exact ⟨by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨ih0, ihAdd, ihSmul⟩ := ih (fun i ↦ hT i.castSucc) (fun i ↦ hT0 i.castSucc)
      (fun i ↦ hTadd i.castSucc) (fun i ↦ hTsmul i.castSucc) (fun i ↦ α₁ i.castSucc)
    obtain ⟨h0, hadd, hsmul⟩ := hiter (hT (Fin.last k)) (hT0 (Fin.last k))
      (hTadd (Fin.last k)) (hTsmul (Fin.last k)) (α₁ (Fin.last k))
    refine ⟨by rw [Fin.foldl_succ_last, ih0, h0], fun x y hx hy ↦ ?_, fun c x hx ↦ ?_⟩
    · rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last, ihAdd x y hx hy]
      exact hadd _ _ (foldl_pres (fun i ↦ hT i.castSucc) (fun i ↦ α₁ i.castSucc) hx)
        (foldl_pres (fun i ↦ hT i.castSucc) (fun i ↦ α₁ i.castSucc) hy)
    · rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ihSmul c x hx]
      exact hsmul c _ (foldl_pres (fun i ↦ hT i.castSucc) (fun i ↦ α₁ i.castSucc) hx)

/-- Euclidean multi-index partial derivatives preserve `ElemSmooth`. -/
theorem ElemSmooth.elemRealPartialDeriv {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (β : Fin m → ℕ) : ElemSmooth (SchwartzBruhat.elemRealPartialDeriv β f) :=
  foldl_pres (fun i _ hg ↦ hg.elemRealLineDeriv i) β hf

/-- Torus multi-index partial derivatives preserve `ElemSmooth`. -/
theorem ElemSmooth.elemTorusPartialDeriv {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (μ : Fin n → ℕ) : ElemSmooth (SchwartzBruhat.elemTorusPartialDeriv μ f) :=
  foldl_pres (fun j _ hg ↦ hg.elemTorusLineDeriv j) μ hf

/-- Mixed multi-index partial derivatives preserve `ElemSmooth`. -/
theorem ElemSmooth.elemPartialDeriv {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (β : Fin m → ℕ) (μ : Fin n → ℕ) :
    ElemSmooth (SchwartzBruhat.elemPartialDeriv β μ f) :=
  (hf.elemTorusPartialDeriv μ).elemRealPartialDeriv β

@[simp]
theorem elemRealPartialDeriv_zero {m n r : ℕ} {F : Type*} (f : ModelGroup m n r F → ℂ) :
    elemRealPartialDeriv (0 : Fin m → ℕ) f = f := foldl_zero_idx elemRealLineDeriv f

@[simp]
theorem elemTorusPartialDeriv_zero {m n r : ℕ} {F : Type*} (f : ModelGroup m n r F → ℂ) :
    elemTorusPartialDeriv (0 : Fin n → ℕ) f = f := foldl_zero_idx elemTorusLineDeriv f

@[simp]
theorem elemPartialDeriv_zero {m n r : ℕ} {F : Type*} (f : ModelGroup m n r F → ℂ) :
    elemPartialDeriv (0 : Fin m → ℕ) (0 : Fin n → ℕ) f = f := by simp [elemPartialDeriv]

/-- Euclidean and torus multi-index partial derivatives commute on smooth functions. -/
theorem elemRealPartialDeriv_comm_elemTorusPartialDeriv {m n r : ℕ} {F : Type*}
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) (β : Fin m → ℕ) (μ : Fin n → ℕ) :
    elemRealPartialDeriv β (elemTorusPartialDeriv μ f) =
      elemTorusPartialDeriv μ (elemRealPartialDeriv β f) :=
  foldl_comm_foldl (P := ElemSmooth) (S := elemRealLineDeriv) (T := elemTorusLineDeriv)
    (fun i _ hg ↦ hg.elemRealLineDeriv i) (fun j _ hg ↦ hg.elemTorusLineDeriv j)
    (fun i j _ hg ↦ lineDeriv_lift_comm (Pi.single i 1, 0) (0, Pi.single j 1)
      (fun _ h ↦ elemLift_elemRealLineDeriv h i) (fun _ h ↦ elemLift_elemTorusLineDeriv h j)
      (fun _ h ↦ h.elemRealLineDeriv i) (fun _ h ↦ h.elemTorusLineDeriv j) hg)
    β μ hf

/-- Composition of Euclidean multi-index partial derivatives adds their multi-indices. -/
theorem elemRealPartialDeriv_elemRealPartialDeriv {m n r : ℕ} {F : Type*}
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) (β₁ β₂ : Fin m → ℕ) :
    elemRealPartialDeriv β₁ (elemRealPartialDeriv β₂ f) = elemRealPartialDeriv (β₁ + β₂) f :=
  foldl_add_comp (P := ElemSmooth) (T := elemRealLineDeriv)
    (fun i _ hg ↦ hg.elemRealLineDeriv i)
    (fun i₁ i₂ _ hg ↦ lineDeriv_lift_comm (Pi.single i₁ 1, 0) (Pi.single i₂ 1, 0)
      (fun _ h ↦ elemLift_elemRealLineDeriv h i₁) (fun _ h ↦ elemLift_elemRealLineDeriv h i₂)
      (fun _ h ↦ h.elemRealLineDeriv i₁) (fun _ h ↦ h.elemRealLineDeriv i₂) hg)
    β₁ β₂ hf

/-- Composition of torus multi-index partial derivatives adds their multi-indices. -/
theorem elemTorusPartialDeriv_elemTorusPartialDeriv {m n r : ℕ} {F : Type*}
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) (μ₁ μ₂ : Fin n → ℕ) :
    elemTorusPartialDeriv μ₁ (elemTorusPartialDeriv μ₂ f) = elemTorusPartialDeriv (μ₁ + μ₂) f :=
  foldl_add_comp (P := ElemSmooth) (T := elemTorusLineDeriv)
    (fun j _ hg ↦ hg.elemTorusLineDeriv j)
    (fun j₁ j₂ _ hg ↦ lineDeriv_lift_comm (0, Pi.single j₁ 1) (0, Pi.single j₂ 1)
      (fun _ h ↦ elemLift_elemTorusLineDeriv h j₁) (fun _ h ↦ elemLift_elemTorusLineDeriv h j₂)
      (fun _ h ↦ h.elemTorusLineDeriv j₁) (fun _ h ↦ h.elemTorusLineDeriv j₂) hg)
    μ₁ μ₂ hf

/-- Composition of mixed multi-index partial derivatives adds both multi-indices. -/
theorem elemPartialDeriv_elemPartialDeriv {m n r : ℕ} {F : Type*}
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) (β₁ β₂ : Fin m → ℕ) (μ₁ μ₂ : Fin n → ℕ) :
    elemPartialDeriv β₁ μ₁ (elemPartialDeriv β₂ μ₂ f) = elemPartialDeriv (β₁ + β₂) (μ₁ + μ₂) f := by
  unfold elemPartialDeriv
  rw [← elemRealPartialDeriv_comm_elemTorusPartialDeriv (hf.elemTorusPartialDeriv μ₂) β₂ μ₁,
    elemRealPartialDeriv_elemRealPartialDeriv
      ((hf.elemTorusPartialDeriv μ₂).elemTorusPartialDeriv μ₁) β₁ β₂,
    elemTorusPartialDeriv_elemTorusPartialDeriv hf μ₁ μ₂]

private lemma elemRealPartialDeriv_linear {m n r : ℕ} {F : Type*} (β : Fin m → ℕ) :
    (elemRealPartialDeriv β (0 : ModelGroup m n r F → ℂ) = 0) ∧
    (∀ f g : ModelGroup m n r F → ℂ, ElemSmooth f → ElemSmooth g →
      elemRealPartialDeriv β (f + g) = elemRealPartialDeriv β f + elemRealPartialDeriv β g) ∧
    (∀ (c : ℂ) (f : ModelGroup m n r F → ℂ), ElemSmooth f →
      elemRealPartialDeriv β (c • f) = c • elemRealPartialDeriv β f) :=
  let hlin (i : Fin m) := lineDeriv_lift_linear (m := m) (n := n) (r := r) (F := F)
    (elemRealLineDeriv i) (Pi.single i 1, 0) (fun _ h ↦ elemLift_elemRealLineDeriv h i)
    (funext fun _ ↦ by simp [elemRealLineDeriv])
  foldl_linear (P := ElemSmooth) (T := elemRealLineDeriv)
    (fun i _ hf ↦ hf.elemRealLineDeriv i) (fun i ↦ (hlin i).1)
    (fun i _ _ hf hg ↦ (hlin i).2.1 _ _ hf hg) (fun i c _ hf ↦ (hlin i).2.2 c _ hf) β

private lemma elemTorusPartialDeriv_linear {m n r : ℕ} {F : Type*} (μ : Fin n → ℕ) :
    (elemTorusPartialDeriv μ (0 : ModelGroup m n r F → ℂ) = 0) ∧
    (∀ f g : ModelGroup m n r F → ℂ, ElemSmooth f → ElemSmooth g →
      elemTorusPartialDeriv μ (f + g) = elemTorusPartialDeriv μ f + elemTorusPartialDeriv μ g) ∧
    (∀ (c : ℂ) (f : ModelGroup m n r F → ℂ), ElemSmooth f →
      elemTorusPartialDeriv μ (c • f) = c • elemTorusPartialDeriv μ f) :=
  let hlin (j : Fin n) := lineDeriv_lift_linear (m := m) (n := n) (r := r) (F := F)
    (elemTorusLineDeriv j) (0, Pi.single j 1) (fun _ h ↦ elemLift_elemTorusLineDeriv h j)
    (funext fun p ↦ congrFun (UnitAddTorus.lineDeriv_const (0 : ℂ) _) p.2.1)
  foldl_linear (P := ElemSmooth) (T := elemTorusLineDeriv)
    (fun j _ hf ↦ hf.elemTorusLineDeriv j) (fun j ↦ (hlin j).1)
    (fun j _ _ hf hg ↦ (hlin j).2.1 _ _ hf hg) (fun j c _ hf ↦ (hlin j).2.2 c _ hf) μ

@[simp]
theorem elemPartialDeriv_zero_fun {m n r : ℕ} {F : Type*} (β : Fin m → ℕ) (μ : Fin n → ℕ) :
    elemPartialDeriv β μ (0 : ModelGroup m n r F → ℂ) = 0 := by
  unfold elemPartialDeriv
  rw [(elemTorusPartialDeriv_linear μ).1, (elemRealPartialDeriv_linear β).1]

/-- Mixed partial derivatives are additive on smooth functions. -/
theorem elemPartialDeriv_add {m n r : ℕ} {F : Type*} {f g : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (hg : ElemSmooth g) (β : Fin m → ℕ) (μ : Fin n → ℕ) :
    elemPartialDeriv β μ (f + g) = elemPartialDeriv β μ f + elemPartialDeriv β μ g := by
  unfold elemPartialDeriv
  rw [(elemTorusPartialDeriv_linear μ).2.1 f g hf hg,
    (elemRealPartialDeriv_linear β).2.1 _ _
      (hf.elemTorusPartialDeriv μ) (hg.elemTorusPartialDeriv μ)]

/-- Mixed partial derivatives commute with complex scalar multiplication on smooth functions. -/
theorem elemPartialDeriv_smul {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (c : ℂ) (β : Fin m → ℕ) (μ : Fin n → ℕ) :
    elemPartialDeriv β μ (c • f) = c • elemPartialDeriv β μ f := by
  unfold elemPartialDeriv
  rw [(elemTorusPartialDeriv_linear μ).2.2 c f hf,
    (elemRealPartialDeriv_linear β).2.2 c _ (hf.elemTorusPartialDeriv μ)]

/-- Mixed partial derivatives commute with negation on smooth functions. -/
theorem elemPartialDeriv_neg {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (β : Fin m → ℕ) (μ : Fin n → ℕ) :
    elemPartialDeriv β μ (-f) = -elemPartialDeriv β μ f := by
  rw [show -f = (-1 : ℂ) • f from funext fun _ ↦ by simp, elemPartialDeriv_smul hf (-1) β μ]
  funext _; simp

/-- Mixed partial derivatives commute with subtraction on smooth functions. -/
theorem elemPartialDeriv_sub {m n r : ℕ} {F : Type*} {f g : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (hg : ElemSmooth g) (β : Fin m → ℕ) (μ : Fin n → ℕ) :
    elemPartialDeriv β μ (f - g) = elemPartialDeriv β μ f - elemPartialDeriv β μ g := by
  rw [sub_eq_add_neg, elemPartialDeriv_add hf hg.neg β μ, elemPartialDeriv_neg hg β μ,
    ← sub_eq_add_neg]

/-- Every `ElemSmooth` function is continuous on each `(Fin m → ℝ) × UnitAddTorus (Fin n)`
slice. -/
theorem ElemSmooth.continuous_slice {m n r : ℕ} {F : Type*} {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) (a : Fin r → ℤ) (b : F) :
    Continuous (fun q : (Fin m → ℝ) × UnitAddTorus (Fin n) ↦ f (q.1, q.2, a, b)) :=
  (IsOpenQuotientMap.id.prodMap TauCeti.UnitAddTorus.isOpenQuotientMap_coe).isQuotientMap
    |>.continuous_iff.mpr (hf a b).continuous

/-- Every `ElemSmooth` function on `ModelGroup m n r F` is measurable when `F` is countable with
measurable singletons. -/
theorem ElemSmooth.measurable {m n r : ℕ} {F : Type*}
    [Countable F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) : Measurable f :=
  (measurable_from_prod_countable_left
    (f := fun p : ((Fin m → ℝ) × UnitAddTorus (Fin n)) × ((Fin r → ℤ) × F) ↦
      f (p.1.1, p.1.2, p.2.1, p.2.2))
    fun v ↦ (hf.continuous_slice v.1 v.2).measurable).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))

private lemma elemTorusPartialDeriv_eq_torusPartialDeriv {m n r : ℕ} {F : Type*}
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) (μ : Fin n → ℕ)
    (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    elemTorusPartialDeriv μ f (x, z, a, b) = torusPartialDeriv μ (fun z' ↦ f (x, z', a, b)) z := by
  have hsm (g : ModelGroup m n r F → ℂ) (hg : ElemSmooth g) :
      (fun z' ↦ g (x, z', a, b)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
    TauCeti.UnitAddTorus.mem_smoothFunctions.mpr ((hg a b).comp (contDiff_const.prodMk contDiff_id))
  refine congrFun (TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (hsm _ (hf.elemTorusPartialDeriv μ)) (torusPartialDeriv_mem_smoothFunctions (hsm f hf) μ)
    fun ξ ↦ ?_) z
  rw [mFourierCoeff_torusPartialDeriv (hsm f hf) μ ξ]
  have hstep : ∀ (j : Fin n) (c : ℕ) (g : ModelGroup m n r F → ℂ), ElemSmooth g →
      UnitAddTorus.mFourierCoeff (fun z' ↦ (elemTorusLineDeriv j)^[c] g (x, z', a, b)) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) ^ c *
          UnitAddTorus.mFourierCoeff (fun z' ↦ g (x, z', a, b)) ξ := by
    intro j c; induction c with
    | zero => intro _ _; simp
    | succ c ih =>
      intro g hg; rw [Function.iterate_succ_apply']
      have hgc := iterate_pres (fun _ h ↦ h.elemTorusLineDeriv j) c hg
      change UnitAddTorus.mFourierCoeff
        (UnitAddTorus.lineDeriv (fun z' ↦ (elemTorusLineDeriv j)^[c] g (x, z', a, b))
          (Pi.single j (1 : ℝ))) ξ = _
      rw [UnitAddTorus.mFourierCoeff_lineDeriv (hsm _ hgc) (Pi.single j (1 : ℝ)) ξ, ih g hg]
      have hsum : ∑ k : Fin n, (ξ k : ℂ) * (((Pi.single j (1 : ℝ) : Fin n → ℝ) k : ℝ) : ℂ) =
          (ξ j : ℂ) := by
        rw [Finset.sum_eq_single j] <;> simp (config := { contextual := true })
      rw [hsum, pow_succ']; ring
  have hfold : ∀ (k : ℕ) (T : Fin k → Fin n) (ν : Fin k → ℕ) (g : ModelGroup m n r F → ℂ),
      ElemSmooth g →
      UnitAddTorus.mFourierCoeff
        (fun z' ↦ Fin.foldl k (fun acc i ↦ (elemTorusLineDeriv (T i))^[ν i] acc) g (x, z', a, b))
        ξ =
        (∏ i : Fin k, (2 * Real.pi * Complex.I * (ξ (T i) : ℂ)) ^ ν i) *
          UnitAddTorus.mFourierCoeff (fun z' ↦ g (x, z', a, b)) ξ := by
    intro k; induction k with
    | zero => intro _ _ _ _; simp
    | succ k ih =>
      intro T ν g hg
      rw [Fin.foldl_succ_last, hstep (T (Fin.last k)) (ν (Fin.last k)) _
        (foldl_pres (fun i _ h ↦ h.elemTorusLineDeriv (T i.castSucc)) (fun i ↦ ν i.castSucc) hg),
        ih (fun i ↦ T i.castSucc) (fun i ↦ ν i.castSucc) g hg, Fin.prod_univ_castSucc]
      ring
  exact hfold n id μ f hf

private lemma elemRealLineDeriv_eq_fderiv_slice {m n r : ℕ} {F : Type*}
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) (i : Fin m)
    (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    elemRealLineDeriv i f (x, z, a, b) =
      fderiv ℝ (fun x' ↦ f (x', z, a, b)) x (Pi.single i (1 : ℝ)) := by
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  exact (((hf a b).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
    |>.lineDeriv_eq_fderiv (v := Pi.single i (1 : ℝ)))

private lemma norm_iteratedFDeriv_slice_le {m n r : ℕ} {F : Type*}
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f)
    (l : ℕ) (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    ‖iteratedFDeriv ℝ l (fun x' ↦ f (x', z, a, b)) x‖ ≤
      ∑ σ : Fin l → Fin m,
        ‖elemRealPartialDeriv (fun i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card) f
          (x, z, a, b)‖ := by
  classical
  have hsingle : ∀ (k : ℕ) (σ : Fin k → Fin m) (u : Fin m → ℝ),
      iteratedFDeriv ℝ k (fun x' ↦ f (x', z, a, b)) u (fun j ↦ (Pi.single (σ j) 1 : Fin m → ℝ)) =
        elemRealPartialDeriv (fun i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card) f
          (u, z, a, b) := by
    intro k; induction k with
    | zero =>
      intro σ u
      rw [show (fun i : Fin m ↦ (Finset.univ.filter (fun j : Fin 0 ↦ σ j = i)).card) = 0 from
          funext fun _ ↦ by simp, elemRealPartialDeriv_zero, iteratedFDeriv_zero_apply]
    | succ k ih =>
      intro σ u
      obtain ⟨y, hy⟩ := TauCeti.UnitAddTorus.surjective_coe z
      have hsm : ContDiff ℝ (∞ : ℕ∞ω) (fun x' ↦ f (x', z, a, b)) := by
        rw [← hy]; exact (hf a b).comp (contDiff_id.prodMk contDiff_const)
      rw [(hsm.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top k) u)
        |>.iteratedFDeriv_succ_apply_left']
      let β' : Fin m → ℕ := fun i ↦ (Finset.univ.filter (fun j : Fin k ↦ σ j.succ = i)).card
      rw [show (fun x' ↦ iteratedFDeriv ℝ k (fun w ↦ f (w, z, a, b)) x'
          (Fin.tail fun j : Fin (k + 1) ↦ (Pi.single (σ j) 1 : Fin m → ℝ))) =
          fun x' ↦ elemRealPartialDeriv β' f (x', z, a, b) from
          funext fun x' ↦ ih (fun j ↦ σ j.succ) x',
        ← elemRealLineDeriv_eq_fderiv_slice (hf.elemRealPartialDeriv β'),
        show elemRealLineDeriv (σ 0) (elemRealPartialDeriv β' f) =
          elemRealPartialDeriv (Pi.single (σ 0) 1) (elemRealPartialDeriv β' f) from
          (foldl_single_idx elemRealLineDeriv (σ 0) 1 _).symm,
        elemRealPartialDeriv_elemRealPartialDeriv hf]
      congr 2; funext i; rw [Pi.add_apply, Fin.card_filter_univ_succ]
      by_cases h : σ 0 = i <;> simp [β', h, eq_comm, add_comm]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv_eq : v = fun j ↦ ∑ i : Fin m, (v j i) • (Pi.single i 1 : Fin m → ℝ) := by
    funext j; ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hexpand : iteratedFDeriv ℝ l (fun x' ↦ f (x', z, a, b)) x v =
      ∑ σ : Fin l → Fin m, (∏ j : Fin l, v j (σ j)) •
        iteratedFDeriv ℝ l (fun x' ↦ f (x', z, a, b)) x
          (fun j ↦ (Pi.single (σ j) 1 : Fin m → ℝ)) := by
    conv_lhs => rw [hv_eq]
    rw [ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦
      (iteratedFDeriv ℝ l (fun x' ↦ f (x', z, a, b)) x).map_smul_univ
        (fun j ↦ v j (σ j)) (fun j ↦ (Pi.single (σ j) 1 : Fin m → ℝ))
  rw [hexpand]
  calc ‖∑ σ : Fin l → Fin m, (∏ j : Fin l, v j (σ j)) •
          iteratedFDeriv ℝ l (fun x' ↦ f (x', z, a, b)) x
            (fun j ↦ (Pi.single (σ j) 1 : Fin m → ℝ))‖
      ≤ ∑ σ : Fin l → Fin m, ‖(∏ j : Fin l, v j (σ j)) •
          iteratedFDeriv ℝ l (fun x' ↦ f (x', z, a, b)) x
            (fun j ↦ (Pi.single (σ j) 1 : Fin m → ℝ))‖ := norm_sum_le _ _
    _ = ∑ σ : Fin l → Fin m, (∏ j : Fin l, |v j (σ j)|) *
          ‖elemRealPartialDeriv (fun i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card) f
            (x, z, a, b)‖ :=
        Finset.sum_congr rfl fun σ _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod, hsingle l σ x]
    _ ≤ ∑ σ : Fin l → Fin m, (∏ j : Fin l, ‖v j‖) *
          ‖elemRealPartialDeriv (fun i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card) f
            (x, z, a, b)‖ :=
        Finset.sum_le_sum fun σ _ ↦ by gcongr; exact norm_le_pi_norm (v _) (σ _)
    _ = (∑ σ : Fin l → Fin m,
          ‖elemRealPartialDeriv (fun i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card) f
            (x, z, a, b)‖) * ∏ j : Fin l, ‖v j‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ ↦ mul_comm _ _

end PartialDerivatives

/-! ### 3. Carrier `ElemSchwartz`, algebraic structure, slices, pure tensors, and operators -/

/-- The Schwartz–Bruhat space $\mathcal{S}(\mathbb{R}^m \times \mathbb{T}^n \times \mathbb{Z}^r
\times F)$ on `ModelGroup m n r F`. -/
structure ElemSchwartz (m n r : ℕ) (F : Type*) where
  /-- The underlying complex-valued function on `ModelGroup m n r F`. -/
  toFun : ModelGroup m n r F → ℂ
  /-- Smoothness: for each `(a, b)`, the lift to `(Fin m → ℝ) × (Fin n → ℝ)` is `C^∞`. -/
  smooth' : ∀ (a : Fin r → ℤ) (b : F),
    ContDiff ℝ (∞ : ℕ∞ω)
      (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦ toFun (q.1, fun j ↦ (q.2 j : UnitAddCircle), a, b))
  /-- Rapid decay: every monomial-weighted mixed partial derivative is uniformly bounded. -/
  decay' : ∀ (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ),
    ∃ C : ℝ, ∀ p : ModelGroup m n r F,
      realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 *
        ‖elemPartialDeriv β μ toFun p‖ ≤ C

namespace ElemSchwartz

variable {m n r : ℕ} {F : Type*}

/-- `FunLike` coercion of `ElemSchwartz m n r F` to `ModelGroup m n r F → ℂ`. -/
instance instFunLike : FunLike (ElemSchwartz m n r F) (ModelGroup m n r F) ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : ModelGroup m n r F → ℂ) (hs : ElemSmooth f)
    (hd : ∀ (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ),
      ∃ C : ℝ, ∀ p : ModelGroup m n r F,
        realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 * ‖elemPartialDeriv β μ f p‖ ≤ C) :
    ⇑(ElemSchwartz.mk f hs hd : ElemSchwartz m n r F) = f := rfl

@[ext]
theorem ext {f g : ElemSchwartz m n r F} (h : ∀ p : ModelGroup m n r F, f p = g p) : f = g :=
  DFunLike.ext f g h

/-- Every element of `ElemSchwartz m n r F` satisfies `ElemSmooth`. -/
theorem smooth (f : ElemSchwartz m n r F) : ElemSmooth f := f.smooth'

/-- Every element of `ElemSchwartz m n r F` is measurable when `F` is countable with measurable
singletons. -/
theorem measurable [Countable F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (f : ElemSchwartz m n r F) : Measurable f := f.smooth.measurable

/-- The zero element of `ElemSchwartz m n r F`. -/
instance instZero : Zero (ElemSchwartz m n r F) :=
  ⟨⟨0, elemSmooth_zero, fun _ _ _ _ ↦ ⟨0, fun _ ↦ by simp⟩⟩⟩

/-- Default inhabitant `0` of `ElemSchwartz m n r F`. -/
instance instInhabited : Inhabited (ElemSchwartz m n r F) := ⟨0⟩

@[simp]
theorem coe_zero (p : ModelGroup m n r F) : (0 : ElemSchwartz m n r F) p = 0 := rfl

/-- Pointwise addition on `ElemSchwartz m n r F`. -/
instance instAdd : Add (ElemSchwartz m n r F) where
  add f g :=
    { toFun := f + g
      smooth' := f.smooth.add g.smooth
      decay' := fun γ β δ μ ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay' γ β δ μ; obtain ⟨Cg, hCg⟩ := g.decay' γ β δ μ
        refine ⟨Cf + Cg, fun p ↦ ?_⟩
        rw [elemPartialDeriv_add f.smooth g.smooth β μ, Pi.add_apply]
        have hw := mul_nonneg (realMonomialNorm_nonneg γ p.1) (intMonomialNorm_nonneg δ p.2.2.1)
        exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans_eq (mul_add _ _ _)).trans
          (add_le_add (hCf p) (hCg p)) }

@[simp]
theorem coe_add (f g : ElemSchwartz m n r F) (p : ModelGroup m n r F) :
    (f + g) p = f p + g p := rfl

/-- Pointwise negation on `ElemSchwartz m n r F`. -/
instance instNeg : Neg (ElemSchwartz m n r F) where
  neg f :=
    { toFun := -f
      smooth' := f.smooth.neg
      decay' := fun γ β δ μ ↦ by
        obtain ⟨C, hC⟩ := f.decay' γ β δ μ
        exact ⟨C, fun p ↦ by
          rw [elemPartialDeriv_neg f.smooth β μ, Pi.neg_apply, norm_neg]; exact hC p⟩ }

@[simp]
theorem coe_neg (f : ElemSchwartz m n r F) (p : ModelGroup m n r F) : (-f) p = -f p := rfl

/-- Pointwise subtraction on `ElemSchwartz m n r F`. -/
instance instSub : Sub (ElemSchwartz m n r F) where
  sub f g :=
    { toFun := f - g
      smooth' := f.smooth.sub g.smooth
      decay' := fun γ β δ μ ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay' γ β δ μ; obtain ⟨Cg, hCg⟩ := g.decay' γ β δ μ
        refine ⟨Cf + Cg, fun p ↦ ?_⟩
        rw [elemPartialDeriv_sub f.smooth g.smooth β μ, Pi.sub_apply]
        have hw := mul_nonneg (realMonomialNorm_nonneg γ p.1) (intMonomialNorm_nonneg δ p.2.2.1)
        exact ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans_eq (mul_add _ _ _)).trans
          (add_le_add (hCf p) (hCg p)) }

@[simp]
theorem coe_sub (f g : ElemSchwartz m n r F) (p : ModelGroup m n r F) :
    (f - g) p = f p - g p := rfl

/-- Pointwise scalar multiplication on `ElemSchwartz m n r F`. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R (ElemSchwartz m n r F) where
  smul c f :=
    { toFun := fun p ↦ c • f p
      smooth' := fun a b ↦ by
        have h : (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦
            c • f (q.1, fun j ↦ (q.2 j : UnitAddCircle), a, b)) =
            (c • (1 : ℂ)) • elemLift f a b := funext fun _ ↦ by simp [smul_eq_mul, smul_mul_assoc]
        rw [h]; exact (f.smooth' a b).const_smul (c • (1 : ℂ))
      decay' := fun γ β δ μ ↦ by
        obtain ⟨C, hC⟩ := f.decay' γ β δ μ
        have hsmul : (fun p ↦ c • f p) = (c • (1 : ℂ)) • (f : ModelGroup m n r F → ℂ) :=
          funext fun _ ↦ by simp [smul_eq_mul, smul_mul_assoc]
        refine ⟨‖c • (1 : ℂ)‖ * C, fun p ↦ ?_⟩
        rw [hsmul, elemPartialDeriv_smul f.smooth (c • (1 : ℂ)) β μ, Pi.smul_apply, norm_smul]
        exact (by ring : realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 *
          (‖c • (1 : ℂ)‖ * ‖elemPartialDeriv β μ f p‖) = ‖c • (1 : ℂ)‖ *
          (realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 *
            ‖elemPartialDeriv β μ f p‖)).symm ▸ mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _) }

@[simp]
theorem coe_smul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    (c : R) (f : ElemSchwartz m n r F) (p : ModelGroup m n r F) : (c • f) p = c • f p := rfl

/-- Additive commutative group structure on `ElemSchwartz m n r F`. -/
instance instAddCommGroup : AddCommGroup (ElemSchwartz m n r F) :=
  Function.Injective.addCommGroup (fun f : ElemSchwartz m n r F ↦ (f : ModelGroup m n r F → ℂ))
    DFunLike.coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `ElemSchwartz m n r F` over any scalar semiring acting compatibly on
`ℂ`. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (ElemSchwartz m n r F) :=
  Function.Injective.module R
    { toFun := fun f : ElemSchwartz m n r F ↦ (f : ModelGroup m n r F → ℂ)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- Scalar tower compatibility on `ElemSchwartz m n r F` (in particular `IsScalarTower ℝ ℂ`). -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] : IsScalarTower R₁ R₂ (ElemSchwartz m n r F) where
  smul_assoc c₁ c₂ f := ext fun p ↦ by simp [smul_assoc]

/-! #### Factor slices and pure tensors -/

/-- Fixing `(x, a, b)` produces a smooth function `z ↦ f (x, z, a, b)` in `TorusSchwartz n`. -/
def torusSlice (f : ElemSchwartz m n r F) (x : Fin m → ℝ) (a : Fin r → ℤ) (b : F) :
    TorusSchwartz n where
  toFun z := f (x, z, a, b)
  smooth' := TauCeti.UnitAddTorus.mem_smoothFunctions.mpr <|
    (f.smooth' a b).comp (contDiff_const.prodMk contDiff_id)

@[simp]
theorem torusSlice_apply (f : ElemSchwartz m n r F) (x : Fin m → ℝ) (a : Fin r → ℤ) (b : F)
    (z : UnitAddTorus (Fin n)) : f.torusSlice x a b z = f (x, z, a, b) := rfl

/-- Torus partial derivatives on `f.torusSlice x a b` coincide with `elemTorusPartialDeriv`. -/
theorem torusPartialDeriv_torusSlice (f : ElemSchwartz m n r F) (μ : Fin n → ℕ)
    (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    torusPartialDeriv μ (f.torusSlice x a b) z = elemTorusPartialDeriv μ f (x, z, a, b) :=
  (elemTorusPartialDeriv_eq_torusPartialDeriv f.smooth μ x z a b).symm

private lemma norm_pow_le_realMonomialNorm_sum (k : ℕ) (x : Fin m → ℝ) :
    ‖x‖ ^ k ≤ realMonomialNorm 0 x + ∑ i : Fin m, realMonomialNorm (Pi.single i k) x := by
  simp only [realMonomialNorm_zero, realMonomialNorm_single]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Subsingleton.elim x 0, norm_zero, zero_pow hk.ne']; simp
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun i : Fin m ↦ ‖x i‖₊)
      have hnorm : ‖x‖ = |x i₀| := by
        rw [Pi.norm_def, ← Finset.sup'_eq_sup ⟨⟨0, hm⟩, Finset.mem_univ _⟩, hi₀]; simp
      rw [hnorm]
      exact (Finset.single_le_sum (f := fun i : Fin m ↦ |x i| ^ k) (fun _ _ ↦ by positivity)
        (Finset.mem_univ i₀)).trans (le_add_of_nonneg_left zero_le_one)

/-- Fixing `(z, a, b)` produces a Euclidean Schwartz function `x ↦ f (x, z, a, b)` in
`𝓢(Fin m → ℝ, ℂ)`. -/
def realSlice (f : ElemSchwartz m n r F) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    𝓢(Fin m → ℝ, ℂ) where
  toFun x := f (x, z, a, b)
  smooth' := by
    obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    exact (f.smooth' a b).comp (contDiff_id.prodMk contDiff_const)
  decay' k l := by
    classical
    let count : (Fin l → Fin m) → Fin m → ℕ :=
      fun σ i ↦ (Finset.univ.filter (fun j ↦ σ j = i)).card
    have hbound : ∀ (γ : Fin m → ℕ) (σ : Fin l → Fin m), ∃ C : ℝ, ∀ x : Fin m → ℝ,
        realMonomialNorm γ x * ‖elemRealPartialDeriv (count σ) f (x, z, a, b)‖ ≤ C := by
      intro γ σ; obtain ⟨C, hC⟩ := f.decay' γ (count σ) 0 0
      refine ⟨C, fun x ↦ ?_⟩
      have hx := hC (x, z, a, b)
      simp only [intMonomialNorm_zero, mul_one, elemPartialDeriv, elemTorusPartialDeriv_zero] at hx
      exact hx
    choose C₀ hC₀ using fun σ ↦ hbound 0 σ
    choose C₁ hC₁ using fun (i : Fin m) (σ : Fin l → Fin m) ↦ hbound (Pi.single i k) σ
    refine ⟨(∑ σ : Fin l → Fin m, C₀ σ) + ∑ i : Fin m, ∑ σ : Fin l → Fin m, C₁ i σ, fun x ↦ ?_⟩
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (fun x' ↦ f (x', z, a, b)) x‖
        ≤ (realMonomialNorm 0 x + ∑ i : Fin m, realMonomialNorm (Pi.single i k) x) *
            ∑ σ : Fin l → Fin m, ‖elemRealPartialDeriv (count σ) f (x, z, a, b)‖ :=
          mul_le_mul (norm_pow_le_realMonomialNorm_sum k x)
            (norm_iteratedFDeriv_slice_le f.smooth l x z a b) (norm_nonneg _)
            (add_nonneg (realMonomialNorm_nonneg _ _)
              (Finset.sum_nonneg fun _ _ ↦ realMonomialNorm_nonneg _ _))
      _ = (∑ σ : Fin l → Fin m,
              realMonomialNorm 0 x * ‖elemRealPartialDeriv (count σ) f (x, z, a, b)‖) +
            ∑ i : Fin m, ∑ σ : Fin l → Fin m,
              realMonomialNorm (Pi.single i k) x *
                ‖elemRealPartialDeriv (count σ) f (x, z, a, b)‖ := by
          rw [add_mul, Finset.mul_sum, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ ≤ (∑ σ : Fin l → Fin m, C₀ σ) + ∑ i : Fin m, ∑ σ : Fin l → Fin m, C₁ i σ := by
          gcongr with σ _ i _ σ _
          · exact hC₀ σ x
          · exact hC₁ i σ x

@[simp]
theorem realSlice_apply (f : ElemSchwartz m n r F) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ)
    (b : F) (x : Fin m → ℝ) : f.realSlice z a b x = f (x, z, a, b) := rfl

end ElemSchwartz

private lemma multiIndex_induction {k : ℕ} {P : (Fin k → ℕ) → Prop} (h0 : P 0)
    (hstep : ∀ (i₀ : Fin k) (β' : Fin k → ℕ),
      P β' → P ((Pi.single i₀ 1 : Fin k → ℕ) + β')) (β : Fin k → ℕ) : P β := by
  classical
  generalize hk : (∑ i : Fin k, β i) = s
  induction s generalizing β with
  | zero =>
    have hβ : β = 0 := funext fun i ↦ Finset.sum_eq_zero_iff.mp hk i (Finset.mem_univ i)
    subst hβ; exact h0
  | succ s ih =>
    have hne : ∃ i : Fin k, β i ≠ 0 := by
      by_contra h0'; push Not at h0'
      have hsum0 : ∑ i : Fin k, β i = 0 := Finset.sum_eq_zero fun i _ ↦ h0' i
      omega
    obtain ⟨i₀, hi₀⟩ := hne
    let β' : Fin k → ℕ := Function.update β i₀ (β i₀ - 1)
    have hadd : (Pi.single i₀ 1 : Fin k → ℕ) + β' = β := funext fun j ↦ by
      by_cases hji : j = i₀
      · subst hji; simp [β']; omega
      · simp [β', hji]
    have hsum : ∑ i, ((Pi.single i₀ 1 : Fin k → ℕ) + β') i = 1 + ∑ i, β' i := by
      rw [show (fun i ↦ ((Pi.single i₀ 1 : Fin k → ℕ) + β') i) =
          fun i ↦ (Pi.single i₀ 1 : Fin k → ℕ) i + β' i from rfl, Finset.sum_add_distrib]
      simp [Pi.single_apply]
    rw [hadd] at hsum
    exact hadd ▸ hstep i₀ β' (ih β' (by omega))

private lemma contDiff_elemLift_smul_torus {m n : ℕ} {φ : (Fin m → ℝ) → ℂ}
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) {ψ : UnitAddTorus (Fin n) → ℂ}
    (hψ : ψ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (c : ℂ) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦
      φ q.1 * ψ (fun j ↦ (q.2 j : UnitAddCircle)) * c) :=
  let h1 : ContDiff ℝ (∞ : ℕ∞ω) (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦ φ q.1) :=
    hφ.comp contDiff_fst
  let h2 : ContDiff ℝ (∞ : ℕ∞ω)
      (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦ ψ (fun j ↦ (q.2 j : UnitAddCircle))) :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.mp hψ).comp contDiff_snd
  (h1.mul h2).mul (contDiff_const (c := c))

namespace ElemSchwartz

variable {m n r : ℕ} {F : Type*}

/-- Euclidean partial derivatives on `f.realSlice z a b` coincide with `elemRealPartialDeriv`. -/
theorem euclidPartialDeriv_realSlice (f : ElemSchwartz m n r F) (β : Fin m → ℕ)
    (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    euclidPartialDeriv β (f.realSlice z a b) x = elemRealPartialDeriv β f (x, z, a, b) := by
  have hsingle (i : Fin m) (g : ElemSchwartz m n r F) (u : Fin m → ℝ) :
      euclidPartialDeriv (Pi.single i 1) (g.realSlice z a b) u =
        elemRealLineDeriv i g (u, z, a, b) := by
    rw [euclidPartialDeriv_single, Function.iterate_one]
    change (∂_{(Pi.single i 1 : Fin m → ℝ)} (g.realSlice z a b)) u = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
      elemRealLineDeriv_eq_fderiv_slice g.smooth i u z a b]; rfl
  revert x; refine multiIndex_induction (P := fun β₀ ↦ ∀ x : Fin m → ℝ,
      euclidPartialDeriv β₀ (f.realSlice z a b) x = elemRealPartialDeriv β₀ f (x, z, a, b))
    (fun _ ↦ by simp) (fun i₀ β' ih x ↦ ?_) β
  let f' : ElemSchwartz m n r F :=
    { toFun := elemRealPartialDeriv β' f
      smooth' := f.smooth.elemRealPartialDeriv β'
      decay' := fun γ₀ β₀ δ₀ μ₀ ↦ by
        obtain ⟨C, hC⟩ := f.decay' γ₀ (β₀ + β') δ₀ μ₀; refine ⟨C, fun p ↦ ?_⟩
        have heq : elemPartialDeriv β₀ μ₀ (elemRealPartialDeriv β' f) =
            elemPartialDeriv (β₀ + β') μ₀ f := by
          unfold elemPartialDeriv
          rw [← elemRealPartialDeriv_comm_elemTorusPartialDeriv f.smooth β' μ₀,
            elemRealPartialDeriv_elemRealPartialDeriv (f.smooth.elemTorusPartialDeriv μ₀)]
        rw [heq]; exact hC p }
  rw [← euclidPartialDeriv_comp, ContinuousLinearMap.comp_apply,
    show euclidPartialDeriv β' (f.realSlice z a b) = f'.realSlice z a b from SchwartzMap.ext ih,
    hsingle i₀ f' x]
  change elemRealLineDeriv i₀ (elemRealPartialDeriv β' f) (x, z, a, b) = _
  rw [show elemRealLineDeriv i₀ (elemRealPartialDeriv β' f) =
      elemRealPartialDeriv (Pi.single i₀ 1) (elemRealPartialDeriv β' f) from
    (foldl_single_idx elemRealLineDeriv i₀ 1 _).symm,
    elemRealPartialDeriv_elemRealPartialDeriv f.smooth]

private lemma elemPartialDeriv_pureTensor_raw (φ : 𝓢(Fin m → ℝ, ℂ)) (ψ : TorusSchwartz n)
    (h : DiscreteSchwartz r) (u : F → ℂ) (β : Fin m → ℕ) (μ : Fin n → ℕ)
    (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    elemPartialDeriv β μ
        (fun p : ModelGroup m n r F ↦ φ p.1 * ψ p.2.1 * (h p.2.2.1 * u p.2.2.2)) (x, z, a, b) =
      euclidPartialDeriv β φ x * torusPartialDeriv μ ψ z * (h a * u b) := by
  let raw : ModelGroup m n r F → ℂ := fun p ↦ φ p.1 * ψ p.2.1 * (h p.2.2.1 * u p.2.2.2)
  have hraw_sm : ElemSmooth raw := fun a' b' ↦
    contDiff_elemLift_smul_torus (φ.smooth ⊤) ψ.smooth' (h a' * u b')
  have htorus_eq : elemTorusPartialDeriv μ raw =
      fun p : ModelGroup m n r F ↦
        (torusPartialDeriv μ ψ p.2.1 * (h p.2.2.1 * u p.2.2.2)) * φ p.1 := by
    funext ⟨x', z', a', b'⟩
    rw [elemTorusPartialDeriv_eq_torusPartialDeriv hraw_sm μ x' z' a' b']
    have hfun : (fun w : UnitAddTorus (Fin n) ↦ raw (x', w, a', b')) =
        (φ x' * (h a' * u b')) • (ψ : UnitAddTorus (Fin n) → ℂ) :=
      funext fun _ ↦ by simp [raw, smul_eq_mul]; ring
    have hts := congrFun (torusPartialDeriv_smul ψ.smooth' (φ x' * (h a' * u b')) μ) z'
    have hψ_fun : (ψ.toFun : UnitAddTorus (Fin n) → ℂ) = ⇑ψ := rfl
    rw [hψ_fun] at hts
    rw [hfun, hts]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  let c : UnitAddTorus (Fin n) × (Fin r → ℤ) × F → ℂ :=
    fun q ↦ torusPartialDeriv μ ψ q.1 * (h q.2.1 * u q.2.2)
  have hline (i : Fin m) (ψ₀ : 𝓢(Fin m → ℝ, ℂ)) (p : ModelGroup m n r F) :
      elemRealLineDeriv i (fun q : ModelGroup m n r F ↦ c q.2 * ψ₀ q.1) p =
        c p.2 * (∂_{(Pi.single i 1 : Fin m → ℝ)} ψ₀) p.1 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ p.1 + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add p.1
    have hdψ : HasFDerivAt (ψ₀ : (Fin m → ℝ) → ℂ)
        (fderiv ℝ (ψ₀ : (Fin m → ℝ) → ℂ) p.1) (p.1 + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
      simpa using ψ₀.differentiableAt.hasFDerivAt
    have hψ : HasDerivAt (fun t : ℝ ↦ ψ₀ (p.1 + t • Pi.single i (1 : ℝ)))
        (fderiv ℝ (ψ₀ : (Fin m → ℝ) → ℂ) p.1 (Pi.single i 1)) 0 :=
      hdψ.comp_hasDerivAt 0 hpath
    unfold elemRealLineDeriv
    rw [(hψ.const_mul (c p.2)).deriv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hreal (β₀ : Fin m → ℕ) (p : ModelGroup m n r F) :
      elemRealPartialDeriv β₀ (fun q : ModelGroup m n r F ↦ c q.2 * φ q.1) p =
        c p.2 * euclidPartialDeriv β₀ φ p.1 := by
    have hsm_c : ElemSmooth (fun q : ModelGroup m n r F ↦ c q.2 * φ q.1) := fun a' b' ↦ by
      have hfun : (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦
          c (fun j ↦ (q.2 j : UnitAddCircle), a', b') * φ q.1) =
          fun q ↦ φ q.1 * torusPartialDeriv μ ψ (fun j ↦ (q.2 j : UnitAddCircle)) *
            (h a' * u b') := funext fun q ↦ by simp only [c]; ring
      exact hfun ▸ contDiff_elemLift_smul_torus (φ.smooth ⊤)
        (torusPartialDeriv_mem_smoothFunctions ψ.smooth' μ) (h a' * u b')
    revert p; refine multiIndex_induction (P := fun β₀ ↦ ∀ p : ModelGroup m n r F,
        elemRealPartialDeriv β₀ (fun q : ModelGroup m n r F ↦ c q.2 * φ q.1) p =
          c p.2 * euclidPartialDeriv β₀ φ p.1)
      (fun _ ↦ by simp) (fun i₀ β' ih p ↦ ?_) β₀
    have hsingle_eq : elemRealPartialDeriv (Pi.single i₀ 1)
        (fun q : ModelGroup m n r F ↦ c q.2 * euclidPartialDeriv β' φ q.1) p =
        elemRealLineDeriv i₀
          (fun q : ModelGroup m n r F ↦ c q.2 * euclidPartialDeriv β' φ q.1) p :=
      congrFun (foldl_single_idx elemRealLineDeriv i₀ 1 _) p
    rw [← elemRealPartialDeriv_elemRealPartialDeriv hsm_c, funext ih, hsingle_eq, hline,
      ← euclidPartialDeriv_comp, ContinuousLinearMap.comp_apply, euclidPartialDeriv_single,
      Function.iterate_one]; rfl
  unfold elemPartialDeriv
  change elemRealPartialDeriv β (elemTorusPartialDeriv μ raw) (x, z, a, b) = _
  rw [htorus_eq, hreal β (x, z, a, b)]; simp only [c]; ring

/-- Pure tensor product `φ ⊗ ψ ⊗ h ⊗ u` in `ElemSchwartz m n r F` (for finite `F`). -/
noncomputable def pureTensor [Fintype F] (φ : 𝓢(Fin m → ℝ, ℂ)) (ψ : TorusSchwartz n)
    (h : DiscreteSchwartz r) (u : F → ℂ) : ElemSchwartz m n r F where
  toFun p := φ p.1 * ψ p.2.1 * (h p.2.2.1 * u p.2.2.2)
  smooth' a' b' := by
    have h1 : ContDiff ℝ (∞ : ℕ∞ω) (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦ φ q.1) :=
      (φ.smooth ⊤).comp contDiff_fst
    have h2 : ContDiff ℝ (∞ : ℕ∞ω)
        (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦ ψ (fun j ↦ (q.2 j : UnitAddCircle))) :=
      (TauCeti.UnitAddTorus.mem_smoothFunctions.mp ψ.smooth').comp contDiff_snd
    have h3 : ContDiff ℝ (∞ : ℕ∞ω)
        (fun _ : (Fin m → ℝ) × (Fin n → ℝ) ↦ h a' * u b') := contDiff_const
    exact (h1.mul h2).mul h3
  decay' γ β δ μ := by
    refine ⟨euclidSupSeminorm m γ β φ * torusSupSeminorm n μ ψ * discreteSupSeminorm r δ h *
        ∑ b' : F, ‖u b'‖, fun ⟨x, z, a, b⟩ ↦ ?_⟩
    rw [elemPartialDeriv_pureTensor_raw]
    have hφ := le_euclidSupSeminorm m γ β φ x
    have hψ := norm_torusPartialDeriv_le_torusSupSeminorm n μ ψ z
    have hh := le_discreteSupSeminorm r δ h a
    have hu : ‖u b‖ ≤ ∑ b' : F, ‖u b'‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)
    have hφ_nn := mul_nonneg (realMonomialNorm_nonneg γ x) (norm_nonneg (euclidPartialDeriv β φ x))
    have hh_nn := mul_nonneg (intMonomialNorm_nonneg δ a) (norm_nonneg (h a))
    calc realMonomialNorm γ x * intMonomialNorm δ a *
          ‖euclidPartialDeriv β φ x * torusPartialDeriv μ ψ z * (h a * u b)‖
        = (realMonomialNorm γ x * ‖euclidPartialDeriv β φ x‖) *
            ‖torusPartialDeriv μ ψ z‖ * (intMonomialNorm δ a * ‖h a‖) * ‖u b‖ := by
          simp only [norm_mul]; ring
      _ ≤ euclidSupSeminorm m γ β φ * torusSupSeminorm n μ ψ * discreteSupSeminorm r δ h *
            ∑ b' : F, ‖u b'‖ := by gcongr

@[simp]
theorem pureTensor_apply [Fintype F] (φ : 𝓢(Fin m → ℝ, ℂ)) (ψ : TorusSchwartz n)
    (h : DiscreteSchwartz r) (u : F → ℂ) (x : Fin m → ℝ) (z : UnitAddTorus (Fin n))
    (a : Fin r → ℤ) (b : F) :
    pureTensor φ ψ h u (x, z, a, b) = φ x * ψ z * h a * u b := by
  change φ x * ψ z * (h a * u b) = _; ring

/-- Mixed partial derivatives act factorwise on pure tensors. -/
theorem elemPartialDeriv_pureTensor [Fintype F] (φ : 𝓢(Fin m → ℝ, ℂ)) (ψ : TorusSchwartz n)
    (h : DiscreteSchwartz r) (u : F → ℂ) (β : Fin m → ℕ) (μ : Fin n → ℕ)
    (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    elemPartialDeriv β μ (pureTensor φ ψ h u) (x, z, a, b) =
      euclidPartialDeriv β φ x * torusPartialDeriv μ ψ z * h a * u b := by
  change elemPartialDeriv β μ (fun p ↦ φ p.1 * ψ p.2.1 * (h p.2.2.1 * u p.2.2.2)) (x, z, a, b) = _
  rw [elemPartialDeriv_pureTensor_raw]; ring

end ElemSchwartz

/-- `ElemSchwartz m n r F` is nontrivial whenever `F` is finite and nonempty. -/
theorem nontrivial_elemSchwartz (m n r : ℕ) (F : Type*) [Finite F] [Nonempty F] :
    Nontrivial (ElemSchwartz m n r F) := by
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨φ, hφ⟩ := exists_nonzero_euclidSchwartz m
  have hex : ∃ x₀ : Fin m → ℝ, φ x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hφ (SchwartzMap.ext h)
  obtain ⟨x₀, hx₀⟩ := hex
  let f : ElemSchwartz m n r F :=
    ElemSchwartz.pureTensor φ (mFourierElem (0 : Fin n → ℤ)) (DiscreteSchwartz.single r 0)
      (fun _ ↦ 1)
  refine ⟨⟨f, 0, fun hf ↦ hx₀ ?_⟩⟩
  simpa [f, UnitAddTorus.mFourier_zero] using
    DFunLike.congr_fun hf (x₀, 0, 0, Classical.arbitrary F)

/-! #### Monomial multiplication and differential operators on `ElemSchwartz` -/

section Operators

variable {m n r : ℕ} {F : Type*}

/-- Mixed partial derivative `∂_x^β ∂_z^μ` as a `ℂ`-linear endomorphism of
`ElemSchwartz m n r F`. -/
noncomputable def elemPartialDerivLM (β : Fin m → ℕ) (μ : Fin n → ℕ) :
    ElemSchwartz m n r F →ₗ[ℂ] ElemSchwartz m n r F where
  toFun f :=
    { toFun := elemPartialDeriv β μ f
      smooth' := f.smooth.elemPartialDeriv β μ
      decay' := fun γ β' δ μ' ↦ by
        obtain ⟨C, hC⟩ := f.decay' γ (β' + β) δ (μ' + μ)
        exact ⟨C, fun p ↦ by
          rw [elemPartialDeriv_elemPartialDeriv f.smooth β' β μ' μ]; exact hC p⟩ }
  map_add' f g := ElemSchwartz.ext fun p ↦ congrFun (elemPartialDeriv_add f.smooth g.smooth β μ) p
  map_smul' c f := ElemSchwartz.ext fun p ↦ congrFun (elemPartialDeriv_smul f.smooth c β μ) p

@[simp]
theorem elemPartialDerivLM_apply (β : Fin m → ℕ) (μ : Fin n → ℕ) (f : ElemSchwartz m n r F)
    (p : ModelGroup m n r F) :
    elemPartialDerivLM β μ f p = elemPartialDeriv β μ f p := rfl

private lemma elemSmooth_mul_realCoord (i : Fin m) {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) : ElemSmooth (fun p : ModelGroup m n r F ↦ (p.1 i : ℂ) * f p) := fun a b ↦
  let L : (Fin m → ℝ) × (Fin n → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin n → ℝ)))
  L.contDiff.mul (hf a b)

private lemma elemRealLineDeriv_mul_realCoord (k i : Fin m) {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) :
    elemRealLineDeriv k (fun p : ModelGroup m n r F ↦ (p.1 i : ℂ) * f p) =
      fun p ↦ (if k = i then f p else 0) + (p.1 i : ℂ) * elemRealLineDeriv k f p := by
  funext ⟨x, z, a, b⟩
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  let v : Fin m → ℝ := Pi.single k (1 : ℝ)
  let fx : (Fin m → ℝ) → ℂ := fun x' ↦ f (x', fun j ↦ (y j : UnitAddCircle), a, b)
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hsm_x : ContDiff ℝ (∞ : ℕ∞ω) fx := (hf a b).comp (contDiff_id.prodMk contDiff_const)
  have hf_d : HasDerivAt (fun t : ℝ ↦ fx (x + t • v)) (fderiv ℝ fx x v) (0 : ℝ) :=
    (hsm_x.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have hcoord : HasDerivAt (fun t : ℝ ↦ ((x + t • v) i : ℂ)) (if k = i then 1 else 0) 0 := by
    rw [show (fun t : ℝ ↦ ((x + t • v) i : ℂ)) =
        fun t : ℝ ↦ (x i : ℂ) + (t : ℂ) * (if k = i then 1 else 0) from
      funext fun t ↦ by by_cases hki : k = i <;> simp [v, hki]]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (if k = i then (1 : ℂ) else 0) |>.const_add (x i : ℂ)
  have hmul_deriv := (hcoord.mul hf_d).deriv
  change deriv (fun t : ℝ ↦ ((x + t • v) i : ℂ) * fx (x + t • v)) 0 = _
  change deriv (fun t : ℝ ↦ ((x + t • v) i : ℂ) * fx (x + t • v)) 0 = _ at hmul_deriv
  rw [hmul_deriv,
    ← elemRealLineDeriv_eq_fderiv_slice hf k x (fun j ↦ (y j : UnitAddCircle)) a b]
  by_cases hki : k = i <;> simp [fx, hki]

private lemma elemPartialDeriv_mul_realCoord (i : Fin m) (β : Fin m → ℕ) (μ : Fin n → ℕ)
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) :
    elemPartialDeriv β μ (fun p : ModelGroup m n r F ↦ (p.1 i : ℂ) * f p) =
      fun p ↦ (β i : ℂ) * elemPartialDeriv (Function.update β i (β i - 1)) μ f p +
        (p.1 i : ℂ) * elemPartialDeriv β μ f p := by
  classical
  have htorus : elemTorusPartialDeriv μ (fun p : ModelGroup m n r F ↦ (p.1 i : ℂ) * f p) =
      fun p ↦ (p.1 i : ℂ) * elemTorusPartialDeriv μ f p := by
    funext ⟨x, z, a, b⟩
    rw [elemTorusPartialDeriv_eq_torusPartialDeriv (elemSmooth_mul_realCoord i hf) μ x z a b,
      elemTorusPartialDeriv_eq_torusPartialDeriv hf μ x z a b]
    have hsm : (fun z' ↦ f (x, z', a, b)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
      TauCeti.UnitAddTorus.mem_smoothFunctions.mpr
        ((hf a b).comp (contDiff_const.prodMk contDiff_id))
    change torusPartialDeriv μ ((x i : ℂ) • fun z' ↦ f (x, z', a, b)) z = _
    rw [torusPartialDeriv_smul hsm (x i : ℂ) μ]; rfl
  unfold elemPartialDeriv; rw [htorus]
  set g := elemTorusPartialDeriv μ f; have hg := hf.elemTorusPartialDeriv μ
  refine multiIndex_induction (P := fun β' ↦
      elemRealPartialDeriv β' (fun p : ModelGroup m n r F ↦ (p.1 i : ℂ) * g p) =
        fun p ↦ (β' i : ℂ) * elemRealPartialDeriv (Function.update β' i (β' i - 1)) g p +
          (p.1 i : ℂ) * elemRealPartialDeriv β' g p)
    (funext fun _ ↦ by simp) (fun j₀ α ih ↦ ?_) β
  have hsingle (v : ModelGroup m n r F → ℂ) :
      elemRealPartialDeriv (Pi.single j₀ 1) v = elemRealLineDeriv j₀ v :=
    foldl_single_idx elemRealLineDeriv j₀ 1 v
  have hline_eq (δ : Fin m → ℕ) :
      elemRealLineDeriv j₀ (elemRealPartialDeriv δ g) =
        elemRealPartialDeriv (Pi.single j₀ 1 + δ) g := by
    rw [← hsingle, elemRealPartialDeriv_elemRealPartialDeriv hg]
  rw [← elemRealPartialDeriv_elemRealPartialDeriv (elemSmooth_mul_realCoord i hg), ih, hsingle]
  have hlin := lineDeriv_lift_linear (m := m) (n := n) (r := r) (F := F) (elemRealLineDeriv j₀)
    (Pi.single j₀ 1, 0) (fun _ h ↦ elemLift_elemRealLineDeriv h j₀)
    (funext fun _ ↦ by simp [elemRealLineDeriv])
  rw [show (fun p : ModelGroup m n r F ↦
        (α i : ℂ) * elemRealPartialDeriv (Function.update α i (α i - 1)) g p +
          (p.1 i : ℂ) * elemRealPartialDeriv α g p) =
      ((α i : ℂ) • elemRealPartialDeriv (Function.update α i (α i - 1)) g) +
        fun p ↦ (p.1 i : ℂ) * elemRealPartialDeriv α g p from rfl,
    hlin.2.1 _ _ ((hg.elemRealPartialDeriv _).smul _)
      (elemSmooth_mul_realCoord i (hg.elemRealPartialDeriv α)),
    hlin.2.2 _ _ (hg.elemRealPartialDeriv _),
    elemRealLineDeriv_mul_realCoord j₀ i (hg.elemRealPartialDeriv α), hline_eq, hline_eq]
  funext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hji : j₀ = i
  · subst hji; simp only [↓reduceIte, Pi.single_eq_same]
    have hupd : Function.update ((Pi.single j₀ 1 : Fin m → ℕ) + α) j₀ (1 + α j₀ - 1) = α :=
      funext fun j ↦ by by_cases hjj : j = j₀ <;> simp [hjj]
    rcases Nat.eq_zero_or_pos (α j₀) with h0 | hpos
    · rw [hupd, h0]; simp [g]
    · have hidx : (Pi.single j₀ 1 : Fin m → ℕ) + Function.update α j₀ (α j₀ - 1) = α :=
        funext fun j ↦ by by_cases hjj : j = j₀ <;> simp [hjj]; omega
      rw [hidx, hupd]; simp only [g]; push_cast; ring
  · let α' : Fin m → ℕ := Pi.single j₀ 1 + α
    have hidx : (Pi.single j₀ 1 : Fin m → ℕ) + Function.update α i (α i - 1) =
        Function.update α' i (α' i - 1) := by
      funext j
      by_cases hj1 : j = i
      · subst hj1; simp [α', Ne.symm hji]
      · by_cases hj2 : j = j₀
        · subst hj2; simp [α', hji]
        · simp [α', hj1, hj2]
    have hcoeff : (α' i : ℂ) = (α i : ℂ) := by
      simp [α', Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hji)]
    change (α i : ℂ) * elemRealPartialDeriv
          ((Pi.single j₀ 1 : Fin m → ℕ) + Function.update α i (α i - 1)) g p +
        ((if j₀ = i then elemRealPartialDeriv α g p else 0) +
          (p.1 i : ℂ) * elemRealPartialDeriv α' g p) =
        (α' i : ℂ) * elemRealPartialDeriv (Function.update α' i (α' i - 1)) g p +
          (p.1 i : ℂ) * elemRealPartialDeriv α' g p
    rw [hidx, hcoeff]; simp [hji]

private def mulRealCoordLM (i : Fin m) : ElemSchwartz m n r F →ₗ[ℂ] ElemSchwartz m n r F where
  toFun f :=
    { toFun := fun p ↦ (p.1 i : ℂ) * f p
      smooth' := elemSmooth_mul_realCoord i f.smooth
      decay' := fun γ β δ μ ↦ by
        obtain ⟨C₁, hC₁⟩ := f.decay' γ (Function.update β i (β i - 1)) δ μ
        obtain ⟨C₂, hC₂⟩ := f.decay' (γ + Pi.single i 1) β δ μ
        refine ⟨(β i : ℝ) * max C₁ 0 + max C₂ 0, fun p ↦ ?_⟩
        rw [elemPartialDeriv_mul_realCoord i β μ f.smooth]
        have hw := mul_nonneg (realMonomialNorm_nonneg γ p.1) (intMonomialNorm_nonneg δ p.2.2.1)
        calc realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 *
              ‖(β i : ℂ) * elemPartialDeriv (Function.update β i (β i - 1)) μ f p +
                (p.1 i : ℂ) * elemPartialDeriv β μ f p‖
            ≤ realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 *
                (‖(β i : ℂ) * elemPartialDeriv (Function.update β i (β i - 1)) μ f p‖ +
                  ‖(p.1 i : ℂ) * elemPartialDeriv β μ f p‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
          _ = (β i : ℝ) * (realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 *
                  ‖elemPartialDeriv (Function.update β i (β i - 1)) μ f p‖) +
                realMonomialNorm (γ + Pi.single i 1) p.1 * intMonomialNorm δ p.2.2.1 *
                  ‖elemPartialDeriv β μ f p‖ := by
              rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
                realMonomialNorm_add, realMonomialNorm_single, pow_one]; ring
          _ ≤ (β i : ℝ) * max C₁ 0 + max C₂ 0 :=
              add_le_add
                (mul_le_mul_of_nonneg_left ((hC₁ p).trans (le_max_left _ _)) (Nat.cast_nonneg _))
                ((hC₂ p).trans (le_max_left _ _)) }
  map_add' f g := ElemSchwartz.ext fun p ↦ by
    change (p.1 i : ℂ) * (f + g) p = (p.1 i : ℂ) * f p + (p.1 i : ℂ) * g p
    rw [ElemSchwartz.coe_add, mul_add]
  map_smul' c f := ElemSchwartz.ext fun p ↦ by
    change (p.1 i : ℂ) * (c • f) p = c * ((p.1 i : ℂ) * f p)
    rw [ElemSchwartz.coe_smul, smul_eq_mul, mul_left_comm]

private lemma elemSmooth_mul_discrete (c : (Fin r → ℤ) × F → ℂ) {f : ModelGroup m n r F → ℂ}
    (hf : ElemSmooth f) : ElemSmooth (fun p : ModelGroup m n r F ↦ c p.2.2 * f p) := fun a b ↦
  (contDiff_const (c := c (a, b))).mul (hf a b)

private lemma elemPartialDeriv_mul_discrete (c : (Fin r → ℤ) × F → ℂ)
    {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) (β : Fin m → ℕ) (μ : Fin n → ℕ) :
    elemPartialDeriv β μ (fun p ↦ c p.2.2 * f p) =
      fun p ↦ c p.2.2 * elemPartialDeriv β μ f p := by
  have htorus : elemTorusPartialDeriv μ (fun p ↦ c p.2.2 * f p) =
      fun p ↦ c p.2.2 * elemTorusPartialDeriv μ f p := by
    funext ⟨x, z, a, b⟩
    rw [elemTorusPartialDeriv_eq_torusPartialDeriv (elemSmooth_mul_discrete c hf) μ x z a b,
      elemTorusPartialDeriv_eq_torusPartialDeriv hf μ x z a b]
    have hsm : (fun z' ↦ f (x, z', a, b)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
      TauCeti.UnitAddTorus.mem_smoothFunctions.mpr
        ((hf a b).comp (contDiff_const.prodMk contDiff_id))
    change torusPartialDeriv μ (c (a, b) • fun z' ↦ f (x, z', a, b)) z = _
    rw [torusPartialDeriv_smul hsm (c (a, b)) μ]; rfl
  have hline (i : Fin m) {g : ModelGroup m n r F → ℂ} (hg : ElemSmooth g) :
      elemRealLineDeriv i (fun p ↦ c p.2.2 * g p) = fun p ↦ c p.2.2 * elemRealLineDeriv i g p := by
    funext ⟨x, z, a, b⟩
    rw [elemRealLineDeriv_eq_fderiv_slice (elemSmooth_mul_discrete c hg) i x z a b,
      elemRealLineDeriv_eq_fderiv_slice hg i x z a b]
    obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    have hdiff := ((hg a b).comp (contDiff_id.prodMk (contDiff_const :
      ContDiff ℝ (∞ : ℕ∞ω) (fun _ : Fin m → ℝ ↦ y)))).differentiable (by simp) x
    change fderiv ℝ (c (a, b) • ((fun q ↦ g (q.1, fun j ↦ (q.2 j : UnitAddCircle), a, b)) ∘
      fun x' : Fin m → ℝ ↦ (id x', y))) x (Pi.single i 1) = _
    rw [fderiv_const_smul hdiff (c (a, b))]; rfl
  unfold elemPartialDeriv; rw [htorus]
  set g := elemTorusPartialDeriv μ f; have hg := hf.elemTorusPartialDeriv μ
  refine multiIndex_induction (P := fun β' ↦
      elemRealPartialDeriv β' (fun p ↦ c p.2.2 * g p) =
        fun p ↦ c p.2.2 * elemRealPartialDeriv β' g p)
    (by simp) (fun i₀ β' ih ↦ ?_) β
  have hsingle (v : ModelGroup m n r F → ℂ) :
      elemRealPartialDeriv (Pi.single i₀ 1) v = elemRealLineDeriv i₀ v :=
    foldl_single_idx elemRealLineDeriv i₀ 1 v
  rw [← elemRealPartialDeriv_elemRealPartialDeriv (elemSmooth_mul_discrete c hg), ih, hsingle,
    hline i₀ (hg.elemRealPartialDeriv β')]
  funext p
  rw [← hsingle (elemRealPartialDeriv β' g), elemRealPartialDeriv_elemRealPartialDeriv hg]

private lemma elemMonomialOp_mem (γ : Fin m → ℕ) (δ : Fin r → ℕ) (β : Fin m → ℕ) (μ : Fin n → ℕ)
    (f : ElemSchwartz m n r F) :
    ∃ g : ElemSchwartz m n r F, ∀ p : ModelGroup m n r F,
      g p = realMonomial γ p.1 * intMonomial δ p.2.2.1 * elemPartialDeriv β μ f p := by
  let f₀ : ElemSchwartz m n r F :=
    { toFun := fun p ↦ intMonomial δ p.2.2.1 * elemPartialDeriv β μ f p
      smooth' := elemSmooth_mul_discrete (fun q ↦ intMonomial δ q.1) (f.smooth.elemPartialDeriv β μ)
      decay' := fun γ' β' δ' μ' ↦ by
        obtain ⟨C, hC⟩ := f.decay' γ' (β' + β) (δ' + δ) (μ' + μ)
        refine ⟨C, fun p ↦ ?_⟩
        rw [elemPartialDeriv_mul_discrete (fun q ↦ intMonomial δ q.1)
          (f.smooth.elemPartialDeriv β μ) β' μ',
          elemPartialDeriv_elemPartialDeriv f.smooth β' β μ' μ]
        exact (by rw [norm_mul, norm_intMonomial, intMonomialNorm_add]; ring :
          realMonomialNorm γ' p.1 * intMonomialNorm δ' p.2.2.1 *
            ‖intMonomial δ p.2.2.1 * elemPartialDeriv (β' + β) (μ' + μ) f p‖ =
          realMonomialNorm γ' p.1 * intMonomialNorm (δ' + δ) p.2.2.1 *
            ‖elemPartialDeriv (β' + β) (μ' + μ) f p‖).symm ▸ hC p }
  have hmul (γ₀ : Fin m → ℕ) :
      ∃ g : ElemSchwartz m n r F, ∀ p : ModelGroup m n r F, g p = realMonomial γ₀ p.1 * f₀ p := by
    refine multiIndex_induction (P := fun γ₀ ↦ ∃ g : ElemSchwartz m n r F,
        ∀ p : ModelGroup m n r F, g p = realMonomial γ₀ p.1 * f₀ p)
      ⟨f₀, fun _ ↦ by simp⟩ (fun i₀ γ' ih ↦ ?_) γ₀
    obtain ⟨g', hg'⟩ := ih
    refine ⟨mulRealCoordLM i₀ g', fun p ↦ ?_⟩
    change (p.1 i₀ : ℂ) * g' p = _
    rw [hg' p, realMonomial_add, realMonomial_single, pow_one, mul_assoc]
  obtain ⟨g, hg⟩ := hmul γ
  exact ⟨g, fun p ↦ by rw [hg p]; change realMonomial γ p.1 * (intMonomial δ p.2.2.1 * _) = _; ring⟩

/-- Combined monomial-multiplication and mixed partial-derivative operator
`f ↦ (x, z, a, b) ↦ realMonomial γ x * intMonomial δ a * elemPartialDeriv β μ f (x, z, a, b)`
as a `ℂ`-linear endomorphism of `ElemSchwartz m n r F`. -/
noncomputable def elemMonomialOp (γ : Fin m → ℕ) (δ : Fin r → ℕ)
    (β : Fin m → ℕ) (μ : Fin n → ℕ) : ElemSchwartz m n r F →ₗ[ℂ] ElemSchwartz m n r F where
  toFun f :=
    { toFun := fun p ↦ realMonomial γ p.1 * intMonomial δ p.2.2.1 * elemPartialDeriv β μ f p
      smooth' := fun a b ↦ by
        obtain ⟨g, hg⟩ := elemMonomialOp_mem γ δ β μ f
        have hfun : (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦
            realMonomial γ q.1 * intMonomial δ a *
              elemPartialDeriv β μ f (q.1, fun j ↦ (q.2 j : UnitAddCircle), a, b)) =
            elemLift g a b :=
          funext fun q ↦ (hg (q.1, fun j ↦ (q.2 j : UnitAddCircle), a, b)).symm
        exact hfun ▸ g.smooth' a b
      decay' := by
        obtain ⟨g, hg⟩ := elemMonomialOp_mem γ δ β μ f
        rw [show (fun p : ModelGroup m n r F ↦
            realMonomial γ p.1 * intMonomial δ p.2.2.1 * elemPartialDeriv β μ f p) = g from
          funext fun p ↦ (hg p).symm]
        exact g.decay' }
  map_add' f g := ElemSchwartz.ext fun p ↦ by
    change realMonomial γ p.1 * intMonomial δ p.2.2.1 * elemPartialDeriv β μ (⇑(f + g)) p =
      realMonomial γ p.1 * intMonomial δ p.2.2.1 * elemPartialDeriv β μ f p +
        realMonomial γ p.1 * intMonomial δ p.2.2.1 * elemPartialDeriv β μ g p
    rw [show (⇑(f + g) : ModelGroup m n r F → ℂ) = ⇑f + ⇑g from rfl,
      elemPartialDeriv_add f.smooth g.smooth β μ, Pi.add_apply, mul_add]
  map_smul' c f := ElemSchwartz.ext fun p ↦ by
    change realMonomial γ p.1 * intMonomial δ p.2.2.1 * elemPartialDeriv β μ (⇑(c • f)) p =
      c * (realMonomial γ p.1 * intMonomial δ p.2.2.1 * elemPartialDeriv β μ f p)
    rw [show (⇑(c • f) : ModelGroup m n r F → ℂ) = c • ⇑f from rfl,
      elemPartialDeriv_smul f.smooth c β μ, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem elemMonomialOp_apply (γ : Fin m → ℕ) (δ : Fin r → ℕ) (β : Fin m → ℕ) (μ : Fin n → ℕ)
    (f : ElemSchwartz m n r F) (p : ModelGroup m n r F) :
    elemMonomialOp γ δ β μ f p =
      realMonomial γ p.1 * intMonomial δ p.2.2.1 * elemPartialDeriv β μ f p := rfl

end Operators

end SchwartzBruhat

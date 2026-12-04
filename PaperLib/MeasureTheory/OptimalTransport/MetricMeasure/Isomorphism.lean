/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Isomorphisms and $\ell^2$-Products of Metric-Measure Spaces

Develops isomorphisms between complete separable Borel metric-measure spaces
`TauCeti.MetricMeasureSpace` via mutually inverse measure-preserving isometries
(`MetricMeasureIso`), together with the $\ell^2$-product metric-measure space construction
(`prodMetricMeasure`) on `WithLp 2 (X × Y)` and product functoriality (`MetricMeasureIso.prod`).
All definitions and theorems are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso`: isomorphism of complete separable
  Borel metric-measure spaces given by mutually inverse `TauCeti.MeasurePreservingIsometry` maps.
- `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.toEquiv`: underlying bijection.
- `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.refl`,
  `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.symm`,
  `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.trans`: groupoid operations on
  metric-measure isomorphisms.
- `PaperLib.MeasureTheory.OptimalTransport.prodMetricMeasure`: $\ell^2$-product metric-measure
  space on `WithLp 2 (X × Y)` equipped with the pushforward of `M₁.reference.prod M₂.reference`.
- `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.prod`: functorial product of
  metric-measure isomorphisms.

## Main results

- `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.ext`,
  `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.isometry`,
  `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.measurePreserving`,
  `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.bijective`: structural API and
  `simp` lemmas for `MetricMeasureIso`.
- `PaperLib.MeasureTheory.OptimalTransport.prodMetricMeasure_reference`: reference measure formula
  for `prodMetricMeasure`.
- `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.prod_apply`: evaluation formula for
  `MetricMeasureIso.prod`.

## References

* K.-T. Sturm, *On the geometry of metric measure spaces*, Acta Math. **196** (2006), 65–131,
  doi:10.1007/s11511-006-0002-8.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin–Heidelberg, 2009, doi:10.1007/978-3-540-71050-9.
* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Modern Birkhäuser
  Classics, Birkhäuser Boston, 2007, doi:10.1007/978-0-8176-4583-0.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PaperLib.MeasureTheory.OptimalTransport

universe u v w u₁ v₁

section Basic

variable {X : Type u} {Y : Type v}
  [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y]

/-- An **isomorphism of metric-measure spaces**: two mutually inverse measure-preserving
isometries between complete separable Borel metric-measure spaces. -/
structure MetricMeasureIso (M : TauCeti.MetricMeasureSpace X)
    (N : TauCeti.MetricMeasureSpace Y) where
  /-- The forward measure-preserving isometry. -/
  toHom : TauCeti.MeasurePreservingIsometry M N
  /-- The inverse measure-preserving isometry. -/
  invHom : TauCeti.MeasurePreservingIsometry N M
  /-- Left inverse identity. -/
  left_inv : ∀ x : X, invHom (toHom x) = x
  /-- Right inverse identity. -/
  right_inv : ∀ y : Y, toHom (invHom y) = y

namespace MetricMeasureIso

variable {M : TauCeti.MetricMeasureSpace X} {N : TauCeti.MetricMeasureSpace Y}

instance instFunLike : FunLike (MetricMeasureIso M N) X Y where
  coe e := e.toHom
  coe_injective := by
    rintro ⟨f, g, hfg, hgf⟩ ⟨f', g', hfg', hgf'⟩ h
    obtain rfl : f = f' := DFunLike.coe_injective h
    obtain rfl : g = g' := by
      ext y
      have h1 := hfg (g' y)
      rwa [hgf' y] at h1
    rfl

/-- Applying the forward morphism `e.toHom` agrees with coercing `e` to a function. -/
@[simp]
theorem coe_toHom (e : MetricMeasureIso M N) (x : X) : e.toHom x = e x := by
  rfl

/-- Pointwise extensionality for metric-measure isomorphisms. -/
@[ext]
theorem ext {e₁ e₂ : MetricMeasureIso M N} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The underlying isometry property of a metric-measure isomorphism. -/
theorem isometry (e : MetricMeasureIso M N) : Isometry e :=
  e.toHom.isometry

/-- The underlying measure-preserving property of a metric-measure isomorphism. -/
theorem measurePreserving (e : MetricMeasureIso M N) :
    MeasurePreserving e M.reference N.reference :=
  e.toHom.measurePreserving

/-- A metric-measure isomorphism is bijective. -/
theorem bijective (e : MetricMeasureIso M N) : Function.Bijective e :=
  Function.bijective_iff_has_inverse.2 ⟨e.invHom, e.left_inv, e.right_inv⟩

/-- Underlying equivalence of types. -/
def toEquiv (e : MetricMeasureIso M N) : X ≃ Y where
  toFun := e.toHom
  invFun := e.invHom
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Evaluation of `e.toEquiv` agrees with `e`. -/
@[simp]
theorem toEquiv_apply (e : MetricMeasureIso M N) (x : X) : e.toEquiv x = e x := by
  rfl

/-- Evaluation of `e.toEquiv.symm` agrees with `e.invHom`. -/
@[simp]
theorem toEquiv_symm_apply (e : MetricMeasureIso M N) (y : Y) :
    e.toEquiv.symm y = e.invHom y := by
  rfl

/-- Inverse metric-measure isomorphism. -/
def symm (e : MetricMeasureIso M N) : MetricMeasureIso N M where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- The forward morphism of `e.symm` is `e.invHom`. -/
@[simp]
theorem toHom_symm (e : MetricMeasureIso M N) : e.symm.toHom = e.invHom := by
  rfl

/-- The inverse morphism of `e.symm` is `e.toHom`. -/
@[simp]
theorem invHom_symm (e : MetricMeasureIso M N) : e.symm.invHom = e.toHom := by
  rfl

/-- Taking the inverse twice returns the original metric-measure isomorphism. -/
@[simp]
theorem symm_symm (e : MetricMeasureIso M N) : e.symm.symm = e := by
  rfl

/-- Left inverse cancellation for `e.symm` and `e`. -/
@[simp]
theorem symm_apply_apply (e : MetricMeasureIso M N) (x : X) : e.symm (e x) = x :=
  e.left_inv x

/-- Right inverse cancellation for `e` and `e.symm`. -/
@[simp]
theorem apply_symm_apply (e : MetricMeasureIso M N) (y : Y) : e (e.symm y) = y :=
  e.right_inv y

end MetricMeasureIso

end Basic

section Refl

variable {X : Type u}
  [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

namespace MetricMeasureIso

/-- Identity metric-measure isomorphism. -/
def refl (M : TauCeti.MetricMeasureSpace X) : MetricMeasureIso M M where
  toHom := TauCeti.MeasurePreservingIsometry.id M
  invHom := TauCeti.MeasurePreservingIsometry.id M
  left_inv x := by
    rw [TauCeti.MeasurePreservingIsometry.id_apply, TauCeti.MeasurePreservingIsometry.id_apply]
  right_inv x := by
    rw [TauCeti.MeasurePreservingIsometry.id_apply, TauCeti.MeasurePreservingIsometry.id_apply]

/-- The forward morphism of `refl M` is the identity morphism. -/
@[simp]
theorem toHom_refl (M : TauCeti.MetricMeasureSpace X) :
    (refl M).toHom = TauCeti.MeasurePreservingIsometry.id M := by
  rfl

/-- The inverse morphism of `refl M` is the identity morphism. -/
@[simp]
theorem invHom_refl (M : TauCeti.MetricMeasureSpace X) :
    (refl M).invHom = TauCeti.MeasurePreservingIsometry.id M := by
  rfl

/-- Applying `refl M` fixes every point. -/
@[simp]
theorem refl_apply (M : TauCeti.MetricMeasureSpace X) (x : X) : refl M x = x :=
  TauCeti.MeasurePreservingIsometry.id_apply M x

end MetricMeasureIso

end Refl

section Trans

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y]
  [MetricSpace Z] [MeasurableSpace Z] [CompleteSpace Z]
  [SecondCountableTopology Z] [BorelSpace Z]

namespace MetricMeasureIso

variable {M : TauCeti.MetricMeasureSpace X} {N : TauCeti.MetricMeasureSpace Y}
  {P : TauCeti.MetricMeasureSpace Z}

/-- Composition of metric-measure isomorphisms. -/
def trans (e₁ : MetricMeasureIso M N) (e₂ : MetricMeasureIso N P) : MetricMeasureIso M P where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  left_inv x := by
    rw [TauCeti.MeasurePreservingIsometry.comp_apply,
      TauCeti.MeasurePreservingIsometry.comp_apply, e₂.left_inv, e₁.left_inv]
  right_inv z := by
    rw [TauCeti.MeasurePreservingIsometry.comp_apply,
      TauCeti.MeasurePreservingIsometry.comp_apply, e₁.right_inv, e₂.right_inv]

/-- The forward morphism of `e₁.trans e₂` is `e₂.toHom.comp e₁.toHom`. -/
@[simp]
theorem toHom_trans (e₁ : MetricMeasureIso M N) (e₂ : MetricMeasureIso N P) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by
  rfl

/-- The inverse morphism of `e₁.trans e₂` is `e₁.invHom.comp e₂.invHom`. -/
@[simp]
theorem invHom_trans (e₁ : MetricMeasureIso M N) (e₂ : MetricMeasureIso N P) :
    (e₁.trans e₂).invHom = e₁.invHom.comp e₂.invHom := by
  rfl

/-- Applying `e₁.trans e₂` applies `e₁` followed by `e₂`. -/
@[simp]
theorem trans_apply (e₁ : MetricMeasureIso M N) (e₂ : MetricMeasureIso N P) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) :=
  TauCeti.MeasurePreservingIsometry.comp_apply _ _ x

end MetricMeasureIso

end Trans

section Prod

private theorem rpow_le_sum_rpow_half {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) := by
  have h1 : (a ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) = a := by
    rw [← Real.rpow_mul ha, mul_inv_cancel₀ two_ne_zero, Real.rpow_one]
  calc
    a = (a ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) := h1.symm
    _ ≤ (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg ha _)
        (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (inv_nonneg.2 zero_le_two)

variable {X : Type u} {Y : Type v}
  [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y]

/-- The `ℓ²`-product metric-measure space `WithLp 2 (X × Y)` equipped with the pushforward of
`M₁.reference.prod M₂.reference` along `WithLp.toLp 2`. -/
def prodMetricMeasure (M₁ : TauCeti.MetricMeasureSpace X)
    (M₂ : TauCeti.MetricMeasureSpace Y) :
    TauCeti.MetricMeasureSpace (WithLp 2 (X × Y)) where
  reference := (M₁.reference.prod M₂.reference).map (WithLp.toLp 2)
  finite_bounded s hs := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨z₀, _⟩
    · simp
    · obtain ⟨r, hr⟩ := hs.subset_closedBall z₀
      let box : Set (X × Y) := Metric.closedBall z₀.fst r ×ˢ Metric.closedBall z₀.snd r
      have hbox : MeasurableSet box :=
        Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
      have hsub : s ⊆ WithLp.toLp 2 '' box := fun z hz ↦ by
        refine ⟨WithLp.ofLp z, ?_, WithLp.toLp_ofLp 2 z⟩
        have hdz : dist z z₀ ≤ r := Metric.mem_closedBall.1 (hr hz)
        rw [WithLp.prod_dist_eq_add (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hdz
        simp only [ENNReal.toReal_ofNat, one_div] at hdz
        have hdz' := hdz
        rw [add_comm] at hdz'
        exact ⟨Metric.mem_closedBall.2
            ((rpow_le_sum_rpow_half dist_nonneg dist_nonneg).trans hdz),
          Metric.mem_closedBall.2
            ((rpow_le_sum_rpow_half dist_nonneg dist_nonneg).trans hdz')⟩
      have himg : MeasurableSet (WithLp.toLp 2 '' box) :=
        (MeasurableEquiv.toLp 2 (X × Y)).measurableSet_image.2 hbox
      calc
        ((M₁.reference.prod M₂.reference).map (WithLp.toLp 2)) s
            ≤ ((M₁.reference.prod M₂.reference).map (WithLp.toLp 2)) (WithLp.toLp 2 '' box) :=
              measure_mono hsub
        _ = M₁.reference (Metric.closedBall z₀.fst r) *
              M₂.reference (Metric.closedBall z₀.snd r) := by
              rw [Measure.map_apply (WithLp.measurable_toLp 2 (X × Y)) himg,
                Set.preimage_image_eq _ (WithLp.toLp_injective 2), Measure.prod_prod]
        _ < ∞ := ENNReal.mul_lt_top (M₁.finite_bounded _ Metric.isBounded_closedBall)
              (M₂.finite_bounded _ Metric.isBounded_closedBall)

/-- The reference measure of `prodMetricMeasure M₁ M₂` is the pushforward of
`M₁.reference.prod M₂.reference` along `WithLp.toLp 2`. -/
@[simp]
theorem prodMetricMeasure_reference (M₁ : TauCeti.MetricMeasureSpace X)
    (M₂ : TauCeti.MetricMeasureSpace Y) :
    (prodMetricMeasure M₁ M₂).reference =
      (M₁.reference.prod M₂.reference).map (WithLp.toLp 2) := by
  rfl

end Prod

section ProdIso

variable {X₁ : Type u} {X₂ : Type v} {Y₁ : Type u₁} {Y₂ : Type v₁}
  [MetricSpace X₁] [MeasurableSpace X₁] [CompleteSpace X₁]
  [SecondCountableTopology X₁] [BorelSpace X₁]
  [MetricSpace X₂] [MeasurableSpace X₂] [CompleteSpace X₂]
  [SecondCountableTopology X₂] [BorelSpace X₂]
  [MetricSpace Y₁] [MeasurableSpace Y₁] [CompleteSpace Y₁]
  [SecondCountableTopology Y₁] [BorelSpace Y₁]
  [MetricSpace Y₂] [MeasurableSpace Y₂] [CompleteSpace Y₂]
  [SecondCountableTopology Y₂] [BorelSpace Y₂]

private def prodHom
    {M₁ : TauCeti.MetricMeasureSpace X₁} {M₂ : TauCeti.MetricMeasureSpace X₂}
    {N₁ : TauCeti.MetricMeasureSpace Y₁} {N₂ : TauCeti.MetricMeasureSpace Y₂}
    (f₁ : TauCeti.MeasurePreservingIsometry M₁ N₁)
    (f₂ : TauCeti.MeasurePreservingIsometry M₂ N₂) :
    TauCeti.MeasurePreservingIsometry (prodMetricMeasure M₁ M₂) (prodMetricMeasure N₁ N₂) where
  toFun z := WithLp.toLp 2 (f₁ z.fst, f₂ z.snd)
  isometry z₁ z₂ := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    rw [WithLp.prod_edist_eq_add h2, WithLp.prod_edist_eq_add h2]
    dsimp only
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    congr 2
    · exact congrArg (· ^ (2 : ℝ≥0∞).toReal) (f₁.isometry.edist_eq z₁.fst z₂.fst)
    · exact congrArg (· ^ (2 : ℝ≥0∞).toReal) (f₂.isometry.edist_eq z₁.snd z₂.snd)
  measurePreserving := by
    have hmMap : Measurable (Prod.map (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂)) :=
      f₁.measurePreserving.measurable.prodMap f₂.measurePreserving.measurable
    have hm :
        Measurable (fun z : WithLp 2 (X₁ × X₂) ↦ WithLp.toLp 2 (f₁ z.fst, f₂ z.snd)) :=
      (WithLp.measurable_toLp 2 (Y₁ × Y₂)).comp
        (hmMap.comp (WithLp.measurable_ofLp 2 (X₁ × X₂)))
    refine ⟨hm, ?_⟩
    rw [prodMetricMeasure_reference, prodMetricMeasure_reference,
      Measure.map_map hm (WithLp.measurable_toLp 2 (X₁ × X₂))]
    have hcomp :
        (fun z : WithLp 2 (X₁ × X₂) ↦ WithLp.toLp 2 (f₁ z.fst, f₂ z.snd)) ∘
          WithLp.toLp 2 =
        WithLp.toLp 2 ∘ Prod.map (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂) := by
      ext p : 1
      simp [Function.comp_apply, Prod.map]
    have hprod :
        MeasurePreserving (Prod.map (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂))
          (M₁.reference.prod M₂.reference) (N₁.reference.prod N₂.reference) :=
      f₁.measurePreserving.prod f₂.measurePreserving
    rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 (Y₁ × Y₂)) hmMap, hprod.map_eq]

namespace MetricMeasureIso

/-- Functorial `ℓ²`-product of metric-measure isomorphisms: given `e₁ : M₁ ≅ N₁` and
`e₂ : M₂ ≅ N₂`, constructs `prodMetricMeasure M₁ M₂ ≅ prodMetricMeasure N₁ N₂`. -/
def prod {M₁ : TauCeti.MetricMeasureSpace X₁} {M₂ : TauCeti.MetricMeasureSpace X₂}
    {N₁ : TauCeti.MetricMeasureSpace Y₁} {N₂ : TauCeti.MetricMeasureSpace Y₂}
    (e₁ : MetricMeasureIso M₁ N₁) (e₂ : MetricMeasureIso M₂ N₂) :
    MetricMeasureIso (prodMetricMeasure M₁ M₂) (prodMetricMeasure N₁ N₂) where
  toHom := prodHom e₁.toHom e₂.toHom
  invHom := prodHom e₁.invHom e₂.invHom
  left_inv z := by
    change WithLp.toLp 2 (e₁.invHom (e₁.toHom z.fst), e₂.invHom (e₂.toHom z.snd)) = z
    rw [e₁.left_inv, e₂.left_inv]
    exact WithLp.toLp_ofLp 2 z
  right_inv w := by
    change WithLp.toLp 2 (e₁.toHom (e₁.invHom w.fst), e₂.toHom (e₂.invHom w.snd)) = w
    rw [e₁.right_inv, e₂.right_inv]
    exact WithLp.toLp_ofLp 2 w

/-- Pointwise action of `e₁.prod e₂` on `WithLp 2 (X₁ × X₂)`. -/
@[simp]
theorem prod_apply {M₁ : TauCeti.MetricMeasureSpace X₁} {M₂ : TauCeti.MetricMeasureSpace X₂}
    {N₁ : TauCeti.MetricMeasureSpace Y₁} {N₂ : TauCeti.MetricMeasureSpace Y₂}
    (e₁ : MetricMeasureIso M₁ N₁) (e₂ : MetricMeasureIso M₂ N₂)
    (z : WithLp 2 (X₁ × X₂)) :
    (e₁.prod e₂) z = WithLp.toLp 2 (e₁ z.fst, e₂ z.snd) := by
  rfl

end MetricMeasureIso

end ProdIso

section Witnesses

-- Non-vacuity witness on non-degenerate Euclidean metric-measure spaces `(ℝ, |·|, dx)` via
-- unit translation `x ↦ 1 + x` and its `ℓ²`-product.
private def realVolumeMMS : TauCeti.MetricMeasureSpace ℝ where
  reference := volume
  finite_bounded _ hs := hs.measure_lt_top

example :
    ∃ e : MetricMeasureIso (prodMetricMeasure realVolumeMMS realVolumeMMS)
      (prodMetricMeasure realVolumeMMS realVolumeMMS),
      e (WithLp.toLp 2 ((0 : ℝ), 2)) = WithLp.toLp 2 ((1 : ℝ), 2) := by
  let shift : MetricMeasureIso realVolumeMMS realVolumeMMS :=
    { toHom := ⟨fun x ↦ (1 : ℝ) + x, isometry_add_left 1, measurePreserving_add_left volume 1⟩
      invHom := ⟨fun x ↦ (-1 : ℝ) + x, isometry_add_left (-1),
        measurePreserving_add_left volume (-1)⟩
      left_inv := fun x ↦ neg_add_cancel_left (1 : ℝ) x
      right_inv := fun x ↦ add_neg_cancel_left (1 : ℝ) x }
  refine ⟨shift.prod (MetricMeasureIso.refl realVolumeMMS), ?_⟩
  have hshift : shift (0 : ℝ) = 1 := add_zero 1
  simp only [MetricMeasureIso.prod_apply, MetricMeasureIso.refl_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, hshift]

end Witnesses

end PaperLib.MeasureTheory.OptimalTransport

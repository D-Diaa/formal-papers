module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Affine Functions in Euclidean Space and Their Sobolev Embeddings

This module defines scalar affine functions `SobolevExtension.affineFun c b x = c + ⟪b, x⟫` on
`EuclideanSpace ℝ (Fin n)` and their canonical embeddings into `W^{1,2}(Ω)` and `W^{2,2}(Ω)` on
bounded open domains `Ω`.

## Main declarations

* `SobolevExtension.affineFun`: affine scalar function `x ↦ c + ⟪b, x⟫_ℝ`, with `affineFun_def`,
  `affineFun_zero_zero`, `affineFun_add`, `affineFun_smul`, and `affineFun_contDiff`.
* `SobolevExtension.affineToWkp1`: canonical embedding into `W^{1,2}(Ω)` on a bounded open set `Ω`,
  with `affineToWkp1_value_ae`, `affineToWkp1_gradient_ae`, `affineToWkp1_zero`,
  `affineToWkp1_add`, and `affineToWkp1_smul`.
* `SobolevExtension.affineToWkp`: canonical embedding into `W^{2,2}(Ω)` on a bounded open set `Ω`,
  with `affineToWkp_lowerOrder`, `affineToWkp_firstOrder`, `affineToWkp_iteratedGradient`,
  `affineToWkp_value_ae`, and `restrictL_affineToWkp`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff InnerProductSpace

namespace SobolevExtension

/-- The affine scalar function `x ↦ c + ⟪b, x⟫` on `EuclideanSpace ℝ (Fin n)`. -/
def affineFun {n : ℕ} (c : ℝ) (b x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c + ⟪b, x⟫_ℝ

/-- Definitional unfolding of `SobolevExtension.affineFun`. -/
theorem affineFun_def {n : ℕ} (c : ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    affineFun c b x = c + ⟪b, x⟫_ℝ := by
  rfl

@[simp, grind =]
theorem affineFun_zero_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    affineFun 0 0 x = 0 := by
  simp [affineFun_def]

/-- Addition of affine functions corresponds to adding their constant and linear parts. -/
theorem affineFun_add {n : ℕ} (c₁ c₂ : ℝ) (b₁ b₂ x : EuclideanSpace ℝ (Fin n)) :
    affineFun (c₁ + c₂) (b₁ + b₂) x = affineFun c₁ b₁ x + affineFun c₂ b₂ x := by
  simp only [affineFun_def, inner_add_left]
  ring

/-- Scalar multiplication of an affine function scales its constant and linear parts. -/
theorem affineFun_smul {n : ℕ} (r c : ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    affineFun (r * c) (r • b) x = r * affineFun c b x := by
  simp only [affineFun_def, real_inner_smul_left]
  ring

/-- Every affine function `affineFun c b` is smooth (`ContDiff ℝ ∞`). -/
theorem affineFun_contDiff {n : ℕ} (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (affineFun c b) := by
  have heq : affineFun c b = fun x ↦ c + innerSL ℝ b x := by
    ext x
    rw [affineFun_def, innerSL_apply_apply]
  rw [heq]
  exact ((contDiff_const.add (innerSL ℝ b).contDiff).of_le le_top)

private lemma memLp_affineFun {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    MemLp (affineFun c b) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (affineFun_contDiff c b).continuous.continuousOn
  exact MemLp.of_bound (affineFun_contDiff c b).continuous.aestronglyMeasurable M
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ hM x (subset_closure hx))

private lemma hasFDerivAt_affineFun {n : ℕ} (c : ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (affineFun c b) (innerSL ℝ b) x := by
  have heq : affineFun c b = fun y ↦ c + innerSL ℝ b y := by
    ext y
    rw [affineFun_def, innerSL_apply_apply]
  rw [heq]
  convert (hasFDerivAt_const c x).add (innerSL ℝ b).hasFDerivAt using 1
  ext y
  simp

private lemma hasWeakFDerivOn_affineFun {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
    HasWeakFDerivOn (volume : Measure _) Ω
      ((memLp_affineFun hΩ c b).toLp (affineFun c b))
      (fun x ↦ innerSL ℝ ((Lp.const 2 (volume.restrict (Ω : Set _)) b) x)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  have hcl : HasWeakFDerivOn (volume : Measure _) Ω (affineFun c b)
      (fderiv ℝ (affineFun c b)) :=
    hasWeakFDerivOn_of_differentiableOn
      (((affineFun_contDiff c b).continuous_fderiv (by simp)).continuousOn.locallyIntegrableOn
        Ω.isOpen.measurableSet)
      fun x _ ↦ (hasFDerivAt_affineFun c b x).differentiableAt
  refine (hcl.congr_ae (memLp_affineFun hΩ c b).coeFn_toLp.symm).congr_ae_deriv ?_
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) b]
    with x hx
  rw [hx, (hasFDerivAt_affineFun c b x).fderiv]
  rfl

/-- Canonical embedding of an affine function `x ↦ c + ⟪b, x⟫` into `W^{1,2}(Ω)` on a bounded
open domain `Ω`. -/
def affineToWkp1 {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 :=
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  W1p.mk ((memLp_affineFun hΩ c b).toLp (affineFun c b))
    (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) b)
    (hasWeakFDerivOn_affineFun hΩ c b)

/-- Almost everywhere on `Ω`, the value of `affineToWkp1 hΩ c b` is `affineFun c b`. -/
theorem affineToWkp1_value_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    (W1p.value (affineToWkp1 hΩ c b) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] affineFun c b := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  rw [affineToWkp1, W1p.value_mk]
  exact (memLp_affineFun hΩ c b).coeFn_toLp

/-- Almost everywhere on `Ω`, the weak gradient of `affineToWkp1 hΩ c b` is the constant `b`. -/
theorem affineToWkp1_gradient_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    (W1p.gradient (affineToWkp1 hΩ c b) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ b := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  rw [affineToWkp1, W1p.gradient_mk]
  exact Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) b

@[simp, grind =]
theorem affineToWkp1_zero {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    affineToWkp1 hΩ 0 0 = 0 := by
  refine W1p.ext_value (Lp.ext ?_)
  have hv0 : (W1p.value (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
    rw [← W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  filter_upwards [affineToWkp1_value_ae hΩ 0 0, hv0] with x h1 h2
  rw [h1, affineFun_zero_zero]
  exact h2.symm

/-- `affineToWkp1` preserves addition of constant and linear parts. -/
theorem affineToWkp1_add {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c₁ c₂ : ℝ) (b₁ b₂ : EuclideanSpace ℝ (Fin n)) :
    affineToWkp1 hΩ (c₁ + c₂) (b₁ + b₂) = affineToWkp1 hΩ c₁ b₁ + affineToWkp1 hΩ c₂ b₂ := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [affineToWkp1_value_ae hΩ (c₁ + c₂) (b₁ + b₂),
    W1p.value_add_ae (affineToWkp1 hΩ c₁ b₁) (affineToWkp1 hΩ c₂ b₂),
    affineToWkp1_value_ae hΩ c₁ b₁, affineToWkp1_value_ae hΩ c₂ b₂] with x hsum hadd h1 h2
  rw [hsum, hadd, Pi.add_apply, h1, h2, affineFun_add]

/-- `affineToWkp1` preserves scalar multiplication. -/
theorem affineToWkp1_smul {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (r c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    affineToWkp1 hΩ (r * c) (r • b) = r • affineToWkp1 hΩ c b := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [affineToWkp1_value_ae hΩ (r * c) (r • b),
    W1p.value_smul_ae r (affineToWkp1 hΩ c b),
    affineToWkp1_value_ae hΩ c b] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, affineFun_smul]

/-- Canonical embedding of an affine function `x ↦ c + ⟪b, x⟫` into `W^{2,2}(Ω)` on a bounded
open domain `Ω`. -/
def affineToWkp {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 2 :=
  Wkp.mk 0 (affineToWkp1 hΩ c b : Wkp volume Ω 2 1) 0 <| by
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
    rw [Wkp.iteratedGradient_zero (affineToWkp1 hΩ c b : Wkp volume Ω 2 1)]
    have hconst : HasWeakFDerivOn (volume : Measure _) Ω
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ b) 0 :=
      hasWeakFDerivOn_iff.2 fun _ ↦ hasWeakLineDerivOn_const b
    refine (hconst.congr_ae (affineToWkp1_gradient_ae hΩ c b).symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    rw [hx]

@[simp]
theorem affineToWkp_lowerOrder {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Wkp.lowerOrder 1 (affineToWkp hΩ c b) = affineToWkp1 hΩ c b :=
  Wkp.lowerOrder_mk 0 (affineToWkp1 hΩ c b : Wkp volume Ω 2 1) 0 _

/-- First-order projection of `affineToWkp hΩ c b` equals `affineToWkp1 hΩ c b`. -/
theorem affineToWkp_firstOrder {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Wkp.firstOrder 1 (affineToWkp hΩ c b) = affineToWkp1 hΩ c b := by
  rw [Wkp.firstOrder_one, affineToWkp_lowerOrder]

@[simp]
theorem affineToWkp_iteratedGradient {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Wkp.iteratedGradient 1 (affineToWkp hΩ c b) = 0 :=
  Wkp.iteratedGradient_mk 0 (affineToWkp1 hΩ c b : Wkp volume Ω 2 1) 0 _

/-- Almost everywhere on `Ω`, the value of `affineToWkp hΩ c b` is `affineFun c b`. -/
theorem affineToWkp_value_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    (Wkp.value 2 (affineToWkp hΩ c b) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] affineFun c b := by
  rw [Wkp.value_succ, affineToWkp_lowerOrder,
    Wkp.value_one (affineToWkp1 hΩ c b : Wkp volume Ω 2 1)]
  exact affineToWkp1_value_ae hΩ c b

/-- Restricting `affineToWkp` to an open subdomain recovers `affineToWkp` on that subdomain. -/
theorem restrictL_affineToWkp {n : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))}
    (h₁₂ : Ω₁ ≤ Ω₂) (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Wkp.restrictL h₁₂ 2 (affineToWkp hΩ₂ c b) =
      affineToWkp (hΩ₂.subset (SetLike.coe_subset_coe.mpr h₁₂)) c b := by
  refine Wkp.ext 2 (Lp.ext ?_)
  filter_upwards [Wkp.value_restrictL_ae h₁₂ 2 (affineToWkp hΩ₂ c b),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr h₁₂)
      (affineToWkp_value_ae hΩ₂ c b),
    affineToWkp_value_ae (hΩ₂.subset (SetLike.coe_subset_coe.mpr h₁₂)) c b] with x h1 h2 h3
  rw [h1, h2, h3]

end SobolevExtension

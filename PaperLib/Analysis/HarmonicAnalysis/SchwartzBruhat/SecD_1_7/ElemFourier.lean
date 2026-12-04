/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemDual
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Pontryagin Fourier Transform and Pointwise Inversion on Elementary Abelian Lie Models

This module constructs the Pontryagin Fourier transform `elemFourierTransform` and continuous
linear map
`elemFourierTransformCLM : ElemLieSchwartz n m r F →L[ℂ] ElemLieSchwartz n r m (ElemDualFinite F)`,
and the summability of torus Fourier slice norms (`summable_norm_fourier_torusCharSlice`).

## Main declarations

- `SchwartzBruhat.torusCharSlice`, `SchwartzBruhat.torusCharSlice_seminorm_decay`
- `SchwartzBruhat.elemFourierTransform`, `SchwartzBruhat.elemFourierTransformCLM`
- `SchwartzBruhat.summable_norm_fourier_torusCharSlice`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Complex
open scoped BigOperators ComplexConjugate ContDiff ENNReal NNReal Real RealInnerProductSpace
  FourierTransform SchwartzMap

namespace SchwartzBruhat

variable {n m r : ℕ} {F : Type*}
  [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]

/-! ### Helper lemmas on derivatives and torus Fourier slices -/

private lemma isQuotientMap_toTorus (d : ℕ) :
    Topology.IsQuotientMap (fun θ : EuclideanSpace ℝ (Fin d) ↦
      (fun i : Fin d ↦ (θ i : UnitAddCircle) : UnitAddTorus (Fin d))) :=
  (TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isQuotientMap

private lemma isOpenQuotientMap_toTorus_prod (d : ℕ) :
    Topology.IsQuotientMap (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      ((fun i : Fin d ↦ (p.1 i : UnitAddCircle) : UnitAddTorus (Fin d)), p.2)) := by
  have h1 : IsOpenMap (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      ((fun i : Fin d ↦ (p.1 i : UnitAddCircle) : UnitAddTorus (Fin d)), p.2)) := by
    have htorus : IsOpenMap (fun θ : EuclideanSpace ℝ (Fin d) ↦
        (fun i : Fin d ↦ (θ i : UnitAddCircle) : UnitAddTorus (Fin d))) :=
      (TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isOpenMap).comp
        (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isOpenMap
    exact htorus.prodMap IsOpenMap.id
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      ((fun i : Fin d ↦ (p.1 i : UnitAddCircle) : UnitAddTorus (Fin d)), p.2)) :=
    (isQuotientMap_toTorus d).continuous.prodMap continuous_id
  have hsurj : Function.Surjective (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      ((fun i : Fin d ↦ (p.1 i : UnitAddCircle) : UnitAddTorus (Fin d)), p.2)) := by
    rintro ⟨t, x⟩
    obtain ⟨θ, rfl⟩ := (isQuotientMap_toTorus d).surjective t
    exact ⟨(θ, x), rfl⟩
  exact h1.isQuotientMap hcont hsurj

private lemma norm_euclideanSpace_symm_le {d : ℕ} (v : Fin d → ℝ) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖ ≤ Real.sqrt d * ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖v i‖ ^ 2 ≤ (d : ℝ) * ‖v‖ ^ 2 := by
    calc ∑ i : Fin d, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, ‖v‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      _ = (d : ℝ) * ‖v‖ ^ 2 := by simp
  calc √(∑ i : Fin d, ‖((EuclideanSpace.equiv (Fin d) ℝ).symm v) i‖ ^ 2)
      = √(∑ i : Fin d, ‖v i‖ ^ 2) := rfl
    _ ≤ √((d : ℝ) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(d : ℝ) * √(‖v‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = √(d : ℝ) * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg v)]

private lemma norm_iteratedFDeriv_inl_comp_le {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E₁ × E₂ → G} (hf : ContDiff ℝ ∞ f) (p : ℕ) (x : E₁) (y : E₂) :
    ‖iteratedFDeriv ℝ p (fun x' : E₁ ↦ f (x', y)) x‖ ≤ ‖iteratedFDeriv ℝ p f (x, y)‖ := by
  let A : E₁ →L[ℝ] E₁ × E₂ := ContinuousLinearMap.inl ℝ E₁ E₂
  have h1 := A.norm_iteratedFDeriv_comp_right_le
    (hf.comp (contDiff_id.add contDiff_const) : ContDiff ℝ ∞ fun z : E₁ × E₂ ↦ f (z + (0, y)))
    x (i := p) (mod_cast le_top)
  simp only [Function.comp_def, iteratedFDeriv_comp_add_right, A, ContinuousLinearMap.inl_apply,
    Prod.mk_add_mk, add_zero, zero_add] at h1
  exact h1.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E₁ E₂)))

private lemma contDiff_torus_slice (ϕ : ElemLieSchwartz n m r F) (z : Fin r → ℤ) (a : F)
    (t : UnitAddTorus (Fin m)) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ ϕ (x, t, z, a)) := by
  choose θ hθ using fun i : Fin m ↦ QuotientAddGroup.mk_surjective (t i)
  let θE : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm θ
  have ht : (fun i : Fin m ↦ (θE i : UnitAddCircle)) = t := funext hθ
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ϕ (x, t, z, a)) =
      (ϕ.lift z a) ∘ fun x ↦ (x, θE) := by
    funext x; simp only [Function.comp_apply, ElemLieSchwartz.lift_apply, toContElem_def, ht]
  rw [heq]
  exact (ϕ.smooth_lift z a).comp (contDiff_id.prodMk contDiff_const)

private lemma continuous_iteratedFDeriv_torus_slice (ϕ : ElemLieSchwartz n m r F) (z : Fin r → ℤ)
    (a : F) (k : ℕ) :
    Continuous (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ ϕ (x, p.1, z, a)) p.2) := by
  let q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
      UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (fun i ↦ (p.1 i : UnitAddCircle), p.2)
  have hq : Topology.IsQuotientMap q := isOpenQuotientMap_toTorus_prod m
  rw [hq.continuous_iff]
  have heq : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ k (fun x ↦ ϕ (x, fun i ↦ (p.1 i : UnitAddCircle), z, a)) p.2) =
      fun p ↦ (iteratedFDeriv ℝ k (ϕ.lift z a) (p.2, p.1)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ _ _) := by
    funext ⟨θ, x⟩
    simpa [ElemLieSchwartz.lift_def, toContElem_def] using
      ((ϕ.smooth_lift z a).contDiffAt (x := (x, θ))).iteratedFDeriv_prod_left k (mod_cast le_top)
  change Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ k (fun x ↦ ϕ (x, fun i ↦ (p.1 i : UnitAddCircle), z, a)) p.2)
  rw [heq]
  have hcont_d : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ k (ϕ.lift z a) (p.2, p.1)) :=
    ((ϕ.smooth_lift z a).continuous_iteratedFDeriv (mod_cast le_top)).comp
      (continuous_snd.prodMk continuous_fst)
  exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp hcont_d

private lemma norm_iteratedFDeriv_torus_slice_le (ϕ : ElemLieSchwartz n m r F) (l p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (t : UnitAddTorus (Fin m)) (z : Fin r → ℤ) (a : F) :
    elemWeight x z ^ l * ‖iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖ ≤
      ϕ.cSeminorm l p := by
  choose θ hθ using fun i : Fin m ↦ QuotientAddGroup.mk_surjective (t i)
  let θE : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm θ
  have ht : (fun i : Fin m ↦ (θE i : UnitAddCircle)) = t := funext hθ
  have hcomp : (fun x' ↦ ϕ (x', t, z, a)) = fun x' ↦ ϕ.lift z a (x', θE) := by
    funext x'; simp only [ElemLieSchwartz.lift_apply, toContElem_def, ht]
  rw [hcomp]
  have hle : ‖iteratedFDeriv ℝ p (fun x' ↦ ϕ.lift z a (x', θE)) x‖ ≤
      ‖iteratedFDeriv ℝ p (ϕ.lift z a) (x, θE)‖ :=
    norm_iteratedFDeriv_inl_comp_le (ϕ.smooth_lift z a) p x θE
  calc elemWeight x z ^ l * ‖iteratedFDeriv ℝ p (fun x' ↦ ϕ.lift z a (x', θE)) x‖
      ≤ elemWeight x z ^ l * ‖iteratedFDeriv ℝ p (ϕ.lift z a) (x, θE)‖ :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg (elemWeight_nonneg x z) l)
    _ ≤ ϕ.cSeminorm l p := ϕ.le_seminorm l p x θE z a

private lemma norm_iteratedFDeriv_x_slice_iterated_le (ϕ : ElemLieSchwartz n m r F) (l p q : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : Fin m → ℝ) (z : Fin r → ℤ) (a : F) :
    elemWeight x z ^ l *
        ‖iteratedFDeriv ℝ q (fun θ' : Fin m → ℝ ↦
          iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', fun i ↦ (θ' i : UnitAddCircle), z, a)) x) θ‖ ≤
      (Real.sqrt m) ^ q * ϕ.cSeminorm l (p + q) := by
  let L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] ContPart n m := ContinuousLinearMap.inl ℝ _ _
  let L₂ : (Fin m → ℝ) →L[ℝ] ContPart n m :=
    (ContinuousLinearMap.inr ℝ _ _).comp
      (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap
  have hL₂norm : ‖L₂‖ ≤ Real.sqrt m := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg m) fun v ↦ ?_
    change ‖((0 : EuclideanSpace ℝ (Fin n)), (EuclideanSpace.equiv (Fin m) ℝ).symm v)‖ ≤
      Real.sqrt m * ‖v‖
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact norm_euclideanSpace_symm_le v
  let compL := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℂ)
    (fun _ : Fin p ↦ L₁)
  have hcompL : ‖compL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    refine (f.norm_compContinuousLinearMap_le (fun _ ↦ L₁)).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        (fun _ _ ↦ ContinuousLinearMap.norm_inl_le_one ℝ _ _))
  have hinner : (fun θ' : Fin m → ℝ ↦
      iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', fun i ↦ (θ' i : UnitAddCircle), z, a)) x) =
      compL ∘ (fun θ' : Fin m → ℝ ↦ iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + L₂ θ')) := by
    funext θ'
    have h1 := ((ϕ.smooth_lift z a).contDiffAt
      (x := (x, (EuclideanSpace.equiv (Fin m) ℝ).symm θ'))).iteratedFDeriv_prod_left
      p (mod_cast le_top)
    simpa [ElemLieSchwartz.lift_def, toContElem_def, compL, L₁, L₂] using h1
  rw [hinner]
  have hsm_d : ContDiff ℝ ∞ (fun w : ContPart n m ↦ iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + w)) :=
    ((ϕ.smooth_lift z a).iteratedFDeriv_right (mod_cast le_top)).comp
      (contDiff_const.add contDiff_id)
  have hsm_θ : ContDiff ℝ ∞ (fun θ' : Fin m → ℝ ↦ iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + L₂ θ')) :=
    hsm_d.comp L₂.contDiff
  rw [compL.iteratedFDeriv_comp_left (hsm_θ.contDiffAt.of_le (mod_cast le_top)) le_rfl]
  have h1 : ‖compL.compContinuousMultilinearMap
        (iteratedFDeriv ℝ q (fun θ' ↦ iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + L₂ θ')) θ)‖ ≤
      ‖compL‖ * ‖iteratedFDeriv ℝ q (fun θ' ↦ iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + L₂ θ')) θ‖ :=
    ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
  have h2 := L₂.norm_iteratedFDeriv_comp_right_le hsm_d θ (i := q) (mod_cast le_top)
  have h3 : ‖iteratedFDeriv ℝ q (fun w : ContPart n m ↦ iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + w))
        (L₂ θ)‖ = ‖iteratedFDeriv ℝ (p + q) (ϕ.lift z a) (L₁ x + L₂ θ)‖ := by
    simp only [iteratedFDeriv_comp_add_left]
    rw [TauCeti.norm_iteratedFDeriv_iteratedFDeriv, add_comm q p]
  have hpt : elemWeight x z ^ l * ‖iteratedFDeriv ℝ (p + q) (ϕ.lift z a) (L₁ x + L₂ θ)‖ ≤
      ElemLieSchwartz.cSeminorm l (p + q) ϕ := by
    have hL : L₁ x + L₂ θ = (x, (EuclideanSpace.equiv (Fin m) ℝ).symm θ) := by
      ext i <;> simp [L₁, L₂]
    rw [hL]
    exact ϕ.le_seminorm l (p + q) x _ z a
  have hw0 : 0 ≤ elemWeight x z ^ l := pow_nonneg (elemWeight_nonneg x z) l
  calc elemWeight x z ^ l * ‖compL.compContinuousMultilinearMap
        (iteratedFDeriv ℝ q (fun θ' ↦ iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + L₂ θ')) θ)‖
      ≤ elemWeight x z ^ l * (‖compL‖ *
          ‖iteratedFDeriv ℝ q (fun θ' ↦ iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + L₂ θ')) θ‖) :=
        mul_le_mul_of_nonneg_left h1 hw0
    _ ≤ elemWeight x z ^ l * (1 *
          (‖iteratedFDeriv ℝ q (fun w ↦ iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + w)) (L₂ θ)‖ *
            ‖L₂‖ ^ q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcompL h2 (norm_nonneg _) zero_le_one) hw0
    _ ≤ elemWeight x z ^ l * (‖iteratedFDeriv ℝ (p + q) (ϕ.lift z a) (L₁ x + L₂ θ)‖ *
          (Real.sqrt m) ^ q) := by
        rw [one_mul, h3]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hL₂norm q) (norm_nonneg _)) hw0
    _ = (Real.sqrt m) ^ q *
          (elemWeight x z ^ l * ‖iteratedFDeriv ℝ (p + q) (ϕ.lift z a) (L₁ x + L₂ θ)‖) := by ring
    _ ≤ (Real.sqrt m) ^ q * ElemLieSchwartz.cSeminorm l (p + q) ϕ :=
        mul_le_mul_of_nonneg_left hpt (pow_nonneg (Real.sqrt_nonneg _) q)

private lemma norm_iteratedFDeriv_torus_slice_mode_le (ϕ : ElemLieSchwartz n m r F) (l p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin m → ℤ) (z : Fin r → ℤ) (a : F) (K : ℕ) :
    elemWeight x z ^ l * (1 + ‖k‖) ^ K *
        ‖∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
          iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖ ≤
      2 ^ (K + 1) * (max 1 (Real.sqrt m)) ^ K *
        (((Finset.Iic (p + K)).sup (fun j ↦ ElemLieSchwartz.cSeminorm l j)) ϕ) := by
  let g : UnitAddTorus (Fin m) →
      ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℂ :=
    fun t ↦ iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x
  let L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] ContPart n m := ContinuousLinearMap.inl ℝ _ _
  let L₂ : (Fin m → ℝ) →L[ℝ] ContPart n m :=
    (ContinuousLinearMap.inr ℝ _ _).comp
      (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap
  let compL := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℂ)
    (fun _ : Fin p ↦ L₁)
  have hsm : ContDiff ℝ K (fun θ : Fin m → ℝ ↦ g (fun i ↦ (θ i : UnitAddCircle))) := by
    have heq : (fun θ : Fin m → ℝ ↦ g (fun i ↦ (θ i : UnitAddCircle))) =
        compL ∘ fun θ ↦ iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + L₂ θ) := by
      funext θ; dsimp [g]
      have h1 := ((ϕ.smooth_lift z a).contDiffAt
        (x := (x, (EuclideanSpace.equiv (Fin m) ℝ).symm θ))).iteratedFDeriv_prod_left
        p (mod_cast le_top)
      simpa [ElemLieSchwartz.lift_def, toContElem_def, compL, L₁, L₂] using h1
    rw [heq]
    have hcd_inf : ContDiff ℝ ∞ (fun θ : Fin m → ℝ ↦
        compL (iteratedFDeriv ℝ p (ϕ.lift z a) (L₁ x + L₂ θ))) :=
      compL.contDiff.comp (((ϕ.smooth_lift z a).iteratedFDeriv_right (mod_cast le_top)).comp
        (contDiff_const.add L₂.contDiff))
    exact hcd_inf.of_le (mod_cast le_top)
  have hw_nonneg : 0 ≤ elemWeight x z ^ l := pow_nonneg (elemWeight_nonneg x z) l
  have hw_pos : 0 < elemWeight x z ^ l := pow_pos (elemWeight_pos x z) l
  let S : ℝ := ((Finset.Iic (p + K)).sup (fun j ↦ ElemLieSchwartz.cSeminorm l j)) ϕ
  have hS0 : 0 ≤ S :=
    apply_nonneg ((Finset.Iic (p + K)).sup (fun j ↦ ElemLieSchwartz.cSeminorm l j)) ϕ
  let M : ℝ := (max 1 (Real.sqrt m)) ^ K * S / elemWeight x z ^ l
  have hM : ∀ (j : ℕ), j ≤ K → ∀ θ : Fin m → ℝ,
      ‖iteratedFDeriv ℝ j (fun θ' : Fin m → ℝ ↦ g (fun i ↦ (θ' i : UnitAddCircle))) θ‖ ≤ M := by
    intro j hj θ
    rw [le_div_iff₀ hw_pos, mul_comm]
    refine (norm_iteratedFDeriv_x_slice_iterated_le ϕ l p j x θ z a).trans ?_
    have hpow : (Real.sqrt m) ^ j ≤ (max 1 (Real.sqrt m)) ^ K :=
      (pow_le_pow_left₀ (Real.sqrt_nonneg m) (le_max_right _ _) j).trans
        (pow_le_pow_right₀ (le_max_left _ _) hj)
    have hsup : ElemLieSchwartz.cSeminorm l (p + j) ϕ ≤ S :=
      Seminorm.le_def.mp (Finset.le_sup (f := fun j' ↦ ElemLieSchwartz.cSeminorm l j')
        (Finset.mem_Iic.2 (by omega))) ϕ
    exact mul_le_mul hpow hsup (apply_nonneg _ _) (pow_nonneg (by positivity) K)
  have h0 : ‖UnitAddTorus.mFourierCoeff g k‖ ≤ M := by
    refine TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun t ↦ ?_) k
    choose θ hθ using fun i : Fin m ↦ QuotientAddGroup.mk_surjective (t i)
    have ht : (fun i : Fin m ↦ (θ i : UnitAddCircle)) = t := funext hθ
    rw [← ht]
    simpa [norm_iteratedFDeriv_zero] using hM 0 (Nat.zero_le K) θ
  have hk : ‖k‖ ^ K * ‖UnitAddTorus.mFourierCoeff g k‖ ≤ M := by
    refine le_trans ?_ (TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le hsm (hM K le_rfl) k)
    gcongr
    nlinarith [mul_nonneg (by linarith [Real.two_le_pi] : (0 : ℝ) ≤ 2 * π - 1) (norm_nonneg k)]
  have hpow : (1 + ‖k‖) ^ K ≤ 2 ^ K * (1 + ‖k‖ ^ K) := by
    calc (1 + ‖k‖) ^ K ≤ 2 ^ (K - 1) * (1 ^ K + ‖k‖ ^ K) := add_pow_le zero_le_one (norm_nonneg k) K
      _ ≤ 2 ^ K * (1 + ‖k‖ ^ K) := by
          rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le K 1]
  have hdec : (1 + ‖k‖) ^ K * ‖UnitAddTorus.mFourierCoeff g k‖ ≤ 2 ^ (K + 1) * M := by
    calc (1 + ‖k‖) ^ K * ‖UnitAddTorus.mFourierCoeff g k‖
        ≤ 2 ^ K * (1 + ‖k‖ ^ K) * ‖UnitAddTorus.mFourierCoeff g k‖ := by gcongr
      _ = 2 ^ K * (‖UnitAddTorus.mFourierCoeff g k‖ +
            ‖k‖ ^ K * ‖UnitAddTorus.mFourierCoeff g k‖) := by ring
      _ ≤ 2 ^ K * (M + M) := by gcongr
      _ = 2 ^ (K + 1) * M := by ring
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hdec
  calc elemWeight x z ^ l * (1 + ‖k‖) ^ K *
        ‖∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • g t‖
      = elemWeight x z ^ l * ((1 + ‖k‖) ^ K *
          ‖∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • g t‖) := by ring
    _ ≤ elemWeight x z ^ l * (2 ^ (K + 1) * M) :=
        mul_le_mul_of_nonneg_left hdec hw_nonneg
    _ = 2 ^ (K + 1) * (max 1 (Real.sqrt m)) ^ K * S := by
        dsimp [M]; field_simp [hw_pos.ne']

/-! ### Torus Fourier coefficient slices in `𝓢(ℝ^n, ℂ)` -/

private lemma continuousOn_torusMode_jets (ϕ : ElemLieSchwartz n m r F) (k : Fin m → ℤ)
    (z : Fin r → ℤ) (a : F) (j : ℕ) :
    ContinuousOn (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ j (fun x ↦ UnitAddTorus.mFourier (-k) p.1 • ϕ (x, p.1, z, a)) p.2)
      (univ ×ˢ univ) := by
  rw [univ_prod_univ, continuousOn_univ]
  have hsm : (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ j (fun x ↦ UnitAddTorus.mFourier (-k) p.1 • ϕ (x, p.1, z, a)) p.2) =
      fun p ↦ UnitAddTorus.mFourier (-k) p.1 •
        iteratedFDeriv ℝ j (fun x ↦ ϕ (x, p.1, z, a)) p.2 :=
    funext fun ⟨t, _⟩ ↦ iteratedFDeriv_const_smul_apply
      (a := UnitAddTorus.mFourier (-k) t) (f := fun x' ↦ ϕ (x', t, z, a))
      ((contDiff_torus_slice ϕ z a t).contDiffAt.of_le (mod_cast le_top))
  rw [hsm]
  exact ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).smul
    (continuous_iteratedFDeriv_torus_slice ϕ z a j)

lemma torusModeIntegral_smooth (ϕ : ElemLieSchwartz n m r F) (k : Fin m → ℤ)
    (z : Fin r → ℤ) (a : F) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a)) := by
  rw [← contDiffOn_univ]
  exact TauCeti.contDiffOn_integral_of_continuous_jets (μ := volume) isOpen_univ
    (fun t ↦ ((contDiff_torus_slice ϕ z a t).const_smul _).contDiffOn)
    (continuousOn_torusMode_jets ϕ k z a)

lemma torusModeIntegral_iteratedFDeriv (ϕ : ElemLieSchwartz n m r F) (k : Fin m → ℤ)
    (z : Fin r → ℤ) (a : F) (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ p (fun x' : EuclideanSpace ℝ (Fin n) ↦
        ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a)) x =
      ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
        iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x := by
  rw [TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := volume) isOpen_univ
    (fun t ↦ ((contDiff_torus_slice ϕ z a t).const_smul _).contDiffOn)
    (continuousOn_torusMode_jets ϕ k z a) p (Set.mem_univ x)]
  refine integral_congr_ae (.of_forall fun t ↦ iteratedFDeriv_const_smul_apply
    (a := UnitAddTorus.mFourier (-k) t) (f := fun x' ↦ ϕ (x', t, z, a))
    ((contDiff_torus_slice ϕ z a t).contDiffAt.of_le (mod_cast le_top)))

/-- Weighted slice by finite character: `x ↦ ∑ a, (mFourier (-k) t * (χ̂ a)⁻¹) * ϕ (x, t, z, a)`. -/
def torusCharSlice (ϕ : ElemLieSchwartz n m r F) (k : Fin m → ℤ) (z : Fin r → ℤ)
    (chiHat : ElemDualFinite F) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) where
  toFun x := ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
    ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a)
  smooth' := ContDiff.sum fun a _ ↦
    (torusModeIntegral_smooth ϕ k z a).const_smul (star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ))
  decay' l p := by
    refine ⟨Fintype.card F * ElemLieSchwartz.cSeminorm l p ϕ, fun x ↦ ?_⟩
    have hsum : iteratedFDeriv ℝ p (fun x' : EuclideanSpace ℝ (Fin n) ↦
        ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
          ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a)) x =
        ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
          iteratedFDeriv ℝ p (fun x' : EuclideanSpace ℝ (Fin n) ↦
            ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a)) x := by
      rw [iteratedFDeriv_fun_sum_apply fun a _ ↦
        (((torusModeIntegral_smooth ϕ k z a).const_smul _).contDiffAt).of_le (mod_cast le_top)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact iteratedFDeriv_const_smul_apply
        (a := star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ))
        (f := fun x' : EuclideanSpace ℝ (Fin n) ↦
          ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a))
        ((torusModeIntegral_smooth ϕ k z a).contDiffAt.of_le (mod_cast le_top))
    rw [hsum]
    have hle_sum : ‖∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
        iteratedFDeriv ℝ p (fun x' : EuclideanSpace ℝ (Fin n) ↦
          ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a)) x‖ ≤
        ∑ a : F, ‖iteratedFDeriv ℝ p (fun x' : EuclideanSpace ℝ (Fin n) ↦
          ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a)) x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [norm_smul, norm_star, Circle.norm_coe, one_mul]
    have hterm : ∀ a : F, ‖x‖ ^ l * ‖iteratedFDeriv ℝ p (fun x' : EuclideanSpace ℝ (Fin n) ↦
        ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a)) x‖ ≤
        ElemLieSchwartz.cSeminorm l p ϕ := fun a ↦ by
      rw [torusModeIntegral_iteratedFDeriv]
      have hbd : ‖∫ t : UnitAddTorus (Fin m),
            UnitAddTorus.mFourier (-k) t • iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖ ≤
          ElemLieSchwartz.cSeminorm l p ϕ / elemWeight x z ^ l := by
        refine (norm_integral_le_of_norm_le_const
          (C := ElemLieSchwartz.cSeminorm l p ϕ / elemWeight x z ^ l)
          (.of_forall fun t ↦ ?_)).trans_eq (by simp [MeasureTheory.probReal_univ])
        rw [norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul,
          le_div_iff₀ (pow_pos (elemWeight_pos x z) l), mul_comm]
        exact norm_iteratedFDeriv_torus_slice_le ϕ l p x t z a
      have hx_le : ‖x‖ ^ l ≤ elemWeight x z ^ l := by
        refine pow_le_pow_left₀ (norm_nonneg x) ?_ l
        have hsum0 : 0 ≤ ∑ i : Fin r, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        rw [elemWeight_def]; linarith
      calc ‖x‖ ^ l * ‖∫ t : UnitAddTorus (Fin m),
              UnitAddTorus.mFourier (-k) t • iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖
          ≤ elemWeight x z ^ l * (ElemLieSchwartz.cSeminorm l p ϕ / elemWeight x z ^ l) :=
            mul_le_mul hx_le hbd (norm_nonneg _) (pow_nonneg (elemWeight_nonneg x z) l)
        _ = ElemLieSchwartz.cSeminorm l p ϕ := by
            have hwne : elemWeight x z ^ l ≠ 0 := (pow_pos (elemWeight_pos x z) l).ne'
            field_simp [hwne]
    calc ‖x‖ ^ l * ‖∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
          iteratedFDeriv ℝ p (fun x' : EuclideanSpace ℝ (Fin n) ↦
            ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a)) x‖
        ≤ ‖x‖ ^ l * ∑ a : F, ‖iteratedFDeriv ℝ p (fun x' : EuclideanSpace ℝ (Fin n) ↦
            ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a)) x‖ :=
          mul_le_mul_of_nonneg_left hle_sum (pow_nonneg (norm_nonneg x) l)
      _ = ∑ a : F, ‖x‖ ^ l * ‖iteratedFDeriv ℝ p (fun x' : EuclideanSpace ℝ (Fin n) ↦
            ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a)) x‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _a : F, ElemLieSchwartz.cSeminorm l p ϕ := Finset.sum_le_sum fun a _ ↦ hterm a
      _ = Fintype.card F * ElemLieSchwartz.cSeminorm l p ϕ := by simp

@[simp]
theorem torusCharSlice_apply (ϕ : ElemLieSchwartz n m r F) (k : Fin m → ℤ) (z : Fin r → ℤ)
    (chiHat : ElemDualFinite F) (x : EuclideanSpace ℝ (Fin n)) :
    torusCharSlice ϕ k z chiHat x =
      ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
        ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a) := rfl

theorem torusCharSlice_seminorm_decay (ϕ : ElemLieSchwartz n m r F)
    (l₁ l₂ K p : ℕ) (k : Fin m → ℤ) (z : Fin r → ℤ) (chiHat : ElemDualFinite F) :
    elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * (1 + ‖k‖) ^ K *
        SchwartzMap.seminorm ℂ l₁ p (torusCharSlice ϕ k z chiHat) ≤
      Fintype.card F * 2 ^ (K + 1) * (max 1 (Real.sqrt m)) ^ K *
        (((Finset.Iic (p + K)).sup (fun j ↦ ElemLieSchwartz.cSeminorm (l₁ + l₂) j)) ϕ) := by
  have hne0 : (0 : ℝ) < elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * (1 + ‖k‖) ^ K :=
    mul_pos (pow_pos (elemWeight_pos _ z) l₂) (pow_pos (by linarith [norm_nonneg k]) K)
  have hS0 : 0 ≤ ((Finset.Iic (p + K)).sup (fun j ↦ ElemLieSchwartz.cSeminorm (l₁ + l₂) j)) ϕ :=
    apply_nonneg ((Finset.Iic (p + K)).sup (fun j ↦ ElemLieSchwartz.cSeminorm (l₁ + l₂) j)) ϕ
  rw [mul_comm, ← le_div_iff₀ hne0]
  refine (torusCharSlice ϕ k z chiHat).seminorm_le_bound ℂ l₁ p (by positivity) fun x ↦ ?_
  rw [le_div_iff₀ hne0]
  have hsum : iteratedFDeriv ℝ p (torusCharSlice ϕ k z chiHat : EuclideanSpace ℝ (Fin n) → ℂ) x =
      ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
        ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
          iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x := by
    change iteratedFDeriv ℝ p (fun x' : EuclideanSpace ℝ (Fin n) ↦
        ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
          ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x', t, z, a)) x = _
    rw [iteratedFDeriv_fun_sum_apply fun a _ ↦
      (((torusModeIntegral_smooth ϕ k z a).const_smul _).contDiffAt).of_le (mod_cast le_top)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [iteratedFDeriv_const_smul_apply'
      ((torusModeIntegral_smooth ϕ k z a).contDiffAt.of_le (mod_cast le_top)),
      torusModeIntegral_iteratedFDeriv]
  rw [hsum]
  have hw_le : elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * ‖x‖ ^ l₁ ≤
      elemWeight x z ^ (l₁ + l₂) := by
    have h1 : elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ≤ elemWeight x z := by
      rw [elemWeight_def, elemWeight_def]; simp only [norm_zero, add_zero]
      linarith [norm_nonneg x]
    have h2 : ‖x‖ ≤ elemWeight x z := by
      have hsum0 : 0 ≤ ∑ i : Fin r, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [elemWeight_def]; linarith
    calc elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * ‖x‖ ^ l₁
        ≤ elemWeight x z ^ l₂ * elemWeight x z ^ l₁ :=
          mul_le_mul (pow_le_pow_left₀ (elemWeight_nonneg _ _) h1 l₂)
            (pow_le_pow_left₀ (norm_nonneg _) h2 l₁) (pow_nonneg (norm_nonneg _) l₁)
            (pow_nonneg (elemWeight_nonneg _ _) l₂)
      _ = elemWeight x z ^ (l₁ + l₂) := by rw [← pow_add, add_comm]
  have hle_sum : ‖∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
      ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
        iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖ ≤
      ∑ a : F, ‖∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
        iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [norm_smul, norm_star, Circle.norm_coe, one_mul]
  have hterm : ∀ a : F, elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * (1 + ‖k‖) ^ K *
      (‖x‖ ^ l₁ * ‖∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
        iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖) ≤
      2 ^ (K + 1) * (max 1 (Real.sqrt m)) ^ K *
        (((Finset.Iic (p + K)).sup (fun j ↦ ElemLieSchwartz.cSeminorm (l₁ + l₂) j)) ϕ) := fun a ↦ by
    calc elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * (1 + ‖k‖) ^ K *
          (‖x‖ ^ l₁ * ‖∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
            iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖)
        = (elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * ‖x‖ ^ l₁) * (1 + ‖k‖) ^ K *
            ‖∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
              iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖ := by ring
      _ ≤ elemWeight x z ^ (l₁ + l₂) * (1 + ‖k‖) ^ K *
            ‖∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
              iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖ := by
          gcongr
      _ ≤ 2 ^ (K + 1) * (max 1 (Real.sqrt m)) ^ K *
            (((Finset.Iic (p + K)).sup (fun j ↦ ElemLieSchwartz.cSeminorm (l₁ + l₂) j)) ϕ) :=
          norm_iteratedFDeriv_torus_slice_mode_le ϕ (l₁ + l₂) p x k z a K
  calc ‖x‖ ^ l₁ * ‖∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
          ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
            iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖ *
        (elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * (1 + ‖k‖) ^ K)
      = elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * (1 + ‖k‖) ^ K *
          (‖x‖ ^ l₁ * ‖∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
            ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
              iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖) := by ring
    _ ≤ elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * (1 + ‖k‖) ^ K *
          (‖x‖ ^ l₁ * ∑ a : F, ‖∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
            iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖) := by
        gcongr
    _ = ∑ a : F, elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ l₂ * (1 + ‖k‖) ^ K *
          (‖x‖ ^ l₁ * ‖∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t •
            iteratedFDeriv ℝ p (fun x' ↦ ϕ (x', t, z, a)) x‖) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ _a : F, (2 ^ (K + 1) * (max 1 (Real.sqrt m)) ^ K *
          (((Finset.Iic (p + K)).sup (fun j ↦ ElemLieSchwartz.cSeminorm (l₁ + l₂) j)) ϕ)) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = Fintype.card F * 2 ^ (K + 1) * (max 1 (Real.sqrt m)) ^ K *
          (((Finset.Iic (p + K)).sup (fun j ↦ ElemLieSchwartz.cSeminorm (l₁ + l₂) j)) ϕ) := by
        simp [mul_assoc]

/-! ### Fourier transform definition and series decomposition -/

/-- The additive Pontryagin Fourier transform of `ϕ : ElemLieSchwartz n m r F`, evaluated on
`ElemLieModel n r m (ElemDualFinite F)`. -/
def elemFourierTransform [MeasurableSpace F]
    (ϕ : ElemLieSchwartz n m r F) (w : ElemLieModel n r m (ElemDualFinite F)) : ℂ :=
  ∫ g, ϕ g * star (elemDualChar w (Multiplicative.ofAdd g) : ℂ) ∂elemHaarMeasure n m r F

private lemma elemFourierTransform_integrable [MeasurableSpace F] [BorelSpace F]
    (ϕ : ElemLieSchwartz n m r F) (w : ElemLieModel n r m (ElemDualFinite F)) :
    Integrable (fun g ↦ ϕ g * star (elemDualChar w (Multiplicative.ofAdd g) : ℂ))
      (elemHaarMeasure n m r F) := by
  have hcont : Continuous (fun g : ElemLieModel n m r F ↦
      star (elemDualChar w (Multiplicative.ofAdd g) : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp
      ((elemDualChar w).continuous.comp continuous_ofAdd))
  have hmul := (ϕ.integrable).bdd_mul (c := 1) hcont.aestronglyMeasurable
    (.of_forall fun g ↦ by simp [Circle.norm_coe])
  simpa only [mul_comm] using hmul

private lemma elemSchwartz_torus_slice_integrable (ϕ : ElemLieSchwartz n m r F) (k : Fin m → ℤ)
    (z : Fin r → ℤ) (a : F) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) ↦
      UnitAddTorus.mFourier (-k) p.2 * ϕ (p.1, p.2, z, a))
      (volume.prod (volume : Measure (UnitAddTorus (Fin m)))) := by
  have hRn : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (-(n + 1 : ℝ))) volume :=
    integrable_one_add_norm (r := (n + 1 : ℝ)) (by simp)
  have hTm : Integrable (fun _ : UnitAddTorus (Fin m) ↦ (1 : ℝ)) volume := integrable_const 1
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) ↦
      (1 + ‖p.1‖) ^ (-(n + 1 : ℝ)) * (1 : ℝ)) (volume.prod volume) := hRn.mul_prod hTm
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) ↦
      UnitAddTorus.mFourier (-k) p.2 * ϕ (p.1, p.2, z, a)) :=
    ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_snd).mul
      (ϕ.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  refine (hprod.const_mul (ElemLieSchwartz.cSeminorm (n + 1) 0 ϕ)).mono'
    hcont.aestronglyMeasurable (.of_forall fun ⟨x, t⟩ ↦ ?_)
  have hle := ϕ.norm_apply_le_seminorm (n + 1) (x, t, z, a)
  have hsum0 : 0 ≤ ∑ i : Fin r, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx_le : 1 + ‖x‖ ≤ elemWeight x z := by rw [elemWeight_def]; linarith
  have hpow : (1 + ‖x‖) ^ (n + 1) ≤ elemWeight x z ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith [norm_nonneg x]) hx_le _
  have hpos : 0 < (1 + ‖x‖) ^ (n + 1) := pow_pos (by linarith [norm_nonneg x]) _
  have hrpow : (1 + ‖x‖) ^ (-(n + 1 : ℝ)) = ((1 + ‖x‖) ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg (by linarith [norm_nonneg x]), ← Real.rpow_natCast]; norm_cast
  rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, mul_one, hrpow,
    ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hle

lemma elemFourierTransform_eq_tsum [MeasurableSpace F] [BorelSpace F]
    (ϕ : ElemLieSchwartz n m r F) (w : ElemLieModel n r m (ElemDualFinite F)) :
    elemFourierTransform ϕ w =
      ∑' z : Fin r → ℤ, UnitAddTorus.mFourier (-z) w.2.1 *
        (𝓕 (torusCharSlice ϕ w.2.2.1 z w.2.2.2) w.1) := by
  rcases w with ⟨ξ, s, k, chiHat⟩
  dsimp only [elemFourierTransform]
  have hf_int := elemFourierTransform_integrable ϕ (ξ, s, k, chiHat)
  rw [ElemLieSchwartz.integral_elemHaarMeasure hf_int]
  have hRn : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (-(n + 1 : ℝ))) volume :=
    integrable_one_add_norm (r := (n + 1 : ℝ)) (by simp)
  let I0 := ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ (-(n + 1 : ℝ))
  have hI0 : 0 ≤ I0 := integral_nonneg fun x ↦ by positivity
  let S₀ : ℝ :=
    (((Finset.Iic (0 : ℕ)).sup (fun j ↦ ElemLieSchwartz.cSeminorm (n + 1 + (r + 1)) j)) ϕ)
  let S₂ : ℝ := (((Finset.Iic (0 : ℕ)).sup (fun j ↦ ElemLieSchwartz.cSeminorm (0 + (r + 1)) j)) ϕ)
  let C : ℝ := Fintype.card F * 2 ^ 1 * (max 1 (Real.sqrt m)) ^ 0 * (S₀ + S₂)
  have hS₀ : 0 ≤ S₀ := apply_nonneg _ _
  have hS₂ : 0 ≤ S₂ := apply_nonneg _ _
  have hC0 : 0 ≤ C := by positivity
  have hslice_bd : ∀ (z : Fin r → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      ‖(Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s *
        torusCharSlice ϕ k z chiHat x‖ ≤
        (2 ^ (n + 1) * C / elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1)) *
          (1 + ‖x‖) ^ (-(n + 1 : ℝ)) := by
    intro z x
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, UnitAddTorus.norm_mFourier_apply, one_mul]
    have hw_pos : 0 < elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) :=
      pow_pos (elemWeight_pos _ z) (r + 1)
    have hsem_n := torusCharSlice_seminorm_decay ϕ (n + 1) (r + 1) 0 0 k z chiHat
    have hsem_0 := torusCharSlice_seminorm_decay ϕ 0 (r + 1) 0 0 k z chiHat
    simp only [pow_zero, mul_one, zero_add] at hsem_n hsem_0
    have h_op : (1 + ‖x‖) ^ (n + 1) * ‖torusCharSlice ϕ k z chiHat x‖ ≤
        2 ^ (n + 1) * (SchwartzMap.seminorm ℂ 0 0 (torusCharSlice ϕ k z chiHat) +
          SchwartzMap.seminorm ℂ (n + 1) 0 (torusCharSlice ϕ k z chiHat)) := by
      have h0 := (torusCharSlice ϕ k z chiHat).norm_le_seminorm ℂ x
      have hn := (torusCharSlice ϕ k z chiHat).le_seminorm ℂ (n + 1) 0 x
      rw [norm_iteratedFDeriv_zero] at hn
      have hpow : (1 + ‖x‖) ^ (n + 1) ≤ 2 ^ (n + 1) * (1 + ‖x‖ ^ (n + 1)) := by
        calc (1 + ‖x‖) ^ (n + 1) ≤ 2 ^ ((n + 1) - 1) * (1 ^ (n + 1) + ‖x‖ ^ (n + 1)) :=
              add_pow_le zero_le_one (norm_nonneg x) (n + 1)
          _ ≤ 2 ^ (n + 1) * (1 + ‖x‖ ^ (n + 1)) := by
              rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le _ 1]
      calc (1 + ‖x‖) ^ (n + 1) * ‖torusCharSlice ϕ k z chiHat x‖
          ≤ 2 ^ (n + 1) * (1 + ‖x‖ ^ (n + 1)) * ‖torusCharSlice ϕ k z chiHat x‖ := by gcongr
        _ = 2 ^ (n + 1) * (‖torusCharSlice ϕ k z chiHat x‖ +
              ‖x‖ ^ (n + 1) * ‖torusCharSlice ϕ k z chiHat x‖) := by ring
        _ ≤ 2 ^ (n + 1) * (SchwartzMap.seminorm ℂ 0 0 (torusCharSlice ϕ k z chiHat) +
              SchwartzMap.seminorm ℂ (n + 1) 0 (torusCharSlice ϕ k z chiHat)) := by gcongr
    have hmul : elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
        ((1 + ‖x‖) ^ (n + 1) * ‖torusCharSlice ϕ k z chiHat x‖) ≤ 2 ^ (n + 1) * C := by
      calc elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
            ((1 + ‖x‖) ^ (n + 1) * ‖torusCharSlice ϕ k z chiHat x‖)
          ≤ elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
              (2 ^ (n + 1) * (SchwartzMap.seminorm ℂ 0 0 (torusCharSlice ϕ k z chiHat) +
                SchwartzMap.seminorm ℂ (n + 1) 0 (torusCharSlice ϕ k z chiHat))) := by
              exact mul_le_mul_of_nonneg_left h_op hw_pos.le
        _ = 2 ^ (n + 1) * (elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
              SchwartzMap.seminorm ℂ 0 0 (torusCharSlice ϕ k z chiHat) +
              elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
              SchwartzMap.seminorm ℂ (n + 1) 0 (torusCharSlice ϕ k z chiHat)) := by ring
        _ ≤ 2 ^ (n + 1) * (Fintype.card F * 2 ^ 1 * (max 1 (Real.sqrt m)) ^ 0 * S₂ +
              Fintype.card F * 2 ^ 1 * (max 1 (Real.sqrt m)) ^ 0 * S₀) := by
            gcongr 2 ^ (n + 1) * (?a + ?b)
            · simpa [S₂] using hsem_0
            · simpa [S₀] using hsem_n
        _ = 2 ^ (n + 1) * C := by dsimp [C]; ring
    have hpos : 0 < (1 + ‖x‖) ^ (n + 1) := pow_pos (by linarith [norm_nonneg x]) _
    have hrpow : (1 + ‖x‖) ^ (-(n + 1 : ℝ)) = ((1 + ‖x‖) ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg (by linarith [norm_nonneg x]), ← Real.rpow_natCast]; norm_cast
    rw [hrpow, ← div_eq_mul_inv, div_div, mul_comm (elemWeight 0 z ^ (r + 1)) ((1 + ‖x‖) ^ (n + 1)),
      le_div_iff₀ (mul_pos hpos hw_pos)]
    calc ‖torusCharSlice ϕ k z chiHat x‖ * ((1 + ‖x‖) ^ (n + 1) * elemWeight 0 z ^ (r + 1))
        = elemWeight 0 z ^ (r + 1) * ((1 + ‖x‖) ^ (n + 1) * ‖torusCharSlice ϕ k z chiHat x‖) := by
          ring
      _ ≤ 2 ^ (n + 1) * C := hmul
  have hL1_z : Summable fun z : Fin r → ℤ ↦
      ∫ x : EuclideanSpace ℝ (Fin n),
        ‖(Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s *
          torusCharSlice ϕ k z chiHat x‖ := by
    refine Summable.of_nonneg_of_le (fun z ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
      ((summable_inv_one_add_sum_abs_pow (Nat.lt_succ_self r)).mul_left (2 ^ (n + 1) * C * I0))
    calc ∫ x : EuclideanSpace ℝ (Fin n),
          ‖(Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s *
            torusCharSlice ϕ k z chiHat x‖
        ≤ ∫ x : EuclideanSpace ℝ (Fin n),
            (2 ^ (n + 1) * C / elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1)) *
              (1 + ‖x‖) ^ (-(n + 1 : ℝ)) := by
          refine integral_mono ?_ (hRn.const_mul _) (hslice_bd z)
          have hint : Integrable (fun x ↦
              (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s *
                torusCharSlice ϕ k z chiHat x) volume := by
            have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
                (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s :=
              (continuous_subtype_val.comp
                (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)).mul
                continuous_const
            exact (torusCharSlice ϕ k z chiHat).integrable.bdd_mul hcont.aestronglyMeasurable
              (.of_forall fun x ↦ by
                rw [norm_mul, Circle.norm_coe, UnitAddTorus.norm_mFourier_apply, one_mul])
          exact hint.norm
      _ = (2 ^ (n + 1) * C * I0) * ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1))⁻¹ := by
          rw [integral_const_mul]
          have helem : elemWeight (0 : EuclideanSpace ℝ (Fin n)) z =
              1 + ∑ i : Fin r, |(z i : ℝ)| := by rw [elemWeight_def]; simp
          rw [helem, div_eq_mul_inv]
          ring
  have hterm_eq : ∀ z : Fin r → ℤ,
      UnitAddTorus.mFourier (-z) s * 𝓕 (torusCharSlice ϕ k z chiHat) ξ =
        ∫ x : EuclideanSpace ℝ (Fin n),
          (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s *
            torusCharSlice ϕ k z chiHat x := fun z ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Circle.smul_def]
    ring
  have h_sum_int :
      ∑' z : Fin r → ℤ, UnitAddTorus.mFourier (-z) s * 𝓕 (torusCharSlice ϕ k z chiHat) ξ =
        ∫ x : EuclideanSpace ℝ (Fin n),
          ∑' z : Fin r → ℤ, (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s *
            torusCharSlice ϕ k z chiHat x := by
    simp_rw [hterm_eq]
    refine integral_tsum_of_summable_integral_norm (fun z ↦ ?_) hL1_z
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s :=
      (continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)).mul
        continuous_const
    exact (torusCharSlice ϕ k z chiHat).integrable.bdd_mul hcont.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [norm_mul, Circle.norm_coe, UnitAddTorus.norm_mFourier_apply, one_mul])
  rw [h_sum_int]
  refine integral_congr_ae ?_
  filter_upwards [hf_int.prod_right_ae] with x hx
  have htorus_int : ∀ z : Fin r → ℤ,
      Integrable (fun t : UnitAddTorus (Fin m) ↦
        ∑ a : F, ϕ (x, t, z, a) *
          star (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z, a)) : ℂ))
        volume := fun z ↦ by
    have hterm : ∀ a : F, Continuous (fun t : UnitAddTorus (Fin m) ↦
        ϕ (x, t, z, a) *
          star (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z, a)) : ℂ)) :=
      fun a ↦ (ϕ.continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))).mul
        (continuous_star.comp (continuous_subtype_val.comp ((elemDualChar _).continuous.comp
          (continuous_ofAdd.comp (continuous_const.prodMk
            (continuous_id.prodMk continuous_const))))))
    have hc : Continuous (fun t : UnitAddTorus (Fin m) ↦
        ∑ a : F, ϕ (x, t, z, a) *
          star (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z, a)) : ℂ)) := by
      have : ∀ a : F, Continuous (fun t ↦ ϕ (x, t, z, a) *
          star (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z, a)) : ℂ)) := hterm
      fun_prop
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum_z_torus : Summable fun z : Fin r → ℤ ↦
      ∫ t : UnitAddTorus (Fin m),
        ‖∑ a : F, ϕ (x, t, z, a) *
          star (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z, a)) : ℂ)‖ := by
    have hnorm_bd : ∀ (z : Fin r → ℤ) (t : UnitAddTorus (Fin m)),
        ‖∑ a : F, ϕ (x, t, z, a) *
          star (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z, a)) : ℂ)‖ ≤
          Fintype.card F * ElemLieSchwartz.cSeminorm (r + 1) 0 ϕ *
            ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1))⁻¹ := by
      intro z t
      refine (norm_sum_le _ _).trans ?_
      calc ∑ a : F, ‖ϕ (x, t, z, a) *
            star (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z, a)) : ℂ)‖
          = ∑ a : F, ‖ϕ (x, t, z, a)‖ := Finset.sum_congr rfl fun a _ ↦ by
              rw [norm_mul, norm_star, Circle.norm_coe, mul_one]
        _ ≤ ∑ _a : F, ElemLieSchwartz.cSeminorm (r + 1) 0 ϕ *
              ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1))⁻¹ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have hle := ϕ.norm_apply_le_seminorm (r + 1) (x, t, z, a)
            have hz1 : 1 + ∑ i : Fin r, |(z i : ℝ)| ≤ elemWeight x z := by
              rw [elemWeight_def]; linarith [norm_nonneg x]
            have hsum_nn : 0 ≤ ∑ i : Fin r, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            have hpow : (1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1) ≤ elemWeight x z ^ (r + 1) :=
              pow_le_pow_left₀ (by linarith) hz1 _
            have hpos : 0 < (1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1) :=
              pow_pos (by linarith) _
            rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
            exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hle
        _ = _ := by simp [mul_assoc]
    refine Summable.of_nonneg_of_le (fun z ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
      ((summable_inv_one_add_sum_abs_pow (Nat.lt_succ_self r)).mul_left
        (Fintype.card F * ElemLieSchwartz.cSeminorm (r + 1) 0 ϕ))
    refine (integral_mono (htorus_int z).norm (integrable_const _) (hnorm_bd z)).trans_eq ?_
    simp [MeasureTheory.probReal_univ]
  have heq : ∀ (z : Fin r → ℤ) (t : UnitAddTorus (Fin m)),
      (∑ a : F, ϕ (x, t, z, a) *
        star (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z, a)) : ℂ)) =
      (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s *
        ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
          (UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a)) := by
    intro z t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [elemDualChar_star_coe_apply]
    simp only [smul_eq_mul]
    ring
  have h_torus_comm :
      ∫ t : UnitAddTorus (Fin m), ∑' z : Fin r → ℤ,
        (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s *
          ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
            (UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a)) =
      ∑' z : Fin r → ℤ, (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s *
        torusCharSlice ϕ k z chiHat x := by
    rw [← integral_tsum_of_summable_integral_norm]
    · refine tsum_congr fun z ↦ ?_
      rw [integral_const_mul]
      congr 1
      change ∫ t : UnitAddTorus (Fin m),
          ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
            (UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a)) =
        ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
          ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a)
      have hterm_int : ∀ a : F, Integrable (fun t : UnitAddTorus (Fin m) ↦
          star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
            (UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a))) volume := fun a ↦
        ((continuous_const (y := star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ))).smul
          ((UnitAddTorus.mFourier (-k)).continuous.smul (ϕ.continuous.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hfin_int : ∀ S : Finset F,
          Integrable (fun t : UnitAddTorus (Fin m) ↦ ∑ a ∈ S,
            star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
              (UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a))) volume ∧
          ∫ t : UnitAddTorus (Fin m), ∑ a ∈ S,
            star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
              (UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a)) =
          ∑ a ∈ S, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
            ∫ t : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a S ha ih =>
          simp only [Finset.sum_cons]
          refine ⟨(hterm_int a).add ih.1, ?_⟩
          rw [integral_add (hterm_int a) ih.1, ih.2, integral_smul]
      exact (hfin_int Finset.univ).2
    · intro z
      have hterm : ∀ a : F, Continuous (fun t : UnitAddTorus (Fin m) ↦
          star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
            (UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a))) := fun a ↦
        (continuous_const (y := star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ))).smul
          ((UnitAddTorus.mFourier (-k)).continuous.smul (ϕ.continuous.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
      have hc : Continuous (fun t : UnitAddTorus (Fin m) ↦
          (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * UnitAddTorus.mFourier (-z) s *
            ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
              (UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a))) := by
        have : Continuous (fun t : UnitAddTorus (Fin m) ↦
            ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) •
              (UnitAddTorus.mFourier (-k) t • ϕ (x, t, z, a))) := by
          have := hterm
          fun_prop
        exact continuous_const.mul this
      exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    · refine hsum_z_torus.congr fun z ↦ ?_
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp_rw [← heq z t]
  rw [← h_torus_comm]
  refine integral_congr_ae (.of_forall fun t ↦ tsum_congr fun z ↦ ?_)
  exact heq z t

private lemma elemWeight_pow_le_mul_norm_pow (l : ℕ)
    (q : EuclideanSpace ℝ (Fin n)) (k : Fin m → ℤ) :
    elemWeight q k ^ l ≤
      (max 1 (m : ℝ)) ^ l * 2 ^ l * (1 + ‖q‖ ^ l) * (1 + ‖k‖) ^ l := by
  have hsum_k : ∑ i : Fin m, |(k i : ℝ)| ≤ (m : ℝ) * ‖k‖ := by
    calc ∑ i : Fin m, |(k i : ℝ)|
        ≤ ∑ _i : Fin m, ‖k‖ := Finset.sum_le_sum fun i _ ↦ by
            simpa [Int.norm_eq_abs] using norm_le_pi_norm k i
      _ = (m : ℝ) * ‖k‖ := by simp
  have h1 : elemWeight q k ≤ max 1 (m : ℝ) * (1 + ‖q‖) * (1 + ‖k‖) := by
    rw [elemWeight_def]
    have hm1 : (1 : ℝ) ≤ max 1 (m : ℝ) := le_max_left _ _
    have hmm : (m : ℝ) ≤ max 1 (m : ℝ) := le_max_right _ _
    have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
    have hk0 : 0 ≤ ‖k‖ := norm_nonneg k
    have hprod : 1 + ‖q‖ + (m : ℝ) * ‖k‖ ≤ max 1 (m : ℝ) * (1 + ‖q‖) * (1 + ‖k‖) := by
      nlinarith [mul_nonneg hq0 hk0]
    linarith
  have hpow_q : (1 + ‖q‖) ^ l ≤ 2 ^ l * (1 + ‖q‖ ^ l) := by
    calc (1 + ‖q‖) ^ l ≤ 2 ^ (l - 1) * (1 ^ l + ‖q‖ ^ l) :=
          add_pow_le zero_le_one (norm_nonneg q) l
      _ ≤ 2 ^ l * (1 + ‖q‖ ^ l) := by
          rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le l 1]
  calc elemWeight q k ^ l
      ≤ (max 1 (m : ℝ) * (1 + ‖q‖) * (1 + ‖k‖)) ^ l :=
        pow_le_pow_left₀ (elemWeight_nonneg q k) h1 l
    _ = (max 1 (m : ℝ)) ^ l * (1 + ‖q‖) ^ l * (1 + ‖k‖) ^ l := by
        rw [mul_pow, mul_pow]
    _ ≤ (max 1 (m : ℝ)) ^ l * (2 ^ l * (1 + ‖q‖ ^ l)) * (1 + ‖k‖) ^ l := by gcongr
    _ = (max 1 (m : ℝ)) ^ l * 2 ^ l * (1 + ‖q‖ ^ l) * (1 + ‖k‖) ^ l := by ring

private noncomputable def torusFourierBoundConst (n m l p cardF : ℕ) : ℝ :=
  let p_f := Measure.integrablePower (volume : Measure (EuclideanSpace ℝ (Fin n)))
  let Ip := ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ (-(p_f : ℝ))
  2 ^ p * (max 1 (2 * π)) ^ p * (max 1 (m : ℝ)) ^ l * 2 ^ l * 2 *
    (max 1 (2 * π)) ^ p * (2 * p + 2) ^ l *
    ((Finset.range (p + 1) ×ˢ Finset.range (l + 1)).card : ℝ) *
    2 ^ p_f * Ip * 2 * cardF * 2 ^ (l + 1) * (max 1 (Real.sqrt m)) ^ l

private lemma torusFourierBoundConst_nonneg (n m l p cardF : ℕ) :
    0 ≤ torusFourierBoundConst n m l p cardF := by
  dsimp [torusFourierBoundConst]
  have hIp : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n),
      (1 + ‖x‖) ^ (-(Measure.integrablePower (volume : Measure (EuclideanSpace ℝ (Fin n))) : ℝ)) :=
    integral_nonneg fun _ ↦ by positivity
  positivity

private lemma norm_iteratedFDeriv_torusFourierTerm_le (ϕ : ElemLieSchwartz n m r F)
    (k : Fin m → ℤ) (z : Fin r → ℤ) (chiHat : ElemDualFinite F)
    (l p : ℕ) (q : ContPart n r) :
    elemWeight q.1 k ^ l *
        ‖iteratedFDeriv ℝ p (fun q' : ContPart n r ↦
          UnitAddTorus.mFourier (-z) (fun i ↦ (q'.2 i : UnitAddCircle)) *
            (𝓕 (torusCharSlice ϕ k z chiHat) q'.1)) q‖ ≤
      ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1))⁻¹ *
        (torusFourierBoundConst n m l p (Fintype.card F) *
          (((Finset.Iic (p + Measure.integrablePower (volume : Measure (EuclideanSpace ℝ (Fin n))) +
            (p + r + 1), l + l)).sup (elemSchwartzSeminorm n m r F)) ϕ)) := by
  let p_f := Measure.integrablePower (volume : Measure (EuclideanSpace ℝ (Fin n)))
  let Ip := ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ (-(p_f : ℝ))
  let S_sup : Finset (ℕ × ℕ) := Finset.Iic (p + p_f + (p + r + 1), l + l)
  let Sϕ : ℝ := (S_sup.sup (elemSchwartzSeminorm n m r F)) ϕ
  have hSϕ : 0 ≤ Sϕ := apply_nonneg _ _
  have hIp : 0 ≤ Ip := integral_nonneg fun _ ↦ by positivity
  have hw0z : 0 ≤ elemWeight (0 : EuclideanSpace ℝ (Fin n)) z := elemWeight_nonneg _ z
  have hwqk : 0 ≤ elemWeight q.1 k := elemWeight_nonneg q.1 k
  let f₁ : ContPart n r → ℂ := fun q' ↦
    UnitAddTorus.mFourier (-z) (fun i ↦ (q'.2 i : UnitAddCircle))
  let f₂ : ContPart n r → ℂ := fun q' ↦ 𝓕 (torusCharSlice ϕ k z chiHat) q'.1
  let L₁ : ContPart n r →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _
  let L₂ : ContPart n r →L[ℝ] (Fin r → ℝ) :=
    (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ _ _)
  have hL₁ : ‖L₁‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa [L₁] using norm_fst_le v
  have hL₂ : ‖L₂‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    have hnorm : ‖(EuclideanSpace.equiv (Fin r) ℝ) v.2‖ ≤ ‖v.2‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact fun i ↦ PiLp.norm_apply_le v.2 i
    exact hnorm.trans (norm_snd_le v)
  have hf₁_cd : ContDiff ℝ ∞ f₁ :=
    (TauCeti.UnitAddTorus.contDiff_mFourier_coe (-z)).comp L₂.contDiff
  have hf₂_cd : ContDiff ℝ ∞ f₂ :=
    (Real.contDiff_fourier fun n' _ ↦
      (torusCharSlice ϕ k z chiHat).integrable_pow_mul volume n').comp L₁.contDiff
  have hleib := norm_iteratedFDeriv_mul_le hf₁_cd hf₂_cd q (n := p) (by simp)
  have hf₁_bd : ∀ i : ℕ, ‖iteratedFDeriv ℝ i f₁ q‖ ≤
      (2 * π * ∑ j : Fin r, |(z j : ℝ)|) ^ i := fun i ↦ by
    have := L₂.norm_iteratedFDeriv_comp_right_le
      (TauCeti.UnitAddTorus.contDiff_mFourier_coe (-z)) q (i := i) (mod_cast le_top)
    refine this.trans ?_
    have hm := TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le (-z) i (L₂ q)
    simp only [Pi.neg_apply, Int.cast_neg, abs_neg] at hm
    exact (mul_le_mul_of_nonneg_right hm (pow_nonneg (norm_nonneg _) i)).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hL₂))
  have hw_z : elemWeight (0 : EuclideanSpace ℝ (Fin n)) z =
      1 + ∑ i : Fin r, |(z i : ℝ)| := by rw [elemWeight_def]; simp
  let g := torusCharSlice ϕ k z chiHat
  have hnorm_sum : ∀ (a b : ℕ), a ≤ p + p_f → b ≤ l →
      elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
        SchwartzMap.seminorm ℂ a b g ≤
        Fintype.card F * 2 ^ (l + 1) * (max 1 (Real.sqrt m)) ^ l * Sϕ := fun a b ha hb ↦ by
    refine (torusCharSlice_seminorm_decay ϕ a (p + r + 1) l b k z chiHat).trans ?_
    gcongr
    have hsup_le :
        (Finset.Iic (b + l)).sup (fun j' ↦ ElemLieSchwartz.cSeminorm (a + (p + r + 1)) j') ≤
        S_sup.sup (elemSchwartzSeminorm n m r F) := by
      refine Finset.sup_le fun j' hj' ↦ ?_
      have hj'_le : j' ≤ b + l := Finset.mem_Iic.1 hj'
      have hmem : (a + (p + r + 1), j') ∈ S_sup := Finset.mem_Iic.2 ⟨by omega, by omega⟩
      exact Finset.le_sup (f := elemSchwartzSeminorm n m r F) hmem
    exact hsup_le ϕ
  have hFourier_bd : ∀ (j d : ℕ), j ≤ p → d ≤ l →
      elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
        (‖q.1‖ ^ d * ‖iteratedFDeriv ℝ j f₂ q‖) ≤
      (max 1 (2 * π)) ^ p * (2 * p + 2) ^ l *
        ((Finset.range (p + 1) ×ˢ Finset.range (l + 1)).card : ℝ) *
        2 ^ p_f * Ip * 2 *
        (Fintype.card F * 2 ^ (l + 1) * (max 1 (Real.sqrt m)) ^ l * Sϕ) := by
    intro j d hj hd
    have hcomp : ‖iteratedFDeriv ℝ j f₂ q‖ ≤
        ‖iteratedFDeriv ℝ j (𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ)) q.1‖ := by
      have hcd : ContDiff ℝ ∞ (𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ)) :=
        Real.contDiff_fourier fun n' _ ↦ g.integrable_pow_mul volume n'
      exact (L₁.norm_iteratedFDeriv_comp_right_le hcd q (i := j) (mod_cast le_top)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL₁))
    have hF_bd := Real.pow_mul_norm_iteratedFDeriv_fourier_le (g.smooth ⊤)
      (fun a b _ _ ↦ g.integrable_pow_mul_iteratedFDeriv volume a b)
      (k := j) (n := d) le_top le_top q.1
    have hsum_int : elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
        ∑ q' ∈ Finset.range (j + 1) ×ˢ Finset.range (d + 1),
          ∫ v, ‖v‖ ^ q'.1 * ‖iteratedFDeriv ℝ q'.2 (g : EuclideanSpace ℝ (Fin n) → ℂ) v‖ ≤
        ((Finset.range (p + 1) ×ˢ Finset.range (l + 1)).card : ℝ) * 2 ^ p_f * Ip * 2 *
          (Fintype.card F * 2 ^ (l + 1) * (max 1 (Real.sqrt m)) ^ l * Sϕ) := by
      rw [Finset.mul_sum]
      have hcard : ((Finset.range (j + 1) ×ˢ Finset.range (d + 1)).card : ℝ) ≤
          ((Finset.range (p + 1) ×ˢ Finset.range (l + 1)).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card (Finset.product_subset_product
          (Finset.range_mono (Nat.succ_le_succ hj)) (Finset.range_mono (Nat.succ_le_succ hd))))
      let C_int : ℝ := Fintype.card F * 2 ^ (l + 1) * (max 1 (Real.sqrt m)) ^ l * Sϕ
      have hterm : ∀ q' ∈ Finset.range (j + 1) ×ˢ Finset.range (d + 1),
          elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
            ∫ v, ‖v‖ ^ q'.1 * ‖iteratedFDeriv ℝ q'.2 (g : EuclideanSpace ℝ (Fin n) → ℂ) v‖ ≤
            2 ^ p_f * Ip * 2 * C_int := by
        intro q' hq'
        have hq1 : q'.1 ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hq').1)
        have hq2 : q'.2 ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hq').2)
        have h1 : elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
            ∫ v, ‖v‖ ^ q'.1 * ‖iteratedFDeriv ℝ q'.2 (g : EuclideanSpace ℝ (Fin n) → ℂ) v‖ ≤
            2 ^ p_f * Ip * (elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) *
              (1 + ‖k‖) ^ l * SchwartzMap.seminorm ℂ 0 q'.2 g +
              elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) *
              (1 + ‖k‖) ^ l * SchwartzMap.seminorm ℂ (q'.1 + p_f) q'.2 g) :=
          (mul_le_mul_of_nonneg_left (g.integral_pow_mul_iteratedFDeriv_le ℂ volume q'.1 q'.2)
            (by positivity)).trans_eq (by ring)
        have h2 := hnorm_sum 0 q'.2 (by omega) (by omega)
        have h3 := hnorm_sum (q'.1 + p_f) q'.2 (by omega) (by omega)
        calc elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
              ∫ v, ‖v‖ ^ q'.1 * ‖iteratedFDeriv ℝ q'.2 (g : EuclideanSpace ℝ (Fin n) → ℂ) v‖
            ≤ 2 ^ p_f * Ip * (C_int + C_int) := h1.trans (by gcongr)
          _ = 2 ^ p_f * Ip * 2 * C_int := by ring
      calc ∑ q' ∈ Finset.range (j + 1) ×ˢ Finset.range (d + 1),
              elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
                ∫ v, ‖v‖ ^ q'.1 * ‖iteratedFDeriv ℝ q'.2 (g : EuclideanSpace ℝ (Fin n) → ℂ) v‖
          ≤ ∑ _q' ∈ Finset.range (j + 1) ×ˢ Finset.range (d + 1), (2 ^ p_f * Ip * 2 * C_int) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.range (j + 1) ×ˢ Finset.range (d + 1)).card : ℝ) *
              (2 ^ p_f * Ip * 2 * C_int) := by simp
        _ ≤ ((Finset.range (p + 1) ×ˢ Finset.range (l + 1)).card : ℝ) *
              (2 ^ p_f * Ip * 2 * C_int) := by gcongr
        _ = _ := by dsimp [C_int]; ring
    have h2pi : (2 * π) ^ j ≤ (max 1 (2 * π)) ^ p :=
      (pow_le_pow_left₀ (by positivity) (le_max_right 1 (2 * π)) j).trans
        (pow_le_pow_right₀ (le_max_left 1 (2 * π)) hj)
    have h2j' : ((2 : ℝ) * j + 2) ^ d ≤ ((2 : ℝ) * p + 2) ^ l := by
      have h2j : ((2 * j + 2 : ℕ) : ℝ) ^ d ≤ ((2 * p + 2 : ℕ) : ℝ) ^ l :=
        (pow_le_pow_left₀ (by positivity) (by norm_cast; omega) d).trans
          (pow_le_pow_right₀ (by norm_cast; omega) hd)
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h2j
    calc elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
            (‖q.1‖ ^ d * ‖iteratedFDeriv ℝ j f₂ q‖)
        ≤ elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
            (‖q.1‖ ^ d * ‖iteratedFDeriv ℝ j (𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ)) q.1‖) := by
          gcongr
      _ ≤ elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
            ((2 * π) ^ j * (2 * j + 2) ^ d *
              ∑ q' ∈ Finset.range (j + 1) ×ˢ Finset.range (d + 1),
                ∫ v, ‖v‖ ^ q'.1 *
                  ‖iteratedFDeriv ℝ q'.2 (g : EuclideanSpace ℝ (Fin n) → ℂ) v‖) :=
          mul_le_mul_of_nonneg_left hF_bd (by positivity)
      _ = (2 * π) ^ j * (2 * j + 2) ^ d *
            (elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
              ∑ q' ∈ Finset.range (j + 1) ×ˢ Finset.range (d + 1),
                ∫ v, ‖v‖ ^ q'.1 *
                  ‖iteratedFDeriv ℝ q'.2 (g : EuclideanSpace ℝ (Fin n) → ℂ) v‖) := by ring
      _ ≤ (max 1 (2 * π)) ^ p * (2 * p + 2) ^ l *
            (((Finset.range (p + 1) ×ˢ Finset.range (l + 1)).card : ℝ) * 2 ^ p_f * Ip * 2 *
              (Fintype.card F * 2 ^ (l + 1) * (max 1 (Real.sqrt m)) ^ l * Sϕ)) := by gcongr
      _ = _ := by ring
  let B₀ : ℝ := (max 1 (2 * π)) ^ p * (2 * p + 2) ^ l *
      ((Finset.range (p + 1) ×ˢ Finset.range (l + 1)).card : ℝ) *
      2 ^ p_f * Ip * 2 * (Fintype.card F * 2 ^ (l + 1) * (max 1 (Real.sqrt m)) ^ l * Sϕ)
  let B : ℝ := (max 1 (m : ℝ)) ^ l * 2 ^ l * 2 * B₀
  have hf₂_bd : ∀ (j : ℕ), j ≤ p →
      elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) *
        (elemWeight q.1 k ^ l * ‖iteratedFDeriv ℝ j f₂ q‖) ≤ B := by
    intro j hj
    have h0 : elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
        ‖iteratedFDeriv ℝ j f₂ q‖ ≤ B₀ := by
      simpa only [pow_zero, one_mul, B₀] using hFourier_bd j 0 hj (Nat.zero_le l)
    have hl : elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
        (‖q.1‖ ^ l * ‖iteratedFDeriv ℝ j f₂ q‖) ≤ B₀ := hFourier_bd j l hj le_rfl
    have hw_mul := elemWeight_pow_le_mul_norm_pow l q.1 k
    calc elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) *
            (elemWeight q.1 k ^ l * ‖iteratedFDeriv ℝ j f₂ q‖)
        ≤ elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) *
            (((max 1 (m : ℝ)) ^ l * 2 ^ l * (1 + ‖q.1‖ ^ l) * (1 + ‖k‖) ^ l) *
              ‖iteratedFDeriv ℝ j f₂ q‖) := by gcongr
      _ = (max 1 (m : ℝ)) ^ l * 2 ^ l *
            (elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
              ‖iteratedFDeriv ℝ j f₂ q‖ +
            elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) * (1 + ‖k‖) ^ l *
              (‖q.1‖ ^ l * ‖iteratedFDeriv ℝ j f₂ q‖)) := by ring
      _ ≤ (max 1 (m : ℝ)) ^ l * 2 ^ l * (B₀ + B₀) := by gcongr
      _ = B := by dsimp [B]; ring
  have h_leib_term : ∀ i ∈ Finset.range (p + 1),
      elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
        (elemWeight q.1 k ^ l *
          ((p.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ q‖ * ‖iteratedFDeriv ℝ (p - i) f₂ q‖)) ≤
      (p.choose i : ℝ) * (max 1 (2 * π)) ^ p * B := by
    intro i hi
    have hip : i ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hsum0 : 0 ≤ ∑ j : Fin r, |(z j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hf1_le : ‖iteratedFDeriv ℝ i f₁ q‖ ≤
        (max 1 (2 * π)) ^ p * elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ p := by
      refine (hf₁_bd i).trans ?_
      rw [mul_pow, hw_z]
      exact mul_le_mul
        ((pow_le_pow_left₀ (by positivity) (le_max_right _ _) i).trans
          (pow_le_pow_right₀ (le_max_left _ _) hip))
        ((pow_le_pow_left₀ hsum0 (by linarith) i).trans
          (pow_le_pow_right₀ (by linarith) hip)) (by positivity) (by positivity)
    have hpow_split : elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
        elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ p =
        elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) := by
      rw [← pow_add]; congr 1; omega
    calc _ ≤ elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
            (elemWeight q.1 k ^ l *
              ((p.choose i : ℝ) *
                ((max 1 (2 * π)) ^ p * elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ p) *
                ‖iteratedFDeriv ℝ (p - i) f₂ q‖)) := by gcongr
      _ = (p.choose i : ℝ) * (max 1 (2 * π)) ^ p *
            ((elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
              elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ p) *
              (elemWeight q.1 k ^ l * ‖iteratedFDeriv ℝ (p - i) f₂ q‖)) := by ring
      _ = (p.choose i : ℝ) * (max 1 (2 * π)) ^ p *
            (elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (p + r + 1) *
              (elemWeight q.1 k ^ l * ‖iteratedFDeriv ℝ (p - i) f₂ q‖)) := by rw [hpow_split]
      _ ≤ (p.choose i : ℝ) * (max 1 (2 * π)) ^ p * B := by
          gcongr; exact hf₂_bd (p - i) (Nat.sub_le p i)
  have hsum_choose : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) = (2 : ℝ) ^ p := by
    exact_mod_cast Nat.sum_range_choose p
  have hw_r_pos : 0 < (1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1) := by
    have hsum0 : 0 ≤ ∑ i : Fin r, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact pow_pos (by linarith) _
  rw [← div_eq_inv_mul, le_div_iff₀' hw_r_pos]
  calc (1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1) *
          (elemWeight q.1 k ^ l * ‖iteratedFDeriv ℝ p (fun q' ↦ f₁ q' * f₂ q') q‖)
      ≤ elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
          (elemWeight q.1 k ^ l *
            ∑ i ∈ Finset.range (p + 1),
              (p.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ q‖ *
                ‖iteratedFDeriv ℝ (p - i) f₂ q‖) := by rw [hw_z]; gcongr
    _ = ∑ i ∈ Finset.range (p + 1),
          elemWeight (0 : EuclideanSpace ℝ (Fin n)) z ^ (r + 1) *
            (elemWeight q.1 k ^ l *
              ((p.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ q‖ *
                ‖iteratedFDeriv ℝ (p - i) f₂ q‖)) := by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * (max 1 (2 * π)) ^ p * B :=
        Finset.sum_le_sum h_leib_term
    _ = (∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ)) * (max 1 (2 * π)) ^ p * B := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = 2 ^ p * (max 1 (2 * π)) ^ p * B := by rw [hsum_choose]
    _ = _ := by dsimp [B, B₀, Sϕ, S_sup, Ip, p_f, torusFourierBoundConst]; ring

/-! ### Continuous linear map `elemFourierTransformCLM` -/

private def torusFourierTerm (ϕ : ElemLieSchwartz n m r F) (z : Fin r → ℤ) :
    ElemLieSchwartz n r m (ElemDualFinite F) where
  toFun w := UnitAddTorus.mFourier (-z) w.2.1 * (𝓕 (torusCharSlice ϕ w.2.2.1 z w.2.2.2) w.1)
  smooth' k chiHat := by
    let L₁ : ContPart n r →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _
    let L₂ : ContPart n r →L[ℝ] (Fin r → ℝ) :=
      (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ _ _)
    have hf₁ : ContDiff ℝ ∞ fun q : ContPart n r ↦
        UnitAddTorus.mFourier (-z) (fun i ↦ (q.2 i : UnitAddCircle)) :=
      (TauCeti.UnitAddTorus.contDiff_mFourier_coe (-z)).comp L₂.contDiff
    have hf₂ : ContDiff ℝ ∞ fun q : ContPart n r ↦ 𝓕 (torusCharSlice ϕ k z chiHat) q.1 :=
      (Real.contDiff_fourier fun n' _ ↦
        (torusCharSlice ϕ k z chiHat).integrable_pow_mul volume n').comp L₁.contDiff
    exact hf₁.mul hf₂
  decay' l p :=
    ⟨_, fun x θ k chiHat ↦
      norm_iteratedFDeriv_torusFourierTerm_le ϕ k z chiHat l p (x, θ)⟩

private lemma torusFourierTerm_seminorm_le (ϕ : ElemLieSchwartz n m r F) (z : Fin r → ℤ) (l p : ℕ) :
    elemSchwartzSeminorm n r m (ElemDualFinite F) (l, p) (torusFourierTerm ϕ z) ≤
      ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1))⁻¹ *
        (torusFourierBoundConst n m l p (Fintype.card F) *
          (((Finset.Iic (p + Measure.integrablePower (volume : Measure (EuclideanSpace ℝ (Fin n))) +
            (p + r + 1), l + l)).sup (elemSchwartzSeminorm n m r F)) ϕ)) := by
  have hC0 : 0 ≤ torusFourierBoundConst n m l p (Fintype.card F) :=
    torusFourierBoundConst_nonneg n m l p (Fintype.card F)
  have hS0 : 0 ≤ (((Finset.Iic (p +
      Measure.integrablePower (volume : Measure (EuclideanSpace ℝ (Fin n))) +
      (p + r + 1), l + l)).sup (elemSchwartzSeminorm n m r F)) ϕ) := apply_nonneg _ _
  have hsum0 : 0 ≤ ∑ i : Fin r, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ElemLieSchwartz.seminorm_le_bound (torusFourierTerm ϕ z) l p (by positivity)
    fun x θ k chiHat ↦ norm_iteratedFDeriv_torusFourierTerm_le ϕ k z chiHat l p (x, θ)

private lemma elemSchwartz_eval_continuous {n' m' r' : ℕ} {F' : Type*}
    [AddCommGroup F'] [Fintype F'] [TopologicalSpace F'] [DiscreteTopology F']
    (w : ElemLieModel n' m' r' F') :
    Continuous (fun ψ : ElemLieSchwartz n' m' r' F' ↦ ψ w) := by
  let ev : ElemLieSchwartz n' m' r' F' →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ ψ w
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine WithSeminorms.continuous_of_isBounded
    (elemSchwartz_withSeminorms (n := n') (m := m') (r := r') (F := F'))
    (norm_withSeminorms ℂ ℂ) ev fun _ ↦ ⟨{(0, 0)}, 1, fun ψ ↦ ?_⟩
  simp only [Seminorm.comp_apply, coe_normSeminorm, one_smul, Finset.sup_singleton]
  simpa [ev, elemSchwartzSeminorm_apply] using ψ.norm_apply_le_seminorm 0 w

private lemma summable_torusFourierTerm (ϕ : ElemLieSchwartz n m r F) :
    Summable fun z : Fin r → ℤ ↦ torusFourierTerm ϕ z := by
  refine (elemSchwartz_withSeminorms (n := n) (m := r) (r := m)
    (F := ElemDualFinite F)).summable_of_summable_seminorm fun ⟨l, p⟩ ↦ ?_
  refine ((summable_inv_one_add_sum_abs_pow (Nat.lt_succ_self r)).mul_right _).of_nonneg_of_le
    (fun _ ↦ apply_nonneg _ _) (fun z ↦ torusFourierTerm_seminorm_le ϕ z l p)

private lemma tsum_torusFourierTerm_apply [MeasurableSpace F] [BorelSpace F]
    (ϕ : ElemLieSchwartz n m r F) (w : ElemLieModel n r m (ElemDualFinite F)) :
    (∑' z : Fin r → ℤ, torusFourierTerm ϕ z) w = elemFourierTransform ϕ w := by
  have hhas : HasSum (fun z : Fin r → ℤ ↦ torusFourierTerm ϕ z w)
      ((∑' z : Fin r → ℤ, torusFourierTerm ϕ z) w) :=
    (summable_torusFourierTerm ϕ).hasSum.map
      ({ toFun := fun ψ ↦ ψ w, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        ElemLieSchwartz n r m (ElemDualFinite F) →+ ℂ)
      (elemSchwartz_eval_continuous w)
  rw [elemFourierTransform_eq_tsum, ← hhas.tsum_eq]
  rfl

/-- The Pontryagin Fourier transform of `ϕ : ElemLieSchwartz n m r F` as an element of
`ElemLieSchwartz n r m (ElemDualFinite F)`. -/
def elemFourierTransformSchwartz [MeasurableSpace F] [BorelSpace F]
    (ϕ : ElemLieSchwartz n m r F) : ElemLieSchwartz n r m (ElemDualFinite F) where
  toFun := elemFourierTransform ϕ
  smooth' k chiHat := by
    have heq : (fun q : ContPart n r ↦ elemFourierTransform ϕ (toContElem q k chiHat)) =
        (∑' z : Fin r → ℤ, torusFourierTerm ϕ z).lift k chiHat :=
      funext fun q ↦ (tsum_torusFourierTerm_apply ϕ (toContElem q k chiHat)).symm
    rw [heq]
    exact (∑' z : Fin r → ℤ, torusFourierTerm ϕ z).smooth_lift k chiHat
  decay' l p := by
    obtain ⟨C, _, hC⟩ := (∑' z : Fin r → ℤ, torusFourierTerm ϕ z).decay l p
    refine ⟨C, fun x θ k chiHat ↦ ?_⟩
    have heq : (fun q : ContPart n r ↦ elemFourierTransform ϕ (toContElem q k chiHat)) =
        (∑' z : Fin r → ℤ, torusFourierTerm ϕ z).lift k chiHat :=
      funext fun q ↦ (tsum_torusFourierTerm_apply ϕ (toContElem q k chiHat)).symm
    rw [heq]
    exact hC x θ k chiHat

/-- The Pontryagin Fourier transform as a continuous `ℂ`-linear map
`ElemLieSchwartz n m r F →L[ℂ] ElemLieSchwartz n r m (ElemDualFinite F)`. -/
def elemFourierTransformCLM [MeasurableSpace F] [BorelSpace F] :
    ElemLieSchwartz n m r F →L[ℂ] ElemLieSchwartz n r m (ElemDualFinite F) :=
  let toLM : ElemLieSchwartz n m r F →ₗ[ℂ] ElemLieSchwartz n r m (ElemDualFinite F) :=
    { toFun := elemFourierTransformSchwartz
      map_add' := fun f g ↦ ElemLieSchwartz.ext fun w ↦ by
        change elemFourierTransform (f + g) w =
          elemFourierTransform f w + elemFourierTransform g w
        dsimp only [elemFourierTransform, ElemLieSchwartz.add_apply]
        have hadd : (fun y ↦ (f y + g y) *
            star (elemDualChar w (Multiplicative.ofAdd y) : ℂ)) =
            fun y ↦ f y * star (elemDualChar w (Multiplicative.ofAdd y) : ℂ) +
              g y * star (elemDualChar w (Multiplicative.ofAdd y) : ℂ) := by
          funext y; ring
        rw [hadd, integral_add (elemFourierTransform_integrable f w)
          (elemFourierTransform_integrable g w)]
      map_smul' := fun c f ↦ ElemLieSchwartz.ext fun w ↦ by
        change elemFourierTransform (c • f) w = c * elemFourierTransform f w
        dsimp only [elemFourierTransform, ElemLieSchwartz.smul_apply]
        have hsmul : (fun y ↦ (c * f y) *
            star (elemDualChar w (Multiplicative.ofAdd y) : ℂ)) =
            fun y ↦ c • (f y * star (elemDualChar w (Multiplicative.ofAdd y) : ℂ)) := by
          funext y; simp only [smul_eq_mul]; ring
        rw [hsmul, integral_smul, smul_eq_mul] }
  { toLM with
    cont := WithSeminorms.continuous_of_isBounded
      (elemSchwartz_withSeminorms (n := n) (m := m) (r := r) (F := F))
      (elemSchwartz_withSeminorms (n := n) (m := r) (r := m) (F := ElemDualFinite F)) toLM
      fun ⟨l, p⟩ ↦ by
        let p_f := Measure.integrablePower (volume : Measure (EuclideanSpace ℝ (Fin n)))
        let S_sup : Finset (ℕ × ℕ) := Finset.Iic (p + p_f + (p + r + 1), l + l)
        let C₀ : ℝ := torusFourierBoundConst n m l p (Fintype.card F)
        let K : ℝ := (∑' z : Fin r → ℤ, ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1))⁻¹) * C₀
        have hC₀ : 0 ≤ C₀ := torusFourierBoundConst_nonneg n m l p (Fintype.card F)
        have htsum_nn : 0 ≤ ∑' z : Fin r → ℤ,
            ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1))⁻¹ :=
          tsum_nonneg fun z ↦ inv_nonneg.2 (pow_nonneg (by
            have : 0 ≤ ∑ i : Fin r, |(z i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            linarith) _)
        refine ⟨S_sup, ⟨K, mul_nonneg htsum_nn hC₀⟩, fun ϕ ↦ ?_⟩
        have heq_tsum : elemFourierTransformSchwartz ϕ = ∑' z : Fin r → ℤ, torusFourierTerm ϕ z :=
          ElemLieSchwartz.ext fun w ↦ (tsum_torusFourierTerm_apply ϕ w).symm
        change elemSchwartzSeminorm n r m (ElemDualFinite F) (l, p)
            (elemFourierTransformSchwartz ϕ) ≤
          K * (S_sup.sup (elemSchwartzSeminorm n m r F)) ϕ
        rw [heq_tsum]
        have hcont_sem : Continuous (elemSchwartzSeminorm n r m (ElemDualFinite F) (l, p)) :=
          (elemSchwartz_withSeminorms (n := n) (m := r) (r := m)
            (F := ElemDualFinite F)).continuous_seminorm (l, p)
        have hsum_bd : Summable fun z : Fin r → ℤ ↦
            ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1))⁻¹ *
              (C₀ * (S_sup.sup (elemSchwartzSeminorm n m r F)) ϕ) :=
          (summable_inv_one_add_sum_abs_pow (Nat.lt_succ_self r)).mul_right _
        have hsum_sem : Summable fun z : Fin r → ℤ ↦
            elemSchwartzSeminorm n r m (ElemDualFinite F) (l, p) (torusFourierTerm ϕ z) :=
          hsum_bd.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _)
            (fun z ↦ torusFourierTerm_seminorm_le ϕ z l p)
        calc elemSchwartzSeminorm n r m (ElemDualFinite F) (l, p)
              (∑' z : Fin r → ℤ, torusFourierTerm ϕ z)
            ≤ ∑' z : Fin r → ℤ,
                elemSchwartzSeminorm n r m (ElemDualFinite F) (l, p) (torusFourierTerm ϕ z) :=
              Seminorm.map_tsum_le hcont_sem hsum_sem
          _ ≤ ∑' z : Fin r → ℤ,
                ((1 + ∑ i : Fin r, |(z i : ℝ)|) ^ (r + 1))⁻¹ *
                  (C₀ * (S_sup.sup (elemSchwartzSeminorm n m r F)) ϕ) :=
              hsum_sem.tsum_le_tsum (fun z ↦ torusFourierTerm_seminorm_le ϕ z l p) hsum_bd
          _ = K * (S_sup.sup (elemSchwartzSeminorm n m r F)) ϕ := by
              rw [tsum_mul_right]; dsimp [K]; ring }

@[simp]
theorem elemFourierTransformCLM_apply [MeasurableSpace F] [BorelSpace F]
    (ϕ : ElemLieSchwartz n m r F) (w : ElemLieModel n r m (ElemDualFinite F)) :
    elemFourierTransformCLM ϕ w = elemFourierTransform ϕ w := rfl

/-- Definitional formula for `elemFourierTransform`. -/
theorem elemFourierTransform_def [MeasurableSpace F]
    (ϕ : ElemLieSchwartz n m r F) (w : ElemLieModel n r m (ElemDualFinite F)) :
    elemFourierTransform ϕ w =
      ∫ g, ϕ g * star (elemDualChar w (Multiplicative.ofAdd g) : ℂ) ∂elemHaarMeasure n m r F :=
  rfl

/-- For fixed `ϕ`, `k`, `chiHat`, and `ξ`, the norms `‖𝓕 (torusCharSlice ϕ k z chiHat) ξ‖`
are summable over `z : Fin r → ℤ`. -/
theorem summable_norm_fourier_torusCharSlice (ϕ : ElemLieSchwartz n m r F)
    (k : Fin m → ℤ) (chiHat : ElemDualFinite F) (ξ : EuclideanSpace ℝ (Fin n)) :
    Summable fun z : Fin r → ℤ ↦ ‖𝓕 (torusCharSlice ϕ k z chiHat) ξ‖ := by
  let C : ℝ := torusFourierBoundConst n m 0 0 (Fintype.card F) *
    (((Finset.Iic (0 + Measure.integrablePower (volume : Measure (EuclideanSpace ℝ (Fin n))) +
      (0 + r + 1), 0 + 0)).sup (elemSchwartzSeminorm n m r F)) ϕ)
  refine ((summable_inv_one_add_sum_abs_pow (Nat.lt_succ_self r)).mul_right C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun z ↦ ?_
  simpa [C, norm_iteratedFDeriv_zero, norm_mul, UnitAddTorus.norm_mFourier_apply] using
    norm_iteratedFDeriv_torusFourierTerm_le ϕ k z chiHat 0 0 (ξ, 0)

end SchwartzBruhat

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Linear Splittings and Triangular Shear Diffeomorphisms

This module provides linear-algebraic coordinate splittings for linearly independent tuples,
local derivative/invertibility helpers for smooth `OpenPartialHomeomorph`s, and the parametric
triangular shear diffeomorphism used in simultaneous straightening of commuting vector fields.

## Main declarations

* `VectorField.exists_continuousLinearEquiv_prod_submodule`: extend a linearly independent
  `m`-tuple `v : Fin m → E` to a continuous linear equivalence `E ≃L[ℝ] (Fin m → ℝ) × K`.
* `VectorField.exists_continuousLinearEquiv_eq_of_linearIndependent`: map any linearly
  independent `m`-tuple to any other in the same finite-dimensional real normed space.
* `VectorField.exists_continuousLinearEquiv_split_last`: isolate the last vector of a linearly
  independent `(r + 1)`-tuple as `(0, (1, 0))` in `(Fin r → ℝ) × (ℝ × K)`.
* `VectorField.exists_continuousLinearEquiv_basis_prod`: split `E ≃L[ℝ] (Fin r → ℝ) ×
  (Fin (Module.finrank ℝ E - r) → ℝ)` adapted to a linearly independent `r`-tuple.
* `VectorField.fderiv_openPartialHomeomorph_trans`,
  `VectorField.isInvertible_fderiv_of_contDiffAt`: chain rule and invertibility of derivatives
  for `C^∞` `OpenPartialHomeomorph`s.
* `VectorField.triangularShearIntegral`,
  `VectorField.contDiffOn_and_fderiv_triangularShearIntegral`,
  `VectorField.exists_triangularShear_openPartialHomeomorph`: smooth triangular shear
  `OpenPartialHomeomorph` eliminating a tangential component along a coordinate direction.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace VectorField

/-! ### Linear algebraic splittings for linearly independent tuples -/

section LinearAlgebraHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extend a linearly independent `m`-tuple `v : Fin m → E` to a continuous linear equivalence
`E ≃L[ℝ] (Fin m → ℝ) × K` with a complementary subspace `K : Submodule ℝ E`, sending `v i` to
`(Pi.single i 1, 0)`. -/
theorem exists_continuousLinearEquiv_prod_submodule {m : ℕ} (v : Fin m → E)
    (hv : LinearIndependent ℝ v) :
    ∃ (K : Submodule ℝ E) (L : E ≃L[ℝ] (Fin m → ℝ) × K),
      ∀ i : Fin m, L (v i) = (Pi.single i 1, 0) := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  obtain ⟨K, hSK⟩ := Submodule.exists_isCompl S
  let bS : Module.Basis (Fin m) ℝ S := Module.Basis.span hv
  let e : E ≃ₗ[ℝ] (Fin m → ℝ) × K :=
    (S.prodEquivOfIsCompl K hSK).symm.trans
      (bS.equivFun.prodCongr (LinearEquiv.refl ℝ K))
  refine ⟨K, e.toContinuousLinearEquiv, fun i ↦ ?_⟩
  have hvi : (S.prodEquivOfIsCompl K hSK) (bS i, 0) = v i := by
    change (bS i : E) + 0 = v i
    rw [add_zero]
    exact congrArg Subtype.val (Module.Basis.span_apply hv i)
  have hsymm : (S.prodEquivOfIsCompl K hSK).symm (v i) = (bS i, 0) :=
    (S.prodEquivOfIsCompl K hSK).symm_apply_eq.mpr hvi.symm
  have hbi : bS.equivFun (bS i) = Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply, eq_comm]
  change (bS.equivFun ((S.prodEquivOfIsCompl K hSK).symm (v i)).1,
    ((S.prodEquivOfIsCompl K hSK).symm (v i)).2) = (Pi.single i 1, 0)
  rw [hsymm, hbi]

/-- Any two linearly independent `m`-tuples `v, u : Fin m → E` in a finite-dimensional real
normed space are related by a continuous linear automorphism `M : E ≃L[ℝ] E` with
`M (v i) = u i`. -/
theorem exists_continuousLinearEquiv_eq_of_linearIndependent {m : ℕ} (v u : Fin m → E)
    (hv : LinearIndependent ℝ v) (hu : LinearIndependent ℝ u) :
    ∃ M : E ≃L[ℝ] E, ∀ i : Fin m, M (v i) = u i := by
  classical
  obtain ⟨Kv, Lv, hLv⟩ := exists_continuousLinearEquiv_prod_submodule v hv
  obtain ⟨Ku, Lu, hLu⟩ := exists_continuousLinearEquiv_prod_submodule u hu
  have hfinv : Module.finrank ℝ E = m + Module.finrank ℝ Kv := by
    simpa [Module.finrank_prod] using Lv.toLinearEquiv.finrank_eq
  have hfinu : Module.finrank ℝ E = m + Module.finrank ℝ Ku := by
    simpa [Module.finrank_prod] using Lu.toLinearEquiv.finrank_eq
  have hfin : Module.finrank ℝ Kv = Module.finrank ℝ Ku := by omega
  let eK : Kv ≃L[ℝ] Ku :=
    ((Module.finBasis ℝ Kv).equiv (Module.finBasis ℝ Ku) (finCongr hfin)).toContinuousLinearEquiv
  let M : E ≃L[ℝ] E :=
    Lv.trans (((ContinuousLinearEquiv.refl ℝ (Fin m → ℝ)).prodCongr eK).trans Lu.symm)
  refine ⟨M, fun i ↦ ?_⟩
  simp only [M, ContinuousLinearEquiv.trans_apply, hLv i, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply, map_zero]
  exact Lu.symm_apply_eq.mpr (hLu i).symm

/-- Split a linearly independent `(r + 1)`-tuple `v : Fin (r + 1) → E` via a continuous linear
equivalence `E ≃L[ℝ] (Fin r → ℝ) × (ℝ × K)` sending `v i.castSucc` to `(Pi.single i 1, (0, 0))`
and `v (Fin.last r)` to `(0, (1, 0))`. -/
theorem exists_continuousLinearEquiv_split_last {r : ℕ} (v : Fin (r + 1) → E)
    (hv : LinearIndependent ℝ v) :
    ∃ (K : Submodule ℝ E) (L : E ≃L[ℝ] (Fin r → ℝ) × (ℝ × K)),
      (∀ i : Fin r, L (v i.castSucc) = (Pi.single i 1, (0, 0))) ∧
      L (v (Fin.last r)) = (0, (1, 0)) := by
  classical
  obtain ⟨K, L₀, hL₀⟩ := exists_continuousLinearEquiv_prod_submodule v hv
  let splitLin : (Fin (r + 1) → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) × ℝ :=
    { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last r))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      left_inv := fun f ↦ by
        ext j
        refine Fin.lastCases (by simp) (fun i ↦ by simp) j
      right_inv := fun p ↦ by
        ext <;> simp }
  let L : E ≃L[ℝ] (Fin r → ℝ) × (ℝ × K) :=
    L₀.trans ((splitLin.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ K)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ (Fin r → ℝ) ℝ K))
  refine ⟨K, L, fun i ↦ ?_, ?_⟩
  · have hsingle : splitLin (Pi.single i.castSucc (1 : ℝ)) = (Pi.single i (1 : ℝ), 0) := by
      ext j
      · by_cases hij : j = i
        · subst hij
          simp [splitLin]
        · have hij' : j.castSucc ≠ i.castSucc := fun h ↦ hij (Fin.castSucc_injective r h)
          simp [splitLin, hij, hij']
      · simp [splitLin, Fin.castSucc_ne_last]
    simp [L, hL₀ i.castSucc, hsingle]
  · have hsingle : splitLin (Pi.single (Fin.last r) (1 : ℝ)) = (0, (1 : ℝ)) := by
      ext j
      · simp [splitLin, Fin.castSucc_ne_last]
      · simp [splitLin]
    simp [L, hL₀ (Fin.last r), hsingle]

/-- Extend a linearly independent `r`-tuple `u : Fin r → E` to a continuous linear equivalence
`E ≃L[ℝ] (Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ)` sending `u i` to
`(Pi.single i 1, 0)`. -/
theorem exists_continuousLinearEquiv_basis_prod {r : ℕ} (u : Fin r → E)
    (hu : LinearIndependent ℝ u) :
    ∃ L : E ≃L[ℝ] (Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ),
      ∀ i : Fin r, L (u i) = (Pi.single i 1, 0) := by
  classical
  obtain ⟨K, L₀, hL₀⟩ := exists_continuousLinearEquiv_prod_submodule u hu
  have hfinE : Module.finrank ℝ E = r + Module.finrank ℝ K := by
    simpa [Module.finrank_prod] using L₀.toLinearEquiv.finrank_eq
  have hfin : Module.finrank ℝ K = Module.finrank ℝ E - r := by omega
  let eK : K ≃L[ℝ] (Fin (Module.finrank ℝ E - r) → ℝ) :=
    ((Module.finBasis ℝ K).equiv
      (Pi.basisFun ℝ (Fin (Module.finrank ℝ E - r))) (finCongr hfin)).toContinuousLinearEquiv
  let L : E ≃L[ℝ] (Fin r → ℝ) × (Fin (Module.finrank ℝ E - r) → ℝ) :=
    L₀.trans ((ContinuousLinearEquiv.refl ℝ (Fin r → ℝ)).prodCongr eK)
  refine ⟨L, fun i ↦ ?_⟩
  simp [L, hL₀ i]

end LinearAlgebraHelpers

/-! ### Smoothness and derivative helpers for `OpenPartialHomeomorph` -/

section SmoothHelpers

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Derivative of the composition of two `OpenPartialHomeomorph`s at a point of the composed
source, assuming differentiability of the factors. -/
theorem fderiv_openPartialHomeomorph_trans (φ : OpenPartialHomeomorph E F)
    (ψ : OpenPartialHomeomorph F G) {y : E} (hy : y ∈ (φ.trans ψ).source)
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ (φ y)) :
    fderiv ℝ (φ.trans ψ) y = (fderiv ℝ ψ (φ y)).comp (fderiv ℝ φ y) := by
  have hev : (φ.trans ψ : E → G) =ᶠ[𝓝 y] ψ ∘ φ :=
    Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hy.1) fun _ _ ↦ rfl
  rw [hev.fderiv_eq]
  exact fderiv_comp y hψ hφ

/-- A `C^∞` open partial homeomorphism with `C^∞` inverse has invertible derivative at every
point of its source. -/
theorem isInvertible_fderiv_of_contDiffAt (φ : OpenPartialHomeomorph E F) {y : E}
    (hy : y ∈ φ.source) (hφ : ContDiffAt ℝ ∞ φ y) (hφs : ContDiffAt ℝ ∞ φ.symm (φ y)) :
    (fderiv ℝ φ y).IsInvertible := by
  have hd1 : DifferentiableAt ℝ φ y := hφ.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ φ.symm (φ y) := hφs.differentiableAt (by simp)
  have hevL : φ.symm ∘ φ =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hy) fun _ hz ↦ φ.left_inv hz
  have hevR : φ ∘ φ.symm =ᶠ[𝓝 (φ y)] id :=
    Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds (φ.map_source hy)) fun _ hz ↦
      φ.right_inv hz
  have hL : (fderiv ℝ φ.symm (φ y)).comp (fderiv ℝ φ y) = ContinuousLinearMap.id ℝ E := by
    have h := (hd2.hasFDerivAt.comp y hd1.hasFDerivAt).congr_of_eventuallyEq hevL.symm
    exact h.unique (hasFDerivAt_id y)
  have hR : (fderiv ℝ φ y).comp (fderiv ℝ φ.symm (φ y)) = ContinuousLinearMap.id ℝ F := by
    have hd1' : HasFDerivAt φ (fderiv ℝ φ y) (φ.symm (φ y)) := by
      rw [φ.left_inv hy]
      exact hd1.hasFDerivAt
    have h := (hd1'.comp (φ y) hd2.hasFDerivAt).congr_of_eventuallyEq hevR.symm
    exact h.unique (hasFDerivAt_id (φ y))
  exact ContinuousLinearMap.IsInvertible.of_inverse hR hL

end SmoothHelpers

/-! ### Triangular shear elimination along a coordinate direction -/

section TriangularShear

/-- Triangular shear integration `σ (t, ζ) = (t - t₁) • ∫ τ in 0..1, a (t₁ + τ * (t - t₁), ζ)`
on an open product `I_t ×ˢ B_ζ`. -/
def triangularShearIntegral {F₀ : Type*} {r : ℕ}
    (t₁ : ℝ) (a : ℝ × F₀ → (Fin r → ℝ)) (q : ℝ × F₀) : Fin r → ℝ :=
  (q.1 - t₁) • ∫ τ in (0 : ℝ)..1, a (t₁ + τ * (q.1 - t₁), q.2)

/-- Definitional unfolding of `triangularShearIntegral`. -/
theorem triangularShearIntegral_def {F₀ : Type*}
    {r : ℕ} (t₁ : ℝ) (a : ℝ × F₀ → (Fin r → ℝ)) :
    triangularShearIntegral t₁ a =
      fun q ↦ (q.1 - t₁) • ∫ τ in (0 : ℝ)..1, a (t₁ + τ * (q.1 - t₁), q.2) := by
  rfl

/-- Evaluation formula for `triangularShearIntegral`. -/
@[simp, grind =]
theorem triangularShearIntegral_apply {F₀ : Type*}
    {r : ℕ} (t₁ : ℝ) (a : ℝ × F₀ → (Fin r → ℝ)) (q : ℝ × F₀) :
    triangularShearIntegral t₁ a q =
      (q.1 - t₁) • ∫ τ in (0 : ℝ)..1, a (t₁ + τ * (q.1 - t₁), q.2) := by
  rfl

/-- Smoothness and directional derivative of `triangularShearIntegral` on an open convex product
`I_t ×ˢ B_ζ`. -/
theorem contDiffOn_and_fderiv_triangularShearIntegral
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {r : ℕ}
    {I_t : Set ℝ} (hIt_open : IsOpen I_t) (hIt_conv : Convex ℝ I_t) {t₁ : ℝ} (ht₁ : t₁ ∈ I_t)
    {B_ζ : Set F₀} (hBζ_open : IsOpen B_ζ) {a : ℝ × F₀ → (Fin r → ℝ)}
    (ha : ContDiffOn ℝ ∞ a (I_t ×ˢ B_ζ)) :
    ContDiffOn ℝ ∞ (triangularShearIntegral t₁ a) (I_t ×ˢ B_ζ) ∧
      ∀ q ∈ I_t ×ˢ B_ζ, fderiv ℝ (triangularShearIntegral t₁ a) q (1, 0) = a q := by
  let F : (ℝ × F₀) → ℝ → (Fin r → ℝ) := fun q τ ↦ a (t₁ + τ * (q.1 - t₁), q.2)
  have hF_smooth : ContDiffOn ℝ ∞ F.uncurry ((I_t ×ˢ B_ζ) ×ˢ [[(0 : ℝ), 1]]) := by
    let g : (ℝ × F₀) × ℝ → ℝ × F₀ := fun x ↦ (t₁ + x.2 * (x.1.1 - t₁), x.1.2)
    have hg : ContDiff ℝ ∞ g :=
      (contDiff_const.add (contDiff_snd.mul (contDiff_fst.fst.sub contDiff_const))).prodMk
        contDiff_fst.snd
    refine ha.comp hg.contDiffOn fun x hx ↦ ?_
    rcases hx with ⟨⟨hqIt, hqBζ⟩, hτ⟩
    rw [uIcc_of_le zero_le_one] at hτ
    refine ⟨?_, hqBζ⟩
    have hcomb : t₁ + x.2 * (x.1.1 - t₁) = (1 - x.2) • t₁ + x.2 • x.1.1 := by
      simp [smul_eq_mul]
      ring
    rw [hcomb]
    exact hIt_conv ht₁ hqIt (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 x.2)
  have hG_smooth : ContDiffOn ℝ ∞ (fun q ↦ ∫ τ in (0 : ℝ)..1, F q τ) (I_t ×ˢ B_ζ) :=
    hF_smooth.parametric_intervalIntegral (hIt_open.prod hBζ_open)
  have hσ_smooth : ContDiffOn ℝ ∞ (triangularShearIntegral t₁ a) (I_t ×ˢ B_ζ) :=
    (contDiffOn_fst.sub contDiffOn_const).smul hG_smooth
  refine ⟨hσ_smooth, fun q hq ↦ ?_⟩
  rcases q with ⟨t, ζ⟩
  rcases hq with ⟨ht, hζ⟩
  have hsub : ∀ s ∈ I_t, triangularShearIntegral t₁ a (s, ζ) = ∫ u in t₁..s, a (u, ζ) := by
    intro s _
    have hcomm : (fun τ : ℝ ↦ a (t₁ + τ * (s - t₁), ζ)) =
        fun τ : ℝ ↦ a (t₁ + (s - t₁) * τ, ζ) := by
      ext τ i
      ring_nf
    rw [triangularShearIntegral_apply, hcomm,
      intervalIntegral.smul_integral_comp_add_mul (fun u ↦ a (u, ζ))]
    simp
  have hcont_line : ContinuousOn (fun u : ℝ ↦ a (u, ζ)) I_t :=
    ha.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, hζ⟩
  have hint : IntervalIntegrable (fun u : ℝ ↦ a (u, ζ)) volume t₁ t :=
    (hcont_line.mono (hIt_conv.ordConnected.uIcc_subset ht₁ ht)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ ↦ a (u, ζ)) (𝓝 t) :=
    ⟨I_t, hIt_open.mem_nhds ht, hcont_line.aestronglyMeasurable hIt_open.measurableSet⟩
  have hftc : HasDerivAt (fun s : ℝ ↦ ∫ u in t₁..s, a (u, ζ)) (a (t, ζ)) t :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hcont_line.continuousAt (hIt_open.mem_nhds ht))
  have hderiv1 : HasDerivAt (fun s : ℝ ↦ triangularShearIntegral t₁ a (s, ζ)) (a (t, ζ)) t :=
    hftc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hIt_open.mem_nhds ht) hsub)
  have hdiff : DifferentiableAt ℝ (triangularShearIntegral t₁ a) (t, ζ) :=
    (hσ_smooth.differentiableOn (by simp)).differentiableAt
      ((hIt_open.prod hBζ_open).mem_nhds ⟨ht, hζ⟩)
  have hline : HasDerivAt (fun s : ℝ ↦ (s, ζ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t ζ)
  have hderiv2 : HasDerivAt (fun s : ℝ ↦ triangularShearIntegral t₁ a (s, ζ))
      (fderiv ℝ (triangularShearIntegral t₁ a) (t, ζ) (1, 0)) t := by
    have hc := (hdiff.hasFDerivAt.comp t hline.hasFDerivAt).hasDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hc
  exact hderiv2.unique hderiv1

/-- Construct the triangular shear `OpenPartialHomeomorph` on `Set.univ ×ˢ (I_t ×ˢ B_ζ)` that
preserves `(v, 0)` for `v : Fin r → ℝ` and sends `(a q, (1, 0))` to `(0, (1, 0))`. -/
theorem exists_triangularShear_openPartialHomeomorph
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {r : ℕ}
    {I_t : Set ℝ} (hIt_open : IsOpen I_t) (hIt_conv : Convex ℝ I_t) {t₁ : ℝ} (ht₁ : t₁ ∈ I_t)
    {B_ζ : Set F₀} (hBζ_open : IsOpen B_ζ) {a : ℝ × F₀ → (Fin r → ℝ)}
    (ha : ContDiffOn ℝ ∞ a (I_t ×ˢ B_ζ)) :
    ∃ shearOph : OpenPartialHomeomorph ((Fin r → ℝ) × (ℝ × F₀)) ((Fin r → ℝ) × (ℝ × F₀)),
      shearOph.source = Set.univ ×ˢ (I_t ×ˢ B_ζ) ∧
      shearOph.target = Set.univ ×ˢ (I_t ×ˢ B_ζ) ∧
      (∀ p ∈ shearOph.source, ContDiffAt ℝ ∞ shearOph p) ∧
      (∀ p ∈ shearOph.target, ContDiffAt ℝ ∞ shearOph.symm p) ∧
      (∀ p ∈ shearOph.source, ∀ v : Fin r → ℝ,
        fderiv ℝ shearOph p (v, (0, 0)) = (v, (0, 0))) ∧
      (∀ p ∈ shearOph.source, fderiv ℝ shearOph p (a p.2, (1, 0)) = (0, (1, 0))) := by
  obtain ⟨hσ_smooth, hσ_deriv⟩ :=
    contDiffOn_and_fderiv_triangularShearIntegral hIt_open hIt_conv ht₁ hBζ_open ha
  let σ := triangularShearIntegral t₁ a
  let U_P : Set ((Fin r → ℝ) × (ℝ × F₀)) := Set.univ ×ˢ (I_t ×ˢ B_ζ)
  have hUP : IsOpen U_P := isOpen_univ.prod (hIt_open.prod hBζ_open)
  let shearOph : OpenPartialHomeomorph ((Fin r → ℝ) × (ℝ × F₀)) ((Fin r → ℝ) × (ℝ × F₀)) :=
    { toFun := fun p ↦ (p.1 - σ p.2, p.2)
      invFun := fun p ↦ (p.1 + σ p.2, p.2)
      source := U_P
      target := U_P
      map_source' := fun p hp ↦ ⟨trivial, hp.2⟩
      map_target' := fun p hp ↦ ⟨trivial, hp.2⟩
      left_inv' := fun p _ ↦ by ext <;> simp
      right_inv' := fun p _ ↦ by ext <;> simp
      open_source := hUP
      open_target := hUP
      continuousOn_toFun :=
        (continuousOn_fst.sub
          (hσ_smooth.continuousOn.comp (continuousOn_snd (s := U_P)) fun _ h ↦ h.2)).prodMk
          (continuousOn_snd (s := U_P))
      continuousOn_invFun :=
        (continuousOn_fst.add
          (hσ_smooth.continuousOn.comp (continuousOn_snd (s := U_P)) fun _ h ↦ h.2)).prodMk
          (continuousOn_snd (s := U_P)) }
  have hShear_smooth : ContDiffOn ℝ ∞ shearOph U_P :=
    (contDiffOn_fst.sub
      (hσ_smooth.comp (contDiffOn_snd (s := U_P)) fun _ h ↦ h.2)).prodMk
      (contDiffOn_snd (s := U_P))
  have hShear_symm : ContDiffOn ℝ ∞ shearOph.symm U_P :=
    (contDiffOn_fst.add
      (hσ_smooth.comp (contDiffOn_snd (s := U_P)) fun _ h ↦ h.2)).prodMk
      (contDiffOn_snd (s := U_P))
  have hshear_deriv : ∀ p ∈ U_P, HasFDerivAt shearOph
      ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) (ℝ × F₀) -
        (fderiv ℝ σ p.2).comp (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (ℝ × F₀))).prod
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (ℝ × F₀))) p := by
    intro p hp
    have hσ_at : DifferentiableAt ℝ σ p.2 :=
      (hσ_smooth.differentiableOn (by simp)).differentiableAt
        ((hIt_open.prod hBζ_open).mem_nhds hp.2)
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := Fin r → ℝ) (F := ℝ × F₀) (p := p)).sub
      (hσ_at.hasFDerivAt.comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin r → ℝ) (F := ℝ × F₀) (p := p)))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin r → ℝ) (F := ℝ × F₀) (p := p))
  refine ⟨shearOph, rfl, rfl, fun p hp ↦ hShear_smooth.contDiffAt (hUP.mem_nhds hp),
    fun p hp ↦ hShear_symm.contDiffAt (hUP.mem_nhds hp), fun p hp v ↦ ?_, fun p hp ↦ ?_⟩
  · rw [(hshear_deriv p hp).fderiv]
    simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Prod.mk.injEq, sub_eq_self,
      and_true]
    exact map_zero (fderiv ℝ σ p.2)
  · rw [(hshear_deriv p hp).fderiv]
    refine Prod.ext ?_ rfl
    change a p.2 - fderiv ℝ σ p.2 (1, 0) = 0
    dsimp only [σ]
    rw [hσ_deriv p.2 hp.2, sub_self]

end TriangularShear

end VectorField

end

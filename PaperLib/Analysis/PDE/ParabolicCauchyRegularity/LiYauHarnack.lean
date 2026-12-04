/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic

import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Li–Yau Differential and Path-Integrated Parabolic Harnack Inequalities

On any real inner product space `E`, if a strictly positive `C¹` space-time profile
`u : ℝ → E → ℝ` on `(0, T] × E` satisfies the Li–Yau differential Harnack inequality
`‖Dₓu(t, x)‖² - u(t, x) ∂ₜu(t, x) ≤ (ν / (2 t)) u(t, x)²` (equivalently
`‖Dₓ(log u)(t, x)‖² - ∂ₜ(log u)(t, x) ≤ ν / (2 t)`), integrating `s ↦ log u(s, γ(s))` along the
affine space-time segment between `(t₁, x₁)` and `(t₂, x₂)` yields the sharp parabolic Harnack
inequality
`u(t₁, x₁) ≤ u(t₂, x₂) * (t₂ / t₁) ^ (ν / 2) * exp (‖x₂ - x₁‖² / (4 * (t₂ - t₁)))`.
On `EuclideanSpace ℝ ι`, `TauCeti.heatKernel` achieves exact equality with dimension parameter
`ν = Fintype.card ι`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.SatisfiesLiYauHarnackOn`: the `C¹`-guarded Li–Yau differential Harnack
  predicate on `(0, T] × E`.

## Main results

* `PaperLib.Analysis.PDE.satisfiesLiYauHarnackOn_iff`,
  `PaperLib.Analysis.PDE.satisfiesLiYauHarnackOn_iff_log`: polynomial and logarithmic `iff`
  characterizations of `SatisfiesLiYauHarnackOn`.
* `PaperLib.Analysis.PDE.SatisfiesLiYauHarnackOn.tensor_mul`: `WithLp 2` tensor-product
  additivity (`ν₁ + ν₂`).
* `PaperLib.Analysis.PDE.norm_fderiv_heatKernel_sq_sub_mul_deriv`,
  `PaperLib.Analysis.PDE.satisfiesLiYauHarnackOn_heatKernel`: exact Li–Yau saturation on the
  Euclidean heat kernel with dimension parameter `Fintype.card ι`.
* `PaperLib.Analysis.PDE.le_mul_rpow_div_mul_exp_of_satisfiesLiYauHarnackOn`,
  `PaperLib.Analysis.PDE.le_mul_rpow_div_of_satisfiesLiYauHarnackOn`: path-integrated Li–Yau
  parabolic Harnack inequality on `(0, T] × E`.

## References

* P. Li and S.-T. Yau, *On the parabolic kernel of the Schrödinger operator*, Acta Math. **156**
  (1986), 153–201, doi:10.1007/bf02399203.
* A. Grigor’yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced Mathematics
  **47**, American Mathematical Society, Providence, RI, 2012, ISBN 978-0-8218-9393-7,
  doi:10.1090/amsip/047.

## Tags

Li–Yau inequality, parabolic Harnack inequality, heat kernel, gradient estimate
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open ContinuousLinearMap Set TauCeti
open scoped RealInnerProductSpace

/-! ### Li–Yau differential Harnack inequality -/

section LiYauDifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ℝ → E → ℝ} {T T' ν ν' : ℝ}

/-- **Li–Yau differential Harnack inequality** on `(0, T] × E` for a real inner product space `E`:
`u` is jointly `C¹` on `(0, T] × E`, strictly positive on `(0, T] × E`, and satisfies
`‖fderiv ℝ (u t) x‖ ^ 2 - u t x * derivWithin (fun s ↦ u s x) (Ioc 0 T) t ≤
  (ν / (2 * t)) * u t x ^ 2`
for all `t ∈ (0, T]` and `x : E`. -/
def SatisfiesLiYauHarnackOn (u : ℝ → E → ℝ) (T ν : ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry u) (Ioc 0 T ×ˢ univ) ∧
    ∀ ⦃t⦄, t ∈ Ioc 0 T → ∀ x,
      0 < u t x ∧
        ‖fderiv ℝ (u t) x‖ ^ 2 - u t x * derivWithin (fun s ↦ u s x) (Ioc 0 T) t ≤
          (ν / (2 * t)) * u t x ^ 2

/-- Characterization of `SatisfiesLiYauHarnackOn u T ν` by joint `C¹` regularity on `(0, T] × E`,
strict positivity, and the pointwise differential Harnack inequality
`‖fderiv ℝ (u t) x‖ ^ 2 - u t x * derivWithin (fun s ↦ u s x) (Ioc 0 T) t ≤
  (ν / (2 * t)) * u t x ^ 2`. -/
@[grind =]
theorem satisfiesLiYauHarnackOn_iff : SatisfiesLiYauHarnackOn u T ν ↔
    ContDiffOn ℝ 1 (Function.uncurry u) (Ioc 0 T ×ˢ univ) ∧
      ∀ ⦃t⦄, t ∈ Ioc 0 T → ∀ x, 0 < u t x ∧
        ‖fderiv ℝ (u t) x‖ ^ 2 - u t x * derivWithin (fun s ↦ u s x) (Ioc 0 T) t ≤
          (ν / (2 * t)) * u t x ^ 2 :=
  Iff.rfl

/-- Extract joint `C¹` regularity on `(0, T] × E` from `SatisfiesLiYauHarnackOn`. -/
theorem SatisfiesLiYauHarnackOn.contDiffOn (hu : SatisfiesLiYauHarnackOn u T ν) :
    ContDiffOn ℝ 1 (Function.uncurry u) (Ioc 0 T ×ˢ univ) := hu.1

/-- Every function satisfying `SatisfiesLiYauHarnackOn u T ν` is strictly positive on
`(0, T] × E`. -/
theorem SatisfiesLiYauHarnackOn.pos (hu : SatisfiesLiYauHarnackOn u T ν) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (x : E) : 0 < u t x := (hu.2 ht x).1

/-- Pointwise slab-derivative Harnack bound extracted from `SatisfiesLiYauHarnackOn`. -/
theorem SatisfiesLiYauHarnackOn.norm_fderiv_sq_sub_mul_derivWithin_le
    (hu : SatisfiesLiYauHarnackOn u T ν) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : E) :
    ‖fderiv ℝ (u t) x‖ ^ 2 - u t x * derivWithin (fun s ↦ u s x) (Ioc 0 T) t ≤
      (ν / (2 * t)) * u t x ^ 2 :=
  (hu.2 ht x).2

/-- On the open interior `(0, T) × E`, `derivWithin` on `Ioc 0 T` coincides with `deriv`, yielding
`‖fderiv ℝ (u t) x‖ ^ 2 - u t x * deriv (fun s ↦ u s x) t ≤ (ν / (2 * t)) * u t x ^ 2`. -/
theorem SatisfiesLiYauHarnackOn.norm_fderiv_sq_sub_mul_deriv_le
    (hu : SatisfiesLiYauHarnackOn u T ν) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : E) :
    ‖fderiv ℝ (u t) x‖ ^ 2 - u t x * deriv (fun s ↦ u s x) t ≤ (ν / (2 * t)) * u t x ^ 2 := by
  have hd := hu.norm_fderiv_sq_sub_mul_derivWithin_le (Ioo_subset_Ioc_self ht) x
  rwa [derivWithin_of_mem_nhds (Ioc_mem_nhds ht.1 ht.2)] at hd

private lemma differentiable_slice_of_contDiffOn
    (hcd : ContDiffOn ℝ 1 (Function.uncurry u) (Ioc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (x : E) :
    DifferentiableAt ℝ (u t) x ∧ DifferentiableWithinAt ℝ (fun s ↦ u s x) (Ioc 0 T) t := by
  have hdiff_w : DifferentiableWithinAt ℝ (Function.uncurry u) (Ioc 0 T ×ˢ univ) (t, x) :=
    (hcd.differentiableOn one_ne_zero) (t, x) ⟨ht, mem_univ x⟩
  have hx : DifferentiableAt ℝ (u t) x := by
    have hemb : HasFDerivWithinAt (fun y : E ↦ (t, y)) (inr ℝ ℝ E) univ x :=
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    have hcomp := hdiff_w.hasFDerivWithinAt.comp x hemb (fun y _ ↦ mem_prod.mpr ⟨ht, mem_univ y⟩)
    exact differentiableWithinAt_univ.mp hcomp.differentiableWithinAt
  have ht_w : DifferentiableWithinAt ℝ (fun s ↦ u s x) (Ioc 0 T) t := by
    have hemb : HasFDerivWithinAt (fun s : ℝ ↦ (s, x)) (inl ℝ ℝ E) (Ioc 0 T) t :=
      (hasFDerivAt_prodMk_left t x).hasFDerivWithinAt
    exact (hdiff_w.hasFDerivWithinAt.comp t hemb
      (fun s hs ↦ mem_prod.mpr ⟨hs, mem_univ x⟩)).differentiableWithinAt
  exact ⟨hx, ht_w⟩

/-- **Logarithmic equivalence of the Li–Yau differential Harnack inequality.** In terms of
`f(t, x) = log u(t, x)`, `SatisfiesLiYauHarnackOn u T ν` holds if and only if `u` is `C¹` and
strictly positive on `(0, T] × E` with
`‖fderiv ℝ (fun y ↦ log (u t y)) x‖ ^ 2 -
  derivWithin (fun s ↦ log (u s x)) (Ioc 0 T) t ≤ ν / (2 * t)`. -/
theorem satisfiesLiYauHarnackOn_iff_log :
    SatisfiesLiYauHarnackOn u T ν ↔
      ContDiffOn ℝ 1 (Function.uncurry u) (Ioc 0 T ×ˢ univ) ∧
        ∀ ⦃t⦄, t ∈ Ioc 0 T → ∀ x,
          0 < u t x ∧
            ‖fderiv ℝ (fun y ↦ Real.log (u t y)) x‖ ^ 2 -
                derivWithin (fun s ↦ Real.log (u s x)) (Ioc 0 T) t ≤
              ν / (2 * t) := by
  rw [satisfiesLiYauHarnackOn_iff]
  refine and_congr_right fun hcd ↦ forall₂_congr fun t ht ↦ forall_congr' fun x ↦
    and_congr_right fun hpos ↦ ?_
  obtain ⟨hx_diff, ht_diff⟩ := differentiable_slice_of_contDiffOn hcd ht x
  have hfd_log : fderiv ℝ (fun y ↦ Real.log (u t y)) x = (u t x)⁻¹ • fderiv ℝ (u t) x :=
    (hx_diff.hasFDerivAt.log hpos.ne').fderiv
  have hdt_log : derivWithin (fun s ↦ Real.log (u s x)) (Ioc 0 T) t =
      derivWithin (fun s ↦ u s x) (Ioc 0 T) t / u t x :=
    (ht_diff.hasDerivWithinAt.log hpos.ne').derivWithin (uniqueDiffOn_Ioc 0 T t ht)
  rw [hfd_log, hdt_log, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow, inv_pow,
    inv_mul_eq_div]
  have hsq : 0 < u t x ^ 2 := sq_pos_of_pos hpos
  have hrhs : (‖fderiv ℝ (u t) x‖ ^ 2 / u t x ^ 2 -
      derivWithin (fun s ↦ u s x) (Ioc 0 T) t / u t x) * u t x ^ 2 =
      ‖fderiv ℝ (u t) x‖ ^ 2 - u t x * derivWithin (fun s ↦ u s x) (Ioc 0 T) t := by
    field_simp [hpos.ne']
  exact ⟨fun h ↦ (mul_le_mul_iff_of_pos_right hsq).mp (hrhs.trans_le h),
    fun h ↦ hrhs.symm.trans_le ((mul_le_mul_iff_of_pos_right hsq).mpr h)⟩

/-- `SatisfiesLiYauHarnackOn` is monotone on sub-horizons `T' ≤ T`. -/
theorem SatisfiesLiYauHarnackOn.mono_time (hu : SatisfiesLiYauHarnackOn u T ν) (hT : T' ≤ T) :
    SatisfiesLiYauHarnackOn u T' ν := by
  have hsub : Ioc 0 T' ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT
  refine ⟨hu.contDiffOn.mono (prod_mono hsub Subset.rfl), fun t ht x ↦ ?_⟩
  have htT : t ∈ Ioc 0 T := hsub ht
  refine ⟨hu.pos htT x, ?_⟩
  obtain ⟨_, ht_diff⟩ := differentiable_slice_of_contDiffOn hu.contDiffOn htT x
  have hdw : derivWithin (fun s ↦ u s x) (Ioc 0 T') t = derivWithin (fun s ↦ u s x) (Ioc 0 T) t :=
    (ht_diff.hasDerivWithinAt.mono hsub).derivWithin (uniqueDiffOn_Ioc 0 T' t ht)
  rw [hdw]
  exact hu.norm_fderiv_sq_sub_mul_derivWithin_le htT x

/-- `SatisfiesLiYauHarnackOn` is monotone in the dimension parameter `ν ≤ ν'`. -/
theorem SatisfiesLiYauHarnackOn.mono_param (hu : SatisfiesLiYauHarnackOn u T ν) (hν : ν ≤ ν') :
    SatisfiesLiYauHarnackOn u T ν' :=
  ⟨hu.contDiffOn, fun _ ht x ↦
    ⟨hu.pos ht x, (hu.norm_fderiv_sq_sub_mul_derivWithin_le ht x).trans <|
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hν (mul_pos two_pos ht.1).le)
        (sq_nonneg _)⟩⟩

/-- Positive constant multiplication `c * u t x` (`0 < c`) preserves `SatisfiesLiYauHarnackOn` with
the same dimension parameter `ν`. -/
theorem SatisfiesLiYauHarnackOn.const_mul (hu : SatisfiesLiYauHarnackOn u T ν) {c : ℝ}
    (hc : 0 < c) : SatisfiesLiYauHarnackOn (fun t x ↦ c * u t x) T ν := by
  refine ⟨(contDiffOn_const.mul hu.contDiffOn).congr (fun _ _ ↦ rfl), fun t ht x ↦ ?_⟩
  obtain ⟨_, ht_diff⟩ := differentiable_slice_of_contDiffOn hu.contDiffOn ht x
  refine ⟨mul_pos hc (hu.pos ht x), ?_⟩
  have hfd : ‖fderiv ℝ (fun y ↦ c * u t y) x‖ ^ 2 = c ^ 2 * ‖fderiv ℝ (u t) x‖ ^ 2 := by
    change ‖fderiv ℝ (c • u t) x‖ ^ 2 = _
    rw [fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  have hdw : derivWithin (fun s ↦ c * u s x) (Ioc 0 T) t =
      c * derivWithin (fun s ↦ u s x) (Ioc 0 T) t :=
    (ht_diff.hasDerivWithinAt.const_mul c).derivWithin (uniqueDiffOn_Ioc 0 T t ht)
  rw [hfd, hdw,
    show c ^ 2 * ‖fderiv ℝ (u t) x‖ ^ 2 -
        c * u t x * (c * derivWithin (fun s ↦ u s x) (Ioc 0 T) t) =
      c ^ 2 * (‖fderiv ℝ (u t) x‖ ^ 2 - u t x * derivWithin (fun s ↦ u s x) (Ioc 0 T) t) by ring]
  exact (mul_le_mul_of_nonneg_left (hu.norm_fderiv_sq_sub_mul_derivWithin_le ht x)
    (sq_nonneg c)).trans_eq (by ring)

/-- Positive scalar multiplication `c • u` (`0 < c`) preserves `SatisfiesLiYauHarnackOn`. -/
theorem SatisfiesLiYauHarnackOn.smul (hu : SatisfiesLiYauHarnackOn u T ν) {c : ℝ} (hc : 0 < c) :
    SatisfiesLiYauHarnackOn (c • u) T ν := hu.const_mul hc

/-- Any positive constant profile `fun _ _ ↦ c` (`0 < c`) satisfies `SatisfiesLiYauHarnackOn` for
every nonnegative parameter `ν ≥ 0`. -/
theorem satisfiesLiYauHarnackOn_const {c : ℝ} (hc : 0 < c) (hν : 0 ≤ ν) (T : ℝ) :
    SatisfiesLiYauHarnackOn (fun _ (_ : E) ↦ c) T ν :=
  ⟨contDiffOn_const, fun t ht _ ↦ ⟨hc, by
    have hdw : derivWithin (fun _ : ℝ ↦ c) (Ioc 0 T) t = 0 :=
      (hasDerivWithinAt_const t (Ioc 0 T) c).derivWithin (uniqueDiffOn_Ioc 0 T t ht)
    rw [show fderiv ℝ (fun _ : E ↦ c) = 0 from funext fun _ ↦ fderiv_const_apply c,
      Pi.zero_apply, norm_zero, hdw]
    nlinarith [div_nonneg hν (mul_pos two_pos ht.1).le, sq_nonneg c]⟩⟩

/-- Forward time-shifting `u (t + t₀) x` (`0 ≤ t₀`, `t₀ + T' ≤ T`) preserves
`SatisfiesLiYauHarnackOn` whenever `0 ≤ ν`. -/
theorem SatisfiesLiYauHarnackOn.comp_add_time {t₀ : ℝ} (hu : SatisfiesLiYauHarnackOn u T ν)
    (hν : 0 ≤ ν) (ht₀ : 0 ≤ t₀) (hT' : t₀ + T' ≤ T) :
    SatisfiesLiYauHarnackOn (fun t x ↦ u (t + t₀) x) T' ν := by
  have hmaps : MapsTo (fun p : ℝ × E ↦ (p.1 + t₀, p.2)) (Ioc 0 T' ×ˢ univ) (Ioc 0 T ×ˢ univ) :=
    fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hcd_shift : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ u (t + t₀) x) (Ioc 0 T' ×ˢ univ) :=
    (hu.contDiffOn.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      hmaps).congr fun _ _ ↦ rfl
  refine ⟨hcd_shift, fun t ht x ↦ ?_⟩
  have hmem : t + t₀ ∈ Ioc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨_, ht_diff⟩ := differentiable_slice_of_contDiffOn hu.contDiffOn hmem x
  refine ⟨hu.pos hmem x, ?_⟩
  have hhd_add : HasDerivWithinAt (fun s : ℝ ↦ s + t₀) 1 (Ioc 0 T') t := by
    simpa using ((hasDerivAt_id t).add_const t₀).hasDerivWithinAt
  have hdw : derivWithin (fun s ↦ u (s + t₀) x) (Ioc 0 T') t =
      derivWithin (fun s ↦ u s x) (Ioc 0 T) (t + t₀) := by
    have hmaps_t : MapsTo (fun s : ℝ ↦ s + t₀) (Ioc 0 T') (Ioc 0 T) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc := ht_diff.hasDerivWithinAt.comp t hhd_add hmaps_t
    rw [mul_one] at hc
    exact hc.derivWithin (uniqueDiffOn_Ioc 0 T' t ht)
  rw [hdw]
  exact (hu.norm_fderiv_sq_sub_mul_derivWithin_le hmem x).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hν (mul_pos two_pos ht.1) (by linarith)) (sq_nonneg _))

private lemma opNorm_sq_le_of_unit {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (α : F →L[ℝ] ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ v : F, ‖v‖ ≤ 1 → (α v) ^ 2 ≤ B) :
    ‖α‖ ^ 2 ≤ B := by
  have h1 : ‖α‖ ≤ Real.sqrt B := α.opNorm_le_bound' (Real.sqrt_nonneg _) fun v hv ↦ by
    have hu := h (‖v‖⁻¹ • v)
      (by rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hv])
    rw [map_smul, smul_eq_mul, mul_pow, inv_pow] at hu
    have hmul : (α v) ^ 2 ≤ B * ‖v‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖v‖)
      rwa [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hv), one_mul] at this
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt hmul).trans_eq
      (by rw [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg v)]))
  exact (pow_le_pow_left₀ (norm_nonneg α) h1 2).trans_eq (Real.sq_sqrt hB)

private lemma norm_comp_fst_add_comp_snd_sq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (α₁ : E₁ →L[ℝ] ℝ) (α₂ : E₂ →L[ℝ] ℝ) :
    ‖α₁.comp ((ContinuousLinearMap.fst ℝ E₁ E₂).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap) +
      α₂.comp ((ContinuousLinearMap.snd ℝ E₁ E₂).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap)‖ ^ 2 =
      ‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 := by
  set e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap
  set L₁ : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ := (ContinuousLinearMap.fst ℝ E₁ E₂).comp e
  set L₂ : WithLp 2 (E₁ × E₂) →L[ℝ] E₂ := (ContinuousLinearMap.snd ℝ E₁ E₂).comp e
  set M := Real.sqrt (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2); have hM : 0 ≤ M := Real.sqrt_nonneg _
  suffices h : ‖α₁.comp L₁ + α₂.comp L₂‖ = M by rw [h, Real.sq_sqrt (by positivity)]
  refine ContinuousLinearMap.opNorm_eq_of_bounds hM (fun q ↦ ?_) (fun N hN hNb ↦ ?_)
  · have hq : ‖L₁ q‖ ^ 2 + ‖L₂ q‖ ^ 2 = ‖q‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    have h1 : ‖(α₁.comp L₁ + α₂.comp L₂) q‖ ≤ ‖α₁‖ * ‖L₁ q‖ + ‖α₂‖ * ‖L₂ q‖ :=
      (norm_add_le _ _).trans (add_le_add (α₁.le_opNorm _) (α₂.le_opNorm _))
    have hcs : (‖α₁‖ * ‖L₁ q‖ + ‖α₂‖ * ‖L₂ q‖) ^ 2 ≤ (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2) * ‖q‖ ^ 2 := by
      rw [← hq]; nlinarith [sq_nonneg (‖α₁‖ * ‖L₂ q‖ - ‖α₂‖ * ‖L₁ q‖)]
    exact (h1.trans_eq (Real.sqrt_sq (by positivity)).symm).trans ((Real.sqrt_le_sqrt hcs).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg q)]))
  · have hunit : ∀ (v₁ : E₁) (v₂ : E₂), ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 →
        (α₁ v₁) ^ 2 + (α₂ v₂) ^ 2 ≤ N ^ 2 := fun v₁ v₂ hv₁ hv₂ ↦ by
      set S := (α₁ v₁) ^ 2 + (α₂ v₂) ^ 2
      set q : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (α₁ v₁ • v₁, α₂ v₂ • v₂)
      have hq_sq : ‖q‖ ^ 2 ≤ S := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖α₁ v₁ • v₁‖ ^ 2 + ‖α₂ v₂ • v₂‖ ^ 2 ≤ S
        rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
          sq_abs]
        linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv₁ (n := 2))
            (sq_nonneg (α₁ v₁)),
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv₂ (n := 2)) (sq_nonneg (α₂ v₂))]
      have hb := hNb q
      rw [show (α₁.comp L₁ + α₂.comp L₂) q = S by
        change α₁ (α₁ v₁ • v₁) + α₂ (α₂ v₂ • v₂) = S; simp only [map_smul, smul_eq_mul]; ring,
        Real.norm_of_nonneg (by positivity : 0 ≤ S)] at hb
      nlinarith [((pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hq_sq (sq_nonneg N))]
    have hα₁_v₂ : ∀ v₂ : E₂, ‖v₂‖ ≤ 1 → ‖α₁‖ ^ 2 + (α₂ v₂) ^ 2 ≤ N ^ 2 := fun v₂ hv₂ ↦ by
      have hN2 : (α₂ v₂) ^ 2 ≤ N ^ 2 := by simpa using hunit 0 v₂ (by simp) hv₂
      linarith [opNorm_sq_le_of_unit α₁ (sub_nonneg.mpr hN2) fun v₁ hv₁ ↦ by
        linarith [hunit v₁ v₂ hv₁ hv₂]]
    have hN2 : ‖α₁‖ ^ 2 ≤ N ^ 2 := by simpa using hα₁_v₂ 0 (by simp)
    have htot : M ^ 2 ≤ N ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith [opNorm_sq_le_of_unit α₂ (sub_nonneg.mpr hN2) fun v₂ hv₂ ↦ by
        linarith [hα₁_v₂ v₂ hv₂]]
    exact (Real.sqrt_sq hM).symm.trans_le ((Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq hN))

/-- **Tensor-product additivity of the Li–Yau differential Harnack inequality.** If `u₁` on `E₁`
and `u₂` on `E₂` satisfy `SatisfiesLiYauHarnackOn` on `(0, T]` with parameters `ν₁` and `ν₂`, then
`(t, p) ↦ u₁ t p.ofLp.1 * u₂ t p.ofLp.2` satisfies `SatisfiesLiYauHarnackOn` on
`WithLp 2 (E₁ × E₂)` with parameter `ν₁ + ν₂`. -/
theorem SatisfiesLiYauHarnackOn.tensor_mul {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {u₁ : ℝ → E₁ → ℝ} {u₂ : ℝ → E₂ → ℝ} {ν₁ ν₂ : ℝ}
    (hu₁ : SatisfiesLiYauHarnackOn u₁ T ν₁) (hu₂ : SatisfiesLiYauHarnackOn u₂ T ν₂) :
    SatisfiesLiYauHarnackOn
      (fun t (p : WithLp 2 (E₁ × E₂)) ↦ u₁ t p.ofLp.1 * u₂ t p.ofLp.2) T (ν₁ + ν₂) := by
  set e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap
  set L₁ : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ := (ContinuousLinearMap.fst ℝ E₁ E₂).comp e
  set L₂ : WithLp 2 (E₁ × E₂) →L[ℝ] E₂ := (ContinuousLinearMap.snd ℝ E₁ E₂).comp e
  have hcd₁ : ContDiffOn ℝ 1 (fun z : ℝ × WithLp 2 (E₁ × E₂) ↦ u₁ z.1 (L₁ z.2))
      (Ioc 0 T ×ˢ univ) :=
    hu₁.contDiffOn.comp (contDiff_fst.prodMk (L₁.contDiff.comp contDiff_snd)).contDiffOn
      fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hcd₂ : ContDiffOn ℝ 1 (fun z : ℝ × WithLp 2 (E₁ × E₂) ↦ u₂ z.1 (L₂ z.2))
      (Ioc 0 T ×ˢ univ) :=
    hu₂.contDiffOn.comp (contDiff_fst.prodMk (L₂.contDiff.comp contDiff_snd)).contDiffOn
      fun z hz ↦ ⟨hz.1, mem_univ _⟩
  refine ⟨(hcd₁.mul hcd₂).congr (fun _ _ ↦ rfl), fun t ht p ↦ ?_⟩
  have hp₁ := hu₁.pos ht p.ofLp.1
  have hp₂ := hu₂.pos ht p.ofLp.2
  obtain ⟨hx₁, ht₁⟩ := differentiable_slice_of_contDiffOn hu₁.contDiffOn ht p.ofLp.1
  obtain ⟨hx₂, ht₂⟩ := differentiable_slice_of_contDiffOn hu₂.contDiffOn ht p.ofLp.2
  refine ⟨mul_pos hp₁ hp₂, ?_⟩
  have hd₁ : HasFDerivAt (fun q : WithLp 2 (E₁ × E₂) ↦ u₁ t q.ofLp.1)
      ((fderiv ℝ (u₁ t) p.ofLp.1).comp L₁) p := hx₁.hasFDerivAt.comp p L₁.hasFDerivAt
  have hd₂ : HasFDerivAt (fun q : WithLp 2 (E₁ × E₂) ↦ u₂ t q.ofLp.2)
      ((fderiv ℝ (u₂ t) p.ofLp.2).comp L₂) p := hx₂.hasFDerivAt.comp p L₂.hasFDerivAt
  have hfd : ‖fderiv ℝ (fun q : WithLp 2 (E₁ × E₂) ↦ u₁ t q.ofLp.1 * u₂ t q.ofLp.2) p‖ ^ 2 =
      (u₂ t p.ofLp.2) ^ 2 * ‖fderiv ℝ (u₁ t) p.ofLp.1‖ ^ 2 +
        (u₁ t p.ofLp.1) ^ 2 * ‖fderiv ℝ (u₂ t) p.ofLp.2‖ ^ 2 := by
    rw [(hd₁.fun_mul hd₂).fderiv, show u₁ t p.ofLp.1 • (fderiv ℝ (u₂ t) p.ofLp.2).comp L₂ +
        u₂ t p.ofLp.2 • (fderiv ℝ (u₁ t) p.ofLp.1).comp L₁ =
      (u₂ t p.ofLp.2 • fderiv ℝ (u₁ t) p.ofLp.1).comp L₁ +
        (u₁ t p.ofLp.1 • fderiv ℝ (u₂ t) p.ofLp.2).comp L₂ from by ext q; simp [add_comm],
      norm_comp_fst_add_comp_snd_sq, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_of_nonneg hp₂.le, Real.norm_of_nonneg hp₁.le]
  have hdt : derivWithin (fun s ↦ u₁ s p.ofLp.1 * u₂ s p.ofLp.2) (Ioc 0 T) t =
      derivWithin (fun s ↦ u₁ s p.ofLp.1) (Ioc 0 T) t * u₂ t p.ofLp.2 +
        u₁ t p.ofLp.1 * derivWithin (fun s ↦ u₂ s p.ofLp.2) (Ioc 0 T) t :=
    (ht₁.hasDerivWithinAt.mul ht₂.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ioc 0 T t ht)
  rw [hfd, hdt, show ((u₂ t p.ofLp.2) ^ 2 * ‖fderiv ℝ (u₁ t) p.ofLp.1‖ ^ 2 +
        (u₁ t p.ofLp.1) ^ 2 * ‖fderiv ℝ (u₂ t) p.ofLp.2‖ ^ 2) -
      u₁ t p.ofLp.1 * u₂ t p.ofLp.2 *
        (derivWithin (fun s ↦ u₁ s p.ofLp.1) (Ioc 0 T) t * u₂ t p.ofLp.2 +
          u₁ t p.ofLp.1 * derivWithin (fun s ↦ u₂ s p.ofLp.2) (Ioc 0 T) t) =
      (u₂ t p.ofLp.2) ^ 2 *
        (‖fderiv ℝ (u₁ t) p.ofLp.1‖ ^ 2 -
          u₁ t p.ofLp.1 * derivWithin (fun s ↦ u₁ s p.ofLp.1) (Ioc 0 T) t) +
      (u₁ t p.ofLp.1) ^ 2 *
        (‖fderiv ℝ (u₂ t) p.ofLp.2‖ ^ 2 -
          u₂ t p.ofLp.2 * derivWithin (fun s ↦ u₂ s p.ofLp.2) (Ioc 0 T) t) by ring]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (hu₁.norm_fderiv_sq_sub_mul_derivWithin_le ht p.ofLp.1)
      (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (hu₂.norm_fderiv_sq_sub_mul_derivWithin_le ht p.ofLp.2)
      (sq_nonneg _))).trans_eq (by ring)

/-- **Exact Li–Yau differential Harnack saturation on the Euclidean heat kernel.** For every
`t > 0` and `x : EuclideanSpace ℝ ι`, `TauCeti.heatKernel` satisfies exact equality
`‖fderiv ℝ (heatKernel t) x‖ ^ 2 - heatKernel t x * deriv (fun s ↦ heatKernel s x) t =
((Fintype.card ι : ℝ) / (2 * t)) * heatKernel t x ^ 2`. -/
theorem norm_fderiv_heatKernel_sq_sub_mul_deriv {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (heatKernel t) x‖ ^ 2 - heatKernel t x * deriv (fun s ↦ heatKernel s x) t =
      ((Fintype.card ι : ℝ) / (2 * t)) * heatKernel t x ^ 2 := by
  have hK_eq : (heatKernel t : EuclideanSpace ℝ ι → ℝ) = fun z ↦
      (4 * Real.pi * t) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) *
        Real.exp (-(4 * t)⁻¹ * ‖z - 0‖ ^ 2) := by
    funext z; rw [heatKernel_apply, sub_zero]; congr 2; ring
  have hfd : fderiv ℝ (heatKernel t) x = (-(2 * t)⁻¹ * heatKernel t x) • innerSL ℝ x := by
    have hd := ((TauCeti.hasFDerivAt_exp_neg_mul_norm_sub_sq (4 * t)⁻¹ (0 : EuclideanSpace ℝ ι)
      x).const_mul ((4 * Real.pi * t) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2))).fderiv
    rw [← hK_eq] at hd
    exact hd.trans (by ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, sub_zero,
      heatKernel_apply]; rw [show -(4 * t)⁻¹ * ‖x‖ ^ 2 = -‖x‖ ^ 2 / (4 * t) by ring]; ring)
  rw [hfd, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, mul_pow, sq_abs,
    (hasDerivAt_heatKernel ht x).deriv, laplacian_heatKernel, finrank_euclideanSpace]; ring

/-- The Euclidean heat kernel `TauCeti.heatKernel` satisfies `SatisfiesLiYauHarnackOn` on `(0, T]`
with exact dimension parameter `Fintype.card ι`. -/
theorem satisfiesLiYauHarnackOn_heatKernel {ι : Type*} [Fintype ι] (T : ℝ) :
    SatisfiesLiYauHarnackOn (heatKernel : ℝ → EuclideanSpace ℝ ι → ℝ) T (Fintype.card ι) := by
  have ht_ne : ∀ p ∈ Ioc 0 T ×ˢ (univ : Set (EuclideanSpace ℝ ι)), p.1 ≠ 0 :=
    fun p hp ↦ hp.1.1.ne'
  have hpi : ∀ p ∈ Ioc 0 T ×ˢ (univ : Set (EuclideanSpace ℝ ι)), 4 * Real.pi * p.1 ≠ 0 :=
    fun p hp ↦ mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) (ht_ne p hp)
  have hcd : ContDiffOn ℝ 1
      (Function.uncurry (heatKernel : ℝ → EuclideanSpace ℝ ι → ℝ)) (Ioc 0 T ×ˢ univ) :=
    (((contDiff_const.mul contDiff_fst).contDiffOn.rpow_const_of_ne hpi).mul
      ((((contDiff_norm_sq ℝ).comp contDiff_snd).neg.contDiffOn.div
        (contDiff_const.mul contDiff_fst).contDiffOn
        fun p hp ↦ mul_ne_zero four_ne_zero (ht_ne p hp)).exp)).congr
      fun p _ ↦ heatKernel_apply p.1 p.2
  refine ⟨hcd, fun t ht x ↦ ⟨heatKernel_pos ht.1 x, ?_⟩⟩
  have hdw : derivWithin (fun s ↦ heatKernel s x) (Ioc 0 T) t =
      deriv (fun s ↦ heatKernel s x) t := by
    rw [(hasDerivAt_heatKernel ht.1 x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T t ht),
      (hasDerivAt_heatKernel ht.1 x).deriv]
  rw [hdw]
  exact (norm_fderiv_heatKernel_sq_sub_mul_deriv ht.1 x).le

private lemma hasDerivAt_rpow_const_of_ne_zero {t : ℝ} (ht : t ≠ 0) (p : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ p / t) t :=
  ((hasDerivAt_id t).rpow_const (Or.inl ht)).congr_deriv
    (by rw [id, Real.rpow_sub_one ht]; ring)

/-- On any nontrivial real inner product space `E` and horizon `T > 0`, there exists a smooth
spatially nonconstant positive profile satisfying `SatisfiesLiYauHarnackOn` (`ν ≥ 1`). -/
theorem exists_satisfiesLiYauHarnackOn [Nontrivial E] (hT : 0 < T) (hν : 1 ≤ ν) :
    ∃ u : ℝ → E → ℝ, ContDiffOn ℝ 1 (Function.uncurry u) (Ioc 0 T ×ˢ univ) ∧
      SatisfiesLiYauHarnackOn u T ν ∧ ∃ x y : E, u T x ≠ u T y := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E); set e : E := ‖e₀‖⁻¹ • e₀
  have he : ‖e‖ = 1 := norm_smul_inv_norm he₀
  set u : ℝ → E → ℝ := fun t x ↦ t ^ (-(1 : ℝ) / 2) * Real.exp (-⟪e, x⟫ ^ 2 / (4 * t))
  have ht_ne : ∀ p ∈ Ioc 0 T ×ˢ (univ : Set E), p.1 ≠ 0 := fun p hp ↦ hp.1.1.ne'
  have hcd : ContDiffOn ℝ 1 (Function.uncurry u) (Ioc 0 T ×ˢ univ) :=
    (contDiffOn_fst.rpow_const_of_ne ht_ne).mul
      (((((innerSL ℝ e).contDiff.comp contDiff_snd).pow 2).neg.contDiffOn.div
        (contDiff_const.mul contDiff_fst).contDiffOn
        fun p hp ↦ mul_ne_zero four_ne_zero (ht_ne p hp)).exp)
  have hly : SatisfiesLiYauHarnackOn u T ν := by
    refine SatisfiesLiYauHarnackOn.mono_param ⟨hcd, fun t ht x ↦ ?_⟩ hν
    have ht_pos : 0 < t := ht.1; refine ⟨by simp only [u]; positivity, ?_⟩
    have h1 : HasFDerivAt (fun y : E ↦ -⟪e, y⟫ ^ 2 / (4 * t))
        ((-⟪e, x⟫ / (2 * t)) • innerSL ℝ e) x := by
      rw [show (fun y : E ↦ -⟪e, y⟫ ^ 2 / (4 * t)) = fun y ↦ -(4 * t)⁻¹ * (innerSL ℝ e y) ^ 2
        from funext fun y ↦ by simp only [innerSL_apply_apply]; ring]
      exact ((((innerSL ℝ e).hasFDerivAt (x := x)).pow 2).const_mul (-(4 * t)⁻¹)).congr_fderiv
        (by ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul];
            push_cast; ring)
    have hx_d : HasFDerivAt (u t) ((-⟪e, x⟫ / (2 * t) * u t x) • innerSL ℝ e) x :=
      (h1.exp.const_mul (t ^ (-(1 : ℝ) / 2))).congr_fderiv
        (by ext v; simp only [u, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
    have hp := hasDerivAt_rpow_const_of_ne_zero ht_pos.ne' (-(1 : ℝ) / 2)
    have he_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-⟪e, x⟫ ^ 2 / (4 * s)))
        (Real.exp (-⟪e, x⟫ ^ 2 / (4 * t)) * (⟪e, x⟫ ^ 2 / (4 * t ^ 2))) t := by
      rw [show (fun s : ℝ ↦ Real.exp (-⟪e, x⟫ ^ 2 / (4 * s))) =
        fun s ↦ Real.exp ((-⟪e, x⟫ ^ 2 / 4) * s⁻¹) from funext fun s ↦ by congr 1; ring]
      exact (((hasDerivAt_inv ht_pos.ne').const_mul (-⟪e, x⟫ ^ 2 / 4)).exp).congr_deriv
        (by field_simp)
    have ht_d : HasDerivAt (fun s ↦ u s x)
        ((⟪e, x⟫ ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * u t x) t :=
      (hp.fun_mul he_d).congr_deriv (by simp only [u]; field_simp [ht_pos.ne']; ring)
    rw [hx_d.fderiv, norm_smul, innerSL_apply_norm, he, mul_one, Real.norm_eq_abs, sq_abs,
      ht_d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T t ht)]
    exact le_of_eq (by ring)
  refine ⟨u, hcd, hly, 0, e, fun heq ↦ ?_⟩
  simp only [u, inner_zero_right, real_inner_self_eq_norm_sq, he] at heq
  have h2 := congrArg (· * (4 * T))
    (Real.exp_injective (mul_left_cancel₀ (Real.rpow_pos_of_pos hT _).ne' heq))
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, zero_mul, one_pow,
    div_mul_cancel₀ _ (by positivity : (4 * T) ≠ 0)] at h2; linarith

/-- On any nontrivial real inner product space `E` and `T > 0`, there exists a smooth spatially
nonconstant strictly positive profile failing `SatisfiesLiYauHarnackOn u T ν` when `0 ≤ ν`. -/
theorem exists_pos_not_satisfiesLiYauHarnackOn [Nontrivial E] (hT : 0 < T) (hν : 0 ≤ ν) :
    ∃ u : ℝ → E → ℝ, ContDiffOn ℝ 1 (Function.uncurry u) (Ioc 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, 0 < u t x) ∧ (∃ x y : E, u T x ≠ u T y) ∧
      ¬ SatisfiesLiYauHarnackOn u T ν := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E); set p : ℝ := -(ν + 1)
  have ht_ne : ∀ q ∈ Ioc 0 T ×ˢ (univ : Set E), q.1 ≠ 0 := fun q hq ↦ hq.1.1.ne'
  have hcd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ t ^ p * Real.exp ⟪e₀, x⟫)
      (Ioc 0 T ×ˢ univ) :=
    (contDiffOn_fst.rpow_const_of_ne ht_ne).mul
      ((((innerSL ℝ e₀).contDiff.comp contDiff_snd).exp).contDiffOn)
  refine ⟨fun t x ↦ t ^ p * Real.exp ⟪e₀, x⟫, hcd, fun t ht _ ↦ by have := ht.1; positivity,
    ⟨0, e₀, fun heq ↦ he₀ <| inner_self_eq_zero.mp <| (Real.exp_injective <|
      mul_left_cancel₀ (Real.rpow_pos_of_pos hT p).ne' heq).symm.trans (inner_zero_right e₀)⟩,
    fun h ↦ ?_⟩
  have hpos := h.pos ⟨hT, le_rfl⟩ 0
  have hly := h.norm_fderiv_sq_sub_mul_derivWithin_le ⟨hT, le_rfl⟩ 0
  simp only [inner_zero_right, Real.exp_zero, mul_one] at hpos hly
  have hdt : derivWithin (fun s : ℝ ↦ s ^ p) (Ioc 0 T) T = p * T ^ p / T :=
    (hasDerivAt_rpow_const_of_ne_zero hT.ne' p).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ioc 0 T T ⟨hT, le_rfl⟩)
  rw [hdt] at hly
  have hle : ((ν + 1) / T) * (T ^ p) ^ 2 ≤ (ν / (2 * T)) * (T ^ p) ^ 2 := by
    linarith [sq_nonneg ‖fderiv ℝ (fun x ↦ T ^ p * Real.exp ⟪e₀, x⟫) 0‖,
      show ((ν + 1) / T) * (T ^ p) ^ 2 = -T ^ p * (p * T ^ p / T) by simp only [p]; ring]
  have hmul := mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right hle (sq_pos_of_pos hpos))
    (by positivity : 0 ≤ 2 * T)
  rw [div_mul_cancel₀ _ (by positivity), show (ν + 1) / T * (2 * T) = 2 * (ν + 1) by field_simp]
    at hmul; linarith

end LiYauDifferential

/-! ### Path-integrated Li–Yau parabolic Harnack inequality -/

section LiYauParabolicHarnack

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : ℝ → E → ℝ} {T ν t₁ t₂ : ℝ} {x₁ x₂ : E}

private lemma hasDerivAt_uncurry_comp_curve {s : ℝ} {γ : ℝ → E} {v : E}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (s, γ s)) (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun τ ↦ u τ (γ τ)) (deriv (fun τ ↦ u τ (γ s)) s + fderiv ℝ (u s) (γ s) v) s := by
  have h1 : HasDerivAt (fun τ ↦ (τ, γ τ)) (1, v) s :=
    (((hasDerivAt_id' s).hasFDerivAt.prodMk hγ.hasFDerivAt).hasDerivAt).congr_deriv (by simp)
  have h1_c : HasDerivAt (fun τ ↦ (τ, γ s)) (1, 0) s :=
    (((hasDerivAt_id' s).hasFDerivAt.prodMk
      (hasDerivAt_const s (γ s)).hasFDerivAt).hasDerivAt).congr_deriv (by simp)
  have ht : HasDerivAt (fun τ ↦ u τ (γ s)) (fderiv ℝ (Function.uncurry u) (s, γ s) (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry u) s hu.hasFDerivAt h1_c
  have hx : HasFDerivAt (u s)
      ((fderiv ℝ (Function.uncurry u) (s, γ s)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (γ s) :=
    HasFDerivAt.comp (g := Function.uncurry u) (γ s) hu.hasFDerivAt (hasFDerivAt_prodMk_right _ _)
  refine (HasFDerivAt.comp_hasDerivAt (l := Function.uncurry u) s hu.hasFDerivAt h1).congr_deriv ?_
  rw [ht.deriv, hx.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add]
  congr 1; ext <;> simp

private lemma liYau_curve_deriv_nonneg {s ν u₀ dt : ℝ} {α : E →L[ℝ] ℝ} {v : E}
    (hu₀ : 0 < u₀) (hly : ‖α‖ ^ 2 - u₀ * dt ≤ (ν / (2 * s)) * u₀ ^ 2) :
    0 ≤ (dt + α v) / u₀ + (ν / 2) * s⁻¹ + ‖v‖ ^ 2 / 4 := by
  have hly_div : ‖α‖ ^ 2 / u₀ ^ 2 - dt / u₀ ≤ ν / (2 * s) := by
    have hdiv := div_le_div_of_nonneg_right hly (sq_nonneg u₀)
    rwa [sub_div, show u₀ * dt / u₀ ^ 2 = dt / u₀ by field_simp [hu₀.ne'],
      mul_div_cancel_right₀ _ (sq_pos_of_pos hu₀).ne'] at hdiv
  have hαv_div : -(α v / u₀) ≤ (‖α‖ / u₀) * ‖v‖ := by
    have h1 := div_le_div_of_nonneg_right ((neg_le_abs _).trans (α.le_opNorm v)) hu₀.le
    rwa [neg_div, mul_div_right_comm] at h1
  have hexpand : (‖α‖ / u₀ - ‖v‖ / 2) ^ 2 =
      ‖α‖ ^ 2 / u₀ ^ 2 - (‖α‖ / u₀) * ‖v‖ + ‖v‖ ^ 2 / 4 := by
    field_simp [hu₀.ne']; ring
  linarith [sq_nonneg (‖α‖ / u₀ - ‖v‖ / 2),
    show (ν / 2) * s⁻¹ = ν / (2 * s) by ring, add_div dt (α v) u₀]

/-- **Path-integrated Li–Yau parabolic Harnack inequality.** Let `E` be a real inner product space
and `ν : ℝ`, and suppose `u : ℝ → E → ℝ` satisfies `SatisfiesLiYauHarnackOn u T ν`. Then for all
`0 < t₁ < t₂ ≤ T` and all `x₁ x₂ : E`,
`u t₁ x₁ ≤ u t₂ x₂ * (t₂ / t₁) ^ (ν / 2) * exp (‖x₂ - x₁‖ ^ 2 / (4 * (t₂ - t₁)))`. -/
theorem le_mul_rpow_div_mul_exp_of_satisfiesLiYauHarnackOn
    (hly : SatisfiesLiYauHarnackOn u T ν)
    (ht₁ : 0 < t₁) (htt : t₁ < t₂) (ht₂ : t₂ ≤ T) (x₁ x₂ : E) :
    u t₁ x₁ ≤ u t₂ x₂ * (t₂ / t₁) ^ (ν / 2) * Real.exp (‖x₂ - x₁‖ ^ 2 / (4 * (t₂ - t₁))) := by
  -- Step 1: Set up the affine space-time segment `γ` and auxiliary logarithmic function `G`.
  have hcd := hly.contDiffOn
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr htt; have ht₂_pos : 0 < t₂ := ht₁.trans htt
  set v : E := (t₂ - t₁)⁻¹ • (x₂ - x₁)
  set γ : ℝ → E := fun s ↦ x₁ + ((s - t₁) / (t₂ - t₁)) • (x₂ - x₁)
  have hγ_deriv : ∀ s, HasDerivAt γ v s := fun s ↦ by
    have hlin : HasDerivAt (fun τ ↦ (τ - t₁) / (t₂ - t₁)) (t₂ - t₁)⁻¹ s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s).sub_const t₁).div_const (t₂ - t₁)
    simpa [γ, v] using (hlin.smul_const (x₂ - x₁)).const_add x₁
  have hγ_cont : Continuous γ :=
    continuous_const.add (((continuous_id.sub continuous_const).div_const _).smul continuous_const)
  have hmem_Icc : ∀ s ∈ Icc t₁ t₂, s ∈ Ioc 0 T := fun s hs ↦ ⟨ht₁.trans_le hs.1, hs.2.trans ht₂⟩
  have hu_pos : ∀ s ∈ Icc t₁ t₂, 0 < u s (γ s) := fun s hs ↦ hly.pos (hmem_Icc s hs) (γ s)
  have hu_seg_cont : ContinuousOn (fun s ↦ u s (γ s)) (Icc t₁ t₂) :=
    hcd.continuousOn.comp (continuousOn_id.prodMk hγ_cont.continuousOn) fun s hs ↦
      ⟨hmem_Icc s hs, mem_univ _⟩
  set C : ℝ := ‖x₂ - x₁‖ ^ 2 / (4 * (t₂ - t₁) ^ 2)
  set G : ℝ → ℝ := fun s ↦ Real.log (u s (γ s)) + (ν / 2) * Real.log s + C * s
  have hG_cont : ContinuousOn G (Icc t₁ t₂) :=
    ((Real.continuousOn_log.comp hu_seg_cont fun s hs ↦ (hu_pos s hs).ne').add
      (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hs ↦
        (ht₁.trans_le hs.1).ne'))).add (continuousOn_const.mul continuousOn_id)
  -- Step 2: Establish monotonicity of `G` on `[t₁, t₂]` from the Li–Yau differential bound.
  have hG_mono : MonotoneOn G (Icc t₁ t₂) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ t₂)
      (f' := fun s ↦ (deriv (fun τ ↦ u τ (γ s)) s + fderiv ℝ (u s) (γ s) v) / u s (γ s) +
        (ν / 2) * s⁻¹ + C) hG_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs; have hs_pos : 0 < s := ht₁.trans hs.1
      have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (s, γ s) :=
        ((hcd.mono (prod_mono Ioo_subset_Ioc_self Subset.rfl)).contDiffAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds
            ⟨⟨hs_pos, hs.2.trans_le ht₂⟩, mem_univ _⟩)).differentiableAt one_ne_zero
      exact ((((hasDerivAt_uncurry_comp_curve hu_diff (hγ_deriv s)).log
        (hu_pos s (Ioo_subset_Icc_self hs)).ne').add
        ((Real.hasDerivAt_log hs_pos.ne').const_mul (ν / 2))).add
        (((hasDerivAt_id s).const_mul C).congr_deriv (mul_one C))).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hs_Ioo : s ∈ Ioo 0 T := ⟨ht₁.trans hs.1, hs.2.trans_le ht₂⟩
      have hC_eq : ‖v‖ ^ 2 / 4 = C := by
        simp only [C, v, norm_smul, norm_inv, Real.norm_of_nonneg hdt_pos.le, mul_pow, inv_pow]
        field_simp [hdt_pos.ne']
      rw [← hC_eq]
      exact liYau_curve_deriv_nonneg (hly.pos (Ioo_subset_Ioc_self hs_Ioo) (γ s))
        (hly.norm_fderiv_sq_sub_mul_deriv_le hs_Ioo (γ s))
  -- Step 3: Evaluate `G t₁ ≤ G t₂` and exponentiate.
  have hle_G : G t₁ ≤ G t₂ := hG_mono ⟨le_rfl, htt.le⟩ ⟨htt.le, le_rfl⟩ htt.le
  simp only [G, γ, sub_self, zero_div, zero_smul, add_zero, div_self hdt_pos.ne', one_smul,
    add_sub_cancel] at hle_G
  have hlog_div : (ν / 2) * Real.log t₂ - (ν / 2) * Real.log t₁ =
      Real.log ((t₂ / t₁) ^ (ν / 2)) := by
    rw [Real.log_rpow (div_pos ht₂_pos ht₁), Real.log_div ht₂_pos.ne' ht₁.ne']; ring
  have hC_sub : C * t₂ - C * t₁ = ‖x₂ - x₁‖ ^ 2 / (4 * (t₂ - t₁)) := by
    simp only [C]; field_simp [hdt_pos.ne']
  have hexp := Real.exp_le_exp.mpr (by linarith : Real.log (u t₁ x₁) ≤
    Real.log (u t₂ x₂) + Real.log ((t₂ / t₁) ^ (ν / 2)) + ‖x₂ - x₁‖ ^ 2 / (4 * (t₂ - t₁)))
  rwa [Real.exp_log (hly.pos ⟨ht₁, htt.le.trans ht₂⟩ x₁), Real.exp_add, Real.exp_add,
    Real.exp_log (hly.pos ⟨ht₂_pos, ht₂⟩ x₂),
    Real.exp_log (Real.rpow_pos_of_pos (div_pos ht₂_pos ht₁) _)] at hexp

/-- Same-point time-monotonicity corollary of the Li–Yau parabolic Harnack inequality (`x₁ = x₂`,
allowing `t₁ ≤ t₂`): for `0 < t₁ ≤ t₂ ≤ T`, `u t₁ x ≤ u t₂ x * (t₂ / t₁) ^ (ν / 2)`. -/
theorem le_mul_rpow_div_of_satisfiesLiYauHarnackOn
    (hly : SatisfiesLiYauHarnackOn u T ν) (ht₁ : 0 < t₁) (htt : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) (x : E) :
    u t₁ x ≤ u t₂ x * (t₂ / t₁) ^ (ν / 2) := by
  rcases htt.eq_or_lt with rfl | hlt
  · rw [div_self ht₁.ne', Real.one_rpow, mul_one]
  · simpa using le_mul_rpow_div_mul_exp_of_satisfiesLiYauHarnackOn hly ht₁ hlt ht₂ x x

end LiYauParabolicHarnack

end PaperLib.Analysis.PDE

end

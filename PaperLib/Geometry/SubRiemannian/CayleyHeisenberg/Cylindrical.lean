/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Cylindrical Coordinates, Null Subsets, and Polar Haar Integration on CR Heisenberg Groups

This module develops the real Euclidean orthonormal basis and product-measure disintegration on
the $(2n + 1)$-dimensional CR Heisenberg group `CRHeisenberg n`, establishes exact Haar nullity
of vertical hyperplanes, horizontal spheres, horizontal fibers, and Korányi spheres, constructs
cylindrical polar integration formulas in horizontal norm and vertical coordinate, and provides a
Lebesgue change-of-variables API on `CRHeisenberg n` for translations, inversion, and anisotropic
Carnot dilations.

## Main definitions

- `CRHeisenberg.realOrthonormalBasis`: canonical real orthonormal basis of
  $\mathbb{C}^n \cong \mathbb{R}^{2n}$ indexed by `Fin n ⊕ Fin n`.
- `CRHeisenberg.horizSphereVolume`: horizontal unit sphere surface mass $|S^{2n-1}|$ in `ℝ≥0∞`.

## Main results

- `CRHeisenberg.finrank_euclideanSpace_complex`,
  `CRHeisenberg.measurePreserving_homeomorphProd_volume`,
  `CRHeisenberg.map_homeomorphProd_haarMeasure`,
  `CRHeisenberg.measurePreserving_homeomorphProd_symm`: real dimension $2n$ of $\mathbb{C}^n$ and
  measure-preserving product identification
  $\mu_{\mathbb{H}^n} \cong \lambda^{2n} \otimes \lambda^1$.
- `CRHeisenberg.lintegral_eq_prod_horiz_vert`, `CRHeisenberg.lintegral_eq_prod_vert_horiz`,
  `CRHeisenberg.setLIntegral_horiz_vert`, `CRHeisenberg.haarMeasure_prod_set`: Tonelli product
  disintegration and product-set Haar volume formulas on `CRHeisenberg n`.
- `CRHeisenberg.haarMeasure_vert_eq_zero`, `CRHeisenberg.haarMeasure_horizSphere_eq_zero`,
  `CRHeisenberg.haarMeasure_horiz_eq_zero`, `CRHeisenberg.haarMeasure_sphere_eq_zero`,
  `CRHeisenberg.haarMeasure_ball_eq_closedBall`, `CRHeisenberg.ae_ne`,
  `CRHeisenberg.ae_horiz_ne`: exact Haar-null geometric slices, Korányi sphere nullity,
  open/closed Korányi ball volume equality, and almost-everywhere separation.
- `CRHeisenberg.horizSphereVolume_eq_ofReal`, `CRHeisenberg.volume_horiz_ball`,
  `CRHeisenberg.lintegral_radial_horiz`, `CRHeisenberg.lintegral_radial_horiz_univ`,
  `CRHeisenberg.setLIntegral_radial_horiz_vert`, `CRHeisenberg.lintegral_radial_horiz_vert`:
  horizontal spherical surface mass $|S^{2n-1}|$ and cylindrical polar integration on
  $\mathbb{C}^n$ and $\mathbb{H}^n$.
- `CRHeisenberg.lintegral_comp_mul_left`, `CRHeisenberg.setLIntegral_comp_mul_left`,
  `CRHeisenberg.setLIntegral_preimage_mul_left`, `CRHeisenberg.lintegral_comp_mul_right`,
  `CRHeisenberg.setLIntegral_comp_mul_right`, `CRHeisenberg.setLIntegral_preimage_mul_right`,
  `CRHeisenberg.lintegral_comp_inv`, `CRHeisenberg.setLIntegral_comp_inv`,
  `CRHeisenberg.setLIntegral_preimage_inv`, `CRHeisenberg.lintegral_comp_dilation`,
  `CRHeisenberg.setLIntegral_image_dilation`: bi-invariant translation, inversion, and Carnot
  dilation change-of-variables formulas for Lebesgue integrals on `CRHeisenberg n`.

## References

- G. B. Folland and E. M. Stein, *Estimates for the $\bar\partial_b$ complex and analysis on the
  Heisenberg group*, Comm. Pure Appl. Math. 27 (1974), 429–522,
  `doi:10.1002/cpa.3160270403`.
- G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Princeton University Press,
  1982, `doi:10.1515/9780691222455`.
- D. Jerison and J. M. Lee, *Extremals for the Sobolev inequality on the Heisenberg group and the
  CR Yamabe problem*, J. Amer. Math. Soc. 1 (1988), 1–13, `doi:10.1090/s0894-0347-1988-0924699-9`.
- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, `doi:10.1515/9781400883929`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace CRHeisenberg

/-! ### Real Orthonormal Basis on $\mathbb{C}^n$ and Product Measure Equivalence -/

section RealBasisAndProduct

/-- Canonical real orthonormal basis of `EuclideanSpace ℂ (Fin n)` indexed by `Fin n ⊕ Fin n`,
sending `Sum.inl j` to the real unit vector `EuclideanSpace.single j 1` and `Sum.inr j` to the
imaginary unit vector `EuclideanSpace.single j Complex.I`, with coordinate representation
`(z j).re` on `Sum.inl j` and `(z j).im` on `Sum.inr j`. -/
@[expose] noncomputable def realOrthonormalBasis (n : ℕ) :
    OrthonormalBasis (Fin n ⊕ Fin n) ℝ (EuclideanSpace ℂ (Fin n)) :=
  OrthonormalBasis.ofRepr
    { toFun z := WithLp.toLp 2 (Sum.elim (fun j ↦ (z j).re) (fun j ↦ (z j).im))
      invFun u := WithLp.toLp 2 fun j ↦ ⟨u (Sum.inl j), u (Sum.inr j)⟩
      left_inv z := by
        ext j
        apply Complex.ext <;> rfl
      right_inv u := by
        ext idx
        rcases idx with j | j <;> rfl
      map_add' z w := by
        ext idx
        rcases idx with j | j <;> rfl
      map_smul' c z := by
        ext idx
        rcases idx with j | j <;> simp [Complex.real_smul]
      norm_map' z := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change (z j).re ^ 2 + (z j).im ^ 2 = _
        ring }

/-- The `Sum.inl j` coordinate of `z` in `realOrthonormalBasis n` is `(z j).re`. -/
@[simp, grind =]
theorem realOrthonormalBasis_repr_inl {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (realOrthonormalBasis n).repr z (Sum.inl j) = (z j).re := rfl

/-- The `Sum.inr j` coordinate of `z` in `realOrthonormalBasis n` is `(z j).im`. -/
@[simp, grind =]
theorem realOrthonormalBasis_repr_inr {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (realOrthonormalBasis n).repr z (Sum.inr j) = (z j).im := rfl

/-- Evaluating `(realOrthonormalBasis n).repr.symm u` at index `j` pairs its real and imaginary
coordinates `u (Sum.inl j)` and `u (Sum.inr j)`. -/
@[simp, grind =]
theorem realOrthonormalBasis_repr_symm_apply {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (j : Fin n) :
    (realOrthonormalBasis n).repr.symm u j = ⟨u (Sum.inl j), u (Sum.inr j)⟩ := rfl

/-- The `Sum.inl j` basis vector of `realOrthonormalBasis n` is `EuclideanSpace.single j 1`. -/
@[simp, grind =]
theorem realOrthonormalBasis_inl {n : ℕ} (j : Fin n) :
    realOrthonormalBasis n (Sum.inl j) = EuclideanSpace.single j (1 : ℂ) := by
  apply (realOrthonormalBasis n).repr.injective
  ext idx
  rcases idx with k | k
  · rw [(realOrthonormalBasis n).repr_self, realOrthonormalBasis_repr_inl]
    by_cases h : k = j <;> simp [PiLp.single_apply, h]
  · rw [(realOrthonormalBasis n).repr_self, realOrthonormalBasis_repr_inr]
    by_cases h : k = j <;> simp [PiLp.single_apply, h]

/-- The `Sum.inr j` basis vector of `realOrthonormalBasis n` is
`EuclideanSpace.single j Complex.I`. -/
@[simp, grind =]
theorem realOrthonormalBasis_inr {n : ℕ} (j : Fin n) :
    realOrthonormalBasis n (Sum.inr j) = EuclideanSpace.single j Complex.I := by
  apply (realOrthonormalBasis n).repr.injective
  ext idx
  rcases idx with k | k
  · rw [(realOrthonormalBasis n).repr_self, realOrthonormalBasis_repr_inl]
    by_cases h : k = j <;> simp [PiLp.single_apply, h]
  · rw [(realOrthonormalBasis n).repr_self, realOrthonormalBasis_repr_inr]
    by_cases h : k = j <;> simp [PiLp.single_apply, h]

/-- Evaluation formula for `CRHeisenberg.realOrthonormalBasis` on `Fin n ⊕ Fin n`. -/
theorem realOrthonormalBasis_def (n : ℕ) (idx : Fin n ⊕ Fin n) :
    realOrthonormalBasis n idx =
      Sum.elim (fun j ↦ EuclideanSpace.single j (1 : ℂ))
        (fun j ↦ EuclideanSpace.single j Complex.I) idx := by
  rcases idx with j | j <;> simp

/-- The real dimension of `EuclideanSpace ℂ (Fin n)` is `2 * n`. -/
theorem finrank_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [Module.finrank_eq_card_basis (realOrthonormalBasis n).toBasis, Fintype.card_sum,
    Fintype.card_fin, two_mul]

/-- The coordinate homeomorphism `homeomorphProd n : CRHeisenberg n ≃ₜ EuclideanSpace ℂ (Fin n) × ℝ`
is measure-preserving from bi-invariant `HomogeneousGroup.haarMeasure` to product `volume`. -/
theorem measurePreserving_homeomorphProd_volume (n : ℕ) :
    MeasurePreserving (homeomorphProd n)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)) := by
  have he₁ : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (coordIdxEquiv n)).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)))
      (volume : Measure (Fin (2 * n + 1) → ℝ))
      (volume : Measure ((Fin n ⊕ Fin n → ℝ) × (Unit → ℝ))) :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (coordIdxEquiv n)).symm.trans
      (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ))
  have he₂ : MeasurePreserving
      (Prod.map (⇑(realOrthonormalBasis n).repr.symm ∘ @WithLp.toLp 2 (Fin n ⊕ Fin n → ℝ))
        (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)))
      (volume : Measure ((Fin n ⊕ Fin n → ℝ) × (Unit → ℝ)))
      (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)) :=
    ((realOrthonormalBasis n).measurePreserving_repr_symm.comp
      (PiLp.volume_preserving_toLp (Fin n ⊕ Fin n))).prod
      (volume_preserving_piUnique (fun _ : Unit ↦ ℝ))
  have hcomp := he₂.comp he₁
  have hfun : (Prod.map (⇑(realOrthonormalBasis n).repr.symm ∘ @WithLp.toLp 2 (Fin n ⊕ Fin n → ℝ))
      (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)) ∘
      ⇑((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (coordIdxEquiv n)).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)))) =
      homeomorphProd n ∘ (coords n).symm := by
    funext u
    refine Prod.ext ?_ ?_
    · ext j
      simp only [Function.comp_apply, Prod.map_fst, realOrthonormalBasis_repr_symm_apply,
        homeomorphProd_apply, coords_symm_horiz]
      rfl
    · simp only [Function.comp_apply, Prod.map_snd, homeomorphProd_apply, coords_symm_vert]
      rfl
  refine ⟨(homeomorphProd n).continuous.measurable, ?_⟩
  rw [HomogeneousGroup.haarMeasure_def,
    show HomogeneousGroup.coords (G := CRHeisenberg n) = coords n from rfl,
    Measure.map_map (homeomorphProd n).continuous.measurable (coords n).symm.continuous.measurable,
    ← hfun]
  exact hcomp.map_eq

/-- Pushing forward `HomogeneousGroup.haarMeasure (CRHeisenberg n)` along `homeomorphProd n` yields
the product of Lebesgue `volume` on `EuclideanSpace ℂ (Fin n)` with Lebesgue `volume` on `ℝ`. -/
theorem map_homeomorphProd_haarMeasure (n : ℕ) :
    Measure.map (homeomorphProd n) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      (volume : Measure (EuclideanSpace ℂ (Fin n))).prod volume :=
  (measurePreserving_homeomorphProd_volume n).map_eq.trans (Measure.volume_eq_prod _ _)

/-- The inverse coordinate homeomorphism `(homeomorphProd n).symm` is measure-preserving from
product `volume` on `EuclideanSpace ℂ (Fin n) × ℝ` to `HomogeneousGroup.haarMeasure`. -/
theorem measurePreserving_homeomorphProd_symm (n : ℕ) :
    MeasurePreserving (homeomorphProd n).symm
      (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  have he : MeasurePreserving (homeomorphProd n).toMeasurableEquiv
      (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)) := measurePreserving_homeomorphProd_volume n
  exact he.symm

variable {n : ℕ}

/-- Tonelli disintegration of a nonnegative measurable integral on `CRHeisenberg n` into an outer
horizontal integral over `EuclideanSpace ℂ (Fin n)` and an inner vertical integral over `ℝ`. -/
theorem lintegral_eq_prod_horiz_vert {f : CRHeisenberg n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ : CRHeisenberg n, f ξ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ z : EuclideanSpace ℂ (Fin n), ∫⁻ t : ℝ, f ⟨z, t⟩ := by
  let e := (homeomorphProd n).toMeasurableEquiv
  have he : MeasurePreserving e.symm (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := measurePreserving_homeomorphProd_symm n
  rw [← he.map_eq, lintegral_map_equiv f e.symm, Measure.volume_eq_prod,
    lintegral_prod (fun a ↦ f (e.symm a)) (hf.comp e.symm.measurable).aemeasurable]
  rfl

/-- Tonelli disintegration of a nonnegative measurable integral on `CRHeisenberg n` into an outer
vertical integral over `ℝ` and an inner horizontal integral over `EuclideanSpace ℂ (Fin n)`. -/
theorem lintegral_eq_prod_vert_horiz {f : CRHeisenberg n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ : CRHeisenberg n, f ξ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ t : ℝ, ∫⁻ z : EuclideanSpace ℂ (Fin n), f ⟨z, t⟩ := by
  let e := (homeomorphProd n).toMeasurableEquiv
  have he : MeasurePreserving e.symm (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := measurePreserving_homeomorphProd_symm n
  rw [← he.map_eq, lintegral_map_equiv f e.symm, Measure.volume_eq_prod,
    lintegral_prod_symm' (fun a ↦ f (e.symm a)) (hf.comp e.symm.measurable)]
  rfl

/-- Set Lebesgue integral over a horizontal-vertical product set
`{ξ : CRHeisenberg n | ξ.horiz ∈ A ∧ ξ.vert ∈ B}` disintegrates as an iterated set integral over
`A` and `B`. -/
theorem setLIntegral_horiz_vert {A : Set (EuclideanSpace ℂ (Fin n))} {B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : CRHeisenberg n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ in {ξ : CRHeisenberg n | ξ.horiz ∈ A ∧ ξ.vert ∈ B}, f ξ
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ z in A, ∫⁻ t in B, f ⟨z, t⟩ := by
  let e := (homeomorphProd n).toMeasurableEquiv
  have hpre : {ξ : CRHeisenberg n | ξ.horiz ∈ A ∧ ξ.vert ∈ B} = e ⁻¹' (A ×ˢ B) := rfl
  have he : MeasurePreserving e (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod volume) :=
    ⟨e.measurable, map_homeomorphProd_haarMeasure n⟩
  have hfg : ∀ ξ : CRHeisenberg n, f ξ = (f ∘ e.symm) (e ξ) := fun ξ ↦ rfl
  simp_rw [hpre, hfg]
  rw [he.setLIntegral_comp_preimage (hA.prod hB) (hf.comp e.symm.measurable),
    ← Measure.prod_restrict, lintegral_prod _ (hf.comp e.symm.measurable).aemeasurable]
  rfl

/-- Exact Haar measure of a horizontal-vertical product subset
`{ξ : CRHeisenberg n | ξ.horiz ∈ A ∧ ξ.vert ∈ B}` equals `volume A * volume B`. -/
theorem haarMeasure_prod_set (A : Set (EuclideanSpace ℂ (Fin n))) (B : Set ℝ) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n)
        {ξ : CRHeisenberg n | ξ.horiz ∈ A ∧ ξ.vert ∈ B} =
      volume A * volume B := by
  let e := (homeomorphProd n).toMeasurableEquiv
  have hpre : {ξ : CRHeisenberg n | ξ.horiz ∈ A ∧ ξ.vert ∈ B} = e ⁻¹' (A ×ˢ B) := rfl
  rw [hpre, ← e.map_apply, show (e : CRHeisenberg n → _) = homeomorphProd n from rfl,
    map_homeomorphProd_haarMeasure, Measure.prod_prod]

end RealBasisAndProduct

/-! ### Exact Null Subsets, Korányi Spheres, and Ball Closure Volume -/

section NullSubsets

/-- Every fixed-height vertical hyperplane `{ξ : CRHeisenberg n | ξ.vert = t₀}` has Haar measure
zero. -/
theorem haarMeasure_vert_eq_zero (n : ℕ) (t₀ : ℝ) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) {ξ | ξ.vert = t₀} = 0 := by
  have hset : {ξ : CRHeisenberg n | ξ.vert = t₀} =
      {ξ : CRHeisenberg n | ξ.horiz ∈ (Set.univ : Set (EuclideanSpace ℂ (Fin n))) ∧
        ξ.vert ∈ ({t₀} : Set ℝ)} := by
    ext ξ
    simp
  rw [hset, haarMeasure_prod_set, measure_singleton, mul_zero]

/-- Every Korányi metric sphere `Metric.sphere p r` in `CRHeisenberg n` has Haar measure zero for
all `n : ℕ` and `r : ℝ`. -/
theorem haarMeasure_sphere_eq_zero (n : ℕ) (p : CRHeisenberg n) (r : ℝ) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.sphere p r) = 0 := by
  have hleft : Metric.sphere p r =
      (fun q : CRHeisenberg n ↦ p⁻¹ * q) ⁻¹' Metric.sphere (1 : CRHeisenberg n) r := by
    ext q
    simp [Metric.mem_sphere, dist_def]
  rw [hleft, measure_preimage_mul]
  have hmeas : MeasurableSet (Metric.sphere (1 : CRHeisenberg n) r) :=
    Metric.isClosed_sphere.measurableSet
  rw [← lintegral_indicator_one hmeas,
    show (1 : CRHeisenberg n → ℝ≥0∞) = fun _ ↦ 1 from rfl,
    lintegral_eq_prod_horiz_vert (measurable_const.indicator hmeas)]
  have hslice : ∀ z : EuclideanSpace ℂ (Fin n),
      (∫⁻ t : ℝ, (Metric.sphere (1 : CRHeisenberg n) r).indicator (fun _ ↦ 1) ⟨z, t⟩) = 0 :=
    fun z ↦ by
      let S : Set ℝ := {t : ℝ | (⟨z, t⟩ : CRHeisenberg n) ∈ Metric.sphere (1 : CRHeisenberg n) r}
      have hSm : MeasurableSet S :=
        hmeas.preimage ((homeomorphProd n).symm.continuous.comp
          (continuous_const.prodMk continuous_id)).measurable
      have hind : (fun t : ℝ ↦
          (Metric.sphere (1 : CRHeisenberg n) r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ⟨z, t⟩) =
          S.indicator 1 := rfl
      rw [hind, lintegral_indicator_one hSm]
      let rad := √(r ^ 4 - ‖z‖ ^ 4)
      have hsub : S ⊆ ({rad, -rad} : Set ℝ) := by
        intro t ht
        have hk : koranyiNorm (⟨z, t⟩ : CRHeisenberg n) = r := by
          simpa [S, Metric.mem_sphere] using ht
        rw [koranyiNorm_def] at hk
        have hsq1 : √(‖z‖ ^ 4 + t ^ 2) = r ^ 2 := by
          have h := congrArg (· ^ 2) hk
          dsimp only at h
          rwa [Real.sq_sqrt (Real.sqrt_nonneg _)] at h
        have hsq2 : ‖z‖ ^ 4 + t ^ 2 = r ^ 4 := by
          have h := congrArg (· ^ 2) hsq1
          rw [Real.sq_sqrt (by positivity)] at h
          linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring]
        have ht2 : t ^ 2 = rad ^ 2 := by
          have hnonneg : 0 ≤ r ^ 4 - ‖z‖ ^ 4 := by linarith [sq_nonneg t]
          rw [Real.sq_sqrt hnonneg]
          linarith
        exact sq_eq_sq_iff_eq_or_eq_neg.mp ht2
      exact nonpos_iff_eq_zero.mp
        ((measure_mono hsub).trans_eq (((Set.finite_singleton (-rad)).insert rad).measure_zero _))
  simp [hslice]

/-- Open and closed Korányi balls of any center `p` and radius `r` have identical Haar measure on
`CRHeisenberg n`. -/
theorem haarMeasure_ball_eq_closedBall (n : ℕ) (p : CRHeisenberg n) (r : ℝ) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball p r) =
      HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.closedBall p r) := by
  refine le_antisymm (measure_mono Metric.ball_subset_closedBall) ?_
  rw [← Metric.ball_union_sphere]
  exact (measure_union_le _ _).trans_eq (by rw [haarMeasure_sphere_eq_zero, add_zero])

/-- For any `n : ℕ` and `ξ : CRHeisenberg n`, Haar-almost every `ξ'` satisfies `ξ' ≠ ξ`. -/
theorem ae_ne (n : ℕ) (ξ : CRHeisenberg n) :
    ∀ᵐ ξ' ∂HomogeneousGroup.haarMeasure (CRHeisenberg n), ξ' ≠ ξ := by
  rw [ae_iff]
  simpa [Metric.sphere_zero] using haarMeasure_sphere_eq_zero n ξ 0

variable {n : ℕ}

private lemma nontrivial_euclideanSpace_complex [NeZero n] :
    Nontrivial (EuclideanSpace ℂ (Fin n)) :=
  Module.nontrivial_of_finrank_pos
    (by rw [finrank_euclideanSpace_complex]; exact Nat.mul_pos zero_lt_two (NeZero.pos n))

/-- For `n ≥ 1`, every cylindrical horizontal sphere `{ξ : CRHeisenberg n | dist ξ.horiz z₀ = r}`
has Haar measure zero. -/
theorem haarMeasure_horizSphere_eq_zero [NeZero n] (z₀ : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) {ξ | dist ξ.horiz z₀ = r} = 0 := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex
  have hset : {ξ : CRHeisenberg n | dist ξ.horiz z₀ = r} =
      {ξ : CRHeisenberg n | ξ.horiz ∈ Metric.sphere z₀ r ∧ ξ.vert ∈ (Set.univ : Set ℝ)} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Metric.mem_sphere, Set.mem_univ, and_true]
  rw [hset, haarMeasure_prod_set, Measure.addHaar_sphere, zero_mul]

/-- For `n ≥ 1`, every vertical line fiber `{ξ : CRHeisenberg n | ξ.horiz = z₀}` has Haar measure
zero. -/
theorem haarMeasure_horiz_eq_zero [NeZero n] (z₀ : EuclideanSpace ℂ (Fin n)) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) {ξ | ξ.horiz = z₀} = 0 := by
  simpa using haarMeasure_horizSphere_eq_zero z₀ 0

/-- For `n ≥ 1` and any `ξ : CRHeisenberg n`, Haar-almost every `ξ'` satisfies
`ξ'.horiz ≠ ξ.horiz`. -/
theorem ae_horiz_ne [NeZero n] (ξ : CRHeisenberg n) :
    ∀ᵐ ξ' ∂HomogeneousGroup.haarMeasure (CRHeisenberg n), ξ'.horiz ≠ ξ.horiz := by
  rw [ae_iff]
  simpa using haarMeasure_horiz_eq_zero ξ.horiz

end NullSubsets

/-! ### Horizontal Spherical Surface Mass and Cylindrical Polar Integration -/

section CylindricalPolar

/-- Total spherical surface mass `(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere Set.univ`
of the unit sphere $S^{2n-1} \subset \mathbb{C}^n$ in `ℝ≥0∞`. -/
@[expose] noncomputable def horizSphereVolume (n : ℕ) : ℝ≥0∞ :=
  (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere Set.univ

/-- Definitional unfolding of `CRHeisenberg.horizSphereVolume`. -/
theorem horizSphereVolume_def (n : ℕ) :
    horizSphereVolume n = (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere Set.univ := rfl

/-- In complex dimension `0`, the horizontal sphere surface mass vanishes. -/
@[simp, grind =]
theorem horizSphereVolume_zero : horizSphereVolume 0 = 0 := by
  rw [horizSphereVolume_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_complex]
  simp [Real.Gamma_zero]

/-- `horizSphereVolume n` is always finite. -/
theorem horizSphereVolume_lt_top (n : ℕ) : horizSphereVolume n < ⊤ := by
  rw [horizSphereVolume_def]
  exact measure_lt_top _ _

/-- `horizSphereVolume n` is never `⊤`. -/
@[simp]
theorem horizSphereVolume_ne_top (n : ℕ) : horizSphereVolume n ≠ ⊤ :=
  (horizSphereVolume_lt_top n).ne

variable {n : ℕ}

/-- For `n ≥ 1`, `horizSphereVolume n` equals
`ENNReal.ofReal (TauCeti.roundSphereVolume (2 * n - 1))`, the $(2n - 1)$-dimensional Euclidean
Hausdorff area of $S^{2n-1}$. -/
theorem horizSphereVolume_eq_ofReal [NeZero n] :
    horizSphereVolume n = ENNReal.ofReal (TauCeti.roundSphereVolume (2 * n - 1)) := by
  have hn : 1 ≤ 2 * n := by
    have := NeZero.pos n
    omega
  rw [horizSphereVolume_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_complex,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hcast : (((2 * n - 1 : ℕ) : ℝ) + 1) = ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  rw [hcast]

/-- For `n ≥ 1`, `horizSphereVolume n` is strictly positive. -/
theorem horizSphereVolume_pos [NeZero n] : 0 < horizSphereVolume n := by
  rw [horizSphereVolume_eq_ofReal, ENNReal.ofReal_pos]
  exact TauCeti.roundSphereVolume_pos (2 * n - 1)

/-- For `n ≥ 1`, `horizSphereVolume n` is nonzero. -/
@[simp]
theorem horizSphereVolume_ne_zero [NeZero n] : horizSphereVolume n ≠ 0 :=
  (horizSphereVolume_pos (n := n)).ne'

/-- Exact volume scaling of horizontal Euclidean balls in `EuclideanSpace ℂ (Fin n)` for `n ≥ 1`
and `r ≥ 0`. -/
theorem volume_horiz_ball [NeZero n] {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℂ (Fin n)))
        (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r) =
      ENNReal.ofReal (r ^ (2 * n)) *
        volume (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex
  rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℂ (Fin n)) hr,
    finrank_euclideanSpace_complex]

/-- Polar integration on `EuclideanSpace ℂ (Fin n)` (`n ≥ 1`) over radially defined shells
`{z | ‖z‖ ∈ A}`:
$$\int_{\{\|z\| \in A\}} g(\|z\|)\,dz
  = |S^{2n-1}| \int_{A \cap (0, \infty)} r^{2n - 1} g(r)\,dr.$$ -/
theorem lintegral_radial_horiz [NeZero n] {A : Set ℝ} (hA : MeasurableSet A)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in {z : EuclideanSpace ℂ (Fin n) | ‖z‖ ∈ A}, g ‖z‖ =
      horizSphereVolume n *
        ∫⁻ r in A ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n - 1)) * g r := by
  let E := EuclideanSpace ℂ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace_complex
  let F : ℝ → ℝ≥0∞ := A.indicator g
  have hF : Measurable F := hg.indicator hA
  have hS : MeasurableSet {z : E | ‖z‖ ∈ A} := hA.preimage continuous_norm.measurable
  have hind : ({z : E | ‖z‖ ∈ A}).indicator (fun z : E ↦ g ‖z‖) = fun z : E ↦ F ‖z‖ := by
    ext z
    by_cases hz : ‖z‖ ∈ A <;> simp [F, hz]
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hpolar : ∫⁻ z : ({0}ᶜ : Set E), F ‖z.1‖ ∂(volume.comap Subtype.val) =
      ∫⁻ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ), F p.2.1
        ∂((volume : Measure E).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ F p.2.1)
    simpa [homeomorphUnitSphereProd_apply_snd_coe] using hcomp
  calc ∫⁻ z in {z : E | ‖z‖ ∈ A}, g ‖z‖
    _ = ∫⁻ z : E, F ‖z‖ := by rw [← lintegral_indicator hS, hind]
    _ = ∫⁻ z in ({0}ᶜ : Set E), F ‖z‖ := by rw [restrict_compl_singleton]
    _ = ∫⁻ z : ({0}ᶜ : Set E), F ‖z.1‖ ∂(volume.comap Subtype.val) :=
        (lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl (fun z : E ↦ F ‖z‖)).symm
    _ = ∫⁻ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ), 1 * F p.2.1
          ∂((volume : Measure E).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
        simp_rw [one_mul]
        exact hpolar
    _ = horizSphereVolume n *
          ∫⁻ r : Set.Ioi (0 : ℝ), F r.1 ∂Measure.volumeIoiPow (2 * n - 1) := by
        rw [lintegral_prod_mul (f := fun _ ↦ 1) (g := fun r : Set.Ioi (0 : ℝ) ↦ F r.1)
          measurable_const.aemeasurable (hF.comp measurable_subtype_coe).aemeasurable,
          finrank_euclideanSpace_complex, lintegral_const, one_mul, horizSphereVolume_def]
    _ = horizSphereVolume n *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n - 1)) * F r := by
        congr 1
        rw [Measure.volumeIoiPow,
          lintegral_withDensity_eq_lintegral_mul _
            ((measurable_subtype_coe.pow_const _).ennreal_ofReal)
            (show Measurable (fun r : Set.Ioi (0 : ℝ) ↦ F r.1) from
              hF.comp measurable_subtype_coe)]
        exact lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ ↦ ENNReal.ofReal (r ^ (2 * n - 1)) * F r)
    _ = horizSphereVolume n *
          ∫⁻ r in A ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n - 1)) * g r := by
        congr 1
        have hmul_ind : (fun r : ℝ ↦ ENNReal.ofReal (r ^ (2 * n - 1)) * F r) =
            A.indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ (2 * n - 1)) * g r) := by
          ext r
          by_cases hr : r ∈ A <;> simp [F, hr]
        rw [hmul_ind, lintegral_indicator hA, Measure.restrict_restrict hA]

/-- Full-space polar integration on `EuclideanSpace ℂ (Fin n)` (`n ≥ 1`):
$$\int_{\mathbb{C}^n} g(\|z\|)\,dz
  = |S^{2n-1}| \int_0^\infty r^{2n - 1} g(r)\,dr.$$ -/
theorem lintegral_radial_horiz_univ [NeZero n] {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : EuclideanSpace ℂ (Fin n), g ‖z‖ =
      horizSphereVolume n *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n - 1)) * g r := by
  simpa using lintegral_radial_horiz (n := n) MeasurableSet.univ hg

/-- Cylindrical polar set-integration on `CRHeisenberg n` (`n ≥ 1`) over radially symmetric
horizontal-vertical regions `{ξ | ‖ξ.horiz‖ ∈ A ∧ ξ.vert ∈ B}`:
$$\int_{\{\|z\| \in A,\, t \in B\}} g(\|z\|, t)\,d\mu_{\mathbb{H}^n}(z, t)
  = |S^{2n-1}| \int_{A \cap (0, \infty)} r^{2n - 1} \left(\int_B g(r, t)\,dt\right) dr.$$ -/
theorem setLIntegral_radial_horiz_vert [NeZero n] {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ξ in {ξ : CRHeisenberg n | ‖ξ.horiz‖ ∈ A ∧ ξ.vert ∈ B}, g ‖ξ.horiz‖ ξ.vert
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      horizSphereVolume n *
        ∫⁻ r in A ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n - 1)) * ∫⁻ t in B, g r t := by
  have hS : MeasurableSet {z : EuclideanSpace ℂ (Fin n) | ‖z‖ ∈ A} :=
    hA.preimage continuous_norm.measurable
  have hf : Measurable (fun ξ : CRHeisenberg n ↦ g ‖ξ.horiz‖ ξ.vert) :=
    hg.comp (continuous_horiz.norm.measurable.prodMk continuous_vert.measurable)
  have hset : {ξ : CRHeisenberg n | ‖ξ.horiz‖ ∈ A ∧ ξ.vert ∈ B} =
      {ξ : CRHeisenberg n | ξ.horiz ∈ {z : EuclideanSpace ℂ (Fin n) | ‖z‖ ∈ A} ∧ ξ.vert ∈ B} := rfl
  rw [hset, setLIntegral_horiz_vert hS hB hf]
  exact lintegral_radial_horiz hA hg.lintegral_prod_right'

/-- Full-space cylindrical polar integration on `CRHeisenberg n` (`n ≥ 1`) for functions of
`‖ξ.horiz‖` and `ξ.vert`:
$$\int_{\mathbb{H}^n} g(\|z\|, t)\,d\mu_{\mathbb{H}^n}(z, t)
  = |S^{2n-1}| \int_0^\infty r^{2n - 1} \left(\int_{\mathbb{R}} g(r, t)\,dt\right) dr.$$ -/
theorem lintegral_radial_horiz_vert [NeZero n]
    {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ξ : CRHeisenberg n, g ‖ξ.horiz‖ ξ.vert ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      horizSphereVolume n *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n - 1)) * ∫⁻ t : ℝ, g r t := by
  simpa using setLIntegral_radial_horiz_vert (n := n) MeasurableSet.univ MeasurableSet.univ hg

end CylindricalPolar

/-! ### Bi-Invariant Haar Translation, Inversion, and Carnot Dilation Change of Variables -/

section HaarChangeOfVariables

variable {n : ℕ}

private lemma measurePreserving_mulLeft (p : CRHeisenberg n) :
    MeasurePreserving (Homeomorph.mulLeft p)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  ⟨(Homeomorph.mulLeft p).continuous.measurable,
    map_mul_left_eq_self (HomogeneousGroup.haarMeasure (CRHeisenberg n)) p⟩

private lemma measurePreserving_mulRight (p : CRHeisenberg n) :
    MeasurePreserving (Homeomorph.mulRight p)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  ⟨(Homeomorph.mulRight p).continuous.measurable,
    map_mul_right_eq_self (HomogeneousGroup.haarMeasure (CRHeisenberg n)) p⟩

private lemma measurePreserving_inv (n : ℕ) :
    MeasurePreserving (Homeomorph.inv (CRHeisenberg n))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  ⟨(Homeomorph.inv (CRHeisenberg n)).continuous.measurable,
    Measure.inv_eq_self (μ := HomogeneousGroup.haarMeasure (CRHeisenberg n))⟩

/-- Left-translation invariance of the Lebesgue integral on `CRHeisenberg n`. -/
theorem lintegral_comp_mul_left (p : CRHeisenberg n) (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q, f (p * q) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ q, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  lintegral_mul_left_eq_self f p

/-- Left-translation change of variables for set Lebesgue integrals on `CRHeisenberg n` over `s`. -/
theorem setLIntegral_comp_mul_left (p : CRHeisenberg n) (s : Set (CRHeisenberg n))
    (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q in s, f (p * q) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ q in (fun q ↦ p * q) '' s, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  (measurePreserving_mulLeft p).setLIntegral_comp_emb
    (Homeomorph.mulLeft p).measurableEmbedding f s

/-- Left-translation change of variables for set Lebesgue integrals on `CRHeisenberg n` over a
preimage `(p * ·) ⁻¹' s`. -/
theorem setLIntegral_preimage_mul_left (p : CRHeisenberg n) (s : Set (CRHeisenberg n))
    (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q in (fun q ↦ p * q) ⁻¹' s, f (p * q) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ q in s, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  (measurePreserving_mulLeft p).setLIntegral_comp_preimage_emb
    (Homeomorph.mulLeft p).measurableEmbedding f s

/-- Right-translation invariance of the Lebesgue integral on `CRHeisenberg n`. -/
theorem lintegral_comp_mul_right (p : CRHeisenberg n) (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q, f (q * p) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ q, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  lintegral_mul_right_eq_self f p

/-- Right-translation change of variables for set Lebesgue integrals on `CRHeisenberg n` over
`s`. -/
theorem setLIntegral_comp_mul_right (p : CRHeisenberg n) (s : Set (CRHeisenberg n))
    (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q in s, f (q * p) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ q in (fun q ↦ q * p) '' s, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  (measurePreserving_mulRight p).setLIntegral_comp_emb
    (Homeomorph.mulRight p).measurableEmbedding f s

/-- Right-translation change of variables for set Lebesgue integrals on `CRHeisenberg n` over a
preimage `(· * p) ⁻¹' s`. -/
theorem setLIntegral_preimage_mul_right (p : CRHeisenberg n) (s : Set (CRHeisenberg n))
    (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q in (fun q ↦ q * p) ⁻¹' s, f (q * p) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ q in s, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  (measurePreserving_mulRight p).setLIntegral_comp_preimage_emb
    (Homeomorph.mulRight p).measurableEmbedding f s

/-- Inversion invariance of the Lebesgue integral on `CRHeisenberg n`. -/
theorem lintegral_comp_inv (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q, f q⁻¹ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ q, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  lintegral_inv_eq_self f

/-- Inversion change of variables for set Lebesgue integrals on `CRHeisenberg n` over `s`. -/
theorem setLIntegral_comp_inv (s : Set (CRHeisenberg n)) (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q in s, f q⁻¹ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ q in Inv.inv '' s, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  (measurePreserving_inv n).setLIntegral_comp_emb
    (Homeomorph.inv (CRHeisenberg n)).measurableEmbedding f s

/-- Inversion change of variables for set Lebesgue integrals on `CRHeisenberg n` over a preimage
`Inv.inv ⁻¹' s`. -/
theorem setLIntegral_preimage_inv (s : Set (CRHeisenberg n)) (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q in Inv.inv ⁻¹' s, f q⁻¹ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ∫⁻ q in s, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  (measurePreserving_inv n).setLIntegral_comp_preimage_emb
    (Homeomorph.inv (CRHeisenberg n)).measurableEmbedding f s

/-- Carnot dilation change of variables for full-space Lebesgue integrals on `CRHeisenberg n`
(`r > 0`), scaling by $r^{-Q}$ where $Q = 2n + 2$. -/
theorem lintegral_comp_dilation {r : ℝ} (hr : 0 < r) (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q, f (dilation r q) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ENNReal.ofReal (r ^ (-(homogDim n : ℝ))) *
        ∫⁻ q, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  simp_rw [← homogeneousGroup_dilation_eq hr.le]
  rw [HomogeneousGroup.lintegral_comp_dilation hr f, homDim_eq]

/-- Carnot dilation change of variables for set Lebesgue integrals over `dilation r '' s` on
`CRHeisenberg n` (`r > 0`), scaling by $r^Q$ where $Q = 2n + 2$. -/
theorem setLIntegral_image_dilation {r : ℝ} (hr : 0 < r) (s : Set (CRHeisenberg n))
    (f : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ q in dilation r '' s, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ENNReal.ofReal (r ^ homogDim n) *
        ∫⁻ q in s, f (dilation r q) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let e : CRHeisenberg n ≃ᵐ CRHeisenberg n :=
    (HomogeneousGroup.dilationHomeomorph (G := CRHeisenberg n) r⁻¹
      (inv_pos.mpr hr)).toMeasurableEquiv
  have he_apply : ∀ q : CRHeisenberg n, e q = dilation r⁻¹ q := fun q ↦
    homogeneousGroup_dilation_eq (inv_pos.mpr hr).le q
  have himg : dilation r '' s = e ⁻¹' s := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, he_apply]
    refine ⟨?_, fun hy ↦ ⟨dilation r⁻¹ y, hy, ?_⟩⟩
    · rintro ⟨q, hq, rfl⟩
      rwa [dilation_dilation, inv_mul_cancel₀ hr.ne', dilation_one, MonoidHom.id_apply]
    · rw [dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one, MonoidHom.id_apply]
  have hmap : Measure.map e (HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ENNReal.ofReal (r ^ homogDim n) • HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
    change Measure.map (HomogeneousGroup.dilation r⁻¹) _ = _
    rw [HomogeneousGroup.map_dilation_haarMeasure (inv_pos.mpr hr), homDim_eq,
      Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv, Real.rpow_natCast]
  have hfg : f = (fun y ↦ f (dilation r y)) ∘ e := funext fun q ↦ by
    dsimp only [Function.comp_apply]
    rw [he_apply, dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one, MonoidHom.id_apply]
  calc ∫⁻ q in dilation r '' s, f q ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)
    _ = ∫⁻ q in e ⁻¹' s, (fun y ↦ f (dilation r y)) (e q)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
        rw [himg]
        conv_lhs => rw [hfg]
        rfl
    _ = ∫⁻ y in s, f (dilation r y)
          ∂Measure.map e (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
        rw [← lintegral_map_equiv (fun y ↦ f (dilation r y)) e,
          ← e.measurableEmbedding.restrict_map]
    _ = ENNReal.ofReal (r ^ homogDim n) *
          ∫⁻ q in s, f (dilation r q) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
        rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

end HaarChangeOfVariables

end CRHeisenberg

module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MultiscaleStep
public import TauCeti.Analysis.Distribution.SchwartzSpace.Slice

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Coordinate Slicing and Cap Projection Infrastructure for Slab Decoupling

This module provides Householder reflection, coordinate slicing, Fourier slice, and
paraboloid cap projection infrastructure for reducing `d`-dimensional paraboloid caps
(`3 ≤ d`) near a hyperplane slab to `(d - 1)`-dimensional caps.

## Main definitions

* `MeasureTheory.householderMap`: Householder reflection on `ℝ^m` mapping a unit vector `u`
  to a unit vector `e`, together with the last standard basis vector `euclidLastUnit`.
* `MeasureTheory.slabMergeLI`, `MeasureTheory.slabMerge`: Measure-preserving orthogonal
  equivalence merging the slab-normal coordinate `s : ℝ` with `y : ℝ^{d-1}` into `ℝ^d`.
* `MeasureTheory.slabSlice`: Schwartz slice obtained by freezing the slab-normal coordinate
  at `t : ℝ`.

## Main results

* `MeasureTheory.fourier_slabSlice_apply`: The Fourier transform of `slabSlice` equals the
  partial inverse-Fourier integral along the frozen coordinate.
* `MeasureTheory.tsupport_fourier_slabSlice_subset`: Fourier support containment for
  `slabSlice`.
* `MeasureTheory.eLpNorm_eq_lintegral_slabSlice`: Decomposition of `eLpNorm g p ^ p` as the
  integral of slice `L^p` norms.
* `MeasureTheory.tsupport_fourier_orthoLiftSchwartz_subset` and
  `MeasureTheory.tsupport_fourier_parabolicZoomIn_unit_subset`: Fourier support containment
  of paraboloid caps under orthogonal lifts and unit-scale parabolic translations.
* `MeasureTheory.slabMerge_mem_lower_paraboloidBallCap`: Projection of a `4 K⁻²`-cap in
  `ℝ^d` near the slab into a `(4 + (B + 2)²) K⁻²`-cap in `ℝ^{d-1}`.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace Real

namespace MeasureTheory

section SlabSlice

/-! ### Section 1: Householder Orthogonal Reflection -/

/-- Householder reflection on `ℝ^m` mapping a unit vector `u` to a unit vector `e`. -/
noncomputable def householderMap {m : ℕ} (u e : EuclideanSpace ℝ (Fin m))
    (_hu : ‖u‖ = 1) (_he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := by
  classical
  by_cases h : u = e
  · exact LinearIsometryEquiv.refl ℝ _
  · let v : EuclideanSpace ℝ (Fin m) := u - e
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr h
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
      fun x ↦ x - (2 * ⟪v, x⟫ / ‖v‖ ^ 2) • v
    have hadd : ∀ x y, T (x + y) = T x + T y := fun x y ↦ by
      dsimp only [T]
      rw [inner_add_right, mul_add, add_div, add_smul]
      abel
    have hsmul : ∀ (a : ℝ) x, T (a • x) = a • T x := fun a x ↦ by
      dsimp only [T]
      rw [inner_smul_right, smul_sub a x, smul_smul]
      congr 2; ring
    have hinv : Function.Involutive T := fun x ↦ by
      dsimp only [T]
      have hvv : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      have hinner : ⟪v, x - (2 * ⟪v, x⟫ / ‖v‖ ^ 2) • v⟫ = -⟪v, x⟫ := by
        rw [inner_sub_right, inner_smul_right, hvv]
        field_simp [hv_pos.ne']; ring
      rw [hinner]
      have hsc : 2 * -⟪v, x⟫ / ‖v‖ ^ 2 = -(2 * ⟪v, x⟫ / ‖v‖ ^ 2) := by ring
      rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖T x‖ = ‖x‖ := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      dsimp only [T]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hcomm : ⟪x, v⟫ = ⟪v, x⟫ := real_inner_comm v x
      rw [hcomm]
      field_simp [hv_pos.ne']; ring
    exact
      { toLinearEquiv := LinearEquiv.ofInvolutive
          { toFun := T, map_add' := hadd, map_smul' := hsmul } hinv
        norm_map' := hnorm }

@[simp]
lemma householderMap_apply_unit {m : ℕ} (u e : EuclideanSpace ℝ (Fin m))
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    householderMap u e hu he u = e := by
  classical
  dsimp only [householderMap]
  split_ifs with h
  · exact h
  · change u - (2 * ⟪u - e, u⟫ / ‖u - e‖ ^ 2) • (u - e) = e
    have hv_pos : 0 < ‖u - e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
    have hnum : 2 * ⟪u - e, u⟫ = ‖u - e‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm u e,
        hu, he]
      ring
    rw [hnum, div_self hv_pos.ne', one_smul, sub_sub_cancel]

/-- Last standard basis vector in `ℝ^m` for `0 < m`. -/
noncomputable def euclidLastUnit {m : ℕ} (_hm : 0 < m) : EuclideanSpace ℝ (Fin m) :=
  euclidSnoc 0 (1 : ℝ)

@[simp]
lemma norm_euclidLastUnit {m : ℕ} (hm : 0 < m) : ‖euclidLastUnit hm‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [euclidLastUnit, norm_sq_euclidSnoc hm, norm_zero]; norm_num

@[simp]
lemma inner_euclidLastUnit {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, euclidLastUnit hm⟫ = euclidLast x := by
  rw [euclidLastUnit, inner_eq_euclidInit_add_last hm, euclidInit_euclidSnoc,
    euclidLast_euclidSnoc hm, inner_zero_right, zero_add, mul_one]

/-! ### Section 2: Coordinate Splitting and Fourier Slice Identity -/

/-- Orthogonal equivalence merging the slab-normal coordinate `s : ℝ` (placed at index `d - 2`)
with the `(d - 1)`-dimensional paraboloid vector `y = (y', τ) : ℝ^{d-1}` into `ℝ^d`. -/
noncomputable def slabMergeLI {d : ℕ} (hd : 3 ≤ d) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun p := euclidSnoc (euclidSnoc (euclidInit (WithLp.ofLp p).2) (WithLp.ofLp p).1)
    (euclidLast (WithLp.ofLp p).2)
  invFun x := WithLp.toLp 2 (euclidLast (euclidInit x),
    euclidSnoc (euclidInit (euclidInit x)) (euclidLast x))
  map_add' p q := by
    have hd1 : 0 < d - 1 := by omega
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, euclidInit_add, euclidLast_add hd1,
      ← euclidSnoc_add]
  map_smul' a p := by
    have hd1 : 0 < d - 1 := by omega
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
      euclidInit_smul, euclidLast_smul hd1, ← euclidSnoc_smul]
  left_inv p := by
    have hd0 : 0 < d := by omega
    have hd1 : 0 < d - 1 := by omega
    have hd2 : 0 < d - 1 := hd1
    apply WithLp.ofLp_injective 2
    ext1
    · simp only [euclidInit_euclidSnoc, euclidLast_euclidSnoc hd1]
    · simp only [euclidInit_euclidSnoc, euclidLast_euclidSnoc hd0,
        euclidSnoc_init_last hd2]
  right_inv x := by
    have hd0 : 0 < d := by omega
    have hd1 : 0 < d - 1 := by omega
    simp only [euclidInit_euclidSnoc, euclidLast_euclidSnoc hd1,
      euclidSnoc_init_last hd1, euclidSnoc_init_last hd0]
  norm_map' p := by
    have hd0 : 0 < d := by omega
    have hd1 : 0 < d - 1 := by omega
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖euclidSnoc (euclidSnoc (euclidInit (WithLp.ofLp p).2) (WithLp.ofLp p).1)
      (euclidLast (WithLp.ofLp p).2)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_sq_euclidSnoc hd0, norm_sq_euclidSnoc hd1, WithLp.prod_norm_sq_eq_of_L2]
    change ‖euclidInit (WithLp.ofLp p).2‖ ^ 2 + (WithLp.ofLp p).1 ^ 2 +
        euclidLast (WithLp.ofLp p).2 ^ 2 =
      ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2
    rw [norm_sq_eq_euclidInit_add_last hd1 (WithLp.ofLp p).2, Real.norm_eq_abs, sq_abs]
    ring

/-- Continuous linear equivalence `ℝ × ℝ^{d-1} ≃L[ℝ] ℝ^d` underlying `slabMergeLI`. -/
noncomputable def slabMerge {d : ℕ} (hd : 3 ≤ d) :
    (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (d - 1)))).symm.toContinuousLinearEquiv.trans
    (slabMergeLI hd).toContinuousLinearEquiv

@[simp]
lemma slabMerge_apply {d : ℕ} (hd : 3 ≤ d) (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    slabMerge hd (s, y) = euclidSnoc (euclidSnoc (euclidInit y) s) (euclidLast y) := by
  simp [slabMerge, slabMergeLI]

lemma euclidInit_slabMerge {d : ℕ} (hd : 3 ≤ d) (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    euclidInit (slabMerge hd (s, y)) = euclidSnoc (euclidInit y) s := by
  rw [slabMerge_apply, euclidInit_euclidSnoc]

lemma euclidLast_slabMerge {d : ℕ} (hd : 3 ≤ d) (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    euclidLast (slabMerge hd (s, y)) = euclidLast y := by
  rw [slabMerge_apply, euclidLast_euclidSnoc (by omega : 0 < d)]

lemma inner_slabMerge {d : ℕ} (hd : 3 ≤ d) (t s : ℝ)
    (y ζ : EuclideanSpace ℝ (Fin (d - 1))) :
    ⟪slabMerge hd (t, y), slabMerge hd (s, ζ)⟫ = t * s + ⟪y, ζ⟫ := by
  have hd0 : 0 < d := by omega
  have hd1 : 0 < d - 1 := by omega
  rw [slabMerge_apply, slabMerge_apply, inner_euclidSnoc hd0, inner_euclidSnoc hd1,
    inner_eq_euclidInit_add_last hd1 y ζ]
  ring

lemma measurePreserving_slabMerge {d : ℕ} (hd : 3 ≤ d) :
    MeasurePreserving (slabMerge hd) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (slabMergeLI hd) volume volume :=
    (slabMergeLI hd).measurePreserving
  have h2 : MeasurePreserving (@WithLp.toLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
      volume volume :=
    WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin (d - 1)))
  have h3 : MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦
      slabMergeLI hd (WithLp.toLp 2 p)) (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact h1.comp h2
  exact h3

/-- Slice of a Schwartz function on `ℝ^d` obtained by fixing the slab-normal coordinate to `t`. -/
noncomputable def slabSlice {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (d - 1)), ℂ) :=
  (SchwartzMap.sliceRightCLM ℂ t).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (slabMerge hd))

@[simp]
lemma slabSlice_apply {d : ℕ} (hd : 3 ≤ d) (t : ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    slabSlice hd t g y = g (slabMerge hd (t, y)) := by
  simp [slabSlice, SchwartzMap.sliceRightCLM_apply]

/-- Fourier transform of a coordinate slice equals the partial inverse-Fourier integral along the
frozen coordinate. -/
lemma fourier_slabSlice_apply {d : ℕ} (hd : 3 ≤ d) (t : ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ζ : EuclideanSpace ℝ (Fin (d - 1))) :
    (𝓕 (slabSlice hd t g) : 𝓢(EuclideanSpace ℝ (Fin (d - 1)), ℂ)) ζ =
      ∫ s : ℝ, 𝐞 (t * s) • (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (slabMerge hd (s, ζ)) := by
  let G : 𝓢(ℝ × EuclideanSpace ℝ (Fin (d - 1)), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (slabMerge hd) (𝓕 g)
  let φ : EuclideanSpace ℝ (Fin (d - 1)) → ℂ :=
    fun ξ ↦ ∫ s : ℝ, 𝐞 (t * s) • G (s, ξ)
  have hG_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦ ‖G p‖)
      (volume.prod volume) := by
    have hcomp : Integrable ((fun η ↦ ‖(𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) η‖) ∘
        slabMerge hd) (volume.prod volume) :=
      ((measurePreserving_slabMerge hd).integrable_comp_emb
        (slabMerge hd).toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr (𝓕 g).integrable.norm
    exact hcomp
  have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦
      𝐞 (t * p.1) • G p) (volume.prod volume) := by
    refine hG_int.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦
          𝐞 (t * p.1) • G p) :=
        (Real.continuous_fourierChar.comp (continuous_const.mul continuous_fst)).smul G.continuous
      exact hcont.aestronglyMeasurable
    · simp [Circle.smul_def]
  have hφ_int : Integrable φ volume := hprod_int.integral_prod_right
  have hφ_cont : Continuous φ := by
    let B : ℝ := SchwartzMap.seminorm ℂ 0 0 G + SchwartzMap.seminorm ℂ 2 0 G
    have hdom_int : Integrable (fun s : ℝ ↦ B * (1 + s ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq).const_mul B
    refine continuous_of_dominated (bound := fun s : ℝ ↦ B * (1 + s ^ 2)⁻¹) ?_ ?_ hdom_int ?_
    · intro ξ
      have hcont : Continuous (fun s : ℝ ↦ 𝐞 (t * s) • G (s, ξ)) :=
        (Real.continuous_fourierChar.comp (continuous_const.mul continuous_id)).smul
          (G.continuous.comp (continuous_id.prodMk continuous_const))
      exact hcont.aestronglyMeasurable
    · intro ξ
      refine ae_of_all _ fun s ↦ ?_
      have h0 : ‖G (s, ξ)‖ ≤ SchwartzMap.seminorm ℂ 0 0 G := by
        simpa using SchwartzMap.norm_pow_mul_norm_iteratedFDeriv_prod_right_le
          (𝕜 := ℂ) G 0 0 0 s ξ
      have h2 : s ^ 2 * ‖G (s, ξ)‖ ≤ SchwartzMap.seminorm ℂ 2 0 G := by
        have := SchwartzMap.norm_pow_mul_norm_iteratedFDeriv_prod_right_le
          (𝕜 := ℂ) G 2 0 0 s ξ
        simpa [Real.norm_eq_abs, sq_abs] using this
      have hmul : (1 + s ^ 2) * ‖G (s, ξ)‖ ≤ B := by
        dsimp only [B]; linarith
      have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul,
        ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hmul
    · refine ae_of_all _ fun s ↦ ?_
      have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin (d - 1)) ↦
          𝐞 (t * s) • G (s, ξ)) :=
        continuous_const.smul (G.continuous.comp (continuous_const.prodMk continuous_id))
      exact hcont
  have hfinv_eq : 𝓕⁻ φ = (slabSlice hd t g : EuclideanSpace ℝ (Fin (d - 1)) → ℂ) := by
    ext y
    have hinv_g : g (slabMerge hd (t, y)) =
        ∫ η : EuclideanSpace ℝ (Fin d),
          𝐞 ⟪η, slabMerge hd (t, y)⟫ • (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) η := by
      have h1 : g = 𝓕⁻ (𝓕 g) := (FourierPair.fourierInv_fourier_eq g).symm
      conv_lhs => rw [h1]
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    rw [slabSlice_apply, hinv_g]
    have hchg : (∫ η : EuclideanSpace ℝ (Fin d),
          𝐞 ⟪η, slabMerge hd (t, y)⟫ • (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) η) =
        ∫ p : ℝ × EuclideanSpace ℝ (Fin (d - 1)),
          𝐞 ⟪slabMerge hd p, slabMerge hd (t, y)⟫ • G p ∂(volume.prod volume) := by
      exact ((measurePreserving_slabMerge hd).integral_comp'
        (f := (slabMerge hd).toHomeomorph.toMeasurableEquiv)
        (g := fun η ↦ 𝐞 ⟪η, slabMerge hd (t, y)⟫ •
          (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) η)).symm
    rw [hchg]
    have hprod_int2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦
        𝐞 ⟪slabMerge hd p, slabMerge hd (t, y)⟫ • G p) (volume.prod volume) := by
      refine hG_int.mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · exact ((Real.continuous_fourierChar.comp
          ((slabMerge hd).continuous.inner continuous_const)).smul
          G.continuous).aestronglyMeasurable
      · simp [Circle.smul_def]
    rw [integral_prod_symm _ hprod_int2, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [φ]
    rw [Circle.smul_def, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [← Circle.smul_def, ← mul_smul, ← AddChar.map_add_eq_mul,
      inner_slabMerge hd s t ξ y, mul_comm s t, add_comm]
  have hFφ_int : Integrable (𝓕 φ) volume := by
    have heq : 𝓕 φ = fun y ↦ (slabSlice hd t g : EuclideanSpace ℝ (Fin (d - 1)) → ℂ) (-y) := by
      ext y
      rw [← hfinv_eq, Real.fourier_eq, Real.fourierInv_eq]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp [inner_neg_right]
    rw [heq]
    exact (slabSlice hd t g).integrable.comp_neg
  have hmain := hφ_cont.fourier_fourierInv_eq hφ_int hFφ_int
  rw [SchwartzMap.fourier_coe, ← hfinv_eq]
  exact congrFun hmain ζ

lemma tsupport_fourier_slabSlice_subset {d : ℕ} (hd : 3 ≤ d) (t : ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {A : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hA : IsClosed A)
    (hsupp : ∀ s ζ, slabMerge hd (s, ζ) ∈
      tsupport ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) →
      ζ ∈ A) :
    tsupport ((𝓕 (slabSlice hd t g) : 𝓢(EuclideanSpace ℝ (Fin (d - 1)), ℂ)) :
      EuclideanSpace ℝ (Fin (d - 1)) → ℂ) ⊆ A := by
  refine closure_minimal (fun ζ hζ ↦ ?_) hA
  rw [Function.mem_support, fourier_slabSlice_apply hd t g ζ] at hζ
  by_contra hnot
  apply hζ
  refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
  have h0 : (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (slabMerge hd (s, ζ)) = 0 := by
    by_contra hne
    exact hnot (hsupp s ζ (subset_tsupport _ hne))
  simp only [Pi.zero_apply, h0, smul_zero]

lemma eLpNorm_eq_lintegral_slabSlice {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (g : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ p =
      ∫⁻ t : ℝ, eLpNorm (slabSlice hd t g : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
        (ENNReal.ofReal p) volume ^ p := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have h1 : eLpNorm (g : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ p =
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g x‖ₑ ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      g.continuous.aestronglyMeasurable, hto, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have h2 : ∀ t : ℝ, eLpNorm (slabSlice hd t g : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
        (ENNReal.ofReal p) volume ^ p =
      ∫⁻ y : EuclideanSpace ℝ (Fin (d - 1)), ‖g (slabMerge hd (t, y))‖ₑ ^ p := fun t ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      (slabSlice hd t g).continuous.aestronglyMeasurable, hto, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    refine lintegral_congr fun y ↦ ?_
    rw [slabSlice_apply]
  rw [h1]
  simp_rw [h2]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖g x‖ₑ ^ p) :=
    g.continuous.measurable.eNorm.pow_const p
  have hchg : (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g x‖ₑ ^ p) =
      ∫⁻ q : ℝ × EuclideanSpace ℝ (Fin (d - 1)), ‖g (slabMerge hd q)‖ₑ ^ p
        ∂(volume.prod volume) :=
    ((measurePreserving_slabMerge hd).lintegral_comp_emb
      (slabMerge hd).toHomeomorph.isOpenEmbedding.measurableEmbedding _).symm
  rw [hchg]
  exact lintegral_prod _ (hmeas.comp (slabMerge hd).continuous.measurable).aemeasurable

/-! ### Section 3: Cap Transformations and Lower-Dimensional Cap Containment -/

lemma isClosed_paraboloidBallCap {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin (d - 1))) (δ : ℝ) :
    IsClosed (paraboloidBallCap d c δ) := by
  have hinit : Continuous (euclidInit : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin (d - 1))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ _)
  have hlast : Continuous (euclidLast : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have heq : (euclidLast : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ x ⟨d - 1, by omega⟩ :=
      funext (euclidLast_of_pos hd)
    rw [heq]; exact PiLp.continuous_apply 2 _ _
  exact (isClosed_le (continuous_norm.comp (hinit.sub continuous_const)) continuous_const).inter
    (isClosed_le (continuous_abs.comp (hlast.sub ((continuous_norm.comp hinit).pow 2)))
      continuous_const)

lemma tsupport_fourier_orthoLiftSchwartz_subset {d : ℕ} (hd : 0 < d)
    (U : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    {c : EuclideanSpace ℝ (Fin (d - 1))} {ρ : ℝ}
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hf : tsupport ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c ρ) :
    tsupport ((𝓕 (orthoLiftSchwartz hd U.symm f) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d (U c) ρ := by
  refine closure_minimal (fun ξ hξ ↦ ?_) (isClosed_paraboloidBallCap hd (U c) ρ)
  rw [Function.mem_support, fourier_orthoLiftSchwartz_apply] at hξ
  have hmem := hf (subset_tsupport _ hξ)
  rw [mem_paraboloidBallCap_iff, orthoLift_apply, euclidInit_euclidSnoc,
    euclidLast_euclidSnoc hd] at hmem
  rw [mem_paraboloidBallCap_iff]
  refine ⟨?_, ?_⟩
  · have hnorm : ‖euclidInit ξ - U c‖ = ‖U.symm (euclidInit ξ) - c‖ := by
      rw [← U.symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply]
    rw [hnorm]; exact hmem.1
  · rw [← U.symm.norm_map]; exact hmem.2

lemma tsupport_fourier_parabolicZoomIn_unit_subset {d : ℕ} (hd : 0 < d)
    (c₀ c : EuclideanSpace ℝ (Fin (d - 1))) {ρ : ℝ} (hρ : 0 < ρ)
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hf : tsupport ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c ρ) :
    tsupport ((𝓕 (parabolicZoomIn hd c₀ one_pos f) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d (c - c₀) ρ := by
  refine closure_minimal (fun η hη ↦ ?_) (isClosed_paraboloidBallCap hd (c - c₀) ρ)
  rw [Function.mem_support, fourier_parabolicZoomIn_apply] at hη
  have hmem := hf (subset_tsupport _ hη)
  have hiff := mem_paraboloidBallCap_parabolicAffine_iff hd c₀ c one_pos hρ
    (parabolicAffineInv hd c₀ one_pos η)
  rw [parabolicAffine_parabolicAffineInv, inv_one, one_smul, one_pow, div_one] at hiff
  exact hiff.mpr hmem

/-- A `4 K⁻²`-cap in `ℝ^d` centered at `c'` with `|euclidLast c'| ≤ B K⁻¹` projects under
`slabMerge` into a `(4 + (B + 2)²) K⁻²`-cap in `ℝ^{d-1}` centered at `euclidInit c'`. -/
lemma slabMerge_mem_lower_paraboloidBallCap {d : ℕ} (hd : 3 ≤ d)
    {B K : ℝ} (_hB : 0 ≤ B) (hK : 0 < K)
    {c' : EuclideanSpace ℝ (Fin (d - 1))} (hc_last : |euclidLast c'| ≤ B * K⁻¹)
    {s : ℝ} {ζ : EuclideanSpace ℝ (Fin (d - 1))}
    (hmem : slabMerge hd (s, ζ) ∈ paraboloidBallCap d c' (4 * K ^ (-(2 : ℝ)))) :
    ζ ∈ paraboloidBallCap (d - 1) (euclidInit c') ((4 + (B + 2) ^ 2) * K ^ (-(2 : ℝ))) := by
  have hd1 : 0 < d - 1 := by omega
  have hA_ge4 : (4 : ℝ) ≤ 4 + (B + 2) ^ 2 := by linarith [sq_nonneg (B + 2)]
  have hA_pos : (0 : ℝ) < 4 + (B + 2) ^ 2 := by linarith
  have hKinv : (K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) = K⁻¹ := by
    rw [← Real.rpow_mul hK.le, show -(2 : ℝ) * (1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hsqrt4 : (4 * K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) = 2 * K⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity), hKinv,
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num]
  have hKsq : K ^ (-(2 : ℝ)) = K⁻¹ ^ 2 := by
    rw [Real.rpow_neg hK.le, Real.rpow_two, inv_pow]
  rw [mem_paraboloidBallCap_iff, euclidInit_slabMerge hd, euclidLast_slabMerge hd, hsqrt4] at hmem
  have hdiff_eq : euclidSnoc (euclidInit ζ) s - c' =
      euclidSnoc (euclidInit ζ - euclidInit c') (s - euclidLast c') := by
    conv_lhs => rw [← euclidSnoc_init_last hd1 c']
    rw [← euclidSnoc_sub]
  have hnorm_init : ‖euclidInit ζ - euclidInit c'‖ ≤ 2 * K⁻¹ := by
    calc ‖euclidInit ζ - euclidInit c'‖
        = ‖euclidInit (euclidSnoc (euclidInit ζ) s - c')‖ := by
          rw [hdiff_eq, euclidInit_euclidSnoc]
      _ ≤ ‖euclidSnoc (euclidInit ζ) s - c'‖ := norm_euclidInit_le hd1 _
      _ ≤ 2 * K⁻¹ := hmem.1
  have habs_s_sub : |s - euclidLast c'| ≤ 2 * K⁻¹ := by
    calc |s - euclidLast c'|
        = |euclidLast (euclidSnoc (euclidInit ζ) s - c')| := by
          rw [hdiff_eq, euclidLast_euclidSnoc hd1]
      _ ≤ ‖euclidSnoc (euclidInit ζ) s - c'‖ := abs_euclidLast_le hd1 _
      _ ≤ 2 * K⁻¹ := hmem.1
  have habs_s : |s| ≤ (B + 2) * K⁻¹ := by
    calc |s| = |(s - euclidLast c') + euclidLast c'| := by ring_nf
      _ ≤ |s - euclidLast c'| + |euclidLast c'| := abs_add_le _ _
      _ ≤ 2 * K⁻¹ + B * K⁻¹ := add_le_add habs_s_sub hc_last
      _ = (B + 2) * K⁻¹ := by ring
  have hs_sq : s ^ 2 ≤ (B + 2) ^ 2 * K ^ (-(2 : ℝ)) := by
    rw [hKsq, ← mul_pow, ← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) habs_s 2
  rw [mem_paraboloidBallCap_iff]
  refine ⟨?_, ?_⟩
  · calc ‖euclidInit ζ - euclidInit c'‖
        ≤ 2 * K⁻¹ := hnorm_init
      _ = (4 * K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) := hsqrt4.symm
      _ ≤ ((4 + (B + 2) ^ 2) * K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) := by gcongr
  · have hnorm_sq : ‖euclidSnoc (euclidInit ζ) s‖ ^ 2 = ‖euclidInit ζ‖ ^ 2 + s ^ 2 :=
      norm_sq_euclidSnoc hd1 (euclidInit ζ) s
    rw [hnorm_sq] at hmem
    calc |euclidLast ζ - ‖euclidInit ζ‖ ^ 2|
        = |(euclidLast ζ - (‖euclidInit ζ‖ ^ 2 + s ^ 2)) + s ^ 2| := by ring_nf
      _ ≤ |euclidLast ζ - (‖euclidInit ζ‖ ^ 2 + s ^ 2)| + |s ^ 2| := abs_add_le _ _
      _ = |euclidLast ζ - (‖euclidInit ζ‖ ^ 2 + s ^ 2)| + s ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg s)]
      _ ≤ 4 * K ^ (-(2 : ℝ)) + (B + 2) ^ 2 * K ^ (-(2 : ℝ)) := add_le_add hmem.2 hs_sq
      _ = (4 + (B + 2) ^ 2) * K ^ (-(2 : ℝ)) := by ring

end SlabSlice

end MeasureTheory

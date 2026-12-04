/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphericalCap
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.BoundaryDivergence
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Green's Second Identity on Spherical Caps and the Upper Hemisphere

Building on `PaperLib.Geometry.Riemannian.SphericalCap`, this module establishes canonical Green's
second identities on the smooth pullback spherical cap `SphericalCap d r` (`0 < r < 1`) and, via
the equatorial limit `r → 1⁻`, on the open upper hemisphere `{q ∈ S^{d+1} | 0 < q_{d+1}}` up to
the equator `S^d`. It then deduces the vanishing equatorial normal-derivative pairing for
upper-hemisphere Laplace--Beltrami eigenfunctions.

## Main declarations (in `PaperLib.Geometry.Riemannian`)

* `integral_sphericalCap_mul_laplaceBeltrami_sub`,
  `setIntegral_range_sphericalCapVal_mul_laplaceBeltrami_sub`,
  `integral_sphericalCap_mul_laplaceBeltrami_sub_ambient`: canonical Green's second identity on
  `SphericalCap d r`.
* `integral_upperHemisphere_mul_laplaceBeltrami_sub`,
  `integral_upperHemisphere_mul_laplaceBeltrami_sub_of_ext`,
  `integral_upperHemisphere_mul_laplaceBeltrami_sub_ambient`,
  `integral_sphereEquator_normalDeriv_sub_eq_zero`: canonical Green's second identity on the open
  upper hemisphere of `S^{d+1}` and the equatorial corollary for upper-hemisphere eigenfunctions.

## References

* John M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018.
  DOI: `10.1007/978-3-319-91755-9`.
* Isaac Chavel, *Eigenvalues in Riemannian Geometry*, Academic Press, 1984.
  DOI: `10.1016/s0079-8169(08)x6051-9`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.Geometry.Riemannian

open TauCeti.Manifold

local instance instFactFinrankSuccGreen {n : ℕ} :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance instFactFinrankAddTwoGreen {n : ℕ} :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### Section 1: Canonical Green's Second Identity on Spherical Caps -/

section CapGreenIdentity

/-- **Canonical Green's second identity on `SphericalCap d r`**: for `p, u : S^{d+1} → ℝ` that
are `C²` on `Set.range (sphericalCapVal d r hr0 hr1)`, the interior integral of `p Δ u - u Δ p`
over `SphericalCap d r` equals `(2 r / (1 + r²))^d` times the colatitude normal-derivative
integral along `S^d`. -/
theorem integral_sphericalCap_mul_laplaceBeltrami_sub (d : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    {p u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hp : ∀ q ∈ Set.range (sphericalCapVal d r hr0 hr1),
      ContMDiffAt (𝓡 (d + 1)) 𝓘(ℝ) 2 p q)
    (hu : ∀ q ∈ Set.range (sphericalCapVal d r hr0 hr1),
      ContMDiffAt (𝓡 (d + 1)) 𝓘(ℝ) 2 u q) :
    ∫ x : SphericalCap d r hr0 hr1,
        (p (sphericalCapVal d r hr0 hr1 x) *
            Manifold.laplaceBeltrami (𝓡 (d + 1)) u (sphericalCapVal d r hr0 hr1 x) -
          u (sphericalCapVal d r hr0 hr1 x) *
            Manifold.laplaceBeltrami (𝓡 (d + 1)) p (sphericalCapVal d r hr0 hr1 x))
        ∂TauCeti.riemannianVolume (𝓡∂ (d + 1)) (SphericalCap d r hr0 hr1) =
      (2 * r / (1 + r ^ 2)) ^ d *
        ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          (p (capBoundaryEmbed d r hr0 hr1 w) *
              inner ℝ (Manifold.mgradient (𝓡 (d + 1)) u (capBoundaryEmbed d r hr0 hr1 w))
                (colatitudeVector d (capBoundaryEmbed d r hr0 hr1 w)) -
            u (capBoundaryEmbed d r hr0 hr1 w) *
              inner ℝ (Manifold.mgradient (𝓡 (d + 1)) p (capBoundaryEmbed d r hr0 hr1 w))
                (colatitudeVector d (capBoundaryEmbed d r hr0 hr1 w)))
          ∂TauCeti.riemannianVolume (𝓡 d)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  let ι := sphericalCapVal d r hr0 hr1
  have hcap2 : ContMDiff (𝓡∂ (d + 1)) (𝓡 (d + 1)) 2 ι :=
    (contMDiff_sphericalCapVal d r hr0 hr1).of_le (by simp)
  have hp_cap : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ) 2 (p ∘ ι) :=
    fun x ↦ (hp _ (mem_range_self x)).comp x (hcap2 x)
  have hu_cap : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ) 2 (u ∘ ι) :=
    fun x ↦ (hu _ (mem_range_self x)).comp x (hcap2 x)
  have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami_sub_eq_boundary hp_cap hu_cap
  have hlhs : ∫ x : SphericalCap d r hr0 hr1,
        (p (ι x) * Manifold.laplaceBeltrami (𝓡 (d + 1)) u (ι x) -
          u (ι x) * Manifold.laplaceBeltrami (𝓡 (d + 1)) p (ι x))
        ∂TauCeti.riemannianVolume (𝓡∂ (d + 1)) (SphericalCap d r hr0 hr1) =
      ∫ x : SphericalCap d r hr0 hr1,
        ((p ∘ ι) x * Manifold.laplaceBeltrami (𝓡∂ (d + 1)) (u ∘ ι) x -
          (u ∘ ι) x * Manifold.laplaceBeltrami (𝓡∂ (d + 1)) (p ∘ ι) x)
        ∂TauCeti.riemannianVolume (𝓡∂ (d + 1)) (SphericalCap d r hr0 hr1) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [ι]
      rw [laplaceBeltrami_comp_sphericalCapVal d r hr0 hr1 (hu _ (mem_range_self x)),
        laplaceBeltrami_comp_sphericalCapVal d r hr0 hr1 (hp _ (mem_range_self x))]; rfl)
  rw [hlhs, hgreen, integral_boundarySphericalCap_eq d r hr0 hr1, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only [ι]
  set y := (boundarySphericalCapDiffeomorph d r hr0 hr1).symm w
  rw [inner_mgradient_comp_sphericalCapVal_unitOutwardNormal d r hr0 hr1 y.2
      ((hu _ (mem_range_self y.1)).mdifferentiableAt (by norm_num)),
    inner_mgradient_comp_sphericalCapVal_unitOutwardNormal d r hr0 hr1 y.2
      ((hp _ (mem_range_self y.1)).mdifferentiableAt (by norm_num))]
  have hbd : sphericalCapVal d r hr0 hr1 y.1 = capBoundaryEmbed d r hr0 hr1 w :=
    sphericalCapVal_boundarySphericalCapDiffeomorph_symm d r hr0 hr1 w
  dsimp only [Function.comp_apply] at hbd ⊢
  rw [hbd]

/-- **Canonical Green's second identity on the spherical cap subset of `S^{d+1}`**:
expresses the interior integral of `integral_sphericalCap_mul_laplaceBeltrami_sub` directly as a
set integral over `Set.range (sphericalCapVal d r hr0 hr1)` with respect to the round-sphere
volume measure. -/
theorem setIntegral_range_sphericalCapVal_mul_laplaceBeltrami_sub (d : ℕ) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1)
    {p u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hp : ∀ q ∈ Set.range (sphericalCapVal d r hr0 hr1),
      ContMDiffAt (𝓡 (d + 1)) 𝓘(ℝ) 2 p q)
    (hu : ∀ q ∈ Set.range (sphericalCapVal d r hr0 hr1),
      ContMDiffAt (𝓡 (d + 1)) 𝓘(ℝ) 2 u q) :
    ∫ q in Set.range (sphericalCapVal d r hr0 hr1),
        (p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) u q -
          u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) p q)
        ∂TauCeti.riemannianVolume (𝓡 (d + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) =
      (2 * r / (1 + r ^ 2)) ^ d *
        ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          (p (capBoundaryEmbed d r hr0 hr1 w) *
              inner ℝ (Manifold.mgradient (𝓡 (d + 1)) u (capBoundaryEmbed d r hr0 hr1 w))
                (colatitudeVector d (capBoundaryEmbed d r hr0 hr1 w)) -
            u (capBoundaryEmbed d r hr0 hr1 w) *
              inner ℝ (Manifold.mgradient (𝓡 (d + 1)) p (capBoundaryEmbed d r hr0 hr1 w))
                (colatitudeVector d (capBoundaryEmbed d r hr0 hr1 w)))
          ∂TauCeti.riemannianVolume (𝓡 d)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  rw [← integral_comp_sphericalCapVal d r hr0 hr1]
  exact integral_sphericalCap_mul_laplaceBeltrami_sub d r hr0 hr1 hp hu

/-- **Ambient Green's second identity on `SphericalCap d r`**: for `p, u : ℝ^{d+2} → ℝ` that are
`C²` at every point of `Set.range (sphericalCapVal d r hr0 hr1)`. -/
theorem integral_sphericalCap_mul_laplaceBeltrami_sub_ambient (d : ℕ) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) {p u : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hp : ∀ q ∈ Set.range (sphericalCapVal d r hr0 hr1),
      ContDiffAt ℝ 2 p (q : EuclideanSpace ℝ (Fin (d + 2))))
    (hu : ∀ q ∈ Set.range (sphericalCapVal d r hr0 hr1),
      ContDiffAt ℝ 2 u (q : EuclideanSpace ℝ (Fin (d + 2)))) :
    ∫ q in Set.range (sphericalCapVal d r hr0 hr1),
        (p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (u ∘ Subtype.val) q -
          u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (p ∘ Subtype.val) q)
        ∂TauCeti.riemannianVolume (𝓡 (d + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) =
      (2 * r / (1 + r ^ 2)) ^ d *
        ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          (p (capBoundaryEmbed d r hr0 hr1 w) *
              fderiv ℝ u (capBoundaryEmbed d r hr0 hr1 w)
                (colatitudeTangent d (capBoundaryEmbed d r hr0 hr1 w)) -
            u (capBoundaryEmbed d r hr0 hr1 w) *
              fderiv ℝ p (capBoundaryEmbed d r hr0 hr1 w)
                (colatitudeTangent d (capBoundaryEmbed d r hr0 hr1 w)))
          ∂TauCeti.riemannianVolume (𝓡 d)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have h1 := setIntegral_range_sphericalCapVal_mul_laplaceBeltrami_sub d r hr0 hr1
    (fun q hq ↦ (hp q hq).contMDiffAt.comp q (contMDiff_coe_sphere q))
    (fun q hq ↦ (hu q hq).contMDiffAt.comp q (contMDiff_coe_sphere q))
  refine h1.trans (congrArg ((2 * r / (1 + r ^ 2)) ^ d * ·)
    (integral_congr_ae (Eventually.of_forall fun w ↦ ?_)))
  have hw : capBoundaryEmbed d r hr0 hr1 w ∈ Set.range (sphericalCapVal d r hr0 hr1) :=
    ⟨((boundarySphericalCapDiffeomorph d r hr0 hr1).symm w).1,
      sphericalCapVal_boundarySphericalCapDiffeomorph_symm d r hr0 hr1 w⟩
  dsimp only
  rw [inner_mgradient_coe_colatitudeVector d ((hu _ hw).differentiableAt (by norm_num)),
    inner_mgradient_coe_colatitudeVector d ((hp _ hw).differentiableAt (by norm_num))]
  rfl

end CapGreenIdentity

/-! ### Section 2: Upper-Hemisphere Green's Second Identity and Equatorial Corollary -/

section EquatorialGreenIdentity

private def capPt (d : ℕ) (t : ℝ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  (1 + t ^ 2)⁻¹ • ((2 * t) • equatorLinearIsometry d w +
    (1 - t ^ 2) • EuclideanSpace.single (Fin.last (d + 1)) 1)

private def capTan (d : ℕ) (t : ℝ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  (1 + t ^ 2)⁻¹ • ((1 - t ^ 2) • equatorLinearIsometry d w -
    (2 * t) • EuclideanSpace.single (Fin.last (d + 1)) 1)

private def capRadiusSeq (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 2)

private lemma capRadiusSeq_pos (m : ℕ) : 0 < capRadiusSeq m :=
  sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))

private lemma capRadiusSeq_half_le (m : ℕ) : (1 / 2 : ℝ) ≤ capRadiusSeq m := by
  have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm
  linarith [show capRadiusSeq m = 1 - 1 / ((m : ℝ) + 2) from rfl]

private lemma capRadiusSeq_lt_one (m : ℕ) : capRadiusSeq m < 1 :=
  sub_lt_self 1 (by positivity)

private lemma tendsto_capRadiusSeq : Tendsto capRadiusSeq atTop (𝓝 (1 : ℝ)) := by
  have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsub : Tendsto capRadiusSeq atTop (𝓝 ((1 : ℝ) - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  simpa only [sub_zero] using hsub

private lemma capPt_mem_sphere (d : ℕ) (t : ℝ)
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    capPt d t w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  let eLast : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single (Fin.last (d + 1)) 1
  have hw1 : ‖(w : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hsq : ‖(2 * t) • equatorLinearIsometry d w + (1 - t ^ 2) • eLast‖ ^ 2 = (1 + t ^ 2) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, (equatorLinearIsometry d).norm_map, hw1,
      mul_one, sq_abs, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
      sq_abs, real_inner_smul_left, real_inner_smul_right,
      inner_equatorLinearIsometry_single_last]; ring
  rw [capPt, norm_smul, Real.norm_of_nonneg (by positivity),
    show ‖(2 * t) • equatorLinearIsometry d w + (1 - t ^ 2) • eLast‖ = 1 + t ^ 2 by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)],
    inv_mul_cancel₀ (by positivity)]

private lemma continuous_capPt (d : ℕ) :
    Continuous (fun z : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      capPt d z.1 z.2) :=
  (((continuous_const (y := (1 : ℝ))).add (continuous_fst.pow 2)).inv₀
      fun z ↦ by dsimp; exact (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg z.1)).ne').smul
    (((continuous_const.mul continuous_fst).smul
      ((equatorLinearIsometry d).continuous.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_const.sub (continuous_fst.pow 2)).smul continuous_const))

private lemma continuous_capTan (d : ℕ) :
    Continuous (fun z : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      capTan d z.1 z.2) :=
  (((continuous_const (y := (1 : ℝ))).add (continuous_fst.pow 2)).inv₀
      fun z ↦ by dsimp; exact (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg z.1)).ne').smul
    (((continuous_const.sub (continuous_fst.pow 2)).smul
      ((equatorLinearIsometry d).continuous.comp (continuous_subtype_val.comp continuous_snd))).sub
      ((continuous_const.mul continuous_fst).smul continuous_const))

private lemma tendsto_setIntegral_range_sphericalCapVal (d : ℕ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hf : IntegrableOn f {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
        0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))}
      (TauCeti.riemannianVolume (𝓡 (d + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1))) :
    Tendsto (fun m : ℕ ↦
        ∫ q in Set.range (sphericalCapVal d (capRadiusSeq m)
            (capRadiusSeq_pos m) (capRadiusSeq_lt_one m)), f q
          ∂TauCeti.riemannianVolume (𝓡 (d + 1))
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1))
      atTop
      (𝓝 (∫ q in {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
          0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))}, f q
        ∂TauCeti.riemannianVolume (𝓡 (d + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1))) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  let Ω : Set S := {q : S | 0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))}
  let K : ℕ → Set S := fun m ↦
    Set.range (sphericalCapVal d (capRadiusSeq m) (capRadiusSeq_pos m) (capRadiusSeq_lt_one m))
  have hK_sub : ∀ m, K m ⊆ Ω := fun m q ⟨x, hx⟩ ↦ hx ▸ sphericalCapVal_last_pos d _ _ _ x
  have hK_meas : ∀ m, MeasurableSet (K m) := fun m ↦
    ((contMDiff_sphericalCapVal d _ _ _).continuous.isClosedEmbedding
      (sphericalCapVal_injective d _ _ _)).isClosed_range.measurableSet
  have hΩ_meas : MeasurableSet Ω :=
    (isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (d + 1))).continuous.comp
      continuous_subtype_val)).measurableSet
  have hq_lim : ∀ q : S, Tendsto (fun m ↦ (K m).indicator f q) atTop (𝓝 (Ω.indicator f q)) := by
    intro q
    by_cases hq : q ∈ Ω
    · have hq0 : 0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) := hq
      have hthr : Tendsto (fun m : ℕ ↦ (1 - capRadiusSeq m ^ 2) / (1 + capRadiusSeq m ^ 2))
          atTop (𝓝 0) := by
        have hnum : Tendsto (fun m : ℕ ↦ 1 - capRadiusSeq m ^ 2) atTop (𝓝 (0 : ℝ)) := by
          simpa only [one_pow, sub_self] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_capRadiusSeq.pow 2)
        have hden : Tendsto (fun m : ℕ ↦ 1 + capRadiusSeq m ^ 2) atTop (𝓝 (2 : ℝ)) := by
          simpa only [one_pow, one_add_one_eq_two] using
            (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_capRadiusSeq.pow 2)
        have hdiv0 : Tendsto (fun m : ℕ ↦ (1 - capRadiusSeq m ^ 2) / (1 + capRadiusSeq m ^ 2))
            atTop (𝓝 ((0 : ℝ) / 2)) := hnum.div hden (by norm_num)
        simpa only [zero_div] using hdiv0
      have hev : ∀ᶠ m in atTop, (K m).indicator f q = f q := by
        filter_upwards [hthr.eventually (gt_mem_nhds hq0)] with m hm
        have hmem : q ∈ K m := by
          change q ∈ Set.range (sphericalCapVal d (capRadiusSeq m)
            (capRadiusSeq_pos m) (capRadiusSeq_lt_one m))
          rw [range_sphericalCapVal]
          exact hm.le
        exact Set.indicator_of_mem hmem f
      rw [Set.indicator_of_mem hq]
      exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦ hm.symm)
    · simp only [Set.indicator_of_notMem hq,
        Set.indicator_of_notMem (fun h ↦ hq (hK_sub _ h))]
      exact tendsto_const_nhds
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun q : S ↦ ‖Ω.indicator f q‖)
    (fun m ↦ ((hf.mono_set (hK_sub m)).integrable_indicator (hK_meas m)).aestronglyMeasurable)
    ((hf.integrable_indicator hΩ_meas).norm)
    (fun m ↦ Eventually.of_forall fun q ↦ by
      by_cases hq : q ∈ K m
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hK_sub m hq)]
      · rw [Set.indicator_of_notMem hq, norm_zero]; exact norm_nonneg _)
    (Eventually.of_forall hq_lim)
  simpa only [MeasureTheory.integral_indicator (hK_meas _),
    MeasureTheory.integral_indicator hΩ_meas] using htend

private lemma tendsto_capFactor_mul_integral_sphere (d : ℕ)
    (g : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    (hg : ContinuousOn (fun p₀ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        g p₀.1 p₀.2)
      ((Icc (1 / 2 : ℝ) 1) ×ˢ
        (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))) :
    Tendsto (fun m : ℕ ↦
        (2 * capRadiusSeq m / (1 + capRadiusSeq m ^ 2)) ^ d *
          ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g (capRadiusSeq m) w
            ∂TauCeti.riemannianVolume (𝓡 d)
              (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
      atTop
      (𝓝 (∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g 1 w
        ∂TauCeti.riemannianVolume (𝓡 d)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  obtain ⟨p_max, -, hp_max⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(1, ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩),
      ⟨by norm_num, le_rfl⟩, mem_univ _⟩ hg.norm
  have hint : Tendsto (fun m : ℕ ↦
      ∫ w : S, g (capRadiusSeq m) w ∂TauCeti.riemannianVolume (𝓡 d) S) atTop
      (𝓝 (∫ w : S, g 1 w ∂TauCeti.riemannianVolume (𝓡 d) S)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : S ↦ ‖g p_max.1 p_max.2‖)
      (fun m ↦ (continuousOn_univ.mp (hg.comp
        (continuous_const.prodMk continuous_id).continuousOn fun w _ ↦
          ⟨⟨capRadiusSeq_half_le m, (capRadiusSeq_lt_one m).le⟩, mem_univ w⟩)).aestronglyMeasurable)
      (integrable_const (μ := TauCeti.riemannianVolume (𝓡 d) S) _)
      (fun m ↦ Eventually.of_forall fun w ↦
        hp_max (a := (capRadiusSeq m, w))
          ⟨⟨capRadiusSeq_half_le m, (capRadiusSeq_lt_one m).le⟩, mem_univ w⟩)
      (Eventually.of_forall fun w ↦ by
        have hcw : ContinuousWithinAt (fun t ↦ g t w) (Icc (1 / 2 : ℝ) 1) 1 :=
          (hg.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, mem_univ w⟩).continuousWithinAt ⟨by norm_num, le_rfl⟩
        exact hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_capRadiusSeq (Eventually.of_forall fun m ↦
            ⟨capRadiusSeq_half_le m, (capRadiusSeq_lt_one m).le⟩)))
  have hfac : Tendsto (fun m : ℕ ↦ (2 * capRadiusSeq m / (1 + capRadiusSeq m ^ 2)) ^ d)
      atTop (𝓝 1) := by
    have hnum : Tendsto (fun m : ℕ ↦ 2 * capRadiusSeq m) atTop (𝓝 (2 : ℝ)) := by
      simpa only [mul_one] using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_capRadiusSeq
    have hden : Tendsto (fun m : ℕ ↦ 1 + capRadiusSeq m ^ 2) atTop (𝓝 (2 : ℝ)) := by
      simpa only [one_pow, one_add_one_eq_two] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_capRadiusSeq.pow 2)
    have hq : Tendsto (fun m : ℕ ↦ 2 * capRadiusSeq m / (1 + capRadiusSeq m ^ 2))
        atTop (𝓝 (1 : ℝ)) := by
      have hdiv2 : Tendsto (fun m : ℕ ↦ 2 * capRadiusSeq m / (1 + capRadiusSeq m ^ 2))
          atTop (𝓝 ((2 : ℝ) / 2)) := hnum.div hden (by norm_num)
      simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0)] using hdiv2
    simpa only [one_pow] using hq.pow d
  simpa only [one_mul] using hfac.mul hint

private lemma continuousOn_laplaceBeltrami_sphere_of_contMDiffOn (d : ℕ)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)} (hU : IsOpen U)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hf : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ) 2 f U) :
    ContinuousOn (Manifold.laplaceBeltrami (𝓡 (d + 1)) f) U := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let _ : IsManifold (𝓡 (d + 1)) 2 S := IsManifold.of_le (n := ω) (by simp)
  let _ : IsManifold (𝓡 (d + 1)) ((1 : ℕ∞ω) + 1) S := by
    rw [one_add_one_eq_two]; infer_instance
  let _ : IsManifold (𝓡 (d + 1)) ((0 : ℕ∞ω) + 1 + 1) S := by
    rw [zero_add, one_add_one_eq_two]; infer_instance
  let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 E
      (fun x : S ↦ TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad : ContMDiffOn (𝓡 (d + 1)) ((𝓡 (d + 1)).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E y (Manifold.mgradient (𝓡 (d + 1)) f y)) U := fun x hx ↦
    (contMDiffAt_mgradient (I := 𝓡 (d + 1)) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
  have hA := CovariantDerivative.contMDiffOn_leviCivitaConnection (n := 0) (m := 2) (k := 1)
    hU (by norm_num) (by norm_num) hgrad
  refine fun x hx ↦ ?_
  let _ : ContMDiffVectorBundle 0 E (TangentSpace (𝓡 (d + 1)) : S → Type _) (𝓡 (d + 1)) :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace (𝓡 (d + 1))) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have hUe_open : IsOpen (U ∩ e.baseSet) := hU.inter e.open_baseSet
  have heh : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ, E →L[ℝ] E) 0
      (fun y ↦ (eh ⟨y, CovariantDerivative.leviCivitaConnection (𝓡 (d + 1)) S
        (Manifold.mgradient (𝓡 (d + 1)) f) y⟩).2) (U ∩ e.baseSet) := by
    rw [← eh.contMDiffOn_section_iff hUe_open (inter_subset_right.trans (by simp [eh]))]
    exact hA.mono inter_subset_left
  have ht : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ) 0 (fun y ↦ TauCeti.traceCLM ℝ E
      ((eh ⟨y, CovariantDerivative.leviCivitaConnection (𝓡 (d + 1)) S
        (Manifold.mgradient (𝓡 (d + 1)) f) y⟩).2)) (U ∩ e.baseSet) :=
    ContMDiffOn.clm_apply contMDiffOn_const heh
  have hEq : ∀ y ∈ U ∩ e.baseSet, TauCeti.traceCLM ℝ E
      ((eh ⟨y, CovariantDerivative.leviCivitaConnection (𝓡 (d + 1)) S
        (Manifold.mgradient (𝓡 (d + 1)) f) y⟩).2) =
      Manifold.laplaceBeltrami (𝓡 (d + 1)) f y := fun y hy ↦ by
    let L := e.continuousLinearEquivAt ℝ y hy.2
    have hconj : (eh ⟨y, CovariantDerivative.leviCivitaConnection (𝓡 (d + 1)) S
          (Manifold.mgradient (𝓡 (d + 1)) f) y⟩).2 =
        L.toContinuousLinearMap.comp
          ((CovariantDerivative.leviCivitaConnection (𝓡 (d + 1)) S
            (Manifold.mgradient (𝓡 (d + 1)) f) y).comp L.symm.toContinuousLinearMap) := by
      ext v; simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
        Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
        e.continuousLinearMapAt_apply_of_mem ℝ hy.2]
    rw [hconj, TauCeti.traceCLM_apply, laplaceBeltrami_def, divergence_def]
    exact LinearMap.trace_conj' _ L.toLinearEquiv
  exact ((ht.congr (fun y hy ↦ (hEq y hy).symm)).continuousOn.continuousAt
    (hUe_open.mem_nhds ⟨hx, mem_baseSet_trivializationAt E (TangentSpace (𝓡 (d + 1))) x⟩))
    |>.continuousWithinAt

private lemma continuousOn_inner_mgradient_colatitudeVector (d : ℕ)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)} (hU : IsOpen U)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hf : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ) 2 f U)
    (hsub : ∀ p₀ ∈ (Icc (1 / 2 : ℝ) 1) ×ˢ
        (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
      (⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) ∈ U) :
    ContinuousOn (fun p₀ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        inner ℝ (Manifold.mgradient (𝓡 (d + 1)) f
          ⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩)
          (colatitudeVector d ⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩))
      ((Icc (1 / 2 : ℝ) 1) ×ˢ univ) := by
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  let b := EuclideanSpace.basisFun (Fin (d + 2)) ℝ
  have hq_cont : Continuous (fun p₀ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      (⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩ : S1)) :=
    (continuous_capPt d).subtype_mk (fun p₀ ↦ capPt_mem_sphere d p₀.1 p₀.2)
  have hcol_eq : ∀ p₀ ∈ (Icc (1 / 2 : ℝ) 1) ×ˢ
      (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
      colatitudeTangent d ⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩ =
        capTan d p₀.1 p₀.2 := fun p₀ hp₀ ↦ by
    rcases eq_or_lt_of_le hp₀.1.2 with ht1 | ht1
    · have hq : (⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩ : S1) =
          ⟨equatorLinearIsometry d p₀.2, by dsimp only [S1]; simp⟩ :=
        Subtype.ext (by ext i; simp [capPt, ht1]; ring)
      rw [hq, colatitudeTangent_equator]
      ext i
      simp only [capTan, ht1, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
        PiLp.single_apply, smul_eq_mul]
      split_ifs <;> norm_num
    · have ht0 : 0 < p₀.1 := lt_of_lt_of_le (by norm_num) hp₀.1.1
      set y_bd := (boundarySphericalCapDiffeomorph d p₀.1 ht0 ht1).symm p₀.2
      have hq : (⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩ : S1) =
          sphericalCapVal d p₀.1 ht0 ht1 y_bd.1 :=
        Subtype.ext (by simp [y_bd, capPt])
      rw [hq, colatitudeTangent_sphericalCapVal_boundary d p₀.1 ht0 ht1 y_bd.2]
      simp [y_bd, capTan]
  let φ : Fin (d + 2) → S1 → ℝ := fun j y ↦
    (innerSL ℝ (b j)) (y : EuclideanSpace ℝ (Fin (d + 2)))
  have hmv_cont : ∀ j : Fin (d + 2), ContinuousOn (fun q : S1 ↦
      mvfderiv (𝓡 (d + 1)) f q
        (Manifold.mgradient (𝓡 (d + 1)) (φ j) q)) U := by
    intro j
    have hφ : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (φ j) :=
      (innerSL ℝ (b j)).contDiff.contMDiff.comp
        (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1))
    have hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞
        (T% (fun q : S1 ↦ Manifold.mgradient (𝓡 (d + 1)) (φ j) q)) :=
      Manifold.contMDiff_mgradient hφ
    exact (hf.contMDiffOn_mvfderiv_apply hU (hX.contMDiffOn.of_le (by simp))
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn
  let ψ : Fin (d + 2) → ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ :=
    fun j p₀ ↦ inner ℝ (b j) (capTan d p₀.1 p₀.2) *
      mvfderiv (𝓡 (d + 1)) f ⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩
        (Manifold.mgradient (𝓡 (d + 1)) (φ j)
          ⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩)
  have hψ_cont : ∀ j : Fin (d + 2), ContinuousOn (ψ j) ((Icc (1 / 2 : ℝ) 1) ×ˢ univ) := fun j ↦
    (((innerSL ℝ (b j)).continuous.comp (continuous_capTan d)).continuousOn.mul
      ((hmv_cont j).comp hq_cont.continuousOn hsub))
  have hsum_cont : ContinuousOn (fun p₀ ↦ ∑ j : Fin (d + 2), ψ j p₀)
      ((Icc (1 / 2 : ℝ) 1) ×ˢ univ) := by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin (d + 2)))
      (by simpa using continuousOn_const) fun j s hj ih ↦ ?_
    have heq : (fun p₀ ↦ ∑ k ∈ insert j s, ψ k p₀) =
        fun p₀ ↦ ψ j p₀ + ∑ k ∈ s, ψ k p₀ := by
      funext p₀; exact Finset.sum_insert hj
    rw [heq]
    exact (hψ_cont j).add ih
  refine hsum_cont.congr fun p₀ hp₀ ↦ ?_
  set q : S1 := ⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩
  rw [colatitudeVector_eq_sum_mgradient d b q, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, Manifold.inner_mgradient, hcol_eq p₀ hp₀]
  rfl

/-- **Canonical Green's second identity on the upper hemisphere of `S^{d+1}`**:
for `p, u : S^{d+1} → ℝ` that are `C²` on an open neighborhood `U` of the closed upper hemisphere
`{q ∈ S^{d+1} | 0 ≤ q_{d+1}}`, the interior integral of `p Δ u - u Δ p` over the open upper
hemisphere equals the equatorial integral of `p ∂_ν u - u ∂_ν p`. -/
theorem integral_upperHemisphere_mul_laplaceBeltrami_sub (d : ℕ)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)} (hU_open : IsOpen U)
    (hU_sub : {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
        0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} ⊆ U)
    {p u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hp : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ) 2 p U)
    (hu : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ) 2 u U) :
    ∫ q in {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
        0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))},
        (p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) u q -
          u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) p q)
        ∂TauCeti.riemannianVolume (𝓡 (d + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (p ⟨equatorLinearIsometry d y, by simp⟩ *
            inner ℝ (Manifold.mgradient (𝓡 (d + 1)) u ⟨equatorLinearIsometry d y, by simp⟩)
              (colatitudeVector d ⟨equatorLinearIsometry d y, by simp⟩) -
          u ⟨equatorLinearIsometry d y, by simp⟩ *
            inner ℝ (Manifold.mgradient (𝓡 (d + 1)) p ⟨equatorLinearIsometry d y, by simp⟩)
              (colatitudeVector d ⟨equatorLinearIsometry d y, by simp⟩))
        ∂TauCeti.riemannianVolume (𝓡 d)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  let Ω_cl : Set S1 := {q : S1 | 0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))}
  let F_int : S1 → ℝ := fun q ↦
    p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) u q -
      u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) p q
  have hF_cont : ContinuousOn F_int U :=
    (hp.continuousOn.mul (continuousOn_laplaceBeltrami_sphere_of_contMDiffOn d hU_open hu)).sub
      (hu.continuousOn.mul (continuousOn_laplaceBeltrami_sphere_of_contMDiffOn d hU_open hp))
  have hΩ_comp : IsCompact Ω_cl := isCompact_univ.of_isClosed_subset
    (isClosed_le continuous_const ((EuclideanSpace.proj (Fin.last (d + 1))).continuous.comp
      continuous_subtype_val)) (subset_univ _)
  have hint_cl : IntegrableOn F_int Ω_cl (TauCeti.riemannianVolume (𝓡 (d + 1)) S1) :=
    (hF_cont.mono hU_sub).integrableOn_compact hΩ_comp
  have hlhs := tendsto_setIntegral_range_sphericalCapVal d
    (hint_cl.mono_set fun q (hq : 0 < _) ↦ hq.le)
  have hsub : ∀ p₀ ∈ (Icc (1 / 2 : ℝ) 1) ×ˢ
      (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
      (⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩ : S1) ∈ U := fun p₀ hp₀ ↦
    hU_sub <| by
      simp only [Set.mem_ofPred_eq, capPt, PiLp.smul_apply, PiLp.add_apply,
        equatorLinearIsometry_apply_last, smul_eq_mul, mul_zero, zero_add,
        PiLp.single_apply, ite_true, mul_one]
      exact mul_nonneg (by positivity) (by nlinarith [hp₀.1.1, hp₀.1.2])
  let g : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ := fun t w ↦
    let q : S1 := ⟨capPt d t w, capPt_mem_sphere d t w⟩
    p q * inner ℝ (Manifold.mgradient (𝓡 (d + 1)) u q) (colatitudeVector d q) -
      u q * inner ℝ (Manifold.mgradient (𝓡 (d + 1)) p q) (colatitudeVector d q)
  have hq_cont : Continuous (fun p₀ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      (⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩ : S1)) :=
    (continuous_capPt d).subtype_mk _
  have hg_cont : ContinuousOn (fun p₀ ↦ g p₀.1 p₀.2) ((Icc (1 / 2 : ℝ) 1) ×ˢ univ) :=
    ((hp.continuousOn.comp hq_cont.continuousOn hsub).mul
      (continuousOn_inner_mgradient_colatitudeVector d hU_open hu hsub)).sub
      ((hu.continuousOn.comp hq_cont.continuousOn hsub).mul
        (continuousOn_inner_mgradient_colatitudeVector d hU_open hp hsub))
  have hrhs := tendsto_capFactor_mul_integral_sphere d g hg_cont
  have h_eq : ∀ m : ℕ,
      ∫ q in Set.range (sphericalCapVal d (capRadiusSeq m)
          (capRadiusSeq_pos m) (capRadiusSeq_lt_one m)), F_int q
        ∂TauCeti.riemannianVolume (𝓡 (d + 1)) S1 =
      (2 * capRadiusSeq m / (1 + capRadiusSeq m ^ 2)) ^ d *
        ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g (capRadiusSeq m) w
          ∂TauCeti.riemannianVolume (𝓡 d)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := fun m ↦ by
    have hcap := setIntegral_range_sphericalCapVal_mul_laplaceBeltrami_sub d (capRadiusSeq m)
      (capRadiusSeq_pos m) (capRadiusSeq_lt_one m)
      (fun q hq ↦ hp.contMDiffAt (hU_open.mem_nhds (hU_sub (by
        obtain ⟨x, rfl⟩ := hq; exact (sphericalCapVal_last_pos d _ _ _ x).le))))
      (fun q hq ↦ hu.contMDiffAt (hU_open.mem_nhds (hU_sub (by
        obtain ⟨x, rfl⟩ := hq; exact (sphericalCapVal_last_pos d _ _ _ x).le))))
    refine hcap.trans (congrArg _ (integral_congr_ae (Eventually.of_forall fun w ↦ ?_)))
    have hpt : capBoundaryEmbed d (capRadiusSeq m) (capRadiusSeq_pos m) (capRadiusSeq_lt_one m) w =
        ⟨capPt d (capRadiusSeq m) w, capPt_mem_sphere d (capRadiusSeq m) w⟩ :=
      Subtype.ext (coe_capBoundaryEmbed d _ _ _ w)
    dsimp only [g]
    rw [hpt]
  have h1 : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (⟨capPt d 1 y, capPt_mem_sphere d 1 y⟩ : S1) =
        ⟨equatorLinearIsometry d y, by dsimp only [S1]; simp⟩ :=
    fun y ↦ Subtype.ext (by ext i; simp [capPt]; ring)
  have hlim_eq : (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ g 1 y) =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        p ⟨equatorLinearIsometry d y, by simp⟩ *
          inner ℝ (Manifold.mgradient (𝓡 (d + 1)) u ⟨equatorLinearIsometry d y, by simp⟩)
            (colatitudeVector d ⟨equatorLinearIsometry d y, by simp⟩) -
        u ⟨equatorLinearIsometry d y, by simp⟩ *
          inner ℝ (Manifold.mgradient (𝓡 (d + 1)) p ⟨equatorLinearIsometry d y, by simp⟩)
            (colatitudeVector d ⟨equatorLinearIsometry d y, by simp⟩) := by
    funext y; dsimp only [g]; rw [h1 y]
  rw [hlim_eq] at hrhs
  exact tendsto_nhds_unique hlhs (hrhs.congr' (Eventually.of_forall fun m ↦ (h_eq m).symm))

/-- **Green's second identity on the upper hemisphere of `S^{d+1}` with `C¹` boundary extensions**:
if `p, u : ℝ^{d+2} → ℝ` are `C²` on the open upper hemisphere with `p Δ u - u Δ p` integrable
there, and agree on `W_p ∩ {x | 0 ≤ x_{d+1}}` and `W_u ∩ {x | 0 ≤ x_{d+1}}` with `C¹` functions
`pExt` and `uExt` on open neighborhoods `W_p, W_u` of the closed upper hemisphere, then
`∫_{S_+^{d+1}} (p Δ u - u Δ p) dV = ∫_{S^d} (p (-∂_{e_{d+1}} uExt) - u (-∂_{e_{d+1}} pExt)) dσ`. -/
theorem integral_upperHemisphere_mul_laplaceBeltrami_sub_of_ext (d : ℕ)
    (p u pExt uExt : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (W_p : Set (EuclideanSpace ℝ (Fin (d + 2)))) (hW_p_open : IsOpen W_p)
    (hW_p_sub : {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
      0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} ⊆ Subtype.val ⁻¹' W_p)
    (hp_smooth : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) →
      ContDiffAt ℝ 2 p (q : EuclideanSpace ℝ (Fin (d + 2))))
    (hpExt_smooth : ContDiffOn ℝ 1 pExt W_p)
    (hpExt_eq : Set.EqOn p pExt
      (W_p ∩ {x : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ x (Fin.last (d + 1))}))
    (W_u : Set (EuclideanSpace ℝ (Fin (d + 2)))) (hW_u_open : IsOpen W_u)
    (hW_u_sub : {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
      0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} ⊆ Subtype.val ⁻¹' W_u)
    (hu_smooth : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) →
      ContDiffAt ℝ 2 u (q : EuclideanSpace ℝ (Fin (d + 2))))
    (huExt_smooth : ContDiffOn ℝ 1 uExt W_u)
    (huExt_eq : Set.EqOn u uExt
      (W_u ∩ {x : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ x (Fin.last (d + 1))}))
    (hint : IntegrableOn (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (u ∘ Subtype.val) q -
          u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (p ∘ Subtype.val) q)
      {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
        0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))}
      (TauCeti.riemannianVolume (𝓡 (d + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1))) :
    ∫ q in {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
        0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))},
        (p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (u ∘ Subtype.val) q -
          u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (p ∘ Subtype.val) q)
        ∂TauCeti.riemannianVolume (𝓡 (d + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (p (equatorLinearIsometry d y) *
           (-fderiv ℝ uExt (equatorLinearIsometry d y)
             (EuclideanSpace.single (Fin.last (d + 1)) 1)) -
         u (equatorLinearIsometry d y) *
           (-fderiv ℝ pExt (equatorLinearIsometry d y)
             (EuclideanSpace.single (Fin.last (d + 1)) 1)))
        ∂TauCeti.riemannianVolume (𝓡 d)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  let eLast : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single (Fin.last (d + 1)) 1
  have hopen_pos : IsOpen {x : EuclideanSpace ℝ (Fin (d + 2)) | 0 < x (Fin.last (d + 1))} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last (d + 1))).continuous
  have hG_mem : ∀ p₀ ∈ (Icc (1 / 2 : ℝ) 1) ×ˢ
      (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
      capPt d p₀.1 p₀.2 ∈ W_p ∩ W_u := fun p₀ hp₀ ↦ by
    have hq0 : (⟨capPt d p₀.1 p₀.2, capPt_mem_sphere d p₀.1 p₀.2⟩ : S1) ∈
        {q : S1 | 0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} := by
      simp only [Set.mem_ofPred_eq, capPt, PiLp.smul_apply, PiLp.add_apply,
        equatorLinearIsometry_apply_last, smul_eq_mul, mul_zero, zero_add,
        PiLp.single_apply, ite_true, mul_one]
      exact mul_nonneg (by positivity) (by nlinarith [hp₀.1.1, hp₀.1.2])
    exact ⟨hW_p_sub hq0, hW_u_sub hq0⟩
  let g : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ := fun t w ↦
    pExt (capPt d t w) * fderiv ℝ uExt (capPt d t w) (capTan d t w) -
      uExt (capPt d t w) * fderiv ℝ pExt (capPt d t w) (capTan d t w)
  have hg_cont : ContinuousOn (fun p₀ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      g p₀.1 p₀.2) ((Icc (1 / 2 : ℝ) 1) ×ˢ univ) := by
    have hDF_prod : ∀ {f : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
        {S : Set (EuclideanSpace ℝ (Fin (d + 2)))}, IsOpen S → ContDiffOn ℝ 1 f S →
        (∀ p₀ ∈ (Icc (1 / 2 : ℝ) 1) ×ˢ
          (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
          capPt d p₀.1 p₀.2 ∈ S) →
        ContinuousOn (fun p₀ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          fderiv ℝ f (capPt d p₀.1 p₀.2) (capTan d p₀.1 p₀.2))
          ((Icc (1 / 2 : ℝ) 1) ×ˢ univ) := fun hS hf hsub ↦
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (((hf.continuousOn_fderiv_of_isOpen hS le_rfl).comp
          (continuous_capPt d).continuousOn hsub).prodMk
          (continuous_capTan d).continuousOn)).congr fun _ _ ↦ rfl
    exact ((hpExt_smooth.continuousOn.comp (continuous_capPt d).continuousOn
        fun p₀ hp₀ ↦ (hG_mem p₀ hp₀).1).mul
      (hDF_prod hW_u_open huExt_smooth fun p₀ hp₀ ↦ (hG_mem p₀ hp₀).2)).sub
      ((huExt_smooth.continuousOn.comp (continuous_capPt d).continuousOn
        fun p₀ hp₀ ↦ (hG_mem p₀ hp₀).2).mul
      (hDF_prod hW_p_open hpExt_smooth fun p₀ hp₀ ↦ (hG_mem p₀ hp₀).1))
  have hlhs := tendsto_setIntegral_range_sphericalCapVal d hint
  have hrhs := tendsto_capFactor_mul_integral_sphere d g hg_cont
  have h_eq : ∀ m : ℕ,
      ∫ q in Set.range (sphericalCapVal d (capRadiusSeq m)
          (capRadiusSeq_pos m) (capRadiusSeq_lt_one m)),
          (p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (u ∘ Subtype.val) q -
            u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (p ∘ Subtype.val) q)
        ∂TauCeti.riemannianVolume (𝓡 (d + 1)) S1 =
      (2 * capRadiusSeq m / (1 + capRadiusSeq m ^ 2)) ^ d *
        ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g (capRadiusSeq m) w
          ∂TauCeti.riemannianVolume (𝓡 d)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := fun m ↦ by
    have hcap := integral_sphericalCap_mul_laplaceBeltrami_sub_ambient d (capRadiusSeq m)
      (capRadiusSeq_pos m) (capRadiusSeq_lt_one m)
      (fun q ⟨x, hx⟩ ↦ hp_smooth q (hx ▸ sphericalCapVal_last_pos d _ _ _ x))
      (fun q ⟨x, hx⟩ ↦ hu_smooth q (hx ▸ sphericalCapVal_last_pos d _ _ _ x))
    refine hcap.trans (congrArg _ (integral_congr_ae (Eventually.of_forall fun w ↦ ?_)))
    set q := capBoundaryEmbed d (capRadiusSeq m) (capRadiusSeq_pos m) (capRadiusSeq_lt_one m) w
    set y_bd := (boundarySphericalCapDiffeomorph d (capRadiusSeq m)
      (capRadiusSeq_pos m) (capRadiusSeq_lt_one m)).symm w
    have hq_eq : q = sphericalCapVal d (capRadiusSeq m)
        (capRadiusSeq_pos m) (capRadiusSeq_lt_one m) y_bd.1 :=
      (sphericalCapVal_boundarySphericalCapDiffeomorph_symm d _ _ _ w).symm
    have hq_pos : 0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) := by
      rw [hq_eq]
      exact sphericalCapVal_last_pos d _ _ _ _
    have hcol : colatitudeTangent d q = capTan d (capRadiusSeq m) w := by
      rw [hq_eq, colatitudeTangent_sphericalCapVal_boundary d _ _ _ y_bd.2]
      simp [y_bd, capTan]
    have hp_ev : p =ᶠ[𝓝 (q : EuclideanSpace ℝ (Fin (d + 2)))] pExt := by
      filter_upwards [(hW_p_open.inter hopen_pos).mem_nhds ⟨hW_p_sub hq_pos.le, hq_pos⟩]
        with z hz
      exact hpExt_eq ⟨hz.1, Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hz.2))⟩
    have hu_ev : u =ᶠ[𝓝 (q : EuclideanSpace ℝ (Fin (d + 2)))] uExt := by
      filter_upwards [(hW_u_open.inter hopen_pos).mem_nhds ⟨hW_u_sub hq_pos.le, hq_pos⟩]
        with z hz
      exact huExt_eq ⟨hz.1, Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hz.2))⟩
    have hq_coe : (q : EuclideanSpace ℝ (Fin (d + 2))) = capPt d (capRadiusSeq m) w := by
      simp [q, capPt]
    dsimp only
    rw [hcol, hp_ev.eq_of_nhds, hp_ev.fderiv_eq, hu_ev.eq_of_nhds, hu_ev.fderiv_eq]
    simp only [g, hq_coe]
  have hlim_eq : (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ g 1 y) =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        p (equatorLinearIsometry d y) * (-fderiv ℝ uExt (equatorLinearIsometry d y) eLast) -
          u (equatorLinearIsometry d y) * (-fderiv ℝ pExt (equatorLinearIsometry d y) eLast) := by
    funext y
    have hpt1 : capPt d 1 y = equatorLinearIsometry d y := by
      ext i; simp [capPt]; ring
    have htan1 : capTan d 1 y = -eLast := by
      ext i
      simp only [capTan, eLast, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
        PiLp.single_apply, smul_eq_mul]
      split_ifs <;> norm_num
    have hy0 : (⟨equatorLinearIsometry d y, by dsimp only [S1]; simp⟩ : S1) ∈
        {q : S1 | 0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} := by
      simp [Set.mem_ofPred_eq]
    dsimp only [g]
    rw [hpt1, htan1, map_neg, map_neg,
      hpExt_eq ⟨hW_p_sub hy0, Set.mem_ofPred.mpr (by simp)⟩,
      huExt_eq ⟨hW_u_sub hy0, Set.mem_ofPred.mpr (by simp)⟩]
  rw [hlim_eq] at hrhs
  exact tendsto_nhds_unique hlhs (hrhs.congr' (Eventually.of_forall fun m ↦ (h_eq m).symm))

/-- **Canonical ambient Green's second identity on the upper hemisphere of `S^{d+1}`**:
symmetric specialization of `integral_upperHemisphere_mul_laplaceBeltrami_sub` to
`p, u : ℝ^{d+2} → ℝ` that are `C²` on open neighborhoods of the closed upper hemisphere. -/
theorem integral_upperHemisphere_mul_laplaceBeltrami_sub_ambient (d : ℕ)
    (p u : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (W_p : Set (EuclideanSpace ℝ (Fin (d + 2)))) (hW_p_open : IsOpen W_p)
    (hW_p_sub : {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
      0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} ⊆ Subtype.val ⁻¹' W_p)
    (hp : ContDiffOn ℝ 2 p W_p)
    (W_u : Set (EuclideanSpace ℝ (Fin (d + 2)))) (hW_u_open : IsOpen W_u)
    (hW_u_sub : {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
      0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} ⊆ Subtype.val ⁻¹' W_u)
    (hu : ContDiffOn ℝ 2 u W_u) :
    ∫ q in {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
        0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))},
        (p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (u ∘ Subtype.val) q -
          u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (p ∘ Subtype.val) q)
        ∂TauCeti.riemannianVolume (𝓡 (d + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (p (equatorLinearIsometry d y) *
           (-fderiv ℝ u (equatorLinearIsometry d y)
             (EuclideanSpace.single (Fin.last (d + 1)) 1)) -
         u (equatorLinearIsometry d y) *
           (-fderiv ℝ p (equatorLinearIsometry d y)
             (EuclideanSpace.single (Fin.last (d + 1)) 1)))
        ∂TauCeti.riemannianVolume (𝓡 d)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) := Subtype.val ⁻¹' (W_p ∩ W_u)
  have hU_open : IsOpen U := (hW_p_open.inter hW_u_open).preimage continuous_subtype_val
  have hU_sub : {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
      0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} ⊆ U :=
    fun q hq ↦ ⟨hW_p_sub hq, hW_u_sub hq⟩
  have hcoe : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 2))) 2
      (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → EuclideanSpace ℝ (Fin (d + 2)))
      U :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (d + 2))) (m := 2) (n := d + 1)).contMDiffOn
  have h1 := integral_upperHemisphere_mul_laplaceBeltrami_sub d hU_open hU_sub
    (hp.contMDiffOn.comp hcoe (fun _ hq ↦ hq.1))
    (hu.contMDiffOn.comp hcoe (fun _ hq ↦ hq.2))
  refine h1.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
  have hy0 : (⟨equatorLinearIsometry d y, by simp⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) ∈
      {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
        0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} := by simp
  have hy0p : equatorLinearIsometry d y ∈ W_p := hW_p_sub hy0
  have hy0u : equatorLinearIsometry d y ∈ W_u := hW_u_sub hy0
  change p (equatorLinearIsometry d y) *
        inner ℝ (Manifold.mgradient (𝓡 (d + 1)) (u ∘ Subtype.val)
          ⟨equatorLinearIsometry d y, by simp⟩)
          (colatitudeVector d ⟨equatorLinearIsometry d y, by simp⟩) -
      u (equatorLinearIsometry d y) *
        inner ℝ (Manifold.mgradient (𝓡 (d + 1)) (p ∘ Subtype.val)
          ⟨equatorLinearIsometry d y, by simp⟩)
          (colatitudeVector d ⟨equatorLinearIsometry d y, by simp⟩) = _
  rw [inner_mgradient_coe_colatitudeVector d
      ((hu.contDiffAt (hW_u_open.mem_nhds hy0u)).differentiableAt (by norm_num)),
    inner_mgradient_coe_colatitudeVector d
      ((hp.contDiffAt (hW_p_open.mem_nhds hy0p)).differentiableAt (by norm_num)),
    colatitudeTangent_equator, map_neg, map_neg]

/-- **Equatorial Green's second identity on `S^{d+1}` for upper-hemisphere eigenfunctions**:
corollary of `integral_upperHemisphere_mul_laplaceBeltrami_sub_of_ext` when `p` and `u` are `C²`
`μ`-eigenfunctions of the round-sphere Laplace--Beltrami operator on the open upper hemisphere
`{q ∈ S^{d+1} | 0 < q_{d+1}}`, with `p` `C²` on an open neighborhood of the closed upper
hemisphere and `u` agreeing on the closed upper hemisphere with a `C¹` function `uExt` defined on
an open neighborhood of the closed upper hemisphere. -/
theorem integral_sphereEquator_normalDeriv_sub_eq_zero (d : ℕ) (μ : ℝ)
    (u p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (W_p : Set (EuclideanSpace ℝ (Fin (d + 2)))) (hW_p_open : IsOpen W_p)
    (hW_p_sub : {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
      0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} ⊆
        Subtype.val ⁻¹' W_p)
    (hp_smooth : ContDiffOn ℝ 2 p W_p)
    (hp_eig : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) →
      Manifold.laplaceBeltrami (𝓡 (d + 1)) (p ∘ Subtype.val) q + μ * p q = 0)
    (hu_smooth : ContDiffOn ℝ 2 u
      {x : EuclideanSpace ℝ (Fin (d + 2)) | 0 < x (Fin.last (d + 1))})
    (hu_eig : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) →
      Manifold.laplaceBeltrami (𝓡 (d + 1)) (u ∘ Subtype.val) q + μ * u q = 0)
    (W_u : Set (EuclideanSpace ℝ (Fin (d + 2)))) (hW_u_open : IsOpen W_u)
    (hW_u_sub : {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
      0 ≤ (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} ⊆
        Subtype.val ⁻¹' W_u)
    (uExt : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (huExt_smooth : ContDiffOn ℝ 1 uExt W_u)
    (huExt_eq : Set.EqOn u uExt
      (W_u ∩ {x : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ x (Fin.last (d + 1))})) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (u (equatorLinearIsometry d y) *
         (-fderiv ℝ p (equatorLinearIsometry d y)
           (EuclideanSpace.single (Fin.last (d + 1)) 1)) -
       p (equatorLinearIsometry d y) *
         (-fderiv ℝ uExt (equatorLinearIsometry d y)
           (EuclideanSpace.single (Fin.last (d + 1)) 1)))
      ∂TauCeti.riemannianVolume (𝓡 d)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = 0 := by
  have hopen_pos : IsOpen {x : EuclideanSpace ℝ (Fin (d + 2)) | 0 < x (Fin.last (d + 1))} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last (d + 1))).continuous
  have hΩ_meas : MeasurableSet
      {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
        0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))} :=
    (isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (d + 1))).continuous.comp
      continuous_subtype_val)).measurableSet
  have hzero : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) →
      p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (u ∘ Subtype.val) q -
        u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (p ∘ Subtype.val) q = 0 := fun q hq ↦ by
    have hpq : Manifold.laplaceBeltrami (𝓡 (d + 1)) (p ∘ Subtype.val) q = -μ * p q := by
      linarith [hp_eig q hq.le]
    have huq : Manifold.laplaceBeltrami (𝓡 (d + 1)) (u ∘ Subtype.val) q = -μ * u q := by
      linarith [hu_eig q hq]
    rw [hpq, huq]; ring
  have hint : IntegrableOn (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (u ∘ Subtype.val) q -
          u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (p ∘ Subtype.val) q)
      {q | 0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))}
      (TauCeti.riemannianVolume (𝓡 (d + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)) :=
    integrableOn_zero.congr_fun (fun q hq ↦ (hzero q hq).symm) hΩ_meas
  have hgreen := integral_upperHemisphere_mul_laplaceBeltrami_sub_of_ext d p u p uExt
    W_p hW_p_open hW_p_sub (fun q hq ↦ hp_smooth.contDiffAt (hW_p_open.mem_nhds (hW_p_sub hq.le)))
    (hp_smooth.of_le (by norm_num)) (fun _ _ ↦ rfl)
    W_u hW_u_open hW_u_sub (fun q hq ↦ hu_smooth.contDiffAt (hopen_pos.mem_nhds hq))
    huExt_smooth huExt_eq hint
  have hbulk0 : ∫ q in {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
        0 < (q : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))},
        (p q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (u ∘ Subtype.val) q -
          u q * Manifold.laplaceBeltrami (𝓡 (d + 1)) (p ∘ Subtype.val) q)
        ∂TauCeti.riemannianVolume (𝓡 (d + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) = 0 := by
    rw [setIntegral_congr_fun hΩ_meas hzero, integral_zero]
  have hbd0 : ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (-(u (equatorLinearIsometry d y) *
          (-fderiv ℝ p (equatorLinearIsometry d y)
            (EuclideanSpace.single (Fin.last (d + 1)) 1)) -
        p (equatorLinearIsometry d y) *
          (-fderiv ℝ uExt (equatorLinearIsometry d y)
            (EuclideanSpace.single (Fin.last (d + 1)) 1))))
      ∂TauCeti.riemannianVolume (𝓡 d)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = 0 := by
    simpa only [neg_sub] using hgreen.symm.trans hbulk0
  rw [integral_neg, neg_eq_zero] at hbd0
  exact hbd0

end EquatorialGreenIdentity
end PaperLib.Geometry.Riemannian
end

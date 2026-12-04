module

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import PaperLib.MeasureTheory.Integral.SphereSlice
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Spherical Slice Disintegration, Laplacian Eigenvalue, and $L^2(\mathbb{S}^{n-1})$ Projections

Develops three reusable spherical harmonic tools on $\mathbb{S}^{n-1} \subset \mathbb{R}^n$
(`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`):

1. **Surface-area recursion and latitude slice disintegration (`3 ≤ n`)**:
   the `[-1, 1]` latitude slice formula `PaperLib.MvPolynomial.integral_toSphere_eq_Ioo_slice`
   (derived via `t = sin s` substitution from `MeasureTheory.integral_toSphere_fin_succ`) and the
   surface-area recursions `PaperLib.MvPolynomial.sphereSurfaceArea_eq_integral_mul` and
   `PaperLib.MvPolynomial.sphereSurfaceArea_eq_gamma_mul`.
2. **Spherical Laplacian eigenvalue**:
   `PaperLib.MvPolynomial.laplacian_homogZeroExt` proves that the zero-homogeneous extension
   `y ↦ ‖y‖ ^ (-(l : ℝ)) * MvPolynomial.eval y.ofLp h` of a degree-`l` harmonic polynomial
   satisfies `Δ h̃ x = -l(l + n - 2) h(x)` at every unit vector `x`.
3. **Real and complex $L^2(\mathbb{S}^{n-1})$ harmonic projections and orthogonal decomposition**:
   `PaperLib.MvPolynomial.sphericalHarmonicProj` (and real
   `PaperLib.MvPolynomial.sphericalHarmonicRealProj` matching `MvPolynomial.zonalProjectionLp` for
   `3 ≤ n`) with `PaperLib.MvPolynomial.norm_sphericalHarmonicProj_le`,
   `PaperLib.MvPolynomial.sphericalHarmonicProj_eq_integral`,
   `PaperLib.MvPolynomial.sphericalHarmonicProj_eq_sum_orthonormalBasis`,
   `PaperLib.MvPolynomial.hasSum_sphericalHarmonicProj`,
   `PaperLib.MvPolynomial.sphericalHarmonicProj_bestApprox`, and `SO(n)` orbit pushforward
   `PaperLib.Matrix.SpecialOrthogonalGroup.measurePreserving_actSphere_northPole`.

## Main declarations

* `PaperLib.MvPolynomial.sphereSlicePoint`,
  `PaperLib.MvPolynomial.integral_toSphere_eq_Ioo_slice`,
  `PaperLib.MvPolynomial.sphereSurfaceArea_eq_integral_mul`,
  `PaperLib.MvPolynomial.sphereSurfaceArea_eq_gamma_mul`,
  `PaperLib.MvPolynomial.integral_one_sub_sq_rpow_eq_gamma`.
* `PaperLib.MvPolynomial.laplacian_homogZeroExt`.
* `PaperLib.MvPolynomial.toComplexToSphereLp`,
  `PaperLib.MvPolynomial.sphericalHarmonicToSphereComplexLpSubmodule`,
  `PaperLib.MvPolynomial.sphericalHarmonicRealProj`, `PaperLib.MvPolynomial.sphericalHarmonicProj`,
  `PaperLib.MvPolynomial.norm_sphericalHarmonicProj_le`,
  `PaperLib.MvPolynomial.sphericalHarmonicProj_eq_sum_orthonormalBasis`,
  `PaperLib.MvPolynomial.sphericalHarmonicProj_eq_integral`,
  `PaperLib.MvPolynomial.hasSum_sphericalHarmonicProj`,
  `PaperLib.MvPolynomial.hasSum_zonalProjectionLp`,
  `PaperLib.MvPolynomial.sphericalHarmonicProj_bestApprox`.
* `PaperLib.Matrix.SpecialOrthogonalGroup.measurePreserving_actSphere_northPole`,
  `PaperLib.Matrix.SpecialOrthogonalGroup.measurePreserving_actSphere_apply`,
  `PaperLib.Matrix.SpecialOrthogonalGroup.measurePreserving_actSphere_inv_apply`.

## References

* J. R. Driscoll and D. M. Healy, *Computing Fourier Transforms and Convolutions on the
  2-Sphere*, Advances in Applied Mathematics 15 (1994), `doi:10.1006/aama.1994.1008`.
* Yuan Xu, *An integral formula for generalized Gegenbauer polynomials and Jacobi polynomials*,
  Advances in Applied Mathematics 29 (2002), `doi:10.1016/s0196-8858(02)00017-9`.
* George E. Andrews, Richard Askey, and Ranjan Roy, *Special Functions*, Cambridge University
  Press, 1999, `doi:10.1017/cbo9781107325937`.
* Kendall Atkinson and Weimin Han, *Spherical Harmonics and Approximations on the Unit Sphere:
  An Introduction*, Springer, 2012, `doi:10.1007/978-3-642-25983-8`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Laplacian Topology

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### Section 1: Surface-area recursion and latitude slice disintegration (`3 ≤ n`) -/

section SurfaceAreaAndSlice

/-- Latitude slice embedding sending `(t, η) ∈ ℝ × 𝕊 (n - 1)` to
`(cos (arcsin t) • η, sin (arcsin t)) ∈ 𝕊 n`. On `t ∈ [-1, 1]` this coincides with
`(√(1 - t^2) • η, t)`. -/
def sphereSlicePoint {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
  (η : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (Nat.sub_add_cancel hn))).unitSphereEquiv
    (MeasureTheory.sphereSlice η (Real.arcsin t))

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphereSlicePoint`. -/
theorem sphereSlicePoint_def {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
  (η : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    sphereSlicePoint hn t η =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (Nat.sub_add_cancel hn))).unitSphereEquiv
        (MeasureTheory.sphereSlice η (Real.arcsin t)) := by rfl

/-- Coordinates `i < n - 1` of `sphereSlicePoint hn t η` equal `√(1 - t ^ 2) * η i`. -/
@[simp, grind =]
theorem sphereSlicePoint_apply_lt {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
  (η : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) {i : Fin n}
    (hi : i.val < n - 1) :
    (sphereSlicePoint hn t η : EuclideanSpace ℝ (Fin n)) i =
      Real.sqrt (1 - t ^ 2) * (η : EuclideanSpace ℝ (Fin (n - 1))) ⟨i.val, hi⟩ := by
  rw [sphereSlicePoint_def, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  change (MeasureTheory.sphereSlice η (Real.arcsin t) : EuclideanSpace ℝ (Fin (n - 1 + 1)))
      ((finCongr (Nat.sub_add_cancel hn)).symm i) = _
  rw [show (finCongr (Nat.sub_add_cancel hn)).symm i = (⟨i.val, hi⟩ : Fin (n - 1)).castSucc
      from Fin.ext rfl, MeasureTheory.sphereSlice_castSucc, Real.cos_arcsin]

/-- Last coordinate `n - 1` of `sphereSlicePoint hn t η` equals `t` for `t ∈ [-1, 1]`. -/
@[simp, grind =]
theorem sphereSlicePoint_apply_last {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    (sphereSlicePoint hn t η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = t :=
      by
  rw [sphereSlicePoint_def, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  change (MeasureTheory.sphereSlice η (Real.arcsin t) : EuclideanSpace ℝ (Fin (n - 1 + 1)))
      ((finCongr (Nat.sub_add_cancel hn)).symm ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = t
  rw [show (finCongr (Nat.sub_add_cancel hn)).symm ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      Fin.last (n - 1) from Fin.ext rfl, MeasureTheory.sphereSlice_last, Real.sin_arcsin ht.1 ht.2]

/-- Joint continuity of `(t, η) ↦ sphereSlicePoint hn t η`. -/
@[continuity, fun_prop]
theorem continuous_sphereSlicePoint {n : ℕ} (hn : 1 ≤ n) :
    Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
      sphereSlicePoint hn p.1 p.2 := by
  have hval : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
    (sphereSlicePoint hn p.1 p.2 : EuclideanSpace ℝ (Fin n)) := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i.val < n - 1
    · have hpt : (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
      (sphereSlicePoint hn p.1 p.2 : EuclideanSpace ℝ (Fin n)).ofLp i) =
          fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
            Real.sqrt (1 - p.1 ^ 2) * (p.2 : EuclideanSpace ℝ (Fin (n - 1))) ⟨i.val, hi⟩ :=
        funext fun p ↦ sphereSlicePoint_apply_lt hn p.1 p.2 hi
      rw [hpt]
      exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin (n - 1) ↦ ℝ) ⟨i.val, hi⟩).comp
          (continuous_subtype_val.comp continuous_snd))
    · have hil : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by simp; omega)
      subst hil
      have hpt : (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
          (sphereSlicePoint hn p.1 p.2 : EuclideanSpace ℝ (Fin n)).ofLp ⟨n - 1,
            Nat.sub_lt hn zero_lt_one⟩) =
          fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦ Real.sin (Real.arcsin p.1) :=
        funext fun p ↦ by
          rw [sphereSlicePoint_def, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
            LinearIsometryEquiv.piLpCongrLeft_apply]
          change (MeasureTheory.sphereSlice p.2 (Real.arcsin p.1) : EuclideanSpace ℝ (Fin (n - 1 +
            1)))
              ((finCongr (Nat.sub_add_cancel hn)).symm ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = _
          rw [show (finCongr (Nat.sub_add_cancel hn)).symm ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
              Fin.last (n - 1) from Fin.ext rfl, MeasureTheory.sphereSlice_last]
      rw [hpt]
      exact Real.continuous_sin.comp (Real.continuous_arcsin.comp continuous_fst)
  exact hval.subtype_mk _

private lemma sphereSlicePoint_sin_eq {n : ℕ} (hn : 3 ≤ n) {s : ℝ}
    (hs : s ∈ Icc (-Real.pi / 2) (Real.pi / 2)) (η : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
      :
    let m := n - 2
    let e₂ : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (show m + 2 = n by omega))
    let e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (show m + 1 = n - 1 by omega))
    e₂.unitSphereEquiv (MeasureTheory.sphereSlice (e₁.symm.unitSphereEquiv η) s) =
      sphereSlicePoint (by omega) (Real.sin s) η := by
  intro m e₂ e₁
  have hs' : -(Real.pi / 2) ≤ s ∧ s ≤ Real.pi / 2 := ⟨by linarith [hs.1], hs.2⟩
  ext i
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    sphereSlicePoint_def, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  change (MeasureTheory.sphereSlice (e₁.symm.unitSphereEquiv η) s : EuclideanSpace ℝ (Fin (m + 2)))
      ((finCongr (show m + 2 = n by omega)).symm i) =
    (MeasureTheory.sphereSlice η (Real.arcsin (Real.sin s)) : EuclideanSpace ℝ (Fin (n - 1 + 1)))
      ((finCongr (Nat.sub_add_cancel (by omega : 1 ≤ n))).symm i)
  rw [Real.arcsin_sin hs'.1 hs'.2]
  by_cases hi : i.val < n - 1
  · rw [show (finCongr (show m + 2 = n by omega)).symm i =
          (⟨i.val, by omega⟩ : Fin (m + 1)).castSucc from Fin.ext rfl,
      show (finCongr (Nat.sub_add_cancel (by omega : 1 ≤ n))).symm i =
          (⟨i.val, hi⟩ : Fin (n - 1)).castSucc from Fin.ext rfl,
      MeasureTheory.sphereSlice_castSucc, MeasureTheory.sphereSlice_castSucc]
    congr 1
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply]
    change (η : EuclideanSpace ℝ (Fin (n - 1))) ((finCongr (show m + 1 = n - 1 by omega)) ⟨i.val, by
      omega⟩) = _
    exact congrArg (η : EuclideanSpace ℝ (Fin (n - 1))).ofLp (Fin.ext rfl)
  · have hil : i.val = n - 1 := by omega
    rw [show (finCongr (show m + 2 = n by omega)).symm i = Fin.last (m + 1) from
          Fin.ext (by simp; omega),
      show (finCongr (Nat.sub_add_cancel (by omega : 1 ≤ n))).symm i = Fin.last (n - 1) from
          Fin.ext (by simp [hil]),
      MeasureTheory.sphereSlice_last, MeasureTheory.sphereSlice_last]

/-- **Latitude slice disintegration on `(-1, 1)` (`3 ≤ n`)**: for any `volume.toSphere`-integrable
function `f : 𝕊 n → ℝ`,
`∫ ξ, f ξ ∂σ = ∫ t in (-1)..1, (1 - t ^ 2) ^ ((n - 3) / 2) * ∫ η, f (sphereSlicePoint _ t η) ∂σ'`.
-/
theorem integral_toSphere_eq_Ioo_slice {n : ℕ} (hn : 3 ≤ n)
  {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Integrable f (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f ξ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
          f (sphereSlicePoint (by
          omega) t η) ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))) := by
  let m := n - 2
  let e₂ : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (show m + 2 = n by omega))
  let e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (show m + 1 = n - 1 by omega))
  let φ₂ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := Subtype.map e₂ fun _ hx ↦ by simpa using hx
  let φ₁ : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := Subtype.map e₁.symm fun _ hx ↦ by
    simpa using hx
  have hφ₂_meas : Measurable φ₂ := e₂.continuous.measurable.subtype_map _
  have hφ₁_meas : Measurable φ₁ := e₁.symm.continuous.measurable.subtype_map _
  have hmap₂ : (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (m + 2))))).map φ₂ =
    Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [e₂.map_toSphere, e₂.measurePreserving.map_eq]
  have hmap₁ : (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))).map φ₁ =
    Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) := by
    rw [e₁.symm.map_toSphere, e₁.symm.measurePreserving.map_eq]
  have hf_map : Integrable f ((Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (m +
    2))))).map φ₂) := by rwa [hmap₂]
  have hg : Integrable (f ∘ φ₂) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (m +
    2))))) :=
    (integrable_map_measure hf_map.1 hφ₂_meas.aemeasurable).mp hf_map
  have hlhs : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    f ξ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
    (f ∘ φ₂) ω ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (m + 2))))) := by
    rw [← hmap₂, integral_map hφ₂_meas.aemeasurable hf_map.1]; rfl
  rw [hlhs, MeasureTheory.integral_toSphere_fin_succ_real m hg]
  let ν : Measure ℝ := (volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
    (fun s ↦ ENNReal.ofReal (Real.cos s ^ m))
  have hae_ν : ∀ᵐ s ∂ν, Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      (f ∘ φ₂) (MeasureTheory.sphereSlice η s))
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ((MeasureTheory.integrable_toSphere_fin_succ_iff m hg.1).mp hg).prod_left_ae
  have hcos_meas : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.cos s ^ m) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_cos.pow m).measurable
  have hae_s : ∀ᵐ s ∂volume, s ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        (f ∘ φ₂) (MeasureTheory.sphereSlice η s))
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))) := by
    rw [ae_withDensity_iff hcos_meas, ae_restrict_iff' measurableSet_Ioo] at hae_ν
    filter_upwards [hae_ν] with s hs hs_mem
    exact hs hs_mem (ENNReal.ofReal_pos.mpr
      (pow_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs_mem.1], hs_mem.2⟩) m)).ne'
  let G : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      f (sphereSlicePoint (by
      omega) t η) ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))))
  have hsub : ∫ s in (-Real.pi / 2)..(Real.pi / 2), (G ∘ Real.sin) s * Real.cos s =
      ∫ t in (-1 : ℝ)..1, G t := by
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := Real.sin) (f' := Real.cos) (g := G) (a := -Real.pi / 2) (b := Real.pi / 2)
      Real.continuous_sin.continuousOn (fun s _ ↦ Real.hasDerivAt_sin s)
      fun s hs ↦ by
        rw [min_eq_left (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2),
          max_eq_right (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)] at hs
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2.le⟩
    simpa [Real.sin_neg, neg_div] using h
  rw [← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae_s, (volume : Measure ℝ).ae_ne (Real.pi / 2)] with s hs_int hne hs_mem
  rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)] at hs_mem
  have hs_ioo : s ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hne⟩
  have hinner_eq : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
    f (φ₂ (MeasureTheory.sphereSlice η s))
    ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))) =
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        f (sphereSlicePoint (by
        omega) (Real.sin s) η)
        ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))) := by
    have hae_map : AEStronglyMeasurable
        (fun η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
          f (φ₂ (MeasureTheory.sphereSlice η s)))
          ((Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))).map φ₁) := by
      rw [hmap₁]; exact (hs_int hs_ioo).1
    rw [← hmap₁, integral_map hφ₁_meas.aemeasurable hae_map]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    have hpt : φ₂ (MeasureTheory.sphereSlice (φ₁ η) s) =
        sphereSlicePoint (by omega) (Real.sin s) η := by
      have h1 : φ₁ η = e₁.symm.unitSphereEquiv η :=
        Subtype.ext (by simp [φ₁, LinearIsometryEquiv.coe_unitSphereEquiv_apply])
      have h2 (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) : φ₂ u = e₂.unitSphereEquiv u :=
        Subtype.ext (by simp [φ₂, LinearIsometryEquiv.coe_unitSphereEquiv_apply])
      rw [h1, h2]
      exact sphereSlicePoint_sin_eq hn (Ioo_subset_Icc_self hs_ioo) η
    dsimp only; rw [hpt]
  dsimp only [Function.comp_apply, G]
  rw [hinner_eq]
  have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs_ioo.1], hs_ioo.2⟩
  have hm_split : Real.cos s ^ m = Real.cos s ^ (n - 3) * Real.cos s := by
    dsimp only [m]; rw [show n - 2 = n - 3 + 1 by omega, pow_succ]
  have hcos_rpow : Real.cos s ^ (n - 3) = (1 - Real.sin s ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    rw [show 1 - Real.sin s ^ 2 = Real.cos s ^ 2 by linarith [Real.sin_sq_add_cos_sq s],
      ← Real.rpow_natCast (Real.cos s) 2, ← Real.rpow_mul hcos_pos.le,
      show (2 : ℕ) * (((n : ℝ) - 3) / 2) = ((n - 3 : ℕ) : ℝ) by
        rw [Nat.cast_sub hn]; push_cast; ring, Real.rpow_natCast]
  rw [hm_split, hcos_rpow]; ring

/-- **Latitude slice disintegration as a set integral on `Set.Ioo (-1) 1` (`3 ≤ n`)**. -/
theorem integral_toSphere_eq_setIntegral_Ioo_slice {n : ℕ} (hn : 3 ≤ n)
  {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Integrable f (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f ξ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
          f (sphereSlicePoint (by
          omega) t η) ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))) := by
  rw [integral_toSphere_eq_Ioo_slice hn hf, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]

/-- **Surface-area integral recursion (`3 ≤ n`)**:
`sphereSurfaceArea n = (∫ t in (-1)..1, (1 - t ^ 2) ^ ((n - 3) / 2)) * sphereSurfaceArea (n - 1)`.
-/
theorem sphereSurfaceArea_eq_integral_mul {n : ℕ} (hn : 3 ≤ n) :
    sphereSurfaceArea n =
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) * sphereSurfaceArea (n - 1) := by
  have h := integral_toSphere_eq_Ioo_slice hn (integrable_const (1 : ℝ))
  have hinner : ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
    (1 : ℝ) ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))) =
    sphereSurfaceArea (n - 1) := by
    rw [integral_const, smul_eq_mul, mul_one, toSphere_volume_real_univ (by omega)]
  have hlhs : ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (1 : ℝ) ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
    sphereSurfaceArea n := by
    rw [integral_const, smul_eq_mul, mul_one, toSphere_volume_real_univ (by omega)]
  rw [hlhs] at h
  have hcongr : (fun t : ℝ ↦ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
      ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        (1 : ℝ) ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))))) =
      fun t : ℝ ↦ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * sphereSurfaceArea (n - 1) :=
    funext fun _ ↦ by rw [hinner]
  rw [hcongr, intervalIntegral.integral_mul_const] at h; exact h

/-- **Surface-area Gamma-ratio recursion (`2 ≤ n`)**:
`sphereSurfaceArea n = (√π * Γ((n - 1)/2) / Γ(n/2)) * sphereSurfaceArea (n - 1)`. -/
theorem sphereSurfaceArea_eq_gamma_mul {n : ℕ} (hn : 2 ≤ n) :
    sphereSurfaceArea n =
      (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        sphereSurfaceArea (n - 1) := by
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hconst := sphereZonalNormConst_eq_div_sphereSurfaceArea hn
  rw [sphereZonalNormConst_def,
    eq_div_iff (sphereSurfaceArea_pos (n := n) (by omega)).ne'] at hconst
  have hG1 : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hG1, hG2, hsq] at hconst ⊢; linarith

/-- Exact Beta/Gamma evaluation of `∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)` for
`3 ≤ n`. -/
theorem integral_one_sub_sq_rpow_eq_gamma {n : ℕ} (hn : 3 ≤ n) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) =
      Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2) / Real.Gamma ((n : ℝ) / 2) :=
  mul_right_cancel₀ (sphereSurfaceArea_pos (n := n - 1) (by omega)).ne'
    ((sphereSurfaceArea_eq_integral_mul hn).symm.trans (sphereSurfaceArea_eq_gamma_mul (by omega)))

end SurfaceAreaAndSlice

/-! ### Section 2: Spherical Laplacian eigenvalue for harmonic homogeneous extensions -/

section SphericalLaplacian

/-- **Spherical Laplacian eigenvalue for harmonic homogeneous extensions**: for `l : ℕ`,
`h ∈ harmonicSubmodule (Fin n) ℝ l`, and a unit vector `x : EuclideanSpace ℝ (Fin n)` with
`‖x‖ = 1`, the zero-homogeneous extension `y ↦ ‖y‖ ^ (-(l : ℝ)) * MvPolynomial.eval y.ofLp h`
satisfies `Δ h̃ x = -(l * (l + n - 2)) * MvPolynomial.eval x.ofLp h`. -/
theorem laplacian_homogZeroExt {n l : ℕ} {h : MvPolynomial (Fin n) ℝ}
    (hh : h ∈ harmonicSubmodule (Fin n) ℝ l) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-(l : ℝ)) * MvPolynomial.eval y.ofLp h) x =
      -((l : ℝ) * ((l : ℝ) + (n : ℝ) - 2)) * MvPolynomial.eval x.ofLp h := by
  have hxne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ (-(l : ℝ))
  let P : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ MvPolynomial.eval y.ofLp h
  have hr_cd : ContDiffAt ℝ 2 r x :=
    (contDiffAt_norm ℝ hxne).rpow_const_of_ne (norm_ne_zero_iff.mpr hxne)
  have hP_cd : ContDiffAt ℝ 2 P x :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap h).contDiff.contDiffAt
  have hmul := hr_cd.laplacian_fun_mul hP_cd
  have hrx : r x = 1 := by simp [r, hx]
  have hΔr : Δ r x = -(l : ℝ) * (-(l : ℝ) + (n : ℝ) - 2) := by
    simpa [r, hx, finrank_euclideanSpace_fin] using
      TauCeti.laplacian_norm_rpow_of_ne (-(l : ℝ)) hxne
  have hΔP : Δ P x = 0 := by
    have hl := congrFun (laplacian_eval_euclidean h) x
    rw [(mem_harmonicSubmodule_iff.mp hh).2, map_zero] at hl; exact hl
  have hgrad_r : gradient r x = (-(l : ℝ)) • x := by
    have hfd := TauCeti.hasFDerivAt_norm_rpow_of_ne (-(l : ℝ)) hxne
    rw [hx, Real.one_rpow, mul_one] at hfd
    have hdual : (-(l : ℝ) • innerSL ℝ x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((-(l : ℝ)) • x) := by
      ext v; simp [innerSL_apply_apply]
    rw [hdual] at hfd; exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hEul :=
    congrArg (MvPolynomial.eval x.ofLp) (mem_harmonicSubmodule_iff.mp hh).1.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at hEul
  have hfP : fderiv ℝ P x x = (l : ℝ) * P x := by
    rw [fderiv_eval_euclidean_apply]; simpa [P, mul_comm] using hEul
  have hgrad_inner : ⟪gradient r x, gradient P x⟫_ℝ = -(l : ℝ) * ((l : ℝ) * P x) := by
    rw [hgrad_r, inner_smul_left, real_inner_comm, inner_gradient_left, hfP]
    simp only [conj_trivial]
  change Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ r y * P y) x = _
  rw [hmul, hrx, hΔr, hΔP, hgrad_inner]; dsimp only [P]; ring

end SphericalLaplacian

/-! ### Section 3: Real and complex $L^2(\mathbb{S}^{n-1})$ spherical harmonic projections -/

section Projections

/-- Isometric `ℝ`-linear embedding `Lp ℝ 2 σ →L[ℝ] Lp ℂ 2 σ` via `Complex.ofRealCLM`. -/
def toComplexToSphereLp (n : ℕ) : Lp ℝ 2
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) →L[ℝ] Lp ℂ 2
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
  Complex.ofRealCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- Definitional unfolding of `PaperLib.MvPolynomial.toComplexToSphereLp`. -/
theorem toComplexToSphereLp_def (n : ℕ) :
    toComplexToSphereLp n =
      Complex.ofRealCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
      := by rfl

/-- Pointwise a.e. coercion of `toComplexToSphereLp n f`. -/
theorem coeFn_toComplexToSphereLp (n : ℕ)
  (f : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    (toComplexToSphereLp n f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℂ) =ᵐ[Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))] fun ξ ↦ (f ξ : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

/-- `toComplexToSphereLp` preserves the real inner product as a complex-embedded inner product. -/
@[simp, grind =]
theorem inner_toComplexToSphereLp (n : ℕ)
  (f g : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    ⟪toComplexToSphereLp n f, toComplexToSphereLp n g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ⟪(toComplexToSphereLp n f) ξ,
        (toComplexToSphereLp n g) ξ⟫_ℂ)
        =ᵐ[Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))]
      fun ξ ↦ (⟪f ξ, g ξ⟫_ℝ : ℂ) := by
    filter_upwards [coeFn_toComplexToSphereLp n f, coeFn_toComplexToSphereLp n g] with ξ hf hg
    simp [hf, hg, RCLike.inner_apply]
  rw [integral_congr_ae hcongr, integral_complex_ofReal]

/-- `toComplexToSphereLp` is an `ℝ`-linear isometry. -/
@[simp, grind =]
theorem norm_toComplexToSphereLp (n : ℕ)
  (f : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    ‖toComplexToSphereLp n f‖ = ‖f‖ := by
  have hsq : ‖toComplexToSphereLp n f‖ ^ 2 = ‖f‖ ^ 2 := by
    calc ‖toComplexToSphereLp n f‖ ^ 2
        = (⟪toComplexToSphereLp n f, toComplexToSphereLp n f⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = ((⟪f, f⟫_ℝ : ℂ)).re := congrArg Complex.re (inner_toComplexToSphereLp n f f)
      _ = ⟪f, f⟫_ℝ := Complex.ofReal_re _
      _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f
  nlinarith [norm_nonneg (toComplexToSphereLp n f), norm_nonneg f]

/-- Decomposition `f = toComplexToSphereLp n (Re f) + I • toComplexToSphereLp n (Im f)`. -/
theorem eq_toComplexToSphereLp_re_add_I_smul_im (n : ℕ)
  (f : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    f =
      toComplexToSphereLp n
      (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f) +
      Complex.I • toComplexToSphereLp n
        (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f)
        := by
  set u :=
    toComplexToSphereLp n
    (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f)
  set v :=
    toComplexToSphereLp n
    (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f)
  ext1
  filter_upwards [Lp.coeFn_add u (Complex.I • v), Lp.coeFn_smul Complex.I v,
    coeFn_toComplexToSphereLp n
      (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f),
    coeFn_toComplexToSphereLp n
      (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f),
    Complex.reCLM.coeFn_compLpL f, Complex.imCLM.coeFn_compLpL f] with ξ h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6]
  simp [smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]

theorem reCLM_compLpL_toComplexToSphereLp (n : ℕ)
  (f : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (toComplexToSphereLp n f) = f := by
  ext1
  filter_upwards [Complex.reCLM.coeFn_compLpL (toComplexToSphereLp n f),
    coeFn_toComplexToSphereLp n f] with ξ h1 h2
  simp [h1, h2]

theorem imCLM_compLpL_toComplexToSphereLp (n : ℕ)
  (f : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (toComplexToSphereLp n f) = 0 := by
  ext1
  filter_upwards [Complex.imCLM.coeFn_compLpL (toComplexToSphereLp n f),
    coeFn_toComplexToSphereLp n f,
      Lp.coeFn_zero ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))] with ξ h1
      h2 h3
  rw [h1, h2, h3]; simp

/-- Complex inner product of a real-valued `u` against `f` splits into real/imaginary parts. -/
theorem inner_toComplexToSphereLp_left (n : ℕ)
  (u : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))
  (f : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    ⟪toComplexToSphereLp n u, f⟫_ℂ =
      (⟪u,
        Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
        f⟫_ℝ : ℂ) +
        Complex.I *
          (⟪u,
          Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
          f⟫_ℝ : ℂ) := by
  conv_lhs => rw [eq_toComplexToSphereLp_re_add_I_smul_im n f]
  rw [inner_add_right, inner_smul_right, inner_toComplexToSphereLp, inner_toComplexToSphereLp]

/-- Complexified degree-`l` spherical harmonic subspace in `Lp ℂ 2 (volume.toSphere)`. -/
def sphericalHarmonicToSphereComplexLpSubmodule (n l : ℕ) : Submodule ℂ
  (Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) where
  carrier := {f |
    Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f ∈
      sphericalHarmonicToSphereLpSubmodule (Fin n) l ∧
    Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f ∈
      sphericalHarmonicToSphereLpSubmodule (Fin n) l}
  zero_mem' := by simp
  add_mem' hf hg := by
    simp only [Set.mem_ofPred_eq, map_add] at hf hg ⊢
    exact ⟨Submodule.add_mem _ hf.1 hg.1, Submodule.add_mem _ hf.2 hg.2⟩
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    set fre :=
      Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f
    set fim :=
      Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f
    have hre : Complex.reCLM.compLpL 2
      (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) (c • f) =
      c.re • fre - c.im • fim := by
      ext1
      filter_upwards [Complex.reCLM.coeFn_compLpL (c • f), Lp.coeFn_smul c f,
        Lp.coeFn_sub (c.re • fre) (c.im • fim), Lp.coeFn_smul c.re fre, Lp.coeFn_smul c.im fim,
        Complex.reCLM.coeFn_compLpL f, Complex.imCLM.coeFn_compLpL f] with ξ h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, h3, Pi.sub_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h6, h7]
      simp [smul_eq_mul, Complex.mul_re]
    have him : Complex.imCLM.compLpL 2
      (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) (c • f) = c.re • fim +
      c.im • fre := by
      ext1
      filter_upwards [Complex.imCLM.coeFn_compLpL (c • f), Lp.coeFn_smul c f,
        Lp.coeFn_add (c.re • fim) (c.im • fre), Lp.coeFn_smul c.re fim, Lp.coeFn_smul c.im fre,
        Complex.reCLM.coeFn_compLpL f, Complex.imCLM.coeFn_compLpL f] with ξ h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h6, h7]
      simp only [smul_eq_mul, Complex.imCLM_apply, Complex.reCLM_apply, Complex.mul_im]
    rw [hre, him]
    exact ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hf.1) (Submodule.smul_mem _ _ hf.2),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hf.2) (Submodule.smul_mem _ _ hf.1)⟩

/-- Membership characterization for `sphericalHarmonicToSphereComplexLpSubmodule`. -/
@[grind =]
theorem mem_sphericalHarmonicToSphereComplexLpSubmodule_iff {n l : ℕ}
  {f : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))} :
    f ∈ sphericalHarmonicToSphereComplexLpSubmodule n l ↔
      Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f ∈
        sphericalHarmonicToSphereLpSubmodule (Fin n) l ∧
      Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f ∈
        sphericalHarmonicToSphereLpSubmodule (Fin n) l := Iff.rfl

/-- Real spherical harmonics embed into `sphericalHarmonicToSphereComplexLpSubmodule`. -/
theorem toComplexToSphereLp_mem_complexSubmodule {n l : ℕ}
  {u : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hu : u ∈ sphericalHarmonicToSphereLpSubmodule (Fin n) l) :
    toComplexToSphereLp n u ∈ sphericalHarmonicToSphereComplexLpSubmodule n l := by
  rw [mem_sphericalHarmonicToSphereComplexLpSubmodule_iff, reCLM_compLpL_toComplexToSphereLp,
    imCLM_compLpL_toComplexToSphereLp]
  exact ⟨hu, Submodule.zero_mem _⟩

/-- Every continuous real spherical harmonic complexified into `L^2` belongs to
`sphericalHarmonicToSphereComplexLpSubmodule`. -/
theorem continuousMap_ofReal_mem_complexSubmodule {n l : ℕ}
  {Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)}
    (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) l) :
    ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℂ
        ⟨fun ξ ↦ (Y ξ : ℂ), Complex.continuous_ofReal.comp Y.continuous⟩ ∈
      sphericalHarmonicToSphereComplexLpSubmodule n l := by
  let Yc : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℂ) :=
    ⟨fun ξ ↦ (Y ξ : ℂ), Complex.continuous_ofReal.comp Y.continuous⟩
  have hcomp : ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
    ℂ Yc =
      toComplexToSphereLp n
        (ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℝ Y)
        := by
    apply Lp.ext
    filter_upwards [Yc.coeFn_toLp (p := 2) (𝕜 :=
      ℂ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      coeFn_toComplexToSphereLp n
        (ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℝ Y),
      Y.coeFn_toLp (p := 2) (𝕜 :=
        ℝ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))] with ξ h1 h2 h3
    rw [h1, h2, h3]; rfl
  rw [hcomp]
  exact toComplexToSphereLp_mem_complexSubmodule
    (mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr ⟨Y, hY, rfl⟩)

/-- Complex span of any real orthonormal basis equals
`sphericalHarmonicToSphereComplexLpSubmodule`. -/
theorem span_toComplexToSphereLp_orthonormalBasis_eq {n l : ℕ} {J : Type*} [Fintype J]
    (b : OrthonormalBasis J ℝ (sphericalHarmonicToSphereLpSubmodule (Fin n) l)) :
    Submodule.span ℂ
        (Set.range fun j : J ↦
          toComplexToSphereLp n
          (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))) =
      sphericalHarmonicToSphereComplexLpSubmodule n l := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
  · rintro _ ⟨j, rfl⟩; exact toComplexToSphereLp_mem_complexSubmodule (b j).2
  · obtain ⟨hf_re, hf_im⟩ := mem_sphericalHarmonicToSphereComplexLpSubmodule_iff.mp hf
    have hre := congrArg (toComplexToSphereLp n ∘ Subtype.val)
      (b.sum_repr'
        ⟨Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f,
        hf_re⟩)
    have him := congrArg (toComplexToSphereLp n ∘ Subtype.val)
      (b.sum_repr'
        ⟨Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f,
        hf_im⟩)
    simp only [Function.comp_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum,
      map_smul] at hre him
    rw [eq_toComplexToSphereLp_re_add_I_smul_im n f, ← hre, ← him, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hcast (r : ℝ) (v : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))
      : r • v = (r : ℂ) • v :=
      RCLike.real_smul_eq_coe_smul r v
    rw [hcast, hcast, smul_smul, ← add_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Finite-dimensionality of `sphericalHarmonicToSphereComplexLpSubmodule n l`. -/
instance instFiniteDimensionalSphericalHarmonicToSphereComplexLpSubmodule (n l : ℕ) :
    FiniteDimensional ℂ (sphericalHarmonicToSphereComplexLpSubmodule n l) := by
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicToSphereLpSubmodule (Fin n) l)
  rw [← span_toComplexToSphereLp_orthonormalBasis_eq b]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Completeness of `sphericalHarmonicToSphereComplexLpSubmodule n l`. -/
instance instCompleteSpaceSphericalHarmonicToSphereComplexLpSubmodule (n l : ℕ) :
    CompleteSpace (sphericalHarmonicToSphereComplexLpSubmodule n l) :=
  FiniteDimensional.completeSpace ℂ _

/-- Degree-`l` orthogonal projection on real `Lp ℝ 2 (volume.toSphere)`. -/
def sphericalHarmonicRealProj (n l : ℕ) : Lp ℝ 2
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) →L[ℝ] Lp ℝ 2
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
  (sphericalHarmonicToSphereLpSubmodule (Fin n) l).starProjection

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphericalHarmonicRealProj`. -/
theorem sphericalHarmonicRealProj_def (n l : ℕ) :
    sphericalHarmonicRealProj n l =
      (sphericalHarmonicToSphereLpSubmodule (Fin n) l).starProjection := by rfl

/-- Contraction bound `‖sphericalHarmonicRealProj n l f‖ ≤ ‖f‖`. -/
theorem norm_sphericalHarmonicRealProj_le (n l : ℕ)
  (f : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    ‖sphericalHarmonicRealProj n l f‖ ≤ ‖f‖ :=
  (sphericalHarmonicToSphereLpSubmodule (Fin n) l).norm_starProjection_apply_le f

/-- Real `L^2` spherical harmonic decomposition `HasSum (fun l ↦ sphericalHarmonicRealProj n l f) f`
for every `[NeZero n]`. -/
theorem hasSum_sphericalHarmonicRealProj {n : ℕ} [NeZero n]
  (f : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    HasSum (fun l ↦ sphericalHarmonicRealProj n l f) f := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hdense :
      ⊤ ≤ (⨆ i : ℕ, sphericalHarmonicToSphereLpSubmodule (Fin n) i).topologicalClosure :=
    le_of_eq (Submodule.topologicalClosure_eq_top_iff.mpr
      (orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot (σ := Fin n))).symm
  let hsum := IsHilbertSum.mkInternal (F := sphericalHarmonicToSphereLpSubmodule (Fin n))
    orthogonalFamily_sphericalHarmonicToSphereLpSubmodule hdense
  let w := hsum.linearIsometryEquiv f
  have hhas := hsum.hasSum_linearIsometryEquiv_symm w
  rw [LinearIsometryEquiv.symm_apply_apply] at hhas
  let v : ℕ → Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) := fun k ↦
    (sphericalHarmonicToSphereLpSubmodule (Fin n) k).subtypeₗᵢ (w k)
  have hhas_v : HasSum v f := hhas
  have hcoord : v = fun l : ℕ ↦ sphericalHarmonicRealProj n l f := funext fun l ↦ by
    rw [sphericalHarmonicRealProj_def]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (w l).2 fun u hu ↦ ?_).symm
    rw [inner_sub_left, sub_eq_zero]
    let g_fn : ℕ → ℝ := fun k ↦ ⟪v k, u⟫_ℝ
    have h1 : HasSum g_fn ⟪f, u⟫_ℝ := by
      have hm := hhas_v.mapL (innerSL ℝ u)
      have h_eq : (innerSL ℝ u ∘ v) = g_fn := funext fun k ↦ by
        dsimp only [Function.comp_apply, g_fn]; rw [innerSL_apply_apply, real_inner_comm]
      have h_val : (innerSL ℝ u) f = ⟪f, u⟫_ℝ := by
        rw [innerSL_apply_apply, real_inner_comm]
      change HasSum (innerSL ℝ u ∘ v) ((innerSL ℝ u) f) at hm
      rwa [h_eq, h_val] at hm
    have h2 : HasSum g_fn (g_fn l) :=
      hasSum_single l fun k hk ↦
        orthogonalFamily_sphericalHarmonicToSphereLpSubmodule (σ := Fin n) hk (w k) ⟨u, hu⟩
    exact HasSum.unique h1 h2
  rwa [← hcoord]

/-- Agreement between `sphericalHarmonicRealProj` and `zonalProjectionLp` for `3 ≤ n`. -/
theorem sphericalHarmonicRealProj_eq_zonalProjectionLp {n : ℕ} (hn : 3 ≤ n) (l : ℕ) :
    sphericalHarmonicRealProj n l = zonalProjectionLp n 2 hn l := by
  ext1 f
  rw [sphericalHarmonicRealProj_def]
  obtain ⟨Y₀, hY₀, hY₀_eq⟩ := zonalProjectionLp_mem_map_sphericalHarmonicSubmodule hn l f
  have hmem : zonalProjectionLp n 2 hn l f ∈ sphericalHarmonicToSphereLpSubmodule (Fin n) l :=
    mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr ⟨Y₀, hY₀, hY₀_eq⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  rcases mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hw with ⟨Y, hY, rfl⟩
  rw [inner_sub_left, sub_eq_zero]
  set fn : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
  have h1 : ⟪zonalProjectionLp n 2 hn l f,
    ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℝ Y⟫_ℝ =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (zonalHarmonic l x : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y * fn y
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) *
          Y x ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_zonalProjectionLp hn l f,
      Y.coeFn_toLp (p := 2) (𝕜 :=
        ℝ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))] with x hx1 hx2
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx1, hx2, mul_comm]
  have h2 : ⟪f,
    ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℝ Y⟫_ℝ =
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, fn y *
    Y y ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Y.coeFn_toLp (p := 2) (𝕜 :=
      ℝ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))] with y hy
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hy, mul_comm]
  rw [h1, h2]
  have hZ_cont : Continuous fun q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × sphere
    (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
    (zonalHarmonic l q.1 : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) q.2 := by
    rw [show
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (zonalHarmonic l q.1 : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) q.2) =
        fun q ↦ (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℝ) *
          (Polynomial.sphericalGegenbauerPoly ℝ n l).eval ⟪q.2.1, q.1.1⟫_ℝ from
      funext fun q ↦ InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
        (by omega) l q.1 q.2]
    fun_prop
  have hf_int : Integrable fn (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
    have hf_to : Integrable fn (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
      integrable_toSphere_of_lp f
    rw [toSphere_eq_smul_uniformSphereMeasure (by omega)] at hf_to
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr
      (sphereSurfaceArea_pos (by omega))).ne' ENNReal.ofReal_ne_top).mp hf_to
  have hjoint : Integrable (Function.uncurry fun x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ((zonalHarmonic l x : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y * Y x) * fn y)
      ((Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) := by
    let g_xy : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℝ := fun q ↦ (zonalHarmonic l q.1 : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) q.2 * Y q.1
    have hg_cont : Continuous g_xy := hZ_cont.mul (Y.continuous.comp continuous_fst)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    refine (((integrable_const (max M 0)).mul_prod hf_int.norm)).mono'
      (hg_cont.aestronglyMeasurable.mul hf_int.aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM q (mem_univ q)).trans (le_max_left _ _)) (norm_nonneg _)
  have hswap : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (zonalHarmonic l x : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y * fn y
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) *
          Y x ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((zonalHarmonic l x : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y * Y x) *
        fn y ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rw [show (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (zonalHarmonic l x : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y * fn y
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) * Y x) =
        fun x ↦ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((zonalHarmonic l x : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y * Y x) * fn y
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) from funext fun x ↦ by
      rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)]
    exact integral_integral_swap hjoint
  rw [hswap]
  have hinner (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((zonalHarmonic l x : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y * Y x) *
        fn y ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        sphereSurfaceArea n * (fn y * Y y) := by
    rw [integral_mul_const, toSphere_eq_smul_uniformSphereMeasure (by omega), integral_smul_measure,
      ENNReal.toReal_ofReal (sphereSurfaceArea_pos (by omega)).le, smul_eq_mul,
      show (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (zonalHarmonic l x : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y * Y x) =
        fun x ↦ (zonalHarmonic l y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) x * Y x from
        funext fun x ↦ by rw [zonalHarmonic_symm],
      integral_zonalHarmonic_mul l y ⟨Y, hY⟩]
    ring
  simp_rw [hinner]
  rw [integral_const_mul, ← ENNReal.toReal_ofReal (sphereSurfaceArea_pos (by omega)).le,
    ← smul_eq_mul, ← integral_smul_measure, ← toSphere_eq_smul_uniformSphereMeasure (by omega)]

/-- Real `L^2` spherical harmonic decomposition for `zonalProjectionLp` (`3 ≤ n`). -/
theorem hasSum_zonalProjectionLp {n : ℕ} (hn : 3 ≤ n)
  (f : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    HasSum (fun l ↦ zonalProjectionLp n 2 hn l f) f := by
  have : NeZero n := ⟨by omega⟩
  simp_rw [← sphericalHarmonicRealProj_eq_zonalProjectionLp hn]
  exact hasSum_sphericalHarmonicRealProj f

/-- Degree-`l` orthogonal projection `F_{l,n}` on complex `Lp ℂ 2 (volume.toSphere)`. -/
def sphericalHarmonicProj (n l : ℕ) : Lp ℂ 2
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) →L[ℂ] Lp ℂ 2
  (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
  (sphericalHarmonicToSphereComplexLpSubmodule n l).starProjection

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphericalHarmonicProj`. -/
theorem sphericalHarmonicProj_def (n l : ℕ) :
    sphericalHarmonicProj n l = (sphericalHarmonicToSphereComplexLpSubmodule n l).starProjection :=
  by rfl

/-- Contraction bound `‖sphericalHarmonicProj n l f‖ ≤ ‖f‖`. -/
theorem norm_sphericalHarmonicProj_le (n l : ℕ)
  (f : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    ‖sphericalHarmonicProj n l f‖ ≤ ‖f‖ :=
  (sphericalHarmonicToSphereComplexLpSubmodule n l).norm_starProjection_apply_le f

/-- Range membership
`sphericalHarmonicProj n l f ∈ sphericalHarmonicToSphereComplexLpSubmodule n l`. -/
theorem sphericalHarmonicProj_mem (n l : ℕ)
  (f : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    sphericalHarmonicProj n l f ∈ sphericalHarmonicToSphereComplexLpSubmodule n l :=
  Submodule.starProjection_apply_mem _ f

/-- Best approximation property: `‖f - sphericalHarmonicProj n l f‖ ≤ ‖f - Y‖` for every `Y` in
the degree-`l` complex harmonic subspace. -/
theorem sphericalHarmonicProj_bestApprox (n l : ℕ)
  (f : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))
    {Y : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))}
      (hY : Y ∈ sphericalHarmonicToSphereComplexLpSubmodule n l) :
    ‖f - sphericalHarmonicProj n l f‖ ≤ ‖f - Y‖ := by
  have hmem : Y - sphericalHarmonicProj n l f ∈ sphericalHarmonicToSphereComplexLpSubmodule n l :=
    Submodule.sub_mem _ hY (sphericalHarmonicProj_mem n l f)
  have horth : ⟪f - sphericalHarmonicProj n l f, Y - sphericalHarmonicProj n l f⟫_ℂ = 0 := by
    rw [sphericalHarmonicProj_def]
    exact Submodule.starProjection_inner_eq_zero _ _ hmem
  have hdecomp : f - Y = (f - sphericalHarmonicProj n l f) - (Y - sphericalHarmonicProj n l f) := by
    abel
  have hsq : ‖f - sphericalHarmonicProj n l f‖ ^ 2 ≤ ‖f - Y‖ ^ 2 := by
    have hnorm := norm_sub_sq (𝕜 := ℂ)
      (f - sphericalHarmonicProj n l f) (Y - sphericalHarmonicProj n l f)
    rw [← hdecomp, horth, map_zero, mul_zero, sub_zero] at hnorm
    linarith [sq_nonneg ‖Y - sphericalHarmonicProj n l f‖]
  nlinarith [norm_nonneg (f - sphericalHarmonicProj n l f), norm_nonneg (f - Y)]

/-- Real/imaginary splitting of `sphericalHarmonicProj` into `sphericalHarmonicRealProj`. -/
theorem sphericalHarmonicProj_eq_realProj (n l : ℕ)
  (f : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    sphericalHarmonicProj n l f =
      toComplexToSphereLp n
        (sphericalHarmonicRealProj n l
        (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
        f)) +
      Complex.I •
        toComplexToSphereLp n (sphericalHarmonicRealProj n l
          (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
            f)) := by
  rw [sphericalHarmonicProj_def]
  have hre_mem : sphericalHarmonicRealProj n l
    (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f) ∈
      sphericalHarmonicToSphereLpSubmodule (Fin n) l :=
    Submodule.starProjection_apply_mem _ _
  have him_mem : sphericalHarmonicRealProj n l
    (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f) ∈
      sphericalHarmonicToSphereLpSubmodule (Fin n) l :=
    Submodule.starProjection_apply_mem _ _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.add_mem _ (toComplexToSphereLp_mem_complexSubmodule hre_mem)
      (Submodule.smul_mem _ Complex.I (toComplexToSphereLp_mem_complexSubmodule him_mem)))
    fun w hw ↦ ?_
  obtain ⟨hw_re, hw_im⟩ := mem_sphericalHarmonicToSphereComplexLpSubmodule_iff.mp hw
  have horth_c (u : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
      ⟪toComplexToSphereLp n (u - sphericalHarmonicRealProj n l u), w⟫_ℂ = 0 := by
    rw [inner_toComplexToSphereLp_left, sphericalHarmonicRealProj_def,
      Submodule.starProjection_inner_eq_zero u _ hw_re,
      Submodule.starProjection_inner_eq_zero u _ hw_im]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
  have hdiff : f - (toComplexToSphereLp n
        (sphericalHarmonicRealProj n l
          (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
          f)) +
      Complex.I • toComplexToSphereLp n
        (sphericalHarmonicRealProj n l
          (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
          f))) =
      toComplexToSphereLp n
        (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f
        -
        sphericalHarmonicRealProj n l
          (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
          f)) +
      Complex.I • toComplexToSphereLp n
        (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f
        -
        sphericalHarmonicRealProj n l
          (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
          f)) := by
    have hsplit := eq_toComplexToSphereLp_re_add_I_smul_im n f
    have hre_sub :=
      (toComplexToSphereLp n).map_sub
      (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f)
      (sphericalHarmonicRealProj n l
        (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
        f))
    have him_sub :=
      (toComplexToSphereLp n).map_sub
      (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) f)
      (sphericalHarmonicRealProj n l
        (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
        f))
    have halg {G : Type} [AddCommGroup G] (A B PA PB : G) :
        (A + B) - (PA + PB) = (A - PA) + (B - PB) := by abel
    have hsmul (B PB : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
        Complex.I • (B - PB) = Complex.I • B - Complex.I • PB :=
      smul_sub Complex.I B PB
    exact (congrArg (· - _) hsplit).trans
      ((halg (G :=
        Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) _ _ _ _).trans
        (congrArg₂ (· + ·) hre_sub.symm
        ((hsmul _ _).symm.trans (congrArg (Complex.I • ·) him_sub.symm))))
  rw [hdiff, inner_add_left, inner_smul_left, horth_c, horth_c]
  simp only [mul_zero, add_zero]

/-- Complex `L^2` spherical harmonic decomposition `HasSum (fun l ↦ sphericalHarmonicProj n l f) f`
for every `[NeZero n]`. -/
theorem hasSum_sphericalHarmonicProj {n : ℕ} [NeZero n]
  (f : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    HasSum (fun l ↦ sphericalHarmonicProj n l f) f := by
  have hsum :=
    ((hasSum_sphericalHarmonicRealProj
    (Complex.reCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
    f)).mapL
    (toComplexToSphereLp n)).add
    (((hasSum_sphericalHarmonicRealProj
      (Complex.imCLM.compLpL 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
      f)).mapL
      (toComplexToSphereLp n)).const_smul Complex.I)
  simp_rw [← sphericalHarmonicProj_eq_realProj n _ f] at hsum
  rwa [← eq_toComplexToSphereLp_re_add_I_smul_im n f] at hsum

/-- Orthonormal-basis expansion `sphericalHarmonicProj n l f = ∑ j, ⟪b_ℂ j, f⟫ • b_ℂ j` for any
real orthonormal basis `b` of `sphericalHarmonicToSphereLpSubmodule (Fin n) l`. -/
theorem sphericalHarmonicProj_eq_sum_orthonormalBasis {n l : ℕ} {J : Type*} [Fintype J]
    (b : OrthonormalBasis J ℝ (sphericalHarmonicToSphereLpSubmodule (Fin n) l))
    (f : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    sphericalHarmonicProj n l f =
      ∑ j : J,
        (⟪toComplexToSphereLp n
        (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))), f⟫_ℂ) •
        toComplexToSphereLp n
          (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) := by
  classical
  rw [sphericalHarmonicProj_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (toComplexToSphereLp_mem_complexSubmodule (b j).2)) fun w hw ↦ ?_
  rw [← span_toComplexToSphereLp_orthonormalBasis_eq b] at hw
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
  rintro _ ⟨i, rfl⟩
  rw [inner_sub_left, sum_inner, sub_eq_zero]
  have hterm (j : J) :
      ⟪toComplexToSphereLp n
        (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))),
        toComplexToSphereLp n
          (b i : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))⟫_ℂ =
          if j = i then 1 else 0 := by
    rw [inner_toComplexToSphereLp]
    have hji : ⟪(b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))),
      (b i : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))⟫_ℝ = if j =
      i then 1 else 0 := by
      rw [← Submodule.coe_inner]; exact orthonormal_iff_ite.mp b.orthonormal j i
    rw [hji]; split_ifs <;> simp
  have hsum : ∑ j : J,
    ⟪(⟪toComplexToSphereLp n
    (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))), f⟫_ℂ) •
        toComplexToSphereLp n
          (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))),
        toComplexToSphereLp n
          (b i : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))⟫_ℂ =
      starRingEnd ℂ
        ⟪toComplexToSphereLp n
        (b i : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))), f⟫_ℂ := by
    simp_rw [inner_smul_left, hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [hsum, inner_conj_symm]

private noncomputable def unifToSphereHarmonicIso {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    sphericalHarmonicLpSubmodule (Fin n) l ≃ₗᵢ[ℝ]
      sphericalHarmonicToSphereLpSubmodule (Fin n) l := by
  let scale : sphericalHarmonicSubmodule (Fin n) l ≃ₗ[ℝ]
      sphericalHarmonicToSphereLpSubmodule (Fin n) l :=
    Submodule.equivMapOfInjective
      (ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
        ℝ).toLinearMap
      (ContinuousMap.toLp_injective (p := 2) (𝕜 :=
        ℝ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) _
  let lin : sphericalHarmonicLpSubmodule (Fin n) l ≃ₗ[ℝ]
      sphericalHarmonicToSphereLpSubmodule (Fin n) l :=
    ((sphericalHarmonicEquivLp l).symm.trans
      (LinearEquiv.smulOfNeZero ℝ (sphericalHarmonicSubmodule (Fin n) l)
        (Real.sqrt (sphereSurfaceArea n))⁻¹
        (inv_ne_zero (Real.sqrt_pos.mpr (sphereSurfaceArea_pos hn)).ne'))).trans scale
  refine { toLinearEquiv := lin, norm_map' := fun x ↦ ?_ }
  obtain ⟨Y, rfl⟩ := (sphericalHarmonicEquivLp l).surjective x
  let yLp : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    (sphericalHarmonicEquivLp l Y).1
  have hlin :
    (lin (sphericalHarmonicEquivLp l Y) : Lp ℝ 2
    (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) =
      (Real.sqrt (sphereSurfaceArea n))⁻¹ • ContinuousMap.toLp 2
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℝ Y.1 := by
    change (scale ((Real.sqrt (sphereSurfaceArea n))⁻¹ •
        ((sphericalHarmonicEquivLp l).symm (sphericalHarmonicEquivLp l Y)))).1 = _
    rw [LinearEquiv.symm_apply_apply]
    change (ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℝ)
      (((Real.sqrt (sphereSurfaceArea n))⁻¹ • Y).1) = _
    rw [Submodule.coe_smul_of_tower, map_smul]
  have hsq :
    ‖(lin (sphericalHarmonicEquivLp l Y) : Lp ℝ 2
    (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))‖ ^ 2 = ‖yLp‖ ^ 2 := by
    rw [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt (sphereSurfaceArea_pos hn).le,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      L2.inner_def, L2.inner_def]
    have h1 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪(ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℝ Y.1)
      ξ,
          (ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℝ
            Y.1) ξ⟫_ℝ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Y.1 ξ *
          Y.1 ξ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
      refine integral_congr_ae ?_
      filter_upwards [Y.1.coeFn_toLp (p := 2) (𝕜 :=
        ℝ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))] with ξ hξ
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hξ]
    have h2 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪yLp ξ, yLp ξ⟫_ℝ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Y.1 ξ *
          Y.1 ξ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      dsimp only [yLp]; rw [coe_sphericalHarmonicEquivLp_apply]
      refine integral_congr_ae ?_
      filter_upwards [Y.1.coeFn_toLp (p := 2) (𝕜 :=
        ℝ) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))] with ξ hξ
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hξ]
    have hscale : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Y.1 ξ *
      Y.1 ξ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        sphereSurfaceArea n * ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Y.1 ξ *
          Y.1 ξ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      rw [toSphere_eq_smul_uniformSphereMeasure hn, integral_smul_measure,
        ENNReal.toReal_ofReal (sphereSurfaceArea_pos hn).le, smul_eq_mul]
    rw [h1, h2, hscale, inv_mul_cancel_left₀ (sphereSurfaceArea_pos hn).ne']
  change
    ‖(lin (sphericalHarmonicEquivLp l Y) : Lp ℝ 2
    (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))‖ = ‖yLp‖
  nlinarith
    [norm_nonneg
    (lin (sphericalHarmonicEquivLp l Y) : Lp ℝ 2
    (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))), norm_nonneg yLp]

/-- Pointwise a.e. Gegenbauer kernel representation of `sphericalHarmonicProj n l f` for `2 ≤ n`:
`(F_{l,n} f) ξ = (d_l / |S^{n-1}|) * ∫ η, P_l^{(n)}(⟪ξ, η⟫) * f η ∂σ(η)`. -/
theorem sphericalHarmonicProj_eq_integral {n : ℕ} (hn : 2 ≤ n) (l : ℕ)
  (f : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    (sphericalHarmonicProj n l f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℂ) =ᵐ[Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))]
      fun ξ ↦ ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℂ) /
          (sphereSurfaceArea n : ℂ)) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (((Polynomial.sphericalGegenbauerPoly ℝ n l).eval
          ⟪(ξ : EuclideanSpace ℝ (Fin n)), (η : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : ℂ) *
            f η ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
  let b_unif := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin n) l)
  let b := b_unif.map (unifToSphereHarmonicIso (by omega) l)
  let u (j) : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
    (Real.sqrt (sphereSurfaceArea n))⁻¹ • ((sphericalHarmonicEquivLp l).symm (b_unif j)).1
  have hu_eq (j) : ContinuousMap.toLp 2
    (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℝ (u j) =
    (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) := by
    change ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℝ
      (u j) =
      (unifToSphereHarmonicIso (by
        omega) l (b_unif j) : Lp ℝ 2
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))
    dsimp [u, unifToSphereHarmonicIso]
    rfl
  have hsum_u (ξ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ∑ j, u j ξ * u j η =
      ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℝ) / sphereSurfaceArea n) *
        (Polynomial.sphericalGegenbauerPoly ℝ n l).eval ⟪(ξ : EuclideanSpace ℝ (Fin n)),
          (η : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    have hZ := zonalHarmonic_apply_eq_sum_orthonormalBasis l b_unif η ξ
    have hZ2 := InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
      hn l η ξ
    have hterm (j) : u j ξ * u j η =
        (sphereSurfaceArea n)⁻¹ *
          (((sphericalHarmonicEquivLp l).symm (b_unif j)).1 ξ *
            ((sphericalHarmonicEquivLp l).symm (b_unif j)).1 η) := by
      let Yj : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
        ((sphericalHarmonicEquivLp l).symm (b_unif j)).1
      change ((Real.sqrt (sphereSurfaceArea n))⁻¹ * Yj ξ) *
          ((Real.sqrt (sphereSurfaceArea n))⁻¹ * Yj η) =
        (sphereSurfaceArea n)⁻¹ * (Yj ξ * Yj η)
      calc ((Real.sqrt (sphereSurfaceArea n))⁻¹ * Yj ξ) *
            ((Real.sqrt (sphereSurfaceArea n))⁻¹ * Yj η)
          = ((Real.sqrt (sphereSurfaceArea n))⁻¹ ^ 2) * (Yj ξ * Yj η) := by ring
        _ = (sphereSurfaceArea n)⁻¹ * (Yj ξ * Yj η) := by
            rw [inv_pow, Real.sq_sqrt (sphereSurfaceArea_pos (by omega)).le]
    simp_rw [hterm, ← Finset.mul_sum, ← hZ, hZ2]
    ring
  have hrep := sphericalHarmonicProj_eq_sum_orthonormalBasis b f
  have hae_sum : (sphericalHarmonicProj n l f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
    ℂ) =ᵐ[Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))]
      fun ξ ↦ ∑ j,
        (⟪toComplexToSphereLp n
        (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))), f⟫_ℂ) *
        (u j ξ : ℂ) := by
    rw [hrep]
    let c_fn (j) : ℂ :=
      ⟪toComplexToSphereLp n
      (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))), f⟫_ℂ
    let w_fn (j) : Lp ℂ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
      toComplexToSphereLp n
      (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))
    have hpt (j) : ⇑(c_fn j • w_fn j)
      =ᵐ[Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))] fun ξ ↦ c_fn j *
      (u j ξ : ℂ) := by
      have hbj : (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))
        =ᵐ[Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))] u j :=
        (hu_eq j).symm ▸ (u j).coeFn_toLp (p := 2) (𝕜 :=
          ℝ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
      filter_upwards [Lp.coeFn_smul (c_fn j) (w_fn j),
        coeFn_toComplexToSphereLp n
          (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))),
          hbj] with ξ h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦ c_fn j • w_fn j),
      ae_all_iff.mpr hpt] with ξ h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  refine hae_sum.trans (ae_of_all _ fun ξ ↦ ?_)
  have hf_int : Integrable (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
    ℂ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
  have hinner_j (j) :
    ⟪toComplexToSphereLp n
    (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))), f⟫_ℂ =
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u j η : ℂ) *
        f η ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [L2.inner_def]
    have hbj : (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))
      =ᵐ[Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))] u j :=
      (hu_eq j).symm ▸ (u j).coeFn_toLp (p := 2) (𝕜 :=
        ℝ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
    refine integral_congr_ae ?_
    filter_upwards
      [coeFn_toComplexToSphereLp n
      (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))),
      hbj] with η h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hint_j (j) : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
    ((u j ξ : ℂ) * (u j η : ℂ)) *
    f η) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    let g_eta : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ := fun η ↦ (u j ξ : ℂ) * (u j η : ℂ)
    have hg_cont : Continuous g_eta :=
      (Complex.continuous_ofReal.comp (u j).continuous).const_mul (u j ξ : ℂ)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    refine (hf_int.norm.const_mul (max M 0)).mono'
      (hg_cont.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      (ae_of_all _ fun η ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM η (mem_univ η)).trans (le_max_left _ _)) (norm_nonneg _)
  calc ∑ j,
    (⟪toComplexToSphereLp n
    (b j : Lp ℝ 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))), f⟫_ℂ) *
    (u j ξ : ℂ)
      = ∑ j, ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ((u j ξ : ℂ) * (u j η : ℂ)) *
        f η ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hinner_j j, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    _ = ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∑ j, ((u j ξ : ℂ) * (u j η : ℂ)) *
      f η ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
        (integral_finsetSum _ fun j _ ↦ hint_j j).symm
    _ = ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℂ) /
          (sphereSurfaceArea n : ℂ)) *
          (((Polynomial.sphericalGegenbauerPoly ℝ n l).eval ⟪ξ.1, η.1⟫_ℝ : ℝ) : ℂ)) *
          f η ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
        refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
        dsimp only
        rw [← Finset.sum_mul]
        congr 1
        have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) (hsum_u ξ η)
        simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div] using hc
    _ = ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) : ℂ) / (sphereSurfaceArea n : ℂ)) *
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (((Polynomial.sphericalGegenbauerPoly ℝ n l).eval ⟪ξ.1, η.1⟫_ℝ : ℝ) : ℂ) *
            f η ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
        simp_rw [mul_assoc]; exact integral_const_mul _ _

end Projections

end PaperLib.MvPolynomial

/-! ### Section 4: `SO(n)` orbit pushforward to `uniformSphereMeasure` (`2 ≤ n`) -/

namespace PaperLib.Matrix.SpecialOrthogonalGroup

open _root_.Matrix.SpecialOrthogonalGroup

/-- For `2 ≤ n` (`[NeZero n]`), the orbit map `R ↦ actSphere R (northPole n)` pushes
`haarProbMeasure n` forward to `uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`. -/
theorem measurePreserving_actSphere_northPole {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    MeasurePreserving (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ actSphere R (northPole n))
      (haarProbMeasure n) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨(continuous_actSphere_left (northPole n)).measurable, ?_⟩
  ext s hs
  have hpre : MeasurableSet ((fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
    actSphere R (northPole n)) ⁻¹' s) :=
    (continuous_actSphere_left (northPole n)).measurable hs
  rw [Measure.map_apply (continuous_actSphere_left (northPole n)).measurable hs,
    ← MeasureTheory.lintegral_indicator_one hpre,
    lintegral_haarProbMeasure_eq_sphere_stabilizer (f :=
      ((fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      actSphere R (northPole n)) ⁻¹' s).indicator 1) hn
      (measurable_const.indicator hpre).aemeasurable]
  have hterm (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      ∫⁻ h : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ,
          ((fun R ↦ actSphere R (northPole n)) ⁻¹' s).indicator 1
            (sphereSection n hn η * stabilizerEmb (Nat.sub_le n 1) h)
          ∂haarProbMeasure (n - 1) =
        s.indicator 1 η := by
    have hact (h : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ) :
        actSphere (sphereSection n hn η * stabilizerEmb (Nat.sub_le n 1) h) (northPole n) = η := by
      rw [actSphere_mul,
        stabilizerEmb_actSphere_northPole (Nat.sub_lt (NeZero.pos n) zero_lt_one) h,
        actSphere_sphereSection_northPole]
    have hconst : (fun h : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ ↦
      ((fun R ↦ actSphere R (northPole n)) ⁻¹' s).indicator
        (1 : Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ≥0∞) (sphereSection n hn η *
          stabilizerEmb (Nat.sub_le n 1) h)) =
        fun _ ↦ s.indicator 1 η := funext fun h ↦ by
      have hmem : sphereSection n hn η * stabilizerEmb (Nat.sub_le n 1) h ∈
          (fun R ↦ actSphere R (northPole n)) ⁻¹' s ↔ η ∈ s := by
        change actSphere _ (northPole n) ∈ s ↔ η ∈ s; rw [hact h]
      by_cases hη : η ∈ s
      · rw [Set.indicator_of_mem (hmem.mpr hη), Set.indicator_of_mem hη]; rfl
      · rw [Set.indicator_of_notMem (mt hmem.mp hη), Set.indicator_of_notMem hη]
    rw [hconst, lintegral_const, measure_univ, mul_one]
  simp_rw [hterm, MeasureTheory.lintegral_indicator_one hs]

/-- For `2 ≤ n` and any `ξ : sphere 0 1`, `R ↦ actSphere R ξ` pushes `haarProbMeasure n`
forward to `uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`. -/
theorem measurePreserving_actSphere_apply {n : ℕ} (hn : 2 ≤ n)
  (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    MeasurePreserving (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ actSphere R ξ)
      (haarProbMeasure n) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨g₀, hg₀⟩ := exists_actSphere_northPole_eq hn ξ
  have hcomp : (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ actSphere R ξ) =
    (fun R ↦ actSphere R (northPole n)) ∘ (· * g₀) := by
    funext R; simp [← hg₀, actSphere_mul]
  rw [hcomp]
  exact (measurePreserving_actSphere_northPole hn).comp (measurePreserving_mul_right _ g₀)

/-- For `2 ≤ n` and any `ξ : sphere 0 1`, `R ↦ actSphere R⁻¹ ξ` pushes `haarProbMeasure n`
forward to `uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`. -/
theorem measurePreserving_actSphere_inv_apply {n : ℕ} (hn : 2 ≤ n)
  (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    MeasurePreserving (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ actSphere R⁻¹ ξ)
      (haarProbMeasure n) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  (measurePreserving_actSphere_apply hn ξ).comp (Measure.measurePreserving_inv (haarProbMeasure n))

end PaperLib.Matrix.SpecialOrthogonalGroup

end

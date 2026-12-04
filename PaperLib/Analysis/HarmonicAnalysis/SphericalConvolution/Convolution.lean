module

public import PaperLib.Analysis.HarmonicAnalysis.SphericalConvolution.Projections

import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# $SO(n - 1)$-Invariant Zonal Characterization and $SO(n)$ Spherical Convolution

Builds on `PaperLib.Analysis.HarmonicAnalysis.SphericalConvolution.Projections` to establish
the $SO(n)$ Driscoll--Healy spherical convolution theorem on
$\mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`3 ≤ n`):

1. **Normalized zonal basis harmonics (`zonalBasisHarmonic`, `zonalBasisHarmonicToSphere`)**:
   unit-norm $SO(n - 1)$-invariant zonal spherical harmonics with respect to
   `uniformSphereMeasure` and `volume.toSphere`.
2. **$SO(n - 1)$-invariant zonal characterization**
   (`eq_mul_sphericalGegenbauer_of_stabilizerEmb_inv`):
   every degree-`l` spherical harmonic on $\mathbb{S}^{n-1}$ (`3 ≤ n`) invariant under
   `stabilizerEmb (Nat.sub_le n 1)` equals `Y (northPole n) * P_l^{(n)}(⟪η, northPole n⟫)`.
3. **$SO(n)$ spherical convolution (`sphericalConv`) and Driscoll--Healy theorem**:
   $L^2$ integrability, pointwise Cauchy--Schwarz bound `norm_sphericalConv_le`, `MemLp` closure,
   the $SO(n)$ convolution Fourier identity `integral_sphericalConv_mul_star_harmonic` (and its
   `volume.toSphere` form `integral_sphericalConv_mul_star_harmonic_toSphere`), zonal convolution
   equivalence `sphericalConv_zonal_right`, concrete `n = 3` witnesses, and an `n = 4`
   normalization-factor sharpness witness.

## Main declarations

* `PaperLib.MvPolynomial.zonalBasisHarmonic`,
  `PaperLib.MvPolynomial.zonalBasisHarmonicToSphere`,
  `PaperLib.MvPolynomial.zonalBasisHarmonic_stabilizerEmb`,
  `PaperLib.MvPolynomial.zonalBasisHarmonic_mem_complexSubmodule`,
  `PaperLib.MvPolynomial.norm_toLp_zonalBasisHarmonic_uniformSphereMeasure`,
  `PaperLib.MvPolynomial.norm_toLp_zonalBasisHarmonicToSphere`.
* `PaperLib.MvPolynomial.eq_mul_sphericalGegenbauer_of_stabilizerEmb_inv`.
* `PaperLib.MvPolynomial.sphericalConv`,
  `PaperLib.MvPolynomial.integrable_sphericalConv_integrand`,
  `PaperLib.MvPolynomial.norm_sphericalConv_le`,
  `PaperLib.MvPolynomial.memLp_sphericalConv`,
  `PaperLib.MvPolynomial.memLp_sphericalConv_toSphere`,
  `PaperLib.MvPolynomial.integral_sphericalConv_mul_star_harmonic`,
  `PaperLib.MvPolynomial.integral_sphericalConv_mul_star_harmonic_toSphere`,
  `PaperLib.MvPolynomial.sphericalConv_zonal_right`.
* `PaperLib.MvPolynomial.integral_sphericalConv_mul_star_harmonic_witness_fin_three_zero`,
  `PaperLib.MvPolynomial.integral_sphericalConv_mul_star_harmonic_witness_fin_three_one`,
  `PaperLib.MvPolynomial.sharpness_sphericalConv_factor_fin_four_one`.

## References

* J. R. Driscoll and D. M. Healy, *Computing Fourier Transforms and Convolutions on the
  2-Sphere*, Advances in Applied Mathematics 15 (1994), `doi:10.1006/aama.1994.1008`.
* I. J. Schoenberg, *Positive definite functions on spheres*, Duke Mathematical Journal 9
  (1942), `doi:10.1215/s0012-7094-42-00908-6`.
* Helmut Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics*, Cambridge
  University Press, 1996, `doi:10.1017/cbo9780511530005`.
* Kendall Atkinson and Weimin Han, *Spherical Harmonics and Approximations on the Unit Sphere:
  An Introduction*, Springer, 2012, `doi:10.1007/978-3-642-25983-8`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open _root_.Matrix.SpecialOrthogonalGroup
open PaperLib.Matrix.SpecialOrthogonalGroup
open scoped ENNReal InnerProductSpace Matrix Topology

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### Section 1: Normalized `SO(n - 1)`-invariant zonal basis harmonics -/

private lemma finrank_harmonicSubmodule_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    0 < Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) := by
  by_cases hn2 : n = 2
  · subst hn2
    rcases l with _ | _ | e
    · rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin]; norm_num
    · rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin]; norm_num
    · rw [finrank_harmonicSubmodule_add_two, Fintype.card_fin, Nat.multichoose_eq,
        Nat.multichoose_eq, show 2 + (e + 2) - 1 = e + 3 by omega,
        show 2 + e - 1 = e + 1 by omega]
      have h1 : (e + 3).choose (e + 2) = e + 3 := by
        rw [← Nat.choose_symm (by omega : e + 2 ≤ e + 3), show e + 3 - (e + 2) = 1 by omega,
          Nat.choose_one_right]
      have h2 : (e + 1).choose e = e + 1 := by
        rw [← Nat.choose_symm (by omega : e ≤ e + 1), show e + 1 - e = 1 by omega,
          Nat.choose_one_right]
      omega
  · have hn3 : 3 ≤ n := by omega
    have hn_cast : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hpos : (0 : ℝ) < Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) := by
      rw [finrank_harmonicSubmodule_fin hn3 l]
      exact mul_pos (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith))
        (Polynomial.eval_one_gegenbauerPoly_pos (by linarith) l)
    exact_mod_cast hpos

/-- Unit-norm `SO(n - 1)`-invariant zonal basis harmonic on `𝕊 n` with respect to
`uniformSphereMeasure`:
`ξ ↦ √(dim H_l(ℝ^n)) * P_l^{(n)}(⟪ξ, northPole n⟫)`. -/
def zonalBasisHarmonic (n l : ℕ) [NeZero n] : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℂ) where
  toFun ξ :=
    ((Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)) *
      (Polynomial.sphericalGegenbauerPoly ℝ n l).eval
        ⟪(ξ : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : ℂ)
  continuous_toFun := by fun_prop

/-- Definitional unfolding of `PaperLib.MvPolynomial.zonalBasisHarmonic`. -/
theorem zonalBasisHarmonic_def (n l : ℕ) [NeZero n] :
    (zonalBasisHarmonic n l : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ) =
      fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ((Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)) *
        (Polynomial.sphericalGegenbauerPoly ℝ n l).eval
          ⟪(ξ : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : ℂ) :=
            by rfl

/-- Pointwise evaluation of `PaperLib.MvPolynomial.zonalBasisHarmonic`. -/
@[simp, grind =]
theorem zonalBasisHarmonic_apply (n l : ℕ) [NeZero n] (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  :
    zonalBasisHarmonic n l ξ =
      ((Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)) *
        (Polynomial.sphericalGegenbauerPoly ℝ n l).eval
          ⟪(ξ : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : ℂ) :=
            by rfl

/-- `SO(n - 1)` invariance of `zonalBasisHarmonic n l` under `stabilizerEmb (Nat.sub_le n 1)`. -/
theorem zonalBasisHarmonic_stabilizerEmb (n l : ℕ) [NeZero n]
  (k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  :
    zonalBasisHarmonic n l (actSphere (stabilizerEmb (Nat.sub_le n 1) k) ξ) =
      zonalBasisHarmonic n l ξ := by
  simp only [zonalBasisHarmonic_apply]
  congr 3
  nth_rw 1 [← stabilizerEmb_actSphere_northPole (Nat.sub_lt (NeZero.pos n) zero_lt_one) k]
  exact inner_actSphere _ ξ (northPole n)

/-- `zonalBasisHarmonic n l` lies in `sphericalHarmonicToSphereComplexLpSubmodule n l` (`2 ≤ n`). -/
theorem zonalBasisHarmonic_mem_complexSubmodule {n : ℕ} [NeZero n] (hn : 2 ≤ n) (l : ℕ) :
    ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℂ
      (zonalBasisHarmonic n l) ∈
      sphericalHarmonicToSphereComplexLpSubmodule n l := by
  let d : ℕ := Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (finrank_harmonicSubmodule_pos_of_two_le hn l)
  let Yr : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
    (Real.sqrt d)⁻¹ • (zonalHarmonic l (northPole n) : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ℝ))
  let Yrc : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℂ) :=
    ⟨fun ξ ↦ (Yr ξ : ℂ), Complex.continuous_ofReal.comp Yr.continuous⟩
  have hYr_eq (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : (Yr ξ : ℂ) =
    zonalBasisHarmonic n l ξ := by
    simp only [Yr, ContinuousMap.smul_apply, smul_eq_mul, zonalBasisHarmonic_apply,
      InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hn l
        (northPole n) ξ, d]
    congr 1
    have hsq : (d : ℝ) = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd.le).symm
    let s : ℝ := Real.sqrt d
    let P_val :=
      (Polynomial.sphericalGegenbauerPoly ℝ n l).eval ⟪(ξ : EuclideanSpace ℝ (Fin n)),
      (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ
    have hd_s : (d : ℝ) = s * s := hsq
    change s⁻¹ * ((d : ℝ) * P_val) = s * P_val
    rw [hd_s, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hd).ne', one_mul]
  have hcomp : ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
    ℂ (zonalBasisHarmonic n l) =
      ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℂ Yrc :=
        by
    apply Lp.ext
    filter_upwards [(zonalBasisHarmonic n l).coeFn_toLp (p := 2) (𝕜 :=
      ℂ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      Yrc.coeFn_toLp (p := 2) (𝕜 :=
        ℂ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))] with ξ h1 h2
    rw [h1, h2]; exact (hYr_eq ξ).symm
  rw [hcomp]
  exact continuousMap_ofReal_mem_complexSubmodule
    (Submodule.smul_mem _ _ (zonalHarmonic l (northPole n)).2)

/-- `L^2(uniformSphereMeasure)` squared integral of `zonalBasisHarmonic n l` equals `1` (`2 ≤ n`).
-/
theorem integral_norm_sq_zonalBasisHarmonic_uniformSphereMeasure {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (l : ℕ) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖zonalBasisHarmonic n l ξ‖ ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 1 := by
  let d : ℕ := Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (finrank_harmonicSubmodule_pos_of_two_le hn l)
  have hpt (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖zonalBasisHarmonic n l ξ‖ ^ 2 =
      (d : ℝ)⁻¹ *
        ((zonalHarmonic l (northPole n) : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ξ *
        (zonalHarmonic l (northPole n) : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ξ) := by
    rw [zonalBasisHarmonic_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _),
      InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hn l
        (northPole n) ξ]
    change (d : ℝ) * _ = _
    field_simp [hd.ne']; ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_zonalHarmonic_mul l (northPole n) (zonalHarmonic l (northPole n)),
    zonalHarmonic_apply_self, inv_mul_cancel₀ hd.ne']

/-- Unit-norm property of `zonalBasisHarmonic n l` in `L^2(uniformSphereMeasure)` (`2 ≤ n`). -/
theorem norm_toLp_zonalBasisHarmonic_uniformSphereMeasure {n : ℕ} [NeZero n] (hn : 2 ≤ n) (l : ℕ) :
    ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ℂ
      (zonalBasisHarmonic n l)‖ = 1 := by
  set u :=
    ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ℂ
    (zonalBasisHarmonic n l)
  have hsq : ‖u‖ ^ 2 = 1 := by
    have hre := inner_self_eq_norm_sq (𝕜 := ℂ) u
    rw [L2.inner_def] at hre
    have hcongr : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ⟪u ξ, u ξ⟫_ℂ) =ᵐ[uniformSphereMeasure (EuclideanSpace ℝ (Fin n))]
        fun ξ ↦ ((‖zonalBasisHarmonic n l ξ‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [(zonalBasisHarmonic n l).coeFn_toLp (p := 2) (𝕜 := ℂ)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))] with ξ hξ
      rw [hξ, inner_self_eq_norm_sq_to_K]; simp [Complex.ofReal_pow]
    rw [integral_congr_ae hcongr, integral_complex_ofReal,
      integral_norm_sq_zonalBasisHarmonic_uniformSphereMeasure hn l, Complex.ofReal_one,
      RCLike.one_re] at hre
    exact hre.symm
  nlinarith [norm_nonneg u]

/-- `volume.toSphere`-normalized variant of `zonalBasisHarmonic`, scaled by
`(Real.sqrt (sphereSurfaceArea n))⁻¹`. -/
def zonalBasisHarmonicToSphere (n l : ℕ) [NeZero n] : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
  ℂ) :=
  ((Real.sqrt (sphereSurfaceArea n))⁻¹ : ℂ) • zonalBasisHarmonic n l

/-- Pointwise evaluation of `PaperLib.MvPolynomial.zonalBasisHarmonicToSphere`. -/
@[simp, grind =]
theorem zonalBasisHarmonicToSphere_apply (n l : ℕ) [NeZero n]
  (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    zonalBasisHarmonicToSphere n l ξ =
      ((Real.sqrt (sphereSurfaceArea n))⁻¹ : ℂ) * zonalBasisHarmonic n l ξ := by rfl

/-- Unit-norm property of `zonalBasisHarmonicToSphere n l` in `L^2(volume.toSphere)` (`2 ≤ n`). -/
theorem norm_toLp_zonalBasisHarmonicToSphere {n : ℕ} [NeZero n] (hn : 2 ≤ n) (l : ℕ) :
    ‖ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℂ
      (zonalBasisHarmonicToSphere n l)‖ = 1 := by
  let u :=
    ContinuousMap.toLp 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) ℂ
    (zonalBasisHarmonicToSphere n l)
  have hsq : ‖u‖ ^ 2 = 1 := by
    have hre := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    rw [L2.inner_def] at hre
    have hcongr : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ⟪u ξ, u ξ⟫_ℂ) =ᵐ[Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))]
        fun ξ ↦ (((sphereSurfaceArea n)⁻¹ * ‖zonalBasisHarmonic n l ξ‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [(zonalBasisHarmonicToSphere n l).coeFn_toLp (p := 2) (𝕜 :=
        ℂ) (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))]
        with ξ hξ
      have hnorm_sq : ‖zonalBasisHarmonicToSphere n l ξ‖ ^ 2 =
          (sphereSurfaceArea n)⁻¹ * ‖zonalBasisHarmonic n l ξ‖ ^ 2 := by
        rw [zonalBasisHarmonicToSphere_apply, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
          Real.sq_sqrt (sphereSurfaceArea_pos (by omega)).le]
      rw [hξ, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, hnorm_sq]
    have hint_real : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (sphereSurfaceArea n)⁻¹ *
      ‖zonalBasisHarmonic n l ξ‖ ^ 2
        ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) = 1 := by
      rw [toSphere_eq_smul_uniformSphereMeasure (by omega), integral_smul_measure,
        ENNReal.toReal_ofReal (sphereSurfaceArea_pos (by omega)).le, smul_eq_mul,
        integral_const_mul, integral_norm_sq_zonalBasisHarmonic_uniformSphereMeasure hn l,
        mul_one, mul_inv_cancel₀ (sphereSurfaceArea_pos (by omega)).ne']
    rw [integral_congr_ae hcongr, integral_complex_ofReal, hint_real, Complex.ofReal_one,
      RCLike.one_re] at hre
    exact hre
  nlinarith [norm_nonneg u]

/-! ### Section 2: `SO(n - 1)`-invariant zonal characterization (`3 ≤ n`) -/

private def dropLastFin {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun i : Fin (n - 1) ↦ x.ofLp (Fin.castLE (Nat.sub_le n 1) i)

private def liftFin {n : ℕ} (w : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) : EuclideanSpace ℝ (Fin n)
  :=
  WithLp.toLp 2 fun i : Fin n ↦ if h : i.val < n - 1 then w.ofLp ⟨i.val, h⟩ else z

private lemma liftFin_dropLastFin {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    liftFin (dropLastFin x) (x.ofLp ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = x := by
  ext i; dsimp [liftFin, dropLastFin]; split_ifs with hi
  · rfl
  · exact congrArg x.ofLp (Fin.ext (by simp; omega))

private lemma norm_sq_dropLastFin {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖dropLastFin x‖ ^ 2 + (x.ofLp ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let e : Fin n ≃ Fin ((n - 1) + 1) := finCongr (Nat.sub_add_cancel hn).symm
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
  simp only [e, finCongr_symm, finCongr_apply, Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin (n - 1), x.ofLp (Fin.cast (Nat.sub_add_cancel hn) i.castSucc) ^ 2 =
      ∑ i : Fin (n - 1), (dropLastFin x).ofLp i ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp [dropLastFin]
      exact congrArg (· ^ 2) (congrArg x.ofLp (Fin.ext (by simp)))
  have hlast : x.ofLp (Fin.cast (Nat.sub_add_cancel hn) (Fin.last (n - 1))) ^ 2 =
      x.ofLp ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ^ 2 :=
    congrArg (· ^ 2) (congrArg x.ofLp (Fin.ext (by simp)))
  rw [← hsum, ← hlast]

private lemma toLinearIsometryEquiv_stabilizerEmb_liftFin {n : ℕ} (hn : 1 ≤ n)
    (k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ) (w : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ)
      :
    toLinearIsometryEquiv (stabilizerEmb (Nat.sub_le n 1) k) (liftFin w z) =
      liftFin (toLinearIsometryEquiv k w) z := by
  ext i
  rw [toLinearIsometryEquiv_apply_ofLp]
  let e : Fin n ≃ Fin ((n - 1) + 1) := finCongr (Nat.sub_add_cancel hn).symm
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
  by_cases hi : i.val < n - 1
  · have hlast : (stabilizerEmb (Nat.sub_le n 1) k : Matrix (Fin n) (Fin n) ℝ) i
        (e.symm (Fin.last (n - 1))) = 0 := by
      rw [stabilizerEmb_apply_of_le_right _ _ _ (by simp [e])]
      have hne : i ≠ e.symm (Fin.last (n - 1)) := fun h ↦ by
        have := congrArg Fin.val h; simp [e] at this; omega
      simp [hne]
    rw [hlast, zero_mul, add_zero]; dsimp [liftFin]; simp only [hi, ↓reduceDIte]
    rw [toLinearIsometryEquiv_apply_ofLp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show e.symm j.castSucc = Fin.castLE (Nat.sub_le n 1) j from Fin.ext (by simp [e])]
    nth_rw 1 [show i = Fin.castLE (Nat.sub_le n 1) ⟨i.val, hi⟩ from Fin.ext rfl]
    rw [stabilizerEmb_castLE]; congr 1
    change (if h : j.val < n - 1 then w.ofLp ⟨j.val, h⟩ else z) = w.ofLp j
    simp [j.isLt]
  · have hsum0 : ∑ j : Fin (n - 1),
        (stabilizerEmb (Nat.sub_le n 1) k : Matrix (Fin n) (Fin n) ℝ) i (e.symm j.castSucc) *
          (liftFin w z).ofLp (e.symm j.castSucc) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [stabilizerEmb_apply_of_le_left _ _ (by omega)]
        have hne : i ≠ e.symm j.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp [e] at this; omega
        simp [hne]
    rw [hsum0, zero_add, show e.symm (Fin.last (n - 1)) = i from Fin.ext (by simp [e]; omega),
      stabilizerEmb_apply_of_le_left _ _ (by omega), ite_eq_left rfl, one_mul]
    simp [liftFin, hi]

private lemma eq_of_inner_northPole_eq_of_stabilizerEmb_inv {n : ℕ} (hn : 3 ≤ n)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)}
    (hinv : ∀ k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ,
      ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Y (actSphere (stabilizerEmb (Nat.sub_le n 1) k) η) = Y η)
    {u v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (huv : ⟪(u : EuclideanSpace ℝ (Fin n)),
      (@northPole n ⟨by omega⟩ : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      ⟪(v : EuclideanSpace ℝ (Fin n)), (@northPole n ⟨by omega⟩ : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    Y u = Y v := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n - 1) := ⟨by omega⟩
  have hlast : u.1.ofLp ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩ =
      v.1.ofLp ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩ := by
    simpa [coe_northPole, EuclideanSpace.inner_single_right] using huv
  have hnorm_eq : ‖dropLastFin u.1‖ ^ 2 = ‖dropLastFin v.1‖ ^ 2 := by
    have hu := norm_sq_dropLastFin hn1 u.1
    have hv := norm_sq_dropLastFin hn1 v.1
    rw [norm_eq_of_mem_sphere u, one_pow] at hu
    rw [norm_eq_of_mem_sphere v, one_pow, ← hlast] at hv
    linarith
  by_cases hu0 : ‖dropLastFin u.1‖ = 0
  · have hv0 : ‖dropLastFin v.1‖ = 0 := by nlinarith [norm_nonneg (dropLastFin v.1)]
    have heq : u = v := Subtype.ext <| by
      rw [← liftFin_dropLastFin hn1 u.1, ← liftFin_dropLastFin hn1 v.1, norm_eq_zero.mp hu0,
        norm_eq_zero.mp hv0, hlast]
    rw [heq]
  · have hr_pos : 0 < ‖dropLastFin u.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    have hrv : ‖dropLastFin v.1‖ = ‖dropLastFin u.1‖ := by
      nlinarith [norm_nonneg (dropLastFin v.1)]
    set r : ℝ := ‖dropLastFin u.1‖
    let u₀ : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := ⟨r⁻¹ • dropLastFin u.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']⟩
    let v₀ : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := ⟨r⁻¹ • dropLastFin v.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        hrv, inv_mul_cancel₀ hr_pos.ne']⟩
    obtain ⟨k₁, hk₁⟩ := exists_actSphere_northPole_eq (by omega : 2 ≤ n - 1) u₀
    obtain ⟨k₂, hk₂⟩ := exists_actSphere_northPole_eq (by omega : 2 ≤ n - 1) v₀
    let k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ := k₂ * k₁⁻¹
    have hk_uv : toLinearIsometryEquiv k (dropLastFin u.1) = dropLastFin v.1 := by
      have hact : actSphere k u₀ = v₀ := by
        simp [k, actSphere_mul, ← hk₁, actSphere_inv_actSphere, hk₂]
      have hvec := congrArg Subtype.val hact
      rw [coe_actSphere] at hvec
      change toLinearIsometryEquiv k (r⁻¹ • dropLastFin u.1) = r⁻¹ • dropLastFin v.1 at hvec
      rw [map_smul] at hvec
      exact smul_right_injective _ (inv_ne_zero hr_pos.ne') hvec
    have hact_uv : actSphere (stabilizerEmb (Nat.sub_le n 1) k) u = v := Subtype.ext <| by
      rw [coe_actSphere]
      nth_rw 1 [← liftFin_dropLastFin hn1 u.1]
      rw [toLinearIsometryEquiv_stabilizerEmb_liftFin hn1, hk_uv, hlast,
        liftFin_dropLastFin hn1 v.1]
    rw [← hinv k u, hact_uv]

private lemma exists_gegenbauer_poly_sum {lam : ℝ} (hlam : 0 < lam) :
    ∀ (l : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ l →
      ∃ c : ℕ → ℝ, Q = ∑ k ∈ Finset.range (l + 1),
        Polynomial.C (c k) * Polynomial.gegenbauerPoly ℝ lam k
  | 0, Q, hQ => ⟨fun _ ↦ Q.coeff 0, by
      simpa using Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)⟩
  | m + 1, Q, hQ => by
    have hlead : (Polynomial.gegenbauerPoly ℝ lam (m + 1)).coeff (m + 1) ≠ 0 := by
      have hne : Polynomial.gegenbauerPoly ℝ lam (m + 1) ≠ 0 := fun h ↦
        (Polynomial.eval_one_gegenbauerPoly_pos hlam (m + 1)).ne'
          (by simpa using congrArg (Polynomial.eval (1 : ℝ)) h)
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
      rwa [Polynomial.leadingCoeff, Polynomial.natDegree_gegenbauerPoly hlam (m + 1)] at hlc
    set α : ℝ := Q.coeff (m + 1) / (Polynomial.gegenbauerPoly ℝ lam (m + 1)).coeff (m + 1)
    set R : Polynomial ℝ := Q - Polynomial.C α * Polynomial.gegenbauerPoly ℝ lam (m + 1)
    obtain ⟨c, hc⟩ := exists_gegenbauer_poly_sum hlam m R
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases hkm : k = m + 1
        · subst hkm; dsimp only [α]; rw [div_mul_cancel₀ _ hlead, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega)),
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (Polynomial.natDegree_gegenbauerPoly_le ℝ lam (m + 1)) (by omega)),
            mul_zero, sub_zero])
    refine ⟨fun k ↦ if k = m + 1 then α else c k, ?_⟩
    rw [Finset.sum_range_succ]; simp only [ite_true]
    rw [show ∑ k ∈ Finset.range (m + 1), Polynomial.C (if k = m + 1 then α else c k) *
          Polynomial.gegenbauerPoly ℝ lam k = R by
      rw [hc]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [show k ≠ m + 1 by have := Finset.mem_range.mp hk; omega]]
    dsimp only [R]; ring

/-- **`SO(n - 1)`-invariant zonal characterization (`3 ≤ n`)**: every degree-`l` spherical harmonic
invariant under `stabilizerEmb (Nat.sub_le n 1)` equals
`Y (northPole n) * P_l^{(n)}(⟪η, northPole n⟫)`. -/
theorem eq_mul_sphericalGegenbauer_of_stabilizerEmb_inv {n l : ℕ} (hn : 3 ≤ n)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) l)
    (hinv : ∀ k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ,
      ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Y (actSphere (stabilizerEmb (Nat.sub_le n 1) k) η) = Y η) :
    ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Y η = Y (@northPole n ⟨by omega⟩) *
      (Polynomial.sphericalGegenbauerPoly ℝ n l).eval
        ⟪(η : EuclideanSpace ℝ (Fin n)), (@northPole n ⟨by omega⟩ : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
          by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, hpeq⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have h0last : i0 ≠ ilast := fun h ↦ by
    have := congrArg Fin.val h; dsimp [i0, ilast] at this; omega
  classical
  let Q : Polynomial ℝ := ∑ d ∈ p.support,
    if (∀ i : Fin n, i ≠ i0 → i ≠ ilast → d i = 0) ∧ d i0 % 2 = 0 then
      Polynomial.C (p.coeff d) * (1 - Polynomial.X ^ 2) ^ (d i0 / 2) * Polynomial.X ^ (d ilast)
    else 0
  have hQdeg : Q.natDegree ≤ l := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    dsimp only [Function.comp_apply]; split_ifs with h
    · have htot : ∑ i : Fin n, d i = l := by
        have := (mem_harmonicSubmodule_iff.mp hp).1 (mem_support_iff.mp hd)
        rw [Finsupp.weight_eq_sum] at this; simpa using this
      have hsum : d i0 + d ilast ≤ l := by
        rw [← Finset.sum_pair h0last, ← htot]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (p.coeff d) *
        (1 - Polynomial.X ^ 2) ^ (d i0 / 2)) (q := (Polynomial.X ^ (d ilast) : Polynomial ℝ))
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (p.coeff d))
        (q := ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (d i0 / 2)))
      have h3 : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (d i0 / 2)).natDegree ≤ (d i0 / 2) * 2 :=
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
          ((Polynomial.natDegree_sub_le _ _).trans (by simp)))
      rw [Polynomial.natDegree_X_pow] at h1; rw [Polynomial.natDegree_C, zero_add] at h2; omega
    · simp
  have hQeval (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Y η =
    Q.eval ⟪(η : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    set z : ℝ :=
      ⟪(η : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ with hz_def
    set r : ℝ := Real.sqrt (1 - z ^ 2)
    have hz_le : z ^ 2 ≤ 1 := by
      have habs : |z| ≤ 1 := by
        simpa [z, norm_eq_of_mem_sphere η, norm_eq_of_mem_sphere (northPole n)] using
          abs_real_inner_le_norm η.1 (northPole n).1
      nlinarith [sq_abs z, abs_nonneg z]
    have hr2 : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
    have he0_orth : ⟪e0, (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
      rw [coe_northPole, EuclideanSpace.inner_single_left]
      simp [show i0 ≠ ⟨n - 1, by omega⟩ from h0last]
    have hnorm_pm (ε : ℝ) (hε : ε ^ 2 = 1) : ‖(ε * r) • e0 +
      z • (northPole n : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      have hsq : ‖(ε * r) • e0 + z • (northPole n : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          he0_orth, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, show ‖e0‖ = 1 by simp [e0],
          norm_eq_of_mem_sphere (northPole n), mul_one, mul_one, sq_abs, sq_abs, mul_pow,
          hε, one_mul, hr2]; ring
      nlinarith [norm_nonneg ((ε * r) • e0 + z • (northPole n : EuclideanSpace ℝ (Fin n)))]
    let u_pos : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨(1 * r) • e0 + z • (northPole n : EuclideanSpace ℝ (Fin n)),
      mem_sphere_zero_iff_norm.mpr (hnorm_pm 1 (by norm_num))⟩
    let u_neg : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨(-1 * r) • e0 + z • (northPole n : EuclideanSpace ℝ (Fin n)),
      mem_sphere_zero_iff_norm.mpr (hnorm_pm (-1) (by norm_num))⟩
    have hinner_pm (ε : ℝ) :
        ⟪(ε * r) • e0 + z • (northPole n : EuclideanSpace ℝ (Fin n)),
          (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ = z := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, he0_orth, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere (northPole n)]
      ring
    have hY_pos : Y η = eval u_pos.1.ofLp p := by
      rw [eq_of_inner_northPole_eq_of_stabilizerEmb_inv hn hinv (u := η) (v := u_pos)
        (hz_def.symm.trans (hinner_pm 1).symm), ← hpeq, sphereEval_apply]
    have hY_neg : Y η = eval u_neg.1.ofLp p := by
      rw [eq_of_inner_northPole_eq_of_stabilizerEmb_inv hn hinv (u := η) (v := u_neg)
        (hz_def.symm.trans (hinner_pm (-1)).symm), ← hpeq, sphereEval_apply]
    rw [show Y η = (eval u_pos.1.ofLp p + eval u_neg.1.ofLp p) / 2 by linarith,
      eval_eq', eval_eq', ← Finset.sum_add_distrib, Finset.sum_div, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hprod (s : ℝ) (v : EuclideanSpace ℝ (Fin n)) (hv : v = s • e0 +
      z • (northPole n : EuclideanSpace ℝ (Fin n))) :
        ∏ i : Fin n, v.ofLp i ^ d i =
          if ∀ i : Fin n, i ≠ i0 → i ≠ ilast → d i = 0 then s ^ d i0 * z ^ d ilast else 0 := by
      have hcoord (i : Fin n) :
          v.ofLp i = (if i = i0 then s else 0) + (if i = ilast then z else 0) := by
        rw [hv]; simp [e0, coe_northPole_apply, ilast, Fin.ext_iff]
      split_ifs with hall
      · have hsub : (Finset.univ : Finset (Fin n)) = {i0, ilast} ∪ (Finset.univ \ {i0, ilast}) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
          exact em _
        rw [hsub, Finset.prod_union disjoint_sdiff_self_right, Finset.prod_pair h0last,
          Finset.prod_eq_one fun i hi ↦ ?_, mul_one]
        · rw [hcoord i0, hcoord ilast]; simp [h0last, h0last.symm]
        · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hi; rw [hall i hi.1 hi.2, pow_zero]
      · push Not at hall; obtain ⟨k, hk0, hklast, hdk⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ k)
          (by rw [hcoord k]; simp [hk0, hklast, zero_pow hdk])
    rw [hprod r u_pos.1 (by simp [u_pos]), hprod (-r) u_neg.1 (by simp [u_neg])]
    split_ifs with h1 h2
    · rcases Nat.even_or_odd (d i0) with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [show d i0 / 2 = m by omega]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, ← hr2]
        rw [show (-r) ^ d i0 = r ^ d i0 by rw [hm, ← two_mul, pow_mul, neg_sq, ← pow_mul],
          show r ^ d i0 = (r ^ 2) ^ m by rw [hm, ← two_mul, pow_mul]]; ring
      · exact absurd h2.2 (by omega)
    · rcases Nat.even_or_odd (d i0) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact absurd ⟨h1, by omega⟩ h2
      · rw [Polynomial.eval_zero, show (-r) ^ d i0 = -(r ^ d i0) by
          rw [hm, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring]; ring
    · tauto
    · simp
  have hlam : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨c, hQsum⟩ := exists_gegenbauer_poly_sum hlam l Q hQdeg
  let f (k : ℕ) : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
    (((2 * (k : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2))⁻¹) •
      (zonalHarmonic k (northPole n) : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ))
  have hf_mem (k : ℕ) : f k ∈ sphericalHarmonicSubmodule (Fin n) k :=
    Submodule.smul_mem _ _ (zonalHarmonic k (northPole n)).2
  have hf_eval (k : ℕ) (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      f k η = (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval
        ⟪(η : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    have hcoeff : (2 * (k : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2) ≠ 0 :=
      (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)).ne'
    simp only [f, ContinuousMap.smul_apply, smul_eq_mul, zonalHarmonic_fin_apply hn k
      (northPole n) η]
    rw [real_inner_comm (northPole n).1 η.1, ← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul]
  let diff : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) := Y - c l • f l
  have hdiff_mem : diff ∈ sphericalHarmonicSubmodule (Fin n) l :=
    Submodule.sub_mem _ hY (Submodule.smul_mem _ (c l) (hf_mem l))
  have hdiff_eq : diff = ∑ k ∈ Finset.range l, c k • f k := by
    ext η
    simp only [diff, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
      smul_eq_mul, hQeval η, hf_eval]
    rw [hQsum, Finset.sum_range_succ, ← Polynomial.coe_evalRingHom, map_add, map_sum]; simp
  let toLpMap := ContinuousMap.toLp (E := ℝ) 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ℝ
  have hinner_zero : ⟪toLpMap diff, toLpMap diff⟫_ℝ = 0 := by
    rw [show ⟪toLpMap diff, toLpMap diff⟫_ℝ =
        ⟪toLpMap diff, toLpMap (∑ k ∈ Finset.range l, c k • f k)⟫_ℝ by rw [hdiff_eq],
      map_sum, inner_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [toLpMap.map_smul, inner_smul_right]
    have h0 : ⟪toLpMap diff, toLpMap (f k)⟫_ℝ = 0 :=
      orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin n)
        (show l ≠ k by have := Finset.mem_range.mp hk; omega)
        ⟨toLpMap diff, mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨diff, hdiff_mem, rfl⟩⟩
        ⟨toLpMap (f k), mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨f k, hf_mem k, rfl⟩⟩
    rw [h0, mul_zero]
  have hYeq : Y = c l • f l :=
    sub_eq_zero.mp (ContinuousMap.toLp_injective _ (inner_self_eq_zero.mp hinner_zero))
  have hnp_eval : Y (northPole n) = c l *
      (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1 := by
    have h :=
      congrArg (fun g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) ↦ g (northPole n)) hYeq
    rwa [ContinuousMap.smul_apply, smul_eq_mul, hf_eval, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (northPole n), one_pow] at h
  intro η
  have hY_eta : Y η = c l * (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval
      ⟪(η : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    rw [hYeq, ContinuousMap.smul_apply, smul_eq_mul, hf_eval]
  rw [hY_eta, hnp_eval, Polynomial.sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn l,
    Polynomial.eval_mul, Polynomial.eval_C, mul_assoc,
    ← mul_assoc ((Polynomial.gegenbauerPoly _ _ l).eval 1) _ _,
    mul_inv_cancel₀ (Polynomial.eval_one_gegenbauerPoly_pos hlam l).ne', one_mul]

/-! ### Section 3: `SO(n)` spherical convolution and the Driscoll--Healy theorem (`3 ≤ n`) -/

/-- Spherical convolution on `𝕊 n` over `SO(n)`:
`(f * h)(ξ) = ∫_{SO(n)} f(R · northPole n) h(R⁻¹ · ξ) dμ_n(R)`. -/
def sphericalConv (n : ℕ) [NeZero n] (f h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
  ℂ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℂ :=
  ∫ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, f (actSphere R (northPole n)) *
    h (actSphere R⁻¹ ξ) ∂haarProbMeasure n

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphericalConv`. -/
theorem sphericalConv_def (n : ℕ) [NeZero n] (f h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
  ℂ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphericalConv n f h ξ =
      ∫ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, f (actSphere R (northPole n)) *
        h (actSphere R⁻¹ ξ) ∂haarProbMeasure n := by rfl

/-- Integrability of the `SO(n)` spherical convolution integrand for every `ξ : 𝕊 n` whenever
`f, h ∈ L^2(uniformSphereMeasure)` (`2 ≤ n`). -/
theorem integrable_sphericalConv_integrand {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {f h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℂ} (hf : MemLp f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hh : MemLp h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
      (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Integrable (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ f (actSphere R (northPole n)) *
      h (actSphere R⁻¹ ξ))
      (haarProbMeasure n) :=
  (hf.comp_measurePreserving (measurePreserving_actSphere_northPole hn)).integrable_mul
    (hh.comp_measurePreserving (measurePreserving_actSphere_inv_apply hn ξ))

/-- Pointwise bound `‖sphericalConv n f h ξ‖ ≤ ‖f‖_{L^2(ν)} * ‖h‖_{L^2(ν)}` (`2 ≤ n`). -/
theorem norm_sphericalConv_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {f h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℂ} (hf : MemLp f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hh : MemLp h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
      (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖sphericalConv n f h ξ‖ ≤
      (eLpNorm f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal *
        (eLpNorm h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal := by
  have hf_comp := hf.comp_measurePreserving (measurePreserving_actSphere_northPole hn)
  have hh_comp := hh.comp_measurePreserving (measurePreserving_actSphere_inv_apply hn ξ)
  let fn_norm : Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ := fun R ↦
    ‖f (actSphere R (northPole n))‖
  let hn_norm : Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ := fun R ↦ ‖h (actSphere R⁻¹ ξ)‖
  have hfn_lp : MemLp fn_norm 2 (haarProbMeasure n) := hf_comp.norm
  have hhn_lp : MemLp hn_norm 2 (haarProbMeasure n) := hh_comp.norm
  let F : Lp ℝ 2 (haarProbMeasure n) := hfn_lp.toLp fn_norm
  let H : Lp ℝ 2 (haarProbMeasure n) := hhn_lp.toLp hn_norm
  have hint_norm : ∫ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, fn_norm R *
    hn_norm R ∂haarProbMeasure n = ⟪F, H⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hfn_lp, MemLp.coeFn_toLp hhn_lp] with R h1 h2
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, h1, h2, mul_comm]
  have hF_norm : ‖F‖ = (eLpNorm f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hfn_lp)]
    congr 1
    exact (eLpNorm_norm (f ∘ fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      actSphere R (northPole n))
      hf_comp.aestronglyMeasurable).trans
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
        (measurePreserving_actSphere_northPole hn))
  have hH_norm : ‖H‖ = (eLpNorm h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hhn_lp)]
    congr 1
    exact (eLpNorm_norm (h ∘ fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      actSphere R⁻¹ ξ) hh_comp.aestronglyMeasurable).trans
      (eLpNorm_comp_measurePreserving hh.aestronglyMeasurable
        (measurePreserving_actSphere_inv_apply hn ξ))
  calc ‖sphericalConv n f h ξ‖
      ≤ ∫ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, ‖f (actSphere R (northPole n)) *
        h (actSphere R⁻¹ ξ)‖ ∂haarProbMeasure n :=
        norm_integral_le_integral_norm _
    _ = ⟪F, H⟫_ℝ := by simp_rw [norm_mul]; exact hint_norm
    _ ≤ ‖F‖ * ‖H‖ := real_inner_le_norm F H
    _ = _ := by rw [hF_norm, hH_norm]

private lemma integrable_sphericalConv_prod {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {f h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℂ} (hf : MemLp f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hh : MemLp h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    Integrable
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        f (actSphere p.2 (northPole n)) * h (actSphere p.2⁻¹ p.1))
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod (haarProbMeasure n)) := by
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Matrix.specialOrthogonalGroup (Fin n) ℝ →
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Matrix.specialOrthogonalGroup (Fin n) ℝ := fun p ↦
    (actSphere p.2⁻¹ p.1, p.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_actSphere.comp ((continuous_inv.comp continuous_snd).prodMk continuous_fst)).prodMk
      continuous_snd
  have hΦ_mp : MeasurePreserving Φ
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod (haarProbMeasure n))
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod (haarProbMeasure n)) := by
    refine ⟨hΦ_cont.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hΦ_cont.measurable hs, Measure.prod_apply_symm (hΦ_cont.measurable hs),
      Measure.prod_apply_symm hs]
    refine lintegral_congr fun R ↦ ?_
    have hpre : (fun ξ ↦ (ξ, R)) ⁻¹' (Φ ⁻¹' s) = (actSphere R⁻¹) ⁻¹' ((fun ξ ↦ (ξ, R)) ⁻¹' s) :=
      rfl
    rw [hpre, (measurePreserving_actSphere R⁻¹).measure_preimage
      ((measurable_prodMk_right (y := R) hs).nullMeasurableSet)]
  exact ((hf.comp_measurePreserving
      (measurePreserving_actSphere_northPole hn)).comp_measurePreserving
    MeasureTheory.measurePreserving_snd).integrable_mul
    ((hh.comp_measurePreserving MeasureTheory.measurePreserving_fst).comp_measurePreserving hΦ_mp)

/-- `MemLp (sphericalConv n f h) 2 (uniformSphereMeasure _)` whenever `f, h ∈ L^2` (`2 ≤ n`). -/
theorem memLp_sphericalConv {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {f h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℂ} (hf : MemLp f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hh : MemLp h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (sphericalConv n f h) 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  MemLp.of_bound (integrable_sphericalConv_prod hn hf hh).integral_prod_left.aestronglyMeasurable
    ((eLpNorm f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal *
      (eLpNorm h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal)
    (ae_of_all _ fun ξ ↦ norm_sphericalConv_le hn hf hh ξ)

private lemma memLp_of_smul_measure {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞) {f : α → E} {p : ℝ≥0∞}
    (hf : MemLp f p (c • μ)) : MemLp f p μ := by
  have h1 : MemLp f p (c⁻¹ • (c • μ)) := hf.smul_measure (ENNReal.inv_ne_top.mpr hc0)
  rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hc_top, one_smul] at h1

/-- `MemLp (sphericalConv n f h) 2 (volume.toSphere)` whenever `f, h ∈ L^2(volume.toSphere)`
(`2 ≤ n`). -/
theorem memLp_sphericalConv_toSphere {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {f h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℂ} (hf : MemLp f 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))
      (hh : MemLp h 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    MemLp (sphericalConv n f h) 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))
      := by
  have hpos := (ENNReal.ofReal_pos.mpr (sphereSurfaceArea_pos (by omega : 1 ≤ n))).ne'
  rw [toSphere_eq_smul_uniformSphereMeasure (by omega)] at hf hh ⊢
  exact (memLp_sphericalConv hn (memLp_of_smul_measure hpos ENNReal.ofReal_ne_top hf)
    (memLp_of_smul_measure hpos ENNReal.ofReal_ne_top hh)).smul_measure ENNReal.ofReal_ne_top

private lemma continuous_integral_prob_of_continuous {X α : Type*}
    [TopologicalSpace X] [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (F : X → α → ℝ) (hF : Continuous fun p : X × α ↦ F p.1 p.2) :
    Continuous fun x : X ↦ ∫ y : α, F x y ∂μ := by
  rw [continuous_iff_continuousAt]
  intro x0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hopen : ∀ y : α, ∃ U ∈ nhds x0, ∃ V ∈ nhds y,
      ∀ x ∈ U, ∀ y' ∈ V, |F x y' - F x0 y'| < ε / 2 := fun y ↦ by
    have hball : {p : X × α | dist (F p.1 p.2) (F x0 y) < ε / 4} ∈ nhds (x0, y) :=
      Metric.tendsto_nhds.mp hF.continuousAt (ε / 4) (by linarith)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hball
    rcases hball with ⟨U, hU, V, hV, hUV⟩
    refine ⟨U, hU, V, hV, fun x hx y' hy' ↦ ?_⟩
    have h1 : |F x y' - F x0 y| < ε / 4 := by
      simpa [Real.dist_eq] using hUV (Set.mk_mem_prod hx hy')
    have h2 : |F x0 y' - F x0 y| < ε / 4 := by
      simpa [Real.dist_eq] using hUV (Set.mk_mem_prod (mem_of_mem_nhds hU) hy')
    have htri : |F x y' - F x0 y'| ≤ |F x y' - F x0 y| + |F x0 y' - F x0 y| := by
      simpa [abs_sub_comm (F x0 y')] using abs_sub_le (F x y') (F x0 y) (F x0 y')
    linarith
  choose U hU V hV hbound using hopen
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ interior (V y))
    (fun _ ↦ isOpen_interior) fun y _ ↦
      Set.mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hV y)⟩
  filter_upwards [(Filter.biInter_finset_mem t).mpr fun y _ ↦ hU y] with x hx
  rw [Real.dist_eq]
  have hint (z : X) : Integrable (F z) μ :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← integral_sub (hint x) (hint x0)]
  have hpt (y' : α) : |F x y' - F x0 y'| ≤ ε / 2 := by
    obtain ⟨y, hy_t, hy'⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y'))
    exact (hbound y x (Set.mem_iInter₂.mp hx y hy_t) y' (interior_subset hy')).le
  calc |∫ y', F x y' - F x0 y' ∂μ|
      ≤ ∫ y', |F x y' - F x0 y'| ∂μ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y' ↦ F x y' - F x0 y')
    _ ≤ ∫ _ : α, (ε / 2) ∂μ :=
        integral_mono_ae ((hint x).sub (hint x0)).norm (integrable_const (ε / 2 : ℝ))
          (ae_of_all _ hpt)
    _ = ε / 2 := by rw [integral_const (ε / 2 : ℝ), probReal_univ, one_smul]
    _ < ε := by linarith

/-- **Driscoll--Healy Spherical Convolution Theorem (`3 ≤ n`, uniform probability measure)**:
for `f, h ∈ L^2(uniformSphereMeasure)` and any `Y ∈ sphericalHarmonicSubmodule (Fin n) l`,
`∫ ξ, sphericalConv n f h ξ * star (Y ξ : ℂ) dν =
  (Real.sqrt (dim H_l(ℝ^n)))⁻¹ * (∫ ξ, f ξ * star (Y ξ : ℂ) dν) *
    (∫ η, h η * star (zonalBasisHarmonic n l η) dν)`. -/
theorem integral_sphericalConv_mul_star_harmonic {n l : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℂ} (hf : MemLp f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hh : MemLp h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) l) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphericalConv n f h ξ *
      star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)) : ℂ)⁻¹ *
        (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ξ *
          star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) *
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η *
          star (zonalBasisHarmonic n l η) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  let ν := uniformSphereMeasure (EuclideanSpace ℝ (Fin n)); let μ := haarProbMeasure n
  have hY_star (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : star (Y ξ : ℂ) = (Y ξ : ℂ) := by simp
  obtain ⟨MY, hMY⟩ := isCompact_univ.exists_bound_of_continuousOn Y.continuous.continuousOn
  have hMY_le (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖Y u‖ ≤ max MY 0 :=
    (hMY u (mem_univ u)).trans (le_max_left _ _)
  have hint_prod1 : Integrable
    (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      (f (actSphere p.2 (northPole n)) * h (actSphere p.2⁻¹ p.1)) * star (Y p.1 : ℂ))
      (ν.prod μ) := by
    refine ((integrable_sphericalConv_prod (by omega) hf hh).norm.const_mul (max MY 0)).mono'
      (((integrable_sphericalConv_prod (by omega) hf hh).aestronglyMeasurable).mul
        ((Complex.continuous_ofReal.comp Y.continuous).star.comp
          continuous_fst).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, norm_star, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMY_le p.1) (norm_nonneg _)
  have hstep1 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphericalConv n f h ξ *
    star (Y ξ : ℂ) ∂ν =
      ∫ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, f (actSphere R (northPole n)) *
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η * (Y (actSphere R η) : ℂ) ∂ν) ∂μ := by
    simp_rw [show ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphericalConv n f h ξ *
      star (Y ξ : ℂ) =
        ∫ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          (f (actSphere R (northPole n)) * h (actSphere R⁻¹ ξ)) *
          star (Y ξ : ℂ) ∂μ from fun _ ↦ (integral_mul_const _ _).symm]
    rw [integral_integral_swap hint_prod1]
    refine integral_congr_ae (ae_of_all _ fun R ↦ ?_)
    dsimp only
    let eR : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      { toFun := actSphere R, invFun := actSphere R⁻¹
        left_inv := actSphere_inv_actSphere R, right_inv := actSphere_actSphere_inv R
        measurable_toFun := (continuous_actSphere_right R).measurable
        measurable_invFun := (continuous_actSphere_right R⁻¹).measurable }
    have hmpR : MeasurePreserving eR ν ν := measurePreserving_actSphere R
    have hcomp := hmpR.integral_comp'
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (f (actSphere R (northPole n)) * h (actSphere R⁻¹ ξ)) * star (Y ξ : ℂ))
    dsimp only [eR] at hcomp
    rw [← hcomp, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun η ↦ by simp [hY_star, mul_assoc])
  have hint_prod2 : Integrable
    (fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (actSphere p.1 (northPole n)) * (h p.2 * (Y (actSphere p.1 p.2) : ℂ))) (μ.prod ν) := by
    have hfh : Integrable
      (fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (actSphere p.1 (northPole n)) * h p.2)
        (μ.prod ν) :=
      ((hf.comp_measurePreserving (measurePreserving_actSphere_northPole (by omega)))
        |>.comp_measurePreserving MeasureTheory.measurePreserving_fst).integrable_mul
        (hh.comp_measurePreserving MeasureTheory.measurePreserving_snd)
    have hYc : Continuous fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × sphere
      (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (Y (actSphere p.1 p.2) : ℂ) :=
      Complex.continuous_ofReal.comp (Y.continuous.comp continuous_actSphere)
    refine (hfh.norm.const_mul (max MY 0)).mono'
      ((hfh.aestronglyMeasurable.mul hYc.aestronglyMeasurable).congr
        (ae_of_all _ fun p ↦ by dsimp only [Pi.mul_apply]; ring))
      (ae_of_all _ fun p ↦ ?_)
    rw [show f (actSphere p.1 (northPole n)) * (h p.2 * (Y (actSphere p.1 p.2) : ℂ)) =
        (Y (actSphere p.1 p.2) : ℂ) * (f (actSphere p.1 (northPole n)) * h p.2) by ring,
      norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hMY_le (actSphere p.1 p.2)) (norm_nonneg _)
  have hstep2 : ∫ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, f (actSphere R (northPole n)) *
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η * (Y (actSphere R η) : ℂ) ∂ν) ∂μ =
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η *
        (∫ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, f (actSphere R (northPole n)) *
        (Y (actSphere R η) : ℂ) ∂μ) ∂ν := by
    simp_rw [show ∀ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, f (actSphere R (northPole n)) *
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η * (Y (actSphere R η) : ℂ) ∂ν) =
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (actSphere R (northPole n)) *
          (h η * (Y (actSphere R η) : ℂ)) ∂ν
      from fun _ ↦ (integral_const_mul _ _).symm]
    rw [integral_integral_swap hint_prod2]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hinner_SO (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      ∫ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, f (actSphere R (northPole n)) *
        (Y (actSphere R η) : ℂ) ∂μ =
        (((Polynomial.sphericalGegenbauerPoly ℝ n l).eval
          ⟪(η : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : ℂ) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ζ * star (Y ζ : ℂ) ∂ν := by
    have hf_int_SO : Integrable (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      f (actSphere R (northPole n))) μ :=
      (hf.comp_measurePreserving (measurePreserving_actSphere_northPole (by omega))).integrable
        one_le_two
    have hR_int : Integrable (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        f (actSphere R (northPole n)) * (Y (actSphere R η) : ℂ)) μ := by
      refine (hf_int_SO.norm.const_mul (max MY 0)).mono'
        (hf_int_SO.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
          (Y.continuous.comp (continuous_actSphere_left η))).aestronglyMeasurable)
        (ae_of_all _ fun R ↦ ?_)
      rw [mul_comm, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hMY_le (actSphere R η)) (norm_nonneg _)
    rw [integral_haarProbMeasure_eq_sphere_stabilizer (by omega : 2 ≤ n) hR_int]
    have hfiber (ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        ∫ k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ,
          f (actSphere (sphereSection n (by omega) ζ *
            stabilizerEmb (Nat.sub_le n 1) k) (northPole n)) *
            (Y (actSphere (sphereSection n (by omega) ζ *
              stabilizerEmb (Nat.sub_le n 1) k) η) : ℂ)
            ∂haarProbMeasure (n - 1) =
          (f ζ * star (Y ζ : ℂ)) * (((Polynomial.sphericalGegenbauerPoly ℝ n l).eval
            ⟪(η : EuclideanSpace ℝ (Fin n)),
              (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : ℂ) := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      let gζ := sphereSection n (by omega) ζ
      have hact_np (k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ) :
          actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k) (northPole n) = ζ := by
        rw [actSphere_mul,
          stabilizerEmb_actSphere_northPole (Nat.sub_lt (NeZero.pos n) zero_lt_one),
          actSphere_sphereSection_northPole]
      have hlhs_eq : (fun k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ ↦
        f (actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k)
          (northPole n)) *
          (Y (actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k) η) : ℂ)) =
          fun k ↦ f ζ * (Y (actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k) η) : ℂ) :=
        funext fun k ↦ by rw [hact_np k]
      rw [integral_congr_ae (ae_of_all _ (congrFun hlhs_eq)), integral_const_mul]
      let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin n) l)
      let Yb (j) : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
        (sphericalHarmonicEquivLp l).symm (b j)
      have hact_mem (k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ) :
          Y.comp ⟨actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k),
            continuous_actSphere_right _⟩ ∈ sphericalHarmonicSubmodule (Fin n) l := by
        rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, hpeq⟩
        let M : Matrix (Fin n) (Fin n) ℝ := (gζ * stabilizerEmb (Nat.sub_le n 1) k).1
        have hMM : M * Mᵀ = 1 :=
          (Matrix.mem_orthogonalGroup_iff _ _).1 (gζ * stabilizerEmb (Nat.sub_le n 1) k).2.1
        refine mem_sphericalHarmonicSubmodule_iff.mpr
          ⟨linearSubst M p, linearSubst_mem_harmonicSubmodule hMM hp, ?_⟩
        ext u; simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ← hpeq, sphereEval_apply]
        rw [eval_linearSubst]
        have hvec : (M *ᵥ fun i ↦ u.1.ofLp i) =
            fun i ↦ (actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k) u).1.ofLp i := by
          ext i; rw [coe_actSphere, toLinearIsometryEquiv_apply_ofLp, Matrix.mulVec, dotProduct]
        exact congrArg (eval · p) hvec
      let c_j (j) (k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ) : ℝ :=
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Y (actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k) θ) * Yb j θ ∂ν
      have hc_cont (j) : Continuous (c_j j) := by
        let H_fn : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ →
          sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun k θ ↦
          Y (actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k) θ) * Yb j θ
        have hjoint : Continuous fun q : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ × sphere
          (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ H_fn q.1 q.2 :=
          (Y.continuous.comp (continuous_actSphere.comp
            ((continuous_const.mul ((continuous_stabilizerEmb (Nat.sub_le n 1)).comp
              continuous_fst)).prodMk continuous_snd))).mul ((Yb j).continuous.comp continuous_snd)
        exact continuous_integral_prob_of_continuous ν H_fn hjoint
      let φ : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ →
        sphericalHarmonicSubmodule (Fin n) l := fun k ↦
        ∑ j, c_j j k • (sphericalHarmonicEquivLp l).symm (b j)
      have hφ_eq (k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ) :
        (φ k : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) =
          Y.comp ⟨actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k),
            continuous_actSphere_right _⟩ := by
        let Yk : sphericalHarmonicSubmodule (Fin n) l :=
          ⟨Y.comp ⟨actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k),
            continuous_actSphere_right _⟩, hact_mem k⟩
        have hrepr := congrArg (sphericalHarmonicEquivLp l).symm
          (b.sum_repr' (sphericalHarmonicEquivLp l Yk))
        rw [LinearEquiv.symm_apply_apply, map_sum] at hrepr
        have hcoeff (j) : ⟪b j, sphericalHarmonicEquivLp l Yk⟫_ℝ = c_j j k := by
          rw [← (sphericalHarmonicEquivLp l).apply_symm_apply (b j),
            inner_sphericalHarmonicEquivLp_eq_integral]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
        simp_rw [map_smul, hcoeff] at hrepr
        exact congrArg Subtype.val hrepr
      let W_sub : sphericalHarmonicSubmodule (Fin n) l :=
        ∑ j, (∫ k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ, c_j j k
          ∂haarProbMeasure (n - 1)) • (sphericalHarmonicEquivLp l).symm (b j)
      have hW_eval (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : W_sub.1 u =
          ∫ k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ,
            Y (actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k) u)
            ∂haarProbMeasure (n - 1) := by
        have hc_int (j) : Integrable (c_j j) (haarProbMeasure (n - 1)) :=
          (hc_cont j).integrable_of_hasCompactSupport (.of_compactSpace _)
        have heval_sum : W_sub.1 u =
            ∑ j, ∫ k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ,
              c_j j k * Yb j u ∂haarProbMeasure (n - 1) := by
          simp only [W_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
            ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (∫ k, c_j j k ∂haarProbMeasure (n - 1)) * Yb j u = _
          exact (integral_mul_const _ _).symm
        rw [heval_sum, ← integral_finsetSum _ fun j _ ↦ (hc_int j).mul_const (Yb j u)]
        refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
        have hφu : (φ k : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) u =
            Y (actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k) u) := by
          rw [hφ_eq]; rfl
        simp only [φ, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] at hφu
        exact hφu
      have hW_inv : ∀ k₀ : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ,
        ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          W_sub.1 (actSphere (stabilizerEmb (Nat.sub_le n 1) k₀) u) = W_sub.1 u := fun k₀ u ↦ by
        rw [hW_eval, hW_eval]; simp_rw [← actSphere_mul, mul_assoc, ← map_mul]
        exact integral_mul_right_eq_self
          (fun k ↦ Y (actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k) u)) k₀
      have hW_zonal := eq_mul_sphericalGegenbauer_of_stabilizerEmb_inv hn W_sub.2 hW_inv η
      have hW_np : W_sub.1 (northPole n) = Y ζ := by
        rw [hW_eval]
        have hc : (fun k : Matrix.specialOrthogonalGroup (Fin (n - 1)) ℝ ↦
            Y (actSphere (gζ * stabilizerEmb (Nat.sub_le n 1) k) (northPole n))) =
            fun _ ↦ Y ζ := funext fun k ↦ by rw [hact_np k]
        rw [hc, integral_const, probReal_univ, one_smul]
      rw [hW_np] at hW_zonal
      rw [integral_complex_ofReal, ← hW_eval η, hW_zonal, Complex.ofReal_mul, hY_star]; ring
    simp_rw [hfiber]
    rw [integral_mul_const, mul_comm]
  rw [hstep1, hstep2]
  simp_rw [hinner_SO, ← mul_assoc, integral_mul_const]
  have hzonal (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      (((Polynomial.sphericalGegenbauerPoly ℝ n l).eval
        ⟪(η : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : ℂ) =
      (Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)) : ℂ)⁻¹ *
        star (zonalBasisHarmonic n l η) := by
    have hd : (0 : ℝ) < Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) :=
      Nat.cast_pos.mpr (finrank_harmonicSubmodule_pos_of_two_le (by omega) l)
    have hsq : (Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
    rw [zonalBasisHarmonic_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
      ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
  have heq : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η *
    (((Polynomial.sphericalGegenbauerPoly ℝ n l).eval
        ⟪(η : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : ℂ) ∂ν =
      (Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)) : ℂ)⁻¹ *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η * star (zonalBasisHarmonic n l η) ∂ν :=
          by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun η ↦ by dsimp only; rw [hzonal]; ring)
  rw [heq]; ring

/-- **Driscoll--Healy Spherical Convolution Theorem (`volume.toSphere` normalization, `3 ≤ n`)**:
for `f, h ∈ L^2(volume.toSphere)` and `Y ∈ sphericalHarmonicSubmodule (Fin n) l`,
`∫ ξ, sphericalConv n f h ξ * star (Y ξ : ℂ) dσ =
  (Real.sqrt (sphereSurfaceArea n * dim H_l(ℝ^n)))⁻¹ * (∫ ξ, f ξ * star (Y ξ : ℂ) dσ) *
    (∫ η, h η * star (zonalBasisHarmonicToSphere n l η) dσ)`. -/
theorem integral_sphericalConv_mul_star_harmonic_toSphere {n l : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℂ} (hf : MemLp f 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))
      (hh : MemLp h 2 (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))))
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) l) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphericalConv n f h ξ *
      star (Y ξ : ℂ) ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      (Real.sqrt (sphereSurfaceArea n *
          Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)) : ℂ)⁻¹ *
        (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ξ *
          star (Y ξ : ℂ) ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) *
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η *
          star (zonalBasisHarmonicToSphere n l η)
          ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))))) := by
  have hpos := (ENNReal.ofReal_pos.mpr (sphereSurfaceArea_pos (by omega : 1 ≤ n))).ne'
  have hf_unif : MemLp f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
    rw [toSphere_eq_smul_uniformSphereMeasure (by omega)] at hf
    exact memLp_of_smul_measure hpos ENNReal.ofReal_ne_top hf
  have hh_unif : MemLp h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
    rw [toSphere_eq_smul_uniformSphereMeasure (by omega)] at hh
    exact memLp_of_smul_measure hpos ENNReal.ofReal_ne_top hh
  have hconv (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ) :
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g ξ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        (sphereSurfaceArea n : ℂ) * ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g ξ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rw [toSphere_eq_smul_uniformSphereMeasure (by omega), integral_smul_measure,
      ENNReal.toReal_ofReal (sphereSurfaceArea_pos (by omega)).le, Complex.real_smul]
  rw [hconv, hconv (fun ξ ↦ f ξ * star (Y ξ : ℂ)),
    hconv (fun η ↦ h η * star (zonalBasisHarmonicToSphere n l η)),
    integral_sphericalConv_mul_star_harmonic hn hf_unif hh_unif hY]
  have heq_eta :
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η *
        star (zonalBasisHarmonicToSphere n l η) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
        ((Real.sqrt (sphereSurfaceArea n) : ℂ)⁻¹) *
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η *
            star (zonalBasisHarmonic n l η) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    have hstar_toSph (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        star (zonalBasisHarmonicToSphere n l η) =
          star (zonalBasisHarmonic n l η) * ((Real.sqrt (sphereSurfaceArea n) : ℂ)⁻¹) := by
      rw [zonalBasisHarmonicToSphere_apply, star_mul', Complex.star_def, map_inv₀,
        Complex.conj_ofReal, mul_comm]
    simp_rw [hstar_toSph, ← mul_assoc, integral_mul_const, mul_comm]
  rw [heq_eta, Real.sqrt_mul (sphereSurfaceArea_pos (by omega)).le, Complex.ofReal_mul, mul_inv]
  have hsqA : (Real.sqrt (sphereSurfaceArea n) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (sphereSurfaceArea_pos (n := n) (by omega))).ne'
  have hsqA_sq : (sphereSurfaceArea n : ℂ) =
      (Real.sqrt (sphereSurfaceArea n) : ℂ) * (Real.sqrt (sphereSurfaceArea n) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sphereSurfaceArea_pos (by omega)).le]
  set S : ℂ := (Real.sqrt (sphereSurfaceArea n) : ℂ)
  set D : ℂ := (Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)) : ℂ)⁻¹
  set I₁ : ℂ := ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ξ *
    star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  set I₂ : ℂ := ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h η *
    star (zonalBasisHarmonic n l η) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  rw [hsqA_sq]
  have hSinv : S * S⁻¹ = 1 := mul_inv_cancel₀ hsqA
  have halg (a b c d : ℂ) (ha : a * b = 1) :
      (a * a) * (d * c * I₂) = (b * d) * ((a * a) * c) * ((a * a) * (b * I₂)) := by
    linear_combination (-a * a * d * c * I₂ * (1 + a * b)) * ha
  exact halg S S⁻¹ I₁ D hSinv

/-- **Zonal convolution equivalence (`2 ≤ n`)**: if `h η = K ⟪η, northPole n⟫` for a continuous
profile `K : ℝ → ℂ` and `f ∈ L^1(uniformSphereMeasure)`, then
`sphericalConv n f h ξ = ∫ η, f η * K ⟪ξ, η⟫ ∂uniformSphereMeasure _`. -/
theorem sphericalConv_zonal_right {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ℂ} (hf : MemLp f 1 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {K : ℝ → ℂ} (hK : Continuous K) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphericalConv n f (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K ⟪(η : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ) ξ =
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f η *
        K ⟪(ξ : EuclideanSpace ℝ (Fin n)),
        (η : EuclideanSpace ℝ (Fin n))⟫_ℝ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [sphericalConv_def]
  have hinner (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
      ⟪(actSphere R⁻¹ ξ : EuclideanSpace ℝ (Fin n)), (northPole n : EuclideanSpace ℝ (Fin n))⟫_ℝ =
        ⟪(ξ : EuclideanSpace ℝ (Fin n)),
          (actSphere R (northPole n) : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    have h := inner_actSphere R (actSphere R⁻¹ ξ) (northPole n)
    rw [actSphere_actSphere_inv] at h; exact h.symm
  simp_rw [hinner]
  have hmp := measurePreserving_actSphere_northPole hn
  have hg_meas : AEStronglyMeasurable
      (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f η *
        K ⟪(ξ : EuclideanSpace ℝ (Fin n)),
        (η : EuclideanSpace ℝ (Fin n))⟫_ℝ) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    (memLp_one_iff_integrable.mp hf).aestronglyMeasurable.mul
      (hK.comp (by fun_prop)).aestronglyMeasurable
  rw [← hmp.map_eq] at hg_meas ⊢
  rw [integral_map (continuous_actSphere_left (northPole n)).measurable.aemeasurable hg_meas]

/-! ### Section 4: Concrete witnesses (`n = 3, l = 0, 1`) and sharpness (`n = 4, l = 1`) -/

private lemma memLp_of_continuous_sphere {n : ℕ} {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
  ℂ} (hg : Continuous g)
    (p : ℝ≥0∞) (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure μ] : MemLp g
      p μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable M (ae_of_all _ fun ξ ↦ hM ξ (mem_univ ξ))

private lemma integral_coord_last_mul_star_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    let Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
      sphereEval (X ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :
      MvPolynomial (Fin n) ℝ)
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (Y ξ : ℂ) *
      star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = (n : ℂ)⁻¹ := by
  intro Y
  have hY_eq (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Y ξ =
    ⟪(northPole n : EuclideanSpace ℝ (Fin n)), (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    simp [Y, sphereEval_apply, coe_northPole, EuclideanSpace.inner_single_left]
  have hc : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (Y ξ : ℂ) * star (Y ξ : ℂ)) =
      fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((⟪(northPole n : EuclideanSpace ℝ (Fin n)), (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ *
        ⟪(northPole n : EuclideanSpace ℝ (Fin n)), (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : ℂ) := by
    ext ξ; simp [hY_eq]
  have _ := hn
  rw [hc, integral_complex_ofReal, integral_inner_mul_inner_uniformSphereMeasure,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (northPole n), finrank_euclideanSpace_fin]
  simp

private lemma integral_zonalBasisHarmonic_mul_star_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (l : ℕ) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, zonalBasisHarmonic n l η *
      star (zonalBasisHarmonic n l η)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 1 := by
  have hc : (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ zonalBasisHarmonic n l η *
    star (zonalBasisHarmonic n l η)) =
      fun η ↦ ((‖zonalBasisHarmonic n l η‖ ^ 2 : ℝ) : ℂ) := by
    ext η; rw [mul_comm, Complex.star_def, ← RCLike.inner_apply', inner_self_eq_norm_sq_to_K]
    simp [Complex.ofReal_pow]
  rw [hc, integral_complex_ofReal, integral_norm_sq_zonalBasisHarmonic_uniformSphereMeasure hn l,
    Complex.ofReal_one]

/-- Concrete Driscoll--Healy convolution witness at `n = 3, l = 0`: for `f = h = 1` and
`Y = sphereEval 1`, both sides of `integral_sphericalConv_mul_star_harmonic` equal `1`. -/
theorem integral_sphericalConv_mul_star_harmonic_witness_fin_three_zero :
    let Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) := sphereEval (1 : MvPolynomial (Fin 3) ℝ)
    (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphericalConv 3 (fun _ ↦ 1) (fun _ ↦ 1) ξ *
      star (Y ξ : ℂ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1) ∧
    ((Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin 3) ℝ 0)) : ℂ)⁻¹ *
        (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (1 : ℂ) *
          star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) *
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (1 : ℂ) * star (zonalBasisHarmonic 3 0 η)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) = 1) := by
  intro Y
  have hY : Y ∈ sphericalHarmonicSubmodule (Fin 3) 0 :=
    sphereEval_one_mem_sphericalHarmonicSubmodule_zero
  have hY_one (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Y ξ = 1 := by simp [Y]
  have hconv_one (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : sphericalConv 3 (fun _ ↦
    1) (fun _ ↦ 1) ξ = 1 := by
    simp [sphericalConv_def, integral_const, probReal_univ]
  have hlhs : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    sphericalConv 3 (fun _ ↦ 1) (fun _ ↦ 1) ξ * star (Y ξ : ℂ)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 := by
    simp [hconv_one, hY_one, integral_const, probReal_univ]
  have hrhs := (integral_sphericalConv_mul_star_harmonic (n := 3) (l := 0) (by omega)
    (memLp_const (1 : ℂ)) (memLp_const (1 : ℂ)) hY).symm.trans hlhs
  exact ⟨hlhs, hrhs⟩

/-- Concrete Driscoll--Healy convolution witness at `n = 3, l = 1`: for
`Y = sphereEval (X 2)` (`⟪·, northPole 3⟫`), `f ξ = Y ξ`, and `h = zonalBasisHarmonic 3 1`,
both sides equal `(3 * Real.sqrt 3 : ℂ)⁻¹ ≠ 0`. -/
theorem integral_sphericalConv_mul_star_harmonic_witness_fin_three_one :
    let Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
      sphereEval (X 2 : MvPolynomial (Fin 3) ℝ)
    let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ := fun ξ ↦ (Y ξ : ℂ)
    let h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ := zonalBasisHarmonic 3 1
    (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphericalConv 3 f h ξ *
      star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      ((3 : ℂ) * Real.sqrt 3)⁻¹) ∧
    ((Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin 3) ℝ 1)) : ℂ)⁻¹ *
        (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f ξ *
          star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) *
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h η *
          star (zonalBasisHarmonic 3 1 η) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      ((3 : ℂ) * Real.sqrt 3)⁻¹) := by
  intro Y f h
  have hY : Y ∈ sphericalHarmonicSubmodule (Fin 3) 1 :=
    sphereEval_mem_sphericalHarmonicSubmodule
      (mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_X ℝ 2, laplacian_X 2⟩)
  have hfin : Module.finrank ℝ (harmonicSubmodule (Fin 3) ℝ 1) = 3 := by
    rw [finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin]; norm_num
  have hf_int : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f ξ *
    star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = (3 : ℂ)⁻¹ := by
    simpa [Y, f] using integral_coord_last_mul_star_self (n := 3) (by omega)
  have hh_int : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h η *
    star (zonalBasisHarmonic 3 1 η) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 :=
    integral_zonalBasisHarmonic_mul_star_self (n := 3) (by omega) 1
  have hf_mem : MemLp f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
    memLp_of_continuous_sphere (Complex.continuous_ofReal.comp Y.continuous) 2 _
  have hh_mem : MemLp h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
    memLp_of_continuous_sphere (zonalBasisHarmonic 3 1).continuous 2 _
  have hrhs : (Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin 3) ℝ 1)) : ℂ)⁻¹ *
      (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f ξ *
        star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) *
      (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h η *
        star (zonalBasisHarmonic 3 1 η) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      ((3 : ℂ) * Real.sqrt 3)⁻¹ := by
    rw [hfin, hf_int, hh_int, Nat.cast_ofNat, mul_one, ← mul_inv, mul_comm]
  exact ⟨(integral_sphericalConv_mul_star_harmonic (by omega) hf_mem hh_mem hY).trans hrhs, hrhs⟩

/-- Sharpness witness (`n = 4, l = 1`): the Driscoll--Healy normalization factor
`(Real.sqrt d_1)⁻¹ = 1 / 2` differs from `(Real.sqrt d_1) = 2`, and the convolution Fourier
coefficient `1 / 8` differs from `2 * (1 / 4) * 1 = 1 / 2`. -/
theorem sharpness_sphericalConv_factor_fin_four_one :
    let d₁ := Module.finrank ℝ (harmonicSubmodule (Fin 4) ℝ 1)
    let Y : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ℝ) :=
      sphereEval (X 3 : MvPolynomial (Fin 4) ℝ)
    let f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun ξ ↦ (Y ξ : ℂ)
    let h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := zonalBasisHarmonic 4 1
    (Real.sqrt d₁ : ℂ)⁻¹ = (1 / 2 : ℂ) ∧ (Real.sqrt d₁ : ℂ) = 2 ∧
      (Real.sqrt d₁ : ℂ)⁻¹ ≠ (Real.sqrt d₁ : ℂ) ∧
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphericalConv 4 f h ξ *
        star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) ≠
        (Real.sqrt d₁ : ℂ) *
          (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f ξ *
            star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))) *
          (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, h η *
            star (zonalBasisHarmonic 4 1 η) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))) := by
  intro d₁ Y f h
  have hd₁ : d₁ = 4 := by
    dsimp [d₁]; rw [finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin]; norm_num
  have hsqrt : Real.sqrt (d₁ : ℝ) = 2 := by
    rw [hd₁, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : (Real.sqrt d₁ : ℂ)⁻¹ = (1 / 2 : ℂ) := by rw [hsqrt]; norm_num
  have h2 : (Real.sqrt d₁ : ℂ) = 2 := by rw [hsqrt]; norm_num
  have hY : Y ∈ sphericalHarmonicSubmodule (Fin 4) 1 :=
    sphereEval_mem_sphericalHarmonicSubmodule
      (mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_X ℝ 3, laplacian_X 3⟩)
  have hf_int : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f ξ *
    star (Y ξ : ℂ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) = (4 : ℂ)⁻¹ := by
    simpa [Y, f] using integral_coord_last_mul_star_self (n := 4) (by omega)
  have hh_int : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, h η *
    star (zonalBasisHarmonic 4 1 η) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) = 1 :=
    integral_zonalBasisHarmonic_mul_star_self (n := 4) (by omega) 1
  have hf_mem : MemLp f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))) :=
    memLp_of_continuous_sphere (Complex.continuous_ofReal.comp Y.continuous) 2 _
  have hh_mem : MemLp h 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))) :=
    memLp_of_continuous_sphere (zonalBasisHarmonic 4 1).continuous 2 _
  have hconv_val := integral_sphericalConv_mul_star_harmonic (by omega) hf_mem hh_mem hY
  refine ⟨h1, h2, by rw [h1, h2]; norm_num, ?_⟩
  rw [hconv_val, show Module.finrank ℝ (harmonicSubmodule (Fin 4) ℝ 1) = d₁ from rfl,
    h1, h2, hf_int, hh_int]
  norm_num

end PaperLib.MvPolynomial

end

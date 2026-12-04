/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Basic
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Three-Dimensional Carleman Angular-Cutoff Integral Bound

Establishes the $L^1 \to L^\infty$ Carleman change-of-variables estimate for three-dimensional
Boltzmann and Boltzmann–Nordheim collision gain integrals with angular cutoff away from
grazing collisions ($|\cos\theta| \ge \gamma > 0$).

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.carlemanCutoffConst`: the geometric cutoff
  constant $2\pi B_0 \max(\gamma^{-2} - 1, 0)$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_postVel_cutoff_le`: for a measurable
  cutoff kernel $0 \le B(r, c) \le B_0$ vanishing for $|c| < \gamma$ ($\gamma > 0$) and an
  integrable nonnegative velocity profile $g : \mathbb{R}^3 \to \mathbb{R}$,
  $$\int_{\mathbb{R}^3 \times \mathbb{S}^2} B(\|v - v_*\|, \cos\theta)\, g(v')\, dv_*\, dn
    \le 2\pi B_0 \max(\gamma^{-2} - 1, 0) \int_{\mathbb{R}^3} g(w)\, dw,$$
  where $v' = v - \langle v - v_*, n\rangle n$.

## References

* L. Arkeryd, *On the Boltzmann equation*, Arch. Ration. Mech. Anal. 45 (1972), 1–16,
  `doi:10.1007/bf00253392`.
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* C. Mouhot and C. Villani, *Regularity Theory for the Spatially Homogeneous Boltzmann Equation
  with Cut-Off*, Arch. Ration. Mech. Anal. 173 (2004), `doi:10.1007/s00205-004-0316-7`.
* C. Villani, *A Review of Mathematical Topics in Collisional Kinetic Theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
-/

public section

open MeasureTheory Real Set
open scoped RealInnerProductSpace ENNReal Pointwise

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-- Geometric Carleman angular-cutoff constant $2\pi B_0 \max(\gamma^{-2} - 1, 0)$ for a
three-dimensional collision kernel bounded by $B_0$ and supported on $|\cos\theta| \ge \gamma$. -/
@[expose] noncomputable def carlemanCutoffConst (B₀ γ : ℝ) : ℝ :=
  2 * Real.pi * B₀ * max (γ⁻¹ ^ 2 - 1) 0

lemma carlemanCutoffConst_def (B₀ γ : ℝ) :
    carlemanCutoffConst B₀ γ = 2 * Real.pi * B₀ * max (γ⁻¹ ^ 2 - 1) 0 := rfl

lemma carlemanCutoffConst_nonneg {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (γ : ℝ) :
    0 ≤ carlemanCutoffConst B₀ γ := by
  rw [carlemanCutoffConst_def]
  exact mul_nonneg (mul_nonneg (by positivity) hB₀) (le_max_right _ _)

private noncomputable def negSphereHomeo :
    Metric.sphere (0 : VelSpace3) 1 ≃ₜ Metric.sphere (0 : VelSpace3) 1 where
  toFun n := ⟨-(n : VelSpace3), by simp⟩
  invFun n := ⟨-(n : VelSpace3), by simp⟩
  left_inv n := by ext; simp
  right_inv n := by ext; simp
  continuous_toFun :=
    (continuous_neg.comp continuous_subtype_val).subtype_mk (fun n ↦ by simp)
  continuous_invFun :=
    (continuous_neg.comp continuous_subtype_val).subtype_mk (fun n ↦ by simp)

private noncomputable def negSphere :
    Metric.sphere (0 : VelSpace3) 1 ≃ᵐ Metric.sphere (0 : VelSpace3) 1 :=
  negSphereHomeo.toMeasurableEquiv

private lemma negSphere_coe (n : Metric.sphere (0 : VelSpace3) 1) :
    ((negSphere n : Metric.sphere (0 : VelSpace3) 1) : VelSpace3) = -(n : VelSpace3) := rfl

private lemma measurePreserving_negSphere :
    MeasurePreserving negSphere
      (volume : Measure VelSpace3).toSphere (volume : Measure VelSpace3).toSphere := by
  refine ⟨negSphere.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply negSphere.measurable hs,
    (volume : Measure VelSpace3).toSphere_apply' hs,
    (volume : Measure VelSpace3).toSphere_apply' (negSphere.measurable hs)]
  have hpre : ((↑) : Metric.sphere (0 : VelSpace3) 1 → VelSpace3) '' (negSphere ⁻¹' s) =
      (Homeomorph.neg VelSpace3) ⁻¹'
        (((↑) : Metric.sphere (0 : VelSpace3) 1 → VelSpace3) '' s) := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨negSphere n, hn, rfl⟩
    · rintro ⟨n, hn, hnx⟩
      refine ⟨negSphere n, ?_, ?_⟩
      · simpa [negSphere, negSphereHomeo] using hn
      · rw [negSphere_coe]
        change (n : VelSpace3) = -x at hnx
        rw [hnx, neg_neg]
  have hset : Ioo (0 : ℝ) 1 • (((↑) : Metric.sphere (0 : VelSpace3) 1 → VelSpace3) ''
      (negSphere ⁻¹' s)) =
      (Homeomorph.neg VelSpace3) ⁻¹' (Ioo (0 : ℝ) 1 •
        (((↑) : Metric.sphere (0 : VelSpace3) 1 → VelSpace3) '' s)) := by
    rw [hpre]
    ext x
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, y, hy, rfl⟩
      exact ⟨r, hr, -y, hy, by simp [smul_neg]⟩
    · rintro ⟨r, hr, y, hy, hxy⟩
      refine ⟨r, hr, -y, by simpa using hy, ?_⟩
      dsimp only at hxy ⊢
      rw [smul_neg, hxy]
      exact neg_neg x
  rw [hset]
  have hneg_mp : MeasurePreserving (Homeomorph.neg VelSpace3) volume volume :=
    Measure.measurePreserving_neg volume
  rw [hneg_mp.measure_preimage_emb (Homeomorph.neg VelSpace3).measurableEmbedding]

private lemma lintegral_sphere_radial_eq_two_mul {v : VelSpace3} {g : VelSpace3 → ℝ}
    (hg_meas : Measurable g) :
    (∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
      (∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3))))
      ∂(volume : Measure VelSpace3).toSphere) =
      2 * ∫⁻ w : VelSpace3, ENNReal.ofReal (g w) := by
  have hsplit : ∀ n : Metric.sphere (0 : VelSpace3) 1,
      (∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3)))) =
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3)))) +
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * g (v + r • (negSphere n : VelSpace3)))) := by
    intro n
    have h1 : (∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3)))) =
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3)))) +
          (∫⁻ r in Iio (0 : ℝ), ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3)))) := by
      have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ := Iio_union_Ioi
      have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
      have hcompl0 :
          (∫⁻ r in ({0} : Set ℝ)ᶜ, ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3)))) =
          ∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3))) := by
        rw [setLIntegral_compl (measurableSet_singleton 0) (by simp)]
        simp [measure_singleton]
      rw [← hcompl0, ← hunion, lintegral_union measurableSet_Ioi hdisj, add_comm]
    have hneg : (∫⁻ r in Iio (0 : ℝ), ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3)))) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * g (v + r • (negSphere n : VelSpace3))) := by
      have hpre_iio : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
      have hmp_iio : MeasurePreserving Neg.neg
          (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Iio 0)) := by
        have := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
          (s := Iio (0 : ℝ)) measurableSet_Iio
        rwa [hpre_iio] at this
      rw [← hmp_iio.map_eq, lintegral_map' (by fun_prop) (by fun_prop)]
      refine lintegral_congr fun r ↦ ?_
      simp [negSphere_coe, neg_smul, smul_neg]
    rw [h1, hneg]
  have hsingle : (∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3))))
      ∂(volume : Measure VelSpace3).toSphere) =
      ∫⁻ w : VelSpace3, ENNReal.ofReal (g w) := by
    have hdens : ∀ n : Metric.sphere (0 : VelSpace3) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3)))) =
          ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (g (v + (r : ℝ) • (n : VelSpace3)))
            ∂Measure.volumeIoiPow 2 := by
      intro n
      rw [← lintegral_subtype_comap measurableSet_Ioi]
      have hrm : Measurable (fun r : Ioi (0 : ℝ) ↦
          ENNReal.ofReal (g (v + (r : ℝ) • (n : VelSpace3)))) :=
        (hg_meas.comp (measurable_const.add
          (measurable_subtype_coe.smul_const (n : VelSpace3)))).ennreal_ofReal
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀
        (measurable_subtype_coe.pow_const 2).ennreal_ofReal.aemeasurable hrm.aemeasurable]
      refine lintegral_congr fun r ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hdens]
    have hprod_meas : Measurable (fun p : Metric.sphere (0 : VelSpace3) 1 × Ioi (0 : ℝ) ↦
        ENNReal.ofReal (g (v + (p.2 : ℝ) • (p.1 : VelSpace3)))) :=
      (hg_meas.comp (measurable_const.add
        (measurable_snd.subtype_val.smul measurable_fst.subtype_val))).ennreal_ofReal
    rw [← lintegral_prod _ hprod_meas.aemeasurable]
    have hmp : MeasurePreserving (homeomorphUnitSphereProd VelSpace3).toMeasurableEquiv
        ((volume : Measure VelSpace3).comap (↑))
        ((volume : Measure VelSpace3).toSphere.prod (Measure.volumeIoiPow 2)) := by
      have h0 := Measure.measurePreserving_homeomorphUnitSphereProd
        (μ := (volume : Measure VelSpace3))
      have hdim : Module.finrank ℝ VelSpace3 - 1 = 2 := by simp
      rw [hdim] at h0
      exact h0
    have hheq : (fun p : Metric.sphere (0 : VelSpace3) 1 × Ioi (0 : ℝ) ↦
        ENNReal.ofReal (g (v + (p.2 : ℝ) • (p.1 : VelSpace3)))) =
        fun p : Metric.sphere (0 : VelSpace3) 1 × Ioi (0 : ℝ) ↦
          ENNReal.ofReal (g (v + (((homeomorphUnitSphereProd VelSpace3).toMeasurableEquiv.symm p :
            {x : VelSpace3 // x ∈ ({0} : Set VelSpace3)ᶜ}) : VelSpace3))) := by
      ext p
      simp
    rw [hheq, hmp.symm.lintegral_comp_emb
      (f := fun x : {x : VelSpace3 // x ∈ ({0} : Set VelSpace3)ᶜ} ↦
        ENNReal.ofReal (g (v + (x : VelSpace3))))
      (homeomorphUnitSphereProd VelSpace3).toMeasurableEquiv.symm.measurableEmbedding]
    rw [lintegral_subtype_comap (f := fun x : VelSpace3 ↦ ENNReal.ofReal (g (v + x)))
        (measurableSet_singleton (0 : VelSpace3)).compl,
      setLIntegral_compl (measurableSet_singleton (0 : VelSpace3)) (by simp)]
    simp only [measure_singleton, setLIntegral_measure_zero, tsub_zero]
    rw [← (measurePreserving_add_left (volume : Measure VelSpace3) v).lintegral_comp_emb
      (f := fun w : VelSpace3 ↦ ENNReal.ofReal (g w))
      (MeasurableEquiv.addLeft v).measurableEmbedding]
  simp_rw [hsplit]
  have hm1 : Measurable (fun n : Metric.sphere (0 : VelSpace3) 1 ↦
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * g (v + r • (n : VelSpace3)))) :=
    ((measurable_snd.pow_const 2).mul
      (hg_meas.comp (measurable_const.add
        (measurable_snd.smul measurable_fst.subtype_val)))
    ).ennreal_ofReal.lintegral_prod_right'
  have _hm2 : AEMeasurable (fun n : Metric.sphere (0 : VelSpace3) 1 ↦
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * g (v + r • (negSphere n : VelSpace3))))
      (volume : Measure VelSpace3).toSphere :=
    hm1.aemeasurable.comp_measurable negSphere.measurable
  have hneg_inv : ∀ a : Metric.sphere (0 : VelSpace3) 1, negSphere (negSphere a) = a := by
    intro a
    ext
    simp [negSphere_coe]
  rw [lintegral_add_left' hm1.aemeasurable]
  nth_rw 2 [← measurePreserving_negSphere.lintegral_comp_emb negSphere.measurableEmbedding]
  simp_rw [hneg_inv]
  rw [hsingle, two_mul]

private noncomputable def frameBasis (n : Metric.sphere (0 : VelSpace3) 1) :
    OrthonormalBasis (Fin 3) ℝ VelSpace3 := by
  have hn : ‖(n : VelSpace3)‖ = 1 := by simp
  have horth :
      Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 ↦ (n : VelSpace3))) := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with h
    · subst h; simp [hn]
    · exfalso; apply h; ext
      rw [Set.mem_singleton_iff.mp i.2, Set.mem_singleton_iff.mp j.2]
  exact Classical.choose (horth.exists_orthonormalBasis_extension_of_card_eq (by simp))

private lemma frameBasis_zero (n : Metric.sphere (0 : VelSpace3) 1) :
    frameBasis n 0 = (n : VelSpace3) := by
  have hn : ‖(n : VelSpace3)‖ = 1 := by simp
  have horth :
      Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 ↦ (n : VelSpace3))) := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with h
    · subst h; simp [hn]
    · exfalso; apply h; ext
      rw [Set.mem_singleton_iff.mp i.2, Set.mem_singleton_iff.mp j.2]
  let idx0 : ({0} : Set (Fin 3)) := ⟨(0 : Fin 3), Set.mem_singleton (0 : Fin 3)⟩
  exact Classical.choose_spec (horth.exists_orthonormalBasis_extension_of_card_eq (by simp))
    idx0 idx0.2

private noncomputable def frameCoordEquiv (n : Metric.sphere (0 : VelSpace3) 1) :
    VelSpace3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((frameBasis n).repr.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private lemma measurePreserving_frameCoordEquiv (n : Metric.sphere (0 : VelSpace3) 1) :
    MeasurePreserving (frameCoordEquiv n) volume (volume.prod volume) := by
  have h1 : MeasurePreserving ((frameBasis n).repr.toHomeomorph.toMeasurableEquiv) volume volume :=
    (frameBasis n).repr.measurePreserving
  have h2 : MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm) volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h3 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h4 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact (h4.comp h3).comp (h2.comp h1)

private lemma frameCoordEquiv_apply (n : Metric.sphere (0 : VelSpace3) 1) (u : VelSpace3) :
    frameCoordEquiv n u =
      (((frameBasis n).repr u).ofLp 0,
        WithLp.toLp 2 ![((frameBasis n).repr u).ofLp 1, ((frameBasis n).repr u).ofLp 2]) := by
  refine Prod.ext rfl (PiLp.ext fun i ↦ ?_)
  fin_cases i <;> rfl

private lemma frameCoordEquiv_inner (n : Metric.sphere (0 : VelSpace3) 1) (u : VelSpace3) :
    inner ℝ u (n : VelSpace3) = (frameCoordEquiv n u).1 := by
  rw [← frameBasis_zero n, frameCoordEquiv_apply]
  have h0 : ((frameBasis n).repr u).ofLp 0 = inner ℝ ((frameBasis n) 0) u :=
    (frameBasis n).repr_apply_apply u 0
  rw [real_inner_comm] at h0
  exact h0.symm

private lemma frameCoordEquiv_norm_sq (n : Metric.sphere (0 : VelSpace3) 1) (u : VelSpace3) :
    ‖u‖ ^ 2 = (frameCoordEquiv n u).1 ^ 2 + ‖(frameCoordEquiv n u).2‖ ^ 2 := by
  have hnorm : ‖(frameBasis n).repr u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [(frameBasis n).repr.norm_map]
  rw [← hnorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, frameCoordEquiv_apply]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma inner_cutoff_ball_mem {γ : ℝ} (hγ : 0 < γ)
    {n : Metric.sphere (0 : VelSpace3) 1} {u : VelSpace3}
    (hcut : γ ≤ |inner ℝ (relVelDir 0 u) (n : VelSpace3)|) :
    (frameCoordEquiv n u).2 ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
        (Real.sqrt (max (γ⁻¹ ^ 2 - 1) 0) * |(frameCoordEquiv n u).1|) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hcut
    linarith
  have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hinner : |inner ℝ (relVelDir 0 u) (n : VelSpace3)| =
      |(frameCoordEquiv n u).1| / ‖u‖ := by
    rw [relVelDir_def, zero_sub, norm_neg, inner_smul_left, inner_neg_left,
      frameCoordEquiv_inner, RCLike.conj_to_real, abs_mul, abs_neg, abs_inv, abs_norm,
      inv_mul_eq_div]
  rw [hinner, le_div_iff₀ hnorm_u] at hcut
  have hsq : γ ^ 2 * (‖u‖ ^ 2) ≤ (frameCoordEquiv n u).1 ^ 2 := by
    calc γ ^ 2 * (‖u‖ ^ 2)
        = (γ * ‖u‖) ^ 2 := by ring
      _ ≤ |(frameCoordEquiv n u).1| ^ 2 := pow_le_pow_left₀ (by positivity) hcut 2
      _ = (frameCoordEquiv n u).1 ^ 2 := sq_abs _
  rw [frameCoordEquiv_norm_sq n u] at hsq
  have hy_sq : ‖(frameCoordEquiv n u).2‖ ^ 2 ≤
      (Real.sqrt (max (γ⁻¹ ^ 2 - 1) 0) * |(frameCoordEquiv n u).1|) ^ 2 := by
    have h1 : ‖(frameCoordEquiv n u).2‖ ^ 2 ≤ (γ⁻¹ ^ 2 - 1) * (frameCoordEquiv n u).1 ^ 2 := by
      have _hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
      have hsub : γ ^ 2 * ‖(frameCoordEquiv n u).2‖ ^ 2 ≤
          (1 - γ ^ 2) * (frameCoordEquiv n u).1 ^ 2 := by
        linarith
      calc ‖(frameCoordEquiv n u).2‖ ^ 2
          = γ⁻¹ ^ 2 * (γ ^ 2 * ‖(frameCoordEquiv n u).2‖ ^ 2) := by field_simp
        _ ≤ γ⁻¹ ^ 2 * ((1 - γ ^ 2) * (frameCoordEquiv n u).1 ^ 2) :=
            mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
        _ = (γ⁻¹ ^ 2 - 1) * (frameCoordEquiv n u).1 ^ 2 := by field_simp
    calc ‖(frameCoordEquiv n u).2‖ ^ 2
        ≤ (γ⁻¹ ^ 2 - 1) * (frameCoordEquiv n u).1 ^ 2 := h1
      _ ≤ max (γ⁻¹ ^ 2 - 1) 0 * (frameCoordEquiv n u).1 ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ = (Real.sqrt (max (γ⁻¹ ^ 2 - 1) 0) * |(frameCoordEquiv n u).1|) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_max_right _ _), sq_abs]
  rw [Metric.mem_closedBall, dist_zero_right]
  have hrhs_nn : 0 ≤ Real.sqrt (max (γ⁻¹ ^ 2 - 1) 0) * |(frameCoordEquiv n u).1| := by
    positivity
  nlinarith [norm_nonneg (frameCoordEquiv n u).2]

private noncomputable def carlemanKernelIntegrand (B : ℝ → ℝ → ℝ) (g : VelSpace3 → ℝ)
    (v vStar : VelSpace3) (n : Metric.sphere (0 : VelSpace3) 1) : ℝ :=
  B ‖v - vStar‖ (inner ℝ (relVelDir v vStar) (n : VelSpace3)) *
    g (MeasureTheory.elasticPostVel v vStar (n : VelSpace3))

private noncomputable def measurableNonnegMk (g : VelSpace3 → ℝ) (hg_int : Integrable g volume)
    (w : VelSpace3) : ℝ :=
  max (hg_int.aestronglyMeasurable.mk g w) 0

private lemma measurable_carlemanKernelIntegrand {B : ℝ → ℝ → ℝ}
    (hB_meas : Measurable (Function.uncurry B)) {g : VelSpace3 → ℝ} (hg_meas : Measurable g)
    (v : VelSpace3) :
    Measurable (Function.uncurry (carlemanKernelIntegrand B g v)) := by
  have hm_dir : Measurable (fun p : VelSpace3 × Metric.sphere (0 : VelSpace3) 1 ↦
      inner ℝ (relVelDir v p.1) (p.2 : VelSpace3)) := by
    have hrel : Measurable (fun vStar : VelSpace3 ↦ relVelDir v vStar) := by
      simp only [relVelDir_def]
      exact ((measurable_const.sub measurable_id).norm.inv).smul
        (measurable_const.sub measurable_id)
    exact continuous_inner.measurable.comp
      ((hrel.comp measurable_fst).prodMk measurable_snd.subtype_val)
  have hm_post : Measurable (fun p : VelSpace3 × Metric.sphere (0 : VelSpace3) 1 ↦
      MeasureTheory.elasticPostVel v p.1 (p.2 : VelSpace3)) := by
    simp only [MeasureTheory.elasticPostVel_apply]
    have h_in : Measurable (fun p : VelSpace3 × Metric.sphere (0 : VelSpace3) 1 ↦
        inner ℝ (v - p.1) (p.2 : VelSpace3)) :=
      continuous_inner.measurable.comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd.subtype_val)
    exact measurable_const.sub (h_in.smul measurable_snd.subtype_val)
  exact (hB_meas.comp ((measurable_const.sub measurable_fst).norm.prodMk hm_dir)).mul
    (hg_meas.comp hm_post)

private lemma lintegral_postVel_cutoff_measurable_bound {B : ℝ → ℝ → ℝ} {B₀ γ : ℝ}
    (hB₀ : 0 ≤ B₀) (hγ : 0 < γ)
    (hB_meas : Measurable (Function.uncurry B))
    (hB_bound : ∀ r c, 0 ≤ B r c ∧ B r c ≤ B₀)
    (hB_cut : ∀ r c, |c| < γ → B r c = 0)
    {g₀ : VelSpace3 → ℝ} (hg₀_nn : ∀ w, 0 ≤ g₀ w) (hg₀_meas : Measurable g₀)
    (hg₀_int : Integrable g₀ volume) (v : VelSpace3) :
    (∫⁻ vStar : VelSpace3,
      (∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
        ENNReal.ofReal (carlemanKernelIntegrand B g₀ v vStar n)
        ∂(volume : Measure VelSpace3).toSphere)) ≤
      ENNReal.ofReal (carlemanCutoffConst B₀ γ * ∫ w : VelSpace3, g₀ w) := by
  have hΦ_meas : Measurable (Function.uncurry (carlemanKernelIntegrand B g₀ v)) :=
    measurable_carlemanKernelIntegrand hB_meas hg₀_meas v
  let R : ℝ := Real.sqrt (max (γ⁻¹ ^ 2 - 1) 0)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  change (∫⁻ vStar : VelSpace3,
      (∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
        ENNReal.ofReal (Function.uncurry (carlemanKernelIntegrand B g₀ v) (vStar, n))
        ∂(volume : Measure VelSpace3).toSphere)) ≤ _
  rw [← lintegral_prod _ hΦ_meas.ennreal_ofReal.aemeasurable,
    lintegral_prod_symm _ hΦ_meas.ennreal_ofReal.aemeasurable]
  have hinner_n : ∀ n : Metric.sphere (0 : VelSpace3) 1,
      (∫⁻ vStar : VelSpace3, ENNReal.ofReal (carlemanKernelIntegrand B g₀ v vStar n)) ≤
        ENNReal.ofReal (Real.pi * B₀ * max (γ⁻¹ ^ 2 - 1) 0) *
          ∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * g₀ (v + r • (n : VelSpace3))) := by
    intro n
    have hshift :
        (∫⁻ vStar : VelSpace3, ENNReal.ofReal (carlemanKernelIntegrand B g₀ v vStar n)) =
        ∫⁻ u : VelSpace3, ENNReal.ofReal (carlemanKernelIntegrand B g₀ v (v + u) n) := by
      rw [← (measurePreserving_add_left (volume : Measure VelSpace3) v).lintegral_comp_emb
        (MeasurableEquiv.addLeft v).measurableEmbedding]
    rw [hshift]
    have hcoord : (∫⁻ u : VelSpace3, ENNReal.ofReal (carlemanKernelIntegrand B g₀ v (v + u) n)) =
        ∫⁻ q : ℝ × EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (carlemanKernelIntegrand B g₀ v (v + (frameCoordEquiv n).symm q) n) := by
      rw [← (measurePreserving_frameCoordEquiv n).symm.lintegral_comp_emb
        (frameCoordEquiv n).symm.measurableEmbedding]
      rfl
    rw [hcoord, Measure.volume_eq_prod, lintegral_prod
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (carlemanKernelIntegrand B g₀ v (v + (frameCoordEquiv n).symm q) n))
      (by fun_prop)]
    have hslice : ∀ r : ℝ,
        (∫⁻ y : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal
            (carlemanKernelIntegrand B g₀ v (v + (frameCoordEquiv n).symm (r, y)) n)) ≤
          ENNReal.ofReal (Real.pi * B₀ * max (γ⁻¹ ^ 2 - 1) 0) *
            ENNReal.ofReal (r ^ 2 * g₀ (v + r • (n : VelSpace3))) := by
      intro r
      have hpt : ∀ y : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal
            (carlemanKernelIntegrand B g₀ v (v + (frameCoordEquiv n).symm (r, y)) n) ≤
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R * |r|)).indicator
              (fun _ ↦ ENNReal.ofReal (B₀ * g₀ (v + r • (n : VelSpace3)))) y := by
        intro y
        set u : VelSpace3 := (frameCoordEquiv n).symm (r, y)
        have hq : frameCoordEquiv n u = (r, y) := (frameCoordEquiv n).apply_symm_apply (r, y)
        have hpost : MeasureTheory.elasticPostVel v (v + u) (n : VelSpace3) =
            v + r • (n : VelSpace3) := by
          simp only [MeasureTheory.elasticPostVel_apply, sub_add_cancel_left,
            inner_neg_left, neg_smul, sub_neg_eq_add, frameCoordEquiv_inner, hq]
        by_cases hcut : γ ≤ |inner ℝ (relVelDir 0 u) (n : VelSpace3)|
        · have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R * |r|) := by
            have := inner_cutoff_ball_mem hγ hcut
            simpa [R, hq] using this
          rw [Set.indicator_of_mem hy_mem]
          apply ENNReal.ofReal_le_ofReal
          have hΦ_eq : carlemanKernelIntegrand B g₀ v (v + u) n =
              B ‖v - (v + u)‖ (inner ℝ (relVelDir v (v + u)) (n : VelSpace3)) *
                g₀ (v + r • (n : VelSpace3)) := by
            simp only [carlemanKernelIntegrand, hpost]
          rw [hΦ_eq]
          exact mul_le_mul_of_nonneg_right (hB_bound _ _).2 (hg₀_nn _)
        · push Not at hcut
          have hdir : |inner ℝ (relVelDir v (v + u)) (n : VelSpace3)| < γ := by
            have hrel_eq : relVelDir v (v + u) = relVelDir 0 u := by
              simp [relVelDir_def]
            rwa [hrel_eq]
          have hB0 : carlemanKernelIntegrand B g₀ v (v + u) n = 0 := by
            simp only [carlemanKernelIntegrand, hB_cut _ _ hdir, zero_mul]
          simp [hB0]
      calc (∫⁻ y : EuclideanSpace ℝ (Fin 2),
            ENNReal.ofReal
              (carlemanKernelIntegrand B g₀ v (v + (frameCoordEquiv n).symm (r, y)) n))
          ≤ ∫⁻ y : EuclideanSpace ℝ (Fin 2),
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R * |r|)).indicator
                (fun _ ↦ ENNReal.ofReal (B₀ * g₀ (v + r • (n : VelSpace3)))) y :=
              lintegral_mono hpt
        _ = ENNReal.ofReal (B₀ * g₀ (v + r • (n : VelSpace3))) *
              volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R * |r|)) :=
              lintegral_indicator_const measurableSet_closedBall _
        _ = ENNReal.ofReal (B₀ * g₀ (v + r • (n : VelSpace3))) *
              (ENNReal.ofReal (R * |r|) ^ 2 * ENNReal.ofReal Real.pi) := by
              rw [EuclideanSpace.volume_closedBall_fin_two]
        _ = ENNReal.ofReal (Real.pi * B₀ * max (γ⁻¹ ^ 2 - 1) 0) *
              ENNReal.ofReal (r ^ 2 * g₀ (v + r • (n : VelSpace3))) := by
              have hR_sq : (ENNReal.ofReal (R * |r|)) ^ 2 =
                  ENNReal.ofReal (max (γ⁻¹ ^ 2 - 1) 0 * r ^ 2) := by
                rw [← ENNReal.ofReal_pow (mul_nonneg hR_nn (abs_nonneg r)), mul_pow,
                  Real.sq_sqrt (le_max_right _ _), sq_abs]
              rw [hR_sq, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (mul_nonneg hB₀ (hg₀_nn _)),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
    calc (∫⁻ r : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal
            (carlemanKernelIntegrand B g₀ v (v + (frameCoordEquiv n).symm (r, y)) n))
        ≤ ∫⁻ r : ℝ, ENNReal.ofReal (Real.pi * B₀ * max (γ⁻¹ ^ 2 - 1) 0) *
            ENNReal.ofReal (r ^ 2 * g₀ (v + r • (n : VelSpace3))) :=
            lintegral_mono hslice
      _ = ENNReal.ofReal (Real.pi * B₀ * max (γ⁻¹ ^ 2 - 1) 0) *
            ∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * g₀ (v + r • (n : VelSpace3))) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc (∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
        (∫⁻ vStar : VelSpace3,
          ENNReal.ofReal (Function.uncurry (carlemanKernelIntegrand B g₀ v) (vStar, n)))
        ∂(volume : Measure VelSpace3).toSphere)
      ≤ ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
          (ENNReal.ofReal (Real.pi * B₀ * max (γ⁻¹ ^ 2 - 1) 0) *
            ∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * g₀ (v + r • (n : VelSpace3))))
          ∂(volume : Measure VelSpace3).toSphere :=
          lintegral_mono hinner_n
    _ = ENNReal.ofReal (Real.pi * B₀ * max (γ⁻¹ ^ 2 - 1) 0) *
          ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
            (∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * g₀ (v + r • (n : VelSpace3))))
          ∂(volume : Measure VelSpace3).toSphere :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.pi * B₀ * max (γ⁻¹ ^ 2 - 1) 0) *
          (2 * ∫⁻ w : VelSpace3, ENNReal.ofReal (g₀ w)) := by
          rw [lintegral_sphere_radial_eq_two_mul hg₀_meas]
    _ = ENNReal.ofReal (carlemanCutoffConst B₀ γ) * ENNReal.ofReal (∫ w : VelSpace3, g₀ w) := by
          rw [ofReal_integral_eq_lintegral_ofReal hg₀_int (Filter.Eventually.of_forall hg₀_nn),
            carlemanCutoffConst_def, ← mul_assoc]
          congr 1
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    _ = ENNReal.ofReal (carlemanCutoffConst B₀ γ * ∫ w : VelSpace3, g₀ w) := by
          rw [← ENNReal.ofReal_mul (carlemanCutoffConst_nonneg hB₀ γ)]

private lemma ae_not_mem_null_along_postVel {N : Set VelSpace3}
    (hN_meas : MeasurableSet N) (hN_vol : volume N = 0) (v : VelSpace3) :
    ∀ᵐ p : VelSpace3 × Metric.sphere (0 : VelSpace3) 1
      ∂(volume.prod (volume : Measure VelSpace3).toSphere),
      MeasureTheory.elasticPostVel v p.1 (p.2 : VelSpace3) ∈ Nᶜ := by
  have hae_n_r : ∀ᵐ n : Metric.sphere (0 : VelSpace3) 1 ∂(volume : Measure VelSpace3).toSphere,
      ∀ᵐ r : ℝ, v + r • (n : VelSpace3) ∉ N := by
    have hm_nr : Measurable (fun q : Metric.sphere (0 : VelSpace3) 1 × ℝ ↦
        ENNReal.ofReal (q.2 ^ 2 * N.indicator (fun _ ↦ (1 : ℝ)) (v + q.2 • (q.1 : VelSpace3)))) :=
      ((measurable_snd.pow_const 2).mul
        ((measurable_const.indicator hN_meas).comp
          (measurable_const.add (measurable_snd.smul measurable_fst.subtype_val)))
      ).ennreal_ofReal
    have hzero : (∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
        (∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * N.indicator (fun _ ↦ (1 : ℝ)) (v + r • (n : VelSpace3))))
        ∂(volume : Measure VelSpace3).toSphere) = 0 := by
      rw [lintegral_sphere_radial_eq_two_mul (measurable_const.indicator hN_meas)]
      have hind_eq : (fun w : VelSpace3 ↦ ENNReal.ofReal (N.indicator (fun _ ↦ (1 : ℝ)) w)) =
          N.indicator 1 := by
        ext w
        by_cases hw : w ∈ N <;> simp [hw]
      rw [hind_eq, lintegral_indicator_one hN_meas, hN_vol, mul_zero]
    rw [lintegral_eq_zero_iff' hm_nr.lintegral_prod_right'.aemeasurable] at hzero
    filter_upwards [hzero] with n hn
    simp only [Pi.zero_apply] at hn
    rw [lintegral_eq_zero_iff (by fun_prop)] at hn
    have hr0 : ∀ᵐ r : ℝ, r ≠ 0 := by
      rw [ae_iff]
      have hset0 : {a : ℝ | ¬a ≠ 0} = {0} := by ext a; simp
      rw [hset0]
      exact measure_singleton 0
    filter_upwards [hn, hr0] with r hr hr_ne hw
    have hpos : 0 < r ^ 2 * N.indicator (fun _ ↦ (1 : ℝ)) (v + r • (n : VelSpace3)) :=
      mul_pos (sq_pos_of_ne_zero hr_ne) (by rw [Set.indicator_of_mem hw]; exact zero_lt_one)
    have hzero_r : r ^ 2 * N.indicator (fun _ ↦ (1 : ℝ)) (v + r • (n : VelSpace3)) = 0 := by
      have hle : r ^ 2 * N.indicator (fun _ ↦ (1 : ℝ)) (v + r • (n : VelSpace3)) ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp hr
      linarith
    linarith
  have hm_post : Measurable (fun p : VelSpace3 × Metric.sphere (0 : VelSpace3) 1 ↦
      MeasureTheory.elasticPostVel v p.1 (p.2 : VelSpace3)) := by
    simp only [MeasureTheory.elasticPostVel_apply]
    have h_in : Measurable (fun p : VelSpace3 × Metric.sphere (0 : VelSpace3) 1 ↦
        inner ℝ (v - p.1) (p.2 : VelSpace3)) :=
      continuous_inner.measurable.comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd.subtype_val)
    exact measurable_const.sub (h_in.smul measurable_snd.subtype_val)
  have hswap : ∀ᵐ q : Metric.sphere (0 : VelSpace3) 1 × VelSpace3
      ∂((volume : Measure VelSpace3).toSphere.prod volume),
      ((fun p : VelSpace3 × Metric.sphere (0 : VelSpace3) 1 ↦
        MeasureTheory.elasticPostVel v p.1 (p.2 : VelSpace3)) ∘ Prod.swap) q ∈ Nᶜ := by
    rw [Measure.ae_prod_iff_ae_ae ((hm_post.comp measurable_swap) hN_meas.compl)]
    filter_upwards [hae_n_r] with n hn
    have hshift : ∀ᵐ y : VelSpace3,
        MeasureTheory.elasticPostVel v y (n : VelSpace3) ∈ Nᶜ := by
      have hm_y : MeasurableSet {y : VelSpace3 |
          MeasureTheory.elasticPostVel v y (n : VelSpace3) ∈ Nᶜ} :=
        (hm_post.comp (measurable_id.prodMk measurable_const)) hN_meas.compl
      have htrans : MeasurePreserving (Homeomorph.addLeft v) volume volume :=
        measurePreserving_add_left volume v
      rw [← htrans.map_eq, (Homeomorph.addLeft v).measurableEmbedding.ae_map_iff]
      have hm_u : MeasurableSet {u : VelSpace3 |
          MeasureTheory.elasticPostVel v (v + u) (n : VelSpace3) ∈ Nᶜ} :=
        (Homeomorph.addLeft v).measurable hm_y
      have hmp_f := MeasurePreserving.symm (frameCoordEquiv n) (measurePreserving_frameCoordEquiv n)
      rw [← hmp_f.map_eq, (frameCoordEquiv n).symm.measurableEmbedding.ae_map_iff]
      have hm_ry : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin 2) |
          MeasureTheory.elasticPostVel v (v + (frameCoordEquiv n).symm q) (n : VelSpace3) ∈ Nᶜ} :=
        (frameCoordEquiv n).symm.measurable hm_u
      simp only [Homeomorph.coe_addLeft]
      rw [Measure.ae_prod_iff_ae_ae hm_ry]
      filter_upwards [hn] with r hr
      refine Filter.Eventually.of_forall fun y ↦ ?_
      set u : VelSpace3 := (frameCoordEquiv n).symm (r, y)
      have hq : frameCoordEquiv n u = (r, y) := (frameCoordEquiv n).apply_symm_apply (r, y)
      have hpost : MeasureTheory.elasticPostVel v (v + u) (n : VelSpace3) =
          v + r • (n : VelSpace3) := by
        simp only [MeasureTheory.elasticPostVel_apply, sub_add_cancel_left,
          inner_neg_left, neg_smul, sub_neg_eq_add, frameCoordEquiv_inner, hq]
      rw [hpost]
      exact hr
    exact hshift
  have hmp_swap : MeasurePreserving (MeasurableEquiv.prodComm :
      VelSpace3 × Metric.sphere (0 : VelSpace3) 1 ≃ᵐ Metric.sphere (0 : VelSpace3) 1 × VelSpace3)
      (volume.prod (volume : Measure VelSpace3).toSphere)
      ((volume : Measure VelSpace3).toSphere.prod volume) :=
    Measure.measurePreserving_swap
  rw [← hmp_swap.symm.map_eq, (MeasurableEquiv.prodComm).symm.measurableEmbedding.ae_map_iff]
  exact hswap

private lemma double_integral_le_of_lintegral_le
    {Φ : VelSpace3 → Metric.sphere (0 : VelSpace3) 1 → ℝ}
    (hΦ_nn : ∀ vStar n, 0 ≤ Φ vStar n) (hΦ_meas : Measurable (Function.uncurry Φ))
    {C : ℝ} (hC : 0 ≤ C)
    (hlint : (∫⁻ vStar : VelSpace3,
      (∫⁻ n : Metric.sphere (0 : VelSpace3) 1, ENNReal.ofReal (Φ vStar n)
        ∂(volume : Measure VelSpace3).toSphere)) ≤ ENNReal.ofReal C) :
    (∫ vStar : VelSpace3, ∫ n : Metric.sphere (0 : VelSpace3) 1, Φ vStar n
      ∂(volume : Measure VelSpace3).toSphere) ≤ C := by
  have hΦ_int : Integrable (Function.uncurry Φ)
      (volume.prod (volume : Measure VelSpace3).toSphere) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := Function.uncurry Φ)
      (Filter.Eventually.of_forall fun p ↦ hΦ_nn p.1 p.2),
      lintegral_prod (fun p : VelSpace3 × Metric.sphere (0 : VelSpace3) 1 ↦
        ENNReal.ofReal (Function.uncurry Φ p)) (by fun_prop)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun vStar ↦ integral_nonneg fun n ↦ hΦ_nn vStar n)
    hΦ_int.integral_prod_left.aestronglyMeasurable]
  have hinner_eq : (fun vStar : VelSpace3 ↦
      ENNReal.ofReal (∫ n : Metric.sphere (0 : VelSpace3) 1, Φ vStar n
        ∂(volume : Measure VelSpace3).toSphere)) =ᵐ[volume]
      fun vStar : VelSpace3 ↦ ∫⁻ n : Metric.sphere (0 : VelSpace3) 1, ENNReal.ofReal (Φ vStar n)
        ∂(volume : Measure VelSpace3).toSphere := by
    filter_upwards [hΦ_int.prod_right_ae] with vStar hv
    exact ofReal_integral_eq_lintegral_ofReal hv (Filter.Eventually.of_forall fun n ↦ hΦ_nn vStar n)
  rw [lintegral_congr_ae hinner_eq]
  exact ENNReal.toReal_le_of_le_ofReal hC hlint

/-- Three-dimensional Carleman angular-cutoff integral bound: for a measurable collision kernel
$0 \le B(r, c) \le B_0$ vanishing for $|c| < \gamma$ ($\gamma > 0$) and a nonnegative integrable
velocity profile $g : \mathbb{R}^3 \to \mathbb{R}$,
$$\int_{\mathbb{R}^3 \times \mathbb{S}^2} B(\|v - v_*\|, \cos\theta)\, g(v')\, dv_*\, dn
  \le 2\pi B_0 \max(\gamma^{-2} - 1, 0) \int_{\mathbb{R}^3} g(w)\, dw,$$
where $v' = v - \langle v - v_*, n\rangle n$. -/
theorem integral_postVel_cutoff_le {B : ℝ → ℝ → ℝ} {B₀ γ : ℝ} (hB₀ : 0 ≤ B₀) (hγ : 0 < γ)
    (hB_meas : Measurable (Function.uncurry B))
    (hB_bound : ∀ r c, 0 ≤ B r c ∧ B r c ≤ B₀)
    (hB_cut : ∀ r c, |c| < γ → B r c = 0)
    {g : VelSpace3 → ℝ} (hg_nn : ∀ w, 0 ≤ g w) (hg_int : Integrable g volume)
    (v : VelSpace3) :
    (∫ vStar : VelSpace3, ∫ n : Metric.sphere (0 : VelSpace3) 1,
      B ‖v - vStar‖ (inner ℝ (relVelDir v vStar) (n : VelSpace3)) *
        g (MeasureTheory.elasticPostVel v vStar (n : VelSpace3))
      ∂(volume : Measure VelSpace3).toSphere) ≤
      carlemanCutoffConst B₀ γ * ∫ w : VelSpace3, g w := by
  have hg₀_meas : Measurable (measurableNonnegMk g hg_int) :=
    hg_int.aestronglyMeasurable.measurable_mk.max measurable_const
  have hg₀_nn : ∀ w, 0 ≤ measurableNonnegMk g hg_int w := fun _ ↦ le_max_right _ _
  have hg₀_ae : g =ᵐ[volume] measurableNonnegMk g hg_int := by
    filter_upwards [hg_int.aestronglyMeasurable.ae_eq_mk] with w hw
    dsimp only [measurableNonnegMk]
    rw [← hw, max_eq_left (hg_nn w)]
  have hg₀_int : Integrable (measurableNonnegMk g hg_int) volume := hg_int.congr hg₀_ae
  have hg₀_int_eq : (∫ w : VelSpace3, measurableNonnegMk g hg_int w) = ∫ w : VelSpace3, g w :=
    integral_congr_ae hg₀_ae.symm
  have hΦ_nonneg : ∀ vStar n,
      0 ≤ carlemanKernelIntegrand B (measurableNonnegMk g hg_int) v vStar n := fun _ _ ↦
    mul_nonneg (hB_bound _ _).1 (hg₀_nn _)
  have hΦ_meas :
      Measurable (Function.uncurry (carlemanKernelIntegrand B (measurableNonnegMk g hg_int) v)) :=
    measurable_carlemanKernelIntegrand hB_meas hg₀_meas v
  have hlint_bound := lintegral_postVel_cutoff_measurable_bound hB₀ hγ hB_meas hB_bound hB_cut
    hg₀_nn hg₀_meas hg₀_int v
  have hN_meas : MeasurableSet (toMeasurable volume {w | g w ≠ measurableNonnegMk g hg_int w}) :=
    measurableSet_toMeasurable volume _
  have hN_vol : volume (toMeasurable volume {w | g w ≠ measurableNonnegMk g hg_int w}) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hg₀_ae
  have hae_pair : ∀ᵐ p : VelSpace3 × Metric.sphere (0 : VelSpace3) 1
      ∂(volume.prod (volume : Measure VelSpace3).toSphere),
      B ‖v - p.1‖ (inner ℝ (relVelDir v p.1) (p.2 : VelSpace3)) *
        g (MeasureTheory.elasticPostVel v p.1 (p.2 : VelSpace3)) =
      carlemanKernelIntegrand B (measurableNonnegMk g hg_int) v p.1 p.2 := by
    filter_upwards [ae_not_mem_null_along_postVel hN_meas hN_vol v] with p hp
    have hg_eq : g (MeasureTheory.elasticPostVel v p.1 (p.2 : VelSpace3)) =
        measurableNonnegMk g hg_int (MeasureTheory.elasticPostVel v p.1 (p.2 : VelSpace3)) := by
      by_contra hne
      exact hp (subset_toMeasurable volume _ hne)
    simp only [carlemanKernelIntegrand, hg_eq]
  have hae_vStar : ∀ᵐ vStar : VelSpace3,
      (∫ n : Metric.sphere (0 : VelSpace3) 1,
        B ‖v - vStar‖ (inner ℝ (relVelDir v vStar) (n : VelSpace3)) *
          g (MeasureTheory.elasticPostVel v vStar (n : VelSpace3))
        ∂(volume : Measure VelSpace3).toSphere) =
      ∫ n : Metric.sphere (0 : VelSpace3) 1,
        carlemanKernelIntegrand B (measurableNonnegMk g hg_int) v vStar n
        ∂(volume : Measure VelSpace3).toSphere := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae_pair] with vStar hv
    exact integral_congr_ae hv
  rw [integral_congr_ae hae_vStar, ← hg₀_int_eq]
  exact double_integral_le_of_lintegral_le hΦ_nonneg hΦ_meas
    (mul_nonneg (carlemanCutoffConst_nonneg hB₀ γ) (integral_nonneg hg₀_nn)) hlint_bound

end PaperLib.Analysis.PDE.HomogeneousBoltzmann

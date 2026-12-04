module

public import PaperLib.Geometry.Integral.Crofton3D
public import PaperLib.Geometry.Sphere.EquatorialFrame

import PaperLib.Geometry.Sphere.DihedralIntegrals
import PaperLib.Geometry.Sphere.Girard
import PaperLib.Geometry.Sphere.PairJacobian
import PaperLib.Geometry.Sphere.VoronoiComparison
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Three-Dimensional Blaschke–Santaló Kinematic Jacobians

Working on `IntegralGeometry.E3` (`EuclideanSpace ℝ (Fin 3)`) and `IntegralGeometry.S2`
(`Metric.sphere (0 : E3) 1`), this module establishes the classical Blaschke–Santaló kinematic
change-of-variables formulas for line–plane pairs and plane triples intersecting at `P ∈ E3`,
together with the associated spherical determinant evaluation.

## Main declarations

- `IntegralGeometry.planeThroughPt3D`, `planeThroughPt3D_def`, `mem_planeThroughPt3D_iff`,
  `self_mem_planeThroughPt3D`, `planeThroughPt3D_neg`
- `IntegralGeometry.integral_sphere_abs_inner_fin3`, `integral_sphere_prod_norm_cross3_fin3`,
  `integral_sphere_triple_abs_det_fin3`
- `IntegralGeometry.lintegral_line_plane_kinematic`, `integral_line_plane_kinematic`,
  `lintegral_plane_triple_kinematic`, `integral_plane_triple_kinematic`
- `IntegralGeometry.kinematic_line_plane_unitBall_witness`,
  `IntegralGeometry.kinematic_plane_triple_unitBall_witness`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace IntegralGeometry

/-! ### Section 1: Planes Through a Point and Sphere Measure Null-Set Lemmas -/

/-- The unique affine plane in `ℝ³` with unit normal `v : S2` passing through `P : E3`. -/
def planeThroughPt3D (v : S2) (P : E3) : AffineSubspace ℝ E3 :=
  planeSubspace3D v ⟪(v : E3), P⟫_ℝ

/-- Definitional unfolding of `IntegralGeometry.planeThroughPt3D`. -/
theorem planeThroughPt3D_def (v : S2) (P : E3) :
    planeThroughPt3D v P = planeSubspace3D v ⟪(v : E3), P⟫_ℝ := by unfold planeThroughPt3D; rfl

/-- Membership characterization for `planeThroughPt3D v P`. -/
@[simp, grind =]
theorem mem_planeThroughPt3D_iff {v : S2} {P x : E3} :
    x ∈ planeThroughPt3D v P ↔ ⟪(v : E3), x⟫_ℝ = ⟪(v : E3), P⟫_ℝ := by
  rw [planeThroughPt3D_def, mem_planeSubspace3D_iff]

/-- Every basepoint `P` lies in `planeThroughPt3D v P`. -/
theorem self_mem_planeThroughPt3D (v : S2) (P : E3) : P ∈ planeThroughPt3D v P :=
  mem_planeThroughPt3D_iff.mpr rfl

/-- Antipodal invariance of `planeThroughPt3D`. -/
@[simp, grind =]
theorem planeThroughPt3D_neg (v : S2) (P : E3) :
    planeThroughPt3D (-v) P = planeThroughPt3D v P := by
  rw [planeThroughPt3D_def, planeThroughPt3D_def]
  change planeSubspace3D (-v) ⟪-(v : E3), P⟫_ℝ = planeSubspace3D v ⟪(v : E3), P⟫_ℝ
  rw [inner_neg_left, planeSubspace3D_neg]

private lemma ae_greatCircle_ne_zero (u : S2) :
    ∀ᵐ v : S2 ∂(volume : Measure E3).toSphere, ⟪(u : E3), (v : E3)⟫_ℝ ≠ 0 := by
  rw [ae_iff]; simp only [not_not]
  let S : Set S2 := {v : S2 | ⟪(u : E3), (v : E3)⟫_ℝ = 0}
  have hS : MeasurableSet S :=
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  rw [← lintegral_indicator_one hS, Metric.lintegral_toSphere_eq_lintegral_polar
    (by rw [finrank_euclideanSpace_fin]; omega) u (measurable_one.indicator hS)]
  have hm : Measurable fun p : sphere (0 : (ℝ ∙ (u : E3))ᗮ) 1 × ℝ ↦
      ENNReal.ofReal (Real.sin p.2 ^ (Module.finrank ℝ E3 - 2)) *
        S.indicator (1 : S2 → ℝ≥0∞) (Metric.polarSphere u p) :=
    ((Real.continuous_sin.pow _).measurable.comp measurable_snd).ennreal_ofReal.mul
      ((measurable_one.indicator hS).comp (Metric.continuous_polarSphere u).measurable)
  refine (lintegral_eq_zero_iff' (hm.lintegral_prod_right'
    (ν := volume.restrict (Set.Ioo 0 Real.pi))).aemeasurable).mpr (ae_of_all _ fun θ ↦
    (lintegral_eq_zero_iff' (hm.comp ((measurable_const (a := θ)).prodMk
      measurable_id)).aemeasurable).mpr ?_)
  have hne : ∀ᵐ α ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi), α ≠ Real.pi / 2 :=
    ae_iff.mpr <| measure_mono_null (fun α hα ↦ by simpa [Set.mem_ofPred_eq] using hα)
      (le_antisymm ((Measure.restrict_le_self {Real.pi / 2}).trans_eq Real.volume_singleton) bot_le)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with α hα hα_ne
  have hnot : Metric.polarSphere u (θ, α) ∉ S := fun hm ↦ hα_ne <| Real.strictAntiOn_cos.injOn
    ⟨hα.1.le, hα.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ (by
      change ⟪(u : E3), (Metric.polarSphere u (θ, α) : E3)⟫_ℝ = 0 at hm
      rw [real_inner_comm, Metric.inner_polarSphere_self] at hm; simpa [Real.cos_pi_div_two])
  change ENNReal.ofReal (Real.sin α ^ (Module.finrank ℝ E3 - 2)) *
    S.indicator (1 : S2 → ℝ≥0∞) (Metric.polarSphere u (θ, α)) = 0
  rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma toSphere_measure_singleton_eq_zero (u₀ : S2) :
    (volume : Measure E3).toSphere ({u₀} : Set S2) = 0 := by
  have hne := ae_greatCircle_ne_zero ⟨(Geometry.Sphere.orthBasisFrame u₀ 0 : E3),
    mem_sphere_zero_iff_norm.mpr (Geometry.Sphere.norm_coe_orthBasisFrame u₀ 0)⟩
  rw [ae_iff] at hne; refine measure_mono_null (fun v hv ↦ ?_) hne
  rw [Set.mem_singleton_iff] at hv; subst hv
  simp [real_inner_comm, Geometry.Sphere.inner_coe_orthBasisFrame]

/-! ### Section 2: Spherical Inner-Product and Determinant Evaluations -/

private lemma isFiniteMeasure_toSphere_fin3 : IsFiniteMeasure ((volume : Measure E3).toSphere) :=
  ⟨by rw [InnerProductGeometry.toSphere_volume_univ_fin3]; exact ENNReal.ofReal_lt_top⟩

private lemma continuous_tripleProd3_val : Continuous fun q : S2 × S2 × S2 ↦
    Geometry.Sphere.tripleProd3 (q.1 : E3) (q.2.1 : E3) (q.2.2 : E3) := by
  simp_rw [Geometry.Sphere.tripleProd3_def]
  exact (continuous_subtype_val.comp continuous_fst).inner (Geometry.Sphere.continuous_cross3.comp
    ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      (continuous_subtype_val.comp continuous_snd.snd)))

private lemma measurable_tripleProd3_val {α : Type*} [MeasurableSpace α]
    {v₁ v₂ v₃ : α → S2} (h₁ : Measurable v₁) (h₂ : Measurable v₂) (h₃ : Measurable v₃) :
    Measurable fun a ↦ Geometry.Sphere.tripleProd3 (v₁ a : E3) (v₂ a : E3) (v₃ a : E3) := by
  simp_rw [Geometry.Sphere.tripleProd3_def]
  exact continuous_inner.measurable.comp ((continuous_subtype_val.measurable.comp h₁).prodMk
    (Geometry.Sphere.continuous_cross3.measurable.comp ((continuous_subtype_val.measurable.comp
      h₂).prodMk (continuous_subtype_val.measurable.comp h₃))))

private lemma measurable_inner_val_prod {α : Type*} [MeasurableSpace α] {u : α → S2}
    (hu : Measurable u) {P : α → E3} (hP : Measurable P) : Measurable fun a ↦ ⟪(u a : E3), P a⟫_ℝ :=
  continuous_inner.measurable.comp ((continuous_subtype_val.measurable.comp hu).prodMk hP)

/-- For every fixed unit vector `u : S2`, the spherical integral of `|⟪u, v⟫|` equals `2 * π`. -/
theorem integral_sphere_abs_inner_fin3 (u : S2) :
    ∫ v : S2, |⟪(u : E3), (v : E3)⟫_ℝ| ∂(volume : Measure E3).toSphere = 2 * Real.pi := by
  have h := ConvexBody.integral_sphere_abs_inner_eq_two_mul_unitBall_volume (E := E3)
    (mem_sphere_zero_iff_norm.mp u.2)
  rw [show (fun v : S2 ↦ |⟪(u : E3), (v : E3)⟫_ℝ|) = fun v : S2 ↦ |⟪(v : E3), (u : E3)⟫_ℝ|
    from funext fun v ↦ by rw [real_inner_comm], h, show ((Module.finrank ℝ E3 - 1 : ℕ) : ℝ) / 2
    = 1 by rw [finrank_euclideanSpace_fin]; norm_num, Real.rpow_one, Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one, mul_one, div_one]

/-- Spherical integral of `‖cross3 v₂ v₃‖` over `S² × S²` equals `4 * π ^ 3`. -/
theorem integral_sphere_prod_norm_cross3_fin3 :
    ∫ v₂ : S2, ∫ v₃ : S2, ‖Geometry.Sphere.cross3 (v₂ : E3) (v₃ : E3)‖
        ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere = 4 * Real.pi ^ 3 := by
  let f : S2 → S2 → ℝ := fun v₂ v₃ ↦ ‖Geometry.Sphere.cross3 (v₂ : E3) (v₃ : E3)‖
  have hf : Integrable (Function.uncurry f) ((volume : Measure E3).toSphere.prod
      (volume : Measure E3).toSphere) := (by fun_prop : Continuous (Function.uncurry f)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [(Geometry.Sphere.integral_sphere_prod_eq_integral_equator hf).2]
  have hinner (u : S2) : ∫ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      ∫ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi), |Real.sin (θ₂ - θ₁)| *
        f (Geometry.Sphere.equatorVec u θ₁) (Geometry.Sphere.equatorVec u θ₂) =
          2 * Real.pi ^ 2 := by
    simp_rw [show ∀ θ₁ θ₂ : ℝ, |Real.sin (θ₂ - θ₁)| * f (Geometry.Sphere.equatorVec u θ₁)
      (Geometry.Sphere.equatorVec u θ₂) = Real.sin (θ₂ - θ₁) ^ 2 from fun θ₁ θ₂ ↦ by
      dsimp only [f]; rw [Geometry.Sphere.norm_cross3_equatorVec, ← sq, sq_abs]]
    have heval := Geometry.Sphere.integral_Ioo_sin_sub_sq 0 Real.two_pi_pos.le
    rw [zero_add, Real.sin_two_pi, zero_pow two_ne_zero, sub_zero] at heval; rw [heval]; ring
  simp_rw [hinner, integral_const, smul_eq_mul, Measure.real,
    InnerProductGeometry.toSphere_volume_univ_fin3_toReal]; ring

/-- Triple-sphere determinant evaluation:
`∫ v₁, ∫ v₂, ∫ v₃, |tripleProd3 v₁ v₂ v₃| = 8 * π ^ 4`. -/
theorem integral_sphere_triple_abs_det_fin3 :
    ∫ v₁ : S2, ∫ v₂ : S2, ∫ v₃ : S2, |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3)|
        ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere
        ∂(volume : Measure E3).toSphere = 8 * Real.pi ^ 4 := by
  let σ : Measure S2 := (volume : Measure E3).toSphere; have := isFiniteMeasure_toSphere_fin3
  have hint : Integrable (fun p : S2 × S2 × S2 ↦ |Geometry.Sphere.tripleProd3 (p.1 : E3)
      (p.2.1 : E3) (p.2.2 : E3)|) (σ.prod (σ.prod σ)) := continuous_tripleProd3_val.abs
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap : ∫ v₁ : S2, ∫ v₂ : S2, ∫ v₃ : S2, |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3)
        (v₃ : E3)| ∂σ ∂σ ∂σ = ∫ v₂ : S2, ∫ v₃ : S2, ∫ v₁ : S2,
        |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3)| ∂σ ∂σ ∂σ := by
    have h1 : ∫ v₁ : S2, ∫ v₂ : S2, ∫ v₃ : S2, |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3)
          (v₃ : E3)| ∂σ ∂σ ∂σ = ∫ p : S2 × S2 × S2, |Geometry.Sphere.tripleProd3 (p.1 : E3)
          (p.2.1 : E3) (p.2.2 : E3)| ∂(σ.prod (σ.prod σ)) := by
      rw [integral_prod _ hint]
      exact integral_congr_ae (hint.prod_right_ae.mono fun _ hv₁ ↦ (integral_prod _ hv₁).symm)
    exact h1.trans <| (integral_prod_symm _ hint).trans
      (integral_prod _ hint.swap.integral_prod_left)
  have hv₁_eval (v₂ v₃ : S2) : ∫ v₁ : S2, |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3)
        (v₃ : E3)| ∂σ = 2 * Real.pi * ‖Geometry.Sphere.cross3 (v₂ : E3) (v₃ : E3)‖ := by
    let w : E3 := Geometry.Sphere.cross3 (v₂ : E3) (v₃ : E3)
    change ∫ v₁ : S2, |⟪(v₁ : E3), w⟫_ℝ| ∂σ = 2 * Real.pi * ‖w‖
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let w0 : S2 := ⟨‖w‖⁻¹ • w, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']⟩
      have hcongr (v₁ : S2) : |⟪(v₁ : E3), w⟫_ℝ| = ‖w‖ * |⟪(w0 : E3), (v₁ : E3)⟫_ℝ| := by
        rw [real_inner_comm, show (w0 : E3) = ‖w‖⁻¹ • w from rfl, real_inner_smul_left,
          abs_mul, abs_inv, abs_of_pos hwn, ← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul]
      rw [show (fun v₁ : S2 ↦ |⟪(v₁ : E3), w⟫_ℝ|) = fun v₁ : S2 ↦ ‖w‖ * |⟪(w0 : E3), (v₁ : E3)⟫_ℝ|
        from funext hcongr, integral_const_mul, integral_sphere_abs_inner_fin3 w0]; ring
  rw [hswap]; simp_rw [hv₁_eval, integral_const_mul]
  dsimp only [σ]; rw [integral_sphere_prod_norm_cross3_fin3]; ring

/-! ### Section 3: Bochner-to-Lebesgue Kinematic Conversion Helpers -/

private lemma integral_toReal_of_lintegral_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {g : α → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_fin : ∫⁻ x, g x ∂μ ≠ ⊤) (hf_eq : ∀ᵐ x ∂μ, f x = (g x).toReal) :
    ∫ x, f x ∂μ = (∫⁻ x, g x ∂μ).toReal := by
  rw [integral_congr_ae hf_eq, integral_toReal hg_meas.aemeasurable (ae_lt_top hg_meas hg_fin)]

private lemma integral_lintegral_toReal_step {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {F : α → β → ℝ} {G : α → β → ℝ≥0∞}
    (hG_meas : Measurable fun p : α × β ↦ G p.1 p.2) (hfin : (∫⁻ a, ∫⁻ b, G a b ∂ν ∂μ) ≠ ⊤)
    (hinner : ∀ᵐ a ∂μ, (∫⁻ b, G a b ∂ν) ≠ ⊤ → ∫ b, F a b ∂ν = (∫⁻ b, G a b ∂ν).toReal) :
    ∫ a : α, ∫ b : β, F a b ∂ν ∂μ = (∫⁻ a : α, ∫⁻ b : β, G a b ∂ν ∂μ).toReal :=
  integral_toReal_of_lintegral_ne_top (hG_meas.lintegral_prod_right' (ν := ν)) hfin
    (by filter_upwards [ae_lt_top (hG_meas.lintegral_prod_right' (ν := ν)) hfin, hinner]
        with a hlt heq; exact heq hlt.ne)

private lemma integral_lintegral_s2_sq {μ : Measure E3} (H : E3 → S2 → S2 → ℝ)
    (hH_nn : ∀ P u v, 0 ≤ H P u v) (hH_meas : Measurable fun p : (E3 × S2) × S2 ↦ H p.1.1 p.1.2 p.2)
    (hfin : (∫⁻ P, ∫⁻ u, ∫⁻ v, ENNReal.ofReal (H P u v)
      ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere ∂μ) ≠ ⊤) :
    ∫ P, ∫ u, ∫ v, H P u v ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere ∂μ =
      (∫⁻ P, ∫⁻ u, ∫⁻ v, ENNReal.ofReal (H P u v)
        ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere ∂μ).toReal := by
  let σ : Measure S2 := (volume : Measure E3).toSphere; have := isFiniteMeasure_toSphere_fin3
  refine integral_lintegral_toReal_step (ν := σ)
    (hH_meas.ennreal_ofReal.lintegral_prod_right' (ν := σ)) hfin (ae_of_all _ fun P hP_fin ↦ ?_)
  have hPm : Measurable fun p : S2 × S2 ↦ H P p.1 p.2 :=
    hH_meas.comp (((measurable_const (a := P)).prodMk measurable_fst).prodMk measurable_snd)
  exact integral_lintegral_toReal_step (ν := σ) hPm.ennreal_ofReal hP_fin (ae_of_all _ fun u _ ↦
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v ↦ hH_nn P u v)
      (hPm.comp ((measurable_const (a := u)).prodMk measurable_id)).aestronglyMeasurable)

private lemma toReal_inv_two : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num

private lemma planeLIntegral3D_measurable {α : Type*} [MeasurableSpace α]
    {f : α → AffineSubspace ℝ E3 → ℝ≥0∞}
    (hf : Measurable fun p : α × S2 × ℝ ↦ f p.1 (planeSubspace3D p.2.1 p.2.2)) :
    Measurable fun a : α ↦ planeLIntegral3D (f a) := by
  simp_rw [planeLIntegral3D_def]
  exact measurable_const.mul (((hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
    measurable_snd))).lintegral_prod_right' (ν := volume)).lintegral_prod_right'
      (ν := (volume : Measure E3).toSphere))

private lemma planeIntegral3D_eq_toReal_of_ae {f : AffineSubspace ℝ E3 → ℝ}
    {g : AffineSubspace ℝ E3 → ℝ≥0∞}
    (hg_meas : Measurable fun p : S2 × ℝ ↦ g (planeSubspace3D p.1 p.2))
    (hg_fin : planeLIntegral3D g ≠ ⊤)
    (h_ae : ∀ᵐ v : S2 ∂(volume : Measure E3).toSphere, ∀ᵐ t : ℝ ∂volume,
      g (planeSubspace3D v t) ≠ ⊤ → f (planeSubspace3D v t) = (g (planeSubspace3D v t)).toReal) :
    planeIntegral3D f = (planeLIntegral3D g).toReal := by
  have hfin_v : (∫⁻ v : S2, ∫⁻ t : ℝ, g (planeSubspace3D v t) ∂volume
      ∂(volume : Measure E3).toSphere) ≠ ⊤ :=
    fun htop ↦ hg_fin (by rw [planeLIntegral3D_def, htop, ENNReal.mul_top (by norm_num)])
  rw [planeIntegral3D_def, planeLIntegral3D_def, ENNReal.toReal_mul, toReal_inv_two]
  congr 1; refine integral_lintegral_toReal_step (ν := volume) hg_meas hfin_v ?_
  filter_upwards [h_ae] with v hv hv_fin
  have hm_t := hg_meas.comp ((measurable_const (a := v)).prodMk measurable_id)
  refine integral_toReal_of_lintegral_ne_top hm_t hv_fin ?_
  filter_upwards [ae_lt_top hm_t hv_fin, hv] with t ht_lt ht_eq; exact ht_eq ht_lt.ne

private lemma integral_ball_three_one_real :
    volume.real (ConvexBody.closedBall (0 : E3) 1 zero_le_one : Set E3) = 4 / 3 * Real.pi := by
  rw [Measure.real, ConvexBody.coe_closedBall (0 : E3) 1 zero_le_one,
    Measure.addHaar_closedBall_eq_addHaar_ball, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]; ring

/-! ### Section 4: Line–Plane Kinematic Jacobian (Blaschke–Santaló) -/

private lemma lintegral_line_plane_fixed_dir {u v : S2} (huv : ⟪(u : E3), (v : E3)⟫_ℝ ≠ 0)
    {g : E3 → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ y : (ℝ ∙ (u : E3))ᗮ, ∫⁻ t : ℝ, g (y : E3) t ∂volume ∂volume =
      ENNReal.ofReal |⟪(u : E3), (v : E3)⟫_ℝ| *
        ∫⁻ P : E3, g ((ℝ ∙ (u : E3))ᗮ.starProjection P) ⟪(v : E3), P⟫_ℝ ∂volume := by
  have hmeasP : Measurable fun P : E3 ↦ g ((ℝ ∙ (u : E3))ᗮ.starProjection P) ⟪(v : E3), P⟫_ℝ :=
    hg.comp ((ℝ ∙ (u : E3))ᗮ.starProjection.continuous.measurable.prodMk
      (continuous_const.inner continuous_id).measurable)
  rw [TauCeti.lintegral_eq_lintegral_lintegral_line (u : E3) (mem_sphere_zero_iff_norm.mp u.2)
    hmeasP.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  have hproj (s : ℝ) : (ℝ ∙ (u : E3))ᗮ.starProjection ((y : E3) + s • (u : E3)) = (y : E3) := by
    rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.2,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
  have hinner (s : ℝ) : ⟪(v : E3), (y : E3) + s • (u : E3)⟫_ℝ =
      ⟪(v : E3), (y : E3)⟫_ℝ + ⟪(u : E3), (v : E3)⟫_ℝ * s := by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm (v : E3) (u : E3), mul_comm]
  simp_rw [hproj, hinner]; let c : ℝ := ⟪(u : E3), (v : E3)⟫_ℝ
  let h : ℝ → ℝ≥0∞ := fun t ↦ g (y : E3) (⟪(v : E3), (y : E3)⟫_ℝ + t)
  have hlint := @lintegral_map ℝ ℝ _ _ volume h (fun s : ℝ ↦ c * s)
    ((hg.comp (measurable_const.prodMk measurable_id)).comp (measurable_const.add measurable_id))
    (measurable_const.mul measurable_id)
  rw [show Measure.map (fun s : ℝ ↦ c * s) (volume : Measure ℝ) = ENNReal.ofReal |c⁻¹| •
      (volume : Measure ℝ) by simpa [Module.finrank_self, pow_one, smul_eq_mul] using
      Measure.map_addHaar_smul (volume : Measure ℝ) huv, lintegral_smul_measure, smul_eq_mul]
    at hlint
  calc ∫⁻ t : ℝ, g (y : E3) t ∂volume
      = ∫⁻ t : ℝ, h t ∂volume := (lintegral_add_left_eq_self (g (y : E3)) _).symm
    _ = ENNReal.ofReal |c| * ∫⁻ s : ℝ, h (c * s) ∂volume := by
        rw [← hlint, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
          mul_inv_cancel₀ huv, abs_one, ENNReal.ofReal_one, one_mul]

private lemma linePlaneIntegrand_measurable {Ψ : AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → ℝ≥0∞}
    (hΨ : Measurable fun p : (S2 × E3) × (S2 × ℝ) ↦
      Ψ (lineSubspace3D p.1.1 p.1.2) (planeSubspace3D p.2.1 p.2.2)) :
    Measurable fun p : (S2 × S2) × E3 ↦ ENNReal.ofReal |⟪(p.1.1 : E3), (p.1.2 : E3)⟫_ℝ| *
        Ψ (lineSubspace3D p.1.1 p.2) (planeThroughPt3D p.1.2 p.2) := by
  simp_rw [planeThroughPt3D_def]
  exact (continuous_abs.measurable.comp (measurable_inner_val_prod measurable_fst.fst
    (continuous_subtype_val.measurable.comp measurable_fst.snd))).ennreal_ofReal.mul
    (hΨ.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk (measurable_fst.snd.prodMk
      (measurable_inner_val_prod measurable_fst.snd measurable_snd))))

private lemma lintegral_line_plane_outer_u {Ψ : AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → ℝ≥0∞}
    (hΨ : Measurable fun p : (S2 × E3) × (S2 × ℝ) ↦
      Ψ (lineSubspace3D p.1.1 p.1.2) (planeSubspace3D p.2.1 p.2.2)) (u : S2) :
    (∫⁻ y : (ℝ ∙ (u : E3))ᗮ, planeLIntegral3D (fun E ↦ Ψ (lineSubspace3D u (y : E3)) E) ∂volume) =
      (1 / 2 : ℝ≥0∞) * ∫⁻ v : S2, ENNReal.ofReal |⟪(u : E3), (v : E3)⟫_ℝ| *
        ∫⁻ P : E3, Ψ (lineSubspace3D u P) (planeThroughPt3D v P) ∂volume
          ∂(volume : Measure E3).toSphere := by
  have := isFiniteMeasure_toSphere_fin3; simp_rw [planeLIntegral3D_def]
  rw [lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by norm_num)]; congr 1
  have hm : Measurable fun q : ((ℝ ∙ (u : E3))ᗮ × S2) × ℝ ↦
      Ψ (lineSubspace3D u (q.1.1 : E3)) (planeSubspace3D q.1.2 q.2) :=
    hΨ.comp ((measurable_const.prodMk (continuous_subtype_val.measurable.comp
      measurable_fst.fst)).prodMk (measurable_fst.snd.prodMk measurable_snd))
  rw [lintegral_lintegral_swap hm.lintegral_prod_right'.aemeasurable]; refine lintegral_congr_ae ?_
  filter_upwards [ae_greatCircle_ne_zero u] with v huv
  have hgv : Measurable (Function.uncurry fun (y : E3) (t : ℝ) ↦
      Ψ (lineSubspace3D u y) (planeSubspace3D v t)) := hΨ.comp
    ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  rw [lintegral_line_plane_fixed_dir huv hgv]
  exact congrArg _ (lintegral_congr fun P ↦ by rw [lineSubspace3D_starProjection_orth,
    planeThroughPt3D_def])

/-- **Blaschke–Santaló line–plane kinematic Jacobian (lower Lebesgue integral)**:
`lineLIntegral3D (fun G ↦ planeLIntegral3D (fun E ↦ Φ G E)) =`
`(1 / 4) * ∫⁻ P, ∫⁻ u, ∫⁻ v, |⟪u, v⟫| * Φ (lineSubspace3D u P) (planeThroughPt3D v P)`. -/
theorem lintegral_line_plane_kinematic
    {Φ : AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → ℝ≥0∞}
    (hΦ : Measurable fun p : (S2 × E3) × (S2 × ℝ) ↦
      Φ (lineSubspace3D p.1.1 p.1.2) (planeSubspace3D p.2.1 p.2.2)) :
    lineLIntegral3D (fun G ↦ planeLIntegral3D (fun E ↦ Φ G E)) =
      (1 / 4 : ℝ≥0∞) * ∫⁻ P : E3, ∫⁻ u : S2, ∫⁻ v : S2,
        ENNReal.ofReal |⟪(u : E3), (v : E3)⟫_ℝ| * Φ (lineSubspace3D u P) (planeThroughPt3D v P)
            ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere ∂volume := by
  let σ : Measure S2 := (volume : Measure E3).toSphere; have := isFiniteMeasure_toSphere_fin3
  have h14 : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) := by
    rw [one_div, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  rw [lineLIntegral3D_def]; simp_rw [lintegral_line_plane_outer_u hΦ]
  rw [lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by norm_num), ← mul_assoc, h14]; congr 1
  have hmeas_uvP := linePlaneIntegrand_measurable hΦ
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hswap_u (u : S2) :
      (∫⁻ v : S2, ∫⁻ P : E3, ENNReal.ofReal |⟪(u : E3), (v : E3)⟫_ℝ| *
        Φ (lineSubspace3D u P) (planeThroughPt3D v P) ∂volume ∂σ) =
      ∫⁻ P : E3, ∫⁻ v : S2, ENNReal.ofReal |⟪(u : E3), (v : E3)⟫_ℝ| *
        Φ (lineSubspace3D u P) (planeThroughPt3D v P) ∂σ ∂volume :=
    lintegral_lintegral_swap (hmeas_uvP.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  refine (lintegral_congr hswap_u).trans (lintegral_lintegral_swap ((hmeas_uvP.comp
    ((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)).lintegral_prod_right').aemeasurable)

/-- **Blaschke–Santaló line–plane kinematic Jacobian (nonnegative Bochner integral)**:
for measurable nonnegative `Φ` with finite double kinematic integral, the Bochner-integral
identity matches `lintegral_line_plane_kinematic`. -/
theorem integral_line_plane_kinematic
    {Φ : AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → ℝ} (hΦ_nn : ∀ G E, 0 ≤ Φ G E)
    (hΦ_meas : Measurable fun p : (S2 × E3) × (S2 × ℝ) ↦
      Φ (lineSubspace3D p.1.1 p.1.2) (planeSubspace3D p.2.1 p.2.2))
    (hfin : lineLIntegral3D (fun G ↦ planeLIntegral3D (fun E ↦ ENNReal.ofReal (Φ G E))) ≠ ⊤) :
    lineIntegral3D (fun G ↦ planeIntegral3D (fun E ↦ Φ G E)) =
      (1 / 4 : ℝ) * ∫ P : E3, ∫ u : S2, ∫ v : S2,
        |⟪(u : E3), (v : E3)⟫_ℝ| * Φ (lineSubspace3D u P) (planeThroughPt3D v P)
          ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere ∂volume := by
  let σ : Measure S2 := (volume : Measure E3).toSphere; have := isFiniteMeasure_toSphere_fin3
  let Φₑ : AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → ℝ≥0∞ := fun G E ↦ ENNReal.ofReal (Φ G E)
  have hΦₑ_meas : Measurable fun p : (S2 × E3) × (S2 × ℝ) ↦
      Φₑ (lineSubspace3D p.1.1 p.1.2) (planeSubspace3D p.2.1 p.2.2) := hΦ_meas.ennreal_ofReal
  have hkin := lintegral_line_plane_kinematic (Φ := Φₑ) hΦₑ_meas
  have hfin_u : (∫⁻ u : S2, ∫⁻ y : (ℝ ∙ (u : E3))ᗮ,
      planeLIntegral3D (fun E ↦ Φₑ (lineSubspace3D u (y : E3)) E) ∂volume ∂σ) ≠ ⊤ :=
    fun htop ↦ hfin (by rw [lineLIntegral3D_def, htop, ENNReal.mul_top (by norm_num)])
  have hmeas_uy (u : S2) : Measurable fun y : (ℝ ∙ (u : E3))ᗮ ↦
      planeLIntegral3D (fun E ↦ Φₑ (lineSubspace3D u (y : E3)) E) := planeLIntegral3D_measurable <|
    hΦₑ_meas.comp ((measurable_const.prodMk (continuous_subtype_val.measurable.comp
      measurable_fst)).prodMk measurable_snd)
  have hmeas_u : Measurable fun u : S2 ↦
      ∫⁻ y : (ℝ ∙ (u : E3))ᗮ, planeLIntegral3D (fun E ↦ Φₑ (lineSubspace3D u (y : E3)) E) := by
    simp_rw [lintegral_line_plane_outer_u hΦₑ_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact measurable_const.mul ((linePlaneIntegrand_measurable hΦₑ_meas).comp
      ((measurable_fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd)
      ).lintegral_prod_right'.lintegral_prod_right'
  have hLHS : lineIntegral3D (fun G ↦ planeIntegral3D (fun E ↦ Φ G E)) =
      (lineLIntegral3D (fun G ↦ planeLIntegral3D (fun E ↦ Φₑ G E))).toReal := by
    rw [lineIntegral3D_def, lineLIntegral3D_def, ENNReal.toReal_mul, toReal_inv_two]; congr 1
    refine integral_toReal_of_lintegral_ne_top hmeas_u hfin_u ?_
    filter_upwards [ae_lt_top hmeas_u hfin_u] with u hu_lt
    refine integral_toReal_of_lintegral_ne_top (hmeas_uy u) hu_lt.ne ?_
    filter_upwards [ae_lt_top (hmeas_uy u) hu_lt.ne] with y hy_lt
    exact planeIntegral3D_eq_toReal_of_ae (hΦₑ_meas.comp ((measurable_const (a := (u,
      (y : E3)))).prodMk measurable_id)) hy_lt.ne (ae_of_all _ fun _ ↦ ae_of_all _ fun _ _ ↦
      (ENNReal.toReal_ofReal (hΦ_nn _ _)).symm)
  let H : E3 → S2 → S2 → ℝ := fun P u v ↦
    |⟪(u : E3), (v : E3)⟫_ℝ| * Φ (lineSubspace3D u P) (planeThroughPt3D v P)
  have hH_ofReal (P : E3) (u v : S2) : ENNReal.ofReal (H P u v) =
      ENNReal.ofReal |⟪(u : E3), (v : E3)⟫_ℝ| * Φₑ (lineSubspace3D u P) (planeThroughPt3D v P) :=
    ENNReal.ofReal_mul (abs_nonneg _)
  have hH_meas : Measurable fun p : (E3 × S2) × S2 ↦ H p.1.1 p.1.2 p.2 :=
    (continuous_abs.measurable.comp (measurable_inner_val_prod measurable_fst.snd
      (continuous_subtype_val.measurable.comp measurable_snd))).mul <| by
      simp_rw [planeThroughPt3D_def]; exact hΦ_meas.comp ((measurable_fst.snd.prodMk
        measurable_fst.fst).prodMk (measurable_snd.prodMk
        (measurable_inner_val_prod measurable_snd measurable_fst.fst)))
  have hRHS : (1 / 4 : ℝ) * ∫ P : E3, ∫ u : S2, ∫ v : S2, H P u v ∂σ ∂σ ∂volume =
      ((1 / 4 : ℝ≥0∞) * ∫⁻ P : E3, ∫⁻ u : S2, ∫⁻ v : S2,
        ENNReal.ofReal (H P u v) ∂σ ∂σ ∂volume).toReal := by
    rw [ENNReal.toReal_mul, show (1 / 4 : ℝ≥0∞).toReal = (1 / 4 : ℝ) by norm_num]; congr 1
    exact integral_lintegral_s2_sq H (fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (hΦ_nn _ _)) hH_meas
      (by simp_rw [hH_ofReal]; exact fun h ↦ hfin <| by rw [hkin, h, ENNReal.mul_top (by norm_num)])
  simp_rw [hH_ofReal] at hRHS; rw [hLHS, hRHS, hkin]

/-! ### Section 5: Triple-Plane Kinematic Jacobian (Blaschke–Santaló) -/

private lemma lintegral_plane_triple_fixed_normals {v₁ v₂ v₃ : S2}
    (hdet : Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3) ≠ 0)
    {g : ℝ → ℝ → ℝ → ℝ≥0∞} (hg : Measurable fun t : ℝ × ℝ × ℝ ↦ g t.1 t.2.1 t.2.2) :
    ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ∫⁻ t₃ : ℝ, g t₁ t₂ t₃ ∂volume ∂volume ∂volume =
      ENNReal.ofReal |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3)| *
        ∫⁻ P : E3, g ⟪(v₁ : E3), P⟫_ℝ ⟪(v₂ : E3), P⟫_ℝ ⟪(v₃ : E3), P⟫_ℝ ∂volume := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![(v₁ : E3).ofLp, (v₂ : E3).ofLp, (v₃ : E3).ofLp]
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hM_det : M.det = Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3) :=
    (Geometry.Sphere.tripleProd3_eq_det (v₁ : E3) (v₂ : E3) (v₃ : E3)).symm
  have hL_det : LinearMap.det L ≠ 0 := by rw [LinearMap.det_toLin', hM_det]; exact hdet
  have hL_apply (x : Fin 3 → ℝ) : L x = ![⟪(v₁ : E3), WithLp.toLp 2 x⟫_ℝ,
      ⟪(v₂ : E3), WithLp.toLp 2 x⟫_ℝ, ⟪(v₃ : E3), WithLp.toLp 2 x⟫_ℝ] := by
    ext i; have hdot (v : S2) : ∑ j : Fin 3, (v : E3).ofLp j * x j =
        ⟪(v : E3), WithLp.toLp 2 x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    fin_cases i <;> simpa [L, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using hdot _
  let e3 : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ × ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ)
    0).trans ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
  have he3_mp : MeasurePreserving e3 volume (volume.prod (volume.prod volume)) :=
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
  let G : (Fin 3 → ℝ) → ℝ≥0∞ := fun t ↦ g (t 0) (t 1) (t 2)
  have h1 : (∫⁻ b : ℝ × ℝ × ℝ, g b.1 b.2.1 b.2.2 ∂volume.prod (volume.prod volume)) =
      ∫⁻ t : Fin 3 → ℝ, G t ∂volume := by
    rw [← he3_mp.lintegral_comp_emb e3.measurableEmbedding]; rfl
  have hLHS : ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ∫⁻ t₃ : ℝ, g t₁ t₂ t₃ ∂volume ∂volume ∂volume =
      ∫⁻ t : Fin 3 → ℝ, G t ∂volume := by
    refine ((lintegral_congr fun t₁ ↦ (lintegral_prod (fun p : ℝ × ℝ ↦ g t₁ p.1 p.2)
      (hg.comp ((measurable_const (a := t₁)).prodMk measurable_id)).aemeasurable).symm).trans
      (lintegral_prod (fun b : ℝ × ℝ × ℝ ↦ g b.1 b.2.1 b.2.2) hg.aemeasurable).symm).trans h1
  have hlint_map := @lintegral_map (Fin 3 → ℝ) (Fin 3 → ℝ) _ _ volume G L
    (hg.comp e3.measurable) L.continuous_of_finiteDimensional.measurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin 3 → ℝ))) hL_det,
    lintegral_smul_measure, smul_eq_mul] at hlint_map
  have hP_meas : Measurable fun P : E3 ↦ g ⟪(v₁ : E3), P⟫_ℝ ⟪(v₂ : E3), P⟫_ℝ ⟪(v₃ : E3), P⟫_ℝ :=
    hg.comp ((continuous_const.inner continuous_id).measurable.prodMk
      ((continuous_const.inner continuous_id).measurable.prodMk
        (continuous_const.inner continuous_id).measurable))
  rw [hLHS, show ∫⁻ t : Fin 3 → ℝ, G t ∂volume = ENNReal.ofReal |LinearMap.det L| *
      ∫⁻ x : Fin 3 → ℝ, G (L x) ∂volume from by rw [← hlint_map, ← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hL_det, abs_one,
      ENNReal.ofReal_one, one_mul], LinearMap.det_toLin', hM_det,
    ← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hP_meas]
  exact congrArg (ENNReal.ofReal |Geometry.Sphere.tripleProd3 _ _ _| * ·)
    (lintegral_congr fun x ↦ by dsimp only [G]; rw [hL_apply x]; rfl)

private lemma ae_tripleProd3_ne_zero : ∀ᵐ v₁ : S2 ∂(volume : Measure E3).toSphere,
    ∀ᵐ v₂ : S2 ∂(volume : Measure E3).toSphere, ∀ᵐ v₃ : S2 ∂(volume : Measure E3).toSphere,
    Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3) ≠ 0 := by
  let σ : Measure S2 := (volume : Measure E3).toSphere; have := isFiniteMeasure_toSphere_fin3
  let Z : Set (S2 × S2 × S2) :=
    {p | Geometry.Sphere.tripleProd3 (p.1 : E3) (p.2.1 : E3) (p.2.2 : E3) = 0}
  have hZ_meas : MeasurableSet Z :=
    (isClosed_eq continuous_tripleProd3_val continuous_const).measurableSet
  have hae_prod : ∀ᵐ p : S2 × S2 × S2 ∂(σ.prod (σ.prod σ)), p ∉ Z := by
    rw [ae_iff]
    have hmZ : Measurable fun p : (S2 × S2) × S2 ↦ Z.indicator (1 : S2 × S2 × S2 → ℝ≥0∞)
        (p.2, p.1) := (measurable_one.indicator hZ_meas).comp (measurable_snd.prodMk measurable_fst)
    rw [show {p : S2 × S2 × S2 | ¬ p ∉ Z} = Z by ext p; simp, ← lintegral_indicator_one hZ_meas,
      lintegral_prod_symm _ (measurable_one.indicator hZ_meas).aemeasurable,
      lintegral_prod _ hmZ.lintegral_prod_right'.aemeasurable]
    refine (lintegral_eq_zero_iff' hmZ.lintegral_prod_right'.lintegral_prod_right'.aemeasurable).mpr
      (ae_of_all _ fun v₂ ↦ (lintegral_eq_zero_iff' (hmZ.lintegral_prod_right'.comp
        ((measurable_const (a := v₂)).prodMk measurable_id)).aemeasurable).mpr ?_)
    have hv₃_p : ∀ᵐ v₃ : S2 ∂σ, v₃ ≠ v₂ :=
      ae_iff.mpr (by simpa [not_not] using toSphere_measure_singleton_eq_zero v₂)
    have hv₃_n : ∀ᵐ v₃ : S2 ∂σ, v₃ ≠ -v₂ :=
      ae_iff.mpr (by simpa [not_not] using toSphere_measure_singleton_eq_zero (-v₂))
    filter_upwards [hv₃_p, hv₃_n] with v₃ h1 h2
    set w : E3 := Geometry.Sphere.cross3 (v₂ : E3) (v₃ : E3)
    have hw0 : w ≠ 0 := fun hw ↦ by
      have hsq := Geometry.Sphere.norm_sq_cross3 (v₂ : E3) (v₃ : E3)
      rw [show Geometry.Sphere.cross3 (v₂ : E3) (v₃ : E3) = w from rfl, hw, norm_zero,
        zero_pow two_ne_zero, mem_sphere_zero_iff_norm.mp v₂.2,
        mem_sphere_zero_iff_norm.mp v₃.2] at hsq
      rcases eq_or_eq_neg_of_sq_eq_sq ⟪(v₂ : E3), (v₃ : E3)⟫_ℝ 1 (by linarith) with hpos | hneg
      · exact h1 <| Subtype.ext <| sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
          rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp v₂.2,
            mem_sphere_zero_iff_norm.mp v₃.2, real_inner_comm, hpos]; ring
      · exact h2 <| Subtype.ext <| eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <|
          sq_eq_zero_iff.mp <| by rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp v₂.2,
            mem_sphere_zero_iff_norm.mp v₃.2, real_inner_comm, hneg]; ring
    let w0 : S2 := ⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr hw0).ne']⟩
    have hsec (v₁ : S2) : Z.indicator (1 : S2 × S2 × S2 → ℝ≥0∞) (v₁, v₂, v₃) =
        {v₁ : S2 | ⟪(w0 : E3), (v₁ : E3)⟫_ℝ = 0}.indicator (1 : S2 → ℝ≥0∞) v₁ := by
      have hiff : (v₁, v₂, v₃) ∈ Z ↔ ⟪(w0 : E3), (v₁ : E3)⟫_ℝ = 0 := by
        change ⟪(v₁ : E3), w⟫_ℝ = 0 ↔ ⟪‖w‖⁻¹ • w, (v₁ : E3)⟫_ℝ = 0
        rw [real_inner_smul_left, mul_eq_zero, inv_eq_zero, norm_eq_zero,
          real_inner_comm w (v₁ : E3)]; exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hw0⟩
      by_cases hm : ⟪(w0 : E3), (v₁ : E3)⟫_ℝ = 0
      · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]; rfl
      · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]
    change (∫⁻ v₁ : S2, Z.indicator (1 : S2 × S2 × S2 → ℝ≥0∞) (v₁, v₂, v₃) ∂σ) = 0
    rw [lintegral_congr hsec, lintegral_indicator_one
      (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet]
    simpa [not_not] using ae_iff.mp (ae_greatCircle_ne_zero w0)
  rw [Measure.ae_prod_iff_ae_ae hZ_meas.compl] at hae_prod; exact hae_prod.mono fun _ hv₁ ↦
    (Measure.ae_prod_iff_ae_ae (hZ_meas.compl.preimage
      (measurable_const.prodMk measurable_id))).mp hv₁

private lemma lintegral_plane_triple_swap_lhs
    {G : (S2 × S2 × S2) → (ℝ × ℝ × ℝ) → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    (∫⁻ v₁ : S2, ∫⁻ t₁ : ℝ, ∫⁻ v₂ : S2, ∫⁻ t₂ : ℝ, ∫⁻ v₃ : S2, ∫⁻ t₃ : ℝ,
        G (v₁, v₂, v₃) (t₁, t₂, t₃) ∂volume ∂(volume : Measure E3).toSphere
          ∂volume ∂(volume : Measure E3).toSphere ∂volume ∂(volume : Measure E3).toSphere) =
      ∫⁻ v₁ : S2, ∫⁻ v₂ : S2, ∫⁻ v₃ : S2, ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ∫⁻ t₃ : ℝ,
        G (v₁, v₂, v₃) (t₁, t₂, t₃) ∂volume ∂volume ∂volume ∂(volume : Measure E3).toSphere
          ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere := by
  let σ : Measure S2 := (volume : Measure E3).toSphere; have := isFiniteMeasure_toSphere_fin3
  rw [lintegral_congr fun v₁ ↦ lintegral_congr fun t₁ ↦ lintegral_congr fun v₂ ↦
    lintegral_lintegral_swap (hG.comp (((measurable_const (a := v₁)).prodMk ((measurable_const
      (a := v₂)).prodMk measurable_fst.snd)).prodMk ((measurable_const (a := t₁)).prodMk
      (measurable_fst.fst.prodMk measurable_snd)))).lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun v₁ ↦ (lintegral_lintegral_swap ((hG.comp (((measurable_const
    (a := v₁)).prodMk (measurable_fst.fst.fst.snd.prodMk measurable_fst.fst.snd)).prodMk
    (measurable_fst.fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    ).lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right').aemeasurable).trans
    (lintegral_congr fun v₂ ↦ lintegral_lintegral_swap (hG.comp (((measurable_const
      (a := v₁)).prodMk ((measurable_const (a := v₂)).prodMk measurable_fst.fst.snd)).prodMk
      (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
      ).lintegral_prod_right'.lintegral_prod_right'.aemeasurable)

private lemma lintegral_plane_triple_swap_rhs {K : S2 → S2 → S2 → E3 → ℝ≥0∞}
    (hK : Measurable fun q : ((S2 × S2) × S2) × E3 ↦ K q.1.1.1 q.1.1.2 q.1.2 q.2) :
    (∫⁻ v₁ : S2, ∫⁻ v₂ : S2, ∫⁻ v₃ : S2, ∫⁻ P : E3, K v₁ v₂ v₃ P ∂volume
        ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere
        ∂(volume : Measure E3).toSphere) =
      ∫⁻ P : E3, ∫⁻ v₁ : S2, ∫⁻ v₂ : S2, ∫⁻ v₃ : S2, K v₁ v₂ v₃ P
        ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere
        ∂(volume : Measure E3).toSphere ∂volume := by
  let σ : Measure S2 := (volume : Measure E3).toSphere; have := isFiniteMeasure_toSphere_fin3
  rw [lintegral_congr fun v₁ ↦ lintegral_congr fun v₂ ↦ lintegral_lintegral_swap (hK.comp
    (((measurable_const (a := (v₁, v₂))).prodMk measurable_fst).prodMk
      measurable_snd)).aemeasurable, lintegral_congr fun v₁ ↦ lintegral_lintegral_swap ((hK.comp
    ((((measurable_const (a := v₁)).prodMk measurable_fst.fst).prodMk measurable_snd).prodMk
    measurable_fst.snd)).lintegral_prod_right').aemeasurable]
  exact lintegral_lintegral_swap ((hK.comp ((((measurable_fst.fst.fst.prodMk
    measurable_fst.snd).prodMk measurable_snd).prodMk
    measurable_fst.fst.snd))).lintegral_prod_right').lintegral_prod_right'.aemeasurable

/-- **Blaschke–Santaló triple-plane kinematic Jacobian (lower Lebesgue integral)**:
`planeLIntegral3D (fun E₁ ↦ planeLIntegral3D (fun E₂ ↦ planeLIntegral3D (fun E₃ ↦ Φ E₁ E₂ E₃)))`
`= (1 / 8) * ∫⁻ P, ∫⁻ v₁, ∫⁻ v₂, ∫⁻ v₃, |[v₁, v₂, v₃]| * Φ (E_P(v₁)) (E_P(v₂)) (E_P(v₃))`. -/
theorem lintegral_plane_triple_kinematic
    {Φ : AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → ℝ≥0∞}
    (hΦ : Measurable fun p : (S2 × ℝ) × (S2 × ℝ) × (S2 × ℝ) ↦
      Φ (planeSubspace3D p.1.1 p.1.2)
        (planeSubspace3D p.2.1.1 p.2.1.2) (planeSubspace3D p.2.2.1 p.2.2.2)) :
    planeLIntegral3D (fun E₁ ↦ planeLIntegral3D (fun E₂ ↦ planeLIntegral3D (fun E₃ ↦
        Φ E₁ E₂ E₃))) =
      (1 / 8 : ℝ≥0∞) * ∫⁻ P : E3, ∫⁻ v₁ : S2, ∫⁻ v₂ : S2, ∫⁻ v₃ : S2,
        ENNReal.ofReal |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3)| *
          Φ (planeThroughPt3D v₁ P) (planeThroughPt3D v₂ P) (planeThroughPt3D v₃ P)
            ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere
            ∂(volume : Measure E3).toSphere ∂volume := by
  let σ : Measure S2 := (volume : Measure E3).toSphere; have := isFiniteMeasure_toSphere_fin3
  have h18 : (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) = (1 / 8 : ℝ≥0∞) := by
    rw [one_div, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  let F : (S2 × S2 × S2) → (ℝ × ℝ × ℝ) → ℝ≥0∞ := fun v t ↦
    Φ (planeSubspace3D v.1 t.1) (planeSubspace3D v.2.1 t.2.1) (planeSubspace3D v.2.2 t.2.2)
  have hF_meas : Measurable (Function.uncurry F) := hΦ.comp ((measurable_fst.fst.prodMk
    measurable_snd.fst).prodMk ((measurable_fst.snd.fst.prodMk measurable_snd.snd.fst).prodMk
    (measurable_fst.snd.snd.prodMk measurable_snd.snd.snd)))
  have hLHS : planeLIntegral3D (fun E₁ ↦ planeLIntegral3D (fun E₂ ↦ planeLIntegral3D (fun E₃ ↦
        Φ E₁ E₂ E₃))) = (1 / 8 : ℝ≥0∞) * ∫⁻ v₁ : S2, ∫⁻ v₂ : S2, ∫⁻ v₃ : S2,
          ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ∫⁻ t₃ : ℝ, F (v₁, v₂, v₃) (t₁, t₂, t₃)
            ∂volume ∂volume ∂volume ∂σ ∂σ ∂σ := by
    simp_rw [planeLIntegral3D_def, lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by norm_num)]
    rw [← mul_assoc, ← mul_assoc, mul_assoc (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞), h18]
    exact congrArg ((1 / 8 : ℝ≥0∞) * ·) (lintegral_plane_triple_swap_lhs hF_meas)
  rw [hLHS]; congr 1
  have hnorm : (∫⁻ v₁ : S2, ∫⁻ v₂ : S2, ∫⁻ v₃ : S2, ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ∫⁻ t₃ : ℝ,
        F (v₁, v₂, v₃) (t₁, t₂, t₃) ∂volume ∂volume ∂volume ∂σ ∂σ ∂σ) =
      ∫⁻ v₁ : S2, ∫⁻ v₂ : S2, ∫⁻ v₃ : S2, ENNReal.ofReal |Geometry.Sphere.tripleProd3
        (v₁ : E3) (v₂ : E3) (v₃ : E3)| * ∫⁻ P : E3, Φ (planeThroughPt3D v₁ P)
        (planeThroughPt3D v₂ P) (planeThroughPt3D v₃ P) ∂volume ∂σ ∂σ ∂σ :=
    lintegral_congr_ae (ae_tripleProd3_ne_zero.mono fun v₁ hv₁ ↦ lintegral_congr_ae
      (hv₁.mono fun v₂ hv₂ ↦ lintegral_congr_ae (hv₂.mono fun v₃ hv ↦
        lintegral_plane_triple_fixed_normals hv (hF_meas.comp ((measurable_const
          (a := (v₁, v₂, v₃))).prodMk measurable_id)))))
  let K : S2 → S2 → S2 → E3 → ℝ≥0∞ := fun v₁ v₂ v₃ P ↦
    ENNReal.ofReal |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3)| *
      Φ (planeThroughPt3D v₁ P) (planeThroughPt3D v₂ P) (planeThroughPt3D v₃ P)
  have hK_meas : Measurable fun q : ((S2 × S2) × S2) × E3 ↦ K q.1.1.1 q.1.1.2 q.1.2 q.2 :=
    (continuous_abs.measurable.comp (measurable_tripleProd3_val
      measurable_fst.fst.fst measurable_fst.fst.snd measurable_fst.snd)).ennreal_ofReal.mul <| by
      simp_rw [planeThroughPt3D_def]
      exact hΦ.comp ((measurable_fst.fst.fst.prodMk (measurable_inner_val_prod
        measurable_fst.fst.fst measurable_snd)).prodMk ((measurable_fst.fst.snd.prodMk
        (measurable_inner_val_prod measurable_fst.fst.snd measurable_snd)).prodMk
        (measurable_fst.snd.prodMk (measurable_inner_val_prod measurable_fst.snd measurable_snd))))
  rw [hnorm]; simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_plane_triple_swap_rhs hK_meas

private lemma integral_lintegral_s2_cu {μ : Measure E3} (H : E3 → S2 → S2 → S2 → ℝ)
    (hH_nn : ∀ P v₁ v₂ v₃, 0 ≤ H P v₁ v₂ v₃)
    (hH_meas : Measurable fun p : ((E3 × S2) × S2) × S2 ↦ H p.1.1.1 p.1.1.2 p.1.2 p.2)
    (hfin : (∫⁻ P : E3, ∫⁻ v₁ : S2, ∫⁻ v₂ : S2, ∫⁻ v₃ : S2, ENNReal.ofReal (H P v₁ v₂ v₃)
      ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere
      ∂(volume : Measure E3).toSphere ∂μ) ≠ ⊤) :
    ∫ P : E3, ∫ v₁ : S2, ∫ v₂ : S2, ∫ v₃ : S2, H P v₁ v₂ v₃
        ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere
        ∂(volume : Measure E3).toSphere ∂μ = (∫⁻ P : E3, ∫⁻ v₁ : S2, ∫⁻ v₂ : S2, ∫⁻ v₃ : S2,
      ENNReal.ofReal (H P v₁ v₂ v₃) ∂(volume : Measure E3).toSphere
        ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere ∂μ).toReal := by
  let σ : Measure S2 := (volume : Measure E3).toSphere; have := isFiniteMeasure_toSphere_fin3
  refine integral_lintegral_toReal_step (ν := σ) ((hH_meas.ennreal_ofReal.lintegral_prod_right'
    (ν := σ)).lintegral_prod_right' (ν := σ)) hfin (ae_of_all _ fun P hP_fin ↦ ?_)
  have hPm : Measurable fun q : (S2 × S2) × S2 ↦ H P q.1.1 q.1.2 q.2 := hH_meas.comp
    ((((measurable_const (a := P)).prodMk measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      measurable_snd)
  refine integral_lintegral_toReal_step (ν := σ) (hPm.ennreal_ofReal.lintegral_prod_right' (ν := σ))
    hP_fin (ae_of_all _ fun v₁ hv₁_fin ↦ integral_lintegral_toReal_step (ν := σ)
      (hPm.ennreal_ofReal.comp ((measurable_const (a := v₁)).prodMk measurable_fst |>.prodMk
        measurable_snd)) hv₁_fin (ae_of_all _ fun v₂ _ ↦ integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun v₃ ↦ hH_nn P v₁ v₂ v₃) (hPm.comp (((measurable_const (a := v₁)).prodMk
            (measurable_const (a := v₂))).prodMk measurable_id)).aestronglyMeasurable))

/-- **Blaschke–Santaló triple-plane kinematic Jacobian (nonnegative Bochner integral)**:
for measurable nonnegative `Φ` with finite triple plane kinematic integral, the Bochner-integral
counterpart of `lintegral_plane_triple_kinematic` holds. -/
theorem integral_plane_triple_kinematic
    {Φ : AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → ℝ}
    (hΦ_nn : ∀ E₁ E₂ E₃, 0 ≤ Φ E₁ E₂ E₃)
    (hΦ_meas : Measurable fun p : (S2 × ℝ) × (S2 × ℝ) × (S2 × ℝ) ↦
      Φ (planeSubspace3D p.1.1 p.1.2)
        (planeSubspace3D p.2.1.1 p.2.1.2) (planeSubspace3D p.2.2.1 p.2.2.2))
    (hfin : planeLIntegral3D (fun E₁ ↦ planeLIntegral3D (fun E₂ ↦ planeLIntegral3D (fun E₃ ↦
      ENNReal.ofReal (Φ E₁ E₂ E₃)))) ≠ ⊤) :
    planeIntegral3D (fun E₁ ↦ planeIntegral3D (fun E₂ ↦ planeIntegral3D (fun E₃ ↦
        Φ E₁ E₂ E₃))) =
      (1 / 8 : ℝ) * ∫ P : E3, ∫ v₁ : S2, ∫ v₂ : S2, ∫ v₃ : S2,
        |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3)| *
          Φ (planeThroughPt3D v₁ P) (planeThroughPt3D v₂ P) (planeThroughPt3D v₃ P)
            ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere
            ∂(volume : Measure E3).toSphere ∂volume := by
  let σ : Measure S2 := (volume : Measure E3).toSphere; have := isFiniteMeasure_toSphere_fin3
  let Φₑ : AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → AffineSubspace ℝ E3 → ℝ≥0∞ :=
    fun E₁ E₂ E₃ ↦ ENNReal.ofReal (Φ E₁ E₂ E₃)
  have hΦₑ_meas : Measurable fun p : (S2 × ℝ) × (S2 × ℝ) × (S2 × ℝ) ↦
      Φₑ (planeSubspace3D p.1.1 p.1.2) (planeSubspace3D p.2.1.1 p.2.1.2)
        (planeSubspace3D p.2.2.1 p.2.2.2) := hΦ_meas.ennreal_ofReal
  have hkin := lintegral_plane_triple_kinematic (Φ := Φₑ) hΦₑ_meas
  let I3 := fun E₁ E₂ ↦ planeLIntegral3D (fun E₃ ↦ Φₑ E₁ E₂ E₃)
  let I2 := fun E₁ ↦ planeLIntegral3D (fun E₂ ↦ I3 E₁ E₂)
  have hI3_meas : Measurable fun p : (S2 × ℝ) × (S2 × ℝ) ↦
      I3 (planeSubspace3D p.1.1 p.1.2) (planeSubspace3D p.2.1 p.2.2) :=
    planeLIntegral3D_measurable <| hΦₑ_meas.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hI2_meas : Measurable fun p : S2 × ℝ ↦ I2 (planeSubspace3D p.1 p.2) :=
    planeLIntegral3D_measurable <| hI3_meas.comp (measurable_fst.prodMk measurable_snd)
  have hLHS : planeIntegral3D (fun E₁ ↦ planeIntegral3D (fun E₂ ↦ planeIntegral3D (fun E₃ ↦
      Φ E₁ E₂ E₃))) = (planeLIntegral3D I2).toReal :=
    planeIntegral3D_eq_toReal_of_ae hI2_meas hfin (ae_of_all _ fun v₁ ↦ ae_of_all _ fun t₁ ht₁ ↦
      planeIntegral3D_eq_toReal_of_ae
        (hI3_meas.comp ((measurable_const (a := (v₁, t₁))).prodMk measurable_id)) ht₁
        (ae_of_all _ fun v₂ ↦ ae_of_all _ fun t₂ ht₂ ↦
          planeIntegral3D_eq_toReal_of_ae (hΦₑ_meas.comp ((measurable_const (a := (v₁, t₁))).prodMk
            ((measurable_const (a := (v₂, t₂))).prodMk measurable_id))) ht₂
            (ae_of_all _ fun _ ↦ ae_of_all _ fun _ _ ↦ (ENNReal.toReal_ofReal (hΦ_nn _ _ _)).symm)))
  let H : E3 → S2 → S2 → S2 → ℝ := fun P v₁ v₂ v₃ ↦
    |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3)| *
      Φ (planeThroughPt3D v₁ P) (planeThroughPt3D v₂ P) (planeThroughPt3D v₃ P)
  have hH_ofReal (P : E3) (v₁ v₂ v₃ : S2) : ENNReal.ofReal (H P v₁ v₂ v₃) =
      ENNReal.ofReal |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3)| *
        Φₑ (planeThroughPt3D v₁ P) (planeThroughPt3D v₂ P) (planeThroughPt3D v₃ P) :=
    ENNReal.ofReal_mul (abs_nonneg _)
  have hH_meas : Measurable fun p : ((E3 × S2) × S2) × S2 ↦ H p.1.1.1 p.1.1.2 p.1.2 p.2 :=
    (continuous_abs.measurable.comp (measurable_tripleProd3_val
      measurable_fst.fst.snd measurable_fst.snd measurable_snd)).mul <| by
      simp_rw [planeThroughPt3D_def]
      exact hΦ_meas.comp ((measurable_fst.fst.snd.prodMk (measurable_inner_val_prod
        measurable_fst.fst.snd measurable_fst.fst.fst)).prodMk ((measurable_fst.snd.prodMk
        (measurable_inner_val_prod measurable_fst.snd measurable_fst.fst.fst)).prodMk
        (measurable_snd.prodMk (measurable_inner_val_prod measurable_snd measurable_fst.fst.fst))))
  have hfin_int : (∫⁻ P : E3, ∫⁻ v₁ : S2, ∫⁻ v₂ : S2, ∫⁻ v₃ : S2,
      ENNReal.ofReal (H P v₁ v₂ v₃) ∂σ ∂σ ∂σ ∂volume) ≠ ⊤ := fun htop ↦ by
    simp_rw [hH_ofReal] at htop; exact hfin (by rw [hkin, htop, ENNReal.mul_top (by norm_num)])
  have hRHS : (1 / 8 : ℝ) * ∫ P : E3, ∫ v₁ : S2, ∫ v₂ : S2, ∫ v₃ : S2,
      H P v₁ v₂ v₃ ∂σ ∂σ ∂σ ∂volume = ((1 / 8 : ℝ≥0∞) * ∫⁻ P : E3, ∫⁻ v₁ : S2, ∫⁻ v₂ : S2,
        ∫⁻ v₃ : S2, ENNReal.ofReal (H P v₁ v₂ v₃) ∂σ ∂σ ∂σ ∂volume).toReal := by
    rw [ENNReal.toReal_mul, show (1 / 8 : ℝ≥0∞).toReal = (1 / 8 : ℝ) by norm_num,
      integral_lintegral_s2_cu H (fun _ _ _ _ ↦ mul_nonneg (abs_nonneg _) (hΦ_nn _ _ _))
        hH_meas hfin_int]
  simp_rw [hH_ofReal] at hRHS; rw [hLHS, hRHS, hkin]

/-! ### Section 6: Concrete Unit-Ball Witnesses -/

/-- Unit-ball witness for the line–plane kinematic Jacobian: the hitting product for the closed
unit ball equals `8 * π ^ 3`, and the interior (`P ∈ B_1`) part equals `(8 / 3) * π ^ 3`. -/
theorem kinematic_line_plane_unitBall_witness :
    let B := ConvexBody.closedBall (0 : E3) 1 zero_le_one
    lineIntegral3D (fun G ↦ planeIntegral3D (fun E ↦
      Set.indicator {G' : AffineSubspace ℝ E3 | ((G' : Set E3) ∩ B).Nonempty} 1 G *
        Set.indicator {E' : AffineSubspace ℝ E3 | ((E' : Set E3) ∩ B).Nonempty} 1 E)) =
      8 * Real.pi ^ 3 ∧ (1 / 4 : ℝ) * ∫ _P in (B : Set E3), ∫ u : S2, ∫ v : S2,
        |⟪(u : E3), (v : E3)⟫_ℝ| ∂(volume : Measure E3).toSphere
          ∂(volume : Measure E3).toSphere = (8 / 3 : ℝ) * Real.pi ^ 3 := by
  intro B
  let hitE : AffineSubspace ℝ E3 → ℝ := Set.indicator {E' | ((E' : Set E3) ∩ B).Nonempty} 1
  let hitG : AffineSubspace ℝ E3 → ℝ := Set.indicator {G' | ((G' : Set E3) ∩ B).Nonempty} 1
  have hph : planeIntegral3D hitE = 4 * Real.pi := by
    simpa [B, hitE] using ConvexBody.crofton_plane_hit_closedBall (0 : E3) zero_le_one
  have hlh : lineIntegral3D hitG = 2 * Real.pi ^ 2 := by
    simpa [B, hitG] using ConvexBody.crofton_line_hit_closedBall (0 : E3) zero_le_one
  refine ⟨?_, ?_⟩
  · change lineIntegral3D (fun G ↦ planeIntegral3D (fun E ↦ hitG G * hitE E)) = _
    simp_rw [planeIntegral3D_const_mul, hph, mul_comm _ (4 * Real.pi),
      lineIntegral3D_const_mul, hlh]; ring
  · simp_rw [Geometry.Sphere.integral_sphere_prod_abs_inner_eq]
    rw [setIntegral_const, smul_eq_mul, integral_ball_three_one_real]; ring

/-- Unit-ball witness for the triple-plane kinematic Jacobian: the hitting product for the closed
unit ball equals `64 * π ^ 3`, and the interior (`P ∈ B_1`) part equals `(4 / 3) * π ^ 5`. -/
theorem kinematic_plane_triple_unitBall_witness :
    let B := ConvexBody.closedBall (0 : E3) 1 zero_le_one
    planeIntegral3D (fun E₁ ↦ planeIntegral3D (fun E₂ ↦ planeIntegral3D (fun E₃ ↦
      Set.indicator {E : AffineSubspace ℝ E3 | ((E : Set E3) ∩ B).Nonempty} 1 E₁ *
        (Set.indicator {E : AffineSubspace ℝ E3 | ((E : Set E3) ∩ B).Nonempty} 1 E₂ *
          Set.indicator {E : AffineSubspace ℝ E3 | ((E : Set E3) ∩ B).Nonempty} 1 E₃)))) =
      64 * Real.pi ^ 3 ∧ (1 / 8 : ℝ) * ∫ _P in (B : Set E3), ∫ v₁ : S2, ∫ v₂ : S2, ∫ v₃ : S2,
        |Geometry.Sphere.tripleProd3 (v₁ : E3) (v₂ : E3) (v₃ : E3)|
          ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere
          ∂(volume : Measure E3).toSphere = (4 / 3 : ℝ) * Real.pi ^ 5 := by
  intro B
  let hitE : AffineSubspace ℝ E3 → ℝ := Set.indicator {E | ((E : Set E3) ∩ B).Nonempty} 1
  have hph : planeIntegral3D hitE = 4 * Real.pi := by
    simpa [B, hitE] using ConvexBody.crofton_plane_hit_closedBall (0 : E3) zero_le_one
  refine ⟨?_, ?_⟩
  · change planeIntegral3D (fun E₁ ↦ planeIntegral3D (fun E₂ ↦
        planeIntegral3D (fun E₃ ↦ hitE E₁ * (hitE E₂ * hitE E₃)))) = _
    simp_rw [planeIntegral3D_const_mul, hph, mul_comm _ (4 * Real.pi), planeIntegral3D_const_mul,
      hph, mul_comm _ ((4 * Real.pi) * (4 * Real.pi)), planeIntegral3D_const_mul, hph]; ring
  · simp_rw [integral_sphere_triple_abs_det_fin3]
    rw [setIntegral_const, smul_eq_mul, integral_ball_three_one_real]; ring

end IntegralGeometry

end

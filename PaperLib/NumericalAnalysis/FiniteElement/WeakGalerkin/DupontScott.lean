module

public import PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.AveragedTaylor

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dupont–Scott Averaged Taylor Remainder Bounds on Star-Ball-Convex Polygons

This module establishes the quantitative $L^2(T^\circ)$ and $H^1(T^\circ)$ remainder bounds for the
ball-averaged Taylor polynomial `avgTaylorPoly x₀ hT ρ m f` on star-ball-convex planar polygonal
elements `T : PolygonalElement N` (Brenner–Scott, Lemma 4.3.8):

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.dupontScottConst`: explicit
  shape-dependent constant `C(m, ρ) > 0`.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.integral_sub_avgTaylorPoly_sq_le`:
  $L^2(T^\circ)$ remainder bound
  `∫ x in T.interiorSet, (f x - avgTaylorPoly x₀ hT ρ m f x) ^ 2 ≤
   dupontScottConst m ρ * hT ^ (2 * (m + 1)) * sobolevSeminormSqOfContDiff T m f`.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.integral_gradVec_sub_avgTaylorPoly_sq_le`:
  $H^1(T^\circ)$ gradient remainder bound for `m ≥ 1`.

## Main declarations

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.dupontScottConst`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.integral_sub_avgTaylorPoly_sq_le`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.integral_gradVec_sub_avgTaylorPoly_sq_le`.
-/

public section

noncomputable section

open _root_.FiniteElement

namespace PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin

open MeasureTheory Set
open scoped InnerProductSpace Pointwise

/-! ### 3. Shared Measure-Theoretic Helpers on Polygonal Interiors -/

section MeasureHelpers

private def coordBasisVec (a : Fin 2) : Vec2 :=
  EuclideanSpace.single a 1

private lemma norm_coordBasisVec_le_one (a : Fin 2) : ‖coordBasisVec a‖ ≤ 1 := by
  simp [coordBasisVec]

private lemma finiteMeasure_interiorSet {N : ℕ} (T : PolygonalElement N) :
    IsFiniteMeasure (volume.restrict T.interiorSet) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact T.isBounded_interiorSet.measure_lt_top⟩

private lemma memLp_two_of_continuous {N : ℕ} (T : PolygonalElement N) {f : Vec2 → ℝ}
    (hf : Continuous f) :
    MemLp f 2 (volume.restrict T.interiorSet) := by
  have _ := finiteMeasure_interiorSet T
  obtain ⟨M, hM⟩ := T.isBounded_interiorSet.isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    (ae_restrict_of_forall_mem T.isOpen_interiorSet.measurableSet fun x hx ↦
      hM x (subset_closure hx))

private lemma continuousMultilinearMap_apply_const_eq_sum {k : ℕ}
    (L : Vec2 [×k]→L[ℝ] ℝ) (v : Vec2) :
    L (fun _ ↦ v) = ∑ α : Fin k → Fin 2,
      L (fun j ↦ coordBasisVec (α j)) * ∏ j : Fin k, v (α j) := by
  have hv : (fun _ : Fin k ↦ v) = fun j ↦ ∑ a : Fin 2, v a • coordBasisVec a := by
    funext _; ext i; fin_cases i <;> simp [coordBasisVec]
  rw [hv, L.map_sum_finset]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm (L _)]

private lemma continuous_cmm_apply_sub (k : ℕ) (x : Vec2) :
    Continuous fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ p.1 (fun _ ↦ x - p.2) := by
  have heq : (fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ p.1 (fun _ ↦ x - p.2)) =
      fun p ↦ ∑ α : Fin k → Fin 2,
        p.1 (fun j ↦ coordBasisVec (α j)) * ∏ j : Fin k, (x - p.2) (α j) := by
    ext p; exact continuousMultilinearMap_apply_const_eq_sum p.1 (x - p.2)
  have hsum_eq : (fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦
      ∑ α : Fin k → Fin 2, p.1 (fun j ↦ coordBasisVec (α j)) * ∏ j : Fin k, (x - p.2) (α j)) =
      ∑ α : Fin k → Fin 2, fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦
        p.1 (fun j ↦ coordBasisVec (α j)) * ∏ j : Fin k, (x - p.2) (α j) := by
    ext p; simp
  rw [heq, hsum_eq]
  refine Finset.sum_induction
    (fun α : Fin k → Fin 2 ↦ fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦
      p.1 (fun j ↦ coordBasisVec (α j)) * ∏ j : Fin k, (x - p.2) (α j))
    (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb) continuous_const fun α _ ↦ ?_
  have h1 : Continuous fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ p.1 (fun j ↦ coordBasisVec (α j)) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Vec2) ℝ
      (fun j ↦ coordBasisVec (α j))).continuous.comp continuous_fst
  have h2 : Continuous fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ ∏ j : Fin k, (x - p.2) (α j) := by
    have hpeq : (fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ ∏ j : Fin k, (x - p.2) (α j)) =
        ∏ j : Fin k, fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ (x - p.2) (α j) := by ext p; simp
    rw [hpeq]
    refine Finset.prod_induction
      (fun j : Fin k ↦ fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ (x - p.2) (α j))
      (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.mul hb) continuous_const fun j _ ↦ ?_
    exact (EuclideanSpace.proj (α j)).continuous.comp
      (continuous_const.sub continuous_snd)
  exact h1.mul h2

end MeasureHelpers

section DupontScottBounds

/-! #### Dupont–Scott Remainder Bound via Brenner–Scott Half-Interval Splitting -/

/-- Explicit Dupont–Scott constant `4^{m+1} (8 ρ^{-4} + 2) / (m!)^2` depending only on `m` and
`ρ`. -/
@[expose] def dupontScottConst (m : ℕ) (ρ : ℝ) : ℝ :=
  (4 : ℝ) ^ (m + 1) * (8 * ρ⁻¹ ^ 4 + 2) / ((Nat.factorial m : ℝ) ^ 2)

theorem dupontScottConst_def (m : ℕ) (ρ : ℝ) :
    dupontScottConst m ρ =
      (4 : ℝ) ^ (m + 1) * (8 * ρ⁻¹ ^ 4 + 2) / ((Nat.factorial m : ℝ) ^ 2) := rfl

theorem dupontScottConst_nonneg (m : ℕ) (ρ : ℝ) : 0 ≤ dupontScottConst m ρ := by
  rw [dupontScottConst_def]
  positivity

private lemma sq_setIntegral_le_measureReal_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs_meas : MeasurableSet s) (hs_fin : μ s ≠ ⊤)
    {g : α → ℝ} (hg_int : IntegrableOn g s μ) (hg2_int : IntegrableOn (fun z ↦ g z ^ 2) s μ) :
    (∫ z in s, g z ∂μ) ^ 2 ≤ μ.real s * ∫ z in s, g z ^ 2 ∂μ := by
  have _ : IsFiniteMeasure (μ.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs_fin.lt_top⟩
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := s)) with h0 | hpos
  · have hμ0 : μ s = 0 := by
      have h0' : (μ s).toReal = 0 := h0.symm
      rw [ENNReal.toReal_eq_zero_iff] at h0'
      exact h0'.resolve_right hs_fin
    have hint0 : ∫ z in s, g z ∂μ = 0 := setIntegral_measure_zero g hμ0
    rw [hint0, ← h0]; simp
  · let c : ℝ := (∫ z in s, g z ∂μ) / μ.real s
    have hnonneg : 0 ≤ ∫ z in s, (g z - c) ^ 2 ∂μ :=
      setIntegral_nonneg hs_meas fun _ _ ↦ sq_nonneg _
    have hexp : ∀ z : α, (g z - c) ^ 2 = g z ^ 2 - 2 * c * g z + c ^ 2 := fun z ↦ by ring
    simp_rw [hexp] at hnonneg
    have h1 : IntegrableOn (fun z ↦ g z ^ 2 - 2 * c * g z) s μ :=
      hg2_int.sub (hg_int.const_mul _)
    rw [integral_add h1 (integrableOn_const hs_fin), integral_sub hg2_int (hg_int.const_mul _),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hnonneg
    have hquad : 2 * c * (∫ z in s, g z ∂μ) - μ.real s * c ^ 2 =
        (∫ z in s, g z ∂μ) ^ 2 / μ.real s := by
      dsimp [c]; field_simp [hpos.ne']; ring
    have hle : (∫ z in s, g z ∂μ) ^ 2 / μ.real s ≤ ∫ z in s, g z ^ 2 ∂μ := by linarith
    rwa [div_le_iff₀ hpos, mul_comm] at hle

private lemma sq_intervalIntegral_half_one_le {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume (1 / 2) 1)
    (hg2_int : IntervalIntegrable (fun t ↦ g t ^ 2) volume (1 / 2) 1) :
    (∫ t in (1 / 2 : ℝ)..1, g t) ^ 2 ≤ (1 / 2 : ℝ) * ∫ t in (1 / 2 : ℝ)..1, g t ^ 2 := by
  let c : ℝ := 2 * ∫ t in (1 / 2 : ℝ)..1, g t
  have hnonneg : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hexp : ∀ t : ℝ, (g t - c) ^ 2 = g t ^ 2 - 2 * c * g t + c ^ 2 := fun t ↦ by ring
  simp_rw [hexp] at hnonneg
  rw [intervalIntegral.integral_add (hg2_int.sub (hg_int.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hg2_int (hg_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1] at hnonneg
  dsimp [c] at hnonneg
  nlinarith

private lemma homothety_setIntegral_le_of_pos {N : ℕ} {T : PolygonalElement N}
    (a : Vec2) {R : ℝ} (hR : 0 < R) {s : Set Vec2}
    (hsub : (fun u ↦ a + R • u) '' s ⊆ T.interiorSet)
    {g : Vec2 → ℝ} (hg0 : ∀ z, 0 ≤ g z) (hg_int : IntegrableOn g T.interiorSet volume) :
    (∫ u in s, g (a + R • u)) ≤ (R ^ 2)⁻¹ * ∫ z in T.interiorSet, g z := by
  have hdim : Module.finrank ℝ Vec2 = 2 := finrank_euclideanSpace_fin
  have hsmul := Measure.setIntegral_comp_smul_of_pos (μ := volume) (fun w ↦ g (a + w)) s hR
  rw [hdim] at hsmul
  have htrans : (∫ w in R • s, g (a + w)) = ∫ z in (fun u ↦ a + R • u) '' s, g z := by
    have himg : (fun w ↦ a + w) '' (R • s) = (fun u ↦ a + R • u) '' s := by
      ext z
      simp only [mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨R • u, ⟨u, hu, rfl⟩, rfl⟩
    rw [← himg]
    exact ((measurePreserving_add_left volume a).setIntegral_image_emb
      (measurableEmbedding_addLeft a) g (R • s)).symm
  rw [hsmul, smul_eq_mul, htrans]
  have hmono : (∫ z in (fun u ↦ a + R • u) '' s, g z) ≤ ∫ z in T.interiorSet, g z :=
    setIntegral_mono_set hg_int (ae_of_all _ hg0) hsub.eventuallySubset
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

private lemma homothety_setIntegral_le {N : ℕ} {T : PolygonalElement N}
    (a : Vec2) {R : ℝ} (hR : 1 / 2 ≤ R) {s : Set Vec2}
    (hsub : (fun u ↦ a + R • u) '' s ⊆ T.interiorSet)
    {g : Vec2 → ℝ} (hg0 : ∀ z, 0 ≤ g z) (hg_int : IntegrableOn g T.interiorSet volume) :
    (∫ u in s, g (a + R • u)) ≤ 4 * ∫ z in T.interiorSet, g z := by
  have hRpos : 0 < R := by linarith
  have hRsq : (R ^ 2)⁻¹ ≤ 4 := by
    have h1 : (1 / 4 : ℝ) ≤ R ^ 2 := by nlinarith
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hint_nonneg : 0 ≤ ∫ z in T.interiorSet, g z :=
    setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun z _ ↦ hg0 z
  exact (homothety_setIntegral_le_of_pos a hRpos hsub hg0 hg_int).trans
    (mul_le_mul_of_nonneg_right hRsq hint_nonneg)

private lemma volume_real_ball_vec2 (x₀ : Vec2) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) = r ^ 2 * volume.real (Metric.ball (0 : Vec2) 1) := by
  have himg : (fun u : Vec2 ↦ x₀ + r • u) '' Metric.ball (0 : Vec2) 1 = Metric.ball x₀ r := by
    ext x
    simp only [mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      calc r * ‖u‖ < r * 1 := mul_lt_mul_of_pos_left hu hr
        _ = r := mul_one r
    · intro hx
      refine ⟨r⁻¹ • (x - x₀), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_lt_iff₀ hr, mul_one]
        exact hx
      · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  rw [← himg, Measure.real, Measure.real]
  have htr : (fun u : Vec2 ↦ x₀ + r • u) '' Metric.ball (0 : Vec2) 1 =
      (fun w ↦ -x₀ + w) ⁻¹' ((r • LinearMap.id : Vec2 →ₗ[ℝ] Vec2) '' Metric.ball (0 : Vec2) 1) := by
    ext z
    simp only [mem_image, mem_preimage, LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by abel⟩
    · rintro ⟨u, hu, hzu⟩
      refine ⟨u, hu, ?_⟩
      have h1 : x₀ + (-x₀ + z) = x₀ + r • u := congrArg (x₀ + ·) hzu.symm
      simpa using h1.symm
  rw [htr, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_smul,
    LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
    abs_of_nonneg (pow_nonneg hr.le 2), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le 2)]

private lemma continuousOn_indicator_seg {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2}
    {hT ρ : ℝ} (hconv : IsStarBallConvex T x₀ hT ρ) {x : Vec2} (hx : x ∈ T.interiorSet)
    {φ : Vec2 → ℝ} (hφ : ContinuousOn φ T.interiorSet) {s : Set ℝ} (hs : s ⊆ Icc 0 1) :
    ContinuousOn (fun p : Vec2 × ℝ ↦ (T.interiorSet.indicator φ) (p.1 + p.2 • (x - p.1)))
      (Metric.ball x₀ (ρ * hT) ×ˢ s) := by
  have hseg : Continuous fun p : Vec2 × ℝ ↦ p.1 + p.2 • (x - p.1) := by fun_prop
  refine (hφ.comp hseg.continuousOn
    fun p (hp : p ∈ Metric.ball x₀ (ρ * hT) ×ˢ s) ↦
      hconv.mem_interiorSet_segment hx hp.1 (hs hp.2)).congr fun p hp ↦ ?_
  exact indicator_of_mem (hconv.mem_interiorSet_segment hx hp.1 (hs hp.2)) _

private lemma seg_ball_integrableOn {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2}
    {hT ρ : ℝ} (hconv : IsStarBallConvex T x₀ hT ρ) {φ : Vec2 → ℝ}
    (hφ_cd : ContinuousOn φ T.interiorSet) (hφ_nn : ∀ z ∈ T.interiorSet, 0 ≤ φ z)
    (hφ_int : IntegrableOn φ T.interiorSet volume) {x : Vec2} (hx : x ∈ T.interiorSet) :
    IntegrableOn (fun y ↦ ∫ t in (0 : ℝ)..1, (T.interiorSet.indicator φ) (y + t • (x - y)))
      (Metric.ball x₀ (ρ * hT)) volume := by
  let B := Metric.ball x₀ (ρ * hT)
  let g : Vec2 → ℝ := T.interiorSet.indicator φ
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ indicator_nonneg hφ_nn z
  have hg_int_whole : Integrable g volume :=
    hφ_int.integrable_indicator T.isOpen_interiorSet.measurableSet
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp T.isOpen_interiorSet x hx
  let rδ : ℝ := δ / 2
  have hrδ_pos : 0 < rδ := by positivity
  have hcb_sub : Metric.closedBall x rδ ⊆ T.interiorSet :=
    (Metric.closedBall_subset_ball (by dsimp [rδ]; linarith)).trans hδ_sub
  obtain ⟨M_loc, hM_loc⟩ := (isCompact_closedBall x rδ).exists_bound_of_continuousOn
    (hφ_cd.mono hcb_sub)
  let M_loc' : ℝ := max M_loc 0
  have hM_loc' : 0 ≤ M_loc' := le_max_right _ _
  let η : ℝ := min (1 / 2) (rδ / (2 * hT + 1))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hrδ_pos (by linarith [hconv.hT_pos]))
  let t₀ : ℝ := 1 - η
  let M1 : ℝ := ∫ z in T.interiorSet, g z
  have hM1_nn : 0 ≤ M1 := setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun z _ ↦ hg_nn z
  let C_x : ℝ := η⁻¹ ^ 2 * M1 + volume.real B * M_loc'
  have hprod_meas : AEStronglyMeasurable (fun p : ℝ × Vec2 ↦ g (p.2 + p.1 • (x - p.2)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict B)) := by
    have hswap : AEStronglyMeasurable (fun p : Vec2 × ℝ ↦ g (p.1 + p.2 • (x - p.1)))
        ((volume.restrict B).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      dsimp [B]
      rw [Measure.prod_restrict]
      exact (continuousOn_indicator_seg hconv hx hφ_cd Set.Ioc_subset_Icc_self).aestronglyMeasurable
        (measurableSet_ball.prod measurableSet_Ioc)
    exact hswap.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hprod_int : Integrable (fun p : ℝ × Vec2 ↦ g (p.2 + p.1 • (x - p.2)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict B)) := by
    rw [integrable_prod_iff hprod_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · have hR_pos : 0 < 1 - t := sub_pos.mpr ht1
        have heq : (fun y : Vec2 ↦ g (y + t • (x - y))) = fun y ↦ g (t • x + (1 - t) • y) := by
          ext y; congr 1; module
        rw [heq]
        exact ((hg_int_whole.comp_add_left (t • x)).comp_smul hR_pos.ne').integrableOn
      · exact (integrableOn_const measure_ball_lt_top.ne (C := g x)).congr_fun
          (fun y _ ↦ by simp) measurableSet_ball
    · simp_rw [Real.norm_of_nonneg (hg_nn _)]
      refine (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤) (C := C_x)).mono'
        hprod_meas.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ hg_nn _)]
      have hcont_y : ContinuousOn (fun y : Vec2 ↦ g (y + t • (x - y))) B :=
        (continuousOn_indicator_seg hconv hx hφ_cd Set.Ioc_subset_Icc_self).comp
          (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy, ht⟩
      by_cases ht_le : t ≤ t₀
      · have hR_ge : η ≤ 1 - t := by dsimp [t₀] at ht_le; linarith
        have hR_pos : 0 < 1 - t := lt_of_lt_of_le hη_pos hR_ge
        have hsub_img : (fun y ↦ t • x + (1 - t) • y) '' B ⊆ T.interiorSet := by
          rintro _ ⟨y, hy, rfl⟩
          dsimp only
          rw [show t • x + (1 - t) • y = y + t • (x - y) by module]
          exact hconv.mem_interiorSet_segment hx hy (Set.Ioc_subset_Icc_self ht)
        have heq : (fun y : Vec2 ↦ g (y + t • (x - y))) = fun y ↦ g (t • x + (1 - t) • y) := by
          ext y; congr 1; module
        rw [heq]
        have hinv_le : ((1 - t) ^ 2)⁻¹ ≤ η⁻¹ ^ 2 := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hη_pos hR_ge) 2
        calc ∫ y in B, g (t • x + (1 - t) • y)
          _ ≤ ((1 - t) ^ 2)⁻¹ * M1 :=
              homothety_setIntegral_le_of_pos (t • x) hR_pos hsub_img hg_nn
                hg_int_whole.integrableOn
          _ ≤ η⁻¹ ^ 2 * M1 := mul_le_mul_of_nonneg_right hinv_le hM1_nn
          _ ≤ C_x := le_add_of_nonneg_right (by positivity)
      · rw [not_le] at ht_le
        have h1t_le : 1 - t ≤ η := by dsimp [t₀] at ht_le; linarith
        have hpt_le : ∀ y ∈ B, g (y + t • (x - y)) ≤ M_loc' := by
          intro y hy
          have hdist : dist (y + t • (x - y)) x ≤ rδ := by
            rw [dist_eq_norm, show y + t • (x - y) - x = (1 - t) • (y - x) by module,
              norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
            have hyx : ‖y - x‖ ≤ 2 * hT := by
              rw [norm_sub_rev]; exact (hconv.norm_sub_lt_two_mul hx hy).le
            calc (1 - t) * ‖y - x‖
              _ ≤ η * (2 * hT) := mul_le_mul h1t_le hyx (norm_nonneg _) hη_pos.le
              _ ≤ (rδ / (2 * hT + 1)) * (2 * hT + 1) :=
                  mul_le_mul (min_le_right _ _) (by linarith) (by linarith [hconv.hT_pos])
                    (div_nonneg hrδ_pos.le (by linarith [hconv.hT_pos]))
              _ = rδ := div_mul_cancel₀ _ (by linarith [hconv.hT_pos])
          have hmem_cb : y + t • (x - y) ∈ Metric.closedBall x rδ := by rwa [Metric.mem_closedBall]
          dsimp [g]
          rw [indicator_of_mem (hcb_sub hmem_cb)]
          exact (le_abs_self _).trans ((hM_loc _ hmem_cb).trans (le_max_left _ _))
        have hint_y : IntegrableOn (fun y ↦ g (y + t • (x - y))) B volume := by
          refine (integrableOn_const measure_ball_lt_top.ne (C := M_loc')).mono'
            (hcont_y.aestronglyMeasurable measurableSet_ball) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          rw [Real.norm_of_nonneg (hg_nn _)]; exact hpt_le y hy
        calc ∫ y in B, g (y + t • (x - y))
          _ ≤ ∫ _y in B, M_loc' :=
              setIntegral_mono_on hint_y (integrableOn_const measure_ball_lt_top.ne)
                measurableSet_ball hpt_le
          _ = volume.real B * M_loc' := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ C_x := le_add_of_nonneg_left (by positivity)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hprod_int.integral_prod_right

private lemma seg_ball_half_integral_le {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2}
    {hT ρ : ℝ} (hconv : IsStarBallConvex T x₀ hT ρ) {φ : Vec2 → ℝ}
    (hφ_cd : ContinuousOn φ T.interiorSet) (hφ_nn : ∀ z ∈ T.interiorSet, 0 ≤ φ z)
    (hφ_int : IntegrableOn φ T.interiorSet volume) {x : Vec2} (hx : x ∈ T.interiorSet) :
    (∫ y in Metric.ball x₀ (ρ * hT),
      ∫ t in (0 : ℝ)..(1 / 2), (T.interiorSet.indicator φ) (y + t • (x - y))) ≤
      2 * ∫ z in T.interiorSet, (T.interiorSet.indicator φ) z := by
  let B := Metric.ball x₀ (ρ * hT)
  let g : Vec2 → ℝ := T.interiorSet.indicator φ
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ indicator_nonneg hφ_nn z
  have hg_int_whole : Integrable g volume :=
    hφ_int.integrable_indicator T.isOpen_interiorSet.measurableSet
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hprod_meas : AEStronglyMeasurable (fun p : Vec2 × ℝ ↦ g (p.1 + p.2 • (x - p.1)))
      ((volume.restrict B).prod (volume.restrict (Ioc (0 : ℝ) (1 / 2)))) := by
    dsimp [B]
    rw [Measure.prod_restrict]
    exact (continuousOn_indicator_seg hconv hx hφ_cd
      (fun (_ : ℝ) (h : _ ∈ Ioc (0 : ℝ) (1 / 2)) ↦
        ⟨h.1.le, by linarith [h.2]⟩)).aestronglyMeasurable
      (measurableSet_ball.prod measurableSet_Ioc)
  have hslice_le : ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      (∫ y in B, g (y + t • (x - y))) ≤ 4 * ∫ z in T.interiorSet, g z := by
    intro t ht
    have hsub_img : (fun y ↦ t • x + (1 - t) • y) '' B ⊆ T.interiorSet := by
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [show t • x + (1 - t) • y = y + t • (x - y) by module]
      exact hconv.mem_interiorSet_segment hx hy ⟨ht.1.le, by linarith [ht.2]⟩
    have heq : (fun y : Vec2 ↦ g (y + t • (x - y))) = fun y ↦ g (t • x + (1 - t) • y) := by
      ext y; congr 1; module
    rw [heq]
    exact homothety_setIntegral_le (t • x) (by linarith [ht.2]) hsub_img hg_nn
      hg_int_whole.integrableOn
  have hswap_meas : AEStronglyMeasurable (fun p : ℝ × Vec2 ↦ g (p.2 + p.1 • (x - p.2)))
      ((volume.restrict (Ioc (0 : ℝ) (1 / 2))).prod (volume.restrict B)) :=
    hprod_meas.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hswap_int : Integrable (fun p : ℝ × Vec2 ↦ g (p.2 + p.1 • (x - p.2)))
      ((volume.restrict (Ioc (0 : ℝ) (1 / 2))).prod (volume.restrict B)) := by
    rw [integrable_prod_iff hswap_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hR_pos : 0 < 1 - t := by linarith [ht.2]
      have heq : (fun y : Vec2 ↦ g (y + t • (x - y))) = fun y ↦ g (t • x + (1 - t) • y) := by
        ext y; congr 1; module
      rw [heq]
      exact ((hg_int_whole.comp_add_left (t • x)).comp_smul hR_pos.ne').integrableOn
    · simp_rw [Real.norm_of_nonneg (hg_nn _)]
      refine (integrableOn_const (by simp : volume (Ioc (0 : ℝ) (1 / 2)) ≠ ⊤)
        (C := 4 * ∫ z in T.interiorSet, g z)).mono' hswap_meas.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ hg_nn _)]
      exact hslice_le t ht
  have hprod_int : Integrable (fun p : Vec2 × ℝ ↦ g (p.1 + p.2 • (x - p.1)))
      ((volume.restrict B).prod (volume.restrict (Ioc (0 : ℝ) (1 / 2)))) :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hswap_int
  rw [integral_integral_swap hprod_int]
  calc ∫ t in Ioc (0 : ℝ) (1 / 2), ∫ y in B, g (y + t • (x - y))
    _ ≤ ∫ _t in Ioc (0 : ℝ) (1 / 2), (4 * ∫ z in T.interiorSet, g z) :=
        setIntegral_mono_on hswap_int.integral_prod_left
          (integrableOn_const (by simp)) measurableSet_Ioc hslice_le
    _ = volume.real (Ioc (0 : ℝ) (1 / 2)) * (4 * ∫ z in T.interiorSet, g z) := by
        rw [setIntegral_const, smul_eq_mul]
    _ = (1 / 2 : ℝ) * (4 * ∫ z in T.interiorSet, g z) := by
        rw [Real.volume_real_Ioc]; norm_num
    _ = 2 * ∫ z in T.interiorSet, g z := by ring

private lemma avgTaylorPoly_mem_of_memLp {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2}
    {hT ρ : ℝ} (hconv : IsStarBallConvex T x₀ hT ρ) (m : ℕ) {f : Vec2 → ℝ}
    (hmem : ∀ j ≤ m + 1, MemLp (iteratedFDeriv ℝ j f) 2 (volume.restrict T.interiorSet)) :
    avgTaylorPoly x₀ hT ρ m f ∈ Module.polyFunSubmodule Vec2 m := by
  have _ := finiteMeasure_interiorSet T
  refine avgTaylorPoly_mem_polyFunSubmodule m fun j hj ↦ ?_
  have h0 : IntegrableOn (iteratedFDeriv ℝ j f) T.interiorSet volume :=
    (hmem j (hj.trans (Nat.le_succ m))).integrable (by simp)
  exact h0.mono_set hconv.ball_subset

/-- **Dupont–Scott scalar polynomial approximation bound on star-ball-convex polygons**:
for `IsStarBallConvex T x₀ hT ρ` and `f` of class `C^{m+1}(T°)` with `L^2(T°)` derivatives
through order `m + 1`, the degree-`m` ball-averaged Taylor polynomial `avgTaylorPoly x₀ hT ρ m f`
satisfies
`∫_{T°} (f(x) - Q^m f(x))^2 dx ≤ dupontScottConst m ρ * h_T^{2m+2} * ∫_{T°} ‖D^{m+1} f(x)‖^2 dx`. -/
theorem integral_sub_avgTaylorPoly_sq_le {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2}
    {hT ρ : ℝ} (hconv : IsStarBallConvex T x₀ hT ρ) (m : ℕ) {f : Vec2 → ℝ}
    (hf : ContDiffOn ℝ (m + 1) f T.interiorSet)
    (hmem : ∀ j ≤ m + 1, MemLp (iteratedFDeriv ℝ j f) 2 (volume.restrict T.interiorSet)) :
    (∫ x in T.interiorSet, (f x - avgTaylorPoly x₀ hT ρ m f x) ^ 2) ≤
      dupontScottConst m ρ * hT ^ (2 * m + 2) * sobolevSeminormSqOfContDiff T m f := by
  let B := Metric.ball x₀ (ρ * hT)
  have _ := finiteMeasure_interiorSet T
  have hB_pos : 0 < ρ * hT := mul_pos hconv.ρ_pos hconv.hT_pos
  have hB_vol_pos : 0 < volume.real B := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hB_pos⟩),
      measure_ball_lt_top⟩
  let φ : Vec2 → ℝ := fun z ↦ ‖iteratedFDeriv ℝ (m + 1) f z‖
  let g : Vec2 → ℝ := T.interiorSet.indicator φ
  have hφ_nn : ∀ z ∈ T.interiorSet, 0 ≤ φ z := fun _ _ ↦ norm_nonneg _
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z ↦ indicator_nonneg hφ_nn z
  have hg_cd : ContinuousOn φ T.interiorSet :=
    (ContinuousOn.continuousOn_iteratedFDeriv hf T.isOpen_interiorSet le_rfl).norm
  have hφ_int_T : IntegrableOn φ T.interiorSet volume :=
    (hmem (m + 1) le_rfl).norm.integrable (by simp)
  have hφ2_int_T : IntegrableOn (fun z ↦ φ z ^ 2) T.interiorSet volume := by
    have h2 : Integrable (fun z ↦ ‖φ z‖ ^ 2) (volume.restrict T.interiorSet) := by
      simpa using (hmem (m + 1) le_rfl).norm.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h2.congr (Filter.Eventually.of_forall fun z ↦ by simp [φ])
  have hg2_int_whole : Integrable (fun z ↦ g z ^ 2) volume := by
    refine (hφ2_int_T.integrable_indicator T.isOpen_interiorSet.measurableSet).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ T.interiorSet <;> simp [g, hz]
  have hg_int_T : IntegrableOn g T.interiorSet volume :=
    (hφ_int_T.integrable_indicator T.isOpen_interiorSet.measurableSet).integrableOn
  have hg2_int_T : IntegrableOn (fun z ↦ g z ^ 2) T.interiorSet volume := hg2_int_whole.integrableOn
  let M1 : ℝ := ∫ z in T.interiorSet, g z
  let M2 : ℝ := ∫ z in T.interiorSet, g z ^ 2
  have hM2_eq : M2 = sobolevSeminormSqOfContDiff T m f := by
    rw [sobolevSeminormSqOfContDiff_def]
    exact setIntegral_congr_fun T.isOpen_interiorSet.measurableSet fun z hz ↦ by simp [g, φ, hz]
  let K : ℝ := (2 * hT) ^ (m + 1) / (volume.real B * (Nat.factorial m : ℝ))
  have hpoly_int_B : ∀ x : Vec2, IntegrableOn
      (fun y ↦ ∑ k ∈ Finset.range (m + 1),
        (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k f y (fun _ ↦ x - y))
      B volume := by
    intro x
    refine integrable_finsetSum _ fun j hj ↦ Integrable.const_mul ?_ _
    have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hdom0 : IntegrableOn (iteratedFDeriv ℝ j f) T.interiorSet volume :=
      (hmem j (hj_le.trans (Nat.le_succ m))).integrable (by simp)
    have hdom : IntegrableOn (iteratedFDeriv ℝ j f) B volume := hdom0.mono_set hconv.ball_subset
    obtain ⟨Mx, hMx⟩ := (isCompact_closedBall x₀ (ρ * hT)).exists_bound_of_continuousOn
      (((continuous_const.sub continuous_id).norm).pow j).continuousOn
    refine (hdom.norm.const_mul Mx).mono'
      ((continuous_cmm_apply_sub j x).comp_aestronglyMeasurable
        (hdom.aestronglyMeasurable.prodMk aestronglyMeasurable_id)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    calc ‖iteratedFDeriv ℝ j f y (fun _ ↦ x - y)‖
      _ ≤ ‖iteratedFDeriv ℝ j f y‖ * ∏ _r : Fin j, ‖x - y‖ :=
          (iteratedFDeriv ℝ j f y).le_opNorm _
      _ = ‖x - y‖ ^ j * ‖iteratedFDeriv ℝ j f y‖ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ Mx * ‖iteratedFDeriv ℝ j f y‖ :=
          mul_le_mul_of_nonneg_right
            (by simpa using hMx y (Metric.ball_subset_closedBall hy)) (norm_nonneg _)
  let I₁ : Vec2 → ℝ := fun x ↦ ∫ y in B, ∫ t in (0 : ℝ)..(1 / 2), g (y + t • (x - y))
  let I₂ : Vec2 → ℝ := fun x ↦ ∫ y in B, ∫ t in (1 / 2 : ℝ)..1, g (y + t • (x - y))
  have hI₁_nonneg : ∀ x, 0 ≤ I₁ x := fun x ↦
    setIntegral_nonneg measurableSet_ball fun y _ ↦
      intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ hg_nonneg _
  have hseg_cont : ∀ {x y : Vec2}, x ∈ T.interiorSet → y ∈ B →
      ContinuousOn (fun t : ℝ ↦ g (y + t • (x - y))) (Icc 0 1) := by
    intro x y hx hy
    refine (hg_cd.comp (by fun_prop : Continuous fun t : ℝ ↦ y + t • (x - y)).continuousOn
      fun t (ht : t ∈ Icc 0 1) ↦ hconv.mem_interiorSet_segment hx hy ht).congr fun t ht ↦ ?_
    exact indicator_of_mem (hconv.mem_interiorSet_segment hx hy ht) _
  have hyt_int_B : ∀ x ∈ T.interiorSet,
      IntegrableOn (fun y ↦ ∫ t in (0 : ℝ)..1, g (y + t • (x - y))) B volume := fun x hx ↦
    seg_ball_integrableOn hconv hg_cd hφ_nn hφ_int_T hx
  have hsq_point : ∀ x ∈ T.interiorSet,
      (f x - avgTaylorPoly x₀ hT ρ m f x) ^ 2 ≤ K ^ 2 * (2 * I₁ x ^ 2 + 2 * I₂ x ^ 2) := by
    intro x hx
    have hB_int_const : (volume.real B)⁻¹ * ∫ _y in B, f x = f x := by
      rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hB_vol_pos.ne']
    have hrem : ∀ y ∈ B,
        f x - ∑ k ∈ Finset.range (m + 1),
          (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k f y (fun _ ↦ x - y) =
          (Nat.factorial m : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
            (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) f (y + t • (x - y)) (fun _ ↦ x - y) := by
      intro y hy
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) f (y + t • (x - y)) := fun t ht ↦
        hf.contDiffAt (T.isOpen_interiorSet.mem_nhds (hconv.mem_interiorSet_segment hx hy ht))
      have htay := map_add_eq_sum_add_integral_iteratedFDeriv hseg
      rw [add_sub_cancel] at htay
      simp only [smul_eq_mul] at htay
      rw [htay, add_sub_cancel_left]
    have hdiff_eq : f x - avgTaylorPoly x₀ hT ρ m f x =
        (volume.real B)⁻¹ * ∫ y in B,
          (f x - ∑ k ∈ Finset.range (m + 1),
            (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k f y (fun _ ↦ x - y)) := by
      conv_lhs => rw [← hB_int_const]
      rw [avgTaylorPoly_def, ← mul_sub,
        ← integral_sub (integrableOn_const measure_ball_lt_top.ne) (hpoly_int_B x)]
    have hinner_bound : ∀ y ∈ B,
        |f x - ∑ k ∈ Finset.range (m + 1),
          (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k f y (fun _ ↦ x - y)| ≤
          ((Nat.factorial m : ℝ)⁻¹ * (2 * hT) ^ (m + 1)) *
            ∫ t in (0 : ℝ)..1, g (y + t • (x - y)) := by
      intro y hy
      rw [hrem y hy, abs_mul, abs_of_nonneg (by positivity)]
      have hxy_lt : ‖x - y‖ ≤ 2 * hT := (hconv.norm_sub_lt_two_mul hx hy).le
      have hint_abs :
          |∫ t in (0 : ℝ)..1,
            (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) f (y + t • (x - y)) (fun _ ↦ x - y)| ≤
          (2 * hT) ^ (m + 1) * ∫ t in (0 : ℝ)..1, g (y + t • (x - y)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.abs_integral_le_integral_abs zero_le_one |>.trans ?_
        have hrem_cont : ContinuousOn
            (fun t : ℝ ↦
              (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) f (y + t • (x - y)) (fun _ ↦ x - y))
            (Icc 0 1) := by
          have h1 : Continuous fun t : ℝ ↦ (1 - t) ^ m := by fun_prop
          have h2 : ContinuousOn
              (fun t : ℝ ↦ iteratedFDeriv ℝ (m + 1) f (y + t • (x - y))) (Icc 0 1) :=
            (ContinuousOn.continuousOn_iteratedFDeriv hf T.isOpen_interiorSet le_rfl).comp
              (by fun_prop : Continuous fun t : ℝ ↦ y + t • (x - y)).continuousOn
              fun t (ht : t ∈ Icc 0 1) ↦ hconv.mem_interiorSet_segment hx hy ht
          have h3 : ContinuousOn
              (fun t : ℝ ↦ iteratedFDeriv ℝ (m + 1) f (y + t • (x - y)) (fun _ ↦ x - y))
              (Icc 0 1) :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ Vec2) ℝ
              (fun _ ↦ x - y)).continuous.comp_continuousOn h2
          exact h1.continuousOn.mul h3
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hrem_cont.intervalIntegrable_of_Icc zero_le_one).norm)
          (((hseg_cont hx hy).intervalIntegrable_of_Icc zero_le_one).const_mul _) fun t ht ↦ ?_
        have hmt : y + t • (x - y) ∈ T.interiorSet := hconv.mem_interiorSet_segment hx hy ht
        rw [abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) m)]
        calc (1 - t) ^ m * |iteratedFDeriv ℝ (m + 1) f (y + t • (x - y)) (fun _ ↦ x - y)|
          _ ≤ 1 * |iteratedFDeriv ℝ (m + 1) f (y + t • (x - y)) (fun _ ↦ x - y)| :=
              mul_le_mul_of_nonneg_right
                (pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])) (abs_nonneg _)
          _ = ‖iteratedFDeriv ℝ (m + 1) f (y + t • (x - y)) (fun _ ↦ x - y)‖ := by
              rw [one_mul, Real.norm_eq_abs]
          _ ≤ ‖iteratedFDeriv ℝ (m + 1) f (y + t • (x - y))‖ * ∏ _r : Fin (m + 1), ‖x - y‖ :=
              (iteratedFDeriv ℝ (m + 1) f (y + t • (x - y))).le_opNorm _
          _ = ‖iteratedFDeriv ℝ (m + 1) f (y + t • (x - y))‖ * ‖x - y‖ ^ (m + 1) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ g (y + t • (x - y)) * (2 * hT) ^ (m + 1) := by
              dsimp [g]; rw [indicator_of_mem hmt]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hxy_lt (m + 1)) (norm_nonneg _)
          _ = (2 * hT) ^ (m + 1) * g (y + t • (x - y)) := mul_comm _ _
      calc (Nat.factorial m : ℝ)⁻¹ *
            |∫ t in (0 : ℝ)..1,
              (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) f (y + t • (x - y)) (fun _ ↦ x - y)|
        _ ≤ (Nat.factorial m : ℝ)⁻¹ *
              ((2 * hT) ^ (m + 1) * ∫ t in (0 : ℝ)..1, g (y + t • (x - y))) :=
            mul_le_mul_of_nonneg_left hint_abs (by positivity)
        _ = ((Nat.factorial m : ℝ)⁻¹ * (2 * hT) ^ (m + 1)) *
              ∫ t in (0 : ℝ)..1, g (y + t • (x - y)) := by ring
    have hsub_int : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        IntegrableOn (fun y ↦ ∫ t in a..b, g (y + t • (x - y))) B volume := by
      intro a b ha hab hb
      refine (hyt_int_B x hx).mono' ?_ ?_
      · simp_rw [intervalIntegral.integral_of_le hab]
        have hm : AEStronglyMeasurable (fun p : Vec2 × ℝ ↦ g (p.1 + p.2 • (x - p.1)))
            ((volume.restrict B).prod (volume.restrict (Ioc a b))) := by
          dsimp [B]
          rw [Measure.prod_restrict]
          exact (continuousOn_indicator_seg hconv hx hg_cd
            (fun (_ : ℝ) (h : _ ∈ Ioc a b) ↦ ⟨ha.trans h.1.le, h.2.trans hb⟩)).aestronglyMeasurable
            (measurableSet_ball.prod measurableSet_Ioc)
        exact hm.integral_prod_right'
      · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ hg_nonneg _),
          intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_set
          ((hseg_cont hx hy).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (Filter.Eventually.of_forall fun _ ↦ hg_nonneg _)
          (Set.Ioc_subset_Ioc ha hb).eventuallySubset
    have habs_le : |f x - avgTaylorPoly x₀ hT ρ m f x| ≤ K * (I₁ x + I₂ x) := by
      rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
      calc (volume.real B)⁻¹ *
            |∫ y in B,
              (f x - ∑ k ∈ Finset.range (m + 1),
                (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k f y (fun _ ↦ x - y))|
        _ ≤ (volume.real B)⁻¹ *
              ∫ y in B,
                |f x - ∑ k ∈ Finset.range (m + 1),
                  (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k f y (fun _ ↦ x - y)| :=
            mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
        _ ≤ (volume.real B)⁻¹ *
              ∫ y in B, (((Nat.factorial m : ℝ)⁻¹ * (2 * hT) ^ (m + 1)) *
                ∫ t in (0 : ℝ)..1, g (y + t • (x - y))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine setIntegral_mono_on ?_ ((hyt_int_B x hx).const_mul _)
              measurableSet_ball hinner_bound
            exact ((integrableOn_const measure_ball_lt_top.ne).sub (hpoly_int_B x)).norm
        _ = K * ∫ y in B, ∫ t in (0 : ℝ)..1, g (y + t • (x - y)) := by
            rw [integral_const_mul]; dsimp [K]; ring
        _ = K * (I₁ x + I₂ x) := by
            congr 1
            have hsplit_y : ∀ y ∈ B,
                (∫ t in (0 : ℝ)..1, g (y + t • (x - y))) =
                  (∫ t in (0 : ℝ)..(1 / 2), g (y + t • (x - y))) +
                    (∫ t in (1 / 2 : ℝ)..1, g (y + t • (x - y))) := fun y hy ↦
              (intervalIntegral.integral_add_adjacent_intervals
                ((hseg_cont hx hy).intervalIntegrable_of_Icc zero_le_one |>.mono_set
                  (uIcc_subset_Icc (by norm_num) (by norm_num)))
                ((hseg_cont hx hy).intervalIntegrable_of_Icc zero_le_one |>.mono_set
                  (uIcc_subset_Icc (by norm_num) (by norm_num)))).symm
            rw [setIntegral_congr_fun measurableSet_ball hsplit_y,
              integral_add (hsub_int le_rfl (by norm_num) (by norm_num))
                (hsub_int (by norm_num) (by norm_num) le_rfl)]
    have hsq1 : (f x - avgTaylorPoly x₀ hT ρ m f x) ^ 2 ≤ (K * (I₁ x + I₂ x)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    have hsq2 : (I₁ x + I₂ x) ^ 2 ≤ 2 * I₁ x ^ 2 + 2 * I₂ x ^ 2 := by
      nlinarith [sq_nonneg (I₁ x - I₂ x)]
    calc (f x - avgTaylorPoly x₀ hT ρ m f x) ^ 2
      _ ≤ (K * (I₁ x + I₂ x)) ^ 2 := hsq1
      _ = K ^ 2 * (I₁ x + I₂ x) ^ 2 := by ring
      _ ≤ K ^ 2 * (2 * I₁ x ^ 2 + 2 * I₂ x ^ 2) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg K)
  have hI₁_le : ∀ x ∈ T.interiorSet, I₁ x ≤ 2 * M1 := fun x hx ↦
    seg_ball_half_integral_le hconv hg_cd hφ_nn hφ_int_T hx
  have hM1_sq : M1 ^ 2 ≤ volume.real T.interiorSet * M2 :=
    sq_setIntegral_le_measureReal_mul T.isOpen_interiorSet.measurableSet
      T.isBounded_interiorSet.measure_lt_top.ne hg_int_T hg2_int_T
  -- Triple product Fubini bound for `I₂^2`
  let μB : Measure Vec2 := volume.restrict B
  let μI : Measure ℝ := volume.restrict (Ioc (1 / 2 : ℝ) 1)
  let μBI : Measure (Vec2 × ℝ) := μB.prod μI
  have _ : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have _ : IsFiniteMeasure μI := ⟨by simp⟩
  let Φ : Vec2 × (Vec2 × ℝ) → ℝ := fun q ↦ g (q.2.1 + q.2.2 • (q.1 - q.2.1)) ^ 2
  have hΦ_meas : AEStronglyMeasurable Φ ((volume.restrict T.interiorSet).prod μBI) := by
    have hrew : (volume.restrict T.interiorSet).prod μBI =
        volume.restrict (T.interiorSet ×ˢ (B ×ˢ Ioc (1 / 2 : ℝ) 1)) := by
      dsimp [μBI, μB, μI]
      rw [Measure.prod_restrict, Measure.prod_restrict]
      simp only [Measure.volume_eq_prod]
    rw [hrew]
    have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 :=
      fun (_ : ℝ) (h : _ ∈ Ioc (1 / 2 : ℝ) 1) ↦ ⟨by linarith [h.1], h.2⟩
    have hseg_q : Continuous fun q : Vec2 × (Vec2 × ℝ) ↦ q.2.1 + q.2.2 • (q.1 - q.2.1) := by
      fun_prop
    have hcont_Φ : ContinuousOn Φ (T.interiorSet ×ˢ (B ×ˢ Ioc (1 / 2 : ℝ) 1)) := by
      refine ((hg_cd.pow 2).comp hseg_q.continuousOn
        fun q (hq : q ∈ T.interiorSet ×ˢ (B ×ˢ Ioc (1 / 2 : ℝ) 1)) ↦
          hconv.mem_interiorSet_segment hq.1 hq.2.1 (hsub hq.2.2)).congr fun q hq ↦ ?_
      dsimp [Φ, g]
      rw [indicator_of_mem (hconv.mem_interiorSet_segment hq.1 hq.2.1 (hsub hq.2.2))]
    exact hcont_Φ.aestronglyMeasurable
      (T.isOpen_interiorSet.measurableSet.prod (measurableSet_ball.prod measurableSet_Ioc))
  have hΦ_swap_meas : AEStronglyMeasurable (fun r : (Vec2 × ℝ) × Vec2 ↦ Φ (r.2, r.1))
      (μBI.prod (volume.restrict T.interiorSet)) :=
    hΦ_meas.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hΦ_slice_le : ∀ p ∈ B ×ˢ Ioc (1 / 2 : ℝ) 1,
      (∫ x in T.interiorSet, g (p.1 + p.2 • (x - p.1)) ^ 2) ≤ 4 * M2 := by
    intro p hp
    have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 :=
      fun (_ : ℝ) (h : _ ∈ Ioc (1 / 2 : ℝ) 1) ↦ ⟨by linarith [h.1], h.2⟩
    have hsub_img : (fun x ↦ (1 - p.2) • p.1 + p.2 • x) '' T.interiorSet ⊆ T.interiorSet := by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [show (1 - p.2) • p.1 + p.2 • x = p.1 + p.2 • (x - p.1) by module]
      exact hconv.mem_interiorSet_segment hx hp.1 (hsub hp.2)
    have heq : (fun x : Vec2 ↦ g (p.1 + p.2 • (x - p.1)) ^ 2) =
        fun x ↦ g ((1 - p.2) • p.1 + p.2 • x) ^ 2 := by
      ext x; congr 2; module
    rw [heq]
    exact homothety_setIntegral_le ((1 - p.2) • p.1) (le_of_lt hp.2.1) hsub_img
      (fun _ ↦ sq_nonneg _) hg2_int_T
  have hae_BI : ∀ᵐ p ∂μBI, p ∈ B ×ˢ Ioc (1 / 2 : ℝ) 1 := by
    dsimp [μBI, μB, μI]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioc)
  have hΦ_swap_int : Integrable (fun r : (Vec2 × ℝ) × Vec2 ↦ Φ (r.2, r.1))
      (μBI.prod (volume.restrict T.interiorSet)) := by
    rw [integrable_prod_iff hΦ_swap_meas]
    constructor
    · filter_upwards [hae_BI] with p hp
      have ht_pos : 0 < p.2 := lt_trans (by norm_num) hp.2.1
      have heq : (fun x : Vec2 ↦ Φ (x, p)) = fun x ↦ g ((1 - p.2) • p.1 + p.2 • x) ^ 2 := by
        ext x; dsimp [Φ]; congr 2; module
      rw [heq]
      exact ((hg2_int_whole.comp_add_left ((1 - p.2) • p.1)).comp_smul ht_pos.ne').integrableOn
    · refine (integrable_const (4 * M2)).mono' hΦ_swap_meas.norm.integral_prod_right' ?_
      filter_upwards [hae_BI] with p hp
      dsimp [Φ]
      simp_rw [abs_of_nonneg (sq_nonneg (g _))]
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hΦ_slice_le p hp
  have hΦ_int : Integrable Φ ((volume.restrict T.interiorSet).prod μBI) :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hΦ_swap_int
  let J₂ : Vec2 → ℝ := fun x ↦ ∫ p, Φ (x, p) ∂μBI
  have hJ₂_int : IntegrableOn J₂ T.interiorSet volume := hΦ_int.integral_prod_left
  have hJ₂_int_le : (∫ x in T.interiorSet, J₂ x) ≤ (volume.real B) * (2 * M2) := by
    change (∫ x in T.interiorSet, ∫ p, Φ (x, p) ∂μBI) ≤ _
    rw [integral_integral_swap hΦ_int]
    have hμBI : μBI.real Set.univ = volume.real B * (1 / 2 : ℝ) := by
      rw [Measure.real, ← Set.univ_prod_univ]
      dsimp [μBI, μB, μI]
      rw [Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        ENNReal.toReal_mul, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
      rfl
    have hmono : (∫ p, (∫ x in T.interiorSet, Φ (x, p)) ∂μBI) ≤ ∫ _p, (4 * M2) ∂μBI := by
      refine integral_mono_ae hΦ_swap_int.integral_prod_left (integrable_const (4 * M2)) ?_
      filter_upwards [hae_BI] with p hp
      exact hΦ_slice_le p hp
    rw [integral_const, smul_eq_mul, hμBI] at hmono
    linarith
  have hI₂_ae_le : ∀ᵐ x ∂volume.restrict T.interiorSet,
      I₂ x ^ 2 ≤ ((1 / 2 : ℝ) * volume.real B) * J₂ x := by
    filter_upwards [ae_restrict_mem T.isOpen_interiorSet.measurableSet, hΦ_int.prod_right_ae]
      with x hx hx_prod
    have hhalf1_meas : AEStronglyMeasurable
        (fun y ↦ ∫ t in (1 / 2 : ℝ)..1, g (y + t • (x - y))) μB := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      have hm : AEStronglyMeasurable (fun p : Vec2 × ℝ ↦ g (p.1 + p.2 • (x - p.1)))
          (μB.prod (volume.restrict (Ioc (1 / 2 : ℝ) 1))) := by
        dsimp [μB, B]
        rw [Measure.prod_restrict]
        exact (continuousOn_indicator_seg hconv hx hg_cd
          (fun (_ : ℝ) (h : _ ∈ Ioc (1 / 2 : ℝ) 1) ↦ ⟨by linarith [h.1], h.2⟩)).aestronglyMeasurable
          (measurableSet_ball.prod measurableSet_Ioc)
      exact hm.integral_prod_right'
    have hsq_int_B : IntegrableOn (fun y ↦ (∫ t in (1 / 2 : ℝ)..1, g (y + t • (x - y))) ^ 2)
        B volume := by
      refine ((hx_prod.integral_prod_left).const_mul (1 / 2 : ℝ)).mono' (hhalf1_meas.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _),
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact sq_intervalIntegral_half_one_le
        ((hseg_cont hx hy).intervalIntegrable_of_Icc zero_le_one |>.mono_set
          (uIcc_subset_Icc (by norm_num) (by norm_num)))
        (((hseg_cont hx hy).pow 2).intervalIntegrable_of_Icc zero_le_one |>.mono_set
          (uIcc_subset_Icc (by norm_num) (by norm_num)))
    have hcs_B : I₂ x ^ 2 ≤ volume.real B *
        ∫ y in B, (∫ t in (1 / 2 : ℝ)..1, g (y + t • (x - y))) ^ 2 := by
      refine sq_setIntegral_le_measureReal_mul measurableSet_ball measure_ball_lt_top.ne
        ((hyt_int_B x hx).mono' hhalf1_meas ?_) hsq_int_B
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_of_nonneg
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ hg_nonneg _),
        intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set
        ((hseg_cont hx hy).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun _ ↦ hg_nonneg _)
        (Set.Ioc_subset_Ioc_left (by norm_num)).eventuallySubset
    have hinner_t : (∫ y in B, (∫ t in (1 / 2 : ℝ)..1, g (y + t • (x - y))) ^ 2) ≤
        (1 / 2 : ℝ) * J₂ x := by
      have hJ₂_eq : J₂ x = ∫ y in B, ∫ t in Ioc (1 / 2 : ℝ) 1, g (y + t • (x - y)) ^ 2 :=
        integral_prod _ hx_prod
      rw [hJ₂_eq, ← integral_const_mul]
      refine setIntegral_mono_on hsq_int_B ((hx_prod.integral_prod_left).const_mul (1 / 2 : ℝ))
        measurableSet_ball fun y hy ↦ ?_
      rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact sq_intervalIntegral_half_one_le
        ((hseg_cont hx hy).intervalIntegrable_of_Icc zero_le_one |>.mono_set
          (uIcc_subset_Icc (by norm_num) (by norm_num)))
        (((hseg_cont hx hy).pow 2).intervalIntegrable_of_Icc zero_le_one |>.mono_set
          (uIcc_subset_Icc (by norm_num) (by norm_num)))
    calc I₂ x ^ 2
      _ ≤ volume.real B * ∫ y in B, (∫ t in (1 / 2 : ℝ)..1, g (y + t • (x - y))) ^ 2 := hcs_B
      _ ≤ volume.real B * ((1 / 2 : ℝ) * J₂ x) :=
          mul_le_mul_of_nonneg_left hinner_t measureReal_nonneg
      _ = ((1 / 2 : ℝ) * volume.real B) * J₂ x := by ring
  -- Combine `I₁` and `I₂` bounds over `T.interiorSet`
  have hp_mem : avgTaylorPoly x₀ hT ρ m f ∈ Module.polyFunSubmodule Vec2 m :=
    avgTaylorPoly_mem_of_memLp hconv m hmem
  have hp_cont : Continuous (avgTaylorPoly x₀ hT ρ m f) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp_mem).1.continuous
  have hdiff_int : IntegrableOn (fun x ↦ (f x - avgTaylorPoly x₀ hT ρ m f x) ^ 2)
      T.interiorSet volume := by
    have hf_L2 : MemLp f 2 (volume.restrict T.interiorSet) := by
      simpa using (hmem 0 (Nat.zero_le _)).congr_norm
        ((hf.continuousOn).aestronglyMeasurable T.isOpen_interiorSet.measurableSet)
        (Filter.Eventually.of_forall fun x ↦ norm_iteratedFDeriv_zero)
    have h2 : Integrable (fun x ↦ ‖f x - avgTaylorPoly x₀ hT ρ m f x‖ ^ 2)
        (volume.restrict T.interiorSet) := by
      simpa using (hf_L2.sub (memLp_two_of_continuous T hp_cont)).integrable_norm_rpow
        (by norm_num) (by norm_num)
    exact h2.congr (Filter.Eventually.of_forall fun x ↦ by simp)
  have hc1_int : IntegrableOn (fun _ : Vec2 ↦ K ^ 2 * (2 * (4 * M1 ^ 2))) T.interiorSet volume :=
    integrableOn_const T.isBounded_interiorSet.measure_lt_top.ne
  have hc2_int : IntegrableOn
      (fun x ↦ K ^ 2 * (2 * (((1 / 2 : ℝ) * volume.real B) * J₂ x))) T.interiorSet volume := by
    have hmul : IntegrableOn (fun x ↦ (2 * (((1 / 2 : ℝ) * volume.real B)) * K ^ 2) * J₂ x)
        T.interiorSet volume :=
      hJ₂_int.const_mul _
    exact hmul.congr_fun (fun x _ ↦ by ring) T.isOpen_interiorSet.measurableSet
  have hint_total : (∫ x in T.interiorSet, (f x - avgTaylorPoly x₀ hT ρ m f x) ^ 2) ≤
      K ^ 2 * (8 * volume.real T.interiorSet * M1 ^ 2 + 2 * (volume.real B) ^ 2 * M2) := by
    calc ∫ x in T.interiorSet, (f x - avgTaylorPoly x₀ hT ρ m f x) ^ 2
      _ ≤ ∫ x in T.interiorSet,
            (K ^ 2 * (2 * (4 * M1 ^ 2)) +
              K ^ 2 * (2 * (((1 / 2 : ℝ) * volume.real B) * J₂ x))) := by
          refine setIntegral_mono_ae_restrict hdiff_int (hc1_int.add hc2_int) ?_
          filter_upwards [ae_restrict_mem T.isOpen_interiorSet.measurableSet, hI₂_ae_le]
            with x hx hx2
          have h1 : I₁ x ^ 2 ≤ 4 * M1 ^ 2 := by
            have := pow_le_pow_left₀ (hI₁_nonneg x) (hI₁_le x hx) 2; linarith
          calc (f x - avgTaylorPoly x₀ hT ρ m f x) ^ 2
            _ ≤ K ^ 2 * (2 * I₁ x ^ 2 + 2 * I₂ x ^ 2) := hsq_point x hx
            _ ≤ K ^ 2 * (2 * (4 * M1 ^ 2)) +
                  K ^ 2 * (2 * (((1 / 2 : ℝ) * volume.real B) * J₂ x)) := by
                have hposK : 0 ≤ K ^ 2 := sq_nonneg K
                nlinarith
      _ = K ^ 2 * (volume.real T.interiorSet * (8 * M1 ^ 2) +
            volume.real B * ∫ x in T.interiorSet, J₂ x) := by
          rw [integral_add hc1_int hc2_int, setIntegral_const, smul_eq_mul,
            integral_const_mul, integral_const_mul, integral_const_mul]; ring
      _ ≤ K ^ 2 * (volume.real T.interiorSet * (8 * M1 ^ 2) +
            volume.real B * (volume.real B * (2 * M2))) := by gcongr
      _ = K ^ 2 * (8 * volume.real T.interiorSet * M1 ^ 2 + 2 * (volume.real B) ^ 2 * M2) := by ring
  have hvol_T_le : volume.real T.interiorSet ≤ ρ⁻¹ ^ 2 * volume.real B := by
    have h1 : volume.real T.interiorSet ≤ volume.real (Metric.ball x₀ hT) :=
      measureReal_mono hconv.subset_ball measure_ball_lt_top.ne
    rw [volume_real_ball_vec2 x₀ hconv.hT_pos] at h1
    have h2 : volume.real B = (ρ * hT) ^ 2 * volume.real (Metric.ball (0 : Vec2) 1) :=
      volume_real_ball_vec2 x₀ hB_pos
    calc volume.real T.interiorSet
      _ ≤ hT ^ 2 * volume.real (Metric.ball (0 : Vec2) 1) := h1
      _ = ρ⁻¹ ^ 2 * ((ρ * hT) ^ 2 * volume.real (Metric.ball (0 : Vec2) 1)) := by
          field_simp [hconv.ρ_pos.ne']
      _ = ρ⁻¹ ^ 2 * volume.real B := by rw [← h2]
  have hvol_T_sq : volume.real T.interiorSet ^ 2 ≤ ρ⁻¹ ^ 4 * (volume.real B) ^ 2 := by
    calc volume.real T.interiorSet ^ 2
      _ ≤ (ρ⁻¹ ^ 2 * volume.real B) ^ 2 := pow_le_pow_left₀ measureReal_nonneg hvol_T_le 2
      _ = ρ⁻¹ ^ 4 * (volume.real B) ^ 2 := by ring
  calc ∫ x in T.interiorSet, (f x - avgTaylorPoly x₀ hT ρ m f x) ^ 2
    _ ≤ K ^ 2 * (8 * volume.real T.interiorSet * M1 ^ 2 + 2 * (volume.real B) ^ 2 * M2) :=
        hint_total
    _ ≤ K ^ 2 * (8 * volume.real T.interiorSet * (volume.real T.interiorSet * M2) +
          2 * (volume.real B) ^ 2 * M2) := by gcongr
    _ = K ^ 2 * (8 * volume.real T.interiorSet ^ 2 + 2 * (volume.real B) ^ 2) * M2 := by ring
    _ ≤ K ^ 2 * (8 * (ρ⁻¹ ^ 4 * (volume.real B) ^ 2) + 2 * (volume.real B) ^ 2) * M2 := by gcongr
    _ = (K ^ 2 * (volume.real B) ^ 2) * (8 * ρ⁻¹ ^ 4 + 2) * M2 := by ring
    _ = dupontScottConst m ρ * hT ^ (2 * m + 2) * sobolevSeminormSqOfContDiff T m f := by
        rw [hM2_eq, dupontScottConst_def]
        dsimp [K]
        have hBne : volume.real B ≠ 0 := hB_vol_pos.ne'
        have hmne : (Nat.factorial m : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hpow2 : (2 : ℝ) ^ (2 * (m + 1)) = (4 : ℝ) ^ (m + 1) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (m + 1)]
        calc (((2 * hT) ^ (m + 1) / (volume.real B * (Nat.factorial m : ℝ))) ^ 2 *
              (volume.real B) ^ 2) * (8 * ρ⁻¹ ^ 4 + 2) * sobolevSeminormSqOfContDiff T m f
          _ = (((2 : ℝ) ^ (2 * (m + 1)) * (8 * ρ⁻¹ ^ 4 + 2)) / ((Nat.factorial m : ℝ) ^ 2)) *
                hT ^ (2 * m + 2) * sobolevSeminormSqOfContDiff T m f := by
              rw [mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul]; field_simp [hBne, hmne]; ring
          _ = ((4 : ℝ) ^ (m + 1) * (8 * ρ⁻¹ ^ 4 + 2) / ((Nat.factorial m : ℝ) ^ 2)) *
                hT ^ (2 * m + 2) * sobolevSeminormSqOfContDiff T m f := by rw [hpow2]

private lemma contDiffOn_directionalDeriv {k : ℕ} {f : Vec2 → ℝ} {s : Set Vec2}
    (hs : IsOpen s) (hf : ContDiffOn ℝ (k + 1) f s) (v : Vec2) :
    ContDiffOn ℝ k (fun w ↦ fderiv ℝ f w v) s := by
  intro x hx
  exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp x
    ((hf.contDiffAt (hs.mem_nhds hx)).fderiv_right
      (le_rfl : ((k : ℕ) : WithTop ℕ∞) + 1 ≤ k + 1))).contDiffWithinAt

private lemma norm_iteratedFDeriv_directionalDeriv_le {k : ℕ} {f : Vec2 → ℝ} {s : Set Vec2}
    (hs : IsOpen s) (hf : ContDiffOn ℝ (k + 1) f s) {v : Vec2} (hv : ‖v‖ ≤ 1)
    {j : ℕ} (hj : j ≤ k) {x : Vec2} (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ j (fun w ↦ fderiv ℝ f w v) x‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
  have hfi_eq : (fun w ↦ fderiv ℝ f w v) =
      (ContinuousLinearMap.apply ℝ ℝ v) ∘ (fderiv ℝ f) := rfl
  have happ_le : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      simp only [ContinuousLinearMap.apply_apply, one_mul]
      exact (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg L) hv)
  rw [hfi_eq, (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
    ((hf.contDiffAt (hs.mem_nhds hx)).fderiv_right
      (le_rfl : ((k : ℕ) : WithTop ℕ∞) + 1 ≤ k + 1))
    (by exact_mod_cast hj)]
  calc ‖(ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fderiv ℝ f) x)‖
    _ ≤ ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ :=
        mul_le_mul_of_nonneg_right happ_le (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
        rw [one_mul, norm_iteratedFDeriv_fderiv]

private lemma memLp_iteratedFDeriv_directionalDeriv {N : ℕ} (T : PolygonalElement N)
    {k : ℕ} {f : Vec2 → ℝ} (hf : ContDiffOn ℝ (k + 1) f T.interiorSet)
    (hf_mem : ∀ j ≤ k + 1, MemLp (iteratedFDeriv ℝ j f) 2 (volume.restrict T.interiorSet))
    {v : Vec2} (hv : ‖v‖ ≤ 1) {j : ℕ} (hj : j ≤ k) :
    MemLp (iteratedFDeriv ℝ j (fun w ↦ fderiv ℝ f w v)) 2 (volume.restrict T.interiorSet) := by
  have hcd : ContDiffOn ℝ j (fun w ↦ fderiv ℝ f w v) T.interiorSet :=
    (contDiffOn_directionalDeriv T.isOpen_interiorSet hf v).of_le
      (by exact_mod_cast hj)
  have haes : AEStronglyMeasurable
      (iteratedFDeriv ℝ j (fun w ↦ fderiv ℝ f w v)) (volume.restrict T.interiorSet) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hcd T.isOpen_interiorSet le_rfl).aestronglyMeasurable
      T.isOpen_interiorSet.measurableSet
  refine (hf_mem (j + 1) (by omega)).norm.mono' haes ?_
  filter_upwards [ae_restrict_mem T.isOpen_interiorSet.measurableSet] with x hx
  exact norm_iteratedFDeriv_directionalDeriv_le T.isOpen_interiorSet hf hv hj hx

private lemma sobolevSeminormSqOfContDiff_directionalDeriv_le {N : ℕ} (T : PolygonalElement N)
    {k : ℕ} {f : Vec2 → ℝ} (hf : ContDiffOn ℝ (k + 1 + 1) f T.interiorSet)
    (hf_mem : ∀ j ≤ k + 1 + 1, MemLp (iteratedFDeriv ℝ j f) 2 (volume.restrict T.interiorSet))
    {v : Vec2} (hv : ‖v‖ ≤ 1) :
    sobolevSeminormSqOfContDiff T k (fun w ↦ fderiv ℝ f w v) ≤
      sobolevSeminormSqOfContDiff T (k + 1) f := by
  rw [sobolevSeminormSqOfContDiff_def, sobolevSeminormSqOfContDiff_def]
  have hint1 : IntegrableOn
      (fun x ↦ ‖iteratedFDeriv ℝ (k + 1) (fun w ↦ fderiv ℝ f w v) x‖ ^ 2)
      T.interiorSet volume := by
    have h := (memLp_iteratedFDeriv_directionalDeriv T hf hf_mem hv le_rfl).integrable_norm_rpow
      (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  have hint2 : IntegrableOn (fun x ↦ ‖iteratedFDeriv ℝ (k + 1 + 1) f x‖ ^ 2)
      T.interiorSet volume := by
    have h := (hf_mem (k + 1 + 1) le_rfl).integrable_norm_rpow (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  refine setIntegral_mono_on hint1 hint2 T.isOpen_interiorSet.measurableSet fun x hx ↦ ?_
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_iteratedFDeriv_directionalDeriv_le T.isOpen_interiorSet hf hv le_rfl hx) 2

/-- **$H^1(T^\circ)$ gradient remainder bound for the ball-averaged Taylor polynomial**
(Brenner–Scott, Lemma 4.3.8 for `|\alpha| = 1`): when `1 ≤ m`,
`∫_{T^\circ} ‖∇f(x) - ∇(Q^m f)(x)‖^2 dx ≤ 2 C(m-1, ρ) h_T^{2m} |f|_{H^{m+1}(T^\circ)}^2`. -/
theorem integral_gradVec_sub_avgTaylorPoly_sq_le {N : ℕ} {T : PolygonalElement N}
    {x₀ : Vec2} {hT ρ : ℝ} (hconv : IsStarBallConvex T x₀ hT ρ)
    {m : ℕ} (hm : 1 ≤ m) {f : Vec2 → ℝ}
    (hf : ContDiffOn ℝ (m + 1) f T.interiorSet)
    (hf_mem : ∀ j ≤ m + 1, MemLp (iteratedFDeriv ℝ j f) 2 (volume.restrict T.interiorSet)) :
    (∫ x in T.interiorSet, ‖gradVec f x - gradVec (avgTaylorPoly x₀ hT ρ m f) x‖ ^ 2) ≤
      2 * dupontScottConst (m - 1) ρ * hT ^ (2 * m) * sobolevSeminormSqOfContDiff T m f := by
  have _ := finiteMeasure_interiorSet T
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_sub_one]
  have hf_int_ball : ∀ j ≤ k + 1,
      IntegrableOn (iteratedFDeriv ℝ j f) (Metric.ball x₀ (ρ * hT)) volume := by
    intro j hj
    have h0 : IntegrableOn (iteratedFDeriv ℝ j f) T.interiorSet volume :=
      (hf_mem j (by omega)).integrable one_le_two
    exact h0.mono_set hconv.ball_subset
  have hf_cd_ball : ∀ y ∈ Metric.ball x₀ (ρ * hT), ContDiffAt ℝ (k + 1) f y := fun y hy ↦
    (hf.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))).contDiffAt
      (T.isOpen_interiorSet.mem_nhds (hconv.ball_subset hy))
  have hcomp_eq : ∀ (a : Fin 2) (x : Vec2),
      gradVec f x a - gradVec (avgTaylorPoly x₀ hT ρ (k + 1) f) x a =
        (fun w ↦ fderiv ℝ f w (coordBasisVec a)) x -
          avgTaylorPoly x₀ hT ρ k (fun w ↦ fderiv ℝ f w (coordBasisVec a)) x := by
    intro a x
    have hg1 : gradVec f x a = fderiv ℝ f x (coordBasisVec a) := by
      fin_cases a <;> rfl
    have hg2 : gradVec (avgTaylorPoly x₀ hT ρ (k + 1) f) x a =
        fderiv ℝ (avgTaylorPoly x₀ hT ρ (k + 1) f) x (coordBasisVec a) := by
      fin_cases a <;> rfl
    rw [hg1, hg2, fderiv_avgTaylorPoly_eq k hf_int_ball hf_cd_ball]
  have hnorm_sq : ∀ x : Vec2,
      ‖gradVec f x - gradVec (avgTaylorPoly x₀ hT ρ (k + 1) f) x‖ ^ 2 =
        ∑ a : Fin 2,
          ((fun w ↦ fderiv ℝ f w (coordBasisVec a)) x -
            avgTaylorPoly x₀ hT ρ k (fun w ↦ fderiv ℝ f w (coordBasisVec a)) x) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PiLp.sub_apply, hcomp_eq, Real.norm_eq_abs, sq_abs]
  have hmem_a : ∀ (a : Fin 2) (j : ℕ), j ≤ k + 1 →
      MemLp (iteratedFDeriv ℝ j (fun w ↦ fderiv ℝ f w (coordBasisVec a))) 2
        (volume.restrict T.interiorSet) := fun a j hj ↦
    memLp_iteratedFDeriv_directionalDeriv T hf hf_mem (norm_coordBasisVec_le_one a) hj
  have hint_comp : ∀ a : Fin 2,
      IntegrableOn
        (fun x ↦ ((fun w ↦ fderiv ℝ f w (coordBasisVec a)) x -
          avgTaylorPoly x₀ hT ρ k (fun w ↦ fderiv ℝ f w (coordBasisVec a)) x) ^ 2)
        T.interiorSet volume := by
    intro a
    have hmem0 : MemLp (fun w ↦ fderiv ℝ f w (coordBasisVec a)) 2
        (volume.restrict T.interiorSet) := by
      have hcd_a :=
        (contDiffOn_directionalDeriv T.isOpen_interiorSet hf (coordBasisVec a)).continuousOn
      simpa using (hmem_a a 0 (Nat.zero_le _)).congr_norm
        (hcd_a.aestronglyMeasurable T.isOpen_interiorSet.measurableSet)
        (Filter.Eventually.of_forall fun _ ↦ norm_iteratedFDeriv_zero)
    have hmem_avg : MemLp (avgTaylorPoly x₀ hT ρ k (fun w ↦ fderiv ℝ f w (coordBasisVec a))) 2
        (volume.restrict T.interiorSet) :=
      memLp_two_of_continuous T
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (avgTaylorPoly_mem_of_memLp hconv k (hmem_a a))).1.continuous
    have hsq2 : Integrable
        (fun x ↦ ‖(fun w ↦ fderiv ℝ f w (coordBasisVec a)) x -
          avgTaylorPoly x₀ hT ρ k (fun w ↦ fderiv ℝ f w (coordBasisVec a)) x‖ ^ 2)
        (volume.restrict T.interiorSet) := by
      have h := (hmem0.sub hmem_avg).integrable_norm_rpow (by norm_num) (by norm_num)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      exact h
    exact hsq2.congr (Filter.Eventually.of_forall fun x ↦ by simp)
  have hsum_int :
      (∫ x in T.interiorSet, ‖gradVec f x - gradVec (avgTaylorPoly x₀ hT ρ (k + 1) f) x‖ ^ 2) =
        (∫ x in T.interiorSet,
          ((fun w ↦ fderiv ℝ f w (coordBasisVec 0)) x -
            avgTaylorPoly x₀ hT ρ k (fun w ↦ fderiv ℝ f w (coordBasisVec 0)) x) ^ 2) +
        (∫ x in T.interiorSet,
          ((fun w ↦ fderiv ℝ f w (coordBasisVec 1)) x -
            avgTaylorPoly x₀ hT ρ k (fun w ↦ fderiv ℝ f w (coordBasisVec 1)) x) ^ 2) := by
    simp_rw [hnorm_sq, Fin.sum_univ_two]
    exact integral_add (hint_comp 0) (hint_comp 1)
  rw [hsum_int]
  have hbound_a : ∀ a : Fin 2,
      (∫ x in T.interiorSet,
        ((fun w ↦ fderiv ℝ f w (coordBasisVec a)) x -
          avgTaylorPoly x₀ hT ρ k (fun w ↦ fderiv ℝ f w (coordBasisVec a)) x) ^ 2) ≤
        dupontScottConst k ρ * hT ^ (2 * k + 2) *
          sobolevSeminormSqOfContDiff T (k + 1) f := by
    intro a
    calc ∫ x in T.interiorSet,
          ((fun w ↦ fderiv ℝ f w (coordBasisVec a)) x -
            avgTaylorPoly x₀ hT ρ k (fun w ↦ fderiv ℝ f w (coordBasisVec a)) x) ^ 2
      _ ≤ dupontScottConst k ρ * hT ^ (2 * k + 2) *
            sobolevSeminormSqOfContDiff T k (fun w ↦ fderiv ℝ f w (coordBasisVec a)) :=
          integral_sub_avgTaylorPoly_sq_le hconv k
            (contDiffOn_directionalDeriv T.isOpen_interiorSet hf (coordBasisVec a))
            (hmem_a a)
      _ ≤ dupontScottConst k ρ * hT ^ (2 * k + 2) *
            sobolevSeminormSqOfContDiff T (k + 1) f :=
          mul_le_mul_of_nonneg_left
            (sobolevSeminormSqOfContDiff_directionalDeriv_le T hf hf_mem
              (norm_coordBasisVec_le_one a))
            (mul_nonneg (dupontScottConst_nonneg k ρ) (pow_nonneg hconv.hT_pos.le _))
  have h0 := hbound_a 0
  have h1 := hbound_a 1
  have hexp : 2 * k.succ = 2 * k + 2 := by omega
  rw [hexp]
  linarith

end DupontScottBounds

end PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin

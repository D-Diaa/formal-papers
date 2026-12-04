module

public import PaperLib.Geometry.MeanCurvatureBernstein.SimonsStability
import PaperLib.Geometry.MeanCurvatureBernstein.TiltExcess

/-!
# Simons Curvature Vanishing for Smooth Minimal Cones (`2 ≤ m ≤ 6`)

This module proves Simons's vanishing theorem (`IsSmoothMinimalCone.smoothSecondFFNormSq_eq_zero`):
every smooth minimal cone `C ⊂ ℝ^{m+1}` in dimensions `2 ≤ m ≤ 6` has identically vanishing second
fundamental form `smoothSecondFFNormSq C z = 0` for all `z ∈ perimeterSupport ⊤ C \ {0}`.

The proof combines:
1. Scale invariance of the dimensionless curvature integral
   `∫_{∂*C ∩ {a ≤ ‖z‖ < b}} |A|² (‖z‖² / ‖z‖^m) ∂μHE[m]` on cones;
2. The radial test function `ζ_K(z) = η_K(‖z‖) ‖z‖^{(4-m)/2}` plugged into the combined
   Simons–stability integral inequality (`IsSmoothMinimalCone.integral_radial_simons_le`), yielding
   `(2 - ((4-m)/2)²) K J ≤ 2 M₀ J` for all `K ≥ 1` and hence `J = 0`;
3. Local positivity in a `SmoothMinimalChart` to conclude `|A| ≡ 0` away from `0`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace TauCeti

section SimonsVanishing

variable {m : ℕ}

/-- Scale invariance of `∫_{∂*C ∩ {a ≤ ‖z‖ < b}} |A|² (‖z‖² / ‖z‖^m) ∂μHE[m]` on a smooth
minimal cone `C ⊂ ℝ^{m+1}`. -/
private lemma IsSmoothMinimalCone.integral_secondFF_annulus_scale
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    {a b t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩ {z | t * a ≤ ‖z‖ ∧ ‖z‖ < t * b},
        smoothSecondFFNormSq C z * (‖z‖ ^ 2 / ‖z‖ ^ m) ∂μHE[m] =
      ∫ w in reducedBoundary volume (⊤ : Opens _) C ∩ {w | a ≤ ‖w‖ ∧ ‖w‖ < b},
        smoothSecondFFNormSq C w * (‖w‖ ^ 2 / ‖w‖ ^ m) ∂μHE[m] := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let e : E ≃ₜ E :=
    { toFun := (t • ·), invFun := (t⁻¹ • ·),
      left_inv := fun x ↦ inv_smul_smul₀ ht.ne' x,
      right_inv := fun x ↦ smul_inv_smul₀ ht.ne' x,
      continuous_toFun := continuous_const_smul t,
      continuous_invFun := continuous_const_smul t⁻¹ }
  have hmap : Measure.map (t • · : E → E) μHE[m] = ENNReal.ofReal (t ^ m)⁻¹ • μHE[m] := by
    ext A hA
    rw [Measure.map_apply (continuous_const_smul t).measurable hA, smul_apply, smul_eq_mul]
    have himg : (t • ·) '' ((t • ·) ⁻¹' A) = A :=
      image_preimage_eq A (fun y ↦ ⟨t⁻¹ • y, smul_inv_smul₀ ht.ne' y⟩)
    have hsm : μHE[m] ((t • ·) '' ((t • ·) ⁻¹' A)) =
        ENNReal.ofReal (t ^ m) * μHE[m] ((t • ·) ⁻¹' A) := by
      have h := Measure.euclideanHausdorffMeasure_smul₀ (E := E) m ht.ne' ((t • ·) ⁻¹' A)
      rw [← Set.image_smul] at h
      rw [h, ENNReal.smul_def, smul_eq_mul, ← Real.toNNReal_eq_nnNorm_of_nonneg ht.le,
        ← Real.toNNReal_pow ht.le, ENNReal.ofReal]
    rw [himg] at hsm
    rw [ENNReal.ofReal_inv_of_pos (pow_pos ht m), hsm, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos ht m)).ne' ENNReal.ofReal_ne_top,
      one_mul]
  have hpre : (t • ·) ⁻¹' (reducedBoundary volume (⊤ : Opens _) C ∩
        {z : E | t * a ≤ ‖z‖ ∧ ‖z‖ < t * b}) =
      reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | a ≤ ‖w‖ ∧ ‖w‖ < b} := by
    ext w
    change (t • w ∈ reducedBoundary volume (⊤ : Opens _) C ∧
        (t * a ≤ ‖t • w‖ ∧ ‖t • w‖ < t * b)) ↔
      (w ∈ reducedBoundary volume (⊤ : Opens _) C ∧ (a ≤ ‖w‖ ∧ ‖w‖ < b))
    simp only [norm_smul, Real.norm_of_nonneg ht.le, mul_le_mul_iff_right₀ ht,
      mul_lt_mul_iff_right₀ ht]
    refine and_congr_left fun hw ↦ ?_
    have hw0 : w ≠ 0 := norm_pos_iff.mp (ha.trans_le hw.1)
    have htw0 : t • w ≠ 0 := smul_ne_zero ht.ne' hw0
    constructor
    · intro hmem
      exact hC.mem_reducedBoundary_of_mem_perimeterSupport
        ((hC.smul_mem_perimeterSupport ht).mp (reducedBoundary_subset_perimeterSupport hmem)) hw0
    · intro hmem
      exact hC.mem_reducedBoundary_of_mem_perimeterSupport
        ((hC.smul_mem_perimeterSupport ht).mpr (reducedBoundary_subset_perimeterSupport hmem)) htw0
  have h1 := setIntegral_map_equiv e.toMeasurableEquiv
    (f := fun z : E ↦ smoothSecondFFNormSq C z * (‖z‖ ^ 2 / ‖z‖ ^ m))
    (s := reducedBoundary volume (⊤ : Opens _) C ∩ {z : E | t * a ≤ ‖z‖ ∧ ‖z‖ < t * b})
    (μ := μHE[m])
  change ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩ {z : E | t * a ≤ ‖z‖ ∧ ‖z‖ < t * b},
      smoothSecondFFNormSq C z * (‖z‖ ^ 2 / ‖z‖ ^ m) ∂Measure.map (t • · : E → E) μHE[m] =
    ∫ w in (t • ·) ⁻¹' (reducedBoundary volume (⊤ : Opens _) C ∩
        {z : E | t * a ≤ ‖z‖ ∧ ‖z‖ < t * b}),
      smoothSecondFFNormSq C (t • w) * (‖t • w‖ ^ 2 / ‖t • w‖ ^ m) ∂μHE[m] at h1
  rw [hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ht.le m)), smul_eq_mul, hpre] at h1
  have hmeas_ann : MeasurableSet
      (reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | a ≤ ‖w‖ ∧ ‖w‖ < b}) :=
    measurableSet_reducedBoundary_measurability.inter
      ((measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_lt continuous_norm.measurable measurable_const))
  have h2 : ∫ w in reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | a ≤ ‖w‖ ∧ ‖w‖ < b},
        smoothSecondFFNormSq C (t • w) * (‖t • w‖ ^ 2 / ‖t • w‖ ^ m) ∂μHE[m] =
      (t ^ m)⁻¹ * ∫ w in reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | a ≤ ‖w‖ ∧ ‖w‖ < b},
        smoothSecondFFNormSq C w * (‖w‖ ^ 2 / ‖w‖ ^ m) ∂μHE[m] := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hmeas_ann fun w hw ↦ ?_
    have hw0 : w ≠ 0 := norm_pos_iff.mp (ha.trans_le hw.2.1)
    rw [hC.smoothSecondFFNormSq_smul ht (reducedBoundary_subset_perimeterSupport hw.1) hw0,
      norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_pow]
    have ht0 : t ≠ 0 := ht.ne'
    have hwn0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    field_simp
  rw [h2] at h1
  exact mul_left_cancel₀ (inv_ne_zero (pow_pos ht m).ne') h1

/-- Integrability of `|A|² * g` on any bounded annulus away from `0` for continuous `g`. -/
private lemma IsSmoothMinimalCone.integrableOn_secondFF_annulus_mul_continuous
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    {a b : ℝ} (ha : 0 < a) {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : Continuous g) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ smoothSecondFFNormSq C z * g z)
      (reducedBoundary volume (⊤ : Opens _) C ∩ {z | a ≤ ‖z‖ ∧ ‖z‖ < b}) μHE[m] := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let K : Set E := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : E) b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun z hz ↦ by simpa [mem_closedBall_zero_iff] using hz.2)
  have h0K : (0 : E) ∉ K := fun h ↦ by simp only [K, mem_ofPred_eq, norm_zero] at h; linarith
  obtain ⟨W, A2, _, hKW, hA2_cd, hA2_eq⟩ := hC.exists_contDiff_secondFF_extension hK_cpt h0K
  have hint_K := integrableOn_reducedBoundary_inter_of_eq_continuous hC.isMinimizer.1 hK_cpt
    (hA2_cd.continuous.mul hg) fun z hz ↦ by
      simp only [Pi.mul_apply]
      rw [hA2_eq z ⟨reducedBoundary_subset_perimeterSupport hz.1, hKW hz.2⟩]
  exact hint_K.mono_set (inter_subset_inter_right _ fun z hz ↦ ⟨hz.1, hz.2.le⟩)

/-- Integrability of `|A|² (‖z‖² / ‖z‖^m)` on every bounded annulus away from `0`. -/
private lemma IsSmoothMinimalCone.integrableOn_secondFF_annulus
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        smoothSecondFFNormSq C z * (‖z‖ ^ 2 / ‖z‖ ^ m))
      (reducedBoundary volume (⊤ : Opens _) C ∩ {z | a ≤ ‖z‖ ∧ ‖z‖ < b}) μHE[m] := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hg_cont : Continuous (fun z : E ↦ ‖z‖ ^ 2 / max (‖z‖ ^ m) (a ^ m)) :=
    (continuous_norm.pow 2).div ((continuous_norm.pow m).max continuous_const) fun z ↦
      (lt_of_lt_of_le (pow_pos ha m) (le_max_right _ _)).ne'
  refine (hC.integrableOn_secondFF_annulus_mul_continuous (b := b) ha hg_cont).congr_fun
    (fun z hz ↦ ?_) (measurableSet_reducedBoundary_measurability.inter
      ((measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_lt continuous_norm.measurable measurable_const)))
  dsimp only
  rw [max_eq_left (pow_le_pow_left₀ ha.le hz.2.1 m)]

/-- Dyadic decomposition of the scale-invariant curvature integral on `{1 ≤ ‖z‖ < 2^K}`. -/
private lemma IsSmoothMinimalCone.integral_secondFF_annulus_pow_two
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C) (K : ℕ) :
    ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩ {z | 1 ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ K},
        smoothSecondFFNormSq C z * (‖z‖ ^ 2 / ‖z‖ ^ m) ∂μHE[m] =
      (K : ℝ) * ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩ {z | 1 ≤ ‖z‖ ∧ ‖z‖ < 2},
        smoothSecondFFNormSq C z * (‖z‖ ^ 2 / ‖z‖ ^ m) ∂μHE[m] := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let f : E → ℝ := fun z ↦ smoothSecondFFNormSq C z * (‖z‖ ^ 2 / ‖z‖ ^ m)
  induction K with
  | zero =>
    have hem : reducedBoundary volume (⊤ : Opens _) C ∩ {z : E | 1 ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ 0} =
        ∅ := by
      ext z
      simp only [pow_zero, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ h; linarith [h.1, h.2]
    rw [hem, setIntegral_empty, Nat.cast_zero, zero_mul]
  | succ k ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hunion : reducedBoundary volume (⊤ : Opens _) C ∩
          {z : E | 1 ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ (k + 1)} =
        (reducedBoundary volume (⊤ : Opens _) C ∩ {z : E | 1 ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ k}) ∪
        (reducedBoundary volume (⊤ : Opens _) C ∩
          {z : E | (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ (k + 1)}) := by
      ext z; simp only [mem_inter_iff, mem_union]
      constructor
      · rintro ⟨hz, h1, h2⟩
        rcases lt_or_ge ‖z‖ ((2 : ℝ) ^ k) with hlt | hge
        · exact Or.inl ⟨hz, h1, hlt⟩
        · exact Or.inr ⟨hz, hge, h2⟩
      · rintro (⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩)
        · exact ⟨hz, h1, h2.trans_le (by rw [pow_succ]; linarith)⟩
        · exact ⟨hz, hpow.trans h1, h2⟩
    have hdisj : Disjoint
        (reducedBoundary volume (⊤ : Opens _) C ∩ {z : E | 1 ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ k})
        (reducedBoundary volume (⊤ : Opens _) C ∩
          {z : E | (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ (k + 1)}) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2.not_ge h2.2.1
    have hmeas2 : MeasurableSet (reducedBoundary volume (⊤ : Opens _) C ∩
        {z : E | (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ (k + 1)}) :=
      measurableSet_reducedBoundary_measurability.inter
        ((measurableSet_le measurable_const continuous_norm.measurable).inter
          (measurableSet_lt continuous_norm.measurable measurable_const))
    have hscale : ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩
          {z : E | (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ (k + 1)}, f z ∂μHE[m] =
        ∫ z in reducedBoundary volume (⊤ : Opens _) C ∩ {z : E | 1 ≤ ‖z‖ ∧ ‖z‖ < 2},
          f z ∂μHE[m] := by
      have hsc := hC.integral_secondFF_annulus_scale (a := 1) (b := 2) (t := (2 : ℝ) ^ k)
        one_pos (pow_pos two_pos k)
      rwa [mul_one, ← pow_succ] at hsc
    rw [hunion, setIntegral_union hdisj hmeas2
      (hC.integrableOn_secondFF_annulus one_pos)
      (hC.integrableOn_secondFF_annulus (pow_pos two_pos k)), ih, hscale]
    push_cast; ring

/-- **Simons curvature vanishing theorem (`2 ≤ m ≤ 6`)**: every smooth minimal cone
`C ⊂ ℝ^{m+1}` with `2 ≤ m ≤ 6` has identically vanishing second fundamental form away from `0`. -/
theorem IsSmoothMinimalCone.smoothSecondFFNormSq_eq_zero
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hm2 : 2 ≤ m) (hm6 : m ≤ 6)
    (hC : IsSmoothMinimalCone C) {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ perimeterSupport (⊤ : Opens _) C) (hz0 : z ≠ 0) :
    smoothSecondFFNormSq C z = 0 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let f : E → ℝ := fun w ↦ smoothSecondFFNormSq C w * (‖w‖ ^ 2 / ‖w‖ ^ m)
  let J : ℝ := ∫ w in reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | 1 ≤ ‖w‖ ∧ ‖w‖ < 2},
    f w ∂μHE[m]
  have hmeas_int (a b : ℝ) : MeasurableSet
      (reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | a ≤ ‖w‖ ∧ ‖w‖ < b}) :=
    measurableSet_reducedBoundary_measurability.inter
      ((measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_lt continuous_norm.measurable measurable_const))
  have hJ_nn : 0 ≤ J := setIntegral_nonneg (hmeas_int 1 2)
    fun w _ ↦ mul_nonneg (smoothSecondFFNormSq_nonneg C w) (by positivity)
  let β : ℝ := (4 - (m : ℝ)) / 2
  have hβ_abs : |β| ≤ 1 := by
    have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num [β]
  have hβ_gap : 1 ≤ 2 - β ^ 2 := by
    have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num [β]
  let M₀ : ℝ := (1 + 2 * smoothStepDownBound) ^ 2
  have hr_pow (r : ℝ) (hr : 0 < r) : (r ^ (β - 1)) ^ 2 = r ^ 2 / r ^ m := by
    rw [← Real.rpow_natCast (r ^ (β - 1)) 2, ← Real.rpow_mul hr.le,
      show (β - 1) * ((2 : ℕ) : ℝ) = (2 : ℝ) - (m : ℝ) by dsimp only [β]; push_cast; ring,
      Real.rpow_sub hr, Real.rpow_two, Real.rpow_natCast]
  have hdyadic (K : ℕ) (hK : 1 ≤ K) : (K : ℝ) * J ≤ 2 * M₀ * J := by
    let R : ℝ := (2 : ℝ) ^ K
    have hR2 : 2 ≤ R := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
      simpa [R] using this
    have hR_pos : 0 < R := by linarith
    let η : ℝ → ℝ := fun r ↦ (1 - smoothStepDown (1 / 2) 1 r) * smoothStepDown 1 2 (r / R)
    let φ : ℝ → ℝ := fun r ↦ η r * r ^ β
    let ζ : E → ℝ := fun w ↦ φ ‖w‖
    have hη_cd : ContDiff ℝ 2 η :=
      (contDiff_const.sub ((contDiff_smoothStepDown (1 / 2) 1).of_le (by simp))).mul
        (((contDiff_smoothStepDown 1 2).of_le (by simp)).comp (contDiff_id.div_const R))
    have hη_zero_lo {r : ℝ} (hr : r ≤ 1 / 2) : η r = 0 := by
      dsimp only [η]
      rw [smoothStepDown_eq_one (by norm_num : (1 / 2 : ℝ) < 1) hr]
      ring
    have hη_zero_hi {r : ℝ} (hr : 2 * R ≤ r) : η r = 0 := by
      have hdiv : (2 : ℝ) ≤ r / R := (le_div_iff₀ hR_pos).mpr hr
      dsimp only [η]
      rw [smoothStepDown_eq_zero (by norm_num : (1 : ℝ) < 2) hdiv]
      ring
    have hη_tsupp : tsupport η ⊆ Ioi 0 :=
      (closure_minimal (fun r hr ↦ by
        simp only [mem_Ici]
        by_contra hlt; push Not at hlt
        exact hr (hη_zero_lo hlt.le)) isClosed_Ici).trans
        (fun r hr ↦ lt_of_lt_of_le (by norm_num) hr)
    have hφ_cd : ContDiff ℝ 2 φ :=
      contDiff_mul_of_tsupport_subset isOpen_Ioi hη_cd hη_tsupp
        (fun r (hr : 0 < r) ↦ (Real.contDiffAt_rpow_const_of_ne hr.ne').contDiffWithinAt)
    have hζ_zero_near0 : ζ =ᶠ[𝓝 (0 : E)] 0 := by
      filter_upwards [ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      simp only [ζ, φ, Pi.zero_apply, mem_ball_zero_iff] at hx ⊢
      rw [hη_zero_lo hx.le, zero_mul]
    have hζ_cd : ContDiff ℝ 2 ζ := by
      rw [contDiff_iff_contDiffAt]
      intro w
      by_cases hw : w = 0
      · subst hw; exact contDiffAt_const.congr_of_eventuallyEq hζ_zero_near0
      · exact hφ_cd.contDiffAt.comp w (contDiffAt_norm ℝ hw)
    have hζ_hc : HasCompactSupport ζ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
        (subset_closure.trans (closure_minimal (fun w hw ↦ by
          rw [mem_closedBall_zero_iff]
          by_contra hgt; push Not at hgt
          exact hw (by simp [ζ, φ, hη_zero_hi hgt.le])) isClosed_closedBall))
    have hζ0 : (0 : E) ∉ tsupport ζ := by
      have hsub : tsupport ζ ⊆ {w : E | 1 / 2 ≤ ‖w‖} :=
        closure_minimal (fun w hw ↦ by
          rw [mem_ofPred_eq]
          by_contra hlt; push Not at hlt
          exact hw (by simp [ζ, φ, hη_zero_lo hlt.le]))
          (isClosed_le continuous_const continuous_norm)
      intro h0
      have := hsub h0
      simp only [mem_ofPred_eq, norm_zero] at this
      linarith
    have hderiv_η (r : ℝ) : HasDerivAt η
        (smoothBumpIoo (1 / 2) 1 r * smoothStepDown 1 2 (r / R) +
          (1 - smoothStepDown (1 / 2) 1 r) * (-smoothBumpIoo 1 2 (r / R) * R⁻¹)) r := by
      have h1 : HasDerivAt (fun x ↦ 1 - smoothStepDown (1 / 2) 1 x)
          (smoothBumpIoo (1 / 2) 1 r) r := by
        simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_smoothStepDown (1 / 2) 1 r)
      have h2 : HasDerivAt (fun x ↦ smoothStepDown 1 2 (x / R))
          (-smoothBumpIoo 1 2 (r / R) * R⁻¹) r := by
        have hcomp := (hasDerivAt_smoothStepDown 1 2 (r / R)).comp r ((hasDerivAt_id r).div_const R)
        simpa [Function.comp_def, one_div] using hcomp
      exact h1.mul h2
    have hderiv_φ {r : ℝ} (hr : 0 < r) :
        deriv φ r = deriv η r * r ^ β + η r * (β * r ^ (β - 1)) := by
      have h1 := (hderiv_η r).fun_mul (Real.hasDerivAt_rpow_const (p := β) (Or.inl hr.ne'))
      rw [h1.deriv, (hderiv_η r).deriv]
    have htp_eq {w : E} (hw : w ∈ reducedBoundary volume (⊤ : Opens _) C) (hw0 : w ≠ 0) :
        ‖tangentialProj (outerNormal volume (⊤ : Opens _) C w) (∇ ζ w)‖ ^ 2 =
          (deriv φ ‖w‖) ^ 2 := by
      have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hwn0 : ‖w‖ ≠ 0 := hwn_pos.ne'
      have hnorm_fd : HasFDerivAt (fun x : E ↦ ‖x‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
        have hsq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
          simpa [fderiv_norm_sq_apply, two_smul] using (hasStrictFDerivAt_norm_sq w).hasFDerivAt
        have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hwn_pos).ne').comp_hasFDerivAt w hsq
        change HasFDerivAt (fun x : E ↦ √(‖x‖ ^ 2)) _ w at hsqrt
        have heq : (fun x : E ↦ √(‖x‖ ^ 2)) = fun x : E ↦ ‖x‖ :=
          funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
        rw [heq] at hsqrt
        refine hsqrt.congr_fderiv ?_
        ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq hwn_pos.le]
        field_simp
      have hζ_fd : HasFDerivAt ζ ((deriv φ ‖w‖ * ‖w‖⁻¹) • innerSL ℝ w) w := by
        have h1 := (hφ_cd.differentiable (by norm_num) ‖w‖).hasDerivAt.comp_hasFDerivAt w hnorm_fd
        refine h1.congr_fderiv ?_
        ext v; simp [mul_assoc]
      have hgrad : ∇ ζ w = (deriv φ ‖w‖ * ‖w‖⁻¹) • w := by
        refine ext_inner_right ℝ fun v ↦ ?_
        change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ζ w), v⟫ = _
        rw [InnerProductSpace.toDual_symm_apply, hζ_fd.fderiv,
          smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
      rw [hgrad, map_smul, tangentialProj_apply,
        real_inner_comm w (outerNormal volume (⊤ : Opens _) C w),
        hC.inner_self_outerNormal_eq_zero (reducedBoundary_subset_perimeterSupport hw) hw0,
        zero_smul, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
      field_simp
    have hdφ_zero_outside {r : ℝ} (hr : 0 < r) (hout : r < 1 / 2 ∨ 2 * R ≤ r) :
        deriv φ r = 0 := by
      rw [hderiv_φ hr, (hderiv_η r).deriv]
      rcases hout with hlo | hhi
      · rw [hη_zero_lo hlo.le, smoothBumpIoo_eq_zero_of_le (by norm_num) hlo.le,
          smoothStepDown_eq_one (by norm_num : (1 / 2 : ℝ) < 1) hlo.le]
        ring
      · have hdiv : (2 : ℝ) ≤ r / R := (le_div_iff₀ hR_pos).mpr hhi
        rw [hη_zero_hi hhi, smoothStepDown_eq_zero (by norm_num : (1 : ℝ) < 2) hdiv,
          smoothBumpIoo_eq_zero_of_ge (by norm_num : (1 : ℝ) < 2) hdiv]
        ring
    have hdφ_mid {r : ℝ} (hr1 : 1 ≤ r) (hrR : r < R) :
        φ r = r ^ β ∧ (deriv φ r) ^ 2 = β ^ 2 * (r ^ 2 / r ^ m) := by
      have hr : 0 < r := by linarith
      have hdiv : r / R ≤ 1 := (div_le_one hR_pos).mpr hrR.le
      have hη1 : η r = 1 := by
        dsimp only [η]
        rw [smoothStepDown_eq_zero (by norm_num : (1 / 2 : ℝ) < 1) hr1,
          smoothStepDown_eq_one (by norm_num : (1 : ℝ) < 2) hdiv]
        ring
      have hdη0 : deriv η r = 0 := by
        rw [(hderiv_η r).deriv, smoothBumpIoo_eq_zero_of_ge (by norm_num) hr1,
          smoothBumpIoo_eq_zero_of_le (by norm_num) hdiv]
        ring
      refine ⟨by simp [φ, hη1], ?_⟩
      rw [hderiv_φ hr, hη1, hdη0, zero_mul, zero_add, one_mul, mul_pow, hr_pow r hr]
    have hdφ_trans {r : ℝ} (hr_lo : 1 / 2 ≤ r) (hr_hi : r < 2 * R)
        (htr : r < 1 ∨ R ≤ r) : (deriv φ r) ^ 2 ≤ M₀ * (r ^ 2 / r ^ m) := by
      have hr : 0 < r := by linarith
      have hη_nn : 0 ≤ η r := mul_nonneg
        (sub_nonneg.mpr (smoothStepDown_le_one (by norm_num) r))
        (smoothStepDown_nonneg (by norm_num) (r / R))
      have hη_le : η r ≤ 1 := by
        have h1 : 1 - smoothStepDown (1 / 2) 1 r ≤ 1 := by
          linarith [smoothStepDown_nonneg (by norm_num : (1 / 2 : ℝ) < 1) r]
        have h2 := smoothStepDown_nonneg (by norm_num : (1 : ℝ) < 2) (r / R)
        have h3 := smoothStepDown_le_one (by norm_num : (1 : ℝ) < 2) (r / R)
        dsimp only [η]
        nlinarith
      have hr_dη : r * |deriv η r| ≤ 2 * smoothStepDownBound := by
        rw [(hderiv_η r).deriv]
        rcases htr with hlt1 | hgeR
        · have hdiv : r / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith)
          rw [smoothStepDown_eq_one (by norm_num : (1 : ℝ) < 2) hdiv,
            smoothBumpIoo_eq_zero_of_le (by norm_num) hdiv]
          simp only [mul_one, neg_zero, zero_mul, mul_zero, add_zero]
          have hb := abs_deriv_smoothStepDown_le (a := (1 / 2 : ℝ)) (b := 1) (by norm_num) r
          rw [(hasDerivAt_smoothStepDown (1 / 2) 1 r).deriv, abs_neg] at hb
          have hb' : |smoothBumpIoo (1 / 2) 1 r| ≤ 2 * smoothStepDownBound := by
            linarith [show ((1 : ℝ) - 1 / 2)⁻¹ * smoothStepDownBound = 2 * smoothStepDownBound
              by norm_num]
          nlinarith [abs_nonneg (smoothBumpIoo (1 / 2) 1 r)]
        · have hr1 : (1 : ℝ) ≤ r := by linarith
          rw [smoothBumpIoo_eq_zero_of_ge (by norm_num) hr1,
            smoothStepDown_eq_zero (by norm_num : (1 / 2 : ℝ) < 1) hr1]
          simp only [zero_mul, sub_zero, one_mul, zero_add, abs_mul, abs_neg,
            abs_of_pos (inv_pos.mpr hR_pos)]
          have hb := abs_deriv_smoothStepDown_le (a := (1 : ℝ)) (b := 2) (by norm_num) (r / R)
          rw [(hasDerivAt_smoothStepDown 1 2 (r / R)).deriv, abs_neg] at hb
          have hb' : |smoothBumpIoo 1 2 (r / R)| ≤ smoothStepDownBound := by
            linarith [show ((2 : ℝ) - 1)⁻¹ * smoothStepDownBound = smoothStepDownBound
              by norm_num]
          have hdiv : r * R⁻¹ ≤ 2 := by
            rw [← div_eq_mul_inv]; exact (div_le_iff₀ hR_pos).mpr hr_hi.le
          calc r * (|smoothBumpIoo 1 2 (r / R)| * R⁻¹)
              = (r * R⁻¹) * |smoothBumpIoo 1 2 (r / R)| := by ring
            _ ≤ 2 * smoothStepDownBound :=
                mul_le_mul hdiv hb' (abs_nonneg _) (by norm_num)
      have hr_split : r ^ β = r ^ (β - 1) * r := by
        rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
      have hfactor : deriv φ r = r ^ (β - 1) * (β * η r + r * deriv η r) := by
        rw [hderiv_φ hr, hr_split]; ring
      have habs : |β * η r + r * deriv η r| ≤ 1 + 2 * smoothStepDownBound := by
        calc |β * η r + r * deriv η r|
            ≤ |β * η r| + |r * deriv η r| := abs_add_le _ _
          _ = |β| * η r + r * |deriv η r| := by
              rw [abs_mul β (η r), abs_mul r (deriv η r), abs_of_nonneg hη_nn, abs_of_pos hr]
          _ ≤ 1 * 1 + 2 * smoothStepDownBound :=
              add_le_add (mul_le_mul hβ_abs hη_le hη_nn zero_le_one) hr_dη
          _ = 1 + 2 * smoothStepDownBound := by ring
      rw [hfactor, mul_pow, hr_pow r hr, mul_comm (r ^ 2 / r ^ m)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    -- Apply global Simons radial inequality to `ζ`.
    have hsim := hC.integral_radial_simons_le (by omega) hζ_cd hζ_hc hζ0
    let A_all := reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ < 2 * R}
    let A_lo := reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ < 1}
    let A_mid := reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | 1 ≤ ‖w‖ ∧ ‖w‖ < R}
    let A_hi := reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | R ≤ ‖w‖ ∧ ‖w‖ < 2 * R}
    have hlhs_eq : ∫ w in reducedBoundary volume (⊤ : Opens _) C,
          ‖w‖⁻¹ ^ 2 * smoothSecondFFNormSq C w * ζ w ^ 2 ∂μHE[m] =
        ∫ w in A_all, ‖w‖⁻¹ ^ 2 * smoothSecondFFNormSq C w * ζ w ^ 2 ∂μHE[m] :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        measurableSet_reducedBoundary_measurability.nullMeasurableSet
        inter_subset_left (Eventually.of_forall fun w ⟨hw, hnot⟩ ↦ by
          have hout : ‖w‖ < 1 / 2 ∨ 2 * R ≤ ‖w‖ := by
            by_contra h; push Not at h; exact hnot ⟨hw, h.1, h.2⟩
          rcases hout with hlo | hhi
          · simp [ζ, φ, hη_zero_lo hlo.le]
          · simp [ζ, φ, hη_zero_hi hhi])
    have hrhs_eq : ∫ w in reducedBoundary volume (⊤ : Opens _) C,
          smoothSecondFFNormSq C w *
            ‖tangentialProj (outerNormal volume (⊤ : Opens _) C w) (∇ ζ w)‖ ^ 2 ∂μHE[m] =
        ∫ w in A_all, smoothSecondFFNormSq C w * (deriv φ ‖w‖) ^ 2 ∂μHE[m] := by
      have h1 : ∫ w in reducedBoundary volume (⊤ : Opens _) C,
            smoothSecondFFNormSq C w *
              ‖tangentialProj (outerNormal volume (⊤ : Opens _) C w) (∇ ζ w)‖ ^ 2 ∂μHE[m] =
          ∫ w in A_all, smoothSecondFFNormSq C w *
            ‖tangentialProj (outerNormal volume (⊤ : Opens _) C w) (∇ ζ w)‖ ^ 2 ∂μHE[m] :=
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          measurableSet_reducedBoundary_measurability.nullMeasurableSet
          inter_subset_left (Eventually.of_forall fun w ⟨hw, hnot⟩ ↦ by
            by_cases hw0 : w = 0
            · subst hw0
              have hgr0 : ∇ ζ (0 : E) = 0 := by
                change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ζ 0) = 0
                have hzero_eq : (0 : E → ℝ) = fun _ ↦ (0 : ℝ) := rfl
                rw [hζ_zero_near0.fderiv_eq, hzero_eq, fderiv_const_apply, map_zero]
              simp [hgr0]
            · have hout : ‖w‖ < 1 / 2 ∨ 2 * R ≤ ‖w‖ := by
                by_contra h; push Not at h; exact hnot ⟨hw, h.1, h.2⟩
              rw [htp_eq hw hw0, hdφ_zero_outside (norm_pos_iff.mpr hw0) hout]; ring)
      rw [h1]
      exact setIntegral_congr_fun (hmeas_int (1 / 2) (2 * R)) fun w hw ↦ by
        rw [htp_eq hw.1 (norm_pos_iff.mp (by linarith [hw.2.1]))]
    have hlhs_int : IntegrableOn
        (fun w : E ↦ ‖w‖⁻¹ ^ 2 * smoothSecondFFNormSq C w * ζ w ^ 2) A_all μHE[m] := by
      have hg_c : Continuous (fun w : E ↦ (max ‖w‖ (1 / 2))⁻¹ ^ 2 * ζ w ^ 2) :=
        (((continuous_norm.max continuous_const).inv₀ fun w ↦
          (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne').pow 2).mul
          (hζ_cd.continuous.pow 2)
      refine (hC.integrableOn_secondFF_annulus_mul_continuous (a := 1 / 2) (b := 2 * R)
        (by norm_num) hg_c).congr_fun (fun w hw ↦ ?_) (hmeas_int (1 / 2) (2 * R))
      dsimp only
      rw [max_eq_left hw.2.1]; ring
    have hlhs_ge : 2 * ((K : ℝ) * J) ≤
        2 * ∫ w in A_all, ‖w‖⁻¹ ^ 2 * smoothSecondFFNormSq C w * ζ w ^ 2 ∂μHE[m] := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [← hC.integral_secondFF_annulus_pow_two K]
      calc ∫ w in A_mid, f w ∂μHE[m]
          = ∫ w in A_mid, ‖w‖⁻¹ ^ 2 * smoothSecondFFNormSq C w * ζ w ^ 2 ∂μHE[m] :=
            setIntegral_congr_fun (hmeas_int 1 R) fun w hw ↦ by
              have hwn : 0 < ‖w‖ := by linarith [hw.2.1]
              have hpow_eq : ‖w‖⁻¹ ^ 2 * (‖w‖ ^ β) ^ 2 = ‖w‖ ^ 2 / ‖w‖ ^ m := by
                rw [← hr_pow ‖w‖ hwn, Real.rpow_sub hwn, Real.rpow_one, div_eq_mul_inv, mul_pow]
                ring
              dsimp only [f, ζ]
              rw [(hdφ_mid hw.2.1 hw.2.2).1, ← hpow_eq]; ring
        _ ≤ ∫ w in A_all, ‖w‖⁻¹ ^ 2 * smoothSecondFFNormSq C w * ζ w ^ 2 ∂μHE[m] :=
            setIntegral_mono_set hlhs_int
              (Eventually.of_forall fun w ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
                (smoothSecondFFNormSq_nonneg C w)) (sq_nonneg _))
              (Eventually.of_forall fun w hw ↦ ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩)
    have hrhs_int : IntegrableOn (fun w : E ↦ smoothSecondFFNormSq C w * (deriv φ ‖w‖) ^ 2)
        A_all μHE[m] :=
      hC.integrableOn_secondFF_annulus_mul_continuous (a := 1 / 2) (b := 2 * R) (by norm_num)
        (((hφ_cd.continuous_deriv (by norm_num)).comp continuous_norm).pow 2)
    have hsplit1 : A_all = (A_lo ∪ A_mid) ∪ A_hi := by
      ext w; simp only [A_all, A_lo, A_mid, A_hi, mem_inter_iff, mem_union]
      constructor
      · rintro ⟨hw, h1, h2⟩
        rcases lt_or_ge ‖w‖ 1 with hlt1 | hge1
        · exact Or.inl (Or.inl ⟨hw, h1, hlt1⟩)
        · rcases lt_or_ge ‖w‖ R with hltR | hgeR
          · exact Or.inl (Or.inr ⟨hw, hge1, hltR⟩)
          · exact Or.inr ⟨hw, hgeR, h2⟩
      · rintro ((⟨hw, h1, h2⟩ | ⟨hw, h1, h2⟩) | ⟨hw, h1, h2⟩) <;>
          exact ⟨hw, by linarith, by linarith⟩
    have hdisj1 : Disjoint (A_lo ∪ A_mid) A_hi :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by rcases h1 with h | h <;> linarith [h.2.2, h2.2.1]
    have hdisj2 : Disjoint A_lo A_mid :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2.not_ge h2.2.1
    have hsub_lm : A_lo ∪ A_mid ⊆ A_all := hsplit1 ▸ subset_union_left
    have hrhs_le : ∫ w in A_all, smoothSecondFFNormSq C w * (deriv φ ‖w‖) ^ 2 ∂μHE[m] ≤
        M₀ * J + β ^ 2 * ((K : ℝ) * J) + M₀ * J := by
      rw [hsplit1, setIntegral_union hdisj1 (hmeas_int R (2 * R))
        (hrhs_int.mono_set hsub_lm) (hrhs_int.mono_set (hsplit1 ▸ subset_union_right)),
        setIntegral_union hdisj2 (hmeas_int 1 R)
        (hrhs_int.mono_set (subset_union_left.trans hsub_lm))
        (hrhs_int.mono_set (subset_union_right.trans hsub_lm))]
      have hlo_le : ∫ w in A_lo, smoothSecondFFNormSq C w * (deriv φ ‖w‖) ^ 2 ∂μHE[m] ≤
          M₀ * J := by
        have hsc : ∫ w in A_lo, f w ∂μHE[m] = J := by
          simpa [A_lo, f, J] using hC.integral_secondFF_annulus_scale (a := 1) (b := 2)
            (t := (1 / 2 : ℝ)) one_pos (by norm_num)
        rw [← hsc, ← integral_const_mul]
        refine setIntegral_mono_on (hrhs_int.mono_set (subset_union_left.trans hsub_lm))
          ((hC.integrableOn_secondFF_annulus (by norm_num)).const_mul M₀)
          (hmeas_int (1 / 2) 1) fun w hw ↦ ?_
        have h1 := hdφ_trans hw.2.1 (by linarith [hw.2.2]) (Or.inl hw.2.2)
        have h2 := mul_le_mul_of_nonneg_left h1 (smoothSecondFFNormSq_nonneg C w)
        dsimp only [f]; linarith
      have hmid_eq : ∫ w in A_mid, smoothSecondFFNormSq C w * (deriv φ ‖w‖) ^ 2 ∂μHE[m] =
          β ^ 2 * ((K : ℝ) * J) := by
        rw [← hC.integral_secondFF_annulus_pow_two K, ← integral_const_mul]
        refine setIntegral_congr_fun (hmeas_int 1 R) fun w hw ↦ ?_
        rw [(hdφ_mid hw.2.1 hw.2.2).2]; ring
      have hhi_le : ∫ w in A_hi, smoothSecondFFNormSq C w * (deriv φ ‖w‖) ^ 2 ∂μHE[m] ≤
          M₀ * J := by
        have hsc : ∫ w in A_hi, f w ∂μHE[m] = J := by
          simpa [A_hi, f, J, mul_one, mul_comm] using
            hC.integral_secondFF_annulus_scale (a := 1) (b := 2) (t := R) one_pos hR_pos
        rw [← hsc, ← integral_const_mul]
        refine setIntegral_mono_on (hrhs_int.mono_set (hsplit1 ▸ subset_union_right))
          ((hC.integrableOn_secondFF_annulus hR_pos).const_mul M₀)
          (hmeas_int R (2 * R)) fun w hw ↦ ?_
        have h1 := hdφ_trans (by linarith [hw.2.1]) hw.2.2 (Or.inr hw.2.1)
        have h2 := mul_le_mul_of_nonneg_left h1 (smoothSecondFFNormSq_nonneg C w)
        dsimp only [f]; linarith
      linarith
    rw [hlhs_eq, hrhs_eq] at hsim
    have hcomb : (2 - β ^ 2) * ((K : ℝ) * J) ≤ 2 * M₀ * J := by linarith
    have hKJ_nn : 0 ≤ (K : ℝ) * J := mul_nonneg (Nat.cast_nonneg K) hJ_nn
    nlinarith
  -- Letting `K > 2 * M₀` forces `J = 0`.
  have hJ_zero : J = 0 := by
    by_contra hne
    have hJ_pos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hne)
    let K : ℕ := Nat.floor (2 * M₀) + 1
    have hK_ge : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    have hK_gt : 2 * M₀ < (K : ℝ) := by simpa [K] using Nat.lt_floor_add_one (2 * M₀)
    have hle := hdyadic K hK_ge
    nlinarith
  -- Rescale `z` into `{1 < ‖z₀‖ < 2}` and deduce `|A|(z₀) = 0` from `J = 0` inside a chart.
  let t : ℝ := (3 / 2) * ‖z‖⁻¹
  have ht : 0 < t := mul_pos (by norm_num) (inv_pos.mpr (norm_pos_iff.mpr hz0))
  let z₀ : E := t • z
  have hz₀_supp : z₀ ∈ perimeterSupport (⊤ : Opens _) C :=
    (hC.smul_mem_perimeterSupport ht).mpr hz
  have hz₀_norm : ‖z₀‖ = 3 / 2 := by
    simp only [z₀, t, norm_smul, Real.norm_of_nonneg ht.le]
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    field_simp
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (by rw [hz₀_norm]; norm_num)
  have hA_z₀_zero : smoothSecondFFNormSq C z₀ = 0 := by
    by_contra hne
    have hpos : 0 < smoothSecondFFNormSq C z₀ :=
      lt_of_le_of_ne (smoothSecondFFNormSq_nonneg C z₀) (Ne.symm hne)
    obtain ⟨c, hdom⟩ := hC.smooth_off_zero z₀ hz₀_supp hz₀_ne
    obtain ⟨hy₀, hmap₀⟩ := c.map_coord_eq ⟨hz₀_supp, hdom⟩
    let y₀ := c.coord z₀
    have hnorm_c : ContinuousAt (fun y ↦ ‖c.map y‖) y₀ :=
      (c.contDiffOn_map.continuousOn.continuousAt (isOpen_ball.mem_nhds hy₀)).norm
    have hf_c : ContinuousAt (fun y ↦ f (c.map y)) y₀ :=
      ((contDiffOn_smoothSecondFFNormSq_comp_map hC.isMinimizer.1 c).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hy₀)).mul
        ((hnorm_c.pow 2).div (hnorm_c.pow m) (by rw [hmap₀, hz₀_norm]; positivity))
    let ε : ℝ := f z₀ / 2
    have hε_pos : 0 < ε := by dsimp only [ε, f]; rw [hz₀_norm]; positivity
    have hnhds : {y : EuclideanSpace ℝ (Fin m) |
        y ∈ ball 0 c.radius ∧ 1 < ‖c.map y‖ ∧ ‖c.map y‖ < 2 ∧ ε < f (c.map y)} ∈ 𝓝 y₀ := by
      have h1 : ball (0 : EuclideanSpace ℝ (Fin m)) c.radius ∈ 𝓝 y₀ := isOpen_ball.mem_nhds hy₀
      have h2 : (fun y ↦ ‖c.map y‖) ⁻¹' Ioi 1 ∈ 𝓝 y₀ :=
        hnorm_c.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by rw [hmap₀, hz₀_norm]; norm_num))
      have h3 : (fun y ↦ ‖c.map y‖) ⁻¹' Iio 2 ∈ 𝓝 y₀ :=
        hnorm_c.preimage_mem_nhds (isOpen_Iio.mem_nhds (by rw [hmap₀, hz₀_norm]; norm_num))
      have h4 : (fun y ↦ f (c.map y)) ⁻¹' Ioi ε ∈ 𝓝 y₀ :=
        hf_c.preimage_mem_nhds
          (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by rw [hmap₀]; dsimp only [ε] at hε_pos ⊢; linarith)))
      filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4 using ⟨hy1, hy2, hy3, hy4⟩
    obtain ⟨δ₀, hδ₀, hball_sub₀⟩ := Metric.mem_nhds_iff.mp hnhds
    let δ : ℝ := δ₀ / 2
    have hδ : 0 < δ := half_pos hδ₀
    have hcl_sub : closedBall y₀ δ ⊆ ball 0 c.radius := fun y hy ↦
      (hball_sub₀ (closedBall_subset_ball (half_lt_self hδ₀) hy)).1
    have hball_sub : ball y₀ δ ⊆ {y : EuclideanSpace ℝ (Fin m) |
        y ∈ ball 0 c.radius ∧ 1 < ‖c.map y‖ ∧ ‖c.map y‖ < 2 ∧ ε < f (c.map y)} :=
      (ball_subset_ball (half_le_self hδ₀.le)).trans hball_sub₀
    let U : Set E := c.openDom ∩ c.coord ⁻¹' ball y₀ δ
    have hU_open : IsOpen U :=
      c.isOpen_openDom.inter (isOpen_ball.preimage c.contDiff_coord.continuous)
    let g : E → ℝ := U.indicator (fun _ ↦ ε)
    have hg_meas : Measurable g := measurable_const.indicator hU_open.measurableSet
    have hSU_sub : reducedBoundary volume (⊤ : Opens _) C ∩ U ⊆
        reducedBoundary volume (⊤ : Opens _) C ∩ {w : E | 1 ≤ ‖w‖ ∧ ‖w‖ < 2} := by
      rintro w ⟨hw, hdomw, hyw⟩
      have hmapw := (c.map_coord_eq ⟨reducedBoundary_subset_perimeterSupport hw, hdomw⟩).2
      obtain ⟨_, h1, h2, _⟩ := hball_sub hyw
      rw [hmapw] at h1 h2
      exact ⟨hw, h1.le, h2⟩
    have hle_J : ∫ w in reducedBoundary volume (⊤ : Opens _) C ∩ c.openDom, g w ∂μHE[m] ≤ J := by
      have heq_U : ∫ w in reducedBoundary volume (⊤ : Opens _) C ∩ c.openDom, g w ∂μHE[m] =
          ∫ w in reducedBoundary volume (⊤ : Opens _) C ∩ U, g w ∂μHE[m] :=
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (measurableSet_reducedBoundary_measurability.inter
            c.isOpen_openDom.measurableSet).nullMeasurableSet
          (inter_subset_inter_right _ inter_subset_left)
          (Eventually.of_forall fun w ⟨hw, hnot⟩ ↦
            Set.indicator_of_notMem (fun hU ↦ hnot ⟨hw.1, hU⟩) _)
      rw [heq_U]
      have hSU_meas : MeasurableSet (reducedBoundary volume (⊤ : Opens _) C ∩ U) :=
        measurableSet_reducedBoundary_measurability.inter hU_open.measurableSet
      have hint_fU : IntegrableOn f (reducedBoundary volume (⊤ : Opens _) C ∩ U) μHE[m] :=
        (hC.integrableOn_secondFF_annulus one_pos).mono_set hSU_sub
      have hint_gU : IntegrableOn g (reducedBoundary volume (⊤ : Opens _) C ∩ U) μHE[m] :=
        hint_fU.mono' hg_meas.aestronglyMeasurable
          (ae_restrict_of_forall_mem hSU_meas fun w hw ↦ by
            have hmapw := (c.map_coord_eq ⟨reducedBoundary_subset_perimeterSupport hw.1,
              hw.2.1⟩).2
            obtain ⟨_, _, _, h3⟩ := hball_sub hw.2.2
            rw [hmapw] at h3
            simp only [g, Set.indicator_of_mem hw.2, Real.norm_of_nonneg hε_pos.le]
            exact h3.le)
      calc ∫ w in reducedBoundary volume (⊤ : Opens _) C ∩ U, g w ∂μHE[m]
          ≤ ∫ w in reducedBoundary volume (⊤ : Opens _) C ∩ U, f w ∂μHE[m] :=
            setIntegral_mono_on hint_gU hint_fU hSU_meas fun w hw ↦ by
              have hmapw := (c.map_coord_eq ⟨reducedBoundary_subset_perimeterSupport hw.1,
                hw.2.1⟩).2
              obtain ⟨_, _, _, h3⟩ := hball_sub hw.2.2
              rw [hmapw] at h3
              simp only [g, Set.indicator_of_mem hw.2]
              exact h3.le
        _ ≤ J := setIntegral_mono_set (hC.integrableOn_secondFF_annulus one_pos)
            (Eventually.of_forall fun w ↦ mul_nonneg (smoothSecondFFNormSq_nonneg C w)
              (by positivity))
            (Eventually.of_forall hSU_sub)
    have hchart_eq := c.setIntegral_openDom hC.isMinimizer.1 hg_meas.aestronglyMeasurable
    have hpos_int : 0 < ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) c.radius,
        g (c.map y) * (c.scale ^ m * graphAreaElement c.fn y) := by
      have hgrad_c : ContinuousOn (∇ c.fn) (ball 0 c.radius) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
          (c.contDiff.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))
      have harea_c : ContinuousOn (fun y ↦ c.scale ^ m * graphAreaElement c.fn y)
          (ball 0 c.radius) := by
        have heq : (fun y ↦ c.scale ^ m * graphAreaElement c.fn y) =
            fun y ↦ c.scale ^ m * √(1 + ‖∇ c.fn y‖ ^ 2) :=
          funext fun y ↦ by rw [graphAreaElement_apply]
        rw [heq]
        exact continuousOn_const.mul ((continuousOn_const.add (hgrad_c.norm.pow 2)).sqrt)
      have hzero_off : ∀ y ∉ ball y₀ δ,
          g (c.map y) * (c.scale ^ m * graphAreaElement c.fn y) = 0 := fun y hy ↦ by
        have hnot : c.map y ∉ U := fun hU ↦ hy (by simpa [c.coord_map] using hU.2)
        simp [g, Set.indicator_of_notMem hnot]
      have heq_ball : ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) c.radius,
            g (c.map y) * (c.scale ^ m * graphAreaElement c.fn y) =
          ∫ y in ball y₀ δ, g (c.map y) * (c.scale ^ m * graphAreaElement c.fn y) :=
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_ball.nullMeasurableSet
          (ball_subset_closedBall.trans hcl_sub)
          (Eventually.of_forall fun y hy ↦ hzero_off y hy.2)
      rw [heq_ball]
      have harea_int : IntegrableOn (fun y ↦ g (c.map y) * (c.scale ^ m * graphAreaElement c.fn y))
          (ball y₀ δ) := by
        have hint0 := ((harea_c.mono hcl_sub).const_mul ε).integrableOn_compact (μ := volume)
          (isCompact_closedBall y₀ δ)
        refine (hint0.mono_set ball_subset_closedBall).congr_fun (fun y hy ↦ ?_) measurableSet_ball
        have hmem : c.map y ∈ U :=
          ⟨c.map_mem_openDom (hcl_sub (ball_subset_closedBall hy)),
            by simpa [c.coord_map] using hy⟩
        dsimp only [g]
        rw [Set.indicator_of_mem hmem]
      have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin m) ↦ ε * c.scale ^ m)
          (ball y₀ δ) := integrableOn_const measure_ball_lt_top.ne
      have hge_const : ∫ _ in ball y₀ δ, (ε * c.scale ^ m) ≤
          ∫ y in ball y₀ δ, g (c.map y) * (c.scale ^ m * graphAreaElement c.fn y) := by
        refine setIntegral_mono_on hconst_int harea_int measurableSet_ball fun y hy ↦ ?_
        have hmem : c.map y ∈ U :=
          ⟨c.map_mem_openDom (hcl_sub (ball_subset_closedBall hy)),
            by simpa [c.coord_map] using hy⟩
        simp only [g, Set.indicator_of_mem hmem]
        have h1 : 1 ≤ graphAreaElement c.fn y := one_le_graphAreaElement c.fn y
        calc ε * c.scale ^ m = ε * (c.scale ^ m * 1) := by ring
          _ ≤ ε * (c.scale ^ m * graphAreaElement c.fn y) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1 (pow_nonneg c.scale_pos.le m)) hε_pos.le
      have hpos_const : 0 < ∫ _ in ball y₀ δ, (ε * c.scale ^ m) := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_pos (ENNReal.toReal_pos (measure_ball_pos volume y₀ hδ).ne'
          measure_ball_lt_top.ne) (mul_pos hε_pos (pow_pos c.scale_pos m))
      exact lt_of_lt_of_le hpos_const hge_const
    linarith
  have hsc := hC.smoothSecondFFNormSq_smul ht hz hz0
  rw [show t • z = z₀ from rfl, hA_z₀_zero] at hsc
  exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero 2 (inv_ne_zero ht.ne'))

end SimonsVanishing

end TauCeti

module

public import PaperLib.Geometry.MeanCurvatureBernstein.MeanCurvatureType

import PaperLib.Geometry.MeanCurvatureBernstein.AreaBlowup
import PaperLib.Geometry.MeanCurvatureBernstein.GraphCutoff
import PaperLib.Geometry.MeanCurvatureBernstein.GraphGaussBonnet
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Proof of Leon Simon's Mean-Curvature-Type Bernstein Theorem on `ℝ²`

Combines the smooth coarea-averaged Gauss–Bonnet area–curvature bound (`GraphGaussBonnet`),
`C²` mollification approximation (`GraphCutoff`), logarithmic Caccioppoli curvature estimates,
super-exponential area-density blowup, and quadratic-area Gauss-map energy vanishing (`AreaBlowup`)
to prove `TauCeti.simon_meanCurvatureType_bernstein_proof`.
-/

noncomputable section

open MeasureTheory Set Filter Metric Function Complex InnerProductSpace
open scoped Topology ContDiff Gradient Matrix RealInnerProductSpace

namespace TauCeti

/-! ### Part 1: `C²` mollification limit of the coarea area–curvature bound -/

section C2MollificationLimit

private abbrev Jet6 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

private def cJet (f : ℂ → ℝ) (z : ℂ) : Jet6 :=
  (f z, cDerivX f z, cDerivY f z, cDerivXX f z, cDerivXY f z, cDerivYY f z)

private theorem continuous_cJet {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (cJet u) := by
  have hux : Continuous (cDerivX u) := (contDiff_cDerivX (n := 1) hu).continuous
  have huy : Continuous (cDerivY u) := (contDiff_cDerivY (n := 1) hu).continuous
  have hxx : Continuous (cDerivXX u) := by
    have heq : cDerivXX u = cDerivX (cDerivX u) :=
      funext fun z ↦ by rw [cDerivXX_apply, cDerivX_apply]
    rw [heq]; exact (contDiff_cDerivX (n := 0) (contDiff_cDerivX (n := 1) hu)).continuous
  have hxy : Continuous (cDerivXY u) := by
    have heq : cDerivXY u = cDerivY (cDerivX u) :=
      funext fun z ↦ by rw [cDerivXY_apply, cDerivY_apply]
    rw [heq]; exact (contDiff_cDerivY (n := 0) (contDiff_cDerivX (n := 1) hu)).continuous
  have hyy : Continuous (cDerivYY u) := by
    have heq : cDerivYY u = cDerivY (cDerivY u) :=
      funext fun z ↦ by rw [cDerivYY_apply, cDerivY_apply]
    rw [heq]; exact (contDiff_cDerivY (n := 0) (contDiff_cDerivY (n := 1) hu)).continuous
  exact hu.continuous.prodMk (hux.prodMk (huy.prodMk (hxx.prodMk (hxy.prodMk hyy))))

private theorem fderiv_apply_eq_snd {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z d e : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w d) z e = fderiv ℝ (fderiv ℝ f) z e d := by
  have h1 := (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp z
    (((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero z).hasFDerivAt)
  exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L e) h1.fderiv

private theorem exists_mollify_jet_close {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ v : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ v 0 = 0 ∧
      ∀ z ∈ closedBall (0 : ℂ) R, dist (cJet v z) (cJet u z) ≤ δ := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right le_rfl
  have hddu : Continuous (fderiv ℝ (fderiv ℝ u)) := hdu1.continuous_fderiv one_ne_zero
  obtain ⟨ε₀, hε₀, h0⟩ := exists_mollifyC_uniform_close hu.continuous R (half_pos hδ)
  obtain ⟨ε₁, hε₁, h1⟩ := exists_mollifyC_uniform_close hdu1.continuous R hδ
  obtain ⟨ε₂, hε₂, h2⟩ := exists_mollifyC_uniform_close hddu R hδ
  set ε := min (min ε₀ ε₁) ε₂ / 2
  have hε : 0 < ε := half_pos (lt_min (lt_min hε₀ hε₁) hε₂)
  have hεlt0 : ε < ε₀ := by
    have : min (min ε₀ ε₁) ε₂ ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [ε]; linarith
  have hεlt1 : ε < ε₁ := by
    have : min (min ε₀ ε₁) ε₂ ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [ε]; linarith
  have hεlt2 : ε < ε₂ := by
    have : min (min ε₀ ε₁) ε₂ ≤ ε₂ := min_le_right _ _
    dsimp only [ε]; linarith
  set w := mollifyC ε hε u
  set v : ℂ → ℝ := fun z ↦ w z - w 0
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_mollifyC ε hε hu.continuous
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := hw_cd.sub contDiff_const
  have hv2 : ContDiff ℝ 2 v := hv_cd.of_le (by simp)
  have hfv : fderiv ℝ v = mollifyC ε hε (fderiv ℝ u) := by
    ext z d
    have hsub : fderiv ℝ v z = fderiv ℝ w z := fderiv_sub_const (w 0)
    rw [hsub, fderiv_mollifyC ε hε hu1]
  have hffv : fderiv ℝ (fderiv ℝ v) = mollifyC ε hε (fderiv ℝ (fderiv ℝ u)) := by
    rw [hfv, fderiv_mollifyC ε hε hdu1]
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) R := by simpa using hR
  refine ⟨v, hv_cd, sub_self (w 0), fun z hz ↦ ?_⟩
  have hc0 : dist (v z) (u z) ≤ δ := by
    have hdz := h0 ε hε hεlt0 z hz
    have hd0 := h0 ε hε hεlt0 0 h0_mem
    rw [Real.dist_eq] at hdz hd0 ⊢
    have heq : v z - u z = (w z - u z) - (w 0 - u 0) := by dsimp only [v]; rw [hu0]; ring
    rw [heq]
    calc |(w z - u z) - (w 0 - u 0)| ≤ |w z - u z| + |w 0 - u 0| := abs_sub _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hdz hd0
      _ = δ := add_halves δ
  have h1dir : ∀ d : ℂ, ‖d‖ = 1 → dist (fderiv ℝ v z d) (fderiv ℝ u z d) ≤ δ := by
    intro d hd
    rw [dist_eq_norm, ← sub_apply]
    calc ‖(fderiv ℝ v z - fderiv ℝ u z) d‖
        ≤ ‖fderiv ℝ v z - fderiv ℝ u z‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ d
      _ = dist (fderiv ℝ v z) (fderiv ℝ u z) := by rw [hd, mul_one, dist_eq_norm]
      _ ≤ δ := by rw [hfv]; exact h1 ε hε hεlt1 z hz
  have h2dir : ∀ d e : ℂ, ‖d‖ = 1 → ‖e‖ = 1 →
      dist (fderiv ℝ (fun w' ↦ fderiv ℝ v w' d) z e)
        (fderiv ℝ (fun w' ↦ fderiv ℝ u w' d) z e) ≤ δ := by
    intro d e hd he
    rw [fderiv_apply_eq_snd hv2, fderiv_apply_eq_snd hu, dist_eq_norm,
      ← sub_apply, ← sub_apply]
    calc ‖((fderiv ℝ (fderiv ℝ v) z - fderiv ℝ (fderiv ℝ u) z) e) d‖
        ≤ ‖(fderiv ℝ (fderiv ℝ v) z - fderiv ℝ (fderiv ℝ u) z) e‖ * ‖d‖ :=
          ContinuousLinearMap.le_opNorm _ d
      _ ≤ (‖fderiv ℝ (fderiv ℝ v) z - fderiv ℝ (fderiv ℝ u) z‖ * ‖e‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ e) (norm_nonneg d)
      _ = dist (fderiv ℝ (fderiv ℝ v) z) (fderiv ℝ (fderiv ℝ u) z) := by
          rw [hd, he, mul_one, mul_one, dist_eq_norm]
      _ ≤ δ := by rw [hffv]; exact h2 ε hε hεlt2 z hz
  have hcx : dist (cDerivX v z) (cDerivX u z) ≤ δ := by
    rw [cDerivX_apply, cDerivX_apply]; exact h1dir 1 norm_one
  have hcy : dist (cDerivY v z) (cDerivY u z) ≤ δ := by
    rw [cDerivY_apply, cDerivY_apply]; exact h1dir I Complex.norm_I
  have hcxx : dist (cDerivXX v z) (cDerivXX u z) ≤ δ := by
    rw [cDerivXX_apply, cDerivXX_apply,
      show cDerivX v = fun w' ↦ fderiv ℝ v w' 1 from funext (cDerivX_apply v),
      show cDerivX u = fun w' ↦ fderiv ℝ u w' 1 from funext (cDerivX_apply u)]
    exact h2dir 1 1 norm_one norm_one
  have hcxy : dist (cDerivXY v z) (cDerivXY u z) ≤ δ := by
    rw [cDerivXY_apply, cDerivXY_apply,
      show cDerivX v = fun w' ↦ fderiv ℝ v w' 1 from funext (cDerivX_apply v),
      show cDerivX u = fun w' ↦ fderiv ℝ u w' 1 from funext (cDerivX_apply u)]
    exact h2dir 1 I norm_one Complex.norm_I
  have hcyy : dist (cDerivYY v z) (cDerivYY u z) ≤ δ := by
    rw [cDerivYY_apply, cDerivYY_apply,
      show cDerivY v = fun w' ↦ fderiv ℝ v w' I from funext (cDerivY_apply v),
      show cDerivY u = fun w' ↦ fderiv ℝ u w' I from funext (cDerivY_apply u)]
    exact h2dir I I Complex.norm_I Complex.norm_I
  simp only [cJet, Prod.dist_eq, max_le_iff]
  exact ⟨hc0, hcx, hcy, hcxx, hcxy, hcyy⟩

private theorem exists_jet_close_of_continuous {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) {Ψ : ℂ × Jet6 → ℝ} (hΨ : Continuous Ψ) :
    ∃ δ > 0, ∀ (v : ℂ → ℝ),
      (∀ z ∈ closedBall (0 : ℂ) R, dist (cJet v z) (cJet u z) ≤ δ) →
      ∀ z ∈ closedBall (0 : ℂ) R, |Ψ (z, cJet v z) - Ψ (z, cJet u z)| ≤ η := by
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) R := by simpa using hR
  have hdist_cont : Continuous (fun z ↦ dist (cJet u z) (0 : Jet6)) :=
    (continuous_cJet hu).dist continuous_const
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn ⟨0, h0_mem⟩
    hdist_cont.continuousOn
  set M_J := dist (cJet u z₀) (0 : Jet6)
  set K : Set (ℂ × Jet6) := closedBall (0 : ℂ) R ×ˢ closedBall (0 : Jet6) (M_J + 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have huc := hK.uniformContinuousOn_of_continuous hΨ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hδ₀_dist⟩ := huc η hη
  refine ⟨min (δ₀ / 2) 1, lt_min (half_pos hδ₀) zero_lt_one, fun v hv z hz ↦ ?_⟩
  have hzu_mem : (z, cJet u z) ∈ K := by
    refine ⟨hz, ?_⟩
    rw [mem_closedBall]
    exact (hz₀ hz).trans (by linarith)
  have hzv_mem : (z, cJet v z) ∈ K := by
    refine ⟨hz, ?_⟩
    rw [mem_closedBall]
    calc dist (cJet v z) 0 ≤ dist (cJet v z) (cJet u z) + dist (cJet u z) 0 := dist_triangle _ _ _
      _ ≤ min (δ₀ / 2) 1 + M_J := add_le_add (hv z hz) (hz₀ hz)
      _ ≤ M_J + 1 := by linarith [min_le_right (δ₀ / 2) 1]
  have hpair_lt : dist (z, cJet v z) (z, cJet u z) < δ₀ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (hv z hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
  simpa only [Real.dist_eq] using
    (hδ₀_dist (z, cJet v z) hzv_mem (z, cJet u z) hzu_mem hpair_lt).le

private def jSqDist (p : ℂ × Jet6) : ℝ := ‖p.1‖ ^ 2 + p.2.1 ^ 2

private def jW (p : ℂ × Jet6) : ℝ := √(1 + p.2.2.1 ^ 2 + p.2.2.2.1 ^ 2)

private def jH (p : ℂ × Jet6) : ℝ :=
  ((1 + p.2.2.2.1 ^ 2) * p.2.2.2.2.1 - 2 * p.2.2.1 * p.2.2.2.1 * p.2.2.2.2.2.1 +
    (1 + p.2.2.1 ^ 2) * p.2.2.2.2.2.2) / jW p ^ 3

private def jK (p : ℂ × Jet6) : ℝ :=
  (p.2.2.2.2.1 * p.2.2.2.2.2.2 - p.2.2.2.2.2.1 ^ 2) / jW p ^ 4

private def jE (p : ℂ × Jet6) : ℝ := jH p ^ 2 - 2 * jK p

private theorem jSqDist_cJet (f : ℂ → ℝ) (z : ℂ) : jSqDist (z, cJet f z) = cSqDist f z := by
  rw [jSqDist, cJet, cSqDist_apply]

private theorem jW_cJet (f : ℂ → ℝ) (z : ℂ) : jW (z, cJet f z) = cAreaElem f z := by
  rw [jW, cJet, cAreaElem_apply]

private theorem jH_cJet (f : ℂ → ℝ) (z : ℂ) : jH (z, cJet f z) = cMeanCurv f z := by
  rw [jH, jW_cJet, cJet, cMeanCurv_apply]

private theorem jK_cJet (f : ℂ → ℝ) (z : ℂ) : jK (z, cJet f z) = cGaussCurv f z := by
  rw [jK, jW_cJet, cJet, cGaussCurv_apply]

private theorem jE_cJet (f : ℂ → ℝ) (z : ℂ) : jE (z, cJet f z) = cEnergy f z := by
  rw [jE, jH_cJet, jK_cJet, cEnergy_apply]

private theorem jW_pos (p : ℂ × Jet6) : 0 < jW p := Real.sqrt_pos.mpr (by positivity)

private theorem continuous_jSqDist : Continuous jSqDist :=
  (continuous_fst.norm.pow 2).add (continuous_snd.fst.pow 2)

private theorem continuous_jW : Continuous jW :=
  ((continuous_const.add (continuous_snd.snd.fst.pow 2)).add
    (continuous_snd.snd.snd.fst.pow 2)).sqrt

private theorem continuous_jH : Continuous jH := by
  have hx : Continuous fun p : ℂ × Jet6 ↦ p.2.2.1 := continuous_snd.snd.fst
  have hy : Continuous fun p : ℂ × Jet6 ↦ p.2.2.2.1 := continuous_snd.snd.snd.fst
  have hxx : Continuous fun p : ℂ × Jet6 ↦ p.2.2.2.2.1 := continuous_snd.snd.snd.snd.fst
  have hxy : Continuous fun p : ℂ × Jet6 ↦ p.2.2.2.2.2.1 := continuous_snd.snd.snd.snd.snd.fst
  have hyy : Continuous fun p : ℂ × Jet6 ↦ p.2.2.2.2.2.2 := continuous_snd.snd.snd.snd.snd.snd
  exact ((((continuous_const.add (hy.pow 2)).mul hxx).sub
    (((continuous_const.mul hx).mul hy).mul hxy)).add
    ((continuous_const.add (hx.pow 2)).mul hyy)).div (continuous_jW.pow 3)
    fun p ↦ pow_ne_zero 3 (jW_pos p).ne'

private theorem continuous_jK : Continuous jK := by
  have hxx : Continuous fun p : ℂ × Jet6 ↦ p.2.2.2.2.1 := continuous_snd.snd.snd.snd.fst
  have hxy : Continuous fun p : ℂ × Jet6 ↦ p.2.2.2.2.2.1 := continuous_snd.snd.snd.snd.snd.fst
  have hyy : Continuous fun p : ℂ × Jet6 ↦ p.2.2.2.2.2.2 := continuous_snd.snd.snd.snd.snd.snd
  exact ((hxx.mul hyy).sub (hxy.pow 2)).div (continuous_jW.pow 4)
    fun p ↦ pow_ne_zero 4 (jW_pos p).ne'

private theorem continuous_jE : Continuous jE :=
  (continuous_jH.pow 2).sub (continuous_const.mul continuous_jK)

private theorem cOriginComp_subset_of_sqDist_close {u v : ℂ → ℝ} {r_a r_b : ℝ}
    (hu0 : u 0 = 0) (hra : 0 < r_a) (hlab : r_a < r_b)
    (hclose : ∀ z ∈ closedBall (0 : ℂ) r_a,
      |cSqDist v z - cSqDist u z| ≤ (r_b ^ 2 - r_a ^ 2) / 2) :
    cOriginComp u r_a ⊆ cOriginComp v r_b := by
  have hsub : cOriginComp u r_a ⊆ {z : ℂ | cSqDist v z < r_b ^ 2} := by
    intro z hz
    have hza : z ∈ closedBall (0 : ℂ) r_a :=
      ball_subset_closedBall (cOriginComp_subset_ball hra hz)
    have hFz : cSqDist u z < r_a ^ 2 := by
      rw [cOriginComp_def] at hz
      exact connectedComponentIn_subset _ _ hz
    have hab := (abs_le.mp (hclose z hza)).2
    have hsq : r_a ^ 2 < r_b ^ 2 := (sq_lt_sq₀ hra.le (hra.trans hlab).le).mpr hlab
    change cSqDist v z < r_b ^ 2
    linarith
  have h0_mem := zero_mem_cOriginComp hu0 hra
  rw [cOriginComp_def] at h0_mem hsub
  rw [cOriginComp_def, cOriginComp_def]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn h0_mem hsub

private theorem setIntegral_le_add_eta {S T : Set ℂ} {f g : ℂ → ℝ} {R η : ℝ}
    (hR : 0 < R) (hη : 0 ≤ η) (hST : S ⊆ T) (hTR : T ⊆ ball (0 : ℂ) R)
    (hT_open : IsOpen T) (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_nn : ∀ z, 0 ≤ f z)
    (hclose : ∀ z ∈ closedBall (0 : ℂ) R, |f z - g z| ≤ η) :
    (∫ z in S, f z) ≤ (∫ z in T, g z) + η * (Real.pi * R ^ 2) := by
  have hT_sub : T ⊆ closedBall (0 : ℂ) R := hTR.trans ball_subset_closedBall
  have hf_int : IntegrableOn f T :=
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hT_sub
  have hg_int : IntegrableOn g T :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hT_sub
  have hvol_ball : volume (ball (0 : ℂ) R) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hT_fin : volume T ≠ ⊤ := ne_top_of_le_ne_top hvol_ball (measure_mono hTR)
  have hT_vol : (volume T).toReal ≤ Real.pi * R ^ 2 := by
    calc (volume T).toReal ≤ (volume (ball (0 : ℂ) R)).toReal :=
          ENNReal.toReal_mono hvol_ball (measure_mono hTR)
      _ = Real.pi * R ^ 2 := by
          rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
  have h1 : (∫ z in S, f z) ≤ ∫ z in T, f z :=
    setIntegral_mono_set hf_int (Eventually.of_forall hf_nn) (Eventually.of_forall hST)
  have h2 : (∫ z in T, f z) ≤ ∫ z in T, (g z + η) :=
    setIntegral_mono_on hf_int (hg_int.add (integrableOn_const hT_fin)) hT_open.measurableSet
      fun z hz ↦ by linarith [(abs_le.mp (hclose z (hT_sub hz))).2]
  have h3 : (∫ z in T, (g z + η)) = (∫ z in T, g z) + η * (volume T).toReal := by
    rw [integral_add hg_int (integrableOn_const hT_fin), setIntegral_const, smul_eq_mul,
      Measure.real_def, mul_comm]
  linarith [mul_le_mul_of_nonneg_left hT_vol hη]

/-- **`C²` coarea-averaged area–curvature bound** on nested origin components
`0 < r₀ < r₁ < r₂ < r₃`, obtained by smooth mollification of `u`. -/
private theorem c2_coarea_area_curvature_bound {u : ℂ → ℝ} {r₀ r₁ r₂ r₃ : ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0)
    (hr₀ : 0 < r₀) (h01 : r₀ < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) :
    2 * cOriginArea u r₀ / r₂ ^ 2 ≤
      2 * Real.pi +
      (1 / r₁) * (∫ z in cOriginComp u r₃, |cMeanCurv u z| * cAreaElem u z) +
      (∫ z in cOriginComp u r₃, max (-cGaussCurv u z) 0 * cAreaElem u z) +
      (1 / (r₂ - r₁)) * (∫ z in cOriginComp u r₃, √(cEnergy u z) * cAreaElem u z) := by
  have hr₁ : 0 < r₁ := hr₀.trans h01
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hr₃ : 0 < r₃ := hr₂.trans h23
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set V := Real.pi * r₃ ^ 2
  have hV_pos : 0 < V := by positivity
  set Cfac := 2 / r₂ ^ 2 + 1 / r₁ + 1 + 1 / (r₂ - r₁)
  have hCfac_pos : 0 < Cfac := by
    have : 0 < r₂ - r₁ := sub_pos.mpr h12
    positivity
  set η := ε / (Cfac * V)
  have hη_pos : 0 < η := div_pos hε (mul_pos hCfac_pos hV_pos)
  set tolF := min ((r₁ ^ 2 - r₀ ^ 2) / 2) ((r₃ ^ 2 - r₂ ^ 2) / 2)
  have htolF_pos : 0 < tolF := lt_min
    (half_pos (sub_pos.mpr ((sq_lt_sq₀ hr₀.le hr₁.le).mpr h01)))
    (half_pos (sub_pos.mpr ((sq_lt_sq₀ hr₂.le hr₃.le).mpr h23)))
  obtain ⟨δF, hδF, hcloseF⟩ :=
    exists_jet_close_of_continuous hu hr₃.le htolF_pos continuous_jSqDist
  obtain ⟨δW, hδW, hcloseW⟩ :=
    exists_jet_close_of_continuous hu hr₃.le hη_pos continuous_jW
  obtain ⟨δH, hδH, hcloseH⟩ := exists_jet_close_of_continuous hu hr₃.le hη_pos
    (Ψ := fun p ↦ |jH p| * jW p) (continuous_jH.abs.mul continuous_jW)
  obtain ⟨δK, hδK, hcloseK⟩ := exists_jet_close_of_continuous hu hr₃.le hη_pos
    (Ψ := fun p ↦ max (-jK p) 0 * jW p)
    ((continuous_jK.neg.max continuous_const).mul continuous_jW)
  obtain ⟨δE, hδE, hcloseE⟩ := exists_jet_close_of_continuous hu hr₃.le hη_pos
    (Ψ := fun p ↦ √(jE p) * jW p) (continuous_jE.sqrt.mul continuous_jW)
  set δ := min δF (min δW (min δH (min δK δE)))
  have hδ : 0 < δ := lt_min hδF (lt_min hδW (lt_min hδH (lt_min hδK hδE)))
  obtain ⟨v, hv_cd, hv0, hv_close⟩ := exists_mollify_jet_close hu hu0 hr₃.le hδ
  have hv2 : ContDiff ℝ 2 v := hv_cd.of_le (by simp)
  have hvF : ∀ z ∈ closedBall (0 : ℂ) r₃, |cSqDist v z - cSqDist u z| ≤ tolF := fun z hz ↦ by
    simpa only [jSqDist_cJet] using
      hcloseF v (fun w hw ↦ (hv_close w hw).trans (min_le_left _ _)) z hz
  have hsub1 : cOriginComp u r₀ ⊆ cOriginComp v r₁ :=
    cOriginComp_subset_of_sqDist_close hu0 hr₀ h01 fun z hz ↦
      (hvF z (closedBall_subset_closedBall (h01.trans (h12.trans h23)).le hz)).trans
        (min_le_left _ _)
  have hsub2 : cOriginComp v r₂ ⊆ cOriginComp u r₃ :=
    cOriginComp_subset_of_sqDist_close hv0 hr₂ h23 fun z hz ↦ by
      rw [abs_sub_comm]
      exact (hvF z (closedBall_subset_closedBall h23.le hz)).trans (min_le_right _ _)
  have hjet_u : Continuous (fun z ↦ (z, cJet u z)) := continuous_id.prodMk (continuous_cJet hu)
  have hjet_v : Continuous (fun z ↦ (z, cJet v z)) := continuous_id.prodMk (continuous_cJet hv2)
  have hW_u : Continuous (cAreaElem u) := (continuous_jW.comp hjet_u).congr fun z ↦ jW_cJet u z
  have hW_v : Continuous (cAreaElem v) := (continuous_jW.comp hjet_v).congr fun z ↦ jW_cJet v z
  have hH_u : Continuous (cMeanCurv u) := (continuous_jH.comp hjet_u).congr fun z ↦ jH_cJet u z
  have hH_v : Continuous (cMeanCurv v) := (continuous_jH.comp hjet_v).congr fun z ↦ jH_cJet v z
  have hK_u : Continuous (cGaussCurv u) := (continuous_jK.comp hjet_u).congr fun z ↦ jK_cJet u z
  have hK_v : Continuous (cGaussCurv v) := (continuous_jK.comp hjet_v).congr fun z ↦ jK_cJet v z
  have hE_u : Continuous (cEnergy u) := (continuous_jE.comp hjet_u).congr fun z ↦ jE_cJet u z
  have hE_v : Continuous (cEnergy v) := (continuous_jE.comp hjet_v).congr fun z ↦ jE_cJet v z
  have hW_bound : cOriginArea u r₀ ≤ cOriginArea v r₁ + η * V := by
    rw [cOriginArea_def, cOriginArea_def]
    refine setIntegral_le_add_eta hr₃ hη_pos.le hsub1
      ((cOriginComp_subset_ball hr₁).trans (ball_subset_ball (h12.trans h23).le))
      (isOpen_cOriginComp hv_cd.continuous r₁) hW_u hW_v
      (fun z ↦ (cAreaElem_pos u z).le) fun z hz ↦ ?_
    rw [abs_sub_comm]
    simpa only [jW_cJet] using hcloseW v (fun w hw ↦ (hv_close w hw).trans
      ((min_le_right _ _).trans (min_le_left _ _))) z hz
  have hH_bound : (∫ z in cOriginComp v r₂, |cMeanCurv v z| * cAreaElem v z) ≤
      (∫ z in cOriginComp u r₃, |cMeanCurv u z| * cAreaElem u z) + η * V :=
    setIntegral_le_add_eta hr₃ hη_pos.le hsub2 (cOriginComp_subset_ball hr₃)
      (isOpen_cOriginComp hu.continuous r₃) (hH_v.abs.mul hW_v) (hH_u.abs.mul hW_u)
      (fun z ↦ mul_nonneg (abs_nonneg _) (cAreaElem_pos v z).le) fun z hz ↦ by
        simpa only [jH_cJet, jW_cJet] using hcloseH v (fun w hw ↦ (hv_close w hw).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) z hz
  have hK_bound : (∫ z in cOriginComp v r₂, max (-cGaussCurv v z) 0 * cAreaElem v z) ≤
      (∫ z in cOriginComp u r₃, max (-cGaussCurv u z) 0 * cAreaElem u z) + η * V :=
    setIntegral_le_add_eta hr₃ hη_pos.le hsub2 (cOriginComp_subset_ball hr₃)
      (isOpen_cOriginComp hu.continuous r₃)
      ((hK_v.neg.max continuous_const).mul hW_v)
      ((hK_u.neg.max continuous_const).mul hW_u)
      (fun z ↦ mul_nonneg (le_max_right _ _) (cAreaElem_pos v z).le) fun z hz ↦ by
        simpa only [jK_cJet, jW_cJet] using hcloseK v (fun w hw ↦ (hv_close w hw).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))) z hz
  have hE_bound : (∫ z in cOriginComp v r₂, √(cEnergy v z) * cAreaElem v z) ≤
      (∫ z in cOriginComp u r₃, √(cEnergy u z) * cAreaElem u z) + η * V :=
    setIntegral_le_add_eta hr₃ hη_pos.le hsub2 (cOriginComp_subset_ball hr₃)
      (isOpen_cOriginComp hu.continuous r₃) (hE_v.sqrt.mul hW_v) (hE_u.sqrt.mul hW_u)
      (fun z ↦ mul_nonneg (Real.sqrt_nonneg _) (cAreaElem_pos v z).le) fun z hz ↦ by
        simpa only [jE_cJet, jW_cJet] using hcloseE v (fun w hw ↦ (hv_close w hw).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))))) z hz
  have hsmooth := smooth_coarea_area_curvature_bound hv_cd hv0 hr₁ h12
  have hLHS : 2 * cOriginArea u r₀ / r₂ ^ 2 ≤
      2 * cOriginArea v r₁ / r₂ ^ 2 + (2 / r₂ ^ 2) * (η * V) := by
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW_bound zero_le_two)
      (sq_nonneg r₂)
    linarith [show 2 * (cOriginArea v r₁ + η * V) / r₂ ^ 2 =
      2 * cOriginArea v r₁ / r₂ ^ 2 + (2 / r₂ ^ 2) * (η * V) by ring]
  have hH_mul : (1 / r₁) * (∫ z in cOriginComp v r₂, |cMeanCurv v z| * cAreaElem v z) ≤
      (1 / r₁) * (∫ z in cOriginComp u r₃, |cMeanCurv u z| * cAreaElem u z) +
        (1 / r₁) * (η * V) := by
    have := mul_le_mul_of_nonneg_left hH_bound (by positivity : 0 ≤ 1 / r₁)
    linarith
  have hE_mul :
      (1 / (r₂ - r₁)) * (∫ z in cOriginComp v r₂, √(cEnergy v z) * cAreaElem v z) ≤
      (1 / (r₂ - r₁)) * (∫ z in cOriginComp u r₃, √(cEnergy u z) * cAreaElem u z) +
        (1 / (r₂ - r₁)) * (η * V) := by
    have hsub_pos : 0 < r₂ - r₁ := sub_pos.mpr h12
    have := mul_le_mul_of_nonneg_left hE_bound (by positivity : 0 ≤ 1 / (r₂ - r₁))
    linarith
  have hη_eq : Cfac * (η * V) = ε := by
    dsimp only [η]; field_simp [hCfac_pos.ne', hV_pos.ne']
  have hCfac_sum : (2 / r₂ ^ 2) * (η * V) + (1 / r₁) * (η * V) + η * V +
      (1 / (r₂ - r₁)) * (η * V) = Cfac * (η * V) := by dsimp only [Cfac]; ring
  linarith

end C2MollificationLimit

/-! ### Part 2: Quasiregular `C²` complex-plane Bernstein theorem -/

section QuasiregularBernstein

private theorem eq_add_fderiv_zero_of_quasiregular {u : ℂ → ℝ} {Λ : ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) (hΛ : 0 < Λ)
    (hqr : ∀ z : ℂ, cEnergy u z ≤ Λ * (-cGaussCurv u z)) :
    ∀ z : ℂ, u z = u 0 + fderiv ℝ u 0 z := by
  have hE_nn : ∀ z, 0 ≤ cEnergy u z := cEnergy_nonneg hu
  have hK_nn : ∀ z, 0 ≤ -cGaussCurv u z := fun z ↦
    nonneg_of_mul_nonneg_right ((hE_nn z).trans (hqr z)) hΛ
  obtain ⟨M, hMpos, hM⟩ := exists_deriv_smoothTransition_bound
  set K₁ := 32768 * Real.pi * Λ * M ^ 2
  have hK₁_pos : 0 < K₁ := by positivity
  set A := 4 * Real.pi
  set B := 2 * (K₁ + 10 * √(Real.pi * Λ * K₁))
  have hnn : ∀ r > 0, 0 ≤ cAreaDensity u r := fun r _ ↦ by
    rw [cAreaDensity_def, cOriginArea_def]
    exact div_nonneg (setIntegral_nonneg (isOpen_cOriginComp hu.continuous r).measurableSet
      fun z _ ↦ (cAreaElem_pos u z).le) (sq_nonneg _)
  have hmono : ∀ r s, 0 < r → r ≤ s → cAreaDensity u r ≤ (s / r) ^ 2 * cAreaDensity u s :=
    fun r s hr hle ↦ cAreaDensity_le_of_le (hu.of_le (by norm_num)) hr hle
  have hstep : ∀ r > 0, ∀ θ ∈ Ioo (0 : ℝ) 1,
      cAreaDensity u r ≤ A + B / θ ^ 2 *
        (Real.log (Real.exp 2 + cAreaDensity u ((1 + θ) * r))) ^ 2 := by
    intro r hr θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : θ < 1 := hθ.2
    set r₁ := (1 + θ / 4) * r
    set r₂ := (1 + θ / 2) * r
    set r₃ := (1 + 3 * θ / 4) * r
    set r₄ := (1 + θ) * r
    have h01 : r < r₁ := by dsimp only [r₁]; nlinarith
    have h12 : r₁ < r₂ := by dsimp only [r₁, r₂]; nlinarith
    have h23 : r₂ < r₃ := by dsimp only [r₂, r₃]; nlinarith
    have h34 : r₃ < r₄ := by dsimp only [r₃, r₄]; nlinarith
    have hr₁ : 0 < r₁ := hr.trans h01
    have hr₂ : 0 < r₂ := hr₁.trans h12
    have hr₃ : 0 < r₃ := hr₂.trans h23
    have hr₄ : 0 < r₄ := hr₃.trans h34
    set L := Real.log (Real.exp 2 + cAreaDensity u r₄)
    have hL_ge2 : 2 ≤ L := by
      have hexp : Real.exp 2 ≤ Real.exp 2 + cAreaDensity u r₄ := by linarith [hnn r₄ hr₄]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hexp
    have hL_pos : 0 < L := by linarith
    have hL_le_sq : L ≤ L ^ 2 := by nlinarith
    have hLθ_ge1 : 1 ≤ L / θ := (one_le_div hθ0).mpr (by linarith)
    have hLθ_le_sq : L / θ ≤ (L / θ) ^ 2 := by nlinarith
    have hcoarea := c2_coarea_area_curvature_bound hu hu0 hr h01 h12 h23
    have hstep2 := step2_curvature_bounds hu hΛ hqr hr₃ h34 hMpos hM
    set Q := 512 * Real.pi * Λ * M ^ 2 * (r₄ / (r₄ - r₃)) ^ 2 * L ^ 2
    have hQ_le : Q ≤ K₁ * (L / θ) ^ 2 := by
      have hrat : r₄ / (r₄ - r₃) ≤ 8 / θ := by
        have hsub : r₄ - r₃ = (θ / 4) * r := by dsimp only [r₃, r₄]; ring
        rw [hsub, div_le_div_iff₀ (by positivity) hθ0]
        dsimp only [r₄]; nlinarith
      have hrat2 : (r₄ / (r₄ - r₃)) ^ 2 ≤ (8 / θ) ^ 2 :=
        (sq_le_sq₀ (div_nonneg hr₄.le (sub_pos.mpr h34).le) (by positivity)).mpr hrat
      calc Q = 512 * Real.pi * Λ * M ^ 2 * (r₄ / (r₄ - r₃)) ^ 2 * L ^ 2 := rfl
        _ ≤ 512 * Real.pi * Λ * M ^ 2 * (8 / θ) ^ 2 * L ^ 2 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrat2 (by positivity)) (sq_nonneg L)
        _ = K₁ * (L / θ) ^ 2 := by dsimp only [K₁]; ring
    have hsqQ_le : √(Real.pi * Λ * Q) ≤ √(Real.pi * Λ * K₁) * (L / θ) := by
      calc √(Real.pi * Λ * Q)
          ≤ √(Real.pi * Λ * (K₁ * (L / θ) ^ 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ_le (by positivity))
        _ = √((Real.pi * Λ * K₁) * (L / θ) ^ 2) := by ring_nf
        _ = √(Real.pi * Λ * K₁) * (L / θ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hK_eq : (∫ z in cOriginComp u r₃, max (-cGaussCurv u z) 0 * cAreaElem u z) =
        ∫ z in cOriginComp u r₃, (-cGaussCurv u z) * cAreaElem u z :=
      setIntegral_congr_fun (isOpen_cOriginComp hu.continuous r₃).measurableSet fun z _ ↦ by
        rw [max_eq_left (hK_nn z)]
    have hK_le : (∫ z in cOriginComp u r₃, max (-cGaussCurv u z) 0 * cAreaElem u z) ≤
        K₁ * (L / θ) ^ 2 := hK_eq ▸ hstep2.2.1.trans hQ_le
    have hH_le : (1 / r₁) * (∫ z in cOriginComp u r₃, |cMeanCurv u z| * cAreaElem u z) ≤
        2 * √(Real.pi * Λ * K₁) * (L / θ) ^ 2 := by
      have hrat : r₃ / r₁ ≤ 2 := by
        rw [div_le_iff₀ hr₁]; dsimp only [r₁, r₃]; nlinarith
      calc (1 / r₁) * (∫ z in cOriginComp u r₃, |cMeanCurv u z| * cAreaElem u z)
          ≤ (1 / r₁) * (r₃ * √(Real.pi * Λ * Q)) :=
            mul_le_mul_of_nonneg_left hstep2.2.2.2 (by positivity)
        _ = (r₃ / r₁) * √(Real.pi * Λ * Q) := by ring
        _ ≤ 2 * (√(Real.pi * Λ * K₁) * (L / θ)) :=
            mul_le_mul hrat hsqQ_le (Real.sqrt_nonneg _) zero_le_two
        _ = 2 * √(Real.pi * Λ * K₁) * (L / θ) := by ring
        _ ≤ 2 * √(Real.pi * Λ * K₁) * (L / θ) ^ 2 :=
            mul_le_mul_of_nonneg_left hLθ_le_sq (by positivity)
    have hE_le :
        (1 / (r₂ - r₁)) * (∫ z in cOriginComp u r₃, √(cEnergy u z) * cAreaElem u z) ≤
        8 * √(Real.pi * Λ * K₁) * (L / θ) ^ 2 := by
      have hsub_eq : r₂ - r₁ = (θ / 4) * r := by dsimp only [r₁, r₂]; ring
      have hrat : r₃ / (r₂ - r₁) ≤ 8 / θ := by
        rw [hsub_eq, div_le_div_iff₀ (by positivity) hθ0]; dsimp only [r₃]; nlinarith
      calc (1 / (r₂ - r₁)) * (∫ z in cOriginComp u r₃, √(cEnergy u z) * cAreaElem u z)
          ≤ (1 / (r₂ - r₁)) * (r₃ * √(Real.pi * Λ * Q)) :=
            mul_le_mul_of_nonneg_left hstep2.2.2.1 (by positivity)
        _ = (r₃ / (r₂ - r₁)) * √(Real.pi * Λ * Q) := by ring
        _ ≤ (8 / θ) * (√(Real.pi * Λ * K₁) * (L / θ)) :=
            mul_le_mul hrat hsqQ_le (Real.sqrt_nonneg _) (by positivity)
        _ = 8 * √(Real.pi * Λ * K₁) * (L / θ ^ 2) := by ring
        _ ≤ 8 * √(Real.pi * Λ * K₁) * (L ^ 2 / θ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hL_le_sq (sq_nonneg θ)) (by positivity)
        _ = 8 * √(Real.pi * Λ * K₁) * (L / θ) ^ 2 := by rw [div_pow]
    have hsum : 2 * cOriginArea u r / r₂ ^ 2 ≤
        2 * Real.pi + (K₁ + 10 * √(Real.pi * Λ * K₁)) * (L / θ) ^ 2 := by linarith
    have hscale : r₂ ^ 2 / (2 * r ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 + θ / 2) ^ 2 ≤ 4 := by nlinarith
      have h2 : r₂ ^ 2 = (1 + θ / 2) ^ 2 * r ^ 2 := by dsimp only [r₂]; ring
      nlinarith [sq_pos_of_pos hr]
    have hD_eq : cAreaDensity u r =
        (r₂ ^ 2 / (2 * r ^ 2)) * (2 * cOriginArea u r / r₂ ^ 2) := by
      rw [cAreaDensity_def]; field_simp [hr.ne', hr₂.ne']
    have hA_nn : 0 ≤ cOriginArea u r := by
      rw [cOriginArea_def]
      exact setIntegral_nonneg (isOpen_cOriginComp hu.continuous r).measurableSet
        fun z _ ↦ (cAreaElem_pos u z).le
    calc cAreaDensity u r
        = (r₂ ^ 2 / (2 * r ^ 2)) * (2 * cOriginArea u r / r₂ ^ 2) := hD_eq
      _ ≤ 2 * (2 * Real.pi + (K₁ + 10 * √(Real.pi * Λ * K₁)) * (L / θ) ^ 2) :=
          mul_le_mul hscale hsum (div_nonneg (mul_nonneg zero_le_two hA_nn) (sq_nonneg _))
            zero_le_two
      _ = A + B / θ ^ 2 * L ^ 2 := by dsimp only [A, B]; rw [div_pow]; ring
  obtain ⟨C_A, hCA_pos, hCA⟩ := bounded_of_log_sq_growth hnn hmono hstep
  have harea : ∀ r > 0, cOriginArea u r ≤ C_A * r ^ 2 := fun r hr ↦ by
    have h := hCA r hr
    rw [cAreaDensity_def, div_le_iff₀ (sq_pos_of_pos hr)] at h
    exact h
  exact eq_add_fderiv_zero_of_cEnergy_eq_zero hu
    (cEnergy_eq_zero_of_quadratic_area_bound hu hΛ hqr hCA_pos harea)

end QuasiregularBernstein

/-! ### Part 3: Proof of Simon's Mean-Curvature-Type Bernstein Theorem on `ℝ²` -/

public section

/-- Pure-proof under standard Lean axioms of Leon Simon's 1977 mean-curvature-type Bernstein
theorem on `ℝ²`. -/
theorem simon_meanCurvatureType_bernstein_proof {C : ℝ}
    {A : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
      Matrix (Fin 2) (Fin 2) ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : IsMeanCurvatureTypeCoeffs C A)
    (hu : SatisfiesMeanCurvatureTypePDE A u) :
    IsAffineGraphFun u := by
  let E : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := e2c.symm.toContinuousLinearMap
  have hE_apply : ∀ z : ℂ, E z = e2c.symm z := fun _ ↦ rfl
  let v : ℂ → ℝ := fun z ↦ u (e2c.symm z) - u 0
  have hv_cd : ContDiff ℝ 2 v := (hu.contDiff.comp E.contDiff).sub contDiff_const
  have hv0 : v 0 = 0 := by simp [v]
  have he0 : e2c.symm (1 : ℂ) = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [← e2c_single_zero, e2c.symm_apply_apply]
  have he1 : e2c.symm Complex.I = EuclideanSpace.single 1 (1 : ℝ) := by
    rw [← e2c_single_one, e2c.symm_apply_apply]
  have hfv : ∀ z : ℂ, fderiv ℝ v z = (fderiv ℝ u (e2c.symm z)).comp E := fun z ↦ by
    have h1 : HasFDerivAt (fun w ↦ u (e2c.symm w)) ((fderiv ℝ u (e2c.symm z)).comp E) z :=
      ((hu.contDiff.differentiable (by norm_num) (e2c.symm z)).hasFDerivAt).comp z E.hasFDerivAt
    exact (h1.sub_const (u 0)).fderiv
  have hvx : ∀ z : ℂ, cDerivX v z = (∇ u (e2c.symm z)) 0 := fun z ↦ by
    rw [cDerivX_apply, hfv z, ContinuousLinearMap.comp_apply, hE_apply, he0,
      ← gradient_euclidean_apply]
  have hvy : ∀ z : ℂ, cDerivY v z = (∇ u (e2c.symm z)) 1 := fun z ↦ by
    rw [cDerivY_apply, hfv z, ContinuousLinearMap.comp_apply, hE_apply, he1,
      ← gradient_euclidean_apply]
  have h2v : ∀ (z d e : ℂ), fderiv ℝ (fun w ↦ fderiv ℝ v w d) z e =
      fderiv ℝ (fderiv ℝ u) (e2c.symm z) (e2c.symm e) (e2c.symm d) := by
    intro z d e
    have hfun : (fun w ↦ fderiv ℝ v w d) =
        (ContinuousLinearMap.apply ℝ ℝ (e2c.symm d)) ∘ (fderiv ℝ u) ∘ E := by
      ext w
      rw [hfv w, ContinuousLinearMap.comp_apply, Function.comp_apply, Function.comp_apply,
        ContinuousLinearMap.apply_apply, hE_apply, hE_apply]
    rw [hfun]
    have hdu : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (e2c.symm z)) (E z) :=
      ((hu.contDiff.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero _).hasFDerivAt
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (e2c.symm d)).hasFDerivAt.comp z
      (hdu.comp z E.hasFDerivAt)
    have heval := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L e) hcomp.fderiv
    rw [heval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, hE_apply]
  have hvxx : ∀ z : ℂ, cDerivXX v z =
      fderiv ℝ (fderiv ℝ u) (e2c.symm z) (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) := fun z ↦ by
    rw [cDerivXX_apply,
      show cDerivX v = fun w ↦ fderiv ℝ v w 1 from funext (cDerivX_apply v)]
    simpa only [he0] using h2v z 1 1
  have hvxy : ∀ z : ℂ, cDerivXY v z =
      fderiv ℝ (fderiv ℝ u) (e2c.symm z) (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) := fun z ↦ by
    rw [cDerivXY_apply,
      show cDerivX v = fun w ↦ fderiv ℝ v w 1 from funext (cDerivX_apply v)]
    have h := h2v z 1 I
    rw [he0, he1] at h
    rw [h, (hu.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq]
  have hvyy : ∀ z : ℂ, cDerivYY v z =
      fderiv ℝ (fderiv ℝ u) (e2c.symm z) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) := fun z ↦ by
    rw [cDerivYY_apply,
      show cDerivY v = fun w ↦ fderiv ℝ v w I from funext (cDerivY_apply v)]
    simpa only [he1] using h2v z I I
  have hnorm_grad : ∀ z : ℂ,
      ‖∇ u (e2c.symm z)‖ ^ 2 = cDerivX v z ^ 2 + cDerivY v z ^ 2 := fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hvx z, hvy z]
  have hW_eq : ∀ z : ℂ, cAreaElem v z = graphAreaElement u (e2c.symm z) := fun z ↦ by
    rw [cAreaElem_apply, graphAreaElement_apply, hnorm_grad z, add_assoc]
  have hK_eq : ∀ z : ℂ, cGaussCurv v z = graphGaussCurvature2D u (e2c.symm z) := fun z ↦ by
    rw [cGaussCurv_apply, graphGaussCurvature2D_apply, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, hnorm_grad z,
      show cAreaElem v z ^ 4 = (cAreaElem v z ^ 2) ^ 2 by ring, sq_cAreaElem, hvxx z, hvxy z,
      hvyy z, (hu.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 0 1)]
    ring
  have hH_eq : ∀ z : ℂ, cMeanCurv v z = graphMeanCurvature u (e2c.symm z) := fun z ↦ by
    have hWpos : 0 < cAreaElem v z := cAreaElem_pos v z
    have hden : 1 + cDerivX v z ^ 2 + cDerivY v z ^ 2 ≠ 0 := by positivity
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    rw [graphMeanCurvature_eq_sum hu.contDiff.contDiffAt, ← hW_eq z, cMeanCurv_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [invGraphMetricMatrix_apply, ↓reduceIte, Fin.zero_ne_one, h10,
      ← hvx z, ← hvy z, hnorm_grad z]
    rw [← hvxx z, ← hvxy z, ← hvyy z,
      (hu.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 0 1), ← hvxy z,
      show cAreaElem v z ^ 3 = cAreaElem v z * cAreaElem v z ^ 2 by ring, sq_cAreaElem]
    field_simp [hWpos.ne', hden]; ring
  have hE_eq : ∀ z : ℂ, cEnergy v z = graphGaussMapEnergy u (e2c.symm z) := fun z ↦ by
    rw [cEnergy_apply, hH_eq z, hK_eq z,
      ← graphGaussMapEnergy_eq_sq_meanCurvature_sub_two_mul_gaussCurvature hu.contDiff.contDiffAt]
  set Λ := 1 + C + (1 + C)⁻¹
  have h1C : 0 < 1 + C := by linarith [hA.nonneg]
  have hΛ : 0 < Λ := by positivity
  have hqr : ∀ z : ℂ, cEnergy v z ≤ Λ * (-cGaussCurv v z) := fun z ↦ by
    set x := e2c.symm z
    have hpde : ∑ i : Fin 2, ∑ j : Fin 2,
        A x (u x) (∇ u x) i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = 0 := by
      rw [← meanCurvatureTypeOp_eq_sum]; exact hu.op_eq_zero x
    have hle := graphGaussMapEnergy_le_of_meanCurvatureType hA.nonneg
      (hA.isSymm x (u x) (∇ u x)) (hA.quadForm_bounds x (u x) (∇ u x))
      hu.contDiff.contDiffAt hpde
    rwa [← hE_eq z, ← hK_eq z] at hle
  have haff := eq_add_fderiv_zero_of_quasiregular hv_cd hv0 hΛ hqr
  rw [isAffineGraphFun_iff]
  refine ⟨u 0, ∇ u 0, fun x ↦ ?_⟩
  have hx := haff (e2c x)
  rw [hv0, zero_add, hfv 0, ContinuousLinearMap.comp_apply, hE_apply, map_zero,
    e2c.symm_apply_apply] at hx
  dsimp only [v] at hx
  rw [e2c.symm_apply_apply, ← inner_gradient_left] at hx
  linarith

end

end TauCeti

end

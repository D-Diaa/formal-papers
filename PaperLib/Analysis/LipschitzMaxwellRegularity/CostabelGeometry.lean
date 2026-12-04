module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelRellich
public import PaperLib.Analysis.MetricMeasure.DoublingMeasure

import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Quantitative Geometry and Surface Doubling on Smooth Star Domains

This module establishes the quantitative geometric foundations on `SmoothStarDomain` needed for
Carleson's estimate, Green–harmonic-measure equivalence, and Dahlberg's $L^2$ boundary theorem,
with every structural constant depending solely on `(D.rMin, D.rMax, D.M)`:

1. Global Lipschitzness of `D.gauge`, two-sided distance to `D.openSetᶜ`, uniform interior
   corkscrew points `D.corkscrew Q r`, and smooth scale-covariant radial cutoffs `radialCutoff`.
2. Ahlfors $2$-regularity of `(volume : Measure Euclid3).toSphere` and `D.surfaceMeasure`, and
   global doubling (`MeasureTheory.IsDoublingMeasureWith`) of `D.boundaryMeasure` on
   `frontier D.openSet`.
-/

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian NNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

public section

/-! ### Section 1: Global Lipschitz Gauge, Boundary Distance, Corkscrews, and Radial Cutoffs -/

/-- Global Lipschitz constant `√(rMin² + M²) / rMin²` of `D.gauge`. -/
def SmoothStarDomain.gaugeLipConst (D : SmoothStarDomain) : ℝ :=
  Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2

@[simp]
lemma SmoothStarDomain.gaugeLipConst_def (D : SmoothStarDomain) :
    D.gaugeLipConst = Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2 := by rfl

lemma SmoothStarDomain.gaugeLipConst_pos (D : SmoothStarDomain) : 0 < D.gaugeLipConst := by
  rw [gaugeLipConst_def]
  exact div_pos (Real.sqrt_pos.mpr (by positivity [D.hrMin_pos])) (sq_pos_of_pos D.hrMin_pos)

lemma SmoothStarDomain.inv_rMin_le_gaugeLipConst (D : SmoothStarDomain) :
    D.rMin⁻¹ ≤ D.gaugeLipConst := by
  rw [gaugeLipConst_def, inv_eq_one_div, div_le_div_iff₀ D.hrMin_pos (sq_pos_of_pos D.hrMin_pos)]
  have h1 : D.rMin ≤ Real.sqrt (D.rMin ^ 2 + D.M ^ 2) := by
    calc D.rMin = Real.sqrt (D.rMin ^ 2) := (Real.sqrt_sq D.hrMin_pos.le).symm
      _ ≤ Real.sqrt (D.rMin ^ 2 + D.M ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg D.M])
  nlinarith [D.hrMin_pos]

/-- **Global Lipschitz bound on `D.gauge`**: `|D.gauge y - D.gauge x| ≤ D.gaugeLipConst * ‖y - x‖`
for all `x, y ∈ ℝ³`. -/
theorem SmoothStarDomain.abs_gauge_sub_le (D : SmoothStarDomain) (x y : Euclid3) :
    |D.gauge y - D.gauge x| ≤ D.gaugeLipConst * ‖y - x‖ := by
  by_cases hzero : (0 : Euclid3) ∈ segment ℝ x y
  · rcases hzero with ⟨a, b, ha, hb, hab, hcomb⟩
    have hnorm_sum : ‖y - x‖ = ‖x‖ + ‖y‖ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simp only [zero_smul, one_smul, zero_add] at hcomb
        simp [hcomb]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1
          simp only [one_smul, zero_smul, add_zero] at hcomb
          simp [hcomb]
        · have hy_eq : y = (-(a / b)) • x := by
            have h1 : b • y = -(a • x) := eq_neg_of_add_eq_zero_right hcomb
            calc y = b⁻¹ • (b • y) := by rw [smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
              _ = b⁻¹ • (-(a • x)) := by rw [h1]
              _ = (-(a / b)) • x := by rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
          have hsub : y - x = (-(1 / b)) • x := by
            calc y - x = (-(a / b)) • x - (1 : ℝ) • x := by rw [hy_eq, one_smul]
              _ = (-(a / b) - 1) • x := (sub_smul _ _ _).symm
              _ = (-(1 / b)) • x := by congr 1; field_simp [hb_pos.ne']; linarith
          rw [hsub, hy_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_neg, abs_neg, abs_of_pos (div_pos one_pos hb_pos),
            abs_of_pos (div_pos ha_pos hb_pos)]
          have h1 : 1 / b = 1 + a / b := by field_simp [hb_pos.ne']; linarith
          rw [h1]; ring
    have hgx : D.gauge x ≤ ‖x‖ / D.rMin := D.gauge_le_div_rMin x
    have hgy : D.gauge y ≤ ‖y‖ / D.rMin := D.gauge_le_div_rMin y
    have hdiff : |D.gauge y - D.gauge x| ≤ (‖x‖ + ‖y‖) / D.rMin := by
      rw [abs_le]
      constructor
      · linarith [D.gauge_nonneg x, D.gauge_nonneg y,
          div_nonneg (norm_nonneg y) D.hrMin_pos.le,
          show (‖x‖ + ‖y‖) / D.rMin = ‖x‖ / D.rMin + ‖y‖ / D.rMin by ring]
      · linarith [D.gauge_nonneg x, D.gauge_nonneg y,
          div_nonneg (norm_nonneg x) D.hrMin_pos.le,
          show (‖x‖ + ‖y‖) / D.rMin = ‖x‖ / D.rMin + ‖y‖ / D.rMin by ring]
    calc |D.gauge y - D.gauge x| ≤ (‖x‖ + ‖y‖) / D.rMin := hdiff
      _ = D.rMin⁻¹ * ‖y - x‖ := by rw [hnorm_sum, div_eq_inv_mul]
      _ ≤ D.gaugeLipConst * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right D.inv_rMin_le_gaugeLipConst (norm_nonneg _)
  · let c : ℝ → Euclid3 := fun t ↦ (1 - t) • x + t • y
    let f : ℝ → ℝ := fun t ↦ D.gauge (c t)
    have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
      (D.continuous_gauge.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).continuousOn
    have hc_deriv : ∀ t : ℝ, HasDerivAt c (y - x) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
      have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
        (hasDerivAt_id t).smul_const y
      convert h1.add h2 using 1
      simp [sub_eq_add_neg, add_comm]
    have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt f ⟪gradReal D.gauge (c t), y - x⟫_ℝ t := fun t ht ↦ by
      have hc_mem : c t ∈ segment ℝ x y := ⟨1 - t, t, by linarith [ht.2], ht.1.le, by ring, rfl⟩
      have hc_ne : c t ≠ 0 := fun h ↦ hzero (h ▸ hc_mem)
      have hg_hd : HasFDerivAt D.gauge (fderiv ℝ D.gauge (c t)) (c t) :=
        (D.differentiableAt_gauge hc_ne).hasFDerivAt
      have hcomp := hg_hd.comp_hasDerivAt t (hc_deriv t)
      rwa [← inner_gradReal_eq_fderiv] at hcomp
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope f
      (fun s ↦ ⟪gradReal D.gauge (c s), y - x⟫_ℝ) zero_lt_one hf_cont hf_deriv
    have hf0 : f 0 = D.gauge x := by simp [f, c]
    have hf1 : f 1 = D.gauge y := by simp [f, c]
    rw [hf1, hf0, sub_zero, div_one] at hslope
    have hc_mem : c t ∈ segment ℝ x y := ⟨1 - t, t, by linarith [ht.2], ht.1.le, by ring, rfl⟩
    have hc_ne : c t ≠ 0 := fun h ↦ hzero (h ▸ hc_mem)
    calc |D.gauge y - D.gauge x|
        = |⟪gradReal D.gauge (c t), y - x⟫_ℝ| := by rw [← hslope]
      _ ≤ ‖gradReal D.gauge (c t)‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ D.gaugeLipConst * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (D.norm_gradReal_gauge_le hc_ne) (norm_nonneg _)

/-- Every interior point `x ∈ D.openSet` has the ball of radius `(1 - D.gauge x) / D.gaugeLipConst`
contained in `D.openSet`. -/
lemma SmoothStarDomain.ball_gauge_subset_openSet (D : SmoothStarDomain) (x : Euclid3) :
    ball x ((1 - D.gauge x) / D.gaugeLipConst) ⊆ D.openSet := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  rw [D.mem_openSet_iff]
  have hlip := (le_abs_self _).trans (D.abs_gauge_sub_le x y)
  have hmul : D.gaugeLipConst * ‖y - x‖ < 1 - D.gauge x := by
    have := (lt_div_iff₀ D.gaugeLipConst_pos).mp hy
    linarith
  linarith

/-- Lower bound on boundary distance: `(1 - D.gauge x) / D.gaugeLipConst ≤ infDist x D.openSetᶜ`. -/
lemma SmoothStarDomain.infDist_compl_ge (D : SmoothStarDomain) (x : Euclid3) :
    (1 - D.gauge x) / D.gaugeLipConst ≤ Metric.infDist x D.openSetᶜ := by
  have hne : D.openSetᶜ.Nonempty := by
    obtain ⟨θ⟩ : Nonempty (sphere (0 : Euclid3) 1) :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    exact ⟨D.bdryMap θ, (D.isOpen_openSet.frontier_eq ▸ D.bdryMap_mem_frontier θ).2⟩
  rw [Metric.le_infDist hne]
  intro z hz
  have hgz : 1 ≤ D.gauge z := by
    by_contra! hlt
    exact hz (D.mem_openSet_iff.mpr hlt)
  have hlip := (le_abs_self (D.gauge z - D.gauge x)).trans (D.abs_gauge_sub_le x z)
  rw [div_le_iff₀ D.gaugeLipConst_pos, dist_comm, dist_eq_norm]
  linarith

/-- Upper bound on boundary distance: `infDist x D.openSetᶜ ≤ (1 - D.gauge x) * D.rMax`. -/
lemma SmoothStarDomain.infDist_compl_le (D : SmoothStarDomain) {x : Euclid3}
    (hx : x ∈ D.openSet) :
    Metric.infDist x D.openSetᶜ ≤ (1 - D.gauge x) * D.rMax := by
  by_cases hx0 : x = 0
  · subst hx0
    have h0g : D.gauge 0 = 0 := by simp [D.gauge_apply]
    let θ₀ : sphere (0 : Euclid3) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hQ : D.bdryMap θ₀ ∈ D.openSetᶜ :=
      (D.isOpen_openSet.frontier_eq ▸ D.bdryMap_mem_frontier θ₀).2
    calc Metric.infDist 0 D.openSetᶜ
        ≤ dist 0 (D.bdryMap θ₀) := Metric.infDist_le_dist_of_mem hQ
      _ = ‖D.bdryMap θ₀‖ := by rw [dist_zero_left]
      _ ≤ D.rMax := D.norm_le_rMax_of_mem_frontier (D.bdryMap_mem_frontier θ₀)
      _ = (1 - D.gauge 0) * D.rMax := by rw [h0g]; ring
  · have hgx_pos : 0 < D.gauge x := by
      rw [D.gauge_apply]
      exact div_pos (norm_pos_iff.mpr hx0) (D.ρ_pos hx0)
    have hgx_lt : D.gauge x < 1 := D.mem_openSet_iff.mp hx
    let Q : Euclid3 := (D.gauge x)⁻¹ • x
    have hQ_fr : Q ∈ frontier D.openSet := by
      rw [D.frontier_openSet_eq]
      change D.gauge ((D.gauge x)⁻¹ • x) = 1
      rw [D.gauge_smul (inv_pos.mpr hgx_pos), inv_mul_cancel₀ hgx_pos.ne']
    have hQ_compl : Q ∈ D.openSetᶜ := (D.isOpen_openSet.frontier_eq ▸ hQ_fr).2
    have hdist : dist x Q = (1 - D.gauge x) * D.ρ x := by
      rw [dist_eq_norm, show x - Q = (1 - (D.gauge x)⁻¹) • x by simp [Q, sub_smul]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by
        have h1 : 1 < (D.gauge x)⁻¹ := one_lt_inv₀ hgx_pos |>.mpr hgx_lt
        linarith)]
      have hnorm : ‖x‖ = D.gauge x * D.ρ x := by
        rw [D.gauge_apply, div_mul_cancel₀ _ (D.ρ_ne_zero hx0)]
      rw [hnorm]
      field_simp [hgx_pos.ne']
      ring
    calc Metric.infDist x D.openSetᶜ
        ≤ dist x Q := Metric.infDist_le_dist_of_mem hQ_compl
      _ = (1 - D.gauge x) * D.ρ x := hdist
      _ ≤ (1 - D.gauge x) * D.rMax :=
          mul_le_mul_of_nonneg_left (D.hρ_hi x hx0) (by linarith)

/-- Uniform interior corkscrew point associated with boundary point `Q ∈ ∂D` and scale `r`:
`D.corkscrew Q r = (1 - r / (4 * D.rMax)) • Q`. -/
def SmoothStarDomain.corkscrew (D : SmoothStarDomain) (Q : Euclid3) (r : ℝ) : Euclid3 :=
  (1 - r / (4 * D.rMax)) • Q

@[simp]
lemma SmoothStarDomain.corkscrew_def (D : SmoothStarDomain) (Q : Euclid3) (r : ℝ) :
    D.corkscrew Q r = (1 - r / (4 * D.rMax)) • Q := by rfl

/-- Uniform interior-ball radius factor `1 / (4 * D.rMax * D.gaugeLipConst)` around corkscrews. -/
def SmoothStarDomain.corkRadiusFactor (D : SmoothStarDomain) : ℝ :=
  1 / (4 * D.rMax * D.gaugeLipConst)

@[simp]
lemma SmoothStarDomain.corkRadiusFactor_def (D : SmoothStarDomain) :
    D.corkRadiusFactor = 1 / (4 * D.rMax * D.gaugeLipConst) := by rfl

lemma SmoothStarDomain.corkRadiusFactor_pos (D : SmoothStarDomain) : 0 < D.corkRadiusFactor := by
  rw [corkRadiusFactor_def]
  exact div_pos one_pos (by positivity [D.hrMax_pos, D.gaugeLipConst_pos])

lemma SmoothStarDomain.corkRadiusFactor_le_quarter (D : SmoothStarDomain) :
    D.corkRadiusFactor ≤ 1 / 4 := by
  rw [corkRadiusFactor_def, div_le_div_iff₀ (by positivity [D.hrMax_pos, D.gaugeLipConst_pos])
    (by norm_num)]
  have h1 : 1 ≤ D.rMax * D.gaugeLipConst := by
    calc (1 : ℝ) = D.rMin * D.rMin⁻¹ := (mul_inv_cancel₀ D.hrMin_pos.ne').symm
      _ ≤ D.rMax * D.gaugeLipConst :=
          mul_le_mul D.hrMin_le_rMax D.inv_rMin_le_gaugeLipConst
            (inv_nonneg.mpr D.hrMin_pos.le) D.hrMax_pos.le
  linarith

lemma SmoothStarDomain.corkscrew_gauge (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) {r : ℝ} (hr_hi : r ≤ 2 * D.rMax) :
    D.gauge (D.corkscrew Q r) = 1 - r / (4 * D.rMax) := by
  have ht : 0 < 1 - r / (4 * D.rMax) := by
    have : r / (4 * D.rMax) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity [D.hrMax_pos]) (by norm_num)]; linarith
    linarith
  have hQg : D.gauge Q = 1 := by rwa [D.frontier_openSet_eq] at hQ
  rw [corkscrew_def, D.gauge_smul ht, hQg, mul_one]

lemma SmoothStarDomain.corkscrew_mem_openSet (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) {r : ℝ} (hr : 0 < r) (hr_hi : r ≤ 2 * D.rMax) :
    D.corkscrew Q r ∈ D.openSet := by
  rw [D.mem_openSet_iff, D.corkscrew_gauge hQ hr_hi]
  have : 0 < r / (4 * D.rMax) := div_pos hr (by positivity [D.hrMax_pos])
  linarith

lemma SmoothStarDomain.dist_corkscrew_le (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) {r : ℝ} (hr : 0 ≤ r) :
    ‖D.corkscrew Q r - Q‖ ≤ r / 4 := by
  have hsub : D.corkscrew Q r - Q = (-(r / (4 * D.rMax))) • Q := by
    rw [corkscrew_def, sub_smul, one_smul, neg_smul]; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg hr (by positivity [D.hrMax_pos]))]
  calc r / (4 * D.rMax) * ‖Q‖ ≤ r / (4 * D.rMax) * D.rMax :=
        mul_le_mul_of_nonneg_left (D.norm_le_rMax_of_mem_frontier hQ)
          (div_nonneg hr (by positivity [D.hrMax_pos]))
    _ = r / 4 := by field_simp [D.hrMax_pos.ne']

lemma SmoothStarDomain.dist_corkscrew_ge (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) {r : ℝ} (hr : 0 ≤ r) :
    (D.rMin / (4 * D.rMax)) * r ≤ ‖D.corkscrew Q r - Q‖ := by
  have hsub : D.corkscrew Q r - Q = (-(r / (4 * D.rMax))) • Q := by
    rw [corkscrew_def, sub_smul, one_smul, neg_smul]; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg hr (by positivity [D.hrMax_pos]))]
  calc (D.rMin / (4 * D.rMax)) * r = r / (4 * D.rMax) * D.rMin := by ring
    _ ≤ r / (4 * D.rMax) * ‖Q‖ :=
        mul_le_mul_of_nonneg_left (D.norm_ge_rMin_of_mem_frontier hQ)
          (div_nonneg hr (by positivity [D.hrMax_pos]))

lemma SmoothStarDomain.ball_corkscrew_subset (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) {r : ℝ} (hr : 0 < r) (hr_hi : r ≤ 2 * D.rMax) :
    ball (D.corkscrew Q r) (D.corkRadiusFactor * r) ⊆ D.openSet ∩ ball Q (r / 2) := by
  intro y hy
  refine ⟨?_, ?_⟩
  · have hsub := D.ball_gauge_subset_openSet (D.corkscrew Q r)
    rw [D.corkscrew_gauge hQ hr_hi] at hsub
    have hrad : (1 - (1 - r / (4 * D.rMax))) / D.gaugeLipConst = D.corkRadiusFactor * r := by
      rw [corkRadiusFactor_def]; field_simp [D.hrMax_pos.ne', D.gaugeLipConst_pos.ne']; ring
    rw [hrad] at hsub
    exact hsub hy
  · rw [mem_ball, dist_eq_norm] at hy ⊢
    have h1 : ‖y - Q‖ ≤ ‖y - D.corkscrew Q r‖ + ‖D.corkscrew Q r - Q‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - D.corkscrew Q r) (D.corkscrew Q r - Q)
    have h2 : D.corkRadiusFactor * r ≤ r / 4 := by
      have := mul_le_mul_of_nonneg_right D.corkRadiusFactor_le_quarter hr.le
      linarith
    linarith [D.dist_corkscrew_le hQ hr.le]

/-- Fixed 1D smooth bump on `ℝ` equal to `1` on `[-1, 1]` and `0` outside `(-4, 4)`. -/
def unitBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1, 4, zero_lt_one, by norm_num⟩

@[simp]
lemma unitBump1D_def : unitBump1D = ⟨1, 4, zero_lt_one, by norm_num⟩ := by rfl

/-- Scale-covariant smooth radial cutoff equal to `1` on `closedBall Q₀ r` and `0` outside
`ball Q₀ (2 * r)`. -/
def radialCutoff (Q₀ : Euclid3) (r : ℝ) (y : Euclid3) : ℝ :=
  unitBump1D (‖y - Q₀‖ ^ 2 / r ^ 2)

@[simp]
lemma radialCutoff_def (Q₀ : Euclid3) (r : ℝ) (y : Euclid3) :
    radialCutoff Q₀ r y = unitBump1D (‖y - Q₀‖ ^ 2 / r ^ 2) := by rfl

lemma contDiff_radialCutoff (Q₀ : Euclid3) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialCutoff Q₀ r) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euclid3 ↦ ‖y - Q₀‖ ^ 2 / r ^ 2) := by
    have heq : (fun y : Euclid3 ↦ ‖y - Q₀‖ ^ 2) = fun y ↦ ⟪y - Q₀, y - Q₀⟫_ℝ := by
      ext y; exact (real_inner_self_eq_norm_sq _).symm
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euclid3 ↦ ‖y - Q₀‖ ^ 2) := by
      rw [heq]; exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact h1.div_const (r ^ 2)
  exact unitBump1D.contDiff.comp hsq

lemma radialCutoff_nonneg (Q₀ : Euclid3) (r : ℝ) (y : Euclid3) : 0 ≤ radialCutoff Q₀ r y :=
  unitBump1D.nonneg

lemma radialCutoff_le_one (Q₀ : Euclid3) (r : ℝ) (y : Euclid3) : radialCutoff Q₀ r y ≤ 1 :=
  unitBump1D.le_one

lemma radialCutoff_eq_one_of_mem_closedBall {Q₀ y : Euclid3} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ closedBall Q₀ r) : radialCutoff Q₀ r y = 1 := by
  rw [radialCutoff_def]
  apply unitBump1D.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity)]
  have hny : ‖y - Q₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
  change ‖y - Q₀‖ ^ 2 / r ^ 2 ≤ (1 : ℝ)
  rw [div_le_iff₀ (sq_pos_of_pos hr), one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hny 2

lemma radialCutoff_eq_zero_of_not_mem_ball {Q₀ y : Euclid3} {r : ℝ} (hr : 0 < r)
    (hy : y ∉ ball Q₀ (2 * r)) : radialCutoff Q₀ r y = 0 := by
  rw [radialCutoff_def]
  apply unitBump1D.zero_of_le_dist
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  have hny : 2 * r ≤ ‖y - Q₀‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hy)
  change (4 : ℝ) ≤ ‖y - Q₀‖ ^ 2 / r ^ 2
  rw [le_div_iff₀ (sq_pos_of_pos hr)]
  nlinarith [sq_nonneg (‖y - Q₀‖ - 2 * r)]

/-- Universal first- and second-derivative bounds for `radialCutoff Q₀ r`. -/
theorem exists_radialCutoff_deriv_bounds :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (Q₀ : Euclid3) {r : ℝ}, 0 < r → ∀ y : Euclid3,
        ‖gradReal (radialCutoff Q₀ r) y‖ ≤ C₁ / r ∧
        |Δ (radialCutoff Q₀ r) y| ≤ C₂ / r ^ 2 ∧
        (y ∉ ball Q₀ (2 * r) →
          gradReal (radialCutoff Q₀ r) y = 0 ∧ Δ (radialCutoff Q₀ r) y = 0) := by
  have hχ : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (unitBump1D : ℝ → ℝ) := unitBump1D.contDiff
  have hχ1_c : Continuous (deriv (unitBump1D : ℝ → ℝ)) := hχ.deriv'.continuous
  have hχ2_c : Continuous (deriv (deriv (unitBump1D : ℝ → ℝ))) :=
    hχ.deriv'.continuous_deriv le_rfl
  obtain ⟨B₁, hB₁⟩ :=
    (isCompact_closedBall (0 : ℝ) 4).exists_bound_of_continuousOn hχ1_c.continuousOn
  obtain ⟨B₂, hB₂⟩ :=
    (isCompact_closedBall (0 : ℝ) 4).exists_bound_of_continuousOn hχ2_c.continuousOn
  have hB₁_nn : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 (mem_closedBall_self (by norm_num)))
  have hB₂_nn : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0 (mem_closedBall_self (by norm_num)))
  refine ⟨4 * (B₁ + 1), by positivity, 6 * (B₁ + 1) + 16 * (B₂ + 1), by positivity,
    fun Q₀ {r} hr y ↦ ?_⟩
  let q : Euclid3 → ℝ := fun z ↦ ‖z - Q₀‖ ^ 2 / r ^ 2
  have hq_cd : ContDiff ℝ 2 q := by
    have heq : (fun z : Euclid3 ↦ ‖z - Q₀‖ ^ 2) = fun z ↦ ⟪z - Q₀, z - Q₀⟫_ℝ := by
      ext z; exact (real_inner_self_eq_norm_sq _).symm
    have h1 : ContDiff ℝ 2 (fun z : Euclid3 ↦ ‖z - Q₀‖ ^ 2) := by
      rw [heq]; exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact h1.div_const (r ^ 2)
  have hq_fd : ∀ z : Euclid3, HasFDerivAt q ((2 / r ^ 2) • innerSL ℝ (z - Q₀)) z := fun z ↦ by
    have hsub : HasFDerivAt (fun w : Euclid3 ↦ w - Q₀) (ContinuousLinearMap.id ℝ Euclid3) z :=
      (hasFDerivAt_id z).sub_const Q₀
    have hinn : HasFDerivAt (fun w : Euclid3 ↦ ‖w - Q₀‖ ^ 2)
        ((innerSL ℝ (z - Q₀)).comp (ContinuousLinearMap.id ℝ Euclid3) +
          (innerSL ℝ (z - Q₀)).comp (ContinuousLinearMap.id ℝ Euclid3)) z := by
      have heq : (fun w : Euclid3 ↦ ‖w - Q₀‖ ^ 2) = fun w ↦ ⟪w - Q₀, w - Q₀⟫_ℝ := by
        ext w; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      refine (hsub.inner ℝ hsub).congr_fderiv ?_
      ext v
      simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, add_apply,
        innerSL_apply_apply]
      rw [real_inner_comm (z - Q₀) v]
    have hq_eq : q = fun w ↦ (r ^ 2)⁻¹ * ‖w - Q₀‖ ^ 2 := by
      ext w; simp [q, div_eq_inv_mul]
    rw [hq_eq]
    refine (hinn.const_mul (r ^ 2)⁻¹).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hgrad_eq : ∀ z : Euclid3,
      gradReal (radialCutoff Q₀ r) z =
        (2 * deriv (unitBump1D : ℝ → ℝ) (q z) / r ^ 2) • (z - Q₀) := fun z ↦ by
    have hfd : HasFDerivAt (radialCutoff Q₀ r)
        (deriv (unitBump1D : ℝ → ℝ) (q z) • ((2 / r ^ 2) • innerSL ℝ (z - Q₀))) z :=
      ((hχ.differentiable (by norm_num) (q z)).hasDerivAt.comp_hasFDerivAt z (hq_fd z))
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradReal_eq_fderiv, hfd.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      conj_trivial]
    ring
  have hΔ_eq : Δ (radialCutoff Q₀ r) y =
      6 * deriv (unitBump1D : ℝ → ℝ) (q y) / r ^ 2 +
        4 * deriv (deriv (unitBump1D : ℝ → ℝ)) (q y) * ‖y - Q₀‖ ^ 2 / r ^ 4 := by
    rw [← fderivDivergence_gradReal_eq_laplacian
      ((contDiff_radialCutoff Q₀ r).of_le (by simp)).contDiffAt]
    have hgev : gradReal (radialCutoff Q₀ r) =ᶠ[𝓝 y]
        fun z ↦ (2 * deriv (unitBump1D : ℝ → ℝ) (q z) / r ^ 2) • (z - Q₀) :=
      Eventually.of_forall hgrad_eq
    have ha_d : DifferentiableAt ℝ (fun z ↦ 2 * deriv (unitBump1D : ℝ → ℝ) (q z) / r ^ 2) y := by
      have h1 : DifferentiableAt ℝ (deriv (unitBump1D : ℝ → ℝ)) (q y) :=
        (hχ.deriv'.differentiable one_ne_zero) (q y)
      have hcomp : DifferentiableAt ℝ (fun z ↦ 2 * deriv (unitBump1D : ℝ → ℝ) (q z)) y :=
        (h1.comp y (hq_fd y).differentiableAt).const_mul 2
      have heq : (fun z ↦ 2 * deriv (unitBump1D : ℝ → ℝ) (q z) / r ^ 2) =
          fun z ↦ (2 * deriv (unitBump1D : ℝ → ℝ) (q z)) * (r ^ 2)⁻¹ := by
        ext z; rw [div_eq_mul_inv]
      rw [heq]
      exact hcomp.mul_const (r ^ 2)⁻¹
    have ha_grad : gradReal (fun z ↦ 2 * deriv (unitBump1D : ℝ → ℝ) (q z) / r ^ 2) y =
        (4 * deriv (deriv (unitBump1D : ℝ → ℝ)) (q y) / r ^ 4) • (y - Q₀) := by
      have h1 : HasDerivAt (deriv (unitBump1D : ℝ → ℝ))
          (deriv (deriv (unitBump1D : ℝ → ℝ)) (q y)) (q y) :=
        ((hχ.deriv'.differentiable one_ne_zero) (q y)).hasDerivAt
      have hfd : HasFDerivAt (fun z ↦ 2 * deriv (unitBump1D : ℝ → ℝ) (q z) / r ^ 2)
          ((r ^ 2)⁻¹ • ((2 : ℝ) •
            (deriv (deriv (unitBump1D : ℝ → ℝ)) (q y) •
              ((2 / r ^ 2) • innerSL ℝ (y - Q₀))))) y := by
        have heq : (fun z ↦ 2 * deriv (unitBump1D : ℝ → ℝ) (q z) / r ^ 2) =
            fun z ↦ (r ^ 2)⁻¹ * (2 * deriv (unitBump1D : ℝ → ℝ) (q z)) := by
          ext z; ring
        rw [heq]
        exact ((h1.comp_hasFDerivAt y (hq_fd y)).const_mul 2).const_mul (r ^ 2)⁻¹
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradReal_eq_fderiv, hfd.fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
        conj_trivial]
      ring
    have hdiv_sub : fderivDivergence (fun z : Euclid3 ↦ z - Q₀) y = 3 := by
      have hproj : ∀ i : Fin 3,
          fderiv ℝ (fun z : Euclid3 ↦ z.ofLp i - Q₀.ofLp i) y (EuclideanSpace.single i (1 : ℝ)) =
            1 :=
        fun i ↦ by
          let L : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj i
          have hfd : HasFDerivAt (fun z : Euclid3 ↦ z.ofLp i - Q₀.ofLp i) L y :=
            L.hasFDerivAt.sub_const _
          rw [hfd.fderiv]; simp [L]
      rw [fderivDivergence_apply]
      simp only [PiLp.sub_apply, hproj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    rw [fderivDivergence_eq_of_eventuallyEq hgev,
      fderivDivergence_smul_at ha_d (differentiableAt_fun_id.sub_const Q₀),
      hdiv_sub, ha_grad, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    ring
  have hzero_out : ∀ t : ℝ, 4 < t →
      deriv (unitBump1D : ℝ → ℝ) t = 0 ∧ deriv (deriv (unitBump1D : ℝ → ℝ)) t = 0 := fun t ht ↦ by
    have hev : (unitBump1D : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦
        unitBump1D.zero_of_le_dist (by
          rw [dist_zero_right, Real.norm_of_nonneg (by linarith [mem_Ioi.mp hs])]
          exact le_of_lt hs)
    have h1 : deriv (unitBump1D : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      hev.deriv.mono fun s hs ↦ by simpa [deriv_const] using hs
    exact ⟨h1.self_of_nhds, by simpa [deriv_const] using h1.deriv.self_of_nhds⟩
  have hzero_ge : ∀ t : ℝ, 4 ≤ t →
      deriv (unitBump1D : ℝ → ℝ) t = 0 ∧ deriv (deriv (unitBump1D : ℝ → ℝ)) t = 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have h1 : Tendsto (deriv (unitBump1D : ℝ → ℝ)) (𝓝[>] (4 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
          (hzero_out s hs).1.symm)
      have h2 : Tendsto (deriv (deriv (unitBump1D : ℝ → ℝ))) (𝓝[>] (4 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
          (hzero_out s hs).2.symm)
      exact ⟨tendsto_nhds_unique (hχ1_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h1,
        tendsto_nhds_unique (hχ2_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h2⟩
    · exact hzero_out t hlt
  by_cases hyB : y ∈ ball Q₀ (2 * r)
  · have hny : ‖y - Q₀‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hyB
    have hq_mem : q y ∈ closedBall (0 : ℝ) 4 := by
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity)]
      dsimp only [q]
      rw [div_le_iff₀ (sq_pos_of_pos hr)]
      nlinarith [norm_nonneg (y - Q₀)]
    have h1_le : |deriv (unitBump1D : ℝ → ℝ) (q y)| ≤ B₁ := by
      simpa [Real.norm_eq_abs] using hB₁ (q y) hq_mem
    have h2_le : |deriv (deriv (unitBump1D : ℝ → ℝ)) (q y)| ≤ B₂ := by
      simpa [Real.norm_eq_abs] using hB₂ (q y) hq_mem
    refine ⟨?_, ?_, fun hnot ↦ (hnot hyB).elim⟩
    · rw [hgrad_eq y, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hr)]
      calc 2 * |deriv (unitBump1D : ℝ → ℝ) (q y)| / r ^ 2 * ‖y - Q₀‖
          ≤ 2 * (B₁ + 1) / r ^ 2 * (2 * r) := by
            gcongr; linarith
        _ = 4 * (B₁ + 1) / r := by field_simp [hr.ne']; ring
    · rw [hΔ_eq]
      calc |6 * deriv (unitBump1D : ℝ → ℝ) (q y) / r ^ 2 +
              4 * deriv (deriv (unitBump1D : ℝ → ℝ)) (q y) * ‖y - Q₀‖ ^ 2 / r ^ 4|
          ≤ |6 * deriv (unitBump1D : ℝ → ℝ) (q y) / r ^ 2| +
              |4 * deriv (deriv (unitBump1D : ℝ → ℝ)) (q y) * ‖y - Q₀‖ ^ 2 / r ^ 4| :=
            abs_add_le _ _
        _ = 6 * |deriv (unitBump1D : ℝ → ℝ) (q y)| / r ^ 2 +
              4 * |deriv (deriv (unitBump1D : ℝ → ℝ)) (q y)| * ‖y - Q₀‖ ^ 2 / r ^ 4 := by
            simp [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hr),
              abs_of_pos (pow_pos hr 4)]
        _ ≤ 6 * (B₁ + 1) / r ^ 2 + 4 * (B₂ + 1) * (2 * r) ^ 2 / r ^ 4 := by
            gcongr
            · linarith
            · linarith
        _ = (6 * (B₁ + 1) + 16 * (B₂ + 1)) / r ^ 2 := by field_simp [hr.ne']; ring
  · have hny : 2 * r ≤ ‖y - Q₀‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hyB)
    have hq_ge : 4 ≤ q y := by
      dsimp only [q]
      rw [le_div_iff₀ (sq_pos_of_pos hr)]
      nlinarith [sq_nonneg (‖y - Q₀‖ - 2 * r)]
    obtain ⟨hd1, hd2⟩ := hzero_ge (q y) hq_ge
    have hg0 : gradReal (radialCutoff Q₀ r) y = 0 := by rw [hgrad_eq y, hd1]; simp
    have hΔ0 : Δ (radialCutoff Q₀ r) y = 0 := by rw [hΔ_eq, hd1, hd2]; simp
    exact ⟨by rw [hg0, norm_zero]; positivity,
      by rw [hΔ0, abs_zero]; positivity, fun _ ↦ ⟨hg0, hΔ0⟩⟩

/-! ### Section 2: Ahlfors 2-Regularity and Doubling of `D.surfaceMeasure` -/

private lemma volume_real_ball_one_pos : 0 < volume.real (ball (0 : Euclid3) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

/-- Lower Ahlfors 2-regularity bound for spherical measure `(volume : Measure Euclid3).toSphere`. -/
theorem toSphere3_real_ball_ge (θ₀ : sphere (0 : Euclid3) 1) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    (volume.real (ball (0 : Euclid3) 1) / 72) * r ^ 2 ≤
      (volume : Measure Euclid3).toSphere.real (ball θ₀ r) := by
  have hθ₀_norm : ‖(θ₀ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₀.2
  let B : Set Euclid3 := ball (θ₀ : Euclid3) (r / 4)
  have hB_int : Integrable (B.indicator (fun _ : Euclid3 ↦ (1 : ℝ))) volume :=
    (integrableOn_const isBounded_ball.measure_lt_top.ne).integrable_indicator measurableSet_ball
  have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi
    (μ := (volume : Measure Euclid3)) (B.indicator (fun _ : Euclid3 ↦ (1 : ℝ))) hB_int
  have hlhs : ∫ x, B.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) x ∂volume =
      (r / 4) ^ 3 * volume.real (ball (0 : Euclid3) 1) := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      volume.addHaar_real_ball_of_pos (θ₀ : Euclid3) (by positivity), finrank_euclideanSpace_fin]
  have hfin : Module.finrank ℝ Euclid3 - 1 = 2 := by simp
  rw [hlhs, hfin] at hpol
  have hradial_le : ∀ u : sphere (0 : Euclid3) 1,
      ∫ t in Ioi (0 : ℝ), t ^ 2 • B.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)) ≤
        (ball θ₀ r).indicator (fun _ ↦ (9 / 8 : ℝ) * r) u := by
    intro u
    have hu_norm : ‖(u : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    by_cases huB : u ∈ ball θ₀ r
    · rw [indicator_of_mem huB]
      have hdom : ∀ t ∈ Ioi (0 : ℝ),
          t ^ 2 • B.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)) ≤
            (Ioo (1 - r / 4) (1 + r / 4)).indicator (fun _ ↦ (9 / 4 : ℝ)) t := by
        intro t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        by_cases hmem : t • (u : Euclid3) ∈ B
        · have hdist : ‖t • (u : Euclid3) - (θ₀ : Euclid3)‖ < r / 4 := by
            simpa [B, mem_ball, dist_eq_norm] using hmem
          have htabs : |t - 1| < r / 4 := by
            have h1 := abs_norm_sub_norm_le (t • (u : Euclid3)) (θ₀ : Euclid3)
            rw [norm_smul, Real.norm_of_nonneg ht0.le, hu_norm, mul_one, hθ₀_norm] at h1
            exact h1.trans_lt hdist
          have htI : t ∈ Ioo (1 - r / 4) (1 + r / 4) := by
            rw [abs_lt] at htabs; exact ⟨by linarith, by linarith⟩
          rw [indicator_of_mem hmem, indicator_of_mem htI, smul_eq_mul, mul_one]
          nlinarith [htI.1, htI.2]
        · rw [indicator_of_notMem hmem, smul_zero]
          exact indicator_nonneg (fun _ _ ↦ by norm_num) _
      have hint_lhs : IntegrableOn
          (fun t : ℝ ↦ t ^ 2 • B.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)))
          (Ioi 0) volume := by
        refine ((integrableOn_const (C := (9 / 4 : ℝ))
          (s := Ioo (1 - r / 4) (1 + r / 4)) (by simp [Real.volume_Ioo])).integrable_indicator
          measurableSet_Ioo).integrableOn.mono' ?_ ?_
        · exact ((measurable_id.pow_const 2).smul
            (measurable_const.indicator measurableSet_ball |>.comp
              (measurable_id.smul_const (u : Euclid3)))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg
            (smul_nonneg (sq_nonneg t) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
          exact hdom t ht
      have hint_rhs : IntegrableOn
          ((Ioo (1 - r / 4) (1 + r / 4)).indicator (fun _ : ℝ ↦ (9 / 4 : ℝ))) (Ioi 0) volume :=
        ((integrableOn_const (by simp [Real.volume_Ioo])).integrable_indicator
          measurableSet_Ioo).integrableOn
      calc ∫ t in Ioi (0 : ℝ),
              t ^ 2 • B.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3))
          ≤ ∫ t in Ioi (0 : ℝ),
              (Ioo (1 - r / 4) (1 + r / 4)).indicator (fun _ : ℝ ↦ (9 / 4 : ℝ)) t :=
            setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hdom
        _ = ∫ t in Ioo (1 - r / 4) (1 + r / 4), (9 / 4 : ℝ) := by
            rw [setIntegral_indicator measurableSet_Ioo,
              inter_eq_right.mpr (fun t ht ↦ mem_Ioi.mpr (by linarith [ht.1]))]
        _ = (9 / 8 : ℝ) * r := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
            ring
    · rw [indicator_of_notMem huB]
      have hzero : EqOn (fun t : ℝ ↦
          t ^ 2 • B.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)))
          (fun _ ↦ (0 : ℝ)) (Ioi 0) := by
        intro t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        have hnot : t • (u : Euclid3) ∉ B := by
          intro hmem
          have hdist : ‖t • (u : Euclid3) - (θ₀ : Euclid3)‖ < r / 4 := by
            simpa [B, mem_ball, dist_eq_norm] using hmem
          have htabs : |t - 1| < r / 4 := by
            have h1 := abs_norm_sub_norm_le (t • (u : Euclid3)) (θ₀ : Euclid3)
            rw [norm_smul, Real.norm_of_nonneg ht0.le, hu_norm, mul_one, hθ₀_norm] at h1
            exact h1.trans_lt hdist
          have htri : ‖(u : Euclid3) - (θ₀ : Euclid3)‖ ≤
              ‖(u : Euclid3) - t • (u : Euclid3)‖ + ‖t • (u : Euclid3) - (θ₀ : Euclid3)‖ := by
            simpa [sub_add_sub_cancel] using
              norm_add_le ((u : Euclid3) - t • (u : Euclid3)) (t • (u : Euclid3) - (θ₀ : Euclid3))
          have h1 : ‖(u : Euclid3) - t • (u : Euclid3)‖ = |t - 1| := by
            rw [show (u : Euclid3) - t • (u : Euclid3) = (1 - t) • (u : Euclid3) by
              rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
              abs_sub_comm]
          exact huB (by
            change dist (u : Euclid3) (θ₀ : Euclid3) < r
            rw [dist_eq_norm]; linarith)
        simp [indicator_of_notMem hnot]
      rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
  have : IsFiniteMeasure (volume : Measure Euclid3).toSphere :=
    SmoothStarDomain.isFiniteMeasure_toSphere3
  have hint_prod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
    (μ := (volume : Measure Euclid3)) (B.indicator (fun _ : Euclid3 ↦ (1 : ℝ))) hB_int).1
  have hint_u : Integrable (fun u : sphere (0 : Euclid3) 1 ↦
      ∫ t in Ioi (0 : ℝ),
        t ^ 2 • B.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)))
      (volume : Measure Euclid3).toSphere := by
    have h1 := hint_prod.integral_prod_left
    refine h1.congr (ae_of_all _ fun u ↦ ?_)
    have := TauCeti.integral_volumeIoiPow (Module.finrank ℝ Euclid3 - 1)
      (fun t : ℝ ↦ B.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)))
    simpa [hfin] using this
  have hint_ind : Integrable
      ((ball θ₀ r).indicator (fun _ : sphere (0 : Euclid3) 1 ↦ (9 / 8 : ℝ) * r))
      (volume : Measure Euclid3).toSphere :=
    (integrable_const _).indicator measurableSet_ball
  have hle := integral_mono hint_u hint_ind hradial_le
  rw [← hpol, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul] at hle
  have hmul : (volume.real (ball (0 : Euclid3) 1) / 72) * r ^ 2 * ((9 / 8 : ℝ) * r) =
      (r / 4) ^ 3 * volume.real (ball (0 : Euclid3) 1) := by ring
  nlinarith [hle, hmul]

/-- Upper Ahlfors 2-regularity bound for spherical measure `(volume : Measure Euclid3).toSphere`. -/
theorem toSphere3_real_closedBall_le (θ₀ : sphere (0 : Euclid3) 1) {r : ℝ}
    (hr : 0 < r) (hr2 : r ≤ 2) :
    (volume : Measure Euclid3).toSphere.real (closedBall θ₀ r) ≤
      64 * volume.real (ball (0 : Euclid3) 1) * r ^ 2 := by
  have hθ₀_norm : ‖(θ₀ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₀.2
  let S : Set Euclid3 := {x : Euclid3 | ‖x‖ ∈ Ioo (1 - r / 4) (1 + r / 4) ∧
    ‖x‖⁻¹ • x ∈ closedBall (θ₀ : Euclid3) r}
  have hS_meas : MeasurableSet S := by
    change MeasurableSet (((fun x : Euclid3 ↦ ‖x‖) ⁻¹' Ioo (1 - r / 4) (1 + r / 4)) ∩
      ((fun x : Euclid3 ↦ ‖x‖⁻¹ • x) ⁻¹' closedBall (θ₀ : Euclid3) r))
    exact (measurableSet_Ioo.preimage continuous_norm.measurable).inter
      (measurableSet_closedBall.preimage (continuous_norm.measurable.inv.smul measurable_id))
  have hS_sub : S ⊆ ball (θ₀ : Euclid3) (2 * r) := by
    intro x ⟨hxI, hxB⟩
    have hx_pos : 0 < ‖x‖ := by linarith [hxI.1]
    have h1 : ‖‖x‖⁻¹ • x - (θ₀ : Euclid3)‖ ≤ r := by
      simpa [mem_closedBall, dist_eq_norm] using hxB
    have h2 : ‖x - ‖x‖⁻¹ • x‖ = |‖x‖ - 1| := by
      have heq : x - ‖x‖⁻¹ • x = (‖x‖ - 1) • (‖x‖⁻¹ • x) := by
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne', mul_one]
    have htri : ‖x - (θ₀ : Euclid3)‖ ≤ ‖x - ‖x‖⁻¹ • x‖ + ‖‖x‖⁻¹ • x - (θ₀ : Euclid3)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - ‖x‖⁻¹ • x) (‖x‖⁻¹ • x - (θ₀ : Euclid3))
    rw [mem_ball, dist_eq_norm]
    have habs : |‖x‖ - 1| < r / 4 := abs_lt.mpr ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    linarith
  have hS_fin : volume S ≠ ⊤ :=
    (measure_mono hS_sub |>.trans_lt isBounded_ball.measure_lt_top).ne
  have hS_int : Integrable (S.indicator (fun _ : Euclid3 ↦ (1 : ℝ))) volume :=
    (integrableOn_const hS_fin).integrable_indicator hS_meas
  have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi
    (μ := (volume : Measure Euclid3)) (S.indicator (fun _ : Euclid3 ↦ (1 : ℝ))) hS_int
  have hfin : Module.finrank ℝ Euclid3 - 1 = 2 := by simp
  rw [hfin] at hpol
  have hlhs_le : ∫ x, S.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) x ∂volume ≤
      (2 * r) ^ 3 * volume.real (ball (0 : Euclid3) 1) := by
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    calc volume.real S ≤ volume.real (ball (θ₀ : Euclid3) (2 * r)) :=
          measureReal_mono hS_sub isBounded_ball.measure_lt_top.ne
      _ = (2 * r) ^ 3 * volume.real (ball (0 : Euclid3) 1) := by
          rw [volume.addHaar_real_ball_of_pos (θ₀ : Euclid3) (by positivity),
            finrank_euclideanSpace_fin]
  have hradial_ge : ∀ u : sphere (0 : Euclid3) 1,
      (closedBall θ₀ r).indicator (fun _ ↦ r / 8) u ≤
        ∫ t in Ioi (0 : ℝ),
          t ^ 2 • S.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)) := by
    intro u
    have hu_norm : ‖(u : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    by_cases huB : u ∈ closedBall θ₀ r
    · rw [indicator_of_mem huB]
      have hdom : ∀ t ∈ Ioi (0 : ℝ),
          (Ioo (1 - r / 4) (1 + r / 4)).indicator (fun _ : ℝ ↦ (1 / 4 : ℝ)) t ≤
            t ^ 2 • S.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)) := by
        intro t ht
        by_cases htI : t ∈ Ioo (1 - r / 4) (1 + r / 4)
        · have ht_half : 1 / 2 ≤ t := by linarith [htI.1]
          have ht_pos : 0 < t := by linarith
          have hmem : t • (u : Euclid3) ∈ S := by
            refine ⟨?_, ?_⟩
            · rwa [norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
            · rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one, smul_smul,
                inv_mul_cancel₀ ht_pos.ne', one_smul]
              exact huB
          rw [indicator_of_mem htI, indicator_of_mem hmem, smul_eq_mul, mul_one]
          nlinarith
        · rw [indicator_of_notMem htI]
          exact smul_nonneg (sq_nonneg t) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have hint_lhs : IntegrableOn
          ((Ioo (1 - r / 4) (1 + r / 4)).indicator (fun _ : ℝ ↦ (1 / 4 : ℝ))) (Ioi 0) volume :=
        ((integrableOn_const (by simp [Real.volume_Ioo])).integrable_indicator
          measurableSet_Ioo).integrableOn
      have hint_rhs : IntegrableOn
          (fun t : ℝ ↦ t ^ 2 • S.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)))
          (Ioi 0) volume := by
        refine ((integrableOn_const (C := (9 / 4 : ℝ))
          (s := Ioo (1 - r / 4) (1 + r / 4)) (by simp [Real.volume_Ioo])).integrable_indicator
          measurableSet_Ioo).integrableOn.mono' ?_ ?_
        · exact ((measurable_id.pow_const 2).smul
            (measurable_const.indicator hS_meas |>.comp
              (measurable_id.smul_const (u : Euclid3)))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [Real.norm_of_nonneg
            (smul_nonneg (sq_nonneg t) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
          by_cases hmem : t • (u : Euclid3) ∈ S
          · have htI : t ∈ Ioo (1 - r / 4) (1 + r / 4) := by
              have := hmem.1
              rwa [norm_smul, Real.norm_of_nonneg ht0.le, hu_norm, mul_one] at this
            rw [indicator_of_mem hmem, indicator_of_mem htI, smul_eq_mul, mul_one]
            nlinarith [htI.1, htI.2]
          · rw [indicator_of_notMem hmem, smul_zero]
            exact indicator_nonneg (fun _ _ ↦ by norm_num) _
      calc r / 8 = ∫ t in Ioo (1 - r / 4) (1 + r / 4), (1 / 4 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
        _ = ∫ t in Ioi (0 : ℝ),
              (Ioo (1 - r / 4) (1 + r / 4)).indicator (fun _ : ℝ ↦ (1 / 4 : ℝ)) t := by
            rw [setIntegral_indicator measurableSet_Ioo,
              inter_eq_right.mpr (fun t ht ↦ mem_Ioi.mpr (by linarith [ht.1]))]
        _ ≤ ∫ t in Ioi (0 : ℝ),
              t ^ 2 • S.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)) :=
            setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hdom
    · rw [indicator_of_notMem huB]
      exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
        smul_nonneg (sq_nonneg t) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have : IsFiniteMeasure (volume : Measure Euclid3).toSphere :=
    SmoothStarDomain.isFiniteMeasure_toSphere3
  have hint_prod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
    (μ := (volume : Measure Euclid3)) (S.indicator (fun _ : Euclid3 ↦ (1 : ℝ))) hS_int).1
  have hint_u : Integrable (fun u : sphere (0 : Euclid3) 1 ↦
      ∫ t in Ioi (0 : ℝ),
        t ^ 2 • S.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)))
      (volume : Measure Euclid3).toSphere := by
    have h1 := hint_prod.integral_prod_left
    refine h1.congr (ae_of_all _ fun u ↦ ?_)
    have := TauCeti.integral_volumeIoiPow (Module.finrank ℝ Euclid3 - 1)
      (fun t : ℝ ↦ S.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) (t • (u : Euclid3)))
    simpa [hfin] using this
  have hint_ind : Integrable ((closedBall θ₀ r).indicator (fun _ : sphere (0 : Euclid3) 1 ↦ r / 8))
      (volume : Measure Euclid3).toSphere :=
    (integrable_const _).indicator measurableSet_closedBall
  have hle := integral_mono hint_ind hint_u hradial_ge
  rw [← hpol, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at hle
  have hcomb : (volume : Measure Euclid3).toSphere.real (closedBall θ₀ r) * (r / 8) ≤
      (2 * r) ^ 3 * volume.real (ball (0 : Euclid3) 1) := hle.trans hlhs_le
  nlinarith

/-- Lower Ahlfors 2-regularity constant for `D.surfaceMeasure`. -/
def surfaceLowerConst (rMin rMax M : ℝ) : ℝ :=
  (rMin ^ 3 / rMax) * (volume.real (ball (0 : Euclid3) 1) / 72) / (2 * M + 2 * rMax) ^ 2

@[simp]
lemma surfaceLowerConst_def (rMin rMax M : ℝ) :
    surfaceLowerConst rMin rMax M =
      (rMin ^ 3 / rMax) * (volume.real (ball (0 : Euclid3) 1) / 72) / (2 * M + 2 * rMax) ^ 2 := by
  rfl

lemma surfaceLowerConst_pos {rMin rMax M : ℝ} (hrMin : 0 < rMin) (hrMax : 0 < rMax) (hM : 0 ≤ M) :
    0 < surfaceLowerConst rMin rMax M := by
  rw [surfaceLowerConst_def]
  have := volume_real_ball_one_pos
  positivity

/-- Upper Ahlfors 2-regularity constant for `D.surfaceMeasure`. -/
def surfaceUpperConst (rMin rMax M : ℝ) : ℝ :=
  (rMax ^ 3 * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2) *
    (64 * volume.real (ball (0 : Euclid3) 1)) / rMin ^ 2

@[simp]
lemma surfaceUpperConst_def (rMin rMax M : ℝ) :
    surfaceUpperConst rMin rMax M =
      (rMax ^ 3 * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2) *
        (64 * volume.real (ball (0 : Euclid3) 1)) / rMin ^ 2 := by rfl

lemma surfaceUpperConst_pos {rMin rMax M : ℝ} (hrMin : 0 < rMin) (hrMax : 0 < rMax) :
    0 < surfaceUpperConst rMin rMax M := by
  rw [surfaceUpperConst_def]
  have := volume_real_ball_one_pos
  have : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Lower Ahlfors 2-regularity of `D.surfaceMeasure` on all scales `r ∈ (0, 2 * D.rMax]`. -/
theorem SmoothStarDomain.surfaceMeasure_real_ball_ge (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) {r : ℝ} (hr : 0 < r) (hr_hi : r ≤ 2 * D.rMax) :
    surfaceLowerConst D.rMin D.rMax D.M * r ^ 2 ≤ D.surfaceMeasure.real (ball Q r) := by
  obtain ⟨θ₀, rfl⟩ := D.range_bdryMap ▸ hQ
  set L : ℝ := 2 * D.M + 2 * D.rMax
  have hL : 0 < L := by positivity [D.hM_nonneg, D.hrMax_pos]
  have hrL : r / L ≤ 2 := by
    rw [div_le_iff₀ hL]; linarith [D.hM_nonneg, D.hrMax_pos]
  have hpre : ball θ₀ (r / L) ⊆ D.bdryMap ⁻¹' ball (D.bdryMap θ₀) r := fun θ hθ ↦ by
    rw [mem_preimage, mem_ball, dist_eq_norm]
    have h1 : ‖(θ : Euclid3) - (θ₀ : Euclid3)‖ < r / L := by
      simpa [mem_ball, Subtype.dist_eq, dist_eq_norm] using hθ
    calc ‖D.bdryMap θ - D.bdryMap θ₀‖
        ≤ L * ‖(θ : Euclid3) - (θ₀ : Euclid3)‖ := D.bdryMap_dist_upper θ θ₀
      _ < L * (r / L) := mul_lt_mul_of_pos_left h1 hL
      _ = r := mul_div_cancel₀ r hL.ne'
  have : IsFiniteMeasure (volume : Measure Euclid3).toSphere :=
    SmoothStarDomain.isFiniteMeasure_toSphere3
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  have hmeas_eq : D.surfaceMeasure.real (ball (D.bdryMap θ₀) r) =
      ∫ θ : sphere (0 : Euclid3) 1,
        (D.bdryMap ⁻¹' ball (D.bdryMap θ₀) r).indicator D.surfaceJacobian θ
          ∂(volume : Measure Euclid3).toSphere := by
    rw [← integral_indicator_one measurableSet_ball, D.integral_surfaceMeasure]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    by_cases h : D.bdryMap θ ∈ ball (D.bdryMap θ₀) r
    · simp [indicator_of_mem h, indicator_of_mem (mem_preimage.mpr h)]
    · simp [indicator_of_notMem h,
        indicator_of_notMem (show θ ∉ D.bdryMap ⁻¹' ball (D.bdryMap θ₀) r from h)]
  rw [hmeas_eq]
  have hpt : ∀ θ : sphere (0 : Euclid3) 1,
      (ball θ₀ (r / L)).indicator (fun _ ↦ D.rMin ^ 3 / D.rMax) θ ≤
        (D.bdryMap ⁻¹' ball (D.bdryMap θ₀) r).indicator D.surfaceJacobian θ := fun θ ↦ by
    by_cases hθ : θ ∈ ball θ₀ (r / L)
    · rw [indicator_of_mem hθ, indicator_of_mem (hpre hθ)]
      exact D.surfaceJacobian_ge θ
    · rw [indicator_of_notMem hθ]
      exact indicator_nonneg (fun u _ ↦ (D.surfaceJacobian_pos u).le) _
  have hint_rhs : Integrable
      ((D.bdryMap ⁻¹' ball (D.bdryMap θ₀) r).indicator D.surfaceJacobian)
      (volume : Measure Euclid3).toSphere :=
    ((D.continuous_surfaceJacobian.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).indicator
      (measurableSet_ball.preimage D.continuous_bdryMap.measurable)
  have hle := integral_mono ((integrable_const _).indicator measurableSet_ball) hint_rhs hpt
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul] at hle
  have hsph := toSphere3_real_ball_ge θ₀ (div_pos hr hL) hrL
  calc surfaceLowerConst D.rMin D.rMax D.M * r ^ 2
      = (volume.real (ball (0 : Euclid3) 1) / 72) * (r / L) ^ 2 * (D.rMin ^ 3 / D.rMax) := by
        rw [surfaceLowerConst_def]; dsimp only [L]; field_simp [D.hrMax_pos.ne', hL.ne']
    _ ≤ (volume : Measure Euclid3).toSphere.real (ball θ₀ (r / L)) * (D.rMin ^ 3 / D.rMax) :=
        mul_le_mul_of_nonneg_right hsph (by positivity [D.hrMin_pos, D.hrMax_pos])
    _ ≤ _ := hle

/-- Upper Ahlfors 2-regularity of `D.surfaceMeasure` on all scales `r > 0`. -/
theorem SmoothStarDomain.surfaceMeasure_real_closedBall_le (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) {r : ℝ} (hr : 0 < r) :
    D.surfaceMeasure.real (closedBall Q r) ≤ surfaceUpperConst D.rMin D.rMax D.M * r ^ 2 := by
  obtain ⟨θ₀, rfl⟩ := D.range_bdryMap ▸ hQ
  set C_J : ℝ := D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2
  have hCJ_nn : 0 ≤ C_J := by positivity [D.hrMax_pos, D.hrMin_pos]
  have : IsFiniteMeasure (volume : Measure Euclid3).toSphere :=
    SmoothStarDomain.isFiniteMeasure_toSphere3
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  have hmeas_eq : D.surfaceMeasure.real (closedBall (D.bdryMap θ₀) r) =
      ∫ θ : sphere (0 : Euclid3) 1,
        (D.bdryMap ⁻¹' closedBall (D.bdryMap θ₀) r).indicator D.surfaceJacobian θ
          ∂(volume : Measure Euclid3).toSphere := by
    rw [← integral_indicator_one measurableSet_closedBall, D.integral_surfaceMeasure]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    by_cases h : D.bdryMap θ ∈ closedBall (D.bdryMap θ₀) r
    · simp [indicator_of_mem h, indicator_of_mem (mem_preimage.mpr h)]
    · simp [indicator_of_notMem h,
        indicator_of_notMem (show θ ∉ D.bdryMap ⁻¹' closedBall (D.bdryMap θ₀) r from h)]
  rw [hmeas_eq]
  set s : ℝ := min (r / D.rMin) 2
  have hs_pos : 0 < s := lt_min (div_pos hr D.hrMin_pos) two_pos
  have hs_le2 : s ≤ 2 := min_le_right _ _
  have hs_le : s ≤ r / D.rMin := min_le_left _ _
  have hpre : D.bdryMap ⁻¹' closedBall (D.bdryMap θ₀) r ⊆ closedBall θ₀ s := fun θ hθ ↦ by
    rw [mem_closedBall, Subtype.dist_eq, dist_eq_norm]
    have h1 : ‖D.bdryMap θ - D.bdryMap θ₀‖ ≤ r := by
      simpa [mem_preimage, mem_closedBall, dist_eq_norm] using hθ
    have h2 : ‖(θ : Euclid3) - (θ₀ : Euclid3)‖ ≤ r / D.rMin := by
      rw [le_div_iff₀ D.hrMin_pos, mul_comm]
      exact (D.bdryMap_dist_lower θ θ₀).trans h1
    have h3 : ‖(θ : Euclid3) - (θ₀ : Euclid3)‖ ≤ 2 := by
      calc ‖(θ : Euclid3) - (θ₀ : Euclid3)‖ ≤ ‖(θ : Euclid3)‖ + ‖(θ₀ : Euclid3)‖ :=
            norm_sub_le _ _
        _ = 2 := by rw [mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp θ₀.2]; norm_num
    exact le_min h2 h3
  have hpt : ∀ θ : sphere (0 : Euclid3) 1,
      (D.bdryMap ⁻¹' closedBall (D.bdryMap θ₀) r).indicator D.surfaceJacobian θ ≤
        (closedBall θ₀ s).indicator (fun _ ↦ C_J) θ := fun θ ↦ by
    by_cases hθ : θ ∈ D.bdryMap ⁻¹' closedBall (D.bdryMap θ₀) r
    · rw [indicator_of_mem hθ, indicator_of_mem (hpre hθ)]
      exact D.surfaceJacobian_le θ
    · rw [indicator_of_notMem hθ]
      exact indicator_nonneg (fun _ _ ↦ hCJ_nn) _
  have hint_lhs : Integrable
      ((D.bdryMap ⁻¹' closedBall (D.bdryMap θ₀) r).indicator D.surfaceJacobian)
      (volume : Measure Euclid3).toSphere :=
    ((D.continuous_surfaceJacobian.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).indicator
      (measurableSet_closedBall.preimage D.continuous_bdryMap.measurable)
  have hle := integral_mono hint_lhs ((integrable_const C_J).indicator measurableSet_closedBall) hpt
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at hle
  have hsph := toSphere3_real_closedBall_le θ₀ hs_pos hs_le2
  calc _ ≤ (volume : Measure Euclid3).toSphere.real (closedBall θ₀ s) * C_J := hle
    _ ≤ (64 * volume.real (ball (0 : Euclid3) 1) * s ^ 2) * C_J :=
        mul_le_mul_of_nonneg_right hsph hCJ_nn
    _ ≤ (64 * volume.real (ball (0 : Euclid3) 1) * (r / D.rMin) ^ 2) * C_J := by
        gcongr
    _ = surfaceUpperConst D.rMin D.rMax D.M * r ^ 2 := by
        rw [surfaceUpperConst_def]; dsimp only [C_J]; ring

/-- Uniform doubling constant for `D.surfaceMeasure` on `frontier D.openSet`. -/
def surfaceDoublingConst (rMin rMax M : ℝ) : ℝ :=
  4 * surfaceUpperConst rMin rMax M / surfaceLowerConst rMin rMax M

@[simp]
lemma surfaceDoublingConst_def (rMin rMax M : ℝ) :
    surfaceDoublingConst rMin rMax M =
      4 * surfaceUpperConst rMin rMax M / surfaceLowerConst rMin rMax M := by rfl

lemma surfaceDoublingConst_pos {rMin rMax M : ℝ} (hrMin : 0 < rMin) (hrMax : 0 < rMax)
    (hM : 0 ≤ M) : 0 < surfaceDoublingConst rMin rMax M := by
  rw [surfaceDoublingConst_def]
  exact div_pos (mul_pos (by norm_num) (surfaceUpperConst_pos hrMin hrMax))
    (surfaceLowerConst_pos hrMin hrMax hM)

/-- Global closed-ball doubling of `D.surfaceMeasure` centered on `frontier D.openSet`. -/
theorem SmoothStarDomain.surfaceMeasure_closedBall_two_mul_le (D : SmoothStarDomain)
    {Q : Euclid3} (hQ : Q ∈ frontier D.openSet) {r : ℝ} (hr : 0 < r) :
    D.surfaceMeasure (closedBall Q (2 * r)) ≤
      ENNReal.ofReal (surfaceDoublingConst D.rMin D.rMax D.M) *
        D.surfaceMeasure (closedBall Q r) := by
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  have hlo_pos := surfaceLowerConst_pos D.hrMin_pos D.hrMax_pos D.hM_nonneg
  have hdoub_nn := (surfaceDoublingConst_pos D.hrMin_pos D.hrMax_pos D.hM_nonneg).le
  have hm1 : D.surfaceMeasure (closedBall Q (2 * r)) =
      ENNReal.ofReal (D.surfaceMeasure.real (closedBall Q (2 * r))) :=
    (ENNReal.ofReal_toReal (measure_ne_top D.surfaceMeasure _)).symm
  have hm2 : D.surfaceMeasure (closedBall Q r) =
      ENNReal.ofReal (D.surfaceMeasure.real (closedBall Q r)) :=
    (ENNReal.ofReal_toReal (measure_ne_top D.surfaceMeasure _)).symm
  rw [hm1, hm2, ← ENNReal.ofReal_mul hdoub_nn]
  apply ENNReal.ofReal_le_ofReal
  by_cases hr_le : r ≤ 2 * D.rMax
  · have hup := D.surfaceMeasure_real_closedBall_le hQ (by positivity : 0 < 2 * r)
    have hlo : surfaceLowerConst D.rMin D.rMax D.M * r ^ 2 ≤
        D.surfaceMeasure.real (closedBall Q r) :=
      (D.surfaceMeasure_real_ball_ge hQ hr hr_le).trans
        (measureReal_mono ball_subset_closedBall (measure_ne_top _ _))
    have h1 : surfaceUpperConst D.rMin D.rMax D.M * (2 * r) ^ 2 =
        surfaceDoublingConst D.rMin D.rMax D.M *
          (surfaceLowerConst D.rMin D.rMax D.M * r ^ 2) := by
      rw [surfaceDoublingConst_def]; field_simp [hlo_pos.ne']; ring
    calc D.surfaceMeasure.real (closedBall Q (2 * r))
        ≤ surfaceUpperConst D.rMin D.rMax D.M * (2 * r) ^ 2 := hup
      _ = surfaceDoublingConst D.rMin D.rMax D.M *
            (surfaceLowerConst D.rMin D.rMax D.M * r ^ 2) := h1
      _ ≤ surfaceDoublingConst D.rMin D.rMax D.M * D.surfaceMeasure.real (closedBall Q r) :=
          mul_le_mul_of_nonneg_left hlo hdoub_nn
  · push Not at hr_le
    have hfull : frontier D.openSet ⊆ closedBall Q r := fun P hP ↦ by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖P - Q‖ ≤ ‖P‖ + ‖Q‖ := norm_sub_le _ _
        _ ≤ D.rMax + D.rMax := add_le_add (D.norm_le_rMax_of_mem_frontier hP)
            (D.norm_le_rMax_of_mem_frontier hQ)
        _ ≤ r := by linarith
    have heq_univ : D.surfaceMeasure (closedBall Q r) = D.surfaceMeasure univ := by
      refine le_antisymm (measure_mono (subset_univ _)) ?_
      calc D.surfaceMeasure univ
          ≤ D.surfaceMeasure (frontier D.openSet) + D.surfaceMeasure (frontier D.openSet)ᶜ := by
            simpa [union_compl_self] using
              measure_union_le (frontier D.openSet) (frontier D.openSet)ᶜ
        _ = D.surfaceMeasure (frontier D.openSet) := by
            rw [D.surfaceMeasure_compl_frontier, add_zero]
        _ ≤ D.surfaceMeasure (closedBall Q r) := measure_mono hfull
    have hge1 : 1 ≤ surfaceDoublingConst D.rMin D.rMax D.M := by
      have hlo := D.surfaceMeasure_real_ball_ge hQ D.hrMax_pos (by linarith [D.hrMax_pos])
      have hup := D.surfaceMeasure_real_closedBall_le hQ D.hrMax_pos
      have hle_bc : D.surfaceMeasure.real (ball Q D.rMax) ≤
          D.surfaceMeasure.real (closedBall Q D.rMax) :=
        measureReal_mono ball_subset_closedBall (measure_ne_top _ _)
      have hlu : surfaceLowerConst D.rMin D.rMax D.M ≤ surfaceUpperConst D.rMin D.rMax D.M :=
        le_of_mul_le_mul_right (hlo.trans (hle_bc.trans hup)) (sq_pos_of_pos D.hrMax_pos)
      rw [surfaceDoublingConst_def, one_le_div hlo_pos]
      linarith
    have hle_m : D.surfaceMeasure.real (closedBall Q (2 * r)) ≤
        D.surfaceMeasure.real (closedBall Q r) := by
      rw [measureReal_def, measureReal_def, heq_univ]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
    calc D.surfaceMeasure.real (closedBall Q (2 * r))
        ≤ 1 * D.surfaceMeasure.real (closedBall Q r) := by rwa [one_mul]
      _ ≤ surfaceDoublingConst D.rMin D.rMax D.M * D.surfaceMeasure.real (closedBall Q r) :=
          mul_le_mul_of_nonneg_right hge1 measureReal_nonneg

/-- Induced surface measure on the compact metric space `frontier D.openSet`. -/
def SmoothStarDomain.boundaryMeasure (D : SmoothStarDomain) : Measure (frontier D.openSet) :=
  D.surfaceMeasure.comap Subtype.val

@[simp]
lemma SmoothStarDomain.boundaryMeasure_def (D : SmoothStarDomain) :
    D.boundaryMeasure = D.surfaceMeasure.comap Subtype.val := by rfl

/-- Pushforward of `D.boundaryMeasure` along `Subtype.val` recovers `D.surfaceMeasure`. -/
lemma SmoothStarDomain.map_boundaryMeasure_eq (D : SmoothStarDomain) :
    Measure.map (Subtype.val : frontier D.openSet → Euclid3) D.boundaryMeasure =
      D.surfaceMeasure := by
  have hemb : MeasurableEmbedding (Subtype.val : frontier D.openSet → Euclid3) :=
    MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, D.boundaryMeasure_def,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hemb.measurableSet_image.mpr ht) _ (hs.preimage hemb.measurable),
    image_preimage_eq_inter_range, Subtype.range_coe_subtype]
  have hdiff : D.surfaceMeasure (s \ frontier D.openSet) = 0 :=
    measure_mono_null (sdiff_subset_compl _ _) D.surfaceMeasure_compl_frontier
  calc D.surfaceMeasure (s ∩ frontier D.openSet)
      = 0 + D.surfaceMeasure (s ∩ frontier D.openSet) := (zero_add _).symm
    _ = D.surfaceMeasure (s \ frontier D.openSet) + D.surfaceMeasure (s ∩ frontier D.openSet) := by
        rw [hdiff]
    _ = D.surfaceMeasure ((s \ frontier D.openSet) ∪ (s ∩ frontier D.openSet)) :=
        (measure_union disjoint_sdiff_inter (hs.inter isClosed_frontier.measurableSet)).symm
    _ = D.surfaceMeasure s := by rw [sdiff_union_inter]

/-- Lebesgue integral over `D.boundaryMeasure` equals the integral over `D.surfaceMeasure`. -/
lemma SmoothStarDomain.lintegral_boundaryMeasure (D : SmoothStarDomain) {f : Euclid3 → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ q, f (q : Euclid3) ∂D.boundaryMeasure = ∫⁻ Q, f Q ∂D.surfaceMeasure := by
  rw [← D.map_boundaryMeasure_eq,
    lintegral_map hf (MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet).measurable]

/-- Open balls in `frontier D.openSet` have the same `D.boundaryMeasure` as ambient balls under
`D.surfaceMeasure`. -/
lemma SmoothStarDomain.boundaryMeasure_ball (D : SmoothStarDomain) (q : frontier D.openSet)
    (r : ℝ) :
    D.boundaryMeasure (ball q r) = D.surfaceMeasure (ball (q : Euclid3) r) := by
  have hemb : MeasurableEmbedding (Subtype.val : frontier D.openSet → Euclid3) :=
    MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet
  rw [← D.map_boundaryMeasure_eq, Measure.map_apply hemb.measurable measurableSet_ball]
  congr 1

/-- Set Lebesgue integral over an open ball in `frontier D.openSet` equals the ambient ball
integral under `D.surfaceMeasure`. -/
lemma SmoothStarDomain.setLIntegral_boundaryMeasure_ball (D : SmoothStarDomain)
    (q : frontier D.openSet) (r : ℝ) {f : Euclid3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in ball q r, f (p : Euclid3) ∂D.boundaryMeasure =
      ∫⁻ P in ball (q : Euclid3) r, f P ∂D.surfaceMeasure := by
  have hemb : MeasurableEmbedding (Subtype.val : frontier D.openSet → Euclid3) :=
    MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet
  rw [← D.map_boundaryMeasure_eq, setLIntegral_map measurableSet_ball hf hemb.measurable]
  congr 1

/-- `D.boundaryMeasure` is a finite measure. -/
lemma SmoothStarDomain.isFiniteMeasure_boundaryMeasure (D : SmoothStarDomain) :
    IsFiniteMeasure D.boundaryMeasure := by
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  refine ⟨?_⟩
  have h1 := D.map_boundaryMeasure_eq
  have h2 : D.boundaryMeasure univ = D.surfaceMeasure univ := by
    have hmeas : Measurable (Subtype.val : frontier D.openSet → Euclid3) :=
      (MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet).measurable
    rw [← h1, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ]
  rw [h2]; exact measure_lt_top _ _

/-- `D.boundaryMeasure` is globally doubling (`IsDoublingMeasureWith`) with constant
`surfaceDoublingConst D.rMin D.rMax D.M`. -/
theorem SmoothStarDomain.isDoublingMeasureWith_boundaryMeasure (D : SmoothStarDomain) :
    IsDoublingMeasureWith
      (Real.toNNReal (surfaceDoublingConst D.rMin D.rMax D.M)) D.boundaryMeasure := by
  intro q r hr
  have hemb : MeasurableEmbedding (Subtype.val : frontier D.openSet → Euclid3) :=
    MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet
  have hpre : ∀ s : ℝ, (Subtype.val : frontier D.openSet → Euclid3) '' closedBall q s =
      closedBall (q : Euclid3) s ∩ frontier D.openSet := fun s ↦ by
    ext x
    simp only [mem_image, mem_closedBall, mem_inter_iff, Subtype.exists, Subtype.dist_eq]
    constructor
    · rintro ⟨a, ha, hda, rfl⟩; exact ⟨hda, ha⟩
    · rintro ⟨hdx, hx⟩; exact ⟨x, hx, hdx, rfl⟩
  have hmeas_eq : ∀ s : ℝ, D.boundaryMeasure (closedBall q s) =
      D.surfaceMeasure (closedBall (q : Euclid3) s) := fun s ↦ by
    rw [boundaryMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hemb.measurableSet_image.mpr ht) _ measurableSet_closedBall, hpre s]
    have hdiff : D.surfaceMeasure (closedBall (q : Euclid3) s \ frontier D.openSet) = 0 :=
      measure_mono_null (sdiff_subset_compl _ _) D.surfaceMeasure_compl_frontier
    have hunion : (closedBall (q : Euclid3) s \ frontier D.openSet) ∪
        (closedBall (q : Euclid3) s ∩ frontier D.openSet) = closedBall (q : Euclid3) s :=
      sdiff_union_inter _ _
    have hdisj : Disjoint (closedBall (q : Euclid3) s \ frontier D.openSet)
        (closedBall (q : Euclid3) s ∩ frontier D.openSet) :=
      disjoint_sdiff_inter
    calc D.surfaceMeasure (closedBall (q : Euclid3) s ∩ frontier D.openSet)
        = 0 + D.surfaceMeasure (closedBall (q : Euclid3) s ∩ frontier D.openSet) :=
          (zero_add _).symm
      _ = D.surfaceMeasure (closedBall (q : Euclid3) s \ frontier D.openSet) +
            D.surfaceMeasure (closedBall (q : Euclid3) s ∩ frontier D.openSet) := by rw [hdiff]
      _ = D.surfaceMeasure ((closedBall (q : Euclid3) s \ frontier D.openSet) ∪
            (closedBall (q : Euclid3) s ∩ frontier D.openSet)) :=
          (measure_union hdisj
            (measurableSet_closedBall.inter isClosed_frontier.measurableSet)).symm
      _ = D.surfaceMeasure (closedBall (q : Euclid3) s) := by rw [hunion]
  rw [hmeas_eq (2 * r), hmeas_eq r]
  exact D.surfaceMeasure_closedBall_two_mul_le q.2 hr


end

end MeasureTheory

module

public import PaperLib.Probability.JumpDirichletHeatKernel.ConeHardyInequality
public import PaperLib.Probability.JumpDirichletHeatKernel.CubeKernelLower
public import PaperLib.Probability.JumpDirichletHeatKernel.KilledKernelPositivity

/-!
# Ground-State Boundary Lower Bound and Euclidean Nash Inequality

This module proves two core ingredients for the Brownian ($\alpha = 2$) intrinsic
ultracontractivity proof on bounded open uniform-cone domains:

1. `ProbabilityTheory.groundState_ge_boundaryDist_rpow`: for a Brownian ground state $\varphi$
   on a bounded open domain $D$ satisfying `HasUniformConeCondition D ε`, there exist
   constants $C_\varphi > 0$ and $\gamma > 0$ such that
   $C_\varphi \delta_D(x)^\gamma \le \varphi(x)$ for all $x \in D$. The proof chains one-step cube
   Dirichlet heat kernel lower bounds
   (`exists_cubeDirichletKernel_scaling_lower`, `cubeDirichletKernel_le_pD_of_brownian`)
   geometrically along the interior cone axis into a compact interior core.
2. `ProbabilityTheory.euclidean_nash_of_gaussEnergy`: the Euclidean Nash inequality
   $(\int_D g^2)^{1 + 2/d} \le C_E\,\mathcal{E}_{\mathrm{Gauss}}(g)\,(\int_D |g|)^{4/d}$
   derived directly from `gaussEnergyStep_toReal_eq_quad` and `gaussEnergyStep_le_gaussEnergy`
   by optimizing over dyadic scales $t = 2^k$.
-/

open MeasureTheory Metric Set Filter Topology PaperLib.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

public section GroundStateLower

variable {d : ℕ}

private lemma exists_frontier_dist_eq_boundaryDist (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∃ q ∈ frontier D, dist x q = boundaryDist D x := by
  have hDc_ne : Dᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall x
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    refine ⟨x + (|R| + 1) • e0, fun hD ↦ ?_⟩
    have h1 := mem_closedBall.mp (hR hD)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one] at h1
    linarith [le_abs_self R]
  let δ := boundaryDist D x
  have hδ_pos : 0 < δ := boundaryDist_pos_of_isOpen hD_open hDc_ne hx
  let K : Set (EuclideanSpace ℝ (Fin d)) := Dᶜ ∩ closedBall x (δ + 1)
  have hK_ne : K.Nonempty := by
    have hlt : Metric.infDist x Dᶜ < δ + 1 := by change δ < δ + 1; linarith
    obtain ⟨y, hyDc, hy_lt⟩ := (Metric.infDist_lt_iff hDc_ne).mp hlt
    exact ⟨y, hyDc, by rw [mem_closedBall, dist_comm]; exact hy_lt.le⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall x (δ + 1)).of_isClosed_subset
      (hD_open.isClosed_compl.inter isClosed_closedBall) inter_subset_right
  obtain ⟨q, hqK, hq_min⟩ := hK_comp.exists_isMinOn hK_ne
    ((continuous_const.dist continuous_id : Continuous fun y ↦ dist x y).continuousOn)
  have hdist_eq : dist x q = δ := by
    refine le_antisymm ?_ (boundaryDist_le_dist_of_notMem hqK.1)
    by_contra hgt
    push Not at hgt
    obtain ⟨y, hyDc, hy_lt⟩ :=
      (Metric.infDist_lt_iff hDc_ne).mp (show Metric.infDist x Dᶜ < dist x q from hgt)
    have hy_le : dist x y ≤ δ + 1 := by
      have h1 := hqK.2
      rw [mem_closedBall, dist_comm] at h1
      linarith
    have hyK : y ∈ K := ⟨hyDc, by rwa [mem_closedBall, dist_comm]⟩
    have hmin_y : dist x q ≤ dist x y := hq_min hyK
    linarith
  have hq_cl : q ∈ closure D := by
    rw [Metric.mem_closure_iff]
    intro r hr
    let t : ℝ := max (1 / 2 : ℝ) (1 - r / (2 * δ))
    have hfrac_pos : 0 < r / (2 * δ) := by positivity
    have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith)
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    let z : EuclideanSpace ℝ (Fin d) := x + t • (q - x)
    have hz_dist_x : dist x z = t * δ := by
      rw [dist_eq_norm, show x - z = (-t) • (q - x) by dsimp only [z]; module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, ← dist_eq_norm, dist_comm, hdist_eq]
    have hz_D : z ∈ D := by
      by_contra hz_notD
      have hle : δ ≤ dist x z := boundaryDist_le_dist_of_notMem hz_notD
      nlinarith
    have hz_dist_q : dist q z < r := by
      have hqz : q - z = (1 - t) • (q - x) := by dsimp only [z]; module
      rw [dist_eq_norm, hqz, norm_smul, Real.norm_of_nonneg (by linarith),
        ← dist_eq_norm, dist_comm, hdist_eq]
      have h1mt : 1 - t ≤ r / (2 * δ) := by
        have := le_max_right (1 / 2 : ℝ) (1 - r / (2 * δ))
        linarith
      calc (1 - t) * δ ≤ (r / (2 * δ)) * δ := mul_le_mul_of_nonneg_right h1mt hδ_pos.le
        _ = r / 2 := by field_simp [hδ_pos.ne']
        _ < r := half_lt_self hr
    exact ⟨z, hz_D, hz_dist_q⟩
  exact ⟨q, ⟨hq_cl, by rw [hD_open.interior_eq]; exact hqK.1⟩, hdist_eq⟩

private lemma groundState_ball_step {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hp_gauss : p = gaussianWholeSpaceKernel (d := d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ} (heig_pos : 0 < eig)
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hφ_bdd : ∃ M > 0, ∀ x ∈ D, φ x ≤ M)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D,
      ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    {c₀ : ℝ}
    (hc₀ : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∀ u ∈ Metric.ball x₀ r, ∀ v ∈ Metric.ball x₀ r,
        c₀ * r ^ (-(d : ℝ)) ≤ cubeDirichletKernel x₀ (2 * r) (r ^ 2) u v)
    {z u v : EuclideanSpace ℝ (Fin d)} {r ρ m : ℝ}
    (hr : 0 < r) (hρ0 : 0 < ρ) (hm : 0 ≤ m)
    (hballD : Metric.ball z (3 * Real.sqrt d * r) ⊆ D)
    (hu : u ∈ Metric.ball z r)
    (hB_sub : Metric.ball v (ρ * r) ⊆ Metric.ball z r)
    (hφ_lb : ∀ w ∈ Metric.ball v (ρ * r), m ≤ φ w) :
    (c₀ * ρ ^ d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * m ≤ φ u := by
  have hd : 1 ≤ d := hsys.1
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hQ_cl : closure (openCube z (2 * r)) ⊆ D :=
    (closure_openCube_subset_ball z (by positivity) (by nlinarith)).trans hballD
  have hball_Q : Metric.ball z r ⊆ openCube z (2 * r) :=
    (Metric.ball_subset_ball (by linarith)).trans (ball_subset_openCube z (2 * r))
  have huD : u ∈ D := hQ_cl (subset_closure (hball_Q hu))
  have ht : 0 < r ^ 2 := sq_pos_of_pos hr
  have hB_meas : MeasurableSet (Metric.ball v (ρ * r)) := isOpen_ball.measurableSet
  have hB_sub_D : Metric.ball v (ρ * r) ⊆ D :=
    fun _ hw ↦ hQ_cl (subset_closure (hball_Q (hB_sub hw)))
  obtain ⟨M, hM_pos, hM_bd⟩ := hφ_bdd
  have hint_D : IntegrableOn (fun y ↦ pD D (r ^ 2) u y * φ y) D volume := by
    have hmeas : Measurable (fun y ↦ pD D (r ^ 2) u y * φ y) :=
      (hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
        hφ_meas
    refine ((hk.integrableOn ht u).const_mul M).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (hk.nonneg ht u y) (hφ_pos y hy).le), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM_bd y hy) (hk.nonneg ht u y)
  have hvolB : volume.real (Metric.ball v (ρ * r)) =
      (ρ * r) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume v (by positivity : 0 < ρ * r),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have hB_fin : volume (Metric.ball v (ρ * r)) < ⊤ := measure_ball_lt_top
  have hker_lb : ∀ y ∈ Metric.ball v (ρ * r),
      (c₀ * r ^ (-(d : ℝ))) * m ≤ pD D (r ^ 2) u y * φ y := fun y hy ↦ by
    have hyz : y ∈ Metric.ball z r := hB_sub hy
    have hcube := hc₀ z hr u hu y hyz
    have hpD_ge := cubeDirichletKernel_le_pD_of_brownian hsys hp_gauss hD_open (by positivity)
      hQ_cl ht (hball_Q hu) (hball_Q hyz)
    exact mul_le_mul (hcube.trans hpD_ge) (hφ_lb y hy) hm (hk.nonneg ht u y)
  have hint_ge :
      (c₀ * ρ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * m ≤
        ∫ y in D, pD D (r ^ 2) u y * φ y := by
    calc (c₀ * ρ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * m
        = volume.real (Metric.ball v (ρ * r)) * ((c₀ * r ^ (-(d : ℝ))) * m) := by
          rw [hvolB, mul_pow]
          have hinv : r ^ d * r ^ (-(d : ℝ)) = 1 := by
            rw [← Real.rpow_natCast r d, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
          calc (c₀ * ρ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * m
              = c₀ * ρ ^ d * (r ^ d * r ^ (-(d : ℝ))) *
                  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * m := by
                rw [hinv, mul_one]
            _ = ρ ^ d * r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
                  (c₀ * r ^ (-(d : ℝ)) * m) := by ring
      _ = ∫ _y in Metric.ball v (ρ * r), (c₀ * r ^ (-(d : ℝ))) * m := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in Metric.ball v (ρ * r), pD D (r ^ 2) u y * φ y :=
          setIntegral_mono_on (integrableOn_const (hs := hB_fin.ne))
            (hint_D.mono_set hB_sub_D) hB_meas hker_lb
      _ ≤ ∫ y in D, pD D (r ^ 2) u y * φ y :=
          setIntegral_mono_set hint_D
            (by filter_upwards [ae_restrict_mem hD_open.measurableSet] with y hy
                exact mul_nonneg (hk.nonneg ht u y) (hφ_pos y hy).le)
            hB_sub_D.eventuallySubset
  have heig := hφ_eigt (r ^ 2) ht u huD
  have hexp_le : Real.exp (-eig * r ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  calc (c₀ * ρ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * m
      ≤ ∫ y in D, pD D (r ^ 2) u y * φ y := hint_ge
    _ = Real.exp (-eig * r ^ 2) * φ u := heig
    _ ≤ 1 * φ u := mul_le_mul_of_nonneg_right hexp_le (hφ_pos u huD).le
    _ = φ u := one_mul _

/-- Polynomial boundary lower bound for the Brownian ground state on bounded open uniform-cone
domains: $\exists\,C_\varphi > 0,\,\gamma > 0$ such that
$C_\varphi\,\delta_D(x)^\gamma \le \varphi(x)$ for all $x \in D$. -/
theorem groundState_ge_boundaryDist_rpow {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hp_gauss : p = gaussianWholeSpaceKernel (d := d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_ne : D.Nonempty) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {ε : ℝ} (hcone : HasUniformConeCondition D ε)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ} (heig_pos : 0 < eig)
    (hφ_meas : Measurable φ) (hφ_cont : ContinuousOn φ D)
    (hφ_pos : ∀ x ∈ D, 0 < φ x) (hφ_bdd : ∃ M > 0, ∀ x ∈ D, φ x ≤ M)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D,
      ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x) :
    ∃ C_φ > 0, ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ D, C_φ * boundaryDist D x ^ γ ≤ φ x := by
  have hd : 1 ≤ d := hsys.1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  obtain ⟨hε0, hεpi, hcone_pt⟩ := hcone
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε0 (hεpi.trans_lt (by linarith [Real.pi_pos]))
  have hsin_le : Real.sin ε ≤ 1 := Real.sin_le_one ε
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_cubeDirichletKernel_scaling_lower d
  let v1 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv1_pos : 0 < v1 := by
    dsimp only [v1]
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let κ_c : ℝ := Real.sin ε / (8 * Real.sqrt d)
  have hκ_pos : 0 < κ_c := by dsimp only [κ_c]; positivity
  have hκ_le : κ_c ≤ 1 / 8 := by
    dsimp only [κ_c]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let lam : ℝ := 1 + κ_c / 2
  have hlam_gt1 : 1 < lam := by dsimp only [lam]; linarith
  let θ : ℝ := min (1 / 2 : ℝ) (c₀ * (1 / 4 : ℝ) ^ d * v1)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_lt1 : θ < 1 := hθ_le_half.trans_lt (by norm_num)
  have hθ_le_c : θ ≤ c₀ * (1 / 4 : ℝ) ^ d * v1 := min_le_right _ _
  let θ₀ : ℝ := c₀ * (κ_c / 8) ^ d * v1
  have hθ₀_pos : 0 < θ₀ := by dsimp only [θ₀]; positivity
  let γ : ℝ := -Real.log θ / Real.log lam
  have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ_pos hθ_lt1
  have hloglam_pos : 0 < Real.log lam := Real.log_pos hlam_gt1
  have hγ_pos : 0 < γ := div_pos (neg_pos.mpr hlogθ_neg) hloglam_pos
  let δ_core : ℝ := min (ε / 2) ((Real.sin ε / 4) * (ε / (2 * lam)))
  have hδcore_pos : 0 < δ_core := lt_min (by positivity) (by positivity)
  let K_core : Set (EuclideanSpace ℝ (Fin d)) := {w ∈ closure D | δ_core ≤ boundaryDist D w}
  have hK_closed : IsClosed K_core :=
    isClosed_closure.inter (isClosed_le continuous_const (continuous_boundaryDist D))
  have hK_comp : IsCompact K_core :=
    hD_bdd.isCompact_closure.of_isClosed_subset hK_closed fun _ hw ↦ hw.1
  have hK_sub : K_core ⊆ D := fun w hw ↦ by
    by_contra hnotD
    have h0 : boundaryDist D w = 0 := by
      have hle : boundaryDist D w ≤ dist w w := boundaryDist_le_dist_of_notMem hnotD
      rw [dist_self] at hle
      exact le_antisymm hle (boundaryDist_nonneg D w)
    linarith [hw.2]
  obtain ⟨m_core, hm_pos, hm_lb⟩ : ∃ m > 0, ∀ w ∈ K_core, m ≤ φ w := by
    by_cases hne : K_core.Nonempty
    · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
        hK_comp.exists_isMinOn hne (hφ_cont.mono hK_sub)
      exact ⟨φ w₀, hφ_pos w₀ (hK_sub hw₀_mem), fun w hw ↦ hw₀_min hw⟩
    · exact ⟨1, one_pos, fun w hw ↦ False.elim (hne ⟨w, hw⟩)⟩
  have hDc_ne : Dᶜ.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hD_ne
    obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall x₀
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    refine ⟨x₀ + (|R| + 1) • e0, fun hD ↦ ?_⟩
    have h1 := mem_closedBall.mp (hR hD)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one] at h1
    linarith [le_abs_self R]
  have ⟨q₀, hq₀_notD⟩ := hDc_ne
  obtain ⟨R₀, hR₀⟩ := hD_bdd.subset_closedBall q₀
  let R_D : ℝ := max 1 R₀
  have hRD_pos : 0 < R_D := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbd_le_RD : ∀ x ∈ D, boundaryDist D x ≤ R_D := fun x hx ↦
    (boundaryDist_le_dist_of_notMem hq₀_notD).trans
      ((mem_closedBall.mp (hR₀ hx)).trans (le_max_right _ _))
  let C₁ : ℝ := m_core / R_D ^ γ
  let C₂ : ℝ := θ₀ * m_core * (4 * Real.sqrt d * ε) ^ (-γ)
  let C_φ : ℝ := min C₁ C₂
  have hCφ_pos : 0 < C_φ := lt_min (by positivity) (by positivity)
  refine ⟨C_φ, hCφ_pos, γ, hγ_pos, fun x hx ↦ ?_⟩
  by_cases hbig : δ_core ≤ boundaryDist D x
  · have hx_core : x ∈ K_core := ⟨subset_closure hx, hbig⟩
    have hpow_le : boundaryDist D x ^ γ ≤ R_D ^ γ :=
      Real.rpow_le_rpow (boundaryDist_nonneg D x) (hbd_le_RD x hx) hγ_pos.le
    calc C_φ * boundaryDist D x ^ γ ≤ C₁ * boundaryDist D x ^ γ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _)
            (Real.rpow_nonneg (boundaryDist_nonneg D x) _)
      _ ≤ C₁ * R_D ^ γ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = m_core := by dsimp only [C₁]; field_simp [(Real.rpow_pos_of_pos hRD_pos γ).ne']
      _ ≤ φ x := hm_lb x hx_core
  · push Not at hbig
    have hδ_pos : 0 < boundaryDist D x := boundaryDist_pos_of_isOpen hD_open hDc_ne hx
    have hδ_lt_ε : boundaryDist D x < ε := by
      have : δ_core ≤ ε / 2 := min_le_left _ _
      linarith
    obtain ⟨q, hq_fr, hxq_dist⟩ := exists_frontier_dist_eq_boundaryDist hd hD_open hD_bdd hx
    have hx_cl_ball : x ∈ closure D ∩ Metric.ball q ε :=
      ⟨subset_closure hx, by rwa [Metric.mem_ball, hxq_dist]⟩
    obtain ⟨ξ, hξ, hcone_x⟩ := hcone_pt q hq_fr
    have hcone_sub : puncturedConeSet x ξ ε ⊆ D := hcone_x x hx_cl_ball
    let r_init : ℝ := boundaryDist D x / (4 * Real.sqrt d)
    have hrinit_pos : 0 < r_init := by dsimp only [r_init]; positivity
    let s₀ : ℝ := r_init / 2
    have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
    have hs₀_eq : s₀ = boundaryDist D x / (8 * Real.sqrt d) := by
      dsimp only [s₀, r_init]; ring
    have hs₀_lt : s₀ < ε / 2 := by
      rw [hs₀_eq]
      have h1 : boundaryDist D x / (8 * Real.sqrt d) ≤ boundaryDist D x / 8 :=
        div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by linarith)
      linarith
    let ratio : ℝ := ε / (2 * s₀)
    have hratio_gt1 : 1 < ratio := by
      dsimp only [ratio]
      rw [one_lt_div (by positivity)]
      linarith
    let N : ℕ := Nat.floor (Real.log ratio / Real.log lam)
    have hN_le : (N : ℝ) ≤ Real.log ratio / Real.log lam :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hratio_gt1.le) hloglam_pos.le)
    have hN_gt : Real.log ratio / Real.log lam < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlamN_le : lam ^ N ≤ ratio := by
      have h1 : (N : ℝ) * Real.log lam ≤ Real.log ratio := (le_div_iff₀ hloglam_pos).mp hN_le
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by linarith), mul_comm, ← Real.rpow_def_of_pos (by linarith),
        Real.rpow_natCast] at h2
      exact h2
    have hlamN_gt : ratio < lam ^ (N + 1) := by
      have h1 : Real.log ratio < ((N : ℝ) + 1) * Real.log lam :=
        (div_lt_iff₀ hloglam_pos).mp hN_gt
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by linarith), mul_comm, ← Real.rpow_def_of_pos (by linarith),
        ← Nat.cast_add_one, Real.rpow_natCast] at h2
      exact h2
    let s : ℕ → ℝ := fun k ↦ s₀ * lam ^ k
    have hs_pos : ∀ k, 0 < s k := fun k ↦ by dsimp only [s]; positivity
    have hs_le : ∀ k ≤ N, s k ≤ ε / 2 := fun k hk ↦ by
      dsimp only [s]
      have hp : lam ^ k ≤ lam ^ N := pow_le_pow_right₀ hlam_gt1.le hk
      calc s₀ * lam ^ k ≤ s₀ * lam ^ N := mul_le_mul_of_nonneg_left hp hs₀_pos.le
        _ ≤ s₀ * (ε / (2 * s₀)) := mul_le_mul_of_nonneg_left hlamN_le hs₀_pos.le
        _ = ε / 2 := by field_simp [hs₀_pos.ne']
    have hsN_gt : ε / (2 * lam) < s N := by
      dsimp only [s]
      have h1 : ε / (2 * s₀) < lam ^ N * lam := by simpa [pow_succ] using hlamN_gt
      have h2 : ε / (2 * lam) < s₀ * lam ^ N := by
        rw [div_lt_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ (by positivity : 0 < 2 * s₀)).mp h1
        nlinarith
      exact h2
    let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ Metric.ball (x + s k • ξ) (κ_c * s k / 4)
    have hBN_core : ∀ w ∈ B N, m_core ≤ φ w := fun w hw ↦ by
      have hball_cone : Metric.ball (x + s N • ξ) (Real.sin ε / 2 * s N) ⊆ D :=
        (ball_subset_puncturedConeSet_axis hε0 hεpi hξ (hs_pos N) (hs_le N le_rfl)).trans
          hcone_sub
      have hw_ball : Metric.ball w (Real.sin ε / 4 * s N) ⊆ D := by
        intro z hz
        apply hball_cone
        rw [Metric.mem_ball] at hw hz ⊢
        have hκ4 : κ_c * s N / 4 ≤ Real.sin ε / 4 * s N := by
          dsimp only [κ_c]
          have h1 : Real.sin ε / (8 * Real.sqrt d) ≤ Real.sin ε :=
            div_le_self hsin_pos.le (by linarith)
          have h2 : Real.sin ε / (8 * Real.sqrt d) / 4 ≤ Real.sin ε / 4 := by linarith
          have h3 := mul_le_mul_of_nonneg_right h2 (hs_pos N).le
          linarith
        linarith [dist_triangle z w (x + s N • ξ)]
      have hw_bd : δ_core ≤ boundaryDist D w := by
        have hle1 : Real.sin ε / 4 * s N ≤ boundaryDist D w := by
          by_contra hlt
          push Not at hlt
          obtain ⟨y, hyDc, hy_lt⟩ := (Metric.infDist_lt_iff hDc_ne).mp
            (show Metric.infDist w Dᶜ < Real.sin ε / 4 * s N from hlt)
          exact hyDc (hw_ball (by rwa [Metric.mem_ball, dist_comm]))
        have hle2 : δ_core ≤ Real.sin ε / 4 * (ε / (2 * lam)) := min_le_right _ _
        have hle3 : Real.sin ε / 4 * (ε / (2 * lam)) < Real.sin ε / 4 * s N :=
          mul_lt_mul_of_pos_left hsN_gt (by positivity)
        linarith
      have hwD : w ∈ D := hw_ball (Metric.mem_ball_self (by positivity))
      exact hm_lb w ⟨subset_closure hwD, hw_bd⟩
    have hchain : ∀ m ≤ N, ∀ u ∈ B (N - m), θ ^ m * m_core ≤ φ u := by
      intro m
      induction m with
      | zero =>
          intro _ u hu
          simp only [pow_zero, one_mul]
          exact hBN_core u hu
      | succ m ih =>
          intro hm u hu
          have hmN : m ≤ N := Nat.le_of_succ_le hm
          let k := N - (m + 1)
          have hk1 : k + 1 = N - m := by omega
          have hk1_le : k + 1 ≤ N := by omega
          have hstep_r : 0 < κ_c * s (k + 1) := mul_pos hκ_pos (hs_pos (k + 1))
          have hball_z :
              Metric.ball (x + s (k + 1) • ξ) (3 * Real.sqrt d * (κ_c * s (k + 1))) ⊆ D := by
            refine (Metric.ball_subset_ball ?_).trans
              ((ball_subset_puncturedConeSet_axis hε0 hεpi hξ (hs_pos (k + 1))
                (hs_le (k + 1) hk1_le)).trans hcone_sub)
            dsimp only [κ_c]
            have h1 : 3 * Real.sqrt d * (Real.sin ε / (8 * Real.sqrt d) * s (k + 1)) =
                (3 / 8) * Real.sin ε * s (k + 1) := by
              field_simp [hsqrt_pos.ne']
            rw [h1]
            exact mul_le_mul_of_nonneg_right (by linarith [hsin_pos]) (hs_pos (k + 1)).le
          have hu_z : u ∈ Metric.ball (x + s (k + 1) • ξ) (κ_c * s (k + 1)) := by
            rw [Metric.mem_ball] at hu ⊢
            have hsk1 : s (k + 1) = lam * s k := by dsimp only [s]; rw [pow_succ]; ring
            have hdist_c : dist (x + s k • ξ) (x + s (k + 1) • ξ) = (κ_c / 2) * s k := by
              have hsub :
                  x + s k • ξ - (x + s (k + 1) • ξ) = (-(s (k + 1) - s k)) • ξ := by module
              rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, hξ, mul_one, hsk1]
              have hdiff : lam * s k - s k = (κ_c / 2) * s k := by dsimp only [lam]; ring
              rw [hdiff, abs_of_pos (by positivity)]
            have hlt : dist u (x + s (k + 1) • ξ) < κ_c * s k / 4 + (κ_c / 2) * s k := by
              linarith [dist_triangle u (x + s k • ξ) (x + s (k + 1) • ξ)]
            have hle_r : κ_c * s k / 4 + (κ_c / 2) * s k ≤ κ_c * s (k + 1) := by
              rw [hsk1]
              have hmul : (3 / 4 : ℝ) * (κ_c * s k) ≤ lam * (κ_c * s k) :=
                mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hκ_pos.le (hs_pos k).le)
              linarith
            linarith
          have hB_sub_z :
              Metric.ball (x + s (k + 1) • ξ) ((1 / 4 : ℝ) * (κ_c * s (k + 1))) ⊆
                Metric.ball (x + s (k + 1) • ξ) (κ_c * s (k + 1)) :=
            Metric.ball_subset_ball (by linarith [hstep_r])
          have hlb_next :
              ∀ w ∈ Metric.ball (x + s (k + 1) • ξ) ((1 / 4 : ℝ) * (κ_c * s (k + 1))),
                θ ^ m * m_core ≤ φ w := fun w hw ↦ by
            have hw' : w ∈ B (N - m) := by
              rw [← hk1]; dsimp only [B]
              have hrad : (1 / 4 : ℝ) * (κ_c * s (k + 1)) = κ_c * s (k + 1) / 4 := by ring
              rwa [hrad] at hw
            exact ih hmN w hw'
          have hgs := groundState_ball_step hsys hp_gauss hD_open heig_pos hφ_meas hφ_pos hφ_bdd
            hφ_eigt hc₀ hstep_r (by norm_num : (0 : ℝ) < 1 / 4) (by positivity) hball_z hu_z
            hB_sub_z hlb_next
          calc θ ^ (m + 1) * m_core = θ * (θ ^ m * m_core) := by rw [pow_succ]; ring
            _ ≤ (c₀ * (1 / 4 : ℝ) ^ d * v1) * (θ ^ m * m_core) :=
                mul_le_mul_of_nonneg_right hθ_le_c (by positivity)
            _ ≤ φ u := hgs
    have hB0_lb : ∀ w ∈ B 0, θ ^ N * m_core ≤ φ w := by
      simpa only [Nat.sub_self] using hchain N le_rfl
    have hball_init : Metric.ball x (3 * Real.sqrt d * r_init) ⊆ D := by
      intro w hw
      rw [Metric.mem_ball] at hw
      have h1 : 3 * Real.sqrt d * r_init = (3 / 4 : ℝ) * boundaryDist D x := by
        dsimp only [r_init]; field_simp [hsqrt_pos.ne']
      rw [h1] at hw
      by_contra hnotD
      have h2 := boundaryDist_le_dist_of_notMem (x := x) hnotD
      rw [dist_comm] at hw
      linarith
    have hB0_eq : Metric.ball (x + s₀ • ξ) ((κ_c / 8) * r_init) = B 0 := by
      dsimp only [B, s]; rw [pow_zero, mul_one]
      congr 1; dsimp only [s₀]; ring
    have hB0_sub :
        Metric.ball (x + s₀ • ξ) ((κ_c / 8) * r_init) ⊆ Metric.ball x r_init := by
      intro w hw
      rw [Metric.mem_ball] at hw ⊢
      have hdist_v : dist (x + s₀ • ξ) x = r_init / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs₀_pos.le,
          hξ, mul_one]
      have hκ_r : (κ_c / 8) * r_init ≤ (1 / 64 : ℝ) * r_init :=
        mul_le_mul_of_nonneg_right (by linarith) hrinit_pos.le
      linarith [dist_triangle w (x + s₀ • ξ) x, hdist_v, hκ_r, hrinit_pos]
    have hstep0 := groundState_ball_step hsys hp_gauss hD_open heig_pos hφ_meas hφ_pos hφ_bdd
      hφ_eigt hc₀ hrinit_pos (by positivity : 0 < κ_c / 8) (by positivity) hball_init
      (Metric.mem_ball_self hrinit_pos) hB0_sub (fun w hw ↦ hB0_lb w (hB0_eq ▸ hw))
    have hθN_ge : (4 * Real.sqrt d * ε) ^ (-γ) * boundaryDist D x ^ γ ≤ θ ^ N := by
      have hlog_ge : Real.log ((2 * s₀ / ε) ^ γ) ≤ (N : ℝ) * Real.log θ := by
        rw [Real.log_rpow (by positivity),
          show 2 * s₀ / ε = ratio⁻¹ by dsimp only [ratio]; rw [inv_div], Real.log_inv]
        have h1 : (N : ℝ) * Real.log θ ≥ (Real.log ratio / Real.log lam) * Real.log θ :=
          mul_le_mul_of_nonpos_right hN_le hlogθ_neg.le
        have h2 : γ * -Real.log ratio = (Real.log ratio / Real.log lam) * Real.log θ := by
          dsimp only [γ]; ring
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log (Real.rpow_pos_of_pos (by positivity) γ), mul_comm (N : ℝ) (Real.log θ),
        ← Real.rpow_def_of_pos hθ_pos, Real.rpow_natCast] at hexp
      have hsimp :
          (2 * s₀ / ε) ^ γ = (4 * Real.sqrt d * ε) ^ (-γ) * boundaryDist D x ^ γ := by
        have hfrac : 2 * s₀ / ε = boundaryDist D x * (4 * Real.sqrt d * ε)⁻¹ := by
          rw [hs₀_eq]; field_simp [hsqrt_pos.ne', hε0.ne']; ring
        rw [hfrac, Real.mul_rpow hδ_pos.le (by positivity), Real.inv_rpow (by positivity),
          Real.rpow_neg (by positivity), mul_comm]
      rwa [hsimp] at hexp
    calc C_φ * boundaryDist D x ^ γ
        ≤ C₂ * boundaryDist D x ^ γ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hδ_pos.le _)
      _ = θ₀ * (((4 * Real.sqrt d * ε) ^ (-γ) * boundaryDist D x ^ γ) * m_core) := by
          dsimp only [C₂]; ring
      _ ≤ θ₀ * (θ ^ N * m_core) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθN_ge hm_pos.le) hθ₀_pos.le
      _ ≤ φ x := hstep0

/-- Euclidean Nash inequality for `gaussEnergy` on any bounded measurable domain $D$:
$(\int_D g^2)^{1 + 2/d} \le C_E\,\mathcal{E}_{\mathrm{Gauss}}(g)\,(\int_D |g|)^{4/d}$
for every bounded measurable function $g$ vanishing outside $D$ with finite Gaussian energy. -/
theorem euclidean_nash_of_gaussEnergy (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_bdd : Bornology.IsBounded D) :
    ∃ C_E > 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable g →
      (∃ M ≥ 0, ∀ x, |g x| ≤ M) → (∀ x, x ∉ D → g x = 0) →
      gaussEnergy g ≠ ⊤ →
      (∫ x in D, g x ^ 2) ^ (1 + 2 / (d : ℝ)) ≤
        C_E * (gaussEnergy g).toReal * (∫ x in D, |g x|) ^ (4 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let c_pi : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hcpi_pos : 0 < c_pi := by dsimp only [c_pi]; positivity
  let C_E : ℝ := (2 + c_pi) ^ (1 + 2 / (d : ℝ))
  have hCE_pos : 0 < C_E := by dsimp only [C_E]; positivity
  refine ⟨C_E, hCE_pos, ?_⟩
  intro g hg_meas ⟨M, _, hg_bd⟩ hg_zero hE_ne
  let I2 : ℝ := ∫ x in D, g x ^ 2
  let I1 : ℝ := ∫ x in D, |g x|
  let E : ℝ := (gaussEnergy g).toReal
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ ↦ abs_nonneg _
  have hE_nn : 0 ≤ E := ENNReal.toReal_nonneg
  have hI2_eq : ∫ x, g x ^ 2 = I2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hg_zero x hx]).symm
  have hI1_eq : ∫ x, |g x| = I1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hg_zero x hx]).symm
  have hfin : volume (closure D) < ⊤ := hD_bdd.isCompact_closure.measure_lt_top
  have hg_abs_int : Integrable (fun x ↦ |g x|) volume := by
    have hsupp : IntegrableOn (fun x ↦ |g x|) (closure D) volume :=
      (integrableOn_const (hs := hfin.ne) (C := M)).mono'
        (continuous_abs.measurable.comp hg_meas).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hg_bd x)
    rw [← integrable_indicator_iff isClosed_closure.measurableSet] at hsupp
    refine hsupp.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ closure D
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, hg_zero x fun hD ↦ hx (subset_closure hD)]
  have hg_memLp : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr ?_
    refine (hg_abs_int.mul_const M).mono' (hg_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (hg_bd x) (abs_nonneg _)
  have hgf := (isConservativeKilledHeatKernelFamily_gaussian hd).isSymmetricSubMarkovDensity_ambient
  have hkey :
      ∀ k : ℤ,
        I2 ≤ (2 : ℝ) ^ k * E + c_pi * ((2 : ℝ) ^ k) ^ (-(d : ℝ) / 2) * I1 ^ 2 := by
    intro k
    let t : ℝ := (2 : ℝ) ^ k
    have ht : 0 < t := zpow_pos two_pos k
    have hstep_le : (gaussEnergyStep t g).toReal ≤ E :=
      ENNReal.toReal_mono hE_ne (gaussEnergyStep_le_gaussEnergy ht g)
    have hquad := gaussEnergyStep_toReal_eq_quad hd ht hg_memLp
    have hdiff : I2 - ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y ≤ t * E := by
      rw [← hI2_eq]
      have heq : (∫ x, g x ^ 2) - ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y =
          t * (gaussEnergyStep t g).toReal := by
        rw [hquad]; field_simp [ht.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hstep_le ht.le
    have hk_ub :
        ∀ x y : EuclideanSpace ℝ (Fin d),
          gaussianWholeSpaceKernel t x y ≤ c_pi * t ^ (-(d : ℝ) / 2) := by
      intro x y
      rw [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
      have hbase : (4 * Real.pi * (t / 2)) ^ (-(d : ℝ) / 2) = c_pi * t ^ (-(d : ℝ) / 2) := by
        dsimp only [c_pi]
        rw [show 4 * Real.pi * (t / 2) = 2 * Real.pi * t by ring,
          Real.mul_rpow (by positivity) ht.le]
      have hexp : Real.exp (-‖x - y‖ ^ 2 / (4 * (t / 2))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      rw [hbase]
      calc c_pi * t ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * (t / 2)))
          ≤ c_pi * t ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = c_pi * t ^ (-(d : ℝ) / 2) := mul_one _
    have hpair_le : (∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y) ≤
        c_pi * t ^ (-(d : ℝ) / 2) * I1 ^ 2 := by
      have hinner_int :
          ∀ x, Integrable (fun y ↦ gaussianWholeSpaceKernel t x y * g x * g y) volume := by
        intro x
        have hm : Measurable (fun y ↦ gaussianWholeSpaceKernel t x y * g x * g y) :=
          ((hgf.measurable.comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
            measurable_const).mul hg_meas
        refine (hg_abs_int.const_mul (c_pi * t ^ (-(d : ℝ) / 2) * |g x|)).mono'
          hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (gaussianWholeSpaceKernel_nonneg t x y)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hk_ub x y) (abs_nonneg _)) (abs_nonneg _)
      have hinner_le : ∀ x, (∫ y, gaussianWholeSpaceKernel t x y * g x * g y) ≤
          (c_pi * t ^ (-(d : ℝ) / 2) * I1) * |g x| := fun x ↦ by
        calc ∫ y, gaussianWholeSpaceKernel t x y * g x * g y
            ≤ ∫ y, (c_pi * t ^ (-(d : ℝ) / 2) * |g x|) * |g y| := by
              refine integral_mono (hinner_int x) (hg_abs_int.const_mul _) fun y ↦ ?_
              calc gaussianWholeSpaceKernel t x y * g x * g y
                  ≤ |gaussianWholeSpaceKernel t x y * g x * g y| := le_abs_self _
                _ = gaussianWholeSpaceKernel t x y * |g x| * |g y| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (gaussianWholeSpaceKernel_nonneg t x y)]
                _ ≤ (c_pi * t ^ (-(d : ℝ) / 2) * |g x|) * |g y| :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (hk_ub x y) (abs_nonneg _)) (abs_nonneg _)
          _ = (c_pi * t ^ (-(d : ℝ) / 2) * |g x|) * I1 := by rw [integral_const_mul, hI1_eq]
          _ = (c_pi * t ^ (-(d : ℝ) / 2) * I1) * |g x| := by ring
      have houter_int :
          Integrable (fun x ↦ ∫ y, gaussianWholeSpaceKernel t x y * g x * g y) volume := by
        have hm : Measurable (fun x ↦ ∫ y, gaussianWholeSpaceKernel t x y * g x * g y) :=
          (((hgf.measurable.comp (measurable_const.prodMk measurable_id)).mul
            (hg_meas.comp measurable_fst)).mul
            (hg_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
        refine (hg_abs_int.const_mul (c_pi * t ^ (-(d : ℝ) / 2) * I1)).mono'
          hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        calc ‖∫ y, gaussianWholeSpaceKernel t x y * g x * g y‖
            ≤ ∫ y, ‖gaussianWholeSpaceKernel t x y * g x * g y‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y, (c_pi * t ^ (-(d : ℝ) / 2) * |g x|) * |g y| := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (hg_abs_int.const_mul _) (ae_of_all _ fun y ↦ ?_)
              dsimp only
              rw [Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg (gaussianWholeSpaceKernel_nonneg t x y)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hk_ub x y) (abs_nonneg _)) (abs_nonneg _)
          _ = (c_pi * t ^ (-(d : ℝ) / 2) * I1) * |g x| := by
              rw [integral_const_mul, hI1_eq]; ring
      calc ∫ x, ∫ y, gaussianWholeSpaceKernel t x y * g x * g y
          ≤ ∫ x, (c_pi * t ^ (-(d : ℝ) / 2) * I1) * |g x| :=
            integral_mono houter_int (hg_abs_int.const_mul _) hinner_le
        _ = c_pi * t ^ (-(d : ℝ) / 2) * I1 ^ 2 := by rw [integral_const_mul, hI1_eq]; ring
    linarith
  change I2 ^ (1 + 2 / (d : ℝ)) ≤ C_E * E * I1 ^ (4 / (d : ℝ))
  by_cases hI1_zero : I1 = 0
  · have hI2_zero : I2 = 0 := by
      refine le_antisymm ?_ hI2_nn
      have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * E) atTop (𝓝 0) := by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num)).mul_const E
      refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
      have hk := hkey (-(n : ℤ))
      rw [hI1_zero, zero_pow two_ne_zero, mul_zero, add_zero, zpow_neg, zpow_natCast,
        ← inv_pow, ← one_div] at hk
      exact hk
    rw [hI2_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (mul_nonneg hCE_pos.le hE_nn) (Real.rpow_nonneg hI1_nn _)
  · have hI1_pos : 0 < I1 := lt_of_le_of_ne hI1_nn (Ne.symm hI1_zero)
    by_cases hE_zero : E = 0
    · have hI2_zero : I2 = 0 := by
        refine le_antisymm ?_ hI2_nn
        have hbase_lt1 : (2 : ℝ) ^ (-(d : ℝ) / 2) < 1 := by
          rw [← Real.rpow_zero (2 : ℝ)]
          exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
        have htend : Tendsto (fun n : ℕ ↦ c_pi * ((2 : ℝ) ^ (-(d : ℝ) / 2)) ^ n * I1 ^ 2)
            atTop (𝓝 0) := by
          have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase_lt1
          simpa using (h1.const_mul c_pi).mul_const (I1 ^ 2)
        refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
        have hk := hkey (n : ℤ)
        rw [hE_zero, mul_zero, zero_add, zpow_natCast, ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ), Real.rpow_mul zero_le_two,
          Real.rpow_natCast] at hk
        exact hk
      rw [hI2_zero, Real.zero_rpow (by positivity)]
      exact mul_nonneg (mul_nonneg hCE_pos.le hE_nn) (Real.rpow_nonneg hI1_nn _)
    · have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE_zero)
      let t_opt : ℝ := (I1 ^ 2 / E) ^ ((2 : ℝ) / ((d : ℝ) + 2))
      have htopt_pos : 0 < t_opt := by dsimp only [t_opt]; positivity
      let k : ℤ := Int.ceil (Real.log t_opt / Real.log 2)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hk_ge : Real.log t_opt / Real.log 2 ≤ (k : ℝ) := Int.le_ceil _
      have hk_lt : (k : ℝ) < Real.log t_opt / Real.log 2 + 1 := Int.ceil_lt_add_one _
      have ht_ge : t_opt ≤ (2 : ℝ) ^ k := by
        have h1 : Real.log t_opt ≤ (k : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hk_ge
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log htopt_pos, mul_comm, ← Real.rpow_def_of_pos two_pos,
          Real.rpow_intCast] at h2
        exact h2
      have ht_le : (2 : ℝ) ^ k ≤ 2 * t_opt := by
        have h1 : (k : ℝ) * Real.log 2 < Real.log (2 * t_opt) := by
          rw [Real.log_mul two_ne_zero htopt_pos.ne']
          have hlt' : (k : ℝ) - 1 < Real.log t_opt / Real.log 2 := by linarith
          have := (lt_div_iff₀ hlog2_pos).mp hlt'
          linarith
        have h2 := Real.exp_lt_exp.mpr h1
        rw [Real.exp_log (by positivity), mul_comm, ← Real.rpow_def_of_pos two_pos,
          Real.rpow_intCast] at h2
        exact h2.le
      have htopt_E : t_opt * E =
          E ^ ((d : ℝ) / ((d : ℝ) + 2)) * I1 ^ ((4 : ℝ) / ((d : ℝ) + 2)) := by
        dsimp only [t_opt]
        rw [Real.div_rpow (sq_nonneg I1) hE_pos.le, ← Real.rpow_natCast I1 2,
          ← Real.rpow_mul hI1_pos.le,
          show ((2 : ℕ) : ℝ) * (2 / ((d : ℝ) + 2)) = 4 / ((d : ℝ) + 2) by push_cast; ring,
          mul_comm, mul_div_assoc', ← div_mul_eq_mul_div]
        congr 1
        have hEdiv : E / E ^ (2 / ((d : ℝ) + 2)) =
            E ^ (1 : ℝ) * E ^ (-(2 / ((d : ℝ) + 2))) := by
          rw [Real.rpow_one, Real.rpow_neg hE_pos.le, div_eq_mul_inv]
        rw [hEdiv, ← Real.rpow_add hE_pos]
        congr 1; field_simp [(show (d : ℝ) + 2 ≠ 0 by linarith)]; ring
      have htopt_I1 : t_opt ^ (-(d : ℝ) / 2) * I1 ^ 2 =
          E ^ ((d : ℝ) / ((d : ℝ) + 2)) * I1 ^ ((4 : ℝ) / ((d : ℝ) + 2)) := by
        dsimp only [t_opt]
        rw [← Real.rpow_mul (by positivity),
          show 2 / ((d : ℝ) + 2) * (-(d : ℝ) / 2) = -((d : ℝ) / ((d : ℝ) + 2)) by
            field_simp [(show (d : ℝ) + 2 ≠ 0 by linarith)],
          Real.rpow_neg (by positivity), Real.div_rpow (sq_nonneg I1) hE_pos.le, inv_div,
          div_mul_eq_mul_div, mul_div_assoc]
        congr 1
        rw [← Real.rpow_natCast I1 2, ← Real.rpow_mul hI1_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hI1_pos.le, ← Real.rpow_add hI1_pos]
        congr 1; push_cast; field_simp [(show (d : ℝ) + 2 ≠ 0 by linarith)]; ring
      have hterm2 : ((2 : ℝ) ^ k) ^ (-(d : ℝ) / 2) ≤ t_opt ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos htopt_pos ht_ge (by linarith)
      have hI2_le : I2 ≤ (2 + c_pi) *
          (E ^ ((d : ℝ) / ((d : ℝ) + 2)) * I1 ^ ((4 : ℝ) / ((d : ℝ) + 2))) := by
        calc I2 ≤ (2 : ℝ) ^ k * E + c_pi * ((2 : ℝ) ^ k) ^ (-(d : ℝ) / 2) * I1 ^ 2 := hkey k
          _ ≤ (2 * t_opt) * E + c_pi * t_opt ^ (-(d : ℝ) / 2) * I1 ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_right ht_le hE_pos.le)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm2 hcpi_pos.le)
                  (sq_nonneg I1))
          _ = 2 * (t_opt * E) + c_pi * (t_opt ^ (-(d : ℝ) / 2) * I1 ^ 2) := by ring
          _ = (2 + c_pi) *
                (E ^ ((d : ℝ) / ((d : ℝ) + 2)) * I1 ^ ((4 : ℝ) / ((d : ℝ) + 2))) := by
              rw [htopt_E, htopt_I1]; ring
      have hexp_pos : 0 < 1 + 2 / (d : ℝ) := by positivity
      have hrpow := Real.rpow_le_rpow hI2_nn hI2_le hexp_pos.le
      refine hrpow.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hE_pos.le, ← Real.rpow_mul hI1_pos.le,
        show (d : ℝ) / ((d : ℝ) + 2) * (1 + 2 / (d : ℝ)) = 1 by
          field_simp [hd_pos.ne', (show (d : ℝ) + 2 ≠ 0 by linarith)],
        show 4 / ((d : ℝ) + 2) * (1 + 2 / (d : ℝ)) = 4 / (d : ℝ) by
          field_simp [hd_pos.ne', (show (d : ℝ) + 2 ≠ 0 by linarith)],
        Real.rpow_one, ← mul_assoc]

end GroundStateLower

end ProbabilityTheory

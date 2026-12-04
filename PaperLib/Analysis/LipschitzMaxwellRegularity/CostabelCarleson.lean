module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelHarnack
import PaperLib.Analysis.EllipticBoundaryContinuity.Modulus.BoundaryRegularity
import PaperLib.Analysis.EllipticBoundaryContinuity.Modulus.Comparison

/-!
# Carleson's Estimate, Green–Harmonic Measure Comparability, and Global Doubling

This module establishes the boundary potential theory of `SmoothStarDomain`s with constants
depending **only** on `(rMin, rMax, M)`:

1. **Boundary Hölder decay** (`exists_boundary_holder_decay`): a harmonic function vanishing on
   `∂D ∩ ball Q₀ r` obeys `|u x| ≤ C_hol * B * (‖x - Q₀‖ / r) ^ α_hol`, via the uniform exterior
   cone barrier `exists_isStrongEllipticBarrier_coneBarrier` and Bouligand comparison
   `abs_sub_le_of_isStrongEllipticBarrier`.
2. **Harmonic measure non-degeneracy and Lower Green–HM bound**
   (`exists_harmonicMeasure_compl_ball_le`, `exists_harmonic_le_harmonicMeasure_ball`,
   `exists_harmonicMeasure_ball_corkscrew_ge`, `exists_green_le_harmonicMeasure_ball`):
   `r * G_D(x, A(Q₀, r)) ≤ C_lo * ω_D^x(ball Q₀ r)` outside `closedBall A(Q₀, r) (c_cork * r / 8)`.
3. **Carleson's boundary Harnack/oscillation estimate** (`exists_carleson_estimate`):
   any nonnegative harmonic function vanishing on `∂D ∩ ball Q₀ (2 * κ_D * r)` satisfies
   `u x ≤ C_carl * u (A(Q₀, r))` on `D ∩ ball Q₀ r`.
4. **Upper Green–HM bound & global doubling of harmonic measure**
   (`exists_harmonicMeasure_ball_le_green`, `exists_harmonicMeasure_doubling`,
   `SmoothStarDomain.harmonicMeasureBoundary`,
   `exists_isDoublingMeasureWith_harmonicMeasure_zero`).
-/

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace Laplacian ContDiff

namespace MeasureTheory

public section

noncomputable section

/-! ### Section 1: Boundary Hölder decay, harmonic measure lower bounds, and Lower Green–HM -/

/-- Uniform `(1, 1)`-ellipticity of the identity matrix field on any subset of `ℝ³`. -/
private lemma uniformlyEllipticOn_id_euclid3 (U : Set Euclid3) :
    TauCeti.PDE.UniformlyEllipticOn U
      (fun _ : Euclid3 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 :=
  TauCeti.PDE.uniformlyEllipticOn_const_one_one U

/-- Explicit exterior cone property derived from global Lipschitz continuity of `D.gauge`, with
cosine parameter depending transparently on `(D.rMin, D.rMax, D.M)`. -/
private lemma hasExteriorConeAt_of_gaugeLip (D : SmoothStarDomain) {Q : Euclid3}
    (hQ : Q ∈ frontier D.openSet) :
    let L_e : ℝ := D.rMax * D.gaugeLipConst
    TauCeti.PDE.HasExteriorConeAt D.openSet Q (‖Q‖⁻¹ • Q)
      (L_e / Real.sqrt (1 + L_e ^ 2)) (D.rMin / 2) := by
  intro L_e
  have hQ0 : Q ≠ 0 := D.frontier_subset_compl_zero hQ
  have hQn : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hQle : ‖Q‖ ≤ D.rMax := D.norm_le_rMax_of_mem_frontier hQ
  have hQ1 : D.gauge Q = 1 := by rwa [D.frontier_openSet_eq] at hQ
  set θ₀ : Euclid3 := ‖Q‖⁻¹ • Q
  have hθ₀_norm : ‖θ₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQn.le), inv_mul_cancel₀ hQn.ne']
  have hLe_pos : 0 < L_e := mul_pos D.hrMax_pos D.gaugeLipConst_pos
  have hκ_lt : L_e / Real.sqrt (1 + L_e ^ 2) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    calc L_e = Real.sqrt (L_e ^ 2) := (Real.sqrt_sq hLe_pos.le).symm
      _ < Real.sqrt (1 + L_e ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  rw [TauCeti.PDE.hasExteriorConeAt_def]
  refine ⟨hθ₀_norm, hκ_lt, half_pos D.hrMin_pos, fun x hx ↦ ?_⟩
  set t : ℝ := ⟪x - Q, θ₀⟫_ℝ
  by_contra! hgt
  have ht_pos : 0 < t := lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hgt
  set y : Euclid3 := Q + t • θ₀
  set w : Euclid3 := x - y
  have hy_eq : y = (1 + t / ‖Q‖) • Q := by
    dsimp only [y, θ₀]; rw [add_smul, one_smul, smul_smul, div_eq_mul_inv]
  have hy_gauge : D.gauge y = 1 + t / ‖Q‖ := by
    rw [hy_eq, D.gauge_smul (by positivity), hQ1, mul_one]
  have hx_gauge : D.gauge x ≤ 1 := by
    have hxcl := hx.1
    rwa [D.closure_openSet_eq] at hxcl
  have hdiff_gauge : t / D.rMax ≤ D.gaugeLipConst * ‖w‖ := by
    have h1 : t / D.rMax ≤ t / ‖Q‖ := div_le_div_of_nonneg_left ht_pos.le hQn hQle
    have h2 : D.gauge y - D.gauge x ≤ D.gaugeLipConst * ‖y - x‖ :=
      (le_abs_self _).trans (D.abs_gauge_sub_le x y)
    have h3 : ‖y - x‖ = ‖w‖ := by rw [norm_sub_rev]
    rw [h3] at h2
    linarith
  have ht_le_w : t ≤ L_e * ‖w‖ := by
    have h1 := mul_le_mul_of_nonneg_left hdiff_gauge D.hrMax_pos.le
    rw [mul_div_cancel₀ _ D.hrMax_pos.ne'] at h1
    dsimp only [L_e]; linarith
  have hw_orth : ⟪w, θ₀⟫_ℝ = 0 := by
    have hwy : w = (x - Q) - t • θ₀ := by dsimp only [w, y]; abel
    rw [hwy, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hθ₀_norm]; simp [t]
  have hpyth : ‖x - Q‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
    have h1 : x - Q = t • θ₀ + w := by dsimp only [w, y]; abel
    rw [h1, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, hθ₀_norm, mul_one,
      inner_smul_left, real_inner_comm w θ₀, hw_orth]; simp
  have hsq : (1 + L_e ^ 2) * t ^ 2 ≤ L_e ^ 2 * ‖x - Q‖ ^ 2 := by
    have h1 : t ^ 2 ≤ (L_e * ‖w‖) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le_w 2
    nlinarith
  have hκ_sq : (L_e / Real.sqrt (1 + L_e ^ 2) * ‖x - Q‖) ^ 2 < t ^ 2 :=
    pow_lt_pow_left₀ hgt (mul_nonneg (by positivity) (norm_nonneg _)) two_ne_zero
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)] at hκ_sq
  have hmul := mul_lt_mul_of_pos_left hκ_sq (show (0 : ℝ) < 1 + L_e ^ 2 by positivity)
  have hsimp : (1 + L_e ^ 2) * (L_e ^ 2 / (1 + L_e ^ 2) * ‖x - Q‖ ^ 2) =
      L_e ^ 2 * ‖x - Q‖ ^ 2 := by
    field_simp [show (1 + L_e ^ 2 : ℝ) ≠ 0 by positivity]
  linarith

private noncomputable def corkFactorVal (rMin rMax M : ℝ) : ℝ :=
  1 / (4 * rMax * (Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2))

private lemma corkFactorVal_pos {rMin rMax M : ℝ} (hrMin : 0 < rMin) (hrMax : 0 < rMax) :
    0 < corkFactorVal rMin rMax M := by
  unfold corkFactorVal
  have hs : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

private lemma corkRadiusFactor_eq_val {D : SmoothStarDomain} {rMin rMax M : ℝ}
    (hmin : D.rMin = rMin) (hmax : D.rMax = rMax) (hM : D.M = M) :
    D.corkRadiusFactor = corkFactorVal rMin rMax M := by
  rw [D.corkRadiusFactor_def, D.gaugeLipConst_def, corkFactorVal, hmin, hmax, hM]

/-- **Boundary Hölder decay** at every scale `0 < r ≤ 4 * rMax` with constants depending only on
`(rMin, rMax, M)`. -/
theorem exists_boundary_holder_decay {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) :
    ∃ C_hol > 0, ∃ α_hol ∈ Ioo (0 : ℝ) 1,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → r ≤ 4 * rMax →
      ∀ {u : Euclid3 → ℝ} {B : ℝ}, 0 ≤ B →
        HarmonicOnNhd u (D.openSet ∩ ball Q₀ r) →
        ContinuousOn u (closure (D.openSet ∩ ball Q₀ r)) →
        (∀ z ∈ closure (D.openSet ∩ ball Q₀ r), |u z| ≤ B) →
        (∀ Q ∈ frontier D.openSet ∩ ball Q₀ r, u Q = 0) →
        ∀ x ∈ closure (D.openSet ∩ ball Q₀ r),
          |u x| ≤ C_hol * B * (‖x - Q₀‖ / r) ^ α_hol := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  set L_g : ℝ := Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hLg_pos : 0 < L_g :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos hrMin)
  set L : ℝ := rMax * L_g
  have hL_nn : 0 ≤ L := by positivity
  set κ_c : ℝ := L / Real.sqrt (1 + L ^ 2)
  have hκ_lt : κ_c < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    calc L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL_nn).symm
      _ < Real.sqrt (1 + L ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg L) (by linarith)
  obtain ⟨γ, hγ, K, hK, p, hp, ρ₁, hρ₁, c₀, hc₀, hbar⟩ :=
    TauCeti.PDE.exists_isStrongEllipticBarrier_coneBarrier (n := 3) (by norm_num)
      zero_lt_one le_rfl le_rfl hκ_lt (half_pos hrMin)
  have hρ₁_pos : 0 < ρ₁ := hρ₁.1
  have hK_ge2 : 2 ≤ K := by linarith [Real.one_le_exp hγ.le]
  have hK_pos : 0 < K := by linarith
  have hρ₁_le_4rMax : ρ₁ ≤ 4 * rMax := by linarith [hρ₁.2]
  have hratio_ge1 : 1 ≤ 4 * rMax / ρ₁ := (one_le_div hρ₁_pos).mpr hρ₁_le_4rMax
  set C_hol : ℝ := K * (4 * rMax / ρ₁) ^ p
  have hC_pos : 0 < C_hol := mul_pos hK_pos (Real.rpow_pos_of_pos (by positivity) p)
  refine ⟨C_hol, hC_pos, p, hp,
    fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr hr_hi {u B} hB hu huc huB hu0 x hx ↦ ?_⟩
  set r' : ℝ := min r ρ₁
  have hr'_pos : 0 < r' := lt_min hr hρ₁_pos
  have hr'_le_r : r' ≤ r := min_le_left r ρ₁
  have hr'_le_ρ₁ : r' ≤ ρ₁ := min_le_right r ρ₁
  have hr'_ge : (ρ₁ / (4 * rMax)) * r ≤ r' := by
    refine le_min ?_ ?_
    · exact mul_le_of_le_one_left hr.le ((div_le_one (by positivity)).mpr hρ₁_le_4rMax)
    · calc (ρ₁ / (4 * rMax)) * r ≤ (ρ₁ / (4 * rMax)) * (4 * rMax) :=
            mul_le_mul_of_nonneg_left hr_hi (by positivity)
        _ = ρ₁ := div_mul_cancel₀ _ (by positivity)
  by_cases hx_in : x ∈ ball Q₀ r'
  · have hx_cl' : x ∈ closure (D.openSet ∩ ball Q₀ r') := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hdist_lt : dist x Q₀ < r' := mem_ball.mp hx_in
      set δ := min ε (r' - dist x Q₀)
      have hδ : 0 < δ := lt_min hε (by linarith)
      obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hx δ hδ
      refine ⟨y, ⟨hy.1, ?_⟩, hyx.trans_le (min_le_left _ _)⟩
      rw [mem_ball]
      have h1 : dist y Q₀ ≤ dist y x + dist x Q₀ := dist_triangle y x Q₀
      rw [dist_comm y x] at h1
      have h2 : dist x y < r' - dist x Q₀ := hyx.trans_le (min_le_right _ _)
      linarith
    have hQ₀_not : Q₀ ∉ D.openSet := (D.isOpen_openSet.frontier_eq ▸ hQ₀).2
    have hcone : TauCeti.PDE.HasExteriorConeAt D.openSet Q₀ (‖Q₀‖⁻¹ • Q₀) κ_c (rMin / 2) := by
      have h1 := hasExteriorConeAt_of_gaugeLip D hQ₀
      have hLe_eq : D.rMax * D.gaugeLipConst = L := by
        rw [D.gaugeLipConst_def, hDmin, hDmax, hDM]
      dsimp only at h1
      rwa [hLe_eq, hDmin] at h1
    have hW_big := (hbar (b := (0 : Euclid3 → Euclid3)) hQ₀_not hcone
      (uniformlyEllipticOn_id_euclid3 _) (fun _ _ ↦ by simp)).1
    set η : ℝ := c₀ * ρ₁ ^ (p - 2)
    have hη_pos : 0 < η := mul_pos hc₀ (Real.rpow_pos_of_pos hρ₁.1 _)
    set ν : Euclid3 := ‖Q₀‖⁻¹ • Q₀
    have hν_norm : ‖ν‖ = 1 := hcone.norm_eq_one
    set W : Euclid3 → ℝ := η⁻¹ • TauCeti.PDE.coneBarrier ν γ K p Q₀
    have hsub_r'ρ₁ : D.openSet ∩ ball Q₀ r' ⊆ D.openSet ∩ ball Q₀ ρ₁ :=
      inter_subset_inter_right _ (ball_subset_ball hr'_le_ρ₁)
    have hsub_r'r : D.openSet ∩ ball Q₀ r' ⊆ D.openSet ∩ ball Q₀ r :=
      inter_subset_inter_right _ (ball_subset_ball hr'_le_r)
    have hW : TauCeti.PDE.IsStrongEllipticBarrier (D.openSet ∩ ball Q₀ r')
        (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 Q₀ W :=
      hW_big.mono hsub_r'ρ₁
    have huQ₀ : u Q₀ = 0 := hu0 Q₀ ⟨hQ₀, mem_ball_self hr⟩
    have ha_nn : ∀ y ∈ D.openSet ∩ ball Q₀ r', ∀ ξ : Euclid3,
        0 ≤ (1 : Matrix (Fin 3) (Fin 3) ℝ).toQuadraticForm' ξ := fun _ _ ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ.ofLp i)
    have hu_c2 : ContDiffOn ℝ 2 u (D.openSet ∩ ball Q₀ r') := fun y hy ↦
      (hu y (hsub_r'r hy)).1.contDiffWithinAt
    have hu_lap : ∀ y ∈ D.openSet ∩ ball Q₀ r',
        |TauCeti.PDE.nonDivergenceOp (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))
          0 (fun _ ↦ -(0 : ℝ)) u y| ≤ 0 :=
      fun y hy ↦ by
        rw [show (fun _ : Euclid3 ↦ -(0 : ℝ)) = 0 from by funext _; simp,
          TauCeti.PDE.nonDivergenceOp_one_zero_zero_eq_laplacian,
          (hu y (hsub_r'r hy)).2.self_of_nhds, Pi.zero_apply, abs_zero]
    have hWm : ∀ z ∈ closure (D.openSet ∩ ball Q₀ r') \ ball Q₀ r', η⁻¹ * r' ^ p ≤ W z := by
      intro z hz
      have hzr : r' ≤ ‖z - Q₀‖ := by simpa [mem_ball, dist_eq_norm] using hz.2
      have h1 : r' ^ p ≤ ‖z - Q₀‖ ^ p := Real.rpow_le_rpow hr'_pos.le hzr hp.1.le
      have h2 := TauCeti.PDE.norm_rpow_le_coneBarrier hν_norm hγ hK hp.1 Q₀ z
      simpa [W, Pi.smul_apply, smul_eq_mul] using
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hη_pos.le)
    have hcmp := TauCeti.PDE.abs_sub_le_of_isStrongEllipticBarrier D.isOpen_openSet hQ₀
      ha_nn le_rfl (fun _ _ ↦ ⟨le_rfl, by norm_num⟩)
      (huc.mono (closure_mono hsub_r'r)) hu_c2
      hB (fun z hz ↦ by rw [huQ₀, sub_zero]; exact huB z (closure_mono hsub_r'r hz))
      le_rfl hu_lap hW hr'_pos le_rfl
      (mul_pos (inv_pos.mpr hη_pos) (Real.rpow_pos_of_pos hr'_pos p))
      le_rfl (fun Q hQ ↦ by
        rw [huQ₀, sub_zero, hu0 Q ⟨hQ.1, ball_subset_ball hr'_le_r hQ.2⟩, abs_zero])
      hWm x hx_cl'
    rw [huQ₀, sub_zero, abs_zero, mul_zero, add_zero, add_zero, zero_add] at hcmp
    have hcancel : B / (η⁻¹ * r' ^ p) * W x =
        B / r' ^ p * TauCeti.PDE.coneBarrier ν γ K p Q₀ x := by
      simp only [W, Pi.smul_apply, smul_eq_mul]
      field_simp [hη_pos.ne', (Real.rpow_pos_of_pos hr'_pos p).ne']
    have hcb_le := TauCeti.PDE.coneBarrier_le_mul_norm_rpow ν γ K p Q₀ x
    have hdiv_le : ‖x - Q₀‖ / r' ≤ (4 * rMax / ρ₁) * (‖x - Q₀‖ / r) := by
      rw [div_le_iff₀ hr'_pos]
      calc ‖x - Q₀‖ = (4 * rMax / ρ₁) * (‖x - Q₀‖ / r) * ((ρ₁ / (4 * rMax)) * r) := by
              field_simp [hr.ne', hρ₁.1.ne', hrMax.ne']
        _ ≤ (4 * rMax / ρ₁) * (‖x - Q₀‖ / r) * r' :=
            mul_le_mul_of_nonneg_left hr'_ge (by positivity)
    have hrpow_le : (‖x - Q₀‖ / r') ^ p ≤ (4 * rMax / ρ₁) ^ p * (‖x - Q₀‖ / r) ^ p := by
      calc (‖x - Q₀‖ / r') ^ p
          ≤ ((4 * rMax / ρ₁) * (‖x - Q₀‖ / r)) ^ p :=
            Real.rpow_le_rpow (by positivity) hdiv_le hp.1.le
        _ = (4 * rMax / ρ₁) ^ p * (‖x - Q₀‖ / r) ^ p :=
            Real.mul_rpow (by positivity) (by positivity)
    calc |u x| ≤ B / (η⁻¹ * r' ^ p) * W x := hcmp
      _ = B / r' ^ p * TauCeti.PDE.coneBarrier ν γ K p Q₀ x := hcancel
      _ ≤ B / r' ^ p * (K * ‖x - Q₀‖ ^ p) :=
          mul_le_mul_of_nonneg_left hcb_le (div_nonneg hB (Real.rpow_nonneg hr'_pos.le p))
      _ = K * B * (‖x - Q₀‖ / r') ^ p := by
          rw [Real.div_rpow (norm_nonneg _) hr'_pos.le]; ring
      _ ≤ K * B * ((4 * rMax / ρ₁) ^ p * (‖x - Q₀‖ / r) ^ p) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = C_hol * B * (‖x - Q₀‖ / r) ^ p := by dsimp only [C_hol]; ring
  · have hxr' : r' ≤ ‖x - Q₀‖ := by simpa [mem_ball, dist_eq_norm] using hx_in
    have hprod_ge1 : 1 ≤ (4 * rMax / ρ₁) * (‖x - Q₀‖ / r) := by
      have h1 : (ρ₁ / (4 * rMax)) * r ≤ ‖x - Q₀‖ := hr'_ge.trans hxr'
      have h2 : ρ₁ / (4 * rMax) ≤ ‖x - Q₀‖ / r := (le_div_iff₀ hr).mpr h1
      calc (1 : ℝ) = (4 * rMax / ρ₁) * (ρ₁ / (4 * rMax)) := by
              field_simp [hρ₁.1.ne', hrMax.ne']
        _ ≤ (4 * rMax / ρ₁) * (‖x - Q₀‖ / r) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have hpow_ge1 : 1 ≤ (4 * rMax / ρ₁) ^ p * (‖x - Q₀‖ / r) ^ p := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact (Real.one_rpow p).symm.trans_le (Real.rpow_le_rpow zero_le_one hprod_ge1 hp.1.le)
    have hCpow_ge1 : 1 ≤ C_hol * (‖x - Q₀‖ / r) ^ p := by
      calc (1 : ℝ) ≤ K * 1 := by linarith
        _ ≤ K * ((4 * rMax / ρ₁) ^ p * (‖x - Q₀‖ / r) ^ p) :=
            mul_le_mul_of_nonneg_left hpow_ge1 hK_pos.le
        _ = C_hol * (‖x - Q₀‖ / r) ^ p := by dsimp only [C_hol]; ring
    calc |u x| ≤ B := huB x hx
      _ = 1 * B := (one_mul B).symm
      _ ≤ (C_hol * (‖x - Q₀‖ / r) ^ p) * B := mul_le_mul_of_nonneg_right hCpow_ge1 hB
      _ = C_hol * B * (‖x - Q₀‖ / r) ^ p := by ring

/-- **Boundary decay of harmonic measure** outside `ball Q₀ r` as `x → Q₀`, uniform in
`(rMin, rMax, M)`. -/
theorem exists_harmonicMeasure_compl_ball_le {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) :
    ∃ C_hm > 0, ∃ α_hm ∈ Ioo (0 : ℝ) 1,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → r ≤ 4 * rMax →
      ∀ x ∈ D.openSet ∩ ball Q₀ r,
        (D.harmonicMeasure x (ball Q₀ r)ᶜ).toReal ≤ C_hm * (‖x - Q₀‖ / r) ^ α_hm := by
  obtain ⟨C_hol, hC_hol, α, hα, hdecay⟩ := exists_boundary_holder_decay hrMin hrMinMax
  set C_hm : ℝ := max C_hol 1 * (4 : ℝ) ^ α
  have hC_hm : 0 < C_hm := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (Real.rpow_pos_of_pos (by norm_num) α)
  refine ⟨C_hm, hC_hm, α, hα, fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr hr_hi x hx ↦ ?_⟩
  by_cases hxin : x ∈ ball Q₀ (r / 4)
  · let g : Euclid3 → ℝ := fun z ↦ 1 - radialCutoff Q₀ (r / 4) z
    have hg_cd : ContDiff ℝ ∞ g :=
      contDiff_const.sub (contDiff_radialCutoff Q₀ (r / 4))
    obtain ⟨u, _, hu_h, hu_c, hu_fr, _, _⟩ :=
      PaperLib.Analysis.PDE.exists_harmonic_grad_continuousOn_closure_smoothStarDomain D hg_cd
    have hu_nn : ∀ z ∈ closure D.openSet, 0 ≤ u z :=
      D.harmonic_le_of_le_frontier (fun _ _ ↦ harmonicAt_const 0) continuousOn_const
        hu_h hu_c fun Q hQ ↦ by
          rw [hu_fr hQ]; dsimp only [g]; linarith [radialCutoff_le_one Q₀ (r / 4) Q]
    have hu_le1 : ∀ z ∈ closure D.openSet, u z ≤ 1 :=
      D.harmonic_le_of_le_frontier hu_h hu_c (fun _ _ ↦ harmonicAt_const 1)
        continuousOn_const fun Q hQ ↦ by
          rw [hu_fr hQ]; dsimp only [g]; linarith [radialCutoff_nonneg Q₀ (r / 4) Q]
    have hhm_le_u : (D.harmonicMeasure x (ball Q₀ r)ᶜ).toReal ≤ u x := by
      rw [D.harmonicMeasure_real_apply hx.1 isOpen_ball.measurableSet.compl,
        D.harmonic_eq_integral_poissonKernel hx.1 hu_h hu_c,
        ← integral_indicator isOpen_ball.measurableSet.compl]
      have hint1 : Integrable ((ball Q₀ r)ᶜ.indicator (D.poissonKernel x)) D.surfaceMeasure :=
        (D.integrable_surfaceMeasure_of_continuousOn
          (D.poissonKernel_continuousOn hx.1)).indicator isOpen_ball.measurableSet.compl
      have hint2 : Integrable (fun Q ↦ D.poissonKernel x Q * u Q) D.surfaceMeasure :=
        D.integrable_surfaceMeasure_of_continuousOn
          ((D.poissonKernel_continuousOn hx.1).mul (hu_c.mono frontier_subset_closure))
      refine integral_mono_ae hint1 hint2 ?_
      rw [Filter.EventuallyLE, ae_iff]
      refine measure_mono_null (fun Q hQ ↦ ?_) D.surfaceMeasure_compl_frontier
      intro hQfr
      apply hQ
      have hk_nn : 0 ≤ D.poissonKernel x Q := D.poissonKernel_nonneg hx.1 hQfr
      by_cases hQc : Q ∈ (ball Q₀ r)ᶜ
      · rw [indicator_of_mem hQc, hu_fr hQfr]
        have hQ_out : Q ∉ ball Q₀ (2 * (r / 4)) := fun h ↦
          hQc (ball_subset_ball (by linarith) h)
        have hrc0 : radialCutoff Q₀ (r / 4) Q = 0 :=
          radialCutoff_eq_zero_of_not_mem_ball (by positivity) hQ_out
        dsimp only [g]; rw [hrc0, sub_zero, mul_one]
      · rw [indicator_of_notMem hQc]
        exact mul_nonneg hk_nn (hu_nn Q (frontier_subset_closure hQfr))
    have hsub_cl : closure (D.openSet ∩ ball Q₀ (r / 4)) ⊆ closure D.openSet :=
      closure_mono inter_subset_left
    have hdec := hdecay D hDmin hDmax hDM hQ₀ (by positivity : 0 < r / 4) (by linarith)
      zero_le_one (hu_h.mono inter_subset_left) (hu_c.mono hsub_cl)
      (fun z hz ↦ abs_le.mpr ⟨by linarith [hu_nn z (hsub_cl hz)], hu_le1 z (hsub_cl hz)⟩)
      (fun Q hQ ↦ by
        rw [hu_fr hQ.1]
        have hrc1 : radialCutoff Q₀ (r / 4) Q = 1 :=
          radialCutoff_eq_one_of_mem_closedBall (by positivity) (ball_subset_closedBall hQ.2)
        dsimp only [g]; rw [hrc1, sub_self])
      x (subset_closure ⟨hx.1, hxin⟩)
    have hpow : (‖x - Q₀‖ / (r / 4)) ^ α = (4 : ℝ) ^ α * (‖x - Q₀‖ / r) ^ α := by
      rw [show ‖x - Q₀‖ / (r / 4) = 4 * (‖x - Q₀‖ / r) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    calc (D.harmonicMeasure x (ball Q₀ r)ᶜ).toReal ≤ u x := hhm_le_u
      _ ≤ |u x| := le_abs_self _
      _ ≤ C_hol * 1 * (‖x - Q₀‖ / (r / 4)) ^ α := hdec
      _ = C_hol * (4 : ℝ) ^ α * (‖x - Q₀‖ / r) ^ α := by rw [hpow]; ring
      _ ≤ C_hm * (‖x - Q₀‖ / r) ^ α := by
          dsimp only [C_hm]
          gcongr
          exact le_max_left _ _
  · have hxr : r / 4 ≤ ‖x - Q₀‖ := by simpa [mem_ball, dist_eq_norm] using hxin
    have h1 : (1 : ℝ) ≤ 4 * (‖x - Q₀‖ / r) := by
      have : r / 4 / r ≤ ‖x - Q₀‖ / r := div_le_div_of_nonneg_right hxr hr.le
      have hq : r / 4 / r = 1 / 4 := by field_simp [hr.ne']
      linarith
    have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ α * (‖x - Q₀‖ / r) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact (Real.one_rpow α).symm.trans_le (Real.rpow_le_rpow zero_le_one h1 hα.1.le)
    have hprob : (D.harmonicMeasure x (ball Q₀ r)ᶜ).toReal ≤ 1 := by
      have hle : D.harmonicMeasure x (ball Q₀ r)ᶜ ≤ 1 :=
        (measure_mono (subset_univ _)).trans_eq (D.harmonicMeasure_univ hx.1)
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    calc (D.harmonicMeasure x (ball Q₀ r)ᶜ).toReal ≤ 1 := hprob
      _ ≤ 1 * ((4 : ℝ) ^ α * (‖x - Q₀‖ / r) ^ α) := by linarith
      _ ≤ max C_hol 1 * ((4 : ℝ) ^ α * (‖x - Q₀‖ / r) ^ α) := by
          gcongr; exact le_max_right _ _
      _ = C_hm * (‖x - Q₀‖ / r) ^ α := by dsimp only [C_hm]; ring

/-- **Lower harmonic minorant of `ω_D^·(ball Q₀ r)`** with uniform positive value at the corkscrew
point `D.corkscrew Q₀ r`. This shared harmonic function `v` drives both the Lower Green–HM bound
and the global doubling lower bound for `ω_D^0`. -/
theorem exists_harmonic_le_harmonicMeasure_ball {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) :
    ∃ c_hm > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → r ≤ 2 * rMax →
      ∃ v : Euclid3 → ℝ,
        HarmonicOnNhd v D.openSet ∧
        ContinuousOn v (closure D.openSet) ∧
        (∀ z ∈ closure D.openSet, 0 ≤ v z ∧ v z ≤ 1) ∧
        (∀ x ∈ D.openSet, v x ≤ (D.harmonicMeasure x (ball Q₀ r)).toReal) ∧
        c_hm ≤ v (D.corkscrew Q₀ r) := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_hol, hC_hol, α, hα, hdecay⟩ := exists_boundary_holder_decay hrMin hrMinMax
  set c_cork : ℝ := corkFactorVal rMin rMax M
  have hc_pos : 0 < c_cork := corkFactorVal_pos hrMin hrMax
  set s_frac : ℝ := min (1 / 2) ((1 / (2 * C_hol)) ^ (1 / α))
  have hs_pos : 0 < s_frac :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hs_le_half : s_frac ≤ 1 / 2 := min_le_left _ _
  have hs_decay : C_hol * s_frac ^ α ≤ 1 / 2 := by
    have h1 : s_frac ≤ (1 / (2 * C_hol)) ^ (1 / α) := min_le_right _ _
    have h2 : s_frac ^ α ≤ ((1 / (2 * C_hol)) ^ (1 / α)) ^ α :=
      Real.rpow_le_rpow hs_pos.le h1 hα.1.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.1.ne', Real.rpow_one] at h2
    calc C_hol * s_frac ^ α ≤ C_hol * (1 / (2 * C_hol)) :=
          mul_le_mul_of_nonneg_left h2 hC_hol.le
      _ = 1 / 2 := by field_simp [hC_hol.ne']
  set N_sc : ℕ := Nat.floor (2 / (c_cork * s_frac)) + 1
  set c_hm : ℝ := (2 * (27 : ℝ) ^ N_sc)⁻¹
  have hc_hm_pos : 0 < c_hm := by positivity
  refine ⟨c_hm, hc_hm_pos, fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr hr_hi ↦ ?_⟩
  have hc_eq : D.corkRadiusFactor = c_cork := corkRadiusFactor_eq_val hDmin hDmax hDM
  obtain ⟨v, _, hv_h, hv_c, hv_fr, _, _⟩ :=
    PaperLib.Analysis.PDE.exists_harmonic_grad_continuousOn_closure_smoothStarDomain D
      (contDiff_radialCutoff Q₀ (r / 4))
  have hv_nn : ∀ z ∈ closure D.openSet, 0 ≤ v z :=
    D.harmonic_le_of_le_frontier (fun _ _ ↦ harmonicAt_const 0) continuousOn_const
      hv_h hv_c fun Q hQ ↦ by rw [hv_fr hQ]; exact radialCutoff_nonneg Q₀ (r / 4) Q
  have hv_le1 : ∀ z ∈ closure D.openSet, v z ≤ 1 :=
    D.harmonic_le_of_le_frontier hv_h hv_c (fun _ _ ↦ harmonicAt_const 1) continuousOn_const
      fun Q hQ ↦ by rw [hv_fr hQ]; exact radialCutoff_le_one Q₀ (r / 4) Q
  have hv_le_hm : ∀ x ∈ D.openSet, v x ≤ (D.harmonicMeasure x (ball Q₀ r)).toReal := fun x hx ↦ by
    rw [D.harmonic_eq_integral_poissonKernel hx hv_h hv_c,
      D.harmonicMeasure_real_apply hx isOpen_ball.measurableSet,
      ← integral_indicator isOpen_ball.measurableSet]
    have hint1 : Integrable (fun Q ↦ D.poissonKernel x Q * v Q) D.surfaceMeasure :=
      D.integrable_surfaceMeasure_of_continuousOn
        ((D.poissonKernel_continuousOn hx).mul (hv_c.mono frontier_subset_closure))
    have hint2 : Integrable ((ball Q₀ r).indicator (D.poissonKernel x)) D.surfaceMeasure :=
      (D.integrable_surfaceMeasure_of_continuousOn
        (D.poissonKernel_continuousOn hx)).indicator isOpen_ball.measurableSet
    refine integral_mono_ae hint1 hint2 ?_
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun Q hQ ↦ ?_) D.surfaceMeasure_compl_frontier
    intro hQfr
    apply hQ
    have hk_nn : 0 ≤ D.poissonKernel x Q := D.poissonKernel_nonneg hx hQfr
    by_cases hQb : Q ∈ ball Q₀ r
    · rw [indicator_of_mem hQb]
      exact mul_le_of_le_one_right hk_nn (hv_le1 Q (frontier_subset_closure hQfr))
    · rw [indicator_of_notMem hQb, hv_fr hQfr]
      have hQout : Q ∉ ball Q₀ (2 * (r / 4)) := fun h ↦ hQb (ball_subset_ball (by linarith) h)
      rw [radialCutoff_eq_zero_of_not_mem_ball (by positivity) hQout, mul_zero]
  set A_s : Euclid3 := D.corkscrew Q₀ (s_frac * r)
  have hAs_mem : A_s ∈ D.openSet :=
    D.corkscrew_mem_openSet hQ₀ (mul_pos hs_pos hr) (by nlinarith)
  have hAs_dist : ‖A_s - Q₀‖ ≤ s_frac * r / 4 := by
    simpa [A_s] using D.dist_corkscrew_le hQ₀ (mul_pos hs_pos hr).le
  have hAs_ball : A_s ∈ ball Q₀ (r / 4) := by
    rw [mem_ball, dist_eq_norm]; nlinarith
  have h1_h : HarmonicOnNhd (fun _ : Euclid3 ↦ (1 : ℝ)) D.openSet :=
    fun _ _ ↦ harmonicAt_const (1 : ℝ)
  have h1mv_dec := hdecay D hDmin hDmax hDM hQ₀ (by positivity : 0 < r / 4) (by linarith)
    zero_le_one ((h1_h.sub hv_h).mono inter_subset_left)
    ((continuousOn_const.sub hv_c).mono (closure_mono inter_subset_left))
    (fun z hz ↦ by
      have hzD := closure_mono inter_subset_left hz
      change |(1 : ℝ) - v z| ≤ 1
      exact abs_le.mpr ⟨by linarith [hv_le1 z hzD], by linarith [hv_nn z hzD]⟩)
    (fun Q hQ ↦ by
      change (1 : ℝ) - v Q = 0
      rw [hv_fr hQ.1,
        radialCutoff_eq_one_of_mem_closedBall (by positivity) (ball_subset_closedBall hQ.2),
        sub_self])
    A_s (subset_closure ⟨hAs_mem, hAs_ball⟩)
  have hAs_v_ge : 1 / 2 ≤ v A_s := by
    have hdiv_le : ‖A_s - Q₀‖ / (r / 4) ≤ s_frac := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : 1 - v A_s ≤ C_hol * s_frac ^ α := by
      calc 1 - v A_s ≤ |1 - v A_s| := le_abs_self _
        _ ≤ C_hol * 1 * (‖A_s - Q₀‖ / (r / 4)) ^ α := h1mv_dec
        _ ≤ C_hol * s_frac ^ α := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hdiv_le hα.1.le) hC_hol.le
    linarith
  have hsc := (D.harnack_corkscrew_scales hQ₀ (mul_pos hs_pos hr)
    (by nlinarith) (hDmax.symm ▸ hr_hi) inter_subset_left hv_h
    (fun z hz ↦ hv_nn z (subset_closure hz))).1
  have hN_eq : Nat.floor (2 * r / (D.corkRadiusFactor * (s_frac * r))) + 1 = N_sc := by
    rw [hc_eq, show 2 * r / (c_cork * (s_frac * r)) = 2 / (c_cork * s_frac) by
      field_simp [hr.ne', hc_pos.ne', hs_pos.ne']]
  rw [hN_eq] at hsc
  have hvA_ge : c_hm ≤ v (D.corkscrew Q₀ r) := by
    dsimp only [c_hm]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  exact ⟨v, hv_h, hv_c, fun z hz ↦ ⟨hv_nn z hz, hv_le1 z hz⟩, hv_le_hm, hvA_ge⟩

/-- Uniform positive lower bound on `ω_D^{A(Q₀, r)}(ball Q₀ r)`. -/
theorem exists_harmonicMeasure_ball_corkscrew_ge {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) :
    ∃ c_hm > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → r ≤ 2 * rMax →
        c_hm ≤ (D.harmonicMeasure (D.corkscrew Q₀ r) (ball Q₀ r)).toReal := by
  obtain ⟨c_hm, hc_hm, hmain⟩ := exists_harmonic_le_harmonicMeasure_ball hrMin hrMinMax
  refine ⟨c_hm, hc_hm, fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr hr_hi ↦ ?_⟩
  obtain ⟨v, _, _, _, hv_le, hv_ge⟩ := hmain D hDmin hDmax hDM hQ₀ hr hr_hi
  exact hv_ge.trans (hv_le _ (D.corkscrew_mem_openSet hQ₀ hr (hDmax.symm ▸ hr_hi)))

/-- **Lower Green–Harmonic Measure comparability**: for all `0 < r ≤ 2 * rMax` and all
`x ∈ D.openSet \ closedBall (D.corkscrew Q₀ r) (D.corkRadiusFactor * r / 8)`,
`r * G_D(x, A(Q₀, r)) ≤ C_lo * ω_D^x(ball Q₀ r)`. -/
theorem exists_green_le_harmonicMeasure_ball {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) :
    ∃ C_lo > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → r ≤ 2 * rMax →
      ∀ x ∈ D.openSet \ closedBall (D.corkscrew Q₀ r) (D.corkRadiusFactor * r / 8),
        r * D.green x (D.corkscrew Q₀ r) ≤ C_lo * (D.harmonicMeasure x (ball Q₀ r)).toReal := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨c_hm, hc_hm, hv_ex⟩ := exists_harmonic_le_harmonicMeasure_ball hrMin hrMinMax
  set c_cork : ℝ := corkFactorVal rMin rMax M
  have hc_pos : 0 < c_cork := corkFactorVal_pos hrMin hrMax
  set C_lo : ℝ := 54 / (Real.pi * c_cork * c_hm)
  have hClo_pos : 0 < C_lo := by positivity [Real.pi_pos]
  refine ⟨C_lo, hClo_pos, fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr hr_hi x hx ↦ ?_⟩
  have hc_eq : D.corkRadiusFactor = c_cork := corkRadiusFactor_eq_val hDmin hDmax hDM
  obtain ⟨v, hv_h, hv_c, hv_bnd, hv_le_hm, hv_ge⟩ := hv_ex D hDmin hDmax hDM hQ₀ hr hr_hi
  set A : Euclid3 := D.corkscrew Q₀ r
  have hA_mem : A ∈ D.openSet := D.corkscrew_mem_openSet hQ₀ hr (hDmax.symm ▸ hr_hi)
  set ρ : ℝ := D.corkRadiusFactor * r / 8
  have hρ_pos : 0 < ρ := by positivity [D.corkRadiusFactor_pos]
  have hball_A : ball A (D.corkRadiusFactor * r) ⊆ D.openSet :=
    (D.ball_corkscrew_subset hQ₀ hr (hDmax.symm ▸ hr_hi)).trans inter_subset_left
  have hv_sph : ∀ z ∈ sphere A ρ, c_hm / 27 ≤ v z := fun z hz ↦ by
    have hhar := D.harnack_corkscrew_ball hr hball_A hv_h
      (fun w hw ↦ (hv_bnd w (subset_closure hw)).1)
      (mem_closedBall_self hρ_pos.le) (sphere_subset_closedBall hz)
    linarith
  set U : Set Euclid3 := D.openSet \ closedBall A ρ
  have hU_open : IsOpen U := D.isOpen_openSet.sdiff isClosed_closedBall
  have hU_bdd : Bornology.IsBounded U := D.isBounded_openSet.subset sdiff_subset
  have hcl_U : closure U ⊆ closure D.openSet \ ball A ρ := by
    refine subset_sdiff.mpr ⟨closure_mono sdiff_subset, ?_⟩
    rw [Set.disjoint_left]
    intro z hzU hzB
    have hdisj : Disjoint U (ball A ρ) :=
      Set.disjoint_left.mpr fun w hwU hwB ↦ hwU.2 (ball_subset_closedBall hwB)
    exact (hdisj.closure_left isOpen_ball).le_bot ⟨hzU, hzB⟩
  have hcl_ne : closure U ⊆ closure D.openSet \ {A} :=
    hcl_U.trans (sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_ball_self hρ_pos)))
  have hfr_U : frontier U ⊆ frontier D.openSet ∪ sphere A ρ := by
    intro z hz
    have hznot : z ∉ U := (hU_open.frontier_eq ▸ hz).2
    by_cases hzD : z ∈ D.openSet
    · right
      have hzin : z ∈ closedBall A ρ := by_contra fun h ↦ hznot ⟨hzD, h⟩
      have hzout : z ∉ ball A ρ := (hcl_U hz.1).2
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hzin) (not_lt.mp (by simpa using hzout)))
    · exact Or.inl (D.isOpen_openSet.frontier_eq.symm ▸ ⟨(hcl_U hz.1).1, hzD⟩)
  have hU_sub : U ⊆ D.openSet \ {A} :=
    sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_closedBall_self hρ_pos.le))
  set K_fac : ℝ := C_lo / r
  have hK_pos : 0 < K_fac := div_pos hClo_pos hr
  have hcmp : ∀ z ∈ closure U, D.green A z ≤ (K_fac • v) z :=
    ((D.green_harmonicOnNhd hA_mem).mono hU_sub).subharmonicOn.le_of_le_frontier
      hU_open hU_bdd ((D.green_continuousOn hA_mem).mono hcl_ne)
      ((hv_h.mono sdiff_subset).const_smul (c := K_fac))
      ((hv_c.mono (closure_mono sdiff_subset)).const_smul K_fac)
      (fun Q hQ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        rcases hfr_U hQ with hQfr | hQsph
        · rw [D.green_eq_zero_frontier hA_mem hQfr]
          exact mul_nonneg hK_pos.le (hv_bnd Q (frontier_subset_closure hQfr)).1
        · have hdist : ‖Q - A‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hQsph
          have hle_N := D.green_le_newtonianKernel hA_mem (hcl_U hQ.1).1
          rw [TauCeti.newtonianKernel_three, hdist] at hle_N
          have hKv : (4 * Real.pi * ρ)⁻¹ ≤ K_fac * v Q := by
            have hinv : (4 * Real.pi * ρ)⁻¹ = K_fac * (c_hm / 27) := by
              dsimp only [K_fac, C_lo, ρ]; rw [hc_eq]
              field_simp [Real.pi_ne_zero, hc_pos.ne', hc_hm.ne', hr.ne']; ring
            rw [hinv]
            exact mul_le_mul_of_nonneg_left (hv_sph Q hQsph) hK_pos.le
          exact hle_N.trans hKv)
  have hxA : x ≠ A := fun h ↦ hx.2 (h ▸ mem_closedBall_self hρ_pos.le)
  have hsymm : D.green x A = D.green A x := D.green_symm hx.1 hA_mem hxA
  have hx_cmp : D.green A x ≤ K_fac * v x := by
    simpa [Pi.smul_apply, smul_eq_mul] using hcmp x (subset_closure hx)
  calc r * D.green x A = r * D.green A x := by rw [hsymm]
    _ ≤ r * (K_fac * v x) := mul_le_mul_of_nonneg_left hx_cmp hr.le
    _ = C_lo * v x := by dsimp only [K_fac]; field_simp [hr.ne']
    _ ≤ C_lo * (D.harmonicMeasure x (ball Q₀ r)).toReal :=
        mul_le_mul_of_nonneg_left (hv_le_hm x hx.1) hClo_pos.le

/-! ### Section 2: Carleson's estimate -/

/-- **Carleson's estimate**: there exists `C_carl > 0` depending only on `(rMin, rMax, M)` such that
any nonnegative harmonic function `u` on `D ∩ ball Q₀ (2 * κ_D * r)` continuous on its closure and
vanishing on `∂D ∩ ball Q₀ (2 * κ_D * r)` satisfies `u x ≤ C_carl * u (D.corkscrew Q₀ r)` for all
`x ∈ D ∩ ball Q₀ r`. -/
theorem exists_carleson_estimate {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_carl > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → 2 * D.harnackScaleFactor * r ≤ rMin / 2 →
      ∀ {u : Euclid3 → ℝ},
        HarmonicOnNhd u (D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * r)) →
        ContinuousOn u (closure (D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * r))) →
        (∀ z ∈ D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * r), 0 ≤ u z) →
        (∀ Q ∈ frontier D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * r), u Q = 0) →
        ∀ x ∈ D.openSet ∩ ball Q₀ r,
          u x ≤ C_carl * u (D.corkscrew Q₀ r) := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_H, hC_H, α_H, hα_H, hharn⟩ := exists_local_harnack_chain hrMin hrMinMax hM
  obtain ⟨C_hol, hC_hol, α_hol, hα_hol, hdecay⟩ :=
    exists_boundary_holder_decay hrMin hrMinMax
  set c_cork : ℝ := corkFactorVal rMin rMax M
  have hc_pos : 0 < c_cork := corkFactorVal_pos hrMin hrMax
  set C_sc : ℝ := (27 : ℝ) ^ (Nat.floor (4 / c_cork) + 1)
  have hCsc_pos : 0 < C_sc := by positivity
  set q : ℝ := (2 : ℝ) ^ (-(1 / α_H))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt1 : q < 1 := by
    have h1 : -(1 / α_H) < 0 := neg_lt_zero.mpr (div_pos one_pos hα_H)
    simpa [q] using Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h1
  set lam_hol : ℝ := max 2 ((4 * C_hol) ^ (1 / α_hol))
  have hlam_ge2 : 2 ≤ lam_hol := le_max_left _ _
  have hlam_pos : 0 < lam_hol := by linarith
  have hlam_decay : C_hol * (1 / lam_hol) ^ α_hol ≤ 1 / 4 := by
    have h1 : (4 * C_hol) ^ (1 / α_hol) ≤ lam_hol := le_max_right _ _
    have h2 : 4 * C_hol ≤ lam_hol ^ α_hol := by
      have := Real.rpow_le_rpow (by positivity) h1 hα_hol.1.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_hol.1.ne', Real.rpow_one] at this
    rw [Real.div_rpow zero_le_one hlam_pos.le, Real.one_rpow]
    calc C_hol * (1 / lam_hol ^ α_hol) ≤ C_hol * (1 / (4 * C_hol)) := by
          gcongr
      _ = 1 / 4 := by field_simp [hC_hol.ne']
  set S_coeff : ℝ := 4 * (1 + lam_hol) * rMax / (1 - q)
  have hS_pos : 0 < S_coeff := div_pos (by positivity) (by linarith)
  set K₀ : ℝ := C_H * C_sc * S_coeff ^ α_H
  have hK₀_pos : 0 < K₀ := mul_pos (mul_pos hC_H hCsc_pos) (Real.rpow_pos_of_pos hS_pos α_H)
  have hK₀_geom : (1 + lam_hol) * 2 * rMax * (C_H * C_sc / K₀) ^ (1 / α_H) / (1 - q) = 1 / 2 := by
    have hdiv : C_H * C_sc / K₀ = (S_coeff ^ α_H)⁻¹ := by
      dsimp only [K₀]; field_simp [hC_H.ne', hCsc_pos.ne', (Real.rpow_pos_of_pos hS_pos α_H).ne']
    rw [hdiv, Real.inv_rpow (Real.rpow_nonneg hS_pos.le α_H),
      ← Real.rpow_mul hS_pos.le, mul_one_div_cancel hα_H.ne', Real.rpow_one]
    dsimp only [S_coeff]
    field_simp [hS_pos.ne', show (1 - q) ≠ 0 by linarith, hrMax.ne',
      show (1 + lam_hol) ≠ 0 by linarith]
    ring
  refine ⟨K₀, hK₀_pos, fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr h2κr {u} hu huc hnn hu0 x hx ↦ ?_⟩
  have hκ4 : 4 ≤ D.harnackScaleFactor := D.harnackScaleFactor_ge_four
  have hc_eq : D.corkRadiusFactor = c_cork := corkRadiusFactor_eq_val hDmin hDmax hDM
  have hr_le_rMin16 : r ≤ rMin / 16 := by
    have h1 : 8 * r ≤ 2 * D.harnackScaleFactor * r := by nlinarith
    linarith
  have h2r_le_2rMax : 2 * r ≤ 2 * D.rMax := by linarith [D.hrMin_le_rMax]
  have hA_mem : D.corkscrew Q₀ r ∈ D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * r) := by
    refine ⟨D.corkscrew_mem_openSet hQ₀ hr (by linarith only [h2r_le_2rMax, hr]), ?_⟩
    rw [mem_ball, dist_eq_norm]
    have hd := D.dist_corkscrew_le hQ₀ hr.le
    nlinarith only [hd, hκ4, hr]
  set M₀ : ℝ := u (D.corkscrew Q₀ r)
  have hM₀_nn : 0 ≤ M₀ := hnn _ hA_mem
  rcases eq_or_lt_of_le hM₀_nn with hM₀_zero | hM₀_pos
  · have hsub_κ : D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r) ⊆
        D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * r) :=
      inter_subset_inter_right _ (ball_subset_ball (by nlinarith only [hκ4, hr]))
    have h1 := hharn D hDmin hDmax hDM hQ₀ hr (by nlinarith only [h2κr, hκ4, hr])
      (hu.mono hsub_κ) (fun z hz ↦ hnn z (hsub_κ hz)) x hx
    change u x ≤ C_H * (r / (1 - D.gauge x)) ^ α_H * M₀ at h1
    rw [← hM₀_zero, mul_zero] at h1
    rw [← hM₀_zero, mul_zero]
    exact h1
  · by_contra! hgt
    have hsc : u (D.corkscrew Q₀ (2 * r)) ≤ C_sc * M₀ := by
      have hsub : D.openSet ∩ ball Q₀ (2 * r / 2) ⊆
          D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * r) :=
        inter_subset_inter_right _ (ball_subset_ball (by nlinarith only [hκ4, hr]))
      have h1 := (D.harnack_corkscrew_scales hQ₀ hr (by linarith only [hr])
        h2r_le_2rMax hsub hu hnn).2
      have hfl : Nat.floor (2 * (2 * r) / (D.corkRadiusFactor * r)) + 1 =
          Nat.floor (4 / c_cork) + 1 := by
        rw [hc_eq, show 2 * (2 * r) / (c_cork * r) = 4 / c_cork by
          field_simp [hr.ne', hc_pos.ne']; ring]
      rwa [hfl] at h1
    set δ₀ : ℝ := 2 * rMax * r * (C_H * C_sc / K₀) ^ (1 / α_H)
    have hδ₀_pos : 0 < δ₀ := by positivity
    set ρ₀ : ℝ := lam_hol * δ₀
    have hsum_half : (δ₀ + ρ₀) / (1 - q) = r / 2 := by
      have h1 : δ₀ + ρ₀ = (1 + lam_hol) * 2 * rMax * (C_H * C_sc / K₀) ^ (1 / α_H) * r := by
        dsimp only [ρ₀, δ₀]; ring
      rw [h1, mul_div_right_comm, hK₀_geom]; ring
    have hind : ∀ n : ℕ, ∃ y ∈ D.openSet ∩ ball Q₀ (2 * r),
        ‖y - Q₀‖ < r + (1 - q ^ n) / (1 - q) * (δ₀ + ρ₀) ∧
        (2 : ℝ) ^ n * K₀ * M₀ ≤ u y := by
      intro n
      induction n with
      | zero =>
        refine ⟨x, ⟨hx.1, ball_subset_ball (by linarith only [hr]) hx.2⟩, ?_,
          by simpa using hgt.le⟩
        have h1 : ‖x - Q₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx.2
        simpa using h1
      | succ n ih =>
        obtain ⟨xn, hxn_mem, hxn_dist, hxn_u⟩ := ih
        have h2κ_eq : D.harnackScaleFactor * (2 * r) = 2 * D.harnackScaleFactor * r := by ring
        have hxn_harn := hharn D hDmin hDmax hDM hQ₀ (by positivity : 0 < 2 * r)
          (by linarith only [h2κ_eq, h2κr]) (h2κ_eq.symm ▸ hu) (h2κ_eq.symm ▸ hnn) xn hxn_mem
        have h1mg_pos : 0 < 1 - D.gauge xn := by
          linarith only [D.mem_openSet_iff.mp hxn_mem.1]
        have hpow_ge : (2 : ℝ) ^ n * (K₀ / (C_H * C_sc)) ≤
            (2 * r / (1 - D.gauge xn)) ^ α_H := by
          have h1 : (2 : ℝ) ^ n * K₀ * M₀ ≤
              C_H * C_sc * (2 * r / (1 - D.gauge xn)) ^ α_H * M₀ := by
            calc (2 : ℝ) ^ n * K₀ * M₀ ≤ u xn := hxn_u
              _ ≤ C_H * (2 * r / (1 - D.gauge xn)) ^ α_H * u (D.corkscrew Q₀ (2 * r)) := hxn_harn
              _ ≤ C_H * (2 * r / (1 - D.gauge xn)) ^ α_H * (C_sc * M₀) :=
                  mul_le_mul_of_nonneg_left hsc (by positivity)
              _ = C_H * C_sc * (2 * r / (1 - D.gauge xn)) ^ α_H * M₀ := by ring
          have h2 : (2 : ℝ) ^ n * K₀ ≤ C_H * C_sc * (2 * r / (1 - D.gauge xn)) ^ α_H :=
            le_of_mul_le_mul_right h1 hM₀_pos
          rw [← mul_div_assoc, div_le_iff₀ (mul_pos hC_H hCsc_pos)]
          linarith only [h2]
        have h1mg_le : 1 - D.gauge xn ≤
            2 * r * (C_H * C_sc / K₀) ^ (1 / α_H) * q ^ n := by
          have h1 := Real.rpow_le_rpow (by positivity) hpow_ge (div_pos one_pos hα_H).le
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα_H.ne', Real.rpow_one,
            Real.mul_rpow (by positivity) (by positivity)] at h1
          have h2q : ((2 : ℝ) ^ n) ^ (1 / α_H) = (q ^ n)⁻¹ := by
            dsimp only [q]
            rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / α_H))) n, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_neg zero_le_two]
            congr 1; ring
          have hKinv : (K₀ / (C_H * C_sc)) ^ (1 / α_H) =
              ((C_H * C_sc / K₀) ^ (1 / α_H))⁻¹ := by
            rw [← Real.inv_rpow (by positivity), inv_div]
          rw [h2q, hKinv, le_div_iff₀ h1mg_pos] at h1
          have h3 := mul_le_mul_of_nonneg_right h1
            (mul_nonneg (Real.rpow_nonneg (show 0 ≤ C_H * C_sc / K₀ by positivity) (1 / α_H))
              (pow_nonneg hq_pos.le n))
          have h4 : (q ^ n)⁻¹ * ((C_H * C_sc / K₀) ^ (1 / α_H))⁻¹ * (1 - D.gauge xn) *
              ((C_H * C_sc / K₀) ^ (1 / α_H) * q ^ n) = 1 - D.gauge xn := by
            field_simp [(pow_pos hq_pos n).ne', (Real.rpow_pos_of_pos (by positivity) _).ne']
          rw [h4, ← mul_assoc] at h3
          exact h3
        have hxn_ne : xn ≠ 0 := by
          have h1 : ‖xn - Q₀‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hxn_mem.2
          have h2 : rMin ≤ ‖Q₀‖ := hDmin ▸ D.norm_ge_rMin_of_mem_frontier hQ₀
          have htri : ‖Q₀‖ ≤ ‖xn‖ + ‖xn - Q₀‖ := by
            simpa [sub_add_cancel] using
              (norm_add_le (Q₀ - xn) xn).trans_eq (by rw [norm_sub_rev, add_comm])
          exact norm_pos_iff.mp (by linarith only [h1, h2, htri, hr_le_rMin16, hrMin])
        have hgx_pos : 0 < D.gauge xn := by
          rw [D.gauge_apply]; exact div_pos (norm_pos_iff.mpr hxn_ne) (D.ρ_pos hxn_ne)
        set Qn : Euclid3 := (D.gauge xn)⁻¹ • xn
        have hQn_fr : Qn ∈ frontier D.openSet := by
          rw [D.frontier_openSet_eq, mem_ofPred_eq]
          dsimp only [Qn]
          rw [D.gauge_smul (inv_pos.mpr hgx_pos), inv_mul_cancel₀ hgx_pos.ne']
        set δn : ℝ := δ₀ * q ^ n
        set ρn : ℝ := lam_hol * δn
        have hδn_pos : 0 < δn := by positivity
        have hρn_pos : 0 < ρn := by positivity
        have hxn_Qn : ‖xn - Qn‖ ≤ δn := by
          have hdiff : xn - Qn = (-((1 - D.gauge xn) / D.gauge xn)) • xn := by
            dsimp only [Qn]
            rw [show xn - (D.gauge xn)⁻¹ • xn = (1 - (D.gauge xn)⁻¹) • xn by
              rw [sub_smul, one_smul]]
            congr 1; field_simp [hgx_pos.ne']; ring
          have hnorm : ‖xn‖ = D.gauge xn * D.ρ xn := by
            rw [D.gauge_apply, div_mul_cancel₀ _ (D.ρ_ne_zero hxn_ne)]
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (div_nonneg h1mg_pos.le hgx_pos.le), hnorm, ← mul_assoc,
            div_mul_cancel₀ _ hgx_pos.ne']
          have hρ_le : D.ρ xn ≤ rMax := hDmax ▸ D.hρ_hi xn hxn_ne
          calc (1 - D.gauge xn) * D.ρ xn ≤ (1 - D.gauge xn) * rMax :=
                mul_le_mul_of_nonneg_left hρ_le h1mg_pos.le
            _ ≤ (2 * r * (C_H * C_sc / K₀) ^ (1 / α_H) * q ^ n) * rMax :=
                mul_le_mul_of_nonneg_right h1mg_le hrMax.le
            _ = δn := by dsimp only [δn, δ₀]; ring
        have hsum_next : (1 - q ^ (n + 1)) / (1 - q) * (δ₀ + ρ₀) =
            (1 - q ^ n) / (1 - q) * (δ₀ + ρ₀) + (δn + ρn) := by
          have h1 : δn + ρn = q ^ n * (δ₀ + ρ₀) := by dsimp only [ρn, δn, ρ₀]; ring
          rw [h1, pow_succ]
          field_simp [show (1 - q) ≠ 0 by linarith only [hq_lt1]]; ring
        have hsum_le_half : (1 - q ^ (n + 1)) / (1 - q) * (δ₀ + ρ₀) ≤ r / 2 := by
          have h1 : 1 - q ^ (n + 1) ≤ 1 := by linarith only [pow_nonneg hq_pos.le (n + 1)]
          calc (1 - q ^ (n + 1)) / (1 - q) * (δ₀ + ρ₀)
              = (1 - q ^ (n + 1)) * ((δ₀ + ρ₀) / (1 - q)) := by ring
            _ ≤ 1 * (r / 2) := by
                rw [hsum_half]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = r / 2 := one_mul _
        have hball_sub : ball Qn ρn ⊆ ball Q₀ (2 * r) := by
          intro z hz
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have htri : ‖z - Q₀‖ ≤ ‖z - Qn‖ + ‖Qn - xn‖ + ‖xn - Q₀‖ := by
            have h1 : ‖z - Q₀‖ ≤ ‖z - Qn‖ + ‖Qn - Q₀‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (z - Qn) (Qn - Q₀)
            have h2 : ‖Qn - Q₀‖ ≤ ‖Qn - xn‖ + ‖xn - Q₀‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (Qn - xn) (xn - Q₀)
            linarith only [h1, h2]
          rw [norm_sub_rev Qn xn] at htri
          linarith only [htri, hz, hxn_Qn, hxn_dist, hsum_next, hsum_le_half, hr]
        have hball_big : ball Qn ρn ⊆ ball Q₀ (2 * D.harnackScaleFactor * r) :=
          hball_sub.trans (ball_subset_ball (by nlinarith only [hκ4, hr]))
        have hρn_le : ρn ≤ 4 * rMax := by
          have hnn_prev : 0 ≤ (1 - q ^ n) / (1 - q) * (δ₀ + ρ₀) := by
            have hle1 : q ^ n ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
            exact mul_nonneg (div_nonneg (by linarith only [hle1]) (by linarith only [hq_lt1]))
              (by positivity)
          have h1 : δn + ρn ≤ r / 2 := by linarith only [hsum_next, hsum_le_half, hnn_prev]
          linarith only [h1, hδn_pos, hr_le_rMin16, hrMinMax, hrMin]
        have hex_next : ∃ y ∈ D.openSet ∩ ball Qn ρn, 2 * u xn ≤ u y := by
          by_contra! hlt_all
          have huxn_pos : 0 < u xn := lt_of_lt_of_le (by positivity) hxn_u
          have hB_cl : ∀ z ∈ closure (D.openSet ∩ ball Qn ρn), |u z| ≤ 2 * u xn := fun z hz ↦ by
            have hz_in : ∀ w ∈ D.openSet ∩ ball Qn ρn, u w ∈ Icc (0 : ℝ) (2 * u xn) :=
              fun w hw ↦ ⟨hnn w ⟨hw.1, hball_big hw.2⟩, (hlt_all w hw).le⟩
            have hclosed : IsClosed (closure (D.openSet ∩ ball Qn ρn) ∩
                u ⁻¹' Icc (0 : ℝ) (2 * u xn)) :=
              ContinuousOn.preimage_isClosed_of_isClosed
                (huc.mono (closure_mono (inter_subset_inter_right _ hball_big)))
                isClosed_closure isClosed_Icc
            have hz_mem : u z ∈ Icc (0 : ℝ) (2 * u xn) :=
              (closure_minimal (subset_inter subset_closure (fun w hw ↦ hz_in w hw))
                hclosed hz).2
            exact abs_le.mpr ⟨by linarith only [hz_mem.1, huxn_pos], hz_mem.2⟩
          have hxn_in_ball : xn ∈ D.openSet ∩ ball Qn ρn :=
            ⟨hxn_mem.1, by
              rw [mem_ball, dist_eq_norm]
              have hlt : δn < ρn := by dsimp only [ρn]; nlinarith only [hlam_ge2, hδn_pos]
              linarith only [hxn_Qn, hlt]⟩
          have hdec := hdecay D hDmin hDmax hDM hQn_fr hρn_pos hρn_le
            (by linarith only [huxn_pos])
            (hu.mono (inter_subset_inter_right _ hball_big))
            (huc.mono (closure_mono (inter_subset_inter_right _ hball_big)))
            hB_cl (fun Q hQ ↦ hu0 Q ⟨hQ.1, hball_big hQ.2⟩) xn (subset_closure hxn_in_ball)
          have hdiv_le : ‖xn - Qn‖ / ρn ≤ 1 / lam_hol := by
            rw [div_le_div_iff₀ hρn_pos hlam_pos]
            dsimp only [ρn]; nlinarith only [hxn_Qn, hlam_pos]
          have hcontr : u xn ≤ (1 / 2) * u xn := by
            calc u xn ≤ |u xn| := le_abs_self _
              _ ≤ C_hol * (2 * u xn) * (‖xn - Qn‖ / ρn) ^ α_hol := hdec
              _ ≤ C_hol * (2 * u xn) * (1 / lam_hol) ^ α_hol :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by positivity) hdiv_le hα_hol.1.le) (by positivity)
              _ = 2 * (C_hol * (1 / lam_hol) ^ α_hol) * u xn := by ring
              _ ≤ 2 * (1 / 4) * u xn := by nlinarith only [hlam_decay, huxn_pos]
              _ = (1 / 2) * u xn := by ring
          linarith only [hcontr, huxn_pos]
        obtain ⟨y, hy_mem, hy_u⟩ := hex_next
        have hy_dist : ‖y - Q₀‖ < r + (1 - q ^ (n + 1)) / (1 - q) * (δ₀ + ρ₀) := by
          have hy_Qn : ‖y - Qn‖ < ρn := by simpa [mem_ball, dist_eq_norm] using hy_mem.2
          have htri : ‖y - Q₀‖ ≤ ‖y - Qn‖ + ‖Qn - xn‖ + ‖xn - Q₀‖ := by
            have h1 : ‖y - Q₀‖ ≤ ‖y - Qn‖ + ‖Qn - Q₀‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (y - Qn) (Qn - Q₀)
            have h2 : ‖Qn - Q₀‖ ≤ ‖Qn - xn‖ + ‖xn - Q₀‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (Qn - xn) (xn - Q₀)
            linarith only [h1, h2]
          rw [norm_sub_rev Qn xn] at htri
          linarith only [htri, hy_Qn, hxn_Qn, hxn_dist, hsum_next]
        refine ⟨y, ⟨hy_mem.1, hball_sub hy_mem.2⟩, hy_dist, ?_⟩
        calc (2 : ℝ) ^ (n + 1) * K₀ * M₀ = 2 * ((2 : ℝ) ^ n * K₀ * M₀) := by ring
          _ ≤ 2 * u xn := by linarith only [hxn_u]
          _ ≤ u y := hy_u
    have hcomp : IsCompact (closure (D.openSet ∩ ball Q₀ (2 * r))) :=
      (isCompact_closedBall Q₀ (2 * r)).of_isClosed_subset isClosed_closure
        (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall)
    have hsub_cl : closure (D.openSet ∩ ball Q₀ (2 * r)) ⊆
        closure (D.openSet ∩ ball Q₀ (2 * D.harnackScaleFactor * r)) :=
      closure_mono (inter_subset_inter_right _ (ball_subset_ball (by nlinarith only [hκ4, hr])))
    obtain ⟨B_max, hB_max⟩ := hcomp.exists_bound_of_continuousOn (huc.mono hsub_cl)
    obtain ⟨N, hN⟩ := exists_nat_gt (B_max / (K₀ * M₀))
    obtain ⟨yN, hyN_mem, _, hyN_u⟩ := hind N
    have h2N_gt : (N : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast Nat.lt_two_pow_self (n := N)
    have hB_lt : B_max < (2 : ℝ) ^ N * K₀ * M₀ := by
      have h1 : B_max < (N : ℝ) * (K₀ * M₀) := (div_lt_iff₀ (mul_pos hK₀_pos hM₀_pos)).mp hN
      have h2 : (N : ℝ) * (K₀ * M₀) < (2 : ℝ) ^ N * (K₀ * M₀) :=
        mul_lt_mul_of_pos_right h2N_gt (mul_pos hK₀_pos hM₀_pos)
      linarith only [h1, h2]
    have hle_B : u yN ≤ B_max :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB_max yN (subset_closure hyN_mem))
    linarith only [hB_lt, hyN_u, hle_B]

/-! ### Section 3: Upper Green–HM bound, local doubling, and global `IsDoublingMeasureWith` -/

private lemma volume_ball_euclid3 (x : Euclid3) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : Euclid3) 1) := by
  have h := Measure.addHaar_ball (volume : Measure Euclid3) x hr
  simpa [finrank_euclideanSpace_fin] using h

/-- **Upper Green–Harmonic Measure comparability**: for `0 < r` with
`4 * D.harnackScaleFactor * r ≤ rMin / 2` and
`x ∈ D.openSet \ closedBall Q₀ (4 * D.harnackScaleFactor * r)`,
`ω_D^x(ball Q₀ r) ≤ C_hi * r * G_D(x, A(Q₀, r))`. -/
theorem exists_harmonicMeasure_ball_le_green {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_hi > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → 4 * D.harnackScaleFactor * r ≤ rMin / 2 →
      ∀ x ∈ D.openSet \ closedBall Q₀ (4 * D.harnackScaleFactor * r),
        (D.harmonicMeasure x (ball Q₀ r)).toReal ≤ C_hi * r * D.green x (D.corkscrew Q₀ r) := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_carl, hC_carl, hcarl⟩ := exists_carleson_estimate hrMin hrMinMax hM
  obtain ⟨_, _, C₂, hC₂, hcut_bnds⟩ := exists_radialCutoff_deriv_bounds
  set c_cork : ℝ := corkFactorVal rMin rMax M
  have hc_pos : 0 < c_cork := corkFactorVal_pos hrMin hrMax
  set C_sc : ℝ := (27 : ℝ) ^ (Nat.floor (4 / c_cork) + 1)
  have hCsc_pos : 0 < C_sc := by positivity
  set ω₃ : ℝ := (volume (ball (0 : Euclid3) 1)).toReal
  have hω₃_pos : 0 < ω₃ :=
    ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self zero_lt_one⟩)
      measure_ball_lt_top.ne
  set C_hi : ℝ := 8 * ω₃ * C₂ * C_carl * C_sc
  have hChi_pos : 0 < C_hi := by positivity
  refine ⟨C_hi, hChi_pos, fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr h4κr x hx ↦ ?_⟩
  have hκ4 : 4 ≤ D.harnackScaleFactor := D.harnackScaleFactor_ge_four
  have hc_eq : D.corkRadiusFactor = c_cork := corkRadiusFactor_eq_val hDmin hDmax hDM
  have h2r_le_2rMax : 2 * r ≤ 2 * D.rMax := by
    have h1 : 16 * r ≤ 4 * D.harnackScaleFactor * r := by nlinarith
    linarith [D.hrMin_le_rMax]
  let φ : Euclid3 → ℝ := radialCutoff Q₀ r
  have hφ_cd : ContDiff ℝ 2 φ := (contDiff_radialCutoff Q₀ r).of_le (by simp)
  have hφ_grad_c : Continuous (gradReal φ) := by
    have h1 : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv (by norm_num)
    have heq : gradReal φ = fun y ↦ (toDual ℝ Euclid3).symm (fderiv ℝ φ y) := by
      funext y; exact ext_inner_right ℝ fun v ↦ by
        rw [inner_gradReal_eq_fderiv, toDual_symm_apply]
    rw [heq]; exact (toDual ℝ Euclid3).symm.continuous.comp h1
  have hΔφ_cont : Continuous (Δ φ) := by
    have h1 : Continuous (iteratedFDeriv ℝ 2 φ) := hφ_cd.continuous_iteratedFDeriv le_rfl
    have heq : Δ φ = fun y ↦ ∑ i : Fin 3,
        iteratedFDeriv ℝ 2 φ y ![(EuclideanSpace.basisFun (Fin 3) ℝ) i,
          (EuclideanSpace.basisFun (Fin 3) ℝ) i] := by
      funext y
      exact congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis φ
        (EuclideanSpace.basisFun (Fin 3) ℝ)) y
    rw [heq]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euclid3) ℝ
      ![(EuclideanSpace.basisFun (Fin 3) ℝ) i,
        (EuclideanSpace.basisFun (Fin 3) ℝ) i]).continuous.comp h1
  have hrep := D.green_representation hx.1 (u := φ) (Gu := gradReal φ)
    hφ_cd.contDiffOn hφ_cd.continuous.continuousOn hφ_grad_c.continuousOn
    (fun _ _ ↦ rfl)
    ((hΔφ_cont.continuousOn.integrableOn_compact D.isCompact_closure_openSet).mono_set
      subset_closure)
  have hφx : φ x = 0 := by
    refine radialCutoff_eq_zero_of_not_mem_ball hr fun hx2 ↦ hx.2 ?_
    exact ball_subset_closedBall (ball_subset_ball (by nlinarith) hx2)
  rw [hφx] at hrep
  have hhm_le_bdry : (D.harmonicMeasure x (ball Q₀ r)).toReal ≤
      ∫ Q, D.poissonKernel x Q * φ Q ∂D.surfaceMeasure := by
    rw [D.harmonicMeasure_real_apply hx.1 isOpen_ball.measurableSet,
      ← integral_indicator isOpen_ball.measurableSet]
    have hint1 : Integrable ((ball Q₀ r).indicator (D.poissonKernel x)) D.surfaceMeasure :=
      (D.integrable_surfaceMeasure_of_continuousOn
        (D.poissonKernel_continuousOn hx.1)).indicator isOpen_ball.measurableSet
    have hint2 : Integrable (fun Q ↦ D.poissonKernel x Q * φ Q) D.surfaceMeasure :=
      D.integrable_surfaceMeasure_of_continuousOn
        ((D.poissonKernel_continuousOn hx.1).mul hφ_cd.continuous.continuousOn)
    refine integral_mono_ae hint1 hint2 ?_
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun Q hQ ↦ ?_) D.surfaceMeasure_compl_frontier
    intro hQfr
    apply hQ
    have hk_nn : 0 ≤ D.poissonKernel x Q := D.poissonKernel_nonneg hx.1 hQfr
    by_cases hQb : Q ∈ ball Q₀ r
    · rw [indicator_of_mem hQb]
      dsimp only [φ]
      rw [radialCutoff_eq_one_of_mem_closedBall hr (ball_subset_closedBall hQb), mul_one]
    · rw [indicator_of_notMem hQb]
      exact mul_nonneg hk_nn (radialCutoff_nonneg Q₀ r Q)
  have hsub_cl : closure (D.openSet ∩ ball Q₀ (4 * D.harnackScaleFactor * r)) ⊆
      closure D.openSet \ {x} := by
    refine subset_sdiff.mpr ⟨closure_mono inter_subset_left, ?_⟩
    rw [Set.disjoint_singleton_right]
    intro hxcl
    have hcb : closure (D.openSet ∩ ball Q₀ (4 * D.harnackScaleFactor * r)) ⊆
        closedBall Q₀ (4 * D.harnackScaleFactor * r) :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
    exact hx.2 (hcb hxcl)
  have hsub_open : D.openSet ∩ ball Q₀ (4 * D.harnackScaleFactor * r) ⊆ D.openSet \ {x} :=
    fun y hy ↦ ⟨hy.1, fun h ↦ hx.2 (h ▸ ball_subset_closedBall hy.2)⟩
  have h2κ_eq : 2 * D.harnackScaleFactor * (2 * r) = 4 * D.harnackScaleFactor * r := by ring
  have hG_carl : ∀ y ∈ D.openSet ∩ ball Q₀ (2 * r),
      D.green x y ≤ C_carl * C_sc * D.green x (D.corkscrew Q₀ r) := by
    intro y hy
    have h1 := hcarl D hDmin hDmax hDM hQ₀ (by positivity : 0 < 2 * r) (by linarith)
      (h2κ_eq.symm ▸ (D.green_harmonicOnNhd hx.1).mono hsub_open)
      (h2κ_eq.symm ▸ (D.green_continuousOn hx.1).mono hsub_cl)
      (fun z hz ↦ D.green_nonneg hx.1 (subset_closure (hsub_open (h2κ_eq ▸ hz)).1)
        (hsub_open (h2κ_eq ▸ hz)).2)
      (fun Q hQ ↦ D.green_eq_zero_frontier hx.1 hQ.1)
      y hy
    have hsc : D.green x (D.corkscrew Q₀ (2 * r)) ≤ C_sc * D.green x (D.corkscrew Q₀ r) := by
      have hsub_sc : D.openSet ∩ ball Q₀ (2 * r / 2) ⊆ D.openSet \ {x} :=
        (inter_subset_inter_right _ (ball_subset_ball (by nlinarith))).trans hsub_open
      have hs1 := (D.harnack_corkscrew_scales hQ₀ hr (by linarith) h2r_le_2rMax hsub_sc
        (D.green_harmonicOnNhd hx.1)
        (fun z hz ↦ D.green_nonneg hx.1 (subset_closure hz.1) hz.2)).2
      have hfl : Nat.floor (2 * (2 * r) / (D.corkRadiusFactor * r)) + 1 =
          Nat.floor (4 / c_cork) + 1 := by
        rw [hc_eq, show 2 * (2 * r) / (c_cork * r) = 4 / c_cork by
          field_simp [hr.ne', hc_pos.ne']; ring]
      rwa [hfl] at hs1
    calc D.green x y ≤ C_carl * D.green x (D.corkscrew Q₀ (2 * r)) := h1
      _ ≤ C_carl * (C_sc * D.green x (D.corkscrew Q₀ r)) :=
          mul_le_mul_of_nonneg_left hsc hC_carl.le
      _ = C_carl * C_sc * D.green x (D.corkscrew Q₀ r) := by ring
  set M_G : ℝ := C_carl * C_sc * D.green x (D.corkscrew Q₀ r) * (C₂ / r ^ 2)
  have hA_ne : D.corkscrew Q₀ r ≠ x := fun h ↦ hx.2 <| by
    rw [← h, mem_closedBall, dist_eq_norm]
    nlinarith [D.dist_corkscrew_le hQ₀ hr.le]
  have hG_nn_A : 0 ≤ D.green x (D.corkscrew Q₀ r) :=
    D.green_nonneg hx.1 (subset_closure (D.corkscrew_mem_openSet hQ₀ hr (by linarith))) hA_ne
  have hMG_nn : 0 ≤ M_G := by positivity
  have hvol_int : ∫ y in D.openSet, D.green x y * Δ φ y ≤
      M_G * (volume (ball Q₀ (2 * r))).toReal := by
    have hsub_meas : MeasurableSet (D.openSet ∩ ball Q₀ (2 * r)) :=
      D.isOpen_openSet.measurableSet.inter isOpen_ball.measurableSet
    have heq_set : ∫ y in D.openSet, D.green x y * Δ φ y =
        ∫ y in D.openSet ∩ ball Q₀ (2 * r), D.green x y * Δ φ y := by
      rw [← integral_indicator D.isOpen_openSet.measurableSet,
        ← integral_indicator hsub_meas]
      congr 1; ext y
      by_cases hyD : y ∈ D.openSet
      · by_cases hyB : y ∈ ball Q₀ (2 * r)
        · simp [hyD, hyB]
        · have hΔ0 : Δ φ y = 0 := ((hcut_bnds Q₀ hr y).2.2 hyB).2
          simp [hyD, hyB, hΔ0]
      · simp [hyD]
    rw [heq_set]
    have hcont_int : ContinuousOn (fun y ↦ D.green x y * Δ φ y)
        (closure (D.openSet ∩ ball Q₀ (2 * r))) :=
      ((D.green_continuousOn hx.1).mono
        ((closure_mono (inter_subset_inter_right _ (ball_subset_ball (by nlinarith)))).trans
          hsub_cl)).mul hΔφ_cont.continuousOn
    have hcomp2 : IsCompact (closure (D.openSet ∩ ball Q₀ (2 * r))) :=
      (isCompact_closedBall Q₀ (2 * r)).of_isClosed_subset isClosed_closure
        (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall)
    have hint_lhs : IntegrableOn (fun y ↦ D.green x y * Δ φ y)
        (D.openSet ∩ ball Q₀ (2 * r)) volume :=
      (hcont_int.integrableOn_compact hcomp2).mono_set subset_closure
    have hmeas_lt_top : volume (D.openSet ∩ ball Q₀ (2 * r)) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
    have hint_rhs : IntegrableOn (fun _ : Euclid3 ↦ M_G)
        (D.openSet ∩ ball Q₀ (2 * r)) volume :=
      integrableOn_const hmeas_lt_top.ne
    have hpt : ∀ y ∈ D.openSet ∩ ball Q₀ (2 * r), D.green x y * Δ φ y ≤ M_G := fun y hy ↦ by
      have hy_sub := hsub_open ⟨hy.1, ball_subset_ball (by nlinarith) hy.2⟩
      have hG_nn : 0 ≤ D.green x y := D.green_nonneg hx.1 (subset_closure hy.1) hy_sub.2
      calc D.green x y * Δ φ y ≤ D.green x y * |Δ φ y| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hG_nn
        _ ≤ (C_carl * C_sc * D.green x (D.corkscrew Q₀ r)) * (C₂ / r ^ 2) :=
            mul_le_mul (hG_carl y hy) (hcut_bnds Q₀ hr y).2.1 (abs_nonneg _) (by positivity)
        _ = M_G := rfl
    calc ∫ y in D.openSet ∩ ball Q₀ (2 * r), D.green x y * Δ φ y
        ≤ ∫ _ in D.openSet ∩ ball Q₀ (2 * r), M_G :=
          setIntegral_mono_on hint_lhs hint_rhs hsub_meas hpt
      _ = (volume (D.openSet ∩ ball Q₀ (2 * r))).toReal * M_G := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ (volume (ball Q₀ (2 * r))).toReal * M_G :=
          mul_le_mul_of_nonneg_right
            (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right)) hMG_nn
      _ = M_G * (volume (ball Q₀ (2 * r))).toReal := mul_comm _ _
  have hvol_eq : (volume (ball Q₀ (2 * r))).toReal = 8 * ω₃ * r ^ 3 := by
    rw [volume_ball_euclid3 Q₀ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    dsimp only [ω₃]; ring
  calc (D.harmonicMeasure x (ball Q₀ r)).toReal
      ≤ ∫ Q, D.poissonKernel x Q * φ Q ∂D.surfaceMeasure := hhm_le_bdry
    _ = ∫ y in D.openSet, D.green x y * Δ φ y := by linarith
    _ ≤ M_G * (volume (ball Q₀ (2 * r))).toReal := hvol_int
    _ = C_hi * r * D.green x (D.corkscrew Q₀ r) := by
        rw [hvol_eq]; dsimp only [M_G, C_hi]; field_simp [hr.ne']

/-- **Local doubling of harmonic measure** `ω_D^x` for balls away from `x`, uniform in
`(rMin, rMax, M)`. -/
theorem exists_harmonicMeasure_doubling {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_db > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → 8 * D.harnackScaleFactor * r ≤ rMin / 2 →
      ∀ x ∈ D.openSet \ closedBall Q₀ (8 * D.harnackScaleFactor * r),
        (D.harmonicMeasure x (ball Q₀ (2 * r))).toReal ≤
          C_db * (D.harmonicMeasure x (ball Q₀ r)).toReal := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_lo, hC_lo, hlo⟩ := exists_green_le_harmonicMeasure_ball hrMin hrMinMax
  obtain ⟨C_hi, hC_hi, hhi⟩ := exists_harmonicMeasure_ball_le_green hrMin hrMinMax hM
  set c_cork : ℝ := corkFactorVal rMin rMax M
  have hc_pos : 0 < c_cork := corkFactorVal_pos hrMin hrMax
  set C_sc : ℝ := (27 : ℝ) ^ (Nat.floor (4 / c_cork) + 1)
  have hCsc_pos : 0 < C_sc := by positivity
  set C_db : ℝ := 2 * C_hi * C_sc * C_lo
  have hCdb_pos : 0 < C_db := by positivity
  refine ⟨C_db, hCdb_pos, fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr h8κr x hx ↦ ?_⟩
  have hκ4 : 4 ≤ D.harnackScaleFactor := D.harnackScaleFactor_ge_four
  have hc_eq : D.corkRadiusFactor = c_cork := corkRadiusFactor_eq_val hDmin hDmax hDM
  have h2r_le_2rMax : 2 * r ≤ 2 * D.rMax := by
    have h1 : 32 * r ≤ 8 * D.harnackScaleFactor * r := by nlinarith
    linarith [D.hrMin_le_rMax]
  have hup := hhi D hDmin hDmax hDM hQ₀ (by positivity : 0 < 2 * r) (by linarith) x
    ⟨hx.1, by
      rw [show 4 * D.harnackScaleFactor * (2 * r) = 8 * D.harnackScaleFactor * r by ring]
      exact hx.2⟩
  have hsc : D.green x (D.corkscrew Q₀ (2 * r)) ≤ C_sc * D.green x (D.corkscrew Q₀ r) := by
    have hsub_sc : D.openSet ∩ ball Q₀ (2 * r / 2) ⊆ D.openSet \ {x} := fun z hz ↦
      ⟨hz.1, fun h ↦ hx.2 (h ▸ ball_subset_closedBall (ball_subset_ball (by nlinarith) hz.2))⟩
    have hs1 := (D.harnack_corkscrew_scales hQ₀ hr (by linarith) h2r_le_2rMax hsub_sc
      (D.green_harmonicOnNhd hx.1)
      (fun z hz ↦ D.green_nonneg hx.1 (subset_closure hz.1) hz.2)).2
    have hfl : Nat.floor (2 * (2 * r) / (D.corkRadiusFactor * r)) + 1 =
        Nat.floor (4 / c_cork) + 1 := by
      rw [hc_eq, show 2 * (2 * r) / (c_cork * r) = 4 / c_cork by
        field_simp [hr.ne', hc_pos.ne']; ring]
    rwa [hfl] at hs1
  have hx_not_cork : x ∉ closedBall (D.corkscrew Q₀ r) (D.corkRadiusFactor * r / 8) := by
    intro hmem
    apply hx.2
    rw [mem_closedBall, dist_eq_norm] at hmem ⊢
    have htri : ‖x - Q₀‖ ≤ ‖x - D.corkscrew Q₀ r‖ + ‖D.corkscrew Q₀ r - Q₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - D.corkscrew Q₀ r) (D.corkscrew Q₀ r - Q₀)
    have h1 := D.dist_corkscrew_le hQ₀ hr.le
    have h2 : D.corkRadiusFactor * r / 8 ≤ r / 32 := by
      linarith [mul_le_mul_of_nonneg_right D.corkRadiusFactor_le_quarter hr.le]
    nlinarith
  have hlow := hlo D hDmin hDmax hDM hQ₀ hr (by linarith) x ⟨hx.1, hx_not_cork⟩
  calc (D.harmonicMeasure x (ball Q₀ (2 * r))).toReal
      ≤ C_hi * (2 * r) * D.green x (D.corkscrew Q₀ (2 * r)) := hup
    _ ≤ C_hi * (2 * r) * (C_sc * D.green x (D.corkscrew Q₀ r)) :=
        mul_le_mul_of_nonneg_left hsc (by positivity)
    _ = 2 * C_hi * C_sc * (r * D.green x (D.corkscrew Q₀ r)) := by ring
    _ ≤ 2 * C_hi * C_sc * (C_lo * (D.harmonicMeasure x (ball Q₀ r)).toReal) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = C_db * (D.harmonicMeasure x (ball Q₀ r)).toReal := by dsimp only [C_db]; ring

/-- Harmonic measure `ω_D^x` pulled back to the compact metric space `frontier D.openSet`. -/
def SmoothStarDomain.harmonicMeasureBoundary (D : SmoothStarDomain) (x : Euclid3) :
    Measure (frontier D.openSet) :=
  (D.harmonicMeasure x).comap Subtype.val

@[simp]
lemma SmoothStarDomain.harmonicMeasureBoundary_def (D : SmoothStarDomain) (x : Euclid3) :
    D.harmonicMeasureBoundary x = (D.harmonicMeasure x).comap Subtype.val := by rfl

lemma SmoothStarDomain.harmonicMeasure_compl_frontier (D : SmoothStarDomain) (x : Euclid3) :
    D.harmonicMeasure x (frontier D.openSet)ᶜ = 0 := by
  rw [harmonicMeasure_def, withDensity_apply _ isClosed_frontier.measurableSet.compl]
  exact setLIntegral_measure_zero _ _ D.surfaceMeasure_compl_frontier

lemma SmoothStarDomain.harmonicMeasureBoundary_closedBall (D : SmoothStarDomain) (x : Euclid3)
    (q : frontier D.openSet) (s : ℝ) :
    D.harmonicMeasureBoundary x (closedBall q s) =
      D.harmonicMeasure x (closedBall (q : Euclid3) s) := by
  have hemb : MeasurableEmbedding (Subtype.val : frontier D.openSet → Euclid3) :=
    MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet
  have hpre : (Subtype.val : frontier D.openSet → Euclid3) '' closedBall q s =
      closedBall (q : Euclid3) s ∩ frontier D.openSet := by
    ext y
    simp only [mem_image, mem_closedBall, mem_inter_iff, Subtype.exists, Subtype.dist_eq]
    constructor
    · rintro ⟨a, ha, hda, rfl⟩; exact ⟨hda, ha⟩
    · rintro ⟨hdy, hy⟩; exact ⟨y, hy, hdy, rfl⟩
  rw [harmonicMeasureBoundary_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht ↦ hemb.measurableSet_image.mpr ht) _ measurableSet_closedBall, hpre]
  have hdiff : D.harmonicMeasure x (closedBall (q : Euclid3) s \ frontier D.openSet) = 0 :=
    measure_mono_null (sdiff_subset_compl _ _) (D.harmonicMeasure_compl_frontier x)
  calc D.harmonicMeasure x (closedBall (q : Euclid3) s ∩ frontier D.openSet)
      = 0 + D.harmonicMeasure x (closedBall (q : Euclid3) s ∩ frontier D.openSet) :=
        (zero_add _).symm
    _ = D.harmonicMeasure x (closedBall (q : Euclid3) s \ frontier D.openSet) +
          D.harmonicMeasure x (closedBall (q : Euclid3) s ∩ frontier D.openSet) := by rw [hdiff]
    _ = D.harmonicMeasure x ((closedBall (q : Euclid3) s \ frontier D.openSet) ∪
          (closedBall (q : Euclid3) s ∩ frontier D.openSet)) :=
        (measure_union disjoint_sdiff_inter
          (measurableSet_closedBall.inter isClosed_frontier.measurableSet)).symm
    _ = D.harmonicMeasure x (closedBall (q : Euclid3) s) := by rw [sdiff_union_inter]

lemma SmoothStarDomain.harmonicMeasureBoundary_ball (D : SmoothStarDomain) (x : Euclid3)
    (q : frontier D.openSet) (r : ℝ) :
    D.harmonicMeasureBoundary x (ball q r) = D.harmonicMeasure x (ball (q : Euclid3) r) := by
  have hemb : MeasurableEmbedding (Subtype.val : frontier D.openSet → Euclid3) :=
    MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet
  have hpre : (Subtype.val : frontier D.openSet → Euclid3) '' ball q r =
      ball (q : Euclid3) r ∩ frontier D.openSet := by
    ext y
    simp only [mem_image, mem_ball, mem_inter_iff, Subtype.exists, Subtype.dist_eq]
    constructor
    · rintro ⟨a, ha, hda, rfl⟩; exact ⟨hda, ha⟩
    · rintro ⟨hdy, hy⟩; exact ⟨y, hy, hdy, rfl⟩
  rw [D.harmonicMeasureBoundary_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht ↦ hemb.measurableSet_image.mpr ht) _ measurableSet_ball, hpre]
  have hdiff : D.harmonicMeasure x (ball (q : Euclid3) r \ frontier D.openSet) = 0 :=
    measure_mono_null (sdiff_subset_compl _ _) (D.harmonicMeasure_compl_frontier x)
  calc D.harmonicMeasure x (ball (q : Euclid3) r ∩ frontier D.openSet)
      = 0 + D.harmonicMeasure x (ball (q : Euclid3) r ∩ frontier D.openSet) := (zero_add _).symm
    _ = D.harmonicMeasure x (ball (q : Euclid3) r \ frontier D.openSet) +
          D.harmonicMeasure x (ball (q : Euclid3) r ∩ frontier D.openSet) := by rw [hdiff]
    _ = D.harmonicMeasure x ((ball (q : Euclid3) r \ frontier D.openSet) ∪
          (ball (q : Euclid3) r ∩ frontier D.openSet)) :=
        (measure_union disjoint_sdiff_inter
          (measurableSet_ball.inter isClosed_frontier.measurableSet)).symm
    _ = D.harmonicMeasure x (ball (q : Euclid3) r) := by rw [sdiff_union_inter]

/-- **Global doubling of harmonic measure `ω_D^0`** on `frontier D.openSet` with constant depending
only on `(rMin, rMax, M)`. -/
theorem exists_isDoublingMeasureWith_harmonicMeasure_zero {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_doub : ℝ≥0, 0 < C_doub ∧
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
        IsDoublingMeasureWith C_doub (D.harmonicMeasureBoundary 0) := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_db, hC_db, hdb⟩ := exists_harmonicMeasure_doubling hrMin hrMinMax hM
  obtain ⟨c_hm, hc_hm, hv_ex⟩ := exists_harmonic_le_harmonicMeasure_ball hrMin hrMinMax
  set c_cork : ℝ := corkFactorVal rMin rMax M
  have hc_pos : 0 < c_cork := corkFactorVal_pos hrMin hrMax
  set κ : ℝ := 4 * (1 + (2 * M + 2 * rMax) / rMin)
  have hκ_ge4 : 4 ≤ κ := by
    have : 0 ≤ (2 * M + 2 * rMax) / rMin := by positivity
    linarith
  set r₀ : ℝ := rMin / (32 * κ)
  have hr₀_pos : 0 < r₀ := div_pos hrMin (by positivity)
  set N_0 : ℕ := Nat.floor (8 * rMax / (c_cork * r₀)) + 1
  set C_big : ℝ := (27 : ℝ) ^ N_0 / c_hm
  set C_real : ℝ := max (C_db ^ 2) C_big
  have hC_real_pos : 0 < C_real := lt_of_lt_of_le (sq_pos_of_pos hC_db) (le_max_left _ _)
  refine ⟨Real.toNNReal C_real, Real.toNNReal_pos.mpr hC_real_pos,
    fun D hDmin hDmax hDM q r hr ↦ ?_⟩
  have hκ_eq : D.harnackScaleFactor = κ := by
    rw [D.harnackScaleFactor_def, hDmin, hDmax, hDM]
  have hc_eq : D.corkRadiusFactor = c_cork := corkRadiusFactor_eq_val hDmin hDmax hDM
  have : IsProbabilityMeasure (D.harmonicMeasure 0) :=
    D.isProbabilityMeasure_harmonicMeasure D.zero_mem_openSet
  rw [D.harmonicMeasureBoundary_closedBall 0 q (2 * r),
    D.harmonicMeasureBoundary_closedBall 0 q r]
  have hm1 : D.harmonicMeasure 0 (closedBall (q : Euclid3) (2 * r)) =
      ENNReal.ofReal (D.harmonicMeasure 0 (closedBall (q : Euclid3) (2 * r))).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hm2 : D.harmonicMeasure 0 (closedBall (q : Euclid3) r) =
      ENNReal.ofReal (D.harmonicMeasure 0 (closedBall (q : Euclid3) r)).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hC_eq : (Real.toNNReal C_real : ℝ≥0∞) = ENNReal.ofReal C_real := rfl
  rw [hm1, hm2, hC_eq, ← ENNReal.ofReal_mul hC_real_pos.le]
  apply ENNReal.ofReal_le_ofReal
  by_cases hsmall : r ≤ r₀
  · have h8κ2r : 8 * D.harnackScaleFactor * (2 * r) ≤ rMin / 2 := by
      rw [hκ_eq]
      calc 8 * κ * (2 * r) ≤ 8 * κ * (2 * r₀) := by nlinarith
        _ = rMin / 2 := by dsimp only [r₀]; field_simp [show κ ≠ 0 by linarith]; ring
    have h0_out :
        (0 : Euclid3) ∉ closedBall (q : Euclid3) (8 * D.harnackScaleFactor * (2 * r)) := by
      intro hmem
      rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hmem
      have hqn : rMin ≤ ‖(q : Euclid3)‖ := hDmin ▸ D.norm_ge_rMin_of_mem_frontier q.2
      linarith
    have h0_out1 : (0 : Euclid3) ∉ closedBall (q : Euclid3) (8 * D.harnackScaleFactor * r) :=
      fun h ↦ h0_out (closedBall_subset_closedBall (by nlinarith) h)
    have hd1 := hdb D hDmin hDmax hDM q.2 (by positivity : 0 < 2 * r) h8κ2r 0
      ⟨D.zero_mem_openSet, h0_out⟩
    have hd2 := hdb D hDmin hDmax hDM q.2 hr (by nlinarith) 0 ⟨D.zero_mem_openSet, h0_out1⟩
    have hcb_le_b4 : (D.harmonicMeasure 0 (closedBall (q : Euclid3) (2 * r))).toReal ≤
        (D.harmonicMeasure 0 (ball (q : Euclid3) (2 * (2 * r)))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (closedBall_subset_ball (by linarith)))
    have hb1_le_cb : (D.harmonicMeasure 0 (ball (q : Euclid3) r)).toReal ≤
        (D.harmonicMeasure 0 (closedBall (q : Euclid3) r)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ball_subset_closedBall)
    calc (D.harmonicMeasure 0 (closedBall (q : Euclid3) (2 * r))).toReal
        ≤ (D.harmonicMeasure 0 (ball (q : Euclid3) (2 * (2 * r)))).toReal := hcb_le_b4
      _ ≤ C_db * (D.harmonicMeasure 0 (ball (q : Euclid3) (2 * r))).toReal := hd1
      _ ≤ C_db * (C_db * (D.harmonicMeasure 0 (ball (q : Euclid3) r)).toReal) :=
          mul_le_mul_of_nonneg_left hd2 hC_db.le
      _ = C_db ^ 2 * (D.harmonicMeasure 0 (ball (q : Euclid3) r)).toReal := by ring
      _ ≤ C_real * (D.harmonicMeasure 0 (closedBall (q : Euclid3) r)).toReal :=
          mul_le_mul (le_max_left _ _) hb1_le_cb ENNReal.toReal_nonneg hC_real_pos.le
  · push Not at hsmall
    have hr₀_hi : r₀ ≤ 2 * rMax := by
      have h1 : r₀ ≤ rMin / 128 := by
        dsimp only [r₀]
        exact div_le_div_of_nonneg_left hrMin.le (by positivity) (by linarith)
      linarith
    obtain ⟨v, hv_h, _, hv_bnd, hv_le_hm, hv_ge⟩ :=
      hv_ex D hDmin hDmax hDM q.2 hr₀_pos hr₀_hi
    have h0_har := (D.harnack_corkscrew_zero q.2 hr₀_pos (hDmax.symm ▸ hr₀_hi) hv_h
      (fun z hz ↦ (hv_bnd z (subset_closure hz)).1)).2
    have hN0_eq : Nat.floor (8 * D.rMax / (D.corkRadiusFactor * r₀)) + 1 = N_0 := by
      rw [hDmax, hc_eq]
    rw [hN0_eq] at h0_har
    have hv0_ge : c_hm / (27 : ℝ) ^ N_0 ≤ (D.harmonicMeasure 0 (ball (q : Euclid3) r₀)).toReal := by
      have h1 : c_hm / (27 : ℝ) ^ N_0 ≤ v 0 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      exact h1.trans (hv_le_hm 0 D.zero_mem_openSet)
    have hball_sub : (D.harmonicMeasure 0 (ball (q : Euclid3) r₀)).toReal ≤
        (D.harmonicMeasure 0 (closedBall (q : Euclid3) r)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono ((ball_subset_ball hsmall.le).trans ball_subset_closedBall))
    have hprob : (D.harmonicMeasure 0 (closedBall (q : Euclid3) (2 * r))).toReal ≤ 1 := by
      have hle : D.harmonicMeasure 0 (closedBall (q : Euclid3) (2 * r)) ≤ 1 :=
        (measure_mono (subset_univ _)).trans_eq (D.harmonicMeasure_univ D.zero_mem_openSet)
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    calc (D.harmonicMeasure 0 (closedBall (q : Euclid3) (2 * r))).toReal
        ≤ 1 := hprob
      _ = C_big * (c_hm / (27 : ℝ) ^ N_0) := by
          dsimp only [C_big]; field_simp [hc_hm.ne', (pow_pos (by norm_num : (0 : ℝ) < 27) N_0).ne']
      _ ≤ C_real * (D.harmonicMeasure 0 (closedBall (q : Euclid3) r)).toReal :=
          mul_le_mul (le_max_right _ _) (hv0_ge.trans hball_sub) (by positivity) hC_real_pos.le

end

end

end MeasureTheory

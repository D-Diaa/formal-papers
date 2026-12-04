/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.NearFarSplit

/-!
# Near Reduced Potential Estimates

Establishes $C^m$ regularity, $\Lambda^{-1}$ contraction bounds on coordinate difference
quotients, and Cauchy oscillation estimates for the near reduced Coulomb potential integral
`T_Vhat`, using the $u$-independence of $V_{\hat{i}}(z - w)$ and
`integral_yukawaKernel_mul_abs_coulombPotentialWithout_le`.
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

section NearPotentialVhat

/-- Regularity, $\Lambda^{-1}$-contraction difference-quotient bound, and Cauchy oscillation
estimate for the near reduced potential integral `T_Vhat`. -/
theorem near_Vhat_term_bounds {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) {κ : ℝ} (hκ : 0 < κ)
    {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B) :
    ∃ K_Vhat > 0,
      ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ z : Config N, 0 < rDist R i z →
        let r₀ := rDist R i z
        let δ := r₀ / 128
        let lam := 128 * Λ / r₀
        let ρ := r₀ / 2048
        let T_Vhat : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
          ∫ w, nearYukawaKernel lam (4 * δ) w •
            (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) *
              ψ' (z - w + particleEmbed i u))
        ContDiffOn ℝ m T_Vhat (ball 0 ρ) ∧
        (∀ {M_bd : ℝ}, 0 ≤ M_bd →
          ∀ (a : Fin 3) {s : ℝ}, s ≠ 0 → |s| ≤ r₀ / 4096 →
          (∀ w : Config N, ‖w‖ < 4 * δ →
            ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                (s • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
              M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
          ‖s⁻¹ • (iteratedFDeriv ℝ m T_Vhat (s • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_Vhat 0)‖ ≤
            K_Vhat * Λ⁻¹ * M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) ∧
        (∀ {D_osc ε : ℝ}, 0 ≤ D_osc → 0 < ε → ε ≤ 1 / 8192 →
          (∀ w : Config N, ‖w‖ < 4 * δ → ∀ a : Fin 3, ∀ {s₁ s₂ : ℝ},
            s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
            ‖s₁⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                (s₁ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0) -
              s₂⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                (s₂ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
              D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
          ∀ (a : Fin 3) {s₁ s₂ : ℝ},
            s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
            ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_Vhat (s₁ • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m T_Vhat 0) -
              s₂⁻¹ • (iteratedFDeriv ℝ m T_Vhat (s₂ • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m T_Vhat 0)‖ ≤
              K_Vhat * Λ⁻¹ * D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) := by
  have : (volume : Measure (Config N)).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq⟩
  have hWnn := coulombWeight_nonneg N Z
  let K_Vhat : ℝ := coulombWeight N Z / 128 + 1
  refine ⟨K_Vhat, by positivity, fun {Λ} hΛ1 z hz ↦ ?_⟩
  dsimp only
  set r₀ := rDist R i z; set δ := r₀ / 128; set lam := 128 * Λ / r₀; set ρ := r₀ / 2048
  have hδ : 0 < δ := by positivity
  have hlam : 0 < lam := by positivity
  have hρ : 0 < ρ := by positivity
  have hr₀1 : r₀ ≤ 1 := rDist_le_one R i z
  obtain ⟨hIVhat, hIVhat_le⟩ := integral_yukawaKernel_mul_abs_coulombPotentialWithout_le R Z i
    hlam z
  have hIV_sub : Integrable
      (fun w : Config N ↦ yukawaKernel lam w * |coulombPotentialWithout R Z i (z - w)|) volume ∧
      (∫ w : Config N, yukawaKernel lam w * |coulombPotentialWithout R Z i (z - w)|) ≤
        coulombWeight N Z * lam⁻¹ := by
    refine ⟨(hIVhat.comp_sub_left z).congr (ae_of_all _ fun w ↦ by simp), ?_⟩
    rw [← integral_sub_left_eq_self
      (fun w ↦ yukawaKernel lam w * |coulombPotentialWithout R Z i (z - w)|) volume z]
    simpa [sub_sub_cancel] using hIVhat_le
  have hnear_V_int : Integrable (fun w : Config N ↦
      nearYukawaKernel lam (4 * δ) w * |coulombPotentialWithout R Z i (z - w)|) volume := by
    have hV_meas :
        AEStronglyMeasurable (fun w ↦ |coulombPotentialWithout R Z i (z - w)|) volume :=
      (coulombPotentialWithout_measurable R Z
        i).norm.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume z)
    have hnear_meas : AEStronglyMeasurable
        (fun w : Config N ↦ nearYukawaKernel lam (4 * δ) w) volume := by
      simp_rw [nearYukawaKernel_def]
      exact (contDiff_radialCutoff (4 * δ)).continuous.aestronglyMeasurable.mul
        (integrable_yukawaKernel (E := Config N) hlam).aestronglyMeasurable
    refine hIV_sub.1.mono' (hnear_meas.mul hV_meas) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (nearYukawaKernel_nonneg _ _ _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (nearYukawaKernel_le_yukawaKernel _ _ _) (abs_nonneg _)
  have hnear_V_le : (∫ w : Config N,
        nearYukawaKernel lam (4 * δ) w * |coulombPotentialWithout R Z i (z - w)|) ≤
      K_Vhat * Λ⁻¹ := by
    have h1 := (integral_mono hnear_V_int hIV_sub.1 fun w ↦ mul_le_mul_of_nonneg_right
      (nearYukawaKernel_le_yukawaKernel _ _ _) (abs_nonneg _)).trans hIV_sub.2
    have h2 : coulombWeight N Z * lam⁻¹ ≤ (coulombWeight N Z / 128) * Λ⁻¹ := by
      have hlam_eq : lam⁻¹ = (128 : ℝ)⁻¹ * r₀ * Λ⁻¹ := by
        dsimp [lam]; field_simp [hz.ne', hΛ1]
      rw [hlam_eq]
      calc coulombWeight N Z * ((128 : ℝ)⁻¹ * r₀ * Λ⁻¹)
          = (coulombWeight N Z / 128) * Λ⁻¹ * r₀ := by ring
        _ ≤ (coulombWeight N Z / 128) * Λ⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hr₀1 (by positivity)
        _ = (coulombWeight N Z / 128) * Λ⁻¹ := mul_one _
    refine h1.trans (h2.trans ?_)
    dsimp [K_Vhat]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  let G_Vhat : Config N → EuclideanSpace ℝ (Fin 3) → ℂ := fun w u ↦
    nearYukawaKernel lam (4 * δ) w •
      (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) * ψ' (z - w + particleEmbed i u))
  have hψ_shift : ∀ w : Config N, ‖w‖ < 4 * δ →
      ContDiffOn ℝ m (fun u ↦ ψ' (z - w + particleEmbed i u)) (ball 0 ρ) ∧
      ∀ k ≤ m, ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v)) u‖ ≤
          B k * 2 ^ (k - 1) * Real.exp κ * r₀⁻¹ ^ (k - 1) *
            Real.exp (-κ * ‖z‖) := fun w hw ↦
    psi_shift_bound_of_ih R i hκ hIH hz (by dsimp [δ] at hw ⊢; linarith)
  have hG_cd : ∀ w, ContDiffOn ℝ m (G_Vhat w) (ball 0 ρ) := fun w ↦ by
    by_cases hw : ‖w‖ < 4 * δ
    · exact ((contDiffOn_const.mul (hψ_shift w hw).1).const_smul
        (nearYukawaKernel lam (4 * δ) w))
    · push Not at hw
      exact (contDiffOn_const (c := (0 : ℂ))).congr fun u _ ↦ by
        simp [G_Vhat, nearYukawaKernel_eq_zero_of_norm_ge (by positivity : 0 < 4 * δ) hw]
  have hG_meas0 : ∀ u ∈ ball 0 ρ, AEStronglyMeasurable (fun w ↦ G_Vhat w u) volume :=
    fun u _ ↦ by
      have hnear_meas : AEStronglyMeasurable
          (fun w : Config N ↦ nearYukawaKernel lam (4 * δ) w) volume := by
        simp_rw [nearYukawaKernel_def]
        exact (contDiff_radialCutoff (4 * δ)).continuous.aestronglyMeasurable.mul
          (integrable_yukawaKernel (E := Config N) hlam).aestronglyMeasurable
      have hV_meas : AEStronglyMeasurable
          (fun w : Config N ↦ (coulombPotentialWithout R Z i (z - w) : ℂ)) volume :=
        (Complex.continuous_ofReal.measurable.comp
          (coulombPotentialWithout_measurable R Z
            i)).aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_left_of_right_invariant volume z)
      have hψ_meas : AEStronglyMeasurable
          (fun w : Config N ↦ ψ' (z - w + particleEmbed i u)) volume :=
        (hcont.comp ((continuous_const.sub continuous_id).add
          continuous_const)).aestronglyMeasurable
      dsimp only [G_Vhat]
      exact hnear_meas.smul (hV_meas.mul hψ_meas)
  have hG_meas := aestronglyMeasurable_iteratedFDeriv_of_contDiffOn hG_cd hG_meas0
  let C_sh : ℕ → ℝ := fun k ↦
    (if k ≤ m then B k * 2 ^ (k - 1) * Real.exp κ else 0) * r₀⁻¹ ^ (k - 1) *
      Real.exp (-κ * ‖z‖)
  have hC_sh_nn : ∀ k, 0 ≤ C_sh k := fun k ↦ by
    dsimp only [C_sh]
    split_ifs with hkm
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hIH.2 k hkm).1.le (by positivity))
        (exp_pos _).le) (by positivity)) (exp_pos _).le
    · simp
  let B_Vhat : ℕ → Config N → ℝ := fun k w ↦
    nearYukawaKernel lam (4 * δ) w * |coulombPotentialWithout R Z i (z - w)| * C_sh k
  have hB_int : ∀ k ≤ m, Integrable (B_Vhat k) volume := fun k _ ↦ hnear_V_int.mul_const _
  have hG_m_eq : ∀ w : Config N, ‖w‖ < 4 * δ → ∀ {u : EuclideanSpace ℝ (Fin 3)},
      u ∈ ball 0 ρ → ∀ {k : ℕ}, k ≤ m →
      iteratedFDeriv ℝ k (G_Vhat w) u =
        nearYukawaKernel lam (4 * δ) w •
          mulComplexCLM k (coulombPotentialWithout R Z i (z - w) : ℂ)
            (iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v)) u) :=
    fun w hw {u} hu {k} hk ↦ by
      let L : ℂ →L[ℝ] ℂ := mulCLM (coulombPotentialWithout R Z i (z - w) : ℂ)
      have hL_eq : (fun v ↦ ((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) *
            ψ' (z - w + particleEmbed i v)) =
          L ∘ (fun v ↦ ψ' (z - w + particleEmbed i v)) := by
        ext v; simp [L, mulCLM_apply]
      have hcd_ψ : ContDiffAt ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v)) u :=
        ((hψ_shift w hw).1.contDiffAt (isOpen_ball.mem_nhds hu)).of_le (by exact_mod_cast hk)
      have hcd_L : ContDiffAt ℝ (k : ℕ∞ω) L (ψ' (z - w + particleEmbed i u)) :=
        (L.contDiff.of_le le_top).contDiffAt
      have hcd_Lψ : ContDiffAt ℝ k (fun v ↦
            ((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) * ψ' (z - w + particleEmbed i v))
          u :=
        hcd_L.comp u hcd_ψ
      rw [show G_Vhat w = fun v ↦ nearYukawaKernel lam (4 * δ) w •
            (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) *
              ψ' (z - w + particleEmbed i v))
          from rfl,
        iteratedFDeriv_const_smul_apply' (R := ℝ) hcd_Lψ, hL_eq,
        L.iteratedFDeriv_comp_left hcd_ψ (i := k) le_rfl]
      rfl
  have hG_bd : ∀ k ≤ m, ∀ᵐ w, ∀ u ∈ ball 0 ρ,
      ‖iteratedFDeriv ℝ k (G_Vhat w) u‖ ≤ B_Vhat k w :=
    fun k hk ↦ ae_of_all _ fun w u hu ↦ by
      by_cases hw : ‖w‖ < 4 * δ
      · rw [hG_m_eq w hw hu hk, norm_smul, Real.norm_of_nonneg (nearYukawaKernel_nonneg _ _ _)]
        have h1 : ‖mulComplexCLM k (coulombPotentialWithout R Z i (z - w) : ℂ)‖ ≤
            |coulombPotentialWithout R Z i (z - w)| :=
          (norm_mulComplexCLM_le k _).trans (by rw [Complex.norm_real, Real.norm_eq_abs])
        have h2 : ‖iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v)) u‖ ≤
            C_sh k := by
          dsimp only [C_sh]; split_ifs; exact (hψ_shift w hw).2 k hk u hu
        refine (mul_le_mul_of_nonneg_left (((mulComplexCLM k _).le_opNorm _).trans
          (mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)))
          (nearYukawaKernel_nonneg _ _ _)).trans_eq (by dsimp only [B_Vhat]; ring)
      · push Not at hw
        have hzero : EventuallyEq (𝓝 u) (G_Vhat w) 0 :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v _ ↦ by
            simp [G_Vhat, nearYukawaKernel_eq_zero_of_norm_ge (by positivity : 0 < 4 * δ) hw]
        rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
          norm_zero]
        exact mul_nonneg (mul_nonneg (nearYukawaKernel_nonneg _ _ _) (abs_nonneg _)) (hC_sh_nn k)
  obtain ⟨hInt_cd, hInt_eq⟩ :=
    contDiffOn_integral_of_dominated_iteratedFDeriv m hG_cd hG_meas
    hB_int hG_bd
  refine ⟨hInt_cd, ?_⟩
  have hInt_diff_eq : ∀ u ∈ ball 0 ρ,
      iteratedFDeriv ℝ m (fun v ↦ ∫ w, G_Vhat w v) u -
        iteratedFDeriv ℝ m (fun v ↦ ∫ w, G_Vhat w v) 0 =
      ∫ w, iteratedFDeriv ℝ m (G_Vhat w) u -
        iteratedFDeriv ℝ m (G_Vhat w) 0 := fun u hu ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
    rw [hInt_eq m le_rfl u hu, hInt_eq m le_rfl 0 h0]
    have hIu : Integrable (fun w ↦ iteratedFDeriv ℝ m (G_Vhat w) u) volume :=
      (hB_int m le_rfl).mono' (hG_meas m le_rfl u hu) ((hG_bd m le_rfl).mono fun w hw ↦ hw u hu)
    have hI0 : Integrable (fun w ↦ iteratedFDeriv ℝ m (G_Vhat w) 0) volume :=
      (hB_int m le_rfl).mono' (hG_meas m le_rfl 0 h0) ((hG_bd m le_rfl).mono fun w hw ↦ hw 0 h0)
    exact (integral_sub hIu hI0).symm
  refine ⟨?_, ?_⟩
  · intro M_bd hM_bd_nn a s hs0 hs hM_bd
    have hs_rho : |s| < ρ := hs.trans_lt (by dsimp [ρ]; linarith)
    have hs_mem : s • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
      exact hs_rho
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
    rw [hInt_diff_eq _ hs_mem, ← integral_smul]
    set C_pt : ℝ := M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)
    have hC_pt_nn : 0 ≤ C_pt := by positivity
    have hpt : ∀ w : Config N,
        ‖s⁻¹ • (iteratedFDeriv ℝ m (G_Vhat w) (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (G_Vhat w) 0)‖ ≤
          nearYukawaKernel lam (4 * δ) w * |coulombPotentialWithout R Z i (z - w)| * C_pt :=
      fun w ↦ by
        by_cases hw : ‖w‖ < 4 * δ
        · rw [hG_m_eq w hw hs_mem le_rfl, hG_m_eq w hw h0 le_rfl, ← smul_sub, ← map_sub,
            smul_comm s⁻¹ (nearYukawaKernel lam (4 * δ) w), ← map_smul, norm_smul,
            Real.norm_of_nonneg (nearYukawaKernel_nonneg _ _ _)]
          refine (mul_le_mul_of_nonneg_left
            (((mulComplexCLM m _).le_opNorm _).trans
              (mul_le_mul ((norm_mulComplexCLM_le m _).trans (by
                rw [Complex.norm_real, Real.norm_eq_abs])) (hM_bd w hw) (norm_nonneg _)
                (abs_nonneg _))) (nearYukawaKernel_nonneg _ _ _)).trans_eq
            (by dsimp [C_pt]; ring)
        · push Not at hw
          have hzero : ∀ v ∈ ball 0 ρ, iteratedFDeriv ℝ m (G_Vhat w) v = 0 := fun v hv ↦ by
            have hev : EventuallyEq (𝓝 v) (G_Vhat w) 0 :=
              Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) fun v' _ ↦ by
                simp [G_Vhat, nearYukawaKernel_eq_zero_of_norm_ge (by positivity : 0 < 4 * δ) hw]
            rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
          rw [hzero _ hs_mem, hzero 0 h0, sub_zero, smul_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (nearYukawaKernel_nonneg _ _ _) (abs_nonneg _)) hC_pt_nn
    refine (norm_integral_le_of_norm_le (hnear_V_int.mul_const C_pt) (ae_of_all _ hpt)).trans ?_
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right hnear_V_le hC_pt_nn).trans_eq (by dsimp [C_pt]; ring)
  · intro D_osc ε hD_osc_nn hε hε_le hD_osc a s₁ s₂ hs₁0 hs₂0 hs₁ hs₂
    have hs₁_rho : |s₁| < ρ := hs₁.trans_lt (by dsimp [ρ]; nlinarith [hz, hε_le])
    have hs₂_rho : |s₂| < ρ := hs₂.trans_lt (by dsimp [ρ]; nlinarith [hz, hε_le])
    have hs₁_mem : s₁ • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
      exact hs₁_rho
    have hs₂_mem : s₂ • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
      exact hs₂_rho
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
    have hint1 : Integrable (fun w ↦ s₁⁻¹ • (iteratedFDeriv ℝ m (G_Vhat w)
          (s₁ • EuclideanSpace.single a 1) - iteratedFDeriv ℝ m (G_Vhat w) 0)) volume :=
      ((hB_int m le_rfl).mono' (hG_meas m le_rfl _ hs₁_mem)
        ((hG_bd m le_rfl).mono fun w hw ↦ hw _ hs₁_mem)).sub
        ((hB_int m le_rfl).mono' (hG_meas m le_rfl 0 h0)
          ((hG_bd m le_rfl).mono fun w hw ↦ hw 0 h0)) |>.smul s₁⁻¹
    have hint2 : Integrable (fun w ↦ s₂⁻¹ • (iteratedFDeriv ℝ m (G_Vhat w)
          (s₂ • EuclideanSpace.single a 1) - iteratedFDeriv ℝ m (G_Vhat w) 0)) volume :=
      ((hB_int m le_rfl).mono' (hG_meas m le_rfl _ hs₂_mem)
        ((hG_bd m le_rfl).mono fun w hw ↦ hw _ hs₂_mem)).sub
        ((hB_int m le_rfl).mono' (hG_meas m le_rfl 0 h0)
          ((hG_bd m le_rfl).mono fun w hw ↦ hw 0 h0)) |>.smul s₂⁻¹
    rw [hInt_diff_eq _ hs₁_mem, hInt_diff_eq _ hs₂_mem, ← integral_smul, ← integral_smul,
      ← integral_sub hint1 hint2]
    set C_osc : ℝ := D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)
    have hC_osc_nn : 0 ≤ C_osc := by positivity
    have hpt : ∀ w : Config N,
        ‖s₁⁻¹ • (iteratedFDeriv ℝ m (G_Vhat w) (s₁ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (G_Vhat w) 0) -
          s₂⁻¹ • (iteratedFDeriv ℝ m (G_Vhat w) (s₂ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (G_Vhat w) 0)‖ ≤
          nearYukawaKernel lam (4 * δ) w * |coulombPotentialWithout R Z i (z - w)| * C_osc :=
      fun w ↦ by
        by_cases hw : ‖w‖ < 4 * δ
        · rw [hG_m_eq w hw hs₁_mem le_rfl, hG_m_eq w hw hs₂_mem le_rfl, hG_m_eq w hw h0 le_rfl,
            ← smul_sub, smul_comm s₁⁻¹ (nearYukawaKernel lam (4 * δ) w),
            ← smul_sub, smul_comm s₂⁻¹ (nearYukawaKernel lam (4 * δ) w),
            ← smul_sub, norm_smul, Real.norm_of_nonneg (nearYukawaKernel_nonneg _ _ _)]
          simp only [← (mulComplexCLM m _).map_sub, ← (mulComplexCLM m _).map_smul]
          refine (mul_le_mul_of_nonneg_left
            (((mulComplexCLM m _).le_opNorm _).trans
              (mul_le_mul ((norm_mulComplexCLM_le m _).trans (by
                rw [Complex.norm_real, Real.norm_eq_abs]))
                (hD_osc w hw a hs₁0 hs₂0 hs₁ hs₂) (norm_nonneg _) (abs_nonneg _)))
            (nearYukawaKernel_nonneg _ _ _)).trans_eq (by dsimp [C_osc]; ring)
        · push Not at hw
          have hzero : ∀ v ∈ ball 0 ρ, iteratedFDeriv ℝ m (G_Vhat w) v = 0 := fun v hv ↦ by
            have hev : EventuallyEq (𝓝 v) (G_Vhat w) 0 :=
              Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) fun v' _ ↦ by
                simp [G_Vhat, nearYukawaKernel_eq_zero_of_norm_ge (by positivity : 0 < 4 * δ) hw]
            rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
          rw [hzero _ hs₁_mem, hzero _ hs₂_mem, hzero 0 h0]
          simp only [smul_zero, sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (nearYukawaKernel_nonneg _ _ _) (abs_nonneg _)) hC_osc_nn
    refine (norm_integral_le_of_norm_le (hnear_V_int.mul_const C_osc) (ae_of_all _ hpt)).trans ?_
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right hnear_V_le hC_osc_nn).trans_eq (by dsimp [C_osc]; ring)

end NearPotentialVhat

end CoulombEigenfunction

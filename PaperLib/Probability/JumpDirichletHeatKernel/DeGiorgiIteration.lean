module

public import PaperLib.Probability.JumpDirichletHeatKernel.BombieriGiusti
public import PaperLib.Probability.JumpDirichletHeatKernel.DeGiorgiStep
public import PaperLib.Probability.JumpDirichletHeatKernel.TailCaccioppoli

/-!
# Shifted De Giorgi $L^{1/2} \to L^\infty$ Iteration

Combines the shifted De Giorgi one-step recurrence (`degiorgi_one_step`), the jump-tail $L^1$
estimate (`caccioppoli_tail_l1_bound`), the De Giorgi geometric convergence lemma
(`degiorgi_iteration_tendsto_zero`), and the Giaquinta absorption lemma
(`exists_giaquinta_absorption`) to prove `ProbabilityTheory.steklov_sup_le_lhalf` on
`harnackCylinderMinus gp`:
$$\sup_{Q_-(s)} (u_h + \varepsilon) \le \left(\frac{C_{1/2}}{(s' - s)^{\kappa_{1/2}}}\right)^2
\left(\fint_{Q_-(s')} \sqrt{u_h + \varepsilon}\right)^2$$
uniformly for $1/2 \le s < s' \le 1$, $R > 0$, $h > 0$, and $\varepsilon > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Contraction on a Cylinder Pair -/

section DeGiorgiCore

private lemma sq_le_sqrt_cube_mul_sqrt {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    x ^ 2 ≤ Real.sqrt M ^ 3 * Real.sqrt x := by
  have h1 : Real.sqrt x ≤ Real.sqrt M := Real.sqrt_le_sqrt hxM
  have hcube : Real.sqrt x ^ 3 ≤ Real.sqrt M ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg x) h1 3
  calc x ^ 2 = (Real.sqrt x ^ 2) ^ 2 := by rw [Real.sq_sqrt hx]
    _ = Real.sqrt x ^ 3 * Real.sqrt x := by ring
    _ ≤ Real.sqrt M ^ 3 * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hcube (Real.sqrt_nonneg x)

private lemma degiorgi_y0_algebra {C_base B_DG bPlus δ M A γ : ℝ}
    (hC_base_pos : 0 < C_base) (hB_pos : 0 < B_DG) (hbp_pos : 0 < bPlus)
    (hδ_pos : 0 < δ) (hM : 0 < M) (hA_pos : 0 < A) (hγ_pos : 0 < γ) :
    let p_M : ℝ := (1 + 5 * γ / 2) / (1 + 3 * γ)
    let p_A : ℝ := (γ / 2) / (1 + 3 * γ)
    let C_K : ℝ := (C_base * B_DG ^ (1 / γ) * bPlus ^ γ) ^ (1 / (1 + 3 * γ))
    let e_δ : ℝ := 2 * (1 + γ) / (1 + 3 * γ)
    let K : ℝ := C_K * δ ^ (-e_δ) * M ^ p_M * (A ^ 2) ^ p_A
    let C_n0 : ℝ := C_base * δ ^ (-2 * (1 + γ)) * M ^ (1 + γ) * K ^ (-(1 + 3 * γ))
    bPlus * Real.sqrt M ^ 3 * A = C_n0 ^ (-(1 / γ)) * B_DG ^ (-(1 / γ ^ 2)) := by
  intro p_M p_A C_K e_δ K C_n0
  have hC_K_pos : 0 < C_K :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos hC_base_pos (Real.rpow_pos_of_pos hB_pos _))
      (Real.rpow_pos_of_pos hbp_pos _)) _
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hC_n0_pos : 0 < C_n0 := by dsimp only [C_n0]; positivity
  have hK_pow : K ^ (1 + 3 * γ) =
      C_base * B_DG ^ (1 / γ) * bPlus ^ γ * δ ^ (-2 * (1 + γ)) *
        M ^ (1 + 5 * γ / 2) * A ^ γ := by
    have h13 : (1 + 3 * γ) ≠ 0 := by linarith
    dsimp only [K, C_K, e_δ, p_M, p_A]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hδ_pos.le,
      ← Real.rpow_mul hM.le, ← Real.rpow_mul (sq_nonneg A),
      one_div_mul_cancel h13, Real.rpow_one,
      show -(2 * (1 + γ) / (1 + 3 * γ)) * (1 + 3 * γ) = -2 * (1 + γ) by
        field_simp [h13],
      div_mul_cancel₀ _ h13, div_mul_cancel₀ _ h13,
      ← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le,
      show ((2 : ℕ) : ℝ) * (γ / 2) = γ by push_cast; ring]
  have hprod_eq : C_n0 * B_DG ^ (1 / γ) * (bPlus * Real.sqrt M ^ 3 * A) ^ γ = 1 := by
    have hsqrt3 : Real.sqrt M ^ 3 = M ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hM.le]
      norm_num
    rw [hsqrt3, Real.mul_rpow (mul_nonneg hbp_pos.le (Real.rpow_nonneg hM.le _))
      hA_pos.le, Real.mul_rpow hbp_pos.le (Real.rpow_nonneg hM.le _),
      ← Real.rpow_mul hM.le]
    dsimp only [C_n0]
    have hM_comb : M ^ (1 + γ) * M ^ (3 / 2 * γ) = M ^ (1 + 5 * γ / 2) := by
      rw [← Real.rpow_add hM]; congr 1; ring
    calc C_base * δ ^ (-2 * (1 + γ)) * M ^ (1 + γ) * K ^ (-(1 + 3 * γ)) *
          B_DG ^ (1 / γ) * (bPlus ^ γ * M ^ (3 / 2 * γ) * A ^ γ)
        = (C_base * B_DG ^ (1 / γ) * bPlus ^ γ * δ ^ (-2 * (1 + γ)) *
            (M ^ (1 + γ) * M ^ (3 / 2 * γ)) * A ^ γ) * K ^ (-(1 + 3 * γ)) := by ring
      _ = K ^ (1 + 3 * γ) * K ^ (-(1 + 3 * γ)) := by rw [hM_comb, hK_pow]
      _ = 1 := by rw [← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero]
  have hpos_L : 0 < bPlus * Real.sqrt M ^ 3 * A :=
    mul_pos (mul_pos hbp_pos (pow_pos (Real.sqrt_pos.mpr hM) 3)) hA_pos
  have hpow1 := congr_arg (fun x : ℝ ↦ x ^ (1 / γ)) hprod_eq
  rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC_n0_pos.le (by positivity),
    ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hpos_L.le,
    mul_one_div_cancel hγ_pos.ne', Real.rpow_one,
    show 1 / γ * (1 / γ) = 1 / γ ^ 2 by ring] at hpow1
  have hinv := congr_arg (fun x : ℝ ↦
    C_n0 ^ (-(1 / γ)) * B_DG ^ (-(1 / γ ^ 2)) * x) hpow1
  rw [mul_one] at hinv
  have hcancel : C_n0 ^ (-(1 / γ)) * B_DG ^ (-(1 / γ ^ 2)) *
      (C_n0 ^ (1 / γ) * B_DG ^ (1 / γ ^ 2) * (bPlus * Real.sqrt M ^ 3 * A)) =
      bPlus * Real.sqrt M ^ 3 * A := by
    calc C_n0 ^ (-(1 / γ)) * B_DG ^ (-(1 / γ ^ 2)) *
          (C_n0 ^ (1 / γ) * B_DG ^ (1 / γ ^ 2) * (bPlus * Real.sqrt M ^ 3 * A))
        = (C_n0 ^ (-(1 / γ)) * C_n0 ^ (1 / γ)) *
          (B_DG ^ (-(1 / γ ^ 2)) * B_DG ^ (1 / γ ^ 2)) *
          (bPlus * Real.sqrt M ^ 3 * A) := by ring
      _ = 1 * 1 * (bPlus * Real.sqrt M ^ 3 * A) := by
          rw [← Real.rpow_add hC_n0_pos, neg_add_cancel, Real.rpow_zero,
            ← Real.rpow_add hB_pos, neg_add_cancel, Real.rpow_zero]
      _ = bPlus * Real.sqrt M ^ 3 * A := by ring
  rw [hcancel] at hinv
  exact hinv

private lemma degiorgi_tail_absorption {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) (gp : HarnackParams)
    {C_ujs C_T : ℝ} (hC_ujs : 1 ≤ C_ujs) (hC_T : 0 < C_T)
    (hTail : ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R_mid R : ℝ},
        0 < R_mid → R_mid < R → Metric.ball x₀ R ⊆ D →
        ∀ {s₀ h t₀ t₂ t₂' ε M : ℝ},
          0 ≤ s₀ → 0 < h → 0 < t₀ → t₀ ≤ t₂ → t₂ < t₂' → 0 < ε → 0 < M →
          ∀ {x_star : EuclideanSpace ℝ (Fin d)}, x_star ∈ D →
          (∀ t ∈ Icc t₀ t₂, ∀ x ∈ Metric.ball x₀ R_mid,
            steklovHeatKernel pD D s₀ x_star h t x + ε ≤ M) →
          ∫ t in Icc t₀ t₂,
            ujsTail β α ψp κ x₀ R_mid R
              (fun x ↦ steklovHeatKernel pD D s₀ x_star h t x + ε) ≤
            C_T * Real.sqrt M * (R / R_mid) ^ d *
              ((t₂' - t₂)⁻¹ + (stableLikeScale β α ((R - R_mid) / 2))⁻¹) *
              ∫ t in Icc t₀ t₂', (volume.real (Metric.ball x₀ R))⁻¹ *
                ∫ x in Metric.ball x₀ R,
                  Real.sqrt (steklovHeatKernel pD D s₀ x_star h t x + ε))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R s₀ h ε : ℝ}
    (hR : 0 < R) (hball : Metric.ball x₀ R ⊆ D) (hs₀ : 0 ≤ s₀) (hh : 0 < h) (hε : 0 < ε)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    {u u' M : ℝ} (hu : (1 / 2 : ℝ) ≤ u) (huu' : u < u') (hu' : u' ≤ 1) (hM : 0 < M)
    (hw_le : ∀ z ∈ harnackCylinderMinus gp β α x₀ R u',
      steklovHeatKernel pD D s₀ x_star h z.1 z.2 + ε ≤ M)
    (hsqrt_int_Q' : IntegrableOn (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (steklovHeatKernel pD D s₀ x_star h y.1 y.2 + ε))
      (harnackCylinderMinus gp β α x₀ R u') (volume.prod volume))
    (hA_pos : 0 < ((volume.prod volume).real (harnackCylinderMinus gp β α x₀ R u'))⁻¹ *
      ∫ y in harnackCylinderMinus gp β α x₀ R u',
        Real.sqrt (steklovHeatKernel pD D s₀ x_star h y.1 y.2 + ε) ∂(volume.prod volume)) :
    let Q := harnackCylinderMinus gp β α x₀ R
    let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      steklovHeatKernel pD D s₀ x_star h t x + ε
    let τ : ℝ := stableLikeScale β α R
    let u_mid : ℝ := (u + u') / 2
    let R_in : ℝ := gp.rad u_mid * R
    let R_tail : ℝ := gp.rad u' * R
    let R_mid : ℝ := (R_in + R_tail) / 2
    let C_H : ℝ := C_ujs * C_T * ((2 * gp.rHi / (1 - gp.δ)) * (gp.rHi / gp.δ)) ^ d *
      ((2 * gp.γt)⁻¹ + (8 / (1 - gp.δ)) ^ 2) * gp.bPlus
    let A : ℝ := ((volume.prod volume).real (Q u'))⁻¹ *
      ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)
    (∫ t' in gp.aMinus u_mid * τ..gp.bMinus u * τ,
      C_ujs * (R_tail / (R_tail - R_in)) ^ d *
        ujsTail β α ψp κ x₀ R_mid R_tail (fun x ↦ w t' x)) ≤
      (1 / 4 : ℝ) * M + C_H ^ 2 * A ^ 2 / (u' - u) ^ (2 * ((d : ℝ) + 2)) := by
  intro Q w τ u_mid R_in R_tail R_mid C_H A
  have hadm := hsys.admissible
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  have h1mδ : 0 < 1 - gp.δ := sub_pos.mpr gp.hδ₁
  let δ : ℝ := u' - u
  let a : ℝ → ℝ := fun s ↦ gp.aMinus s * τ
  let b : ℝ → ℝ := fun s ↦ gp.bMinus s * τ
  have hτ_pos : 0 < τ := stableLikeScale_pos β α hR
  have hδ_pos : 0 < δ := sub_pos.mpr huu'
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hmid_lt : u_mid < u' := by dsimp only [u_mid]; linarith
  have hu_lt_mid : u < u_mid := by dsimp only [u_mid]; linarith
  have hu'_ge : (1 / 2 : ℝ) ≤ u' := hu.trans huu'.le
  have hmid_ge : (1 / 2 : ℝ) ≤ u_mid := hu.trans hu_lt_mid.le
  have ha_mono : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → a s₂ ≤ a s₁ := fun s₁ s₂ hs12 ↦
    mul_le_mul_of_nonneg_right (gp.aMinus_antitone hs12) hτ_pos.le
  have ha1_pos : 0 < a 1 := mul_pos gp.aMinus_one_pos hτ_pos
  have ha'_pos : 0 < a u' := ha1_pos.trans_le (ha_mono u' 1 hu')
  have ha_mid_pos : 0 < a u_mid := ha'_pos.trans_le (ha_mono u_mid u' hmid_lt.le)
  have hR₀_lt_R : gp.rHi * R < R := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right gp.rHi_lt_one hR
  have hRtail_lt_R : R_tail < R :=
    (mul_le_mul_of_nonneg_right (gp.rad_le_rHi hu') hR.le).trans_lt hR₀_lt_R
  have hR_in_pos : 0 < R_in := mul_pos (gp.rad_pos hmid_ge) hR
  have hRinR : R_in < R_tail := mul_lt_mul_of_pos_right (gp.rad_strictMono hmid_lt) hR
  have hR_tail_pos : 0 < R_tail := hR_in_pos.trans hRinR
  have hR_mid_pos : 0 < R_mid := by dsimp only [R_mid]; linarith
  have hR_mid_lt : R_mid < R_tail := by dsimp only [R_mid]; linarith
  have hball_tail : Metric.ball x₀ R_tail ⊆ D :=
    (Metric.ball_subset_ball hRtail_lt_R.le).trans hball
  have hau_lt_bu : a u < b u := by
    have h1 : 0 < (gp.bMinus u - gp.aMinus u) * τ :=
      mul_pos (lt_of_lt_of_le (mul_pos zero_lt_two gp.γt_pos) (gp.bMinus_sub_aMinus_ge hu)) hτ_pos
    dsimp only [a, b]; linarith [show (gp.bMinus u - gp.aMinus u) * τ =
      gp.bMinus u * τ - gp.aMinus u * τ by ring]
  have hab : a u_mid ≤ b u := (ha_mono u u_mid hu_lt_mid.le).trans hau_lt_bu.le
  have hbu_sub : b u' - b u = 2 * gp.γt * δ * τ := by
    dsimp only [b, δ]
    rw [show gp.bMinus u' * τ - gp.bMinus u * τ = (gp.bMinus u' - gp.bMinus u) * τ by ring,
      gp.bMinus_sub]
  have hbu_lt : b u < b u' := by
    have : 0 < b u' - b u := by
      rw [hbu_sub]
      exact mul_pos (mul_pos (mul_pos zero_lt_two gp.γt_pos) hδ_pos) hτ_pos
    linarith
  have hw_mid : ∀ t ∈ Icc (a u_mid) (b u), ∀ x ∈ Metric.ball x₀ R_mid, w t x ≤ M :=
    fun t ht' x hx ↦ hw_le (t, x)
      ⟨⟨(ha_mono u_mid u' hmid_lt.le).trans ht'.1, ht'.2.trans hbu_lt.le⟩,
        Metric.ball_subset_ball hR_mid_lt.le hx⟩
  have htail_raw := hTail hD hR_mid_pos hR_mid_lt hball_tail hs₀ hh ha_mid_pos hab hbu_lt hε hM
    hx_star hw_mid
  have hH_eq : (∫ t' in a u_mid..b u, C_ujs * (R_tail / (R_tail - R_in)) ^ d *
      ujsTail β α ψp κ x₀ R_mid R_tail (fun x ↦ w t' x)) =
      C_ujs * (R_tail / (R_tail - R_in)) ^ d *
      ∫ t in Icc (a u_mid) (b u), ujsTail β α ψp κ x₀ R_mid R_tail (fun x ↦ w t x) := by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      integral_const_mul]
  have hRsub : R_tail - R_in = ((1 - gp.δ) / 2) * δ * R := by
    dsimp only [R_tail, R_in, u_mid, δ]
    rw [show gp.rad u' * R - gp.rad ((u + u') / 2) * R =
      (gp.rad u' - gp.rad ((u + u') / 2)) * R by ring, gp.rad_sub]
    ring
  have hRratio1 : R_tail / (R_tail - R_in) ≤ (2 * gp.rHi / (1 - gp.δ)) / δ := by
    rw [hRsub]
    have hRt_le : R_tail ≤ gp.rHi * R := mul_le_mul_of_nonneg_right (gp.rad_le_rHi hu') hR.le
    calc R_tail / (((1 - gp.δ) / 2) * δ * R)
        ≤ (gp.rHi * R) / (((1 - gp.δ) / 2) * δ * R) :=
          div_le_div_of_nonneg_right hRt_le (by positivity)
      _ = (2 * gp.rHi / (1 - gp.δ)) / δ := by field_simp [hR.ne', hδ_pos.ne', h1mδ.ne']
  have hRratio2 : R_tail / R_mid ≤ gp.rHi / gp.δ := by
    have hRt_le : R_tail ≤ gp.rHi * R := mul_le_mul_of_nonneg_right (gp.rad_le_rHi hu') hR.le
    have hRm_ge : gp.δ * R ≤ R_mid := by
      have h1 : gp.δ * R ≤ R_in := mul_le_mul_of_nonneg_right (gp.rad_ge_δ hmid_ge) hR.le
      dsimp only [R_mid]; linarith
    calc R_tail / R_mid ≤ (gp.rHi * R) / (gp.δ * R) :=
          div_le_div₀ (mul_nonneg gp.rHi_pos.le hR.le) hRt_le (mul_pos gp.hδ₀ hR) hRm_ge
      _ = gp.rHi / gp.δ := by field_simp [hR.ne', gp.hδ₀.ne']
  have hδ_inv : δ⁻¹ ≤ δ ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hδ_pos.le, Real.rpow_two, inv_le_inv₀ hδ_pos (sq_pos_of_pos hδ_pos)]
    simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.le
  have hdt_tail : (b u' - b u)⁻¹ ≤ (2 * gp.γt)⁻¹ * δ ^ (-2 : ℝ) * τ⁻¹ := by
    rw [hbu_sub, show (2 * gp.γt * δ * τ)⁻¹ = (2 * gp.γt)⁻¹ * δ⁻¹ * τ⁻¹ by
      field_simp [gp.γt_pos.ne', hδ_pos.ne', hτ_pos.ne']]
    have h1 : 0 ≤ (2 * gp.γt)⁻¹ := inv_nonneg.mpr (mul_pos zero_lt_two gp.γt_pos).le
    gcongr
  have hrad_eq : (R_tail - R_mid) / 2 = ((1 - gp.δ) / 8) * δ * R := by
    have : R_tail - R_mid = (R_tail - R_in) / 2 := by dsimp only [R_mid]; ring
    rw [this, hRsub]; ring
  have hΦ_tail : (stableLikeScale β α ((R_tail - R_mid) / 2))⁻¹ ≤
      (8 / (1 - gp.δ)) ^ 2 * δ ^ (-2 : ℝ) * τ⁻¹ := by
    have hrad_le_R : (R_tail - R_mid) / 2 ≤ R := by
      rw [hrad_eq]
      have h1 : ((1 - gp.δ) / 8) * δ ≤ 1 := by
        have h1d : (1 - gp.δ) / 8 ≤ 1 := by linarith [gp.hδ₀]
        calc ((1 - gp.δ) / 8) * δ ≤ 1 * 1 := by gcongr
          _ = 1 := by norm_num
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hR.le
    have h1 := inv_stableLikeScale_le_of_le β hα₀ hα₂ (by rw [hrad_eq]; positivity) hrad_le_R
    have hr : R / ((R_tail - R_mid) / 2) = (8 / (1 - gp.δ)) * δ⁻¹ := by
      rw [hrad_eq]; field_simp [hR.ne', hδ_pos.ne', h1mδ.ne']
    rw [hr] at h1
    have hsq : ((8 / (1 - gp.δ)) * δ⁻¹) ^ 2 = (8 / (1 - gp.δ)) ^ 2 * δ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hδ_pos.le, Real.rpow_two, ← inv_pow]; ring
    rwa [hsq] at h1
  have hint_sqrt_le : ∫ t in Icc (a u_mid) (b u'), (volume.real (Metric.ball x₀ R_tail))⁻¹ *
      ∫ x in Metric.ball x₀ R_tail, Real.sqrt (w t x) ≤ gp.bPlus * τ * A := by
    have hvol_t_pos : 0 < volume.real (Metric.ball x₀ R_tail) := by
      rw [volume_real_ball_eq d x₀ hR_tail_pos]
      exact mul_pos (pow_pos hR_tail_pos d) (volume_real_unitBall_pos d)
    have ha_sub : Icc (a u_mid) (b u') ⊆ Icc (a u') (b u') :=
      Icc_subset_Icc_left (ha_mono u_mid u' hmid_lt.le)
    rw [integral_const_mul, ← MeasureTheory.setIntegral_prod _
      (hsqrt_int_Q'.mono_set (Set.prod_mono ha_sub Subset.rfl))]
    have hmono := setIntegral_mono_set hsqrt_int_Q'
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
      (Set.prod_mono ha_sub Subset.rfl).eventuallySubset
    have hlen_pos : 0 < gp.bMinus u' - gp.aMinus u' :=
      lt_of_lt_of_le (mul_pos zero_lt_two gp.γt_pos) (gp.bMinus_sub_aMinus_ge hu'_ge)
    have hQ'_eq : (volume.prod volume).real (Q u') =
        (gp.bMinus u' - gp.aMinus u') * τ * volume.real (Metric.ball x₀ R_tail) := by
      dsimp only [Q]
      rw [harnackCylinderMinus_def, volume_prod_Icc_ball_real x₀
        (mul_le_mul_of_nonneg_right (by linarith) hτ_pos.le)]
      ring
    calc (volume.real (Metric.ball x₀ R_tail))⁻¹ *
          ∫ y in Icc (a u_mid) (b u') ×ˢ Metric.ball x₀ R_tail,
            Real.sqrt (w y.1 y.2) ∂(volume.prod volume)
        ≤ (volume.real (Metric.ball x₀ R_tail))⁻¹ *
          ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hvol_t_pos.le)
      _ = ((gp.bMinus u' - gp.aMinus u') * τ) * A := by
          dsimp only [A]; rw [hQ'_eq]
          field_simp [hvol_t_pos.ne', hτ_pos.ne', hlen_pos.ne']
      _ ≤ (gp.bPlus * τ) * A :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (gp.bMinus_sub_aMinus_le hu') hτ_pos.le) hA_pos.le
      _ = gp.bPlus * τ * A := by ring
  have hH_le_prod : (∫ t' in a u_mid..b u, C_ujs * (R_tail / (R_tail - R_in)) ^ d *
      ujsTail β α ψp κ x₀ R_mid R_tail (fun x ↦ w t' x)) ≤
      C_H * δ ^ (-((d : ℝ) + 2)) * Real.sqrt M * A := by
    have hrHi_pos := gp.rHi_pos
    have hδ0 := gp.hδ₀
    have hγt_pos := gp.γt_pos
    have hbp_pos := gp.bPlus_pos
    rw [hH_eq]
    have h1 : (R_tail / (R_tail - R_in)) ^ d ≤
        (2 * gp.rHi / (1 - gp.δ)) ^ d * δ ^ (-(d : ℝ)) := by
      calc (R_tail / (R_tail - R_in)) ^ d ≤ ((2 * gp.rHi / (1 - gp.δ)) / δ) ^ d :=
            pow_le_pow_left₀ (div_nonneg hR_tail_pos.le (sub_pos.mpr hRinR).le) hRratio1 d
        _ = (2 * gp.rHi / (1 - gp.δ)) ^ d * δ ^ (-(d : ℝ)) := by
            rw [div_pow, div_eq_mul_inv, Real.rpow_neg hδ_pos.le, Real.rpow_natCast]
    have h2 : (R_tail / R_mid) ^ d ≤ (gp.rHi / gp.δ) ^ d :=
      pow_le_pow_left₀ (div_nonneg hR_tail_pos.le hR_mid_pos.le) hRratio2 d
    have h3 : (b u' - b u)⁻¹ + (stableLikeScale β α ((R_tail - R_mid) / 2))⁻¹ ≤
        ((2 * gp.γt)⁻¹ + (8 / (1 - gp.δ)) ^ 2) * δ ^ (-2 : ℝ) * τ⁻¹ := by
      linarith [show ((2 * gp.γt)⁻¹ + (8 / (1 - gp.δ)) ^ 2) * δ ^ (-2 : ℝ) * τ⁻¹ =
        (2 * gp.γt)⁻¹ * δ ^ (-2 : ℝ) * τ⁻¹ + (8 / (1 - gp.δ)) ^ 2 * δ ^ (-2 : ℝ) * τ⁻¹ by ring]
    have h4 : C_T * Real.sqrt M * (R_tail / R_mid) ^ d *
          ((b u' - b u)⁻¹ + (stableLikeScale β α ((R_tail - R_mid) / 2))⁻¹) *
          (∫ t in Icc (a u_mid) (b u'), (volume.real (Metric.ball x₀ R_tail))⁻¹ *
            ∫ x in Metric.ball x₀ R_tail, Real.sqrt (w t x)) ≤
        C_T * Real.sqrt M * (gp.rHi / gp.δ) ^ d *
          (((2 * gp.γt)⁻¹ + (8 / (1 - gp.δ)) ^ 2) * δ ^ (-2 : ℝ) * τ⁻¹) *
          (gp.bPlus * τ * A) := by
      refine mul_le_mul ?_ hint_sqrt_le
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
            (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ Real.sqrt_nonneg _))
        (by positivity)
      refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
        (add_nonneg (inv_nonneg.mpr (sub_pos.mpr hbu_lt).le)
          (inv_nonneg.mpr (stableLikeScale_pos β α (by rw [hrad_eq]; positivity)).le))
        (by positivity)
    have h5 := mul_le_mul_of_nonneg_left (htail_raw.trans h4)
      (mul_nonneg (zero_le_one.trans hC_ujs) (pow_nonneg (div_nonneg hR_tail_pos.le
        (sub_pos.mpr hRinR).le) d))
    have h6 : C_ujs * (R_tail / (R_tail - R_in)) ^ d *
        (C_T * Real.sqrt M * (gp.rHi / gp.δ) ^ d *
          (((2 * gp.γt)⁻¹ + (8 / (1 - gp.δ)) ^ 2) * δ ^ (-2 : ℝ) * τ⁻¹) *
          (gp.bPlus * τ * A)) ≤
        C_ujs * ((2 * gp.rHi / (1 - gp.δ)) ^ d * δ ^ (-(d : ℝ))) *
        (C_T * Real.sqrt M * (gp.rHi / gp.δ) ^ d *
          (((2 * gp.γt)⁻¹ + (8 / (1 - gp.δ)) ^ 2) * δ ^ (-2 : ℝ) * τ⁻¹) *
          (gp.bPlus * τ * A)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hC_ujs)) (by positivity)
    refine (h5.trans h6).trans_eq ?_
    have hpow_comb : (2 * gp.rHi / (1 - gp.δ)) ^ d * (gp.rHi / gp.δ) ^ d =
        ((2 * gp.rHi / (1 - gp.δ)) * (gp.rHi / gp.δ)) ^ d := (mul_pow _ _ d).symm
    have hδd2 : δ ^ (-(d : ℝ)) * δ ^ (-2 : ℝ) = δ ^ (-((d : ℝ) + 2)) := by
      rw [← Real.rpow_add hδ_pos]; congr 1; ring
    dsimp only [C_H]
    calc C_ujs * ((2 * gp.rHi / (1 - gp.δ)) ^ d * δ ^ (-(d : ℝ))) *
          (C_T * Real.sqrt M * (gp.rHi / gp.δ) ^ d *
            (((2 * gp.γt)⁻¹ + (8 / (1 - gp.δ)) ^ 2) * δ ^ (-2 : ℝ) * τ⁻¹) *
            (gp.bPlus * τ * A))
        = C_ujs * C_T * ((2 * gp.rHi / (1 - gp.δ)) ^ d * (gp.rHi / gp.δ) ^ d) *
            ((2 * gp.γt)⁻¹ + (8 / (1 - gp.δ)) ^ 2) * gp.bPlus *
            (δ ^ (-(d : ℝ)) * δ ^ (-2 : ℝ)) * Real.sqrt M * A * (τ⁻¹ * τ) := by ring
      _ = C_ujs * C_T * ((2 * gp.rHi / (1 - gp.δ)) * (gp.rHi / gp.δ)) ^ d *
            ((2 * gp.γt)⁻¹ + (8 / (1 - gp.δ)) ^ 2) * gp.bPlus *
            δ ^ (-((d : ℝ) + 2)) * Real.sqrt M * A := by
          rw [hpow_comb, hδd2, inv_mul_cancel₀ hτ_pos.ne', mul_one]
  have hsq : 0 ≤ (Real.sqrt M / 2 - C_H * δ ^ (-((d : ℝ) + 2)) * A) ^ 2 := sq_nonneg _
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have hδ2 : (δ ^ (-((d : ℝ) + 2))) ^ 2 = (δ ^ (2 * ((d : ℝ) + 2)))⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ_pos.le,
      show -((d : ℝ) + 2) * (2 : ℕ) = -(2 * ((d : ℝ) + 2)) by push_cast; ring,
      Real.rpow_neg hδ_pos.le]
  have ham : C_H * δ ^ (-((d : ℝ) + 2)) * Real.sqrt M * A ≤
      (1 / 4 : ℝ) * M + C_H ^ 2 * A ^ 2 / δ ^ (2 * ((d : ℝ) + 2)) := by
    rw [div_eq_mul_inv (C_H ^ 2 * A ^ 2), ← hδ2]
    have hexp : (Real.sqrt M / 2 - C_H * δ ^ (-((d : ℝ) + 2)) * A) ^ 2 =
        (1 / 4 : ℝ) * Real.sqrt M ^ 2 +
          C_H ^ 2 * A ^ 2 * (δ ^ (-((d : ℝ) + 2))) ^ 2 -
          C_H * δ ^ (-((d : ℝ) + 2)) * Real.sqrt M * A := by ring
    rw [hsqM] at hexp
    linarith
  exact hH_le_prod.trans ham

/-- Given $1/2 \le u < u' \le 1$, bounds $u_h + \varepsilon$ on $Q_-(u)$ in terms of
$\frac{1}{2} \sup_{Q_-(u')} (u_h + \varepsilon)$ plus the squared $L^{1/2}$ average. -/
private lemma degiorgi_contraction_on_pair {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) (gp : HarnackParams) :
    ∃ C_abs > (0 : ℝ), ∃ κ_half > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
        ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R s₀ h ε : ℝ},
          0 < R → Metric.ball x₀ R ⊆ D → 0 ≤ s₀ → 0 < h → 0 < ε →
          ∀ {x_star : EuclideanSpace ℝ (Fin d)}, x_star ∈ D →
          ∀ {u u' M : ℝ}, (1 / 2 : ℝ) ≤ u → u < u' → u' ≤ 1 → 0 < M →
          (∀ z ∈ harnackCylinderMinus gp β α x₀ R u',
            steklovHeatKernel pD D s₀ x_star h z.1 z.2 + ε ≤ M) →
          let Q := harnackCylinderMinus gp β α x₀ R
          let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
            steklovHeatKernel pD D s₀ x_star h t x + ε
          ∀ z ∈ Q u,
            w z.1 z.2 ≤ (1 / 2 : ℝ) * M +
              C_abs *
                (((volume.prod volume).real (Q u'))⁻¹ *
                  ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)) ^ 2 /
                (u' - u) ^ κ_half := by
  have hadm := hsys.admissible
  have hα₀ := hadm.alpha_pos
  have h1mδ : 0 < 1 - gp.δ := sub_pos.mpr gp.hδ₁
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h0 ↦ by
    have := hadm.nontrivial_space; subst h0
    exact not_subsingleton (EuclideanSpace ℝ (Fin 0)) inferInstance)
  obtain ⟨C_ujs, hC_ujs, C_DG, hC_DG, hDG⟩ := caccioppoli_shifted_degiorgi hsys
  obtain ⟨C_PS, hC_PS, hPS⟩ := exists_parabolic_sobolev hadm
  obtain ⟨C_T, hC_T, hTail⟩ := caccioppoli_tail_l1_bound hsys
  let γ : ℝ := (α / 2) / (d : ℝ)
  have hγ_pos : 0 < γ := div_pos (half_pos hα₀) (by linarith)
  let C_R : ℝ := C_DG * (2 / gp.γt + 5 * (8 / (1 - gp.δ)) ^ 2)
  let C_base : ℝ := (1 + gp.bPlus) * C_PS * 4 ^ (2 * γ) * ((gp.rHi / gp.δ) ^ d * C_R) ^ (1 + γ)
  let B_DG : ℝ := 2 ^ (2 * γ) * 8 ^ (1 + γ)
  have hC_R_pos : 0 < C_R := mul_pos hC_DG (add_pos (div_pos zero_lt_two gp.γt_pos)
    (mul_pos (by norm_num) (sq_pos_of_pos (div_pos (by norm_num) h1mδ))))
  have hC_base_pos : 0 < C_base :=
    mul_pos (mul_pos (mul_pos (by linarith [gp.bPlus_pos]) hC_PS)
      (Real.rpow_pos_of_pos (by norm_num) _))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos (div_pos gp.rHi_pos gp.hδ₀) d) hC_R_pos) _)
  have hB_gt1 : 1 < B_DG := by
    dsimp only [B_DG]
    have h1 : (1 : ℝ) < 2 ^ (2 * γ) := Real.one_lt_rpow one_lt_two (by positivity)
    have h2 : (1 : ℝ) < 8 ^ (1 + γ) := Real.one_lt_rpow (by norm_num) (by positivity)
    nlinarith [h1, h2]
  have hB_pos : 0 < B_DG := zero_lt_one.trans hB_gt1
  let p_M : ℝ := (1 + 5 * γ / 2) / (1 + 3 * γ)
  let p_A : ℝ := (γ / 2) / (1 + 3 * γ)
  have hpM_pos : 0 < p_M := by dsimp only [p_M]; positivity
  have hpA_pos : 0 < p_A := by dsimp only [p_A]; positivity
  have hpMA : p_M + p_A = 1 := by
    dsimp only [p_M, p_A]
    have hden : (1 + 3 * γ) ≠ 0 := by linarith
    field_simp [hden]; ring
  let C_K : ℝ := (C_base * B_DG ^ (1 / γ) * gp.bPlus ^ γ) ^ (1 / (1 + 3 * γ))
  have hC_K_pos : 0 < C_K :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos hC_base_pos (Real.rpow_pos_of_pos hB_pos _))
      (Real.rpow_pos_of_pos gp.bPlus_pos _)) _
  let e_δ : ℝ := 2 * (1 + γ) / (1 + 3 * γ)
  let C_K_young : ℝ := 4 ^ (p_M / p_A) * C_K ^ (1 / p_A)
  let C_H : ℝ := C_ujs * C_T * ((2 * gp.rHi / (1 - gp.δ)) * (gp.rHi / gp.δ)) ^ d *
    ((2 * gp.γt)⁻¹ + (8 / (1 - gp.δ)) ^ 2) * gp.bPlus
  have hC_H_pos : 0 < C_H := by
    dsimp only [C_H]
    exact mul_pos (mul_pos (mul_pos (mul_pos (zero_lt_one.trans_le hC_ujs) hC_T)
      (pow_pos (mul_pos (div_pos (mul_pos zero_lt_two gp.rHi_pos) h1mδ)
        (div_pos gp.rHi_pos gp.hδ₀)) d))
      (add_pos (inv_pos.mpr (mul_pos zero_lt_two gp.γt_pos))
        (sq_pos_of_pos (div_pos (by norm_num) h1mδ)))) gp.bPlus_pos
  let κ_half : ℝ := max (4 * (1 + γ) / γ) (2 * ((d : ℝ) + 2))
  have hκ_pos : 0 < κ_half := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_abs : ℝ := C_K_young + C_H ^ 2
  have hC_abs_pos : 0 < C_abs :=
    add_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hC_K_pos _))
      (sq_pos_of_pos hC_H_pos)
  refine ⟨C_abs, hC_abs_pos, κ_half, hκ_pos,
    fun {D} hD {x₀} {R s₀ h ε} hR hball hs₀ hh hε {x_star} hx_star
      {u u' M} hu huu' hu' hM hw_le ↦ ?_⟩
  dsimp only
  let Q := harnackCylinderMinus gp β α x₀ R
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    steklovHeatKernel pD D s₀ x_star h t x + ε
  let τ : ℝ := stableLikeScale β α R
  let R₀ : ℝ := gp.rHi * R
  let δ : ℝ := u' - u
  let u_mid : ℝ := (u + u') / 2
  let R_in : ℝ := gp.rad u_mid * R
  let R_tail : ℝ := gp.rad u' * R
  let R_mid : ℝ := (R_in + R_tail) / 2
  let a : ℝ → ℝ := fun s ↦ gp.aMinus s * τ
  let b : ℝ → ℝ := fun s ↦ gp.bMinus s * τ
  let T : ℝ → ℝ := fun t' ↦ C_ujs * (R_tail / (R_tail - R_in)) ^ d *
    ujsTail β α ψp κ x₀ R_mid R_tail (fun x ↦ w t' x)
  let H₀ : ℝ → ℝ := fun t ↦ ∫ t' in a u_mid..t, T t'
  let A : ℝ := ((volume.prod volume).real (Q u'))⁻¹ *
    ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)
  have hτ_pos : 0 < τ := stableLikeScale_pos β α hR
  have hR₀_pos : 0 < R₀ := mul_pos gp.rHi_pos hR
  have hR₀_lt_R : R₀ < R := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right gp.rHi_lt_one hR
  have hδ_pos : 0 < δ := sub_pos.mpr huu'
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hmid_lt : u_mid < u' := by dsimp only [u_mid]; linarith
  have hu_lt_mid : u < u_mid := by dsimp only [u_mid]; linarith
  have hu'_ge : (1 / 2 : ℝ) ≤ u' := hu.trans huu'.le
  have hmid_ge : (1 / 2 : ℝ) ≤ u_mid := hu.trans hu_lt_mid.le
  have ha_mono : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → a s₂ ≤ a s₁ := fun s₁ s₂ hs12 ↦
    mul_le_mul_of_nonneg_right (gp.aMinus_antitone hs12) hτ_pos.le
  have hb_mono : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → b s₁ ≤ b s₂ := fun s₁ s₂ hs12 ↦
    mul_le_mul_of_nonneg_right (gp.bMinus_mono hs12) hτ_pos.le
  have ha1_pos : 0 < a 1 := mul_pos gp.aMinus_one_pos hτ_pos
  have ha'_pos : 0 < a u' := ha1_pos.trans_le (ha_mono u' 1 hu')
  have ha_mid_pos : 0 < a u_mid := ha'_pos.trans_le (ha_mono u_mid u' hmid_lt.le)
  have hQ'_pos : 0 < (volume.prod volume).real (Q u') :=
    harnackCylinderMinus_measureReal_pos gp β α x₀ hR hu'_ge
  have hRtail_lt_R : R_tail < R :=
    (mul_le_mul_of_nonneg_right (gp.rad_le_rHi hu') hR.le).trans_lt hR₀_lt_R
  have hQ'_sub : Q u' ⊆ Ioi (0 : ℝ) ×ˢ D := fun y hy ↦
    ⟨ha'_pos.trans_le hy.1.1,
      hball (Metric.ball_subset_ball hRtail_lt_R.le hy.2)⟩
  have hsqrt_int_Q' : IntegrableOn (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (w y.1 y.2))
      (Q u') (volume.prod volume) := by
    have hK_sub : Icc (a u') (b u') ×ˢ Metric.closedBall x₀ R_tail ⊆ Ioi (0 : ℝ) ×ˢ D :=
      fun y hy ↦ ⟨ha'_pos.trans_le hy.1.1,
        hball (Metric.closedBall_subset_ball hRtail_lt_R hy.2)⟩
    have hcont : ContinuousOn (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (w y.1 y.2))
        (Icc (a u') (b u') ×ˢ Metric.closedBall x₀ R_tail) :=
      Real.continuous_sqrt.comp_continuousOn
        (((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add
          continuousOn_const)
    exact (integrableOn_prod_and_iterated_of_continuousOn
      (f := fun t x ↦ Real.sqrt (w t x)) hcont).1
  have hA_pos : 0 < A := by
    have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
    have hlb : ∫ _ in Q u', Real.sqrt ε ∂(volume.prod volume) ≤
        ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume) :=
      setIntegral_mono_on (integrableOn_const
        (harnackCylinderMinus_measure_lt_top gp β α x₀ R u').ne) hsqrt_int_Q'
        (harnackCylinderMinus_measurableSet gp β α x₀ R u') fun y hy ↦
        Real.sqrt_le_sqrt (by
          have := steklovHeatKernel_nonneg hpD hs₀ hh (hQ'_sub hy).1 x_star y.2
          dsimp only [w]; linarith)
    rw [setIntegral_const, smul_eq_mul] at hlb
    have h1 : Real.sqrt ε ≤ A := by
      dsimp only [A]
      calc Real.sqrt ε = ((volume.prod volume).real (Q u'))⁻¹ *
            ((volume.prod volume).real (Q u') * Real.sqrt ε) := by field_simp [hQ'_pos.ne']
        _ ≤ ((volume.prod volume).real (Q u'))⁻¹ *
            ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume) :=
            mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hQ'_pos.le)
    exact (Real.sqrt_pos.mpr hε).trans_le h1
  have hR_in_pos : 0 < R_in := mul_pos (gp.rad_pos hmid_ge) hR
  have hRinR : R_in < R_tail := mul_lt_mul_of_pos_right (gp.rad_strictMono hmid_lt) hR
  have hR_mid_pos : 0 < R_mid := by dsimp only [R_mid]; linarith
  have hR_mid_lt : R_mid < R_tail := by dsimp only [R_mid]; linarith
  have hball_tail : Metric.ball x₀ R_tail ⊆ D :=
    (Metric.ball_subset_ball hRtail_lt_R.le).trans hball
  have hT_reg := ujsTail_continuousOn_and_bounds (x₀ := x₀) hsys hD hR_mid_pos hR_mid_lt
    hs₀ hh (half_pos ha_mid_pos) hε.le hx_star
  have hT_cont : ContinuousOn T (Ici (a u_mid / 2)) := continuousOn_const.mul hT_reg.1
  have hT_nn : ∀ t ∈ Ici (a u_mid / 2), 0 ≤ T t := fun t ht' ↦
    mul_nonneg (mul_nonneg (zero_le_one.trans hC_ujs) (pow_nonneg (div_nonneg
      (hR_in_pos.trans hRinR).le (sub_pos.mpr hRinR).le) d)) (hT_reg.2 t ht')
  have hau_lt_bu : a u < b u := by
    have h1 : 0 < (gp.bMinus u - gp.aMinus u) * τ :=
      mul_pos (lt_of_lt_of_le (mul_pos zero_lt_two gp.γt_pos) (gp.bMinus_sub_aMinus_ge hu)) hτ_pos
    dsimp only [a, b]; linarith [show (gp.bMinus u - gp.aMinus u) * τ =
      gp.bMinus u * τ - gp.aMinus u * τ by ring]
  have ham_le_au : a u_mid ≤ a u := ha_mono u u_mid hu_lt_mid.le
  have hab : a u_mid ≤ b u := ham_le_au.trans hau_lt_bu.le
  have hH₀_mono : ∀ t ∈ Icc (a u) (b u), H₀ t ≤ H₀ (b u) := fun t ht' ↦ by
    dsimp only [H₀]
    have ham_le_t : a u_mid ≤ t := ham_le_au.trans ht'.1
    have h1 : IntervalIntegrable T volume (a u_mid) t :=
      (hT_cont.mono fun x hx ↦ Set.mem_Ici.mpr (by
        rw [uIcc_of_le ham_le_t] at hx; linarith [hx.1])).intervalIntegrable
    have h2 : IntervalIntegrable T volume t (b u) :=
      (hT_cont.mono fun x hx ↦ Set.mem_Ici.mpr (by
        rw [uIcc_of_le ht'.2] at hx; linarith [hx.1, ham_le_t])).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hnn : 0 ≤ ∫ t' in t..b u, T t' := by
      rw [intervalIntegral.integral_of_le ht'.2]
      exact setIntegral_nonneg measurableSet_Ioc fun t' ht'' ↦
        hT_nn t' (Set.mem_Ici.mpr (by linarith [ht''.1, ham_le_t]))
    linarith
  have hH₀_nn_bu : 0 ≤ H₀ (b u) := by
    dsimp only [H₀]
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_nonneg measurableSet_Ioc fun t' ht' ↦
      hT_nn t' (Set.mem_Ici.mpr (by linarith [ht'.1]))
  let K : ℝ := C_K * δ ^ (-e_δ) * M ^ p_M * (A ^ 2) ^ p_A
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hU_le_K : ∀ z ∈ Q u, w z.1 z.2 ≤ K + H₀ (b u) := by
    by_cases hKM : K < M
    · intro z hz
      let σ : ℕ → ℝ := fun m ↦ u + (δ / 2) * (1 / 2 : ℝ) ^ m
      let k_lvl : ℕ → ℝ := fun m ↦ K * (1 - (1 / 2 : ℝ) ^ m)
      let U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ w t x - H₀ t
      let Y : ℕ → ℝ := fun m ↦ (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
        ∫ t in Icc (a (σ m)) (b u), ∫ x in Metric.ball x₀ (gp.rad (σ m) * R),
          max (U t x - k_lvl m) 0 ^ 2
      have hvol_R₀_pos : 0 < volume.real (Metric.ball x₀ R₀) := by
        rw [volume_real_ball_eq d x₀ hR₀_pos]
        exact mul_pos (pow_pos hR₀_pos d) (volume_real_unitBall_pos d)
      have hY_nn : ∀ m, 0 ≤ Y m := fun m ↦
        mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
          (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
            setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
      let C_n0 : ℝ := C_base * δ ^ (-2 * (1 + γ)) * M ^ (1 + γ) * K ^ (-(1 + 3 * γ))
      have hC_n0_pos : 0 < C_n0 := by dsimp only [C_n0]; positivity
      have hY_step : ∀ n, Y (n + 1) ≤ C_n0 * B_DG ^ n * Y n ^ (1 + γ) := fun n ↦
        degiorgi_one_step hsys gp hC_ujs hC_DG hC_PS hDG hPS hD hR hball hs₀ hh hε hx_star
          hu huu' hu' hK_pos hKM hw_le n
      have hY0_le : Y 0 ≤ gp.bPlus * Real.sqrt M ^ 3 * A := by
        have hσ0 : σ 0 = u_mid := by dsimp only [σ, u_mid, δ]; ring
        have hk0 : k_lvl 0 = 0 := by dsimp only [k_lvl]; ring
        have hH₀_nn_0 : ∀ t ∈ Icc (a u_mid) (b u), 0 ≤ H₀ t := fun t ht' ↦ by
          dsimp only [H₀]
          rw [intervalIntegral.integral_of_le ht'.1]
          exact setIntegral_nonneg measurableSet_Ioc fun t' ht'' ↦
            hT_nn t' (Set.mem_Ici.mpr (by linarith [ht''.1]))
        have hQ0_sub : Icc (a u_mid) (b u) ×ˢ Metric.ball x₀ R_in ⊆ Q u' :=
          Set.prod_mono
            (Icc_subset_Icc (ha_mono u_mid u' hmid_lt.le) (hb_mono u u' huu'.le))
            (Metric.ball_subset_ball hRinR.le)
        have hint_Y0 : ∫ t in Icc (a u_mid) (b u), ∫ x in Metric.ball x₀ R_in,
            max (U t x - 0) 0 ^ 2 ≤
            Real.sqrt M ^ 3 * ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume) := by
          have hH_c : ContinuousOn H₀ (Icc (a u_mid) (b u)) :=
            continuousOn_intervalIntegral_of_continuousOn_Ici ha_mid_pos le_rfl hT_cont
          have hK0_sub : Icc (a u_mid) (b u) ×ˢ Metric.closedBall x₀ R_in ⊆
              Ioi (0 : ℝ) ×ˢ D := fun q hq ↦
            ⟨ha_mid_pos.trans_le hq.1.1,
              hball_tail (Metric.closedBall_subset_ball hRinR hq.2)⟩
          have hcont_U0 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              max (U q.1 q.2 - 0) 0 ^ 2)
              (Icc (a u_mid) (b u) ×ˢ Metric.closedBall x₀ R_in) :=
            ((continuous_id.max continuous_const).comp_continuousOn
              ((((((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK0_sub).add
                continuousOn_const).sub (hH_c.comp continuousOn_fst fun _ hq ↦ hq.1)).sub
                continuousOn_const))).pow 2
          have hp0 := (integrableOn_prod_and_iterated_of_continuousOn
            (f := fun t x ↦ max (U t x - 0) 0 ^ 2) hcont_U0).1
          rw [← MeasureTheory.setIntegral_prod _ hp0]
          calc ∫ q in Icc (a u_mid) (b u) ×ˢ Metric.ball x₀ R_in,
                max (U q.1 q.2 - 0) 0 ^ 2 ∂(volume.prod volume)
              ≤ ∫ q in Icc (a u_mid) (b u) ×ˢ Metric.ball x₀ R_in,
                Real.sqrt M ^ 3 * Real.sqrt (w q.1 q.2) ∂(volume.prod volume) := by
                refine setIntegral_mono_on hp0 ((hsqrt_int_Q'.mono_set hQ0_sub).const_mul _)
                  (measurableSet_Icc.prod Metric.isOpen_ball.measurableSet) fun q hq ↦ ?_
                have hq' := hQ0_sub hq
                have hw_nn : 0 ≤ w q.1 q.2 := by
                  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
                  have := steklovHeatKernel_nonneg hpD hs₀ hh (hQ'_sub hq').1 x_star q.2
                  dsimp only [w]; linarith
                have hU_le : max (U q.1 q.2 - 0) 0 ≤ w q.1 q.2 :=
                  max_le (by dsimp only [U]; linarith [hH₀_nn_0 q.1 hq.1]) hw_nn
                exact (pow_le_pow_left₀ (le_max_right _ _) hU_le 2).trans
                  (sq_le_sqrt_cube_mul_sqrt hw_nn (hw_le q hq'))
            _ = Real.sqrt M ^ 3 * ∫ q in Icc (a u_mid) (b u) ×ˢ Metric.ball x₀ R_in,
                Real.sqrt (w q.1 q.2) ∂(volume.prod volume) := integral_const_mul _ _
            _ ≤ Real.sqrt M ^ 3 * ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume) :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_mono_set hsqrt_int_Q'
                    (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) hQ0_sub.eventuallySubset)
                  (pow_nonneg (Real.sqrt_nonneg M) 3)
        have hQ'_le : (volume.prod volume).real (Q u') ≤
            gp.bPlus * (τ * volume.real (Metric.ball x₀ R₀)) :=
          harnackCylinderMinus_measureReal_le gp β α x₀ hR hu'_ge hu'
        have hinv_le : (τ * volume.real (Metric.ball x₀ R₀))⁻¹ ≤
            gp.bPlus * ((volume.prod volume).real (Q u'))⁻¹ := by
          have hpos_V : 0 < τ * volume.real (Metric.ball x₀ R₀) := mul_pos hτ_pos hvol_R₀_pos
          rw [inv_le_iff_one_le_mul₀ hpos_V]
          have h1 := mul_le_mul_of_nonneg_right hQ'_le (inv_nonneg.mpr hQ'_pos.le)
          rw [mul_inv_cancel₀ hQ'_pos.ne'] at h1
          linarith [show gp.bPlus * ((volume.prod volume).real (Q u'))⁻¹ *
            (τ * volume.real (Metric.ball x₀ R₀)) =
            gp.bPlus * (τ * volume.real (Metric.ball x₀ R₀)) *
              ((volume.prod volume).real (Q u'))⁻¹ by ring]
        calc Y 0 = (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
              ∫ t in Icc (a u_mid) (b u), ∫ x in Metric.ball x₀ R_in,
                max (U t x - 0) 0 ^ 2 := by dsimp only [Y, R_in]; rw [hσ0, hk0]
          _ ≤ (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
              (Real.sqrt M ^ 3 * ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)) :=
              mul_le_mul_of_nonneg_left hint_Y0 (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
          _ = Real.sqrt M ^ 3 * ((τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
              ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)) := by ring
          _ ≤ Real.sqrt M ^ 3 * ((gp.bPlus * ((volume.prod volume).real (Q u'))⁻¹) *
              ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_le
                (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R u')
                  fun _ _ ↦ Real.sqrt_nonneg _)) (pow_nonneg (Real.sqrt_nonneg M) 3)
          _ = gp.bPlus * Real.sqrt M ^ 3 * A := by dsimp only [A]; ring
      have hY0_thresh : Y 0 ≤ C_n0 ^ (-(1 / γ)) * B_DG ^ (-(1 / γ ^ 2)) :=
        hY0_le.trans_eq (degiorgi_y0_algebra hC_base_pos hB_pos gp.bPlus_pos
          hδ_pos hM hA_pos hγ_pos)
      have hY_tendsto : Tendsto Y atTop (𝓝 0) :=
        degiorgi_iteration_tendsto_zero hC_n0_pos hB_gt1 hγ_pos hY_nn hY_step hY0_thresh
      have hUz_le : U z.1 z.2 ≤ K := by
        by_contra hgt
        push Not at hgt
        let c_mid : ℝ := (U z.1 z.2 + K) / 2
        have hc_lt : c_mid < U z.1 z.2 := by dsimp only [c_mid]; linarith
        have hc_gt : K < c_mid := by dsimp only [c_mid]; linarith
        have hH_c_u : ContinuousOn H₀ (Icc (a u) (b u)) :=
          continuousOn_intervalIntegral_of_continuousOn_Ici ha_mid_pos ham_le_au hT_cont
        have hU_cont_u : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ U q.1 q.2) (Q u) :=
          (((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono
            ((harnackCylinderMinus_mono gp β α x₀ hR huu'.le).trans hQ'_sub)).add
            continuousOn_const).sub (hH_c_u.comp continuousOn_fst fun _ hq ↦ hq.1)
        obtain ⟨t_a, t_b, η₀, htab, hη₀, hbox_sub, hbox_ge⟩ :=
          exists_box_mem_of_continuousOn_cylinder hau_lt_bu hU_cont_u hz hc_lt
        let c_pos : ℝ := (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
          ((t_b - t_a) * volume.real (Metric.ball z.2 η₀) * (c_mid - K) ^ 2)
        have hc_pos : 0 < c_pos := by
          dsimp only [c_pos]
          have hvη : 0 < volume.real (Metric.ball z.2 η₀) := by
            rw [volume_real_ball_eq d z.2 hη₀]
            exact mul_pos (pow_pos hη₀ d) (volume_real_unitBall_pos d)
          exact mul_pos (inv_pos.mpr (mul_pos hτ_pos hvol_R₀_pos))
            (mul_pos (mul_pos (sub_pos.mpr htab) hvη) (sq_pos_of_pos (sub_pos.mpr hc_gt)))
        have hY_ge : ∀ m, c_pos ≤ Y m := fun m ↦ by
          have hpm_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := pow_pos (by norm_num) m
          have hpm_le1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have hσm_gt : u < σ m := by
            dsimp only [σ]; linarith [mul_pos (half_pos hδ_pos) hpm_pos]
          have hσm_le : σ m ≤ u_mid := by
            dsimp only [σ, u_mid, δ]
            have : (u' - u) / 2 * (1 / 2 : ℝ) ^ m ≤ (u' - u) / 2 :=
              mul_le_of_le_one_right (by linarith) hpm_le1
            linarith
          have hbox_m : Icc t_a t_b ×ˢ Metric.ball z.2 η₀ ⊆
              Icc (a (σ m)) (b u) ×ˢ Metric.ball x₀ (gp.rad (σ m) * R) :=
            hbox_sub.trans (Set.prod_mono
              (Icc_subset_Icc_left (ha_mono u (σ m) hσm_gt.le))
              (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right
                (gp.rad_mono hσm_gt.le) hR.le)))
          have hkm_lt : k_lvl m < K := by
            dsimp only [k_lvl]
            linarith [mul_pos hK_pos hpm_pos]
          have hH_cm : ContinuousOn H₀ (Icc (a (σ m)) (b u)) :=
            continuousOn_intervalIntegral_of_continuousOn_Ici ha_mid_pos
              (ha_mono (σ m) u_mid hσm_le) hT_cont
          have hrad_m_lt : gp.rad (σ m) * R < R :=
            (mul_le_mul_of_nonneg_right (gp.rad_mono hσm_le) hR.le).trans_lt
              (hRinR.trans hRtail_lt_R)
          have hKm_sub : Icc (a (σ m)) (b u) ×ˢ Metric.closedBall x₀ (gp.rad (σ m) * R) ⊆
              Ioi (0 : ℝ) ×ˢ D := fun q hq ↦
            ⟨(ha_mid_pos.trans_le (ha_mono (σ m) u_mid hσm_le)).trans_le hq.1.1,
              hball (Metric.closedBall_subset_ball hrad_m_lt hq.2)⟩
          have hcont_m : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              max (U q.1 q.2 - k_lvl m) 0 ^ 2)
              (Icc (a (σ m)) (b u) ×ˢ Metric.closedBall x₀ (gp.rad (σ m) * R)) :=
            ((continuous_id.max continuous_const).comp_continuousOn
              ((((((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hKm_sub).add
                continuousOn_const).sub (hH_cm.comp continuousOn_fst fun _ hq ↦ hq.1)).sub
                continuousOn_const))).pow 2
          have hint_m := (integrableOn_prod_and_iterated_of_continuousOn
            (f := fun t x ↦ max (U t x - k_lvl m) 0 ^ 2) hcont_m).1
          have hbox_fin : (volume.prod volume) (Icc t_a t_b ×ˢ Metric.ball z.2 η₀) ≠ ⊤ := by
            rw [Measure.prod_prod]
            exact (ENNReal.mul_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
              measure_ball_lt_top).ne
          have hlow : (t_b - t_a) * volume.real (Metric.ball z.2 η₀) * (c_mid - K) ^ 2 ≤
              ∫ t in Icc (a (σ m)) (b u), ∫ x in Metric.ball x₀ (gp.rad (σ m) * R),
                max (U t x - k_lvl m) 0 ^ 2 := by
            rw [← MeasureTheory.setIntegral_prod _ hint_m]
            calc (t_b - t_a) * volume.real (Metric.ball z.2 η₀) * (c_mid - K) ^ 2
                = ∫ _ in Icc t_a t_b ×ˢ Metric.ball z.2 η₀, (c_mid - K) ^ 2
                    ∂(volume.prod volume) := by
                  rw [setIntegral_const, smul_eq_mul, volume_prod_Icc_ball_real z.2 htab.le]
              _ ≤ ∫ q in Icc t_a t_b ×ˢ Metric.ball z.2 η₀,
                    max (U q.1 q.2 - k_lvl m) 0 ^ 2 ∂(volume.prod volume) :=
                  setIntegral_mono_on (integrableOn_const hbox_fin) (hint_m.mono_set hbox_m)
                    (measurableSet_Icc.prod Metric.isOpen_ball.measurableSet) fun q hq ↦
                    pow_le_pow_left₀ (sub_nonneg.mpr hc_gt.le)
                      (le_trans (by linarith [hbox_ge q hq]) (le_max_left _ _)) 2
              _ ≤ ∫ q in Icc (a (σ m)) (b u) ×ˢ Metric.ball x₀ (gp.rad (σ m) * R),
                    max (U q.1 q.2 - k_lvl m) 0 ^ 2 ∂(volume.prod volume) :=
                  setIntegral_mono_set hint_m (ae_of_all _ fun _ ↦ sq_nonneg _)
                    hbox_m.eventuallySubset
          exact mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
        have hc_le0 : c_pos ≤ 0 := ge_of_tendsto' hY_tendsto hY_ge
        linarith
      dsimp only [U] at hUz_le
      linarith [hH₀_mono z.1 hz.1]
    · push Not at hKM
      intro z hz
      exact ((hw_le z (harnackCylinderMinus_mono gp β α x₀ hR huu'.le hz)).trans hKM).trans
        (le_add_of_nonneg_right hH₀_nn_bu)
  have hK_young : K ≤ (1 / 4 : ℝ) * M + C_K_young * A ^ 2 / δ ^ (4 * (1 + γ) / γ) := by
    have hK_rew : K = M ^ p_M * ((C_K ^ (1 / p_A) * δ ^ (-e_δ / p_A)) * A ^ 2) ^ p_A := by
      dsimp only [K]
      rw [Real.mul_rpow (by positivity) (sq_nonneg A),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hC_K_pos.le, one_div_mul_cancel hpA_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hδ_pos.le, div_mul_cancel₀ _ hpA_pos.ne']
      ring
    have he_eq : e_δ / p_A = 4 * (1 + γ) / γ := by
      dsimp only [e_δ, p_A]
      have h13 : (1 + 3 * γ) ≠ 0 := by linarith
      field_simp [h13, hγ_pos.ne']
      ring
    rw [hK_rew]
    refine (weighted_young_quarter hpM_pos hpA_pos hpMA hM.le (by positivity)).trans_eq ?_
    rw [show -e_δ / p_A = -(e_δ / p_A) by ring, he_eq, Real.rpow_neg hδ_pos.le]
    dsimp only [C_K_young]
    ring
  have hH₀_bound : H₀ (b u) ≤ (1 / 4 : ℝ) * M + C_H ^ 2 * A ^ 2 / δ ^ (2 * ((d : ℝ) + 2)) :=
    degiorgi_tail_absorption hsys gp hC_ujs hC_T hTail hD hR hball hs₀ hh hε hx_star
      hu huu' hu' hM hw_le hsqrt_int_Q' hA_pos
  intro z hz
  have hδ_e1 : δ ^ κ_half ≤ δ ^ (4 * (1 + γ) / γ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (le_max_left _ _)
  have hδ_e2 : δ ^ κ_half ≤ δ ^ (2 * ((d : ℝ) + 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (le_max_right _ _)
  have h1 : C_K_young * A ^ 2 / δ ^ (4 * (1 + γ) / γ) ≤ C_K_young * A ^ 2 / δ ^ κ_half :=
    div_le_div_of_nonneg_left (by dsimp only [C_K_young]; positivity)
      (Real.rpow_pos_of_pos hδ_pos _) hδ_e1
  have h2 : C_H ^ 2 * A ^ 2 / δ ^ (2 * ((d : ℝ) + 2)) ≤ C_H ^ 2 * A ^ 2 / δ ^ κ_half :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hδ_pos _) hδ_e2
  have hsum : C_K_young * A ^ 2 / δ ^ κ_half + C_H ^ 2 * A ^ 2 / δ ^ κ_half =
      C_abs * A ^ 2 / δ ^ κ_half := by dsimp only [C_abs]; ring
  linarith [hU_le_K z hz, hK_young, hH₀_bound]

end DeGiorgiCore

/-! ### 2. Main De Giorgi $L^{1/2} \to L^\infty$ Supremum Bound -/

section MainDeGiorgi

/-- **Shifted De Giorgi $L^{1/2} \to L^\infty$ estimate**: there exist constants
$C_{1/2} \ge 1$ and $\kappa_{1/2} > 0$ depending only on the jump-kernel parameters and `gp` such
that for every $1/2 \le s < s' \le 1$ and every regularized killed heat kernel
$w = u_h + \varepsilon$,
$$\sup_{Q_-(s)} w \le \left(\frac{C_{1/2}}{(s' - s)^{\kappa_{1/2}}}\right)^2
\left(\fint_{Q_-(s')} \sqrt{w}\right)^2.$$ -/
theorem steklov_sup_le_lhalf {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) (gp : HarnackParams) :
    ∃ C_half ≥ (1 : ℝ), ∃ κ_half > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
        ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R s₀ h ε : ℝ},
          0 < R → Metric.ball x₀ R ⊆ D → 0 ≤ s₀ → 0 < h → 0 < ε →
          ∀ {x_star : EuclideanSpace ℝ (Fin d)}, x_star ∈ D →
          ∀ {s s' : ℝ}, (1 / 2 : ℝ) ≤ s → s < s' → s' ≤ 1 →
          let Q := harnackCylinderMinus gp β α x₀ R
          let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
            steklovHeatKernel pD D s₀ x_star h t x + ε
          ∀ z ∈ Q s,
            w z.1 z.2 ≤ (C_half / (s' - s) ^ κ_half) ^ 2 *
              (((volume.prod volume).real (Q s'))⁻¹ *
                ∫ y in Q s', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)) ^ 2 := by
  have hadm := hsys.admissible
  obtain ⟨C_abs, hC_abs, κ_abs, hκ_abs, hpair⟩ := degiorgi_contraction_on_pair hsys gp
  obtain ⟨C_G, hC_G, hGia⟩ :=
    exists_giaquinta_absorption (δ := 1 / 2) (κ := κ_abs) (by norm_num) (by norm_num) hκ_abs
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let D_vol : ℝ := gp.volDoubling d
  have hD_ge1 : 1 ≤ D_vol := gp.one_le_volDoubling d
  let C_tot : ℝ := C_G * C_abs * D_vol ^ 2
  have hC_tot_pos : 0 < C_tot :=
    mul_pos (mul_pos hC_G hC_abs) (sq_pos_of_pos (zero_lt_one.trans_le hD_ge1))
  let C_half : ℝ := max 1 (Real.sqrt C_tot)
  let κ_half : ℝ := κ_abs / 2
  refine ⟨C_half, le_max_left _ _, κ_half, half_pos hκ_abs,
    fun {D} hD {x₀} {R s₀ h ε} hR hball hs₀ hh hε {x_star} hx_star
      {s s'} hs hss' hs' ↦ ?_⟩
  dsimp only
  let Q := harnackCylinderMinus gp β α x₀ R
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    steklovHeatKernel pD D s₀ x_star h t x + ε
  let τ : ℝ := stableLikeScale β α R
  have hτ_pos : 0 < τ := stableLikeScale_pos β α hR
  have ht_lb : 0 < gp.aMinus 1 * τ := mul_pos gp.aMinus_one_pos hτ_pos
  let M_glob : ℝ := C_diag * (min (s₀ + gp.aMinus 1 * τ) 1) ^ (-(d : ℝ) / α) + ε
  have hM_glob_pos : 0 < M_glob := by
    dsimp only [M_glob]
    have : 0 < C_diag * (min (s₀ + gp.aMinus 1 * τ) 1) ^ (-(d : ℝ) / α) :=
      mul_pos hC_diag (Real.rpow_pos_of_pos (lt_min (by linarith) zero_lt_one) _)
    linarith
  have hw_glob : ∀ z ∈ Q 1, w z.1 z.2 ≤ M_glob := fun z hz ↦ by
    have ht1 : gp.aMinus 1 * τ ≤ z.1 := hz.1.1
    have htz : 0 < z.1 := ht_lb.trans_le ht1
    have h1 := steklovHeatKernel_le_global hsys hD hC_diag (fun hu y₁ y₂ ↦ (hglob hu y₁ y₂).2 hD)
      hs₀ hh htz x_star z.2
    have h2 : C_diag * (min (s₀ + z.1) 1) ^ (-(d : ℝ) / α) ≤
        C_diag * (min (s₀ + gp.aMinus 1 * τ) 1) ^ (-(d : ℝ) / α) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
          (min_le_min_right 1 (by linarith))
          (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
            hadm.alpha_pos.le))
        hC_diag.le
    dsimp only [w, M_glob]; linarith
  let f : ℝ → ℝ := fun u ↦ sSup ((fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ w z.1 z.2) '' Q u)
  have hQ_ne : ∀ u ∈ Icc s s', (Q u).Nonempty := fun u hu ↦
    ⟨(gp.aMinus u * τ, x₀),
      ⟨⟨le_rfl, mul_le_mul_of_nonneg_right
        (by linarith [gp.bMinus_sub_aMinus_ge (hs.trans hu.1), gp.γt_pos]) hτ_pos.le⟩,
        Metric.mem_ball_self (mul_pos (gp.rad_pos (hs.trans hu.1)) hR)⟩⟩
  have hf_bdd : ∀ u ∈ Icc s s',
      BddAbove ((fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ w z.1 z.2) '' Q u) := fun u hu ↦
    ⟨M_glob, by
      rintro _ ⟨z, hz, rfl⟩
      exact hw_glob z (harnackCylinderMinus_mono gp β α x₀ hR (hu.2.trans hs') hz)⟩
  have hf_le_M : ∀ u ∈ Icc s s', f u ≤ M_glob := fun u hu ↦
    csSup_le ((hQ_ne u hu).image _) (by
      rintro _ ⟨z, hz, rfl⟩
      exact hw_glob z (harnackCylinderMinus_mono gp β α x₀ hR (hu.2.trans hs') hz))
  have hw_le_f : ∀ u ∈ Icc s s', ∀ z ∈ Q u, w z.1 z.2 ≤ f u := fun u hu z hz ↦
    le_csSup (hf_bdd u hu) ⟨z, hz, rfl⟩
  have hf_pos : ∀ u ∈ Icc s s', 0 < f u := fun u hu ↦ by
    obtain ⟨z₀, hz₀⟩ := hQ_ne u hu
    have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
    have htz : 0 < z₀.1 := by
      have hz1 := harnackCylinderMinus_mono gp β α x₀ hR (hu.2.trans hs') hz₀
      exact ht_lb.trans_le hz1.1.1
    have hnn := steklovHeatKernel_nonneg hpD hs₀ hh htz x_star z₀.2
    exact (by dsimp only [w]; linarith : 0 < w z₀.1 z₀.2).trans_le (hw_le_f u hu z₀ hz₀)
  let A_end : ℝ := ((volume.prod volume).real (Q s'))⁻¹ *
    ∫ y in Q s', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)
  have hA_end_nn : 0 ≤ A_end :=
    mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R s')
        fun _ _ ↦ Real.sqrt_nonneg _)
  have hsqrt_int_end : IntegrableOn (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (w y.1 y.2))
      (Q s') (volume.prod volume) := by
    have hK_sub : Icc (gp.aMinus s' * τ) (gp.bMinus s' * τ) ×ˢ
        Metric.closedBall x₀ (gp.rad s' * R) ⊆ Ioi (0 : ℝ) ×ˢ D := fun y hy ↦
      ⟨(mul_pos (gp.aMinus_pos hs') hτ_pos).trans_le hy.1.1,
        hball (Metric.closedBall_subset_ball
          (by simpa only [one_mul] using mul_lt_mul_of_pos_right (gp.rad_lt_one hs') hR) hy.2)⟩
    have hcont : ContinuousOn (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (w y.1 y.2))
        (Icc (gp.aMinus s' * τ) (gp.bMinus s' * τ) ×ˢ Metric.closedBall x₀ (gp.rad s' * R)) :=
      Real.continuous_sqrt.comp_continuousOn
        (((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add
          continuousOn_const)
    exact (integrableOn_prod_and_iterated_of_continuousOn
      (f := fun t x ↦ Real.sqrt (w t x)) hcont).1
  have hf_iter : ∀ u u', s ≤ u → u < u' → u' ≤ s' →
      f u ≤ (1 / 2 : ℝ) * f u' +
        (C_abs * D_vol ^ 2 * A_end ^ 2) / (u' - u) ^ κ_abs + 0 := by
    intro u u' hsu huu' hu's'
    rw [add_zero]
    have hu_mem : u ∈ Icc s s' := ⟨hsu, huu'.le.trans hu's'⟩
    have hu'_mem : u' ∈ Icc s s' := ⟨hsu.trans huu'.le, hu's'⟩
    have hA_le : ((volume.prod volume).real (Q u'))⁻¹ *
        ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume) ≤ D_vol * A_end := by
      have hQ_u'_pos : 0 < (volume.prod volume).real (Q u') :=
        harnackCylinderMinus_measureReal_pos gp β α x₀ hR (by linarith)
      have hQ_s'_pos : 0 < (volume.prod volume).real (Q s') :=
        harnackCylinderMinus_measureReal_pos gp β α x₀ hR (by linarith)
      have hvol_ratio : (volume.prod volume).real (Q s') ≤
          D_vol * (volume.prod volume).real (Q u') := by
        calc (volume.prod volume).real (Q s')
            ≤ (volume.prod volume).real (Q 1) :=
              measureReal_mono (harnackCylinderMinus_mono gp β α x₀ hR hs')
                (harnackCylinderMinus_measure_lt_top gp β α x₀ R 1).ne
          _ ≤ D_vol * (volume.prod volume).real (Q (1 / 2)) :=
              harnackCylinderMinus_doubling gp β α x₀ hR
          _ ≤ D_vol * (volume.prod volume).real (Q u') :=
              mul_le_mul_of_nonneg_left
                (measureReal_mono (harnackCylinderMinus_mono gp β α x₀ hR (by linarith))
                  (harnackCylinderMinus_measure_lt_top gp β α x₀ R u').ne)
                (by linarith)
      have hinv_le : ((volume.prod volume).real (Q u'))⁻¹ ≤
          D_vol * ((volume.prod volume).real (Q s'))⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hQ_u'_pos]
        have := mul_le_mul_of_nonneg_right hvol_ratio (inv_nonneg.mpr hQ_s'_pos.le)
        rw [mul_inv_cancel₀ hQ_s'_pos.ne'] at this
        linarith [show D_vol * ((volume.prod volume).real (Q s'))⁻¹ *
          (volume.prod volume).real (Q u') =
          D_vol * (volume.prod volume).real (Q u') *
            ((volume.prod volume).real (Q s'))⁻¹ by ring]
      have hint_mono : ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume) ≤
          ∫ y in Q s', Real.sqrt (w y.1 y.2) ∂(volume.prod volume) :=
        setIntegral_mono_set hsqrt_int_end (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
          (harnackCylinderMinus_mono gp β α x₀ hR hu's').eventuallySubset
      calc ((volume.prod volume).real (Q u'))⁻¹ *
            ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)
          ≤ (D_vol * ((volume.prod volume).real (Q s'))⁻¹) *
            ∫ y in Q s', Real.sqrt (w y.1 y.2) ∂(volume.prod volume) :=
            mul_le_mul hinv_le hint_mono
              (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R u')
                fun _ _ ↦ Real.sqrt_nonneg _)
              (by positivity)
        _ = D_vol * A_end := by dsimp only [A_end]; ring
    have hA_sq : (((volume.prod volume).real (Q u'))⁻¹ *
        ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)) ^ 2 ≤
        D_vol ^ 2 * A_end ^ 2 := by
      have h1 := pow_le_pow_left₀
        (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
          (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R u')
            fun _ _ ↦ Real.sqrt_nonneg _)) hA_le 2
      rwa [mul_pow D_vol A_end] at h1
    refine csSup_le ((hQ_ne u hu_mem).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hpt := hpair hD hR hball hs₀ hh hε hx_star (hs.trans hsu) huu' (hu's'.trans hs')
      (hf_pos u' hu'_mem) (hw_le_f u' hu'_mem) z hz
    have hterm : C_abs *
        (((volume.prod volume).real (Q u'))⁻¹ *
          ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)) ^ 2 /
        (u' - u) ^ κ_abs ≤
        (C_abs * D_vol ^ 2 * A_end ^ 2) / (u' - u) ^ κ_abs := by
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos (sub_pos.mpr huu') _).le
      calc C_abs * (((volume.prod volume).real (Q u'))⁻¹ *
              ∫ y in Q u', Real.sqrt (w y.1 y.2) ∂(volume.prod volume)) ^ 2
          ≤ C_abs * (D_vol ^ 2 * A_end ^ 2) := mul_le_mul_of_nonneg_left hA_sq hC_abs.le
        _ = C_abs * D_vol ^ 2 * A_end ^ 2 := by ring
    exact hpt.trans (add_le_add le_rfl hterm)
  have habs := hGia (by positivity : 0 ≤ C_abs * D_vol ^ 2 * A_end ^ 2) le_rfl
    hM_glob_pos.le hf_le_M hf_iter s s' le_rfl hss' le_rfl
  rw [mul_zero, add_zero] at habs
  have hC_sq : C_tot ≤ C_half ^ 2 := by
    have h1 : Real.sqrt C_tot ≤ C_half := le_max_right _ _
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg C_tot) h1 2
    rwa [Real.sq_sqrt hC_tot_pos.le] at h2
  have hpow_eq : ((s' - s) ^ κ_half) ^ 2 = (s' - s) ^ κ_abs := by
    dsimp only [κ_half]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (sub_pos.mpr hss').le]
    congr 1; push_cast; ring
  intro z hz
  calc w z.1 z.2 ≤ f s := hw_le_f s ⟨le_rfl, hss'.le⟩ z hz
    _ ≤ C_G * (C_abs * D_vol ^ 2 * A_end ^ 2) / (s' - s) ^ κ_abs := habs
    _ = C_tot / (s' - s) ^ κ_abs * A_end ^ 2 := by dsimp only [C_tot]; ring
    _ ≤ C_half ^ 2 / ((s' - s) ^ κ_half) ^ 2 * A_end ^ 2 := by
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hC_sq (Real.rpow_pos_of_pos (sub_pos.mpr hss') _).le)
          (sq_nonneg A_end)
    _ = (C_half / (s' - s) ^ κ_half) ^ 2 * A_end ^ 2 := by rw [div_pow]

end MainDeGiorgi

end ProbabilityTheory

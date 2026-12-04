module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.DuhamelIncrements
public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowInit
public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowTiltNoise

/-!
# Positive-Exponential Tilted Narrow-Wedge Envelopes

Combines `narrowWedge_tilt_init_sum_le`, `narrowWedge_tilt_drift_sum_le`, and
`narrowWedge_tilt_noise_sum_le` with `gronwall_volterra_narrowWedge` to obtain uniform-in-`(N, R)`
tilted $L^2$ envelopes, passes $R \to \infty$ to deduce microscopic exponential $L^2$ and
uniform-in-$r$ exponential $L^1$ envelopes, and transfers them to any subsequential weak limit `ν`
of `patchedNarrowTimeInterp`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section TiltedEnvelopes

private lemma inv_add_inv_sq_le {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    (s + (r ^ 2)⁻¹)⁻¹ ≤ r ^ 2 := by
  rw [inv_le_iff_one_le_mul₀ (add_pos_of_nonneg_of_pos hs (inv_pos.mpr (sq_pos_of_pos hr)))]
  have h0 : (r ^ 2)⁻¹ * r ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  nlinarith [hs, sq_nonneg r]

private lemma narrowWedge_tilt_Q_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [SFinite μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R_m : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R_m)
    {γ κ₁ C₁ : ℝ} (hγ : 0 ≤ γ) (hκ₁ : 0 ≤ κ₁) (_hC₁ : 0 ≤ C₁) (R : ℝ)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂μ ≤
        C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) :
    let β : ℝ := 2 * κ₁ + 1
    let Q : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑' x : ℤ,
      Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ
    (∀ s ∈ Icc (0 : ℝ) T, Summable fun x : ℤ ↦
      Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ) ∧
    (∀ s ∈ Icc (0 : ℝ) T, 0 ≤ Q s ∧
      Q s ≤ Real.exp ((γ + β) * R) * C₁ * (N : ℝ) *
        ∑' x : ℤ, Real.exp (-|(x : ℝ)| / (N : ℝ))) ∧
    AEStronglyMeasurable (fun s : ℝ ↦ √s * Q s) (volume.restrict (Ioc 0 T)) := by
  intro β Q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT.le
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hgb : 0 ≤ γ + β := add_nonneg hγ hβ_pos.le
  have hsum_exp : Summable fun x : ℤ ↦ Real.exp (-|(x : ℝ)| / (N : ℝ)) :=
    (summable_exp_neg_abs_int' (inv_pos.mpr hN_pos)).congr fun x ↦ by congr 1; ring
  have hterm : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ ≤
        (Real.exp ((γ + β) * R) * C₁ * (N : ℝ) ^ 2) * Real.exp (-|(x : ℝ)| / (N : ℝ)) :=
    fun s hs x ↦ by
      have hs_inv : (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ ≤ (N : ℝ) ^ 2 := inv_add_inv_sq_le hs.1 hN_pos
      have hbd_x := hZ_bd s hs x
      simp_rw [sq_abs] at hbd_x
      have hphi : Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) ≤
          Real.exp ((γ + β) * R) * Real.exp (-β * |(x : ℝ)| / (N : ℝ)) := by
        refine (exp_phiTrunc_le_exp_R hgb).trans_eq ?_
        congr 2; ring
      have hexp_eq : Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
          Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) = Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [β]; ring
      calc Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
            ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ
          ≤ (Real.exp ((γ + β) * R) * Real.exp (-β * |(x : ℝ)| / (N : ℝ))) *
              (C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) :=
            mul_le_mul hphi hbd_x (integral_nonneg fun _ ↦ sq_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp ((γ + β) * R) * (C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹) *
              Real.exp (-|(x : ℝ)| / (N : ℝ)) := by rw [← hexp_eq]; ring
        _ ≤ (Real.exp ((γ + β) * R) * C₁ * (N : ℝ) ^ 2) * Real.exp (-|(x : ℝ)| / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_inv _hC₁)
                (Real.exp_pos _).le) (Real.exp_pos _).le
  have hsumm : ∀ s ∈ Icc (0 : ℝ) T, Summable fun x : ℤ ↦
      Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
        ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ := fun s hs ↦
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ ↦ sq_nonneg _)) (hterm s hs) (hsum_exp.mul_left _)
  refine ⟨hsumm, fun s hs ↦ ?_, ?_⟩
  · refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (tsum_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)), ?_⟩
    have htsum := (hsumm s hs).tsum_le_tsum (hterm s hs) (hsum_exp.mul_left _)
    rw [tsum_mul_left] at htsum
    calc Q s
        ≤ (N : ℝ)⁻¹ * (Real.exp ((γ + β) * R) * C₁ * (N : ℝ) ^ 2 *
            ∑' x : ℤ, Real.exp (-|(x : ℝ)| / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left htsum (inv_nonneg.mpr hN_pos.le)
      _ = Real.exp ((γ + β) * R) * C₁ * (N : ℝ) * ∑' x : ℤ, Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
          field_simp [hN_pos.ne']
  · have hjm : ∀ x : ℤ, Measurable (fun p : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) × Ω ↦
        Z' p.1.1 x p.2) := fun x ↦
      jointMeasurable_Z'_of_upgraded hU hTN_nn le_rfl le_rfl x
    have hf_meas : ∀ x : ℤ, Measurable fun s : Icc (0 : ℝ) T ↦
        (∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * s.1) x om ^ 2) ∂μ).toReal := fun x ↦ by
      have hmap : Continuous (fun s : Icc (0 : ℝ) T ↦
          (⟨(N : ℝ) ^ 2 * s.1, mul_nonneg (sq_nonneg _) s.2.1,
            mul_le_mul_of_nonneg_left s.2.2 (sq_nonneg _)⟩ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T))) :=
        Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
      have hm_prod : Measurable (fun p : Icc (0 : ℝ) T × Ω ↦
          ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * p.1.1) x p.2 ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((hjm x).comp (hmap.measurable.prodMap measurable_id)).pow_const 2)
      exact hm_prod.lintegral_prod_right'.ennreal_toReal
    let clamp0T : ℝ → Icc (0 : ℝ) T := fun s ↦
      ⟨min T (max 0 s), le_min hT.le (le_max_left 0 s), min_le_left T _⟩
    have hclamp0T : Measurable clamp0T :=
      (((continuous_const (y := T)).min ((continuous_const (y := (0 : ℝ))).max
        continuous_id)).subtype_mk
        (fun s ↦ ⟨le_min hT.le (le_max_left 0 s), min_le_left T _⟩)).measurable
    let Sbox : ℕ → ℝ → ℝ := fun L ↦ (Icc (0 : ℝ) T).indicator fun s ↦
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
          (∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * (clamp0T s).1) x om ^ 2) ∂μ).toReal
    have hSbox_m : ∀ L : ℕ, Measurable (Sbox L) := fun L ↦
      (measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
        measurable_const.mul ((hf_meas x).comp hclamp0T))).indicator measurableSet_Icc
    have hpt : ∀ s ∈ Ioc (0 : ℝ) T, Tendsto (fun L : ℕ ↦ √s * Sbox L s) atTop (𝓝 (√s * Q s)) :=
      fun s hs ↦ by
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
        have hclamp_eq : (clamp0T s).1 = s := by
          simp [clamp0T, max_eq_right hsIcc.1, min_eq_right hsIcc.2]
        have hSbox_eq : ∀ L : ℕ, Sbox L s = (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
              ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ := fun L ↦ by
          dsimp only [Sbox]
          rw [Set.indicator_of_mem hsIcc, hclamp_eq]
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          have hint := hZ_int s hsIcc x
          simp_rw [sq_abs] at hint
          rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
        simp_rw [hSbox_eq]
        refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
        refine (hsumm s hsIcc).hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun t ↦ ?_)
        refine ⟨t.sup Int.natAbs, fun L hL y hy ↦ DiscreteHeat.mem_latticeBox_of_le ?_⟩
        have h1 : y.natAbs ≤ L := (Finset.le_sup hy).trans hL
        have h2 : (|y| : ℤ) = (y.natAbs : ℤ) := Int.abs_eq_natAbs y
        omega
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun L s ↦ √s * Sbox L s)
      (fun L ↦ ((Real.continuous_sqrt.measurable.mul (hSbox_m L)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hpt s hs

/-- Uniform-in-`(N, R)` truncated positive-exponential tilted $L^2$ Volterra envelope. -/
theorem narrowWedge_tilt_L2_envelope {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ (β M_Q : ℝ), 0 < β ∧ 0 ≤ M_Q ∧ ∀ᶠ N : ℕ in atTop,
      (1 ≤ N ∧ ∀ r ∈ Ioc (0 : ℝ) T, ∀ x : ℤ,
        Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * r) x om| ^ 2) (P N)) ∧
      ∀ R : ℝ, ∀ r ∈ Ioc (0 : ℝ) T,
        Summable (fun x : ℤ ↦ Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
          ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N) ∧
        √r * ((N : ℝ)⁻¹ * ∑' x : ℤ,
          Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
            ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N) ≤ M_Q := by
  obtain ⟨κ₁, hκ₁, C₁, hC₁, hMom₁⟩ := hMom 1 le_rfl
  let β : ℝ := 2 * κ₁ + 1
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  let γ' : ℝ := γ + 1
  have hγ'_pos : 0 < γ' := by dsimp only [γ']; linarith
  obtain ⟨C_init, hC_init, hInit_ev⟩ := hInit.weighted_moments γ' hγ'_pos 1 le_rfl
  obtain ⟨C_D, _, C_E, R_m, hCD, _, hCE, hUp⟩ :=
    eventually_exists_upgraded_microscopicHeat hT hSemi
  let L : ℝ := max γ β
  let A_init : ℝ := 4 * √(2 / α) * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) * C_init
  let A_drift : ℝ := 2 * C_D ^ 2 * T * √T * Real.exp (α * L ^ 2 * Real.cosh L * T / 2)
  let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R_m : ℝ) + 1)
  let A_noise : ℝ := C_cov * 2 * √(2 / α) * Real.exp (α * L ^ 2 * Real.cosh (2 * L) * T)
  let B_vol : ℝ := 3 * A_init
  let A_vol : ℝ := 3 * (A_drift + A_noise)
  let M_Q : ℝ := B_vol * (1 + Real.pi * A_vol * √T) *
    Real.exp (2 * (Real.pi * A_vol ^ 2 * √T) * √T)
  have hA_init : 0 ≤ A_init := by dsimp only [A_init]; positivity
  have hA_drift : 0 ≤ A_drift := by dsimp only [A_drift]; positivity
  have hC_cov : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
  have hA_noise : 0 ≤ A_noise := by dsimp only [A_noise]; positivity
  have hB_vol : 0 ≤ B_vol := by dsimp only [B_vol]; positivity
  have hA_vol : 0 ≤ A_vol := by dsimp only [A_vol]; positivity
  refine ⟨β, M_Q, hβ_pos, by dsimp only [M_Q]; positivity, ?_⟩
  filter_upwards [hMom₁, hInit_ev, hUp] with N hMomN hInitN hUpN
  rcases hInitN with ⟨hZ0_sum, hZ0_int, hZ0_bd⟩
  rcases hUpN with ⟨hN, Good, Z', D', E', hU⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hZ_eq_N : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Z' ((N : ℝ) ^ 2 * s) x =ᵐ[P N] Z N ((N : ℝ) ^ 2 * s) x := fun s _ x ↦ by
    filter_upwards [ae_iff.mpr hU.good_null] with om hom
    exact hU.Z'_eq _ _ om (by simpa using hom)
  have hZ_int_Z' : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) (P N) := fun s hs x ↦ by
    have h0 : Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ 2) (P N) := by
      simpa only [mul_one, Nat.cast_one] using (hMomN s hs x).1
    exact h0.congr ((hZ_eq_N s hs x).symm.fun_comp (fun v ↦ |v| ^ 2))
  have hZ_bd_Z' : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N ≤
        C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) := fun s hs x ↦ by
    have heq : ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N =
        ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N :=
      integral_congr_ae ((hZ_eq_N s hs x).fun_comp (fun v ↦ |v| ^ 2))
    rw [heq]; simpa only [pow_one, mul_one, Nat.cast_one] using (hMomN s hs x).2
  have hZ_bd_exp_pt : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) y om| ^ 2 ∂P N ≤
        (C₁ * (N : ℝ) ^ 2) * Real.exp (2 * κ₁ * |(y : ℝ)| / (N : ℝ)) := fun s hs y ↦ by
    have hs_inv : (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ ≤ (N : ℝ) ^ 2 := inv_add_inv_sq_le hs.1 hN_pos
    exact (hZ_bd_Z' s hs y).trans (by gcongr)
  have hZ_bd_exp : ∃ β₀ < β, ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) T, ∀ y : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) y om| ^ 2 ∂P N ≤ B * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ)) := by
    refine ⟨2 * κ₁, by dsimp only [β]; linarith, C₁ * (N : ℝ) ^ 2, by positivity, hZ_bd_exp_pt⟩
  have hZ_bd_TN : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
      Integrable (fun om ↦ |Z' τ y om| ^ 2) (P N) ∧
      ∫ om, |Z' τ y om| ^ 2 ∂P N ≤ (C₁ * (N : ℝ) ^ 2) *
        Real.exp (2 * (β / (N : ℝ)) * |(y : ℝ)|) := fun τ hτ y ↦ by
    have hs : τ / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
      ⟨div_nonneg hτ.1 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
        (hτ.2.trans_eq (mul_comm _ _))⟩
    have heq_τ : (N : ℝ) ^ 2 * (τ / (N : ℝ) ^ 2) = τ :=
      mul_div_cancel₀ _ (pow_ne_zero 2 hN_pos.ne')
    refine ⟨by simpa [heq_τ] using hZ_int_Z' _ hs y, ?_⟩
    have hbd := hZ_bd_exp_pt _ hs y
    rw [heq_τ] at hbd
    refine hbd.trans ?_
    have hexp : 2 * κ₁ * |(y : ℝ)| / (N : ℝ) ≤ 2 * (β / (N : ℝ)) * |(y : ℝ)| := by
      have hdiv : 2 * κ₁ ≤ 2 * β := by dsimp only [β]; linarith
      calc 2 * κ₁ * |(y : ℝ)| / (N : ℝ) = (2 * κ₁ / (N : ℝ)) * |(y : ℝ)| := by ring
        _ ≤ (2 * β / (N : ℝ)) * |(y : ℝ)| := by gcongr
        _ = 2 * (β / (N : ℝ)) * |(y : ℝ)| := by ring
    gcongr
  have hae_duhamel := exists_ae_exp_growth_and_duhamel_of_upgraded hα hT hN hCD hCE
    hU (by positivity) (div_nonneg hβ_pos.le hN_pos.le)
    (fun τ hτ y ↦ (hZ_bd_TN τ hτ y).1) (fun τ hτ y ↦ (hZ_bd_TN τ hτ y).2)
  have hZ0_sum_γ : ∀ᵐ om ∂P N,
      Summable (fun y : ℤ ↦ Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) := by
    filter_upwards [hZ0_sum, ae_iff.mpr hU.good_null] with om hom hgood
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (fun y ↦ ?_) hom
    rw [hU.Z'_eq 0 y om (by simpa using hgood)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [γ']; linarith)
      (abs_nonneg _)) hN_pos.le
  have hZ0_int_γ : Integrable (fun om ↦ ((N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2) (P N) := by
    let Sγ : Ω N → ℝ := fun om ↦ (N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|
    let Sγ' : Ω N → ℝ := fun om ↦ (N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ' * |(y : ℝ)| / (N : ℝ)) * |Z N 0 y om|
    have h_m : AEMeasurable Sγ (P N) := by
      let S_L : ℕ → Ω N → ℝ := fun Lb om ↦ (N : ℝ)⁻¹ * ∑ y ∈ DiscreteHeat.latticeBox Lb,
        Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|
      have hS_m : ∀ Lb : ℕ, Measurable (S_L Lb) := fun Lb ↦
        measurable_const.mul (Finset.measurable_sum _ fun y _ ↦
          measurable_const.mul (continuous_abs.measurable.comp
            ((hU.Z'_sm 0 ⟨le_rfl, mul_nonneg (sq_nonneg _) hT.le⟩ y).measurable.mono
              ((ℱ N).ambientNullAugmentation (P N) |>.rightCont.le 0) le_rfl)))
      refine aemeasurable_of_tendsto_metrizable_ae' (fun Lb ↦ (hS_m Lb).aemeasurable) ?_
      filter_upwards [hZ0_sum_γ] with om hom
      refine tendsto_const_nhds.mul (hom.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun t ↦ ?_))
      refine ⟨t.sup Int.natAbs, fun Lb hLb y hy ↦ DiscreteHeat.mem_latticeBox_of_le ?_⟩
      have h1 : y.natAbs ≤ Lb := (Finset.le_sup hy).trans hLb
      have h2 : (|y| : ℤ) = (y.natAbs : ℤ) := Int.abs_eq_natAbs y
      omega
    have h0 : Integrable (fun om ↦ Sγ' om ^ 2) (P N) := by
      simpa only [mul_one, Nat.cast_one] using hZ0_int
    refine h0.mono' ((h_m.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [hZ0_sum, hZ0_sum_γ, ae_iff.mpr hU.good_null] with om hom1 hom2 hgood
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle_sum : Sγ om ≤ Sγ' om := by
      dsimp only [Sγ, Sγ']
      refine mul_le_mul_of_nonneg_left (hom2.tsum_le_tsum (fun y ↦ ?_) hom1)
        (inv_nonneg.mpr hN_pos.le)
      rw [hU.Z'_eq 0 y om (by simpa using hgood)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [γ']; linarith)
        (abs_nonneg _)) hN_pos.le
    exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))) hle_sum 2
  have hZ0_bd_γ : ∫ om, ((N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2 ∂P N ≤ C_init := by
    have hle_sum : ∀ᵐ om ∂P N, ((N : ℝ)⁻¹ *
        ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2 ≤
        ((N : ℝ)⁻¹ * ∑' y : ℤ, Real.exp (γ' * |(y : ℝ)| / (N : ℝ)) * |Z N 0 y om|) ^ 2 := by
      filter_upwards [hZ0_sum, hZ0_sum_γ, ae_iff.mpr hU.good_null] with om hom1 hom2 hgood
      refine pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))) ?_ 2
      refine mul_le_mul_of_nonneg_left (hom2.tsum_le_tsum (fun y ↦ ?_) hom1)
        (inv_nonneg.mpr hN_pos.le)
      rw [hU.Z'_eq 0 y om (by simpa using hgood)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [γ']; linarith)
        (abs_nonneg _)) hN_pos.le
    refine (integral_mono_ae hZ0_int_γ (by simpa only [mul_one, Nat.cast_one] using hZ0_int)
      hle_sum).trans ?_
    simpa only [pow_one, mul_one, Nat.cast_one] using hZ0_bd
  refine ⟨⟨hN, fun r hr x ↦ by
    simpa only [mul_one, Nat.cast_one] using (hMomN r ⟨hr.1.le, hr.2⟩ x).1⟩, fun R r hr ↦ ?_⟩
  have hQ_props := narrowWedge_tilt_Q_props hT hN hU hγ hκ₁ hC₁ R hZ_int_Z' hZ_bd_Z'
  have hQ_summ := hQ_props.1
  have hQ_ub := hQ_props.2.1
  have hQ_aesm := hQ_props.2.2
  let Q : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑' x : ℤ,
    Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂P N
  have hQ_eq : ∀ s ∈ Icc (0 : ℝ) T, Q s = (N : ℝ)⁻¹ * ∑' x : ℤ,
      Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
        ∫ om, Z N ((N : ℝ) ^ 2 * s) x om ^ 2 ∂P N := fun s hs ↦ by
    dsimp only [Q]
    congr 1; refine tsum_congr fun x ↦ ?_; congr 1
    exact integral_congr_ae ((hZ_eq_N s hs x).fun_comp (fun v ↦ v ^ 2))
  have hvolterra : ∀ s ∈ Ioc (0 : ℝ) T,
      √s * Q s ≤ B_vol + A_vol * √s * ∫ u in Ioo (0 : ℝ) s,
        (√u * Q u) * (√((s - u) * u))⁻¹ := fun s hs ↦ by
    have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
    have hinit := narrowWedge_tilt_init_sum_le (R := R) hα hT hs hγ hβ_pos.le hC_init hN hU
      hZ0_sum_γ hZ0_int_γ hZ0_bd_γ
    have hnoise := narrowWedge_tilt_noise_sum_le (R := R) hα hT hs hγ hβ_pos.le hN hCE hU
      hZ_int_Z' hZ_bd_exp
      (hae_duhamel.mono fun om ⟨Cω, hCω, hbd, _⟩ ↦
        ⟨Cω, hCω, fun τ hτ y ↦ (hbd τ hτ y).2.2⟩)
      hQ_aesm
    have hdrift := narrowWedge_tilt_drift_sum_le (R := R) hα hT hs hγ hβ_pos.le hN hCD hU
      hZ_int_Z' hZ_bd_exp hae_duhamel hinit.1 hnoise.1 hQ_aesm
    let Init_N : ℤ → Ω N → ℝ := fun x om ↦
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (x - y) * Z' 0 y om
    let Drift_N : ℤ → Ω N → ℝ := fun x om ↦
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * s), ∑' y : ℤ,
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s - u) (x - y) * D' u y om
    let Noise_N : ℤ → Ω N → ℝ := fun x om ↦
      (microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * s) x om -
        microscopicHeatMartingale α Z' D' 0 x om) +
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * s), ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s - u)) (x - y) *
          (microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' 0 y om)
    let w : ℤ → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))))
    have hZ_sum_tri : ∀ x : ℤ, ∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * s) x om ^ 2) ∂P N ≤
        3 * (∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂P N +
          ∫⁻ om, ENNReal.ofReal (|Drift_N x om| ^ 2) ∂P N +
          ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂P N) := fun x ↦ by
      have hae_pt : ∀ᵐ om ∂P N, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * s) x om ^ 2) ≤
          ENNReal.ofReal (3 * |Init_N x om| ^ 2) + ENNReal.ofReal (3 * |Drift_N x om| ^ 2) +
            ENNReal.ofReal (3 * |Noise_N x om| ^ 2) := by
        filter_upwards [hae_duhamel] with om ⟨_, _, _, hduh⟩
        have hid := hduh 0 ((N : ℝ) ^ 2 * s) ((N : ℝ) ^ 2 * s) le_rfl
          (mul_nonneg (sq_nonneg _) hs.1.le) le_rfl
          (mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)) x
        simp only [sub_zero] at hid
        have htri : Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ≤
            3 * (|Init_N x om| ^ 2 + |Drift_N x om| ^ 2 + |Noise_N x om| ^ 2) := by
          have heq : Z' ((N : ℝ) ^ 2 * s) x om = Init_N x om + Drift_N x om + Noise_N x om := by
            dsimp only [Init_N, Drift_N, Noise_N]; linarith
          rw [heq]
          exact (sq_add_three_le _ _ _).trans_eq (by simp_rw [sq_abs])
        calc ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * s) x om ^ 2)
            ≤ ENNReal.ofReal (3 * |Init_N x om| ^ 2 + 3 * |Drift_N x om| ^ 2 +
                3 * |Noise_N x om| ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal (3 * |Init_N x om| ^ 2) + ENNReal.ofReal (3 * |Drift_N x om| ^ 2) +
                ENNReal.ofReal (3 * |Noise_N x om| ^ 2) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (lintegral_mono_ae hae_pt).trans_eq ?_
      have h1m0 : AEMeasurable (fun om ↦ ENNReal.ofReal (|Init_N x om| ^ 2)) (P N) :=
        ((continuous_abs.measurable.comp_aemeasurable (hinit.1 x)).pow_const 2).ennreal_ofReal
      have h2m0 : AEMeasurable (fun om ↦ ENNReal.ofReal (|Drift_N x om| ^ 2)) (P N) :=
        ((continuous_abs.measurable.comp_aemeasurable (hdrift.1 x)).pow_const 2).ennreal_ofReal
      have h3m0 : AEMeasurable (fun om ↦ ENNReal.ofReal (|Noise_N x om| ^ 2)) (P N) :=
        ((continuous_abs.measurable.comp_aemeasurable (hnoise.1 x)).pow_const 2).ennreal_ofReal
      have h1m : AEMeasurable (fun om ↦ 3 * ENNReal.ofReal (|Init_N x om| ^ 2)) (P N) :=
        h1m0.const_mul 3
      have h2m : AEMeasurable (fun om ↦ 3 * ENNReal.ofReal (|Drift_N x om| ^ 2)) (P N) :=
        h2m0.const_mul 3
      have h12m : AEMeasurable (fun om ↦ 3 * ENNReal.ofReal (|Init_N x om| ^ 2) +
          3 * ENNReal.ofReal (|Drift_N x om| ^ 2)) (P N) := h1m.add h2m
      have hrew : ∀ (f : Ω N → ℝ) (om : Ω N), ENNReal.ofReal (3 * |f om| ^ 2) =
          3 * ENNReal.ofReal (|f om| ^ 2) := fun f om ↦ by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      simp_rw [hrew]
      rw [lintegral_add_left' h12m _, lintegral_add_left' h1m _,
        lintegral_const_mul'' 3 h1m0, lintegral_const_mul'' 3 h2m0, lintegral_const_mul'' 3 h3m0]
      ring
    have hQ_enn : ENNReal.ofReal (Q s) =
        ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * s) x om ^ 2) ∂P N := by
      have hrew : ∀ x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * s) x om ^ 2) ∂P N =
          ENNReal.ofReal ((N : ℝ)⁻¹ * (Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
            ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂P N)) := fun x ↦ by
        have hint := hZ_int_Z' s hsIcc x
        simp_rw [sq_abs] at hint
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
        dsimp only [w]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      simp_rw [hrew]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (inv_nonneg.mpr hN_pos.le)
          (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)))
        ((hQ_summ s hsIcc).mul_left _), tsum_mul_left]
    have hI_nn : 0 ≤ ∫ u in Ioo (0 : ℝ) s, Q u * (√(s - u))⁻¹ :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦
        mul_nonneg (hQ_ub u ⟨hu.1.le, hu.2.le.trans hs.2⟩).1 (by positivity)
    have hQ_le_enn : ENNReal.ofReal (Q s) ≤
        ENNReal.ofReal (3 * A_init * (√s)⁻¹ +
          3 * (A_drift + A_noise) * ∫ u in Ioo (0 : ℝ) s, Q u * (√(s - u))⁻¹) := by
      rw [hQ_enn]
      calc ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * s) x om ^ 2) ∂P N
          ≤ ∑' x : ℤ, (3 * (w x * ∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂P N) +
              3 * (w x * ∫⁻ om, ENNReal.ofReal (|Drift_N x om| ^ 2) ∂P N) +
              3 * (w x * ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂P N)) :=
            tsum_le_tsum fun x ↦ (mul_le_mul_of_nonneg_left (hZ_sum_tri x) zero_le).trans_eq
              (by ring)
        _ = 3 * (∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂P N) +
              3 * (∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Drift_N x om| ^ 2) ∂P N) +
              3 * (∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂P N) := by
            simp_rw [tsum_add, ← ENNReal.tsum_mul_left]
        _ ≤ 3 * ENNReal.ofReal (A_init * (√s)⁻¹) +
              3 * ENNReal.ofReal (A_drift * ∫ u in Ioo (0 : ℝ) s, Q u * (√(s - u))⁻¹) +
              3 * ENNReal.ofReal (A_noise * ∫ u in Ioo (0 : ℝ) s, Q u * (√(s - u))⁻¹) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hinit.2 zero_le)
              (mul_le_mul_of_nonneg_left hdrift.2 zero_le))
              (mul_le_mul_of_nonneg_left hnoise.2 zero_le)
        _ = ENNReal.ofReal (3 * A_init * (√s)⁻¹ +
              3 * (A_drift + A_noise) * ∫ u in Ioo (0 : ℝ) s, Q u * (√(s - u))⁻¹) := by
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 from by simp,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hQ_le : Q s ≤ 3 * A_init * (√s)⁻¹ +
        3 * (A_drift + A_noise) * ∫ u in Ioo (0 : ℝ) s, Q u * (√(s - u))⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hQ_le_enn
    have hcongr_int : ∫ u in Ioo (0 : ℝ) s, Q u * (√(s - u))⁻¹ =
        ∫ u in Ioo (0 : ℝ) s, (√u * Q u) * (√((s - u) * u))⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [Real.sqrt_mul (sub_nonneg.mpr hu.2.le), mul_inv]
      have hsq : √u ≠ 0 := (Real.sqrt_pos.mpr hu.1).ne'
      field_simp [hsq]
    have hmul_s := mul_le_mul_of_nonneg_left hQ_le (Real.sqrt_nonneg s)
    rw [mul_add] at hmul_s
    conv_rhs at hmul_s =>
      rw [← mul_assoc, mul_comm (√s) (3 * A_init), mul_assoc (3 * A_init),
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hs.1).ne', mul_one, hcongr_int]
    exact hmul_s.trans_eq (by dsimp only [B_vol, A_vol]; ring)
  let M_N : ℝ := √T * (Real.exp ((γ + β) * R) * C₁ * (N : ℝ) *
    ∑' x : ℤ, Real.exp (-|(x : ℝ)| / (N : ℝ)))
  have hgron := gronwall_volterra_narrowWedge (T := T) (B := B_vol) (A := A_vol) (M := M_N)
    hB_vol hA_vol hQ_aesm (fun s hs ↦ mul_nonneg (Real.sqrt_nonneg _)
      (hQ_ub s ⟨hs.1.le, hs.2⟩).1)
    (fun s hs ↦ mul_le_mul (Real.sqrt_le_sqrt hs.2) (hQ_ub s ⟨hs.1.le, hs.2⟩).2
      (hQ_ub s ⟨hs.1.le, hs.2⟩).1 (Real.sqrt_nonneg T))
    hvolterra
  refine ⟨(hQ_summ r ⟨hr.1.le, hr.2⟩).congr fun x ↦ by
    congr 1
    exact integral_congr_ae ((hZ_eq_N r ⟨hr.1.le, hr.2⟩ x).fun_comp (fun v ↦ v ^ 2)), ?_⟩
  rw [← hQ_eq r ⟨hr.1.le, hr.2⟩]
  exact (hgron r hr).trans (by
    dsimp only [M_Q]
    have hsq : √r ≤ √T := Real.sqrt_le_sqrt hr.2
    gcongr)

/-- Microscopic positive-exponential tilted $L^2$ Volterra envelope (cutoff $R \to \infty$):
for every $\gamma \ge 0$, $\sup_{r \in (0, T]} \sqrt{r}\,N^{-1}\sum_x e^{\gamma |x|/N}
\mathbb{E}[Z^N(N^2 r, x)^2] \le M_Q(\gamma)$ eventually in $N$. -/
theorem narrowWedge_exp_L2_envelope {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ M_Q ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (1 ≤ N ∧ ∀ r ∈ Ioc (0 : ℝ) T,
        (∀ x : ℤ, Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * r) x om| ^ 2) (P N)) ∧
        Summable (fun x : ℤ ↦ Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N)) ∧
      ∀ r ∈ Ioc (0 : ℝ) T, √r * ((N : ℝ)⁻¹ * ∑' x : ℤ,
        Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N) ≤ M_Q := by
  obtain ⟨β, M_Q, _hβ, hMQ, hEv⟩ := narrowWedge_tilt_L2_envelope hα hT hSemi hMom hInit hγ
  refine ⟨M_Q, hMQ, ?_⟩
  filter_upwards [hEv] with N ⟨⟨hN, hInt⟩, hBd⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hfin_sum : ∀ r ∈ Ioc (0 : ℝ) T, ∀ s : Finset ℤ,
      ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
        ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N ≤ (N : ℝ) * (M_Q / √r) := fun r hr s ↦ by
    let R : ℝ := ((s.sup Int.natAbs : ℕ) : ℝ)
    have hR_ge : ∀ x ∈ s, |(x : ℝ)| / (N : ℝ) ≤ R := fun x hx ↦ by
      have h1 : x.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hx
      have h2 : |(x : ℝ)| ≤ R := by
        have h3 : (|x| : ℤ) = (x.natAbs : ℤ) := Int.abs_eq_natAbs x
        have h4 : |(x : ℝ)| = (x.natAbs : ℝ) := by
          rw [← Int.cast_abs, h3, Int.cast_natCast]
        rw [h4]; exact Nat.cast_le.mpr h1
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact (div_le_self (abs_nonneg _) hN1).trans h2
    obtain ⟨hsum_R, hbr⟩ := hBd R r hr
    have hle_tsum : (N : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
        ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N ≤ M_Q / √r := by
      have hts_nn : ∀ x : ℤ, 0 ≤ Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
          ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N := fun _ ↦
        mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
      calc (N : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
            ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N
          = (N : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
              ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N := by
            congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [phiTrunc_eq_mul_of_le (hR_ge x hx), mul_div_assoc]
        _ ≤ (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
              ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N := by
            gcongr; exact hsum_R.sum_le_tsum s fun x _ ↦ hts_nn x
        _ ≤ M_Q / √r := (le_div_iff₀ (Real.sqrt_pos.mpr hr.1)).mpr (by linarith)
    exact (inv_mul_le_iff₀ hN_pos).mp hle_tsum
  refine ⟨⟨hN, fun r hr ↦ ⟨hInt r hr, ?_⟩⟩, fun r hr ↦ ?_⟩
  · exact summable_of_sum_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ ↦ sq_nonneg _)) (hfin_sum r hr)
  · have hts : ∑' x : ℤ, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
        ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N ≤ (N : ℝ) * (M_Q / √r) :=
      Real.tsum_le_of_sum_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ sq_nonneg _)) (hfin_sum r hr)
    have hsq_pos : 0 < √r := Real.sqrt_pos.mpr hr.1
    calc √r * ((N : ℝ)⁻¹ * ∑' x : ℤ,
          Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N)
        ≤ √r * ((N : ℝ)⁻¹ * ((N : ℝ) * (M_Q / √r))) := by gcongr
      _ = M_Q := by field_simp [hN_pos.ne', hsq_pos.ne']

/-- Uniform-in-$r$ positive-exponential tilted $L^1$ envelope for the microscopic narrow-wedge
field on $(0, T]$: for every $\gamma \ge 0$, $\sup_{r \in (0, T]} N^{-1}\sum_{x \in \mathbb{Z}}
e^{\gamma |x|/N}\,\mathbb{E}[|Z^N(N^2 r, x)|] \le M_1(\gamma)$ eventually in $N$. -/
theorem narrowWedge_exp_L1_envelope {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ M_1 ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∀ r ∈ Ioc (0 : ℝ) T,
        (∀ x : ℤ, Integrable (fun om ↦ Z N ((N : ℝ) ^ 2 * r) x om) (P N)) ∧
        Summable (fun x : ℤ ↦ Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, |Z N ((N : ℝ) ^ 2 * r) x om| ∂P N) ∧
        (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, |Z N ((N : ℝ) ^ 2 * r) x om| ∂P N ≤ M_1 := by
  let γ₁ : ℝ := 2 * γ + 1
  have hγ₁ : 0 ≤ γ₁ := by dsimp only [γ₁]; linarith
  obtain ⟨M_Q, hMQ_nn, hMQ_ev⟩ := narrowWedge_exp_L2_envelope hα hT hSemi hMom hInit hγ₁
  obtain ⟨κ₁, hκ₁, C₁, hC₁, hMom₁⟩ := hMom 1 le_rfl
  let β : ℝ := 2 * κ₁ + 1
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  let γ' : ℝ := γ + 1
  have hγ'_pos : 0 < γ' := by dsimp only [γ']; linarith
  obtain ⟨C_init, hC_init, hInit_ev⟩ := hInit.weighted_moments γ' hγ'_pos 1 le_rfl
  obtain ⟨C_D, _, C_E, R_m, hCD, _, hCE, hUp⟩ :=
    eventually_exists_upgraded_microscopicHeat hT hSemi
  let L : ℝ := max γ₁ β
  let A_init_L1 : ℝ := 2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) * √C_init
  let A_drift : ℝ := 2 * C_D ^ 2 * T * √T * Real.exp (α * L ^ 2 * Real.cosh L * T / 2)
  let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R_m : ℝ) + 1)
  let A_noise : ℝ := C_cov * 2 * √(2 / α) * Real.exp (α * L ^ 2 * Real.cosh (2 * L) * T)
  let M_1 : ℝ := A_init_L1 + 4 + (Real.pi / 2) * (A_drift + A_noise) * M_Q
  refine ⟨M_1, by dsimp only [M_1, A_init_L1, A_drift, C_cov, A_noise]; positivity, ?_⟩
  filter_upwards [hMQ_ev, hMom₁, hInit_ev, hUp] with N hMQN hMomN hInitN hUpN
  rcases hMQN with ⟨⟨hN, hInt_Z⟩, hMQ_bd⟩
  rcases hInitN with ⟨hZ0_sum, hZ0_int, hZ0_bd⟩
  rcases hUpN with ⟨_, Good, Z', D', E', hU⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT.le
  have hZ_eq_N : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Z' ((N : ℝ) ^ 2 * s) x =ᵐ[P N] Z N ((N : ℝ) ^ 2 * s) x := fun s _ x ↦ by
    filter_upwards [ae_iff.mpr hU.good_null] with om hom
    exact hU.Z'_eq _ _ om (by simpa using hom)
  have hZ_int_Z' : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) (P N) := fun s hs x ↦ by
    have h0 : Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ 2) (P N) := by
      simpa only [mul_one, Nat.cast_one] using (hMomN s hs x).1
    exact h0.congr ((hZ_eq_N s hs x).symm.fun_comp (fun v ↦ |v| ^ 2))
  have hZ_bd_Z' : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N ≤
        C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) := fun s hs x ↦ by
    have heq : ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N =
        ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N :=
      integral_congr_ae ((hZ_eq_N s hs x).fun_comp (fun v ↦ |v| ^ 2))
    rw [heq]; simpa only [pow_one, mul_one, Nat.cast_one] using (hMomN s hs x).2
  have hZ_bd_exp : ∃ β₀ < β, ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) T, ∀ y : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) y om| ^ 2 ∂P N ≤ B * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ)) := by
    refine ⟨2 * κ₁, by dsimp only [β]; linarith, C₁ * (N : ℝ) ^ 2, by positivity, fun s hs y ↦ ?_⟩
    have hs_inv : (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ ≤ (N : ℝ) ^ 2 := inv_add_inv_sq_le hs.1 hN_pos
    exact (hZ_bd_Z' s hs y).trans (by gcongr)
  have hZ_bd_TN : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
      Integrable (fun om ↦ |Z' τ y om| ^ 2) (P N) ∧
      ∫ om, |Z' τ y om| ^ 2 ∂P N ≤ (C₁ * (N : ℝ) ^ 2) *
        Real.exp (2 * (β / (N : ℝ)) * |(y : ℝ)|) := fun τ hτ y ↦ by
    have hs : τ / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
      ⟨div_nonneg hτ.1 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
        (hτ.2.trans_eq (mul_comm _ _))⟩
    have heq_τ : (N : ℝ) ^ 2 * (τ / (N : ℝ) ^ 2) = τ :=
      mul_div_cancel₀ _ (pow_ne_zero 2 hN_pos.ne')
    refine ⟨by simpa [heq_τ] using hZ_int_Z' _ hs y, ?_⟩
    have hbd := hZ_bd_Z' _ hs y
    rw [heq_τ] at hbd
    have hs_inv : (τ / (N : ℝ) ^ 2 + ((N : ℝ) ^ 2)⁻¹)⁻¹ ≤ (N : ℝ) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀
        (add_pos_of_nonneg_of_pos hs.1 (inv_pos.mpr (sq_pos_of_pos hN_pos)))]
      have h0 : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
      nlinarith [hs.1, sq_nonneg (N : ℝ)]
    refine (hbd.trans (by gcongr : C₁ * (τ / (N : ℝ) ^ 2 + ((N : ℝ) ^ 2)⁻¹)⁻¹ *
        Real.exp (2 * κ₁ * |(y : ℝ)| / (N : ℝ)) ≤
      (C₁ * (N : ℝ) ^ 2) * Real.exp (2 * κ₁ * |(y : ℝ)| / (N : ℝ)))).trans ?_
    have hexp : 2 * κ₁ * |(y : ℝ)| / (N : ℝ) ≤ 2 * (β / (N : ℝ)) * |(y : ℝ)| := by
      have hdiv : 2 * κ₁ ≤ 2 * β := by dsimp only [β]; linarith
      calc 2 * κ₁ * |(y : ℝ)| / (N : ℝ) = (2 * κ₁ / (N : ℝ)) * |(y : ℝ)| := by ring
        _ ≤ (2 * β / (N : ℝ)) * |(y : ℝ)| := by gcongr
        _ = 2 * (β / (N : ℝ)) * |(y : ℝ)| := by ring
    gcongr
  have hae_duhamel := exists_ae_exp_growth_and_duhamel_of_upgraded hα hT hN hCD hCE
    hU (by positivity) (div_nonneg hβ_pos.le hN_pos.le)
    (fun τ hτ y ↦ (hZ_bd_TN τ hτ y).1) (fun τ hτ y ↦ (hZ_bd_TN τ hτ y).2)
  have hZ0_sum_γ : ∀ᵐ om ∂P N,
      Summable (fun y : ℤ ↦ Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) := by
    filter_upwards [hZ0_sum, ae_iff.mpr hU.good_null] with om hom hgood
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (fun y ↦ ?_) hom
    rw [hU.Z'_eq 0 y om (by simpa using hgood)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [γ']; linarith)
      (abs_nonneg _)) hN_pos.le
  have hZ0_int_γ : Integrable (fun om ↦ ((N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2) (P N) := by
    let Sγ : Ω N → ℝ := fun om ↦ (N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|
    let Sγ' : Ω N → ℝ := fun om ↦ (N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ' * |(y : ℝ)| / (N : ℝ)) * |Z N 0 y om|
    have h_m : AEMeasurable Sγ (P N) := by
      let S_L : ℕ → Ω N → ℝ := fun Lb om ↦ (N : ℝ)⁻¹ * ∑ y ∈ DiscreteHeat.latticeBox Lb,
        Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|
      have hS_m : ∀ Lb : ℕ, Measurable (S_L Lb) := fun Lb ↦
        measurable_const.mul (Finset.measurable_sum _ fun y _ ↦
          measurable_const.mul (continuous_abs.measurable.comp
            ((hU.Z'_sm 0 ⟨le_rfl, hTN_nn⟩ y).measurable.mono
              ((ℱ N).ambientNullAugmentation (P N) |>.rightCont.le 0) le_rfl)))
      refine aemeasurable_of_tendsto_metrizable_ae' (fun Lb ↦ (hS_m Lb).aemeasurable) ?_
      filter_upwards [hZ0_sum_γ] with om hom
      refine tendsto_const_nhds.mul (hom.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun t ↦ ?_))
      refine ⟨t.sup Int.natAbs, fun Lb hLb y hy ↦ DiscreteHeat.mem_latticeBox_of_le ?_⟩
      have h1 : y.natAbs ≤ Lb := (Finset.le_sup hy).trans hLb
      have h2 : (|y| : ℤ) = (y.natAbs : ℤ) := Int.abs_eq_natAbs y
      omega
    have h0 : Integrable (fun om ↦ Sγ' om ^ 2) (P N) := by
      simpa only [mul_one, Nat.cast_one] using hZ0_int
    refine h0.mono' ((h_m.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [hZ0_sum, hZ0_sum_γ, ae_iff.mpr hU.good_null] with om hom1 hom2 hgood
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle_sum : Sγ om ≤ Sγ' om := by
      dsimp only [Sγ, Sγ']
      refine mul_le_mul_of_nonneg_left (hom2.tsum_le_tsum (fun y ↦ ?_) hom1)
        (inv_nonneg.mpr hN_pos.le)
      rw [hU.Z'_eq 0 y om (by simpa using hgood)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [γ']; linarith)
        (abs_nonneg _)) hN_pos.le
    exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))) hle_sum 2
  have hZ0_bd_γ : ∫ om, ((N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2 ∂P N ≤ C_init := by
    have hle_sum : ∀ᵐ om ∂P N, ((N : ℝ)⁻¹ *
        ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2 ≤
        ((N : ℝ)⁻¹ * ∑' y : ℤ, Real.exp (γ' * |(y : ℝ)| / (N : ℝ)) * |Z N 0 y om|) ^ 2 := by
      filter_upwards [hZ0_sum, hZ0_sum_γ, ae_iff.mpr hU.good_null] with om hom1 hom2 hgood
      refine pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))) ?_ 2
      refine mul_le_mul_of_nonneg_left (hom2.tsum_le_tsum (fun y ↦ ?_) hom1)
        (inv_nonneg.mpr hN_pos.le)
      rw [hU.Z'_eq 0 y om (by simpa using hgood)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [γ']; linarith)
        (abs_nonneg _)) hN_pos.le
    refine (integral_mono_ae hZ0_int_γ (by simpa only [mul_one, Nat.cast_one] using hZ0_int)
      hle_sum).trans ?_
    simpa only [pow_one, mul_one, Nat.cast_one] using hZ0_bd
  have hZ0_L1_γ : ∫ om, (N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om| ∂P N ≤ √C_init := by
    let Sγ : Ω N → ℝ := fun om ↦ (N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|
    have hSγ_nn : ∀ om, 0 ≤ Sγ om := fun om ↦
      mul_nonneg (inv_nonneg.mpr hN_pos.le) (tsum_nonneg fun _ ↦ by positivity)
    have hSγ_aesm : AEStronglyMeasurable Sγ (P N) :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hZ0_int_γ.aestronglyMeasurable).congr
        (.of_forall fun om ↦ Real.sqrt_sq (hSγ_nn om))
    have hsq : (∫ om, |Sγ om| ∂P N) ^ 2 ≤ (P N).real Set.univ * ∫ om, |Sγ om| ^ 2 ∂P N :=
      sq_integral_le_mul_integral_sq (continuous_abs.comp_aestronglyMeasurable hSγ_aesm)
        (hZ0_int_γ.congr (.of_forall fun _ ↦ (sq_abs _).symm))
    simp_rw [show ∀ om, |Sγ om| = Sγ om from fun om ↦ abs_of_nonneg (hSγ_nn om),
      probReal_univ, one_mul] at hsq
    exact Real.le_sqrt_of_sq_le (hsq.trans hZ0_bd_γ)
  have hZ_int_1 : ∀ r ∈ Ioc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ Z N ((N : ℝ) ^ 2 * r) x om) (P N) := fun r hr x ↦ by
    have hr_nn : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) hr.1.le, mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩
    have haes : AEStronglyMeasurable (fun om ↦ Z N ((N : ℝ) ^ 2 * r) x om) (P N) :=
      (((hU.Z'_sm _ hr_nn x).mono
        (((ℱ N).ambientNullAugmentation (P N)).rightCont.le _)).aestronglyMeasurable).congr
        (hZ_eq_N r ⟨hr.1.le, hr.2⟩ x)
    have hmem2 : MemLp (fun om ↦ Z N ((N : ℝ) ^ 2 * r) x om) 2 (P N) :=
      (memLp_two_iff_integrable_sq haes).mpr (by
        simpa only [Real.norm_eq_abs, sq_abs] using (hInt_Z r hr).1 x)
    exact hmem2.integrable one_le_two
  have hfin_L1 : ∀ r ∈ Ioc (0 : ℝ) T, ∀ s : Finset ℤ,
      ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
        ∫ om, |Z N ((N : ℝ) ^ 2 * r) x om| ∂P N ≤ (N : ℝ) * M_1 := fun r hr s ↦ by
    let R : ℝ := ((s.sup Int.natAbs : ℕ) : ℝ)
    have hR_ge : ∀ x ∈ s, |(x : ℝ)| / (N : ℝ) ≤ R := fun x hx ↦ by
      have h1 : x.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hx
      have h2 : |(x : ℝ)| ≤ R := by
        have h3 : (|x| : ℤ) = (x.natAbs : ℤ) := Int.abs_eq_natAbs x
        have h4 : |(x : ℝ)| = (x.natAbs : ℝ) := by
          rw [← Int.cast_abs, h3, Int.cast_natCast]
        rw [h4]; exact Nat.cast_le.mpr h1
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact (div_le_self (abs_nonneg _) hN1).trans h2
    have hQ_props := narrowWedge_tilt_Q_props hT hN hU hγ₁ hκ₁ hC₁ R hZ_int_Z' hZ_bd_Z'
    have hinit := narrowWedge_tilt_init_sum_le (R := 0) hα hT hr hγ hβ_pos.le hC_init hN hU
      hZ0_sum_γ hZ0_int_γ hZ0_bd_γ
    have hnoise := narrowWedge_tilt_noise_sum_le (R := R) hα hT hr hγ₁ hβ_pos.le hN hCE hU
      hZ_int_Z' hZ_bd_exp
      (hae_duhamel.mono fun om ⟨Cω, hCω, hbd, _⟩ ↦
        ⟨Cω, hCω, fun τ hτ y ↦ (hbd τ hτ y).2.2⟩)
      hQ_props.2.2
    have hdrift := narrowWedge_tilt_drift_sum_le (R := R) hα hT hr hγ₁ hβ_pos.le hN hCD hU
      hZ_int_Z' hZ_bd_exp hae_duhamel hinit.1 hnoise.1 hQ_props.2.2
    let Q_R : ℝ → ℝ := fun u ↦ (N : ℝ)⁻¹ * ∑' y : ℤ,
      Real.exp (phiTrunc γ₁ β R (|(y : ℝ)| / (N : ℝ))) *
        ∫ om, Z' ((N : ℝ) ^ 2 * u) y om ^ 2 ∂P N
    have hQ_le_M : ∀ u ∈ Ioc (0 : ℝ) T, Q_R u ≤ M_Q * (√u)⁻¹ := fun u hu ↦ by
      have hQ_term : ∀ y : ℤ,
          Real.exp (phiTrunc γ₁ β R (|(y : ℝ)| / (N : ℝ))) *
            ∫ om, Z' ((N : ℝ) ^ 2 * u) y om ^ 2 ∂P N ≤
          Real.exp (γ₁ * |(y : ℝ)| / (N : ℝ)) *
            ∫ om, Z N ((N : ℝ) ^ 2 * u) y om ^ 2 ∂P N := fun y ↦ by
        rw [integral_congr_ae ((hZ_eq_N u ⟨hu.1.le, hu.2⟩ y).mono fun _ h ↦ congrArg (· ^ 2) h)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (integral_nonneg fun _ ↦ sq_nonneg _)
        exact (phiTrunc_le_mul (add_nonneg hγ₁ hβ_pos.le)).trans_eq (by ring)
      have hts_le : ∑' y : ℤ, Real.exp (phiTrunc γ₁ β R (|(y : ℝ)| / (N : ℝ))) *
            ∫ om, Z' ((N : ℝ) ^ 2 * u) y om ^ 2 ∂P N ≤
          ∑' y : ℤ, Real.exp (γ₁ * |(y : ℝ)| / (N : ℝ)) *
            ∫ om, Z N ((N : ℝ) ^ 2 * u) y om ^ 2 ∂P N :=
        (hQ_props.1 u ⟨hu.1.le, hu.2⟩).tsum_le_tsum hQ_term (hInt_Z u hu).2
      have hQ_le_ts : Q_R u ≤ (N : ℝ)⁻¹ * ∑' y : ℤ,
          Real.exp (γ₁ * |(y : ℝ)| / (N : ℝ)) * ∫ om, Z N ((N : ℝ) ^ 2 * u) y om ^ 2 ∂P N :=
        mul_le_mul_of_nonneg_left hts_le (inv_nonneg.mpr hN_pos.le)
      exact hQ_le_ts.trans ((le_div_iff₀' (Real.sqrt_pos.mpr hu.1)).mpr (hMQ_bd u hu) |>.trans_eq
        (div_eq_mul_inv _ _))
    have hInt_Q_beta : ∫ u in Ioo (0 : ℝ) r, Q_R u * (√(r - u))⁻¹ ≤ Real.pi * M_Q := by
      have hsub : Ioo (0 : ℝ) r ⊆ Ioc 0 T := fun u hu ↦ ⟨hu.1, hu.2.le.trans hr.2⟩
      have hQ_aesm : AEStronglyMeasurable (fun u ↦ Q_R u * (√(r - u))⁻¹)
          (volume.restrict (Ioo 0 r)) := by
        have h1 : AEStronglyMeasurable (fun u : ℝ ↦ √u * Q_R u) (volume.restrict (Ioo 0 r)) :=
          hQ_props.2.2.mono_set hsub
        have h2 : AEStronglyMeasurable (fun u : ℝ ↦ (√u)⁻¹ * (√u * Q_R u))
            (volume.restrict (Ioo 0 r)) :=
          (Real.continuous_sqrt.measurable.inv.aestronglyMeasurable).mul h1
        have h3 : AEStronglyMeasurable Q_R (volume.restrict (Ioo 0 r)) := by
          refine h2.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hsq : √u ≠ 0 := (Real.sqrt_pos.mpr hu.1).ne'
          field_simp [hsq]
        exact h3.mul
          ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable.inv
            |>.aestronglyMeasurable)
      have hdom_i : IntegrableOn (fun u : ℝ ↦ (√((r - u) * u))⁻¹) (Ioo 0 r) volume := by
        simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt hr.1
      have hdom : IntegrableOn (fun u : ℝ ↦ M_Q * (√((r - u) * u))⁻¹) (Ioo 0 r) volume :=
        hdom_i.const_mul M_Q
      have hQ_int : IntegrableOn (fun u ↦ Q_R u * (√(r - u))⁻¹) (Ioo 0 r) volume := by
        refine hdom.mono' hQ_aesm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hnn := (hQ_props.2.1 u ⟨hu.1.le, hu.2.le.trans hr.2⟩).1
        rw [Real.norm_of_nonneg (mul_nonneg hnn (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
        have hle := mul_le_mul_of_nonneg_right (hQ_le_M u ⟨hu.1, hu.2.le.trans hr.2⟩)
          (inv_nonneg.mpr (Real.sqrt_nonneg (r - u)))
        refine hle.trans_eq ?_
        rw [Real.sqrt_mul (sub_nonneg.mpr hu.2.le), mul_inv]
        ring
      have hmono := setIntegral_mono_on hQ_int hdom measurableSet_Ioo fun u hu ↦ by
        have hle := mul_le_mul_of_nonneg_right (hQ_le_M u ⟨hu.1, hu.2.le.trans hr.2⟩)
          (inv_nonneg.mpr (Real.sqrt_nonneg (r - u)))
        refine hle.trans_eq ?_
        rw [Real.sqrt_mul (sub_nonneg.mpr hu.2.le), mul_inv]
        ring
      refine hmono.trans_eq ?_
      have hpi_eq : ∫ u in Ioo 0 r, (√((r - u) * u))⁻¹ = Real.pi := by
        simpa only [sub_zero] using integral_Ioo_inv_sqrt_mul_sqrt hr.1
      rw [integral_const_mul, hpi_eq]
      ring
    let Init_N : ℤ → Ω N → ℝ := fun x om ↦
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om
    let Drift_N : ℤ → Ω N → ℝ := fun x om ↦
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * r), ∑' y : ℤ,
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r - u) (x - y) * D' u y om
    let Noise_N : ℤ → Ω N → ℝ := fun x om ↦
      (microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * r) x om -
        microscopicHeatMartingale α Z' D' 0 x om) +
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * r), ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r - u)) (x - y) *
          (microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' 0 y om)
    have hInit_enn : ∫⁻ om, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ x ∈ s,
        Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |Init_N x om|) ∂P N ≤ ENNReal.ofReal A_init_L1 := by
      have hae_I : ∀ᵐ om ∂P N, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ x ∈ s,
          Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |Init_N x om|) ≤
          ENNReal.ofReal ((2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2)) *
            ((N : ℝ)⁻¹ * ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|)) := by
        filter_upwards [hZ0_sum_γ] with om hom
        refine ENNReal.ofReal_le_ofReal ?_
        have hker_sum : ∀ x : ℤ, Summable fun y : ℤ ↦
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om| :=
          fun x ↦ Summable.of_nonneg_of_le
            (fun y ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (abs_nonneg _))
            (fun y ↦ mul_le_mul (DiscreteHeat.discreteHeatKernel_le_one _ _ _)
              (le_mul_of_one_le_left (abs_nonneg _)
                (Real.one_le_exp (div_nonneg (mul_nonneg hγ (abs_nonneg (y : ℝ))) hN_pos.le)))
              (abs_nonneg _) zero_le_one)
            (by simpa only [one_mul] using hom)
        have hpt_x : ∀ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |Init_N x om| ≤
            ∑' y : ℤ, (Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) * |Z' 0 y om| :=
          fun x _ ↦ by
            have habs : |Init_N x om| ≤ ∑' y : ℤ,
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om| := by
              have hsn : Summable fun y : ℤ ↦
                  ‖DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om‖ :=
                (hker_sum x).congr fun y ↦ by
                  rw [Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
              refine (norm_tsum_le_tsum_norm hsn).trans_eq ?_
              refine tsum_congr fun y ↦ ?_
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
            calc Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |Init_N x om|
                ≤ Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * ∑' y : ℤ,
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om| :=
                  mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
              _ = ∑' y : ℤ, (Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) * |Z' 0 y om| := by
                  rw [← tsum_mul_left]; refine tsum_congr fun y ↦ by ring
        have hsum_swap : ∑ x ∈ s, ∑' y : ℤ, (Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) * |Z' 0 y om| =
            ∑' y : ℤ, (∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) * |Z' 0 y om| := by
          rw [← Summable.tsum_finsetSum (fun x _ ↦ ((hker_sum x).mul_left _).congr
            fun y ↦ by ring)]
          refine tsum_congr fun y ↦ ?_
          rw [Finset.sum_mul]
        have hy_bd : ∀ y : ℤ,
            (∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) * |Z' 0 y om| ≤
            (2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2)) *
              (Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) := fun y ↦ by
          have hker_y_sum : Summable fun x : ℤ ↦
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - x) *
                Real.exp (γ * |(x : ℝ)| / (N : ℝ)) := by
            have h0 : Summable fun w : ℤ ↦
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
                  Real.exp ((γ / (N : ℝ)) * |(w : ℝ)|) :=
              DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * r) (γ / (N : ℝ))
            have h1 : Summable fun x : ℤ ↦
                Real.exp (γ * |(y : ℝ)| / (N : ℝ)) *
                  (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - x) *
                    Real.exp ((γ / (N : ℝ)) * |((y - x : ℤ) : ℝ)|)) :=
              (((Equiv.subLeft y).summable_iff).mpr h0).mul_left _
            refine Summable.of_nonneg_of_le
              (fun _ ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
                (Real.exp_pos _).le)
              (fun x ↦ ?_) h1
            have htri : |(x : ℝ)| ≤ |(y : ℝ)| + |((y - x : ℤ) : ℝ)| := by
              have : (x : ℝ) = (y : ℝ) - ((y - x : ℤ) : ℝ) := by push_cast; ring
              rw [this]; exact abs_sub _ _
            have hexp : γ * |(x : ℝ)| / (N : ℝ) ≤
                γ * |(y : ℝ)| / (N : ℝ) + (γ / (N : ℝ)) * |((y - x : ℤ) : ℝ)| := by
              calc γ * |(x : ℝ)| / (N : ℝ)
                  ≤ γ * (|(y : ℝ)| + |((y - x : ℤ) : ℝ)|) / (N : ℝ) := by gcongr
                _ = γ * |(y : ℝ)| / (N : ℝ) + (γ / (N : ℝ)) * |((y - x : ℤ) : ℝ)| := by ring
            calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - x) *
                  Real.exp (γ * |(x : ℝ)| / (N : ℝ))
                ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - x) *
                    Real.exp (γ * |(y : ℝ)| / (N : ℝ) + (γ / (N : ℝ)) * |((y - x : ℤ) : ℝ)|) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
                    (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
              _ = _ := by rw [Real.exp_add]; ring
          have hker_tsum := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hr.1.le hγ hN y
          have hs_le : ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ≤
              2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
                Real.exp (γ * |(y : ℝ)| / (N : ℝ)) := by
            calc ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                  DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)
                = ∑ x ∈ s, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - x) *
                    Real.exp (γ * |(x : ℝ)| / (N : ℝ)) := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  rw [← neg_sub x y, DiscreteHeat.discreteHeatKernel_neg_space]; ring
              _ ≤ ∑' x : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - x) *
                    Real.exp (γ * |(x : ℝ)| / (N : ℝ)) :=
                  hker_y_sum.sum_le_tsum s fun _ _ ↦
                    mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le
              _ ≤ 2 * Real.exp (α * γ ^ 2 * Real.cosh γ * r / 2) *
                    Real.exp (γ * |(y : ℝ)| / (N : ℝ)) := hker_tsum
              _ ≤ 2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
                    Real.exp (γ * |(y : ℝ)| / (N : ℝ)) := by
                  have hcosh : 0 ≤ Real.cosh γ := (Real.cosh_pos γ).le
                  gcongr; exact hr.2
          calc (∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                  DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) * |Z' 0 y om|
              ≤ (2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
                  Real.exp (γ * |(y : ℝ)| / (N : ℝ))) * |Z' 0 y om| :=
                mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)
            _ = _ := by ring
        calc (N : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |Init_N x om|
            ≤ (N : ℝ)⁻¹ * ∑ x ∈ s, ∑' y : ℤ, (Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) * |Z' 0 y om| :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_x) (inv_nonneg.mpr hN_pos.le)
          _ = (N : ℝ)⁻¹ * ∑' y : ℤ, (∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) * |Z' 0 y om| := by
              rw [hsum_swap]
          _ ≤ (N : ℝ)⁻¹ * ∑' y : ℤ, (2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2)) *
                (Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) :=
              mul_le_mul_of_nonneg_left
                ((Summable.of_nonneg_of_le
                  (fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦
                    mul_nonneg (Real.exp_pos _).le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
                    (abs_nonneg _))
                  hy_bd (hom.mul_left _)).tsum_le_tsum hy_bd (hom.mul_left _))
                (inv_nonneg.mpr hN_pos.le)
          _ = (2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2)) *
                ((N : ℝ)⁻¹ * ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) := by
              rw [tsum_mul_left]; ring
      refine (lintegral_mono_ae hae_I).trans ?_
      let Sγ : Ω N → ℝ := fun om ↦ (N : ℝ)⁻¹ *
        ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|
      have hSγ_int : Integrable (fun om ↦
          (2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2)) * Sγ om) (P N) := by
        have hmem2 : MemLp Sγ 2 (P N) := by
          have h_m : AEMeasurable Sγ (P N) := by
            let S_L : ℕ → Ω N → ℝ := fun Lb om ↦ (N : ℝ)⁻¹ * ∑ y ∈ DiscreteHeat.latticeBox Lb,
              Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|
            have hS_m : ∀ Lb : ℕ, Measurable (S_L Lb) := fun Lb ↦
              measurable_const.mul (Finset.measurable_sum _ fun y _ ↦
                measurable_const.mul (continuous_abs.measurable.comp
                  ((hU.Z'_sm 0 ⟨le_rfl, hTN_nn⟩ y).measurable.mono
                    ((ℱ N).ambientNullAugmentation (P N) |>.rightCont.le 0) le_rfl)))
            refine aemeasurable_of_tendsto_metrizable_ae' (fun Lb ↦ (hS_m Lb).aemeasurable) ?_
            filter_upwards [hZ0_sum_γ] with om hom
            refine tendsto_const_nhds.mul (hom.hasSum.comp (Filter.tendsto_atTop_atTop.mpr
              fun t ↦ ?_))
            refine ⟨t.sup Int.natAbs, fun Lb hLb y hy ↦ DiscreteHeat.mem_latticeBox_of_le ?_⟩
            have h1 : y.natAbs ≤ Lb := (Finset.le_sup hy).trans hLb
            have h2 : (|y| : ℤ) = (y.natAbs : ℤ) := Int.abs_eq_natAbs y
            omega
          exact (memLp_two_iff_integrable_sq h_m.aestronglyMeasurable).mpr
            (by simpa using hZ0_int_γ)
        exact (hmem2.integrable one_le_two).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hSγ_int
        (.of_forall fun _ ↦ mul_nonneg (by positivity)
          (mul_nonneg (inv_nonneg.mpr hN_pos.le) (tsum_nonneg fun _ ↦ by positivity))),
        integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_left hZ0_L1_γ (by positivity)
    let expSum : ℝ := (N : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (-|(x : ℝ)| / (N : ℝ))
    have hexpSum_le : expSum ≤ 4 := by
      obtain ⟨hse, hle4⟩ := tsum_exp_neg_abs_div_le hN
      dsimp only [expSum]
      calc (N : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (-|(x : ℝ)| / (N : ℝ))
          ≤ (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
            gcongr; exact hse.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le
        _ ≤ (N : ℝ)⁻¹ * (4 * (N : ℝ)) := by gcongr
        _ = 4 := by field_simp [hN_pos.ne']
    have hDN_enn : ∀ (F : ℤ → Ω N → ℝ) (A_F : ℝ) (_hFA : 0 ≤ A_F)
        (_hFaem : ∀ x : ℤ, AEMeasurable (F x) (P N))
        (hFbd : ∑' x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
          Real.exp (phiTrunc γ₁ β R (|(x : ℝ)| / (N : ℝ)))) *
          ∫⁻ om, ENNReal.ofReal (|F x om| ^ 2) ∂P N ≤
          ENNReal.ofReal (A_F * ∫ u in Ioo (0 : ℝ) r, Q_R u * (√(r - u))⁻¹)),
        ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
          ∫⁻ om, ENNReal.ofReal (|F x om|) ∂P N ≤
        ENNReal.ofReal (2⁻¹ * expSum + 2⁻¹ * (A_F * (Real.pi * M_Q))) :=
      fun F A_F hFA hFaem hFbd ↦ by
        have hpt_f : ∀ x ∈ s, ∀ om : Ω N,
            ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
              ENNReal.ofReal (|F x om|) ≤
            ENNReal.ofReal (2⁻¹ * (N : ℝ)⁻¹ * Real.exp (-|(x : ℝ)| / (N : ℝ))) +
              ENNReal.ofReal 2⁻¹ *
                (ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (phiTrunc γ₁ β R (|(x : ℝ)| / (N : ℝ)))) *
                  ENNReal.ofReal (|F x om| ^ 2)) := fun x hx om ↦ by
          have hu_eq : 2⁻¹ * (N : ℝ)⁻¹ * Real.exp (-|(x : ℝ)| / (N : ℝ)) +
              2⁻¹ * ((N : ℝ)⁻¹ * Real.exp (phiTrunc γ₁ β R (|(x : ℝ)| / (N : ℝ))) *
                |F x om| ^ 2) =
              (N : ℝ)⁻¹ * (2⁻¹ * Real.exp (-|(x : ℝ)| / (N : ℝ)) +
                2⁻¹ * (Real.exp (γ₁ * (|(x : ℝ)| / (N : ℝ))) * |F x om| ^ 2)) := by
            rw [phiTrunc_eq_mul_of_le (hR_ge x hx)]; ring
          have hamgm : Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |F x om| ≤
              2⁻¹ * Real.exp (-|(x : ℝ)| / (N : ℝ)) +
                2⁻¹ * (Real.exp (γ₁ * (|(x : ℝ)| / (N : ℝ))) * |F x om| ^ 2) := by
            let u : ℝ := Real.exp (-((2 : ℝ)⁻¹ * |(x : ℝ)| / (N : ℝ)))
            let v : ℝ := Real.exp ((γ + 2⁻¹) * |(x : ℝ)| / (N : ℝ)) * |F x om|
            have huv : u * v = Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |F x om| := by
              dsimp only [u, v]
              rw [← mul_assoc, ← Real.exp_add]
              congr 2; ring
            have hu2 : u ^ 2 = Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
              dsimp only [u]; rw [sq, ← Real.exp_add]; congr 1; ring
            have hv2 : v ^ 2 = Real.exp (γ₁ * (|(x : ℝ)| / (N : ℝ))) * |F x om| ^ 2 := by
              dsimp only [v, γ₁]
              rw [mul_pow, sq, ← Real.exp_add]
              congr 1; congr 1; ring
            have hsq_nn : 0 ≤ (u - v) ^ 2 := sq_nonneg _
            linarith [huv, hu2, hv2]
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), hu_eq, mul_assoc]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hamgm (inv_nonneg.mpr hN_pos.le))
        have hterm_lint : ∀ x ∈ s,
            ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
              ∫⁻ om, ENNReal.ofReal (|F x om|) ∂P N ≤
            ENNReal.ofReal (2⁻¹ * (N : ℝ)⁻¹ * Real.exp (-|(x : ℝ)| / (N : ℝ))) +
              ENNReal.ofReal 2⁻¹ *
                (ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (phiTrunc γ₁ β R (|(x : ℝ)| / (N : ℝ)))) *
                  ∫⁻ om, ENNReal.ofReal (|F x om| ^ 2) ∂P N) := fun x hx ↦ by
          have hm1 : AEMeasurable (fun om ↦ ENNReal.ofReal ((N : ℝ)⁻¹ *
              Real.exp (γ * |(x : ℝ)| / (N : ℝ))) * ENNReal.ofReal (|F x om|)) (P N) :=
            measurable_const.aemeasurable.mul
              ((continuous_abs.measurable.comp_aemeasurable (hFaem x)).ennreal_ofReal)
          have hm2 : AEMeasurable (fun om ↦ ENNReal.ofReal (|F x om| ^ 2)) (P N) :=
            ((continuous_abs.measurable.comp_aemeasurable (hFaem x)).pow_const 2).ennreal_ofReal
          have hm_in : AEMeasurable (fun om ↦ ENNReal.ofReal ((N : ℝ)⁻¹ *
              Real.exp (phiTrunc γ₁ β R (|(x : ℝ)| / (N : ℝ)))) *
              ENNReal.ofReal (|F x om| ^ 2)) (P N) :=
            hm2.const_mul _
          calc ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
                ∫⁻ om, ENNReal.ofReal (|F x om|) ∂P N
              = ∫⁻ om, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
                  ENNReal.ofReal (|F x om|) ∂P N :=
                (lintegral_const_mul'' _ ((continuous_abs.measurable.comp_aemeasurable
                  (hFaem x)).ennreal_ofReal)).symm
            _ ≤ ∫⁻ om, (ENNReal.ofReal (2⁻¹ * (N : ℝ)⁻¹ * Real.exp (-|(x : ℝ)| / (N : ℝ))) +
                  ENNReal.ofReal 2⁻¹ * (ENNReal.ofReal ((N : ℝ)⁻¹ *
                    Real.exp (phiTrunc γ₁ β R (|(x : ℝ)| / (N : ℝ)))) *
                    ENNReal.ofReal (|F x om| ^ 2))) ∂P N :=
                lintegral_mono (hpt_f x hx)
            _ = ENNReal.ofReal (2⁻¹ * (N : ℝ)⁻¹ * Real.exp (-|(x : ℝ)| / (N : ℝ))) +
                  ENNReal.ofReal 2⁻¹ * (ENNReal.ofReal ((N : ℝ)⁻¹ *
                    Real.exp (phiTrunc γ₁ β R (|(x : ℝ)| / (N : ℝ)))) *
                    ∫⁻ om, ENNReal.ofReal (|F x om| ^ 2) ∂P N) := by
                rw [lintegral_add_left' measurable_const.aemeasurable, lintegral_const,
                  measure_univ, mul_one,
                  lintegral_const_mul'' _ hm_in, lintegral_const_mul'' _ hm2]
        calc ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
              ∫⁻ om, ENNReal.ofReal (|F x om|) ∂P N
            ≤ ∑ x ∈ s, (ENNReal.ofReal (2⁻¹ * (N : ℝ)⁻¹ * Real.exp (-|(x : ℝ)| / (N : ℝ))) +
                ENNReal.ofReal 2⁻¹ *
                  (ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (phiTrunc γ₁ β R (|(x : ℝ)| / (N : ℝ)))) *
                    ∫⁻ om, ENNReal.ofReal (|F x om| ^ 2) ∂P N)) := Finset.sum_le_sum hterm_lint
          _ = (∑ x ∈ s, ENNReal.ofReal (2⁻¹ * (N : ℝ)⁻¹ * Real.exp (-|(x : ℝ)| / (N : ℝ)))) +
                ENNReal.ofReal 2⁻¹ * ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ *
                  Real.exp (phiTrunc γ₁ β R (|(x : ℝ)| / (N : ℝ)))) *
                  ∫⁻ om, ENNReal.ofReal (|F x om| ^ 2) ∂P N := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ ENNReal.ofReal (2⁻¹ * expSum) + ENNReal.ofReal 2⁻¹ *
                ENNReal.ofReal (A_F * ∫ u in Ioo (0 : ℝ) r, Q_R u * (√(r - u))⁻¹) := by
              refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ zero_le)
              · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
                refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
                dsimp only [expSum]; rw [← Finset.mul_sum]; ring
              · exact (sum_le_tsum s).trans hFbd
          _ ≤ ENNReal.ofReal (2⁻¹ * expSum) + ENNReal.ofReal 2⁻¹ *
                ENNReal.ofReal (A_F * (Real.pi * M_Q)) := by
              gcongr
          _ = ENNReal.ofReal (2⁻¹ * expSum + 2⁻¹ * (A_F * (Real.pi * M_Q))) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hDrift_bd := hDN_enn Drift_N A_drift (by dsimp only [A_drift]; positivity)
      hdrift.1 hdrift.2
    have hNoise_bd := hDN_enn Noise_N A_noise (by dsimp only [A_noise, C_cov]; positivity)
      hnoise.1 hnoise.2
    have hZ_enn : ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
          ∫⁻ om, ENNReal.ofReal (|Z N ((N : ℝ) ^ 2 * r) x om|) ∂P N ≤
        ENNReal.ofReal M_1 := by
      have hlhs_eq : ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
            ∫⁻ om, ENNReal.ofReal (|Z N ((N : ℝ) ^ 2 * r) x om|) ∂P N =
          ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
            ∫⁻ om, ENNReal.ofReal (|Z' ((N : ℝ) ^ 2 * r) x om|) ∂P N := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hZ_eq_N r ⟨hr.1.le, hr.2⟩ x] with om hom
        rw [hom]
      rw [hlhs_eq]
      have hpt_Z' : ∀ᵐ om ∂P N,
          ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
            ENNReal.ofReal (|Z' ((N : ℝ) ^ 2 * r) x om|) ≤
          ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
              |Init_N x om|) +
            ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
              ENNReal.ofReal (|Drift_N x om|) +
            ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
              ENNReal.ofReal (|Noise_N x om|) := by
        filter_upwards [hae_duhamel] with om ⟨_, _, _, hduh⟩
        have htri_x : ∀ x ∈ s, |Z' ((N : ℝ) ^ 2 * r) x om| ≤
            |Init_N x om| + |Drift_N x om| + |Noise_N x om| := fun x _ ↦ by
          have hid := hduh 0 ((N : ℝ) ^ 2 * r) ((N : ℝ) ^ 2 * r) le_rfl
            (mul_nonneg (sq_nonneg _) hr.1.le) le_rfl
            (mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)) x
          simp only [sub_zero] at hid
          have heq : Z' ((N : ℝ) ^ 2 * r) x om = Init_N x om + Drift_N x om + Noise_N x om := by
            dsimp only [Init_N, Drift_N, Noise_N]; linarith
          rw [heq]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hrew : ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
              |Init_N x om|) =
            ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
              ENNReal.ofReal (|Init_N x om|) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        rw [hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (htri_x x hx)) zero_le
      have hZ'_aem : ∀ x : ℤ, AEMeasurable (fun om ↦ Z' ((N : ℝ) ^ 2 * r) x om) (P N) := fun x ↦
        ((hU.Z'_sm _ ⟨mul_nonneg (sq_nonneg _) hr.1.le,
          mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩ x).mono
          (((ℱ N).ambientNullAugmentation (P N)).rightCont.le _)).aestronglyMeasurable.aemeasurable
      have hswap_F : ∀ (F : ℤ → Ω N → ℝ), (∀ x : ℤ, AEMeasurable (F x) (P N)) →
          ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
            ∫⁻ om, ENNReal.ofReal (|F x om|) ∂P N =
          ∫⁻ om, ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
            ENNReal.ofReal (|F x om|) ∂P N := fun F hFa ↦ by
        have hF_aem : ∀ x : ℤ, AEMeasurable (fun om ↦
            ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
              ENNReal.ofReal (|F x om|)) (P N) := fun x ↦
          ((continuous_abs.measurable.comp_aemeasurable (hFa x)).ennreal_ofReal).const_mul _
        symm
        rw [lintegral_finsetSum' s fun x _ ↦ hF_aem x]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact lintegral_const_mul'' _ ((continuous_abs.measurable.comp_aemeasurable
          (hFa x)).ennreal_ofReal)
      rw [hswap_F _ hZ'_aem]
      refine (lintegral_mono_ae hpt_Z').trans ?_
      have hm1 : AEMeasurable (fun om ↦ ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ x ∈ s,
          Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |Init_N x om|)) (P N) := by
        simpa using ((Finset.aemeasurable_sum s fun x _ ↦
          (continuous_abs.measurable.comp_aemeasurable (hinit.1 x)).const_mul
            (Real.exp (γ * |(x : ℝ)| / (N : ℝ)))).const_mul (N : ℝ)⁻¹).ennreal_ofReal
      have hm2 : AEMeasurable (fun om ↦ ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ *
          Real.exp (γ * |(x : ℝ)| / (N : ℝ))) * ENNReal.ofReal (|Drift_N x om|)) (P N) := by
        rw [show (fun om ↦ ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ *
            Real.exp (γ * |(x : ℝ)| / (N : ℝ))) * ENNReal.ofReal (|Drift_N x om|)) =
            ∑ x ∈ s, fun om ↦ ENNReal.ofReal ((N : ℝ)⁻¹ *
            Real.exp (γ * |(x : ℝ)| / (N : ℝ))) * ENNReal.ofReal (|Drift_N x om|) from
          funext fun om ↦ by rw [Finset.sum_apply]]
        exact Finset.aemeasurable_sum s fun x _ ↦
          ((continuous_abs.measurable.comp_aemeasurable (hdrift.1 x)).ennreal_ofReal).const_mul _
      have hm3 : AEMeasurable (fun om ↦ ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ *
          Real.exp (γ * |(x : ℝ)| / (N : ℝ))) * ENNReal.ofReal (|Noise_N x om|)) (P N) := by
        rw [show (fun om ↦ ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ *
            Real.exp (γ * |(x : ℝ)| / (N : ℝ))) * ENNReal.ofReal (|Noise_N x om|)) =
            ∑ x ∈ s, fun om ↦ ENNReal.ofReal ((N : ℝ)⁻¹ *
            Real.exp (γ * |(x : ℝ)| / (N : ℝ))) * ENNReal.ofReal (|Noise_N x om|) from
          funext fun om ↦ by rw [Finset.sum_apply]]
        exact Finset.aemeasurable_sum s fun x _ ↦
          ((continuous_abs.measurable.comp_aemeasurable (hnoise.1 x)).ennreal_ofReal).const_mul _
      have hm12 : AEMeasurable (fun om ↦
          ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ x ∈ s,
            Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |Init_N x om|) +
          ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ *
            Real.exp (γ * |(x : ℝ)| / (N : ℝ))) * ENNReal.ofReal (|Drift_N x om|)) (P N) :=
        hm1.add hm2
      rw [lintegral_add_left' hm12, lintegral_add_left' hm1,
        ← hswap_F Drift_N hdrift.1, ← hswap_F Noise_N hnoise.1]
      calc ∫⁻ om, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ x ∈ s,
              Real.exp (γ * |(x : ℝ)| / (N : ℝ)) * |Init_N x om|) ∂P N +
            ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
              ∫⁻ om, ENNReal.ofReal (|Drift_N x om|) ∂P N +
            ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
              ∫⁻ om, ENNReal.ofReal (|Noise_N x om|) ∂P N
          ≤ ENNReal.ofReal A_init_L1 +
              ENNReal.ofReal (2⁻¹ * expSum + 2⁻¹ * (A_drift * (Real.pi * M_Q))) +
              ENNReal.ofReal (2⁻¹ * expSum + 2⁻¹ * (A_noise * (Real.pi * M_Q))) :=
            add_le_add (add_le_add hInit_enn hDrift_bd) hNoise_bd
        _ = ENNReal.ofReal (A_init_L1 + expSum +
              (Real.pi / 2) * (A_drift + A_noise) * M_Q) := by
            rw [← ENNReal.ofReal_add (by dsimp only [A_init_L1]; positivity) (by positivity),
              ← ENNReal.ofReal_add (by dsimp only [A_init_L1]; positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal M_1 := ENNReal.ofReal_le_ofReal (by dsimp only [M_1]; linarith)
    have hZ_real : (N : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
        ∫ om, |Z N ((N : ℝ) ^ 2 * r) x om| ∂P N ≤ M_1 := by
      have h_eq : ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
            ∫ om, |Z N ((N : ℝ) ^ 2 * r) x om| ∂P N) =
          ∑ x ∈ s, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (γ * |(x : ℝ)| / (N : ℝ))) *
            ∫⁻ om, ENNReal.ofReal (|Z N ((N : ℝ) ^ 2 * r) x om|) ∂P N := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal (hZ_int_1 r hr x).abs
            (.of_forall fun _ ↦ abs_nonneg _)]
      rw [← h_eq] at hZ_enn
      exact (ENNReal.ofReal_le_ofReal_iff (by
        dsimp only [M_1, A_init_L1, A_drift, C_cov, A_noise]; positivity)).mp hZ_enn
    exact (inv_mul_le_iff₀ hN_pos).mp hZ_real
  refine ⟨hN, fun r hr ↦ ⟨hZ_int_1 r hr, ?_, ?_⟩⟩
  · exact summable_of_sum_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ ↦ abs_nonneg _)) (hfin_L1 r hr)
  · have hts := Real.tsum_le_of_sum_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ abs_nonneg _)) (hfin_L1 r hr)
    calc (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, |Z N ((N : ℝ) ^ 2 * r) x om| ∂P N
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * M_1) := by gcongr
      _ = M_1 := inv_mul_cancel_left₀ hN_pos.ne' M_1

end TiltedEnvelopes

/-- `duhamelNoiseTerm` reverses sign under negation of the martingale field. -/
@[simp] lemma duhamelNoiseTerm_neg (α a τ : ℝ) (x : ℤ) (m : ℝ → ℤ → ℝ) :
    duhamelNoiseTerm α a τ x (-m) = -duhamelNoiseTerm α a τ x m := by
  simp only [duhamelNoiseTerm_def, Pi.neg_apply]
  have hsub (u : ℝ) (y : ℤ) : -m u y - -m a y = -(m u y - m a y) := by ring
  simp_rw [hsub, mul_neg, tsum_neg, intervalIntegral.integral_neg]
  ring

end ProbabilityTheory.MicroscopicLimit

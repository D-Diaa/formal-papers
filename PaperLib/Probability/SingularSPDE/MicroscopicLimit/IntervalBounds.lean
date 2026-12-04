module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.UpgradedBounds

/-!
# Microscopic Interval Sup and Oscillation Bounds via Doob and Rosenthal

This module derives Doob maximal $L^q$ bounds, pathwise drift $L^q$ bounds, intervalwise
supremum bounds, and $O(N^{-1/2})$ dyadic oscillation $L^{2 \cdot 2^r}$ bounds for
`IsUpgradedMicroscopicHeat` on microscopic subintervals `[a, b] ⊆ [0, N^2 T]`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section IntervalBounds

private lemma isCadlag_restrict_Icc {c d a b : ℝ} (hsub : Icc a b ⊆ Icc c d) (f : ℝ → ℝ)
    (hf : IsCadlag (fun t : Icc c d ↦ f t.1)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  let incl : Icc a b → Icc c d := fun t ↦ ⟨t.1, hsub t.2⟩
  have h_incl : Continuous incl := continuous_subtype_val.subtype_mk _
  exact
    { isRightContinuous := fun u ↦
        (hf.isRightContinuous (incl u)).comp h_incl.continuousWithinAt fun _ hv ↦ hv
      tendsto_nhdsLT := fun u ↦ by
        obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (incl u)
        exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }

/-- Elementary $L^q$ triangle inequality for two real terms. -/
lemma two_add_pow_le {q : ℕ} (a b : ℝ) :
    |a + b| ^ q ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) := by
  have hab : |a + b| ≤ 2 * max |a| |b| := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ max |a| |b| + max |a| |b| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |a| |b| := by ring
  calc |a + b| ^ q ≤ (2 * max |a| |b|) ^ q := pow_le_pow_left₀ (abs_nonneg _) hab q
    _ = (2 : ℝ) ^ q * (max |a| |b|) ^ q := mul_pow 2 _ q
    _ ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)

/-- Elementary $L^q$ triangle inequality for three real terms. -/
lemma three_add_pow_le {q : ℕ} (a b c : ℝ) :
    |a + b + c| ^ q ≤ (3 : ℝ) ^ q * (|a| ^ q + |b| ^ q + |c| ^ q) := by
  let M : ℝ := max |a| (max |b| |c|)
  have habc : |a + b + c| ≤ 3 * M := by
    calc |a + b + c| ≤ |a + b| + |c| := abs_add_le (a + b) c
      _ ≤ |a| + |b| + |c| := add_le_add (abs_add_le a b) le_rfl
      _ ≤ M + M + M := add_le_add (add_le_add (le_max_left _ _)
          ((le_max_left _ _).trans (le_max_right _ _)))
          ((le_max_right _ _).trans (le_max_right _ _))
      _ = 3 * M := by ring
  calc |a + b + c| ^ q ≤ (3 * M) ^ q := pow_le_pow_left₀ (abs_nonneg _) habc q
    _ = (3 : ℝ) ^ q * M ^ q := mul_pow 3 M q
    _ ≤ (3 : ℝ) ^ q * (|a| ^ q + |b| ^ q + |c| ^ q) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp only [M]
        rcases le_total |b| |c| with hbc | hbc
        · rw [max_eq_right hbc]
          rcases le_total |a| |c| with hac | hac
          · rw [max_eq_right hac]
            exact le_add_of_nonneg_left (add_nonneg (pow_nonneg (abs_nonneg _) _)
              (pow_nonneg (abs_nonneg _) _))
          · rw [max_eq_left hac]
            linarith [pow_nonneg (abs_nonneg b) q, pow_nonneg (abs_nonneg c) q]
        · rw [max_eq_left hbc]
          rcases le_total |a| |b| with hab | hab
          · rw [max_eq_right hab]
            linarith [pow_nonneg (abs_nonneg a) q, pow_nonneg (abs_nonneg c) q]
          · rw [max_eq_left hab]
            linarith [pow_nonneg (abs_nonneg b) q, pow_nonneg (abs_nonneg c) q]

/-- Continuous-time Doob $L^q$ maximal inequality (`2 ≤ q`) for shifted microscopic heat
martingales `M' u x - M' a x` on `[a, b] ⊆ [0, N^2 T]`. -/
theorem exists_martingale_sup_bound_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (x : ℤ) {q : ℕ} (hq : 2 ≤ q)
    (hMb_int : Integrable (fun om ↦
      |microscopicHeatMartingale α Z' D' b x om -
        microscopicHeatMartingale α Z' D' a x om| ^ q) μ)
    {B_M : ℝ} (_hBM_nn : 0 ≤ B_M)
    (hMb_bd : ∫ om, |microscopicHeatMartingale α Z' D' b x om -
      microscopicHeatMartingale α Z' D' a x om| ^ q ∂μ ≤ B_M) :
    let M' := microscopicHeatMartingale α Z' D'
    ∃ supM : Ω → ℝ, Measurable supM ∧ 0 ≤ supM ∧
      (∀ᵐ om ∂μ, ∀ u ∈ Icc a b, |M' u x om - M' a x om| ≤ supM om) ∧
      Integrable (fun om ↦ supM om ^ q) μ ∧
      ∫ om, supM om ^ q ∂μ ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ q * B_M := by
  intro M'
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let T_N : ℝ := (N : ℝ) ^ 2 * T
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) T_N := Icc_subset_Icc ha hb
  have ha_TN : a ∈ Icc (0 : ℝ) T_N := hIcc ⟨le_rfl, hab⟩
  let M_shift : ℝ → Ω → ℝ := fun τ om ↦ M' τ x om - M' a x om
  have hM_sm : ∀ t ∈ Icc a b, StronglyMeasurable[𝒢 t] (M_shift t) := fun t ht ↦
    (hU.M'_sm t (hIcc ht) x).sub ((hU.M'_sm a ha_TN x).mono (𝒢.mono ht.1))
  have hM_asm : AEStronglyMeasurable (M_shift b) μ :=
    (hM_sm b ⟨hab, le_rfl⟩).aestronglyMeasurable.mono (𝒢.le b)
  have hMb_lp : MemLp (M_shift b) q μ :=
    (integrable_norm_rpow_iff hM_asm (by simp [show q ≠ 0 by omega]) (by simp)).mp
      (by simpa [M_shift, Real.norm_eq_abs] using hMb_int)
  have hM_mg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      μ[M_shift t | 𝒢 s] =ᵐ[μ] M_shift s := fun s hs t ht hst ↦
    (condExp_sub ((hU.M'_lp2 t (hIcc ht) x).integrable one_le_two)
      ((hU.M'_lp2 a ha_TN x).integrable one_le_two) (𝒢 s)).trans
      ((hU.M'_mg s (hIcc hs) t (hIcc ht) hst x).sub (EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (𝒢.le s) ((hU.M'_sm a ha_TN x).mono (𝒢.mono hs.1))
          ((hU.M'_lp2 a ha_TN x).integrable one_le_two))))
  have hM_cad : ∀ᵐ om ∂μ, IsCadlag (fun t : Icc a b ↦ M_shift t.1 om) :=
    Eventually.of_forall fun om ↦ by
      convert (isCadlag_restrict_Icc hIcc (fun τ ↦ M' τ x om) (hU.M'_cad om x)).sub
        IsCadlag.const
  obtain ⟨supM, hsup_m, hsup_nn, hsup_ae, hsup_int, hsup_bd⟩ :=
    exists_doob_cadlag_sup_bound hab hq hM_sm hMb_lp hM_mg hM_cad
  have hq1_lt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hq)
  refine ⟨supM, hsup_m, hsup_nn, hsup_ae, hsup_int, hsup_bd.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hMb_bd (by positivity)

/-- Pathwise drift-integral $L^q$ envelope on `[a, b] ⊆ [0, N^2 T]` for `1 ≤ N` and `1 ≤ q`. -/
theorem exists_drift_sup_bound_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (x : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (hZ_int : ∀ u ∈ Icc a b, ∀ y ∈ ({x - 1, x, x + 1} : Finset ℤ),
      Integrable (fun om ↦ |Z' u y om| ^ q) μ)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hZ_bd : ∀ u ∈ Icc a b, ∀ y ∈ ({x - 1, x, x + 1} : Finset ℤ),
      ∫ om, |Z' u y om| ^ q ∂μ ≤ B) :
    let f_drift : ℝ → Ω → ℝ := fun u om ↦
      (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om
    ∃ driftEnv : Ω → ℝ, Measurable driftEnv ∧ 0 ≤ driftEnv ∧
      (∀ om, (∫ u in a..b, |f_drift u om|) ≤ driftEnv om) ∧
      Integrable (fun om ↦ driftEnv om ^ q) μ ∧
      ∫ om, driftEnv om ^ q ∂μ ≤ (b - a) ^ q *
        ((3 : ℝ) ^ q * ((|α| / 2) ^ q + (|α| / 2) ^ q + (|α| + C_D) ^ q)) * B := by
  intro f_drift
  let T_N : ℝ := (N : ℝ) ^ 2 * T
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) T_N := Icc_subset_Icc ha hb
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2_inv : ((N : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
  have hx1_mem : x + 1 ∈ ({x - 1, x, x + 1} : Finset ℤ) := by simp
  have hxm1_mem : x - 1 ∈ ({x - 1, x, x + 1} : Finset ℤ) := by simp
  have hx_mem : x ∈ ({x - 1, x, x + 1} : Finset ℤ) := by simp
  let g_drift : ℝ → Ω → ℝ := fun u om ↦
    (|α| / 2) * |Z' u (x + 1) om| + (|α| / 2) * |Z' u (x - 1) om| +
      (|α| + C_D) * |Z' u x om|
  have hg_nn : ∀ u om, 0 ≤ g_drift u om := fun u om ↦ by dsimp only [g_drift]; positivity
  have hg_jm : Measurable (fun p : Icc a b × Ω ↦ g_drift p.1.1 p.2) := by
    have hz1 := continuous_abs.measurable.comp
      (jointMeasurable_Z'_of_upgraded hU hab ha hb (x + 1))
    have hzm1 := continuous_abs.measurable.comp
      (jointMeasurable_Z'_of_upgraded hU hab ha hb (x - 1))
    have hz0 := continuous_abs.measurable.comp (jointMeasurable_Z'_of_upgraded hU hab ha hb x)
    exact ((hz1.const_mul (|α| / 2)).add (hzm1.const_mul (|α| / 2))).add
      (hz0.const_mul (|α| + C_D))
  have hg_cad : ∀ om, IsCadlag (fun u : Icc a b ↦ g_drift u.1 om) := fun om ↦ by
    have h1 := (isCadlag_restrict_Icc hIcc (fun τ ↦ Z' τ (x + 1) om)
      (hU.Z'_cad om (x + 1))).continuous_comp (continuous_const.mul continuous_abs :
        Continuous fun z : ℝ ↦ (|α| / 2) * |z|)
    have h2 := (isCadlag_restrict_Icc hIcc (fun τ ↦ Z' τ (x - 1) om)
      (hU.Z'_cad om (x - 1))).continuous_comp (continuous_const.mul continuous_abs :
        Continuous fun z : ℝ ↦ (|α| / 2) * |z|)
    have h3 := (isCadlag_restrict_Icc hIcc (fun τ ↦ Z' τ x om)
      (hU.Z'_cad om x)).continuous_comp (continuous_const.mul continuous_abs :
        Continuous fun z : ℝ ↦ (|α| + C_D) * |z|)
    exact (h1.add h2).add h3
  let C_g : ℝ := (3 : ℝ) ^ q * ((|α| / 2) ^ q + (|α| / 2) ^ q + (|α| + C_D) ^ q)
  have hCg_nn : 0 ≤ C_g := by dsimp only [C_g]; positivity
  have hg_pt_bd : ∀ u om, |g_drift u om| ^ q ≤ (3 : ℝ) ^ q *
      ((|α| / 2) ^ q * |Z' u (x + 1) om| ^ q + (|α| / 2) ^ q * |Z' u (x - 1) om| ^ q +
        (|α| + C_D) ^ q * |Z' u x om| ^ q) := fun u om ↦ by
    dsimp only [g_drift]
    rw [abs_of_nonneg (by positivity)]
    have ha1 : 0 ≤ (|α| / 2) * |Z' u (x + 1) om| := by positivity
    have ha2 : 0 ≤ (|α| / 2) * |Z' u (x - 1) om| := by positivity
    have ha3 : 0 ≤ (|α| + C_D) * |Z' u x om| := by positivity
    have h3 := three_add_pow_le ((|α| / 2) * |Z' u (x + 1) om|)
      ((|α| / 2) * |Z' u (x - 1) om|) ((|α| + C_D) * |Z' u x om|) (q := q)
    rw [abs_of_nonneg (add_nonneg (add_nonneg ha1 ha2) ha3),
      abs_of_nonneg ha1, abs_of_nonneg ha2, abs_of_nonneg ha3] at h3
    refine h3.trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow]
  have hg_int : ∀ u ∈ Icc a b, Integrable (fun om ↦ |g_drift u om| ^ q) μ := fun u hu ↦ by
    have hrhs : Integrable (fun om ↦ (3 : ℝ) ^ q *
        ((|α| / 2) ^ q * |Z' u (x + 1) om| ^ q + (|α| / 2) ^ q * |Z' u (x - 1) om| ^ q +
          (|α| + C_D) ^ q * |Z' u x om| ^ q)) μ :=
      ((((hZ_int u hu (x + 1) hx1_mem).const_mul _).add
        ((hZ_int u hu (x - 1) hxm1_mem).const_mul _)).add
        ((hZ_int u hu x hx_mem).const_mul _)).const_mul _
    have hasm : AEStronglyMeasurable (fun om ↦ |g_drift u om| ^ q) μ :=
      ((continuous_abs.measurable.comp (hg_jm.comp
        (Measurable.prodMk measurable_const measurable_id :
          Measurable fun om : Ω ↦ ((⟨u, hu⟩ : Icc a b), om)))).pow_const q).aestronglyMeasurable
    exact hrhs.mono hasm (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),
        Real.norm_of_nonneg (by positivity)]
      exact hg_pt_bd u om)
  have hg_bd : ∀ u ∈ Icc a b, ∫ om, |g_drift u om| ^ q ∂μ ≤ C_g * B := fun u hu ↦ by
    have hi1 := (hZ_int u hu (x + 1) hx1_mem).const_mul ((|α| / 2) ^ q)
    have hi2 := (hZ_int u hu (x - 1) hxm1_mem).const_mul ((|α| / 2) ^ q)
    have hi3 := (hZ_int u hu x hx_mem).const_mul ((|α| + C_D) ^ q)
    have hrhs_int : Integrable (fun om ↦ (3 : ℝ) ^ q *
        ((|α| / 2) ^ q * |Z' u (x + 1) om| ^ q + (|α| / 2) ^ q * |Z' u (x - 1) om| ^ q +
          (|α| + C_D) ^ q * |Z' u x om| ^ q)) μ := ((hi1.add hi2).add hi3).const_mul _
    refine (integral_mono (hg_int u hu) hrhs_int (hg_pt_bd u)).trans ?_
    have ha12 := integral_add (hi1.add hi2) hi3
    have ha1 := integral_add hi1 hi2
    dsimp only [Pi.add_apply] at ha12 ha1
    rw [integral_const_mul, ha12, ha1, integral_const_mul, integral_const_mul,
      integral_const_mul]
    have h1 := hZ_bd u hu (x + 1) hx1_mem
    have h2 := hZ_bd u hu (x - 1) hxm1_mem
    have h3 := hZ_bd u hu x hx_mem
    have hsum : (|α| / 2) ^ q * ∫ om, |Z' u (x + 1) om| ^ q ∂μ +
        (|α| / 2) ^ q * ∫ om, |Z' u (x - 1) om| ^ q ∂μ +
        (|α| + C_D) ^ q * ∫ om, |Z' u x om| ^ q ∂μ ≤
        ((|α| / 2) ^ q + (|α| / 2) ^ q + (|α| + C_D) ^ q) * B := by
      calc _ ≤ (|α| / 2) ^ q * B + (|α| / 2) ^ q * B + (|α| + C_D) ^ q * B :=
              add_le_add (add_le_add
                (mul_le_mul_of_nonneg_left h1 (by positivity))
                (mul_le_mul_of_nonneg_left h2 (by positivity)))
                (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [C_g]; ring)
  obtain ⟨hm, hint_q, hbd_q⟩ := measurable_and_integral_intervalIntegral_abs_pow_le hab hq
    hg_jm hg_cad hg_int (mul_nonneg hCg_nn hB0) hg_bd
  have heq_abs : ∀ om, (∫ u in a..b, |g_drift u om|) = ∫ u in a..b, g_drift u om := fun om ↦
    intervalIntegral.integral_congr fun u _ ↦ abs_of_nonneg (hg_nn u om)
  simp_rw [heq_abs] at hm hint_q hbd_q
  refine ⟨fun om ↦ ∫ u in a..b, g_drift u om, hm, fun om ↦
      intervalIntegral.integral_nonneg hab fun u _ ↦ hg_nn u om, fun om ↦ ?_, hint_q, ?_⟩
  · have hf_ii : IntervalIntegrable (fun u ↦ |f_drift u om|) volume a b := by
      have hb_TN : b ∈ Icc (0 : ℝ) T_N := hIcc ⟨hab, le_rfl⟩
      exact ((hU.drift_int om x b hb_TN).mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hb_TN.1]; exact Icc_subset_Icc_left ha)).abs
    have hg_ii : IntervalIntegrable (fun u ↦ g_drift u om) volume a b :=
      DiscreteHeat.intervalIntegrable_of_isCadlag (hg_cad om) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    refine intervalIntegral.integral_mono_on hab hf_ii hg_ii fun u hu ↦ ?_
    have hD_le : |D' u x om| ≤ C_D * |Z' u x om| :=
      (hU.D'_bd om x u (hIcc hu)).trans <|
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCD hN2_inv) (abs_nonneg _)
    calc |f_drift u om|
        ≤ |(α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x| + |D' u x om| :=
          abs_add_le _ _
      _ ≤ (|α| / 2) * (|Z' u (x + 1) om| + |Z' u (x - 1) om| + 2 * |Z' u x om|) +
            C_D * |Z' u x om| := by
          refine add_le_add ?_ hD_le
          rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [DiscreteHeat.discreteLaplacian_def]
          calc |Z' u (x + 1) om + Z' u (x - 1) om - 2 * Z' u x om|
              ≤ |Z' u (x + 1) om + Z' u (x - 1) om| + |2 * Z' u x om| := abs_sub _ _
            _ ≤ |Z' u (x + 1) om| + |Z' u (x - 1) om| + 2 * |Z' u x om| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                linarith [abs_add_le (Z' u (x + 1) om) (Z' u (x - 1) om)]
      _ = g_drift u om := by dsimp only [g_drift]; ring
  · refine hbd_q.trans_eq ?_
    have hba : (b - a) ^ (q - 1) * (b - a) = (b - a) ^ q := by
      conv_rhs => rw [show q = q - 1 + 1 by omega, pow_succ]
    rw [hba]
    dsimp only [C_g]; ring

/-- Intervalwise $L^{2 \cdot 2^r}$ supremum envelope `supZ` dominating `|Z' u x|` for all
`u ∈ [a, b]` a.s., when `b - a ≤ 1`. -/
theorem exists_interval_sup_bound_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T) (hb_len : b - a ≤ 1)
    (x : ℤ) (r : ℕ)
    (hZ_int : ∀ u ∈ Icc a b, ∀ y ∈ ({x - 1, x, x + 1} : Finset ℤ),
      Integrable (fun om ↦ |Z' u y om| ^ (2 * 2 ^ r)) μ)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hZ_bd : ∀ u ∈ Icc a b, ∀ y ∈ ({x - 1, x, x + 1} : Finset ℤ),
      ∫ om, |Z' u y om| ^ (2 * 2 ^ r) ∂μ ≤ B) :
    let q : ℕ := 2 * 2 ^ r
    let C_d : ℝ := (3 : ℝ) ^ q * ((|α| / 2) ^ q + (|α| / 2) ^ q + (|α| + C_D) ^ q)
    let C_M : ℝ := (3 : ℝ) ^ q * (2 + C_d)
    let C_sup : ℝ := (3 : ℝ) ^ q * (1 + C_d + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * C_M)
    ∃ supZ : Ω → ℝ, Measurable supZ ∧ 0 ≤ supZ ∧
      (∀ᵐ om ∂μ, ∀ u ∈ Icc a b, |Z' u x om| ≤ supZ om) ∧
      Integrable (fun om ↦ supZ om ^ q) μ ∧
      ∫ om, supZ om ^ q ∂μ ≤ C_sup * B := by
  intro q C_d C_M C_sup
  let M' := microscopicHeatMartingale α Z' D'
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let T_N : ℝ := (N : ℝ) ^ 2 * T
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) T_N := Icc_subset_Icc ha hb
  have ha_TN : a ∈ Icc (0 : ℝ) T_N := hIcc ⟨le_rfl, hab⟩
  have hb_TN : b ∈ Icc (0 : ℝ) T_N := hIcc ⟨hab, le_rfl⟩
  have hq2 : 2 ≤ q := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    omega
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq2
  have hx_mem : x ∈ ({x - 1, x, x + 1} : Finset ℤ) := by simp
  obtain ⟨driftEnv, hdr_m, hdr_nn, hdr_ae, hdr_int, hdr_bd⟩ :=
    exists_drift_sup_bound_of_upgraded hN hCD hU hab ha hb x hq1 hZ_int hB0 hZ_bd
  let f_drift : ℝ → Ω → ℝ := fun u om ↦
    (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om
  have hM_eq : ∀ om, ∀ τ ∈ Icc a b,
      M' τ x om - M' a x om = Z' τ x om - Z' a x om - ∫ u in a..τ, f_drift u om := by
    intro om τ hτ
    have hi_τ := hU.drift_int om x τ (hIcc hτ)
    have hi_a := hU.drift_int om x a ha_TN
    have hi_aτ : IntervalIntegrable (fun u ↦ f_drift u om) volume a τ :=
      hi_τ.mono_set (by rw [uIcc_of_le hτ.1, uIcc_of_le (hIcc hτ).1]; exact Icc_subset_Icc_left ha)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_a hi_aτ
    dsimp only [M', f_drift]
    simp only [microscopicHeatMartingale_def, intDiscreteLaplacian_eq_discreteLaplacian]
    linarith [hsplit]
  have hM_le_env : ∀ om, ∀ τ ∈ Icc a b,
      |M' τ x om - M' a x om| ≤ |Z' τ x om| + |Z' a x om| + driftEnv om := by
    intro om τ hτ
    rw [hM_eq om τ hτ]
    have hi_τ : IntervalIntegrable (fun u ↦ |f_drift u om|) volume a τ :=
      ((hU.drift_int om x τ (hIcc hτ)).mono_set (by
        rw [uIcc_of_le hτ.1, uIcc_of_le (hIcc hτ).1]; exact Icc_subset_Icc_left ha)).abs
    have hi_b : IntervalIntegrable (fun u ↦ |f_drift u om|) volume a b :=
      ((hU.drift_int om x b hb_TN).mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hb_TN.1]; exact Icc_subset_Icc_left ha)).abs
    have hint_le : |∫ u in a..τ, f_drift u om| ≤ driftEnv om := by
      calc |∫ u in a..τ, f_drift u om|
          ≤ ∫ u in a..τ, |f_drift u om| := intervalIntegral.abs_integral_le_integral_abs hτ.1
        _ ≤ ∫ u in a..b, |f_drift u om| :=
            intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
              (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ abs_nonneg _) hi_b
        _ ≤ driftEnv om := hdr_ae om
    calc |Z' τ x om - Z' a x om - ∫ u in a..τ, f_drift u om|
        ≤ |Z' τ x om - Z' a x om| + |∫ u in a..τ, f_drift u om| := abs_sub _ _
      _ ≤ |Z' τ x om| + |Z' a x om| + driftEnv om :=
          add_le_add (abs_sub _ _) hint_le
  have hMb_pt : ∀ om, |M' b x om - M' a x om| ^ q ≤
      (3 : ℝ) ^ q * (|Z' b x om| ^ q + |Z' a x om| ^ q + driftEnv om ^ q) := fun om ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM_le_env om b ⟨hab, le_rfl⟩) q
    refine h1.trans ?_
    have h3 := three_add_pow_le |Z' b x om| |Z' a x om| (driftEnv om) (q := q)
    rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _),
      abs_of_nonneg (hdr_nn om),
      abs_of_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hdr_nn om))] at h3
    exact h3
  have hZb_int : Integrable (fun om ↦ |Z' b x om| ^ q) μ := hZ_int b ⟨hab, le_rfl⟩ x hx_mem
  have hZa_int : Integrable (fun om ↦ |Z' a x om| ^ q) μ := hZ_int a ⟨le_rfl, hab⟩ x hx_mem
  have hMb_int : Integrable (fun om ↦ |M' b x om - M' a x om| ^ q) μ := by
    have hrhs : Integrable (fun om ↦
        (3 : ℝ) ^ q * (|Z' b x om| ^ q + |Z' a x om| ^ q + driftEnv om ^ q)) μ :=
      ((hZb_int.add hZa_int).add hdr_int).const_mul _
    have hasm : AEStronglyMeasurable (fun om ↦ |M' b x om - M' a x om| ^ q) μ :=
      (continuous_pow q).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable
          (((hU.M'_sm b hb_TN x).aestronglyMeasurable.mono (𝒢.le b)).sub
            ((hU.M'_sm a ha_TN x).aestronglyMeasurable.mono (𝒢.le a))))
    exact hrhs.mono hasm (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),
        Real.norm_of_nonneg (mul_nonneg (by positivity)
          (add_nonneg (add_nonneg (pow_nonneg (abs_nonneg _) _)
            (pow_nonneg (abs_nonneg _) _)) (pow_nonneg (hdr_nn om) _)))]
      exact hMb_pt om)
  have hba_pow : (b - a) ^ q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hab) hb_len
  have hMb_bd : ∫ om, |M' b x om - M' a x om| ^ q ∂μ ≤ C_M * B := by
    have hrhs_int : Integrable (fun om ↦
        (3 : ℝ) ^ q * (|Z' b x om| ^ q + |Z' a x om| ^ q + driftEnv om ^ q)) μ :=
      ((hZb_int.add hZa_int).add hdr_int).const_mul _
    refine (integral_mono hMb_int hrhs_int hMb_pt).trans ?_
    have ha12 := integral_add (hZb_int.add hZa_int) hdr_int
    have ha1 := integral_add hZb_int hZa_int
    dsimp only [Pi.add_apply] at ha12 ha1
    rw [integral_const_mul, ha12, ha1]
    have hb_bd := hZ_bd b ⟨hab, le_rfl⟩ x hx_mem
    have ha_bd := hZ_bd a ⟨le_rfl, hab⟩ x hx_mem
    have hdr_bd' : ∫ om, driftEnv om ^ q ∂μ ≤ C_d * B := by
      refine hdr_bd.trans ?_
      calc (b - a) ^ q * C_d * B ≤ 1 * C_d * B :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hba_pow (by dsimp only [C_d]; positivity)) hB0
        _ = C_d * B := by ring
    have hsum : ∫ om, |Z' b x om| ^ q ∂μ + ∫ om, |Z' a x om| ^ q ∂μ +
        ∫ om, driftEnv om ^ q ∂μ ≤ (2 + C_d) * B := by linarith
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [C_M]; ring)
  obtain ⟨supM, hsm_m, hsm_nn, hsm_ae, hsm_int, hsm_bd⟩ :=
    exists_martingale_sup_bound_of_upgraded hU hab ha hb x hq2 hMb_int
      (mul_nonneg (by dsimp only [C_M]; positivity) hB0) hMb_bd
  let supZ : Ω → ℝ := fun om ↦ |Z' a x om| + driftEnv om + supM om
  have hsupZ_m : Measurable supZ :=
    ((continuous_abs.measurable.comp
      ((hU.Z'_sm a ha_TN x).measurable.le (𝒢.le a))).add hdr_m).add hsm_m
  have hsupZ_nn : 0 ≤ supZ := fun om ↦
    add_nonneg (add_nonneg (abs_nonneg _) (hdr_nn om)) (hsm_nn om)
  have hsupZ_ae : ∀ᵐ om ∂μ, ∀ u ∈ Icc a b, |Z' u x om| ≤ supZ om :=
    hsm_ae.mono fun om hom u hu ↦ by
      have hZeq : Z' u x om = Z' a x om + (∫ v in a..u, f_drift v om) +
          (M' u x om - M' a x om) := by linarith [hM_eq om u hu]
      have hi_b : IntervalIntegrable (fun v ↦ |f_drift v om|) volume a b :=
        ((hU.drift_int om x b hb_TN).mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le hb_TN.1]; exact Icc_subset_Icc_left ha)).abs
      have hint_le : |∫ v in a..u, f_drift v om| ≤ driftEnv om := by
        calc |∫ v in a..u, f_drift v om|
            ≤ ∫ v in a..u, |f_drift v om| := intervalIntegral.abs_integral_le_integral_abs hu.1
          _ ≤ ∫ v in a..b, |f_drift v om| :=
              intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
                (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ abs_nonneg _) hi_b
          _ ≤ driftEnv om := hdr_ae om
      calc |Z' u x om| ≤ |Z' a x om + ∫ v in a..u, f_drift v om| + |M' u x om - M' a x om| := by
              rw [hZeq]; exact abs_add_le _ _
        _ ≤ |Z' a x om| + |∫ v in a..u, f_drift v om| + |M' u x om - M' a x om| :=
              add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |Z' a x om| + driftEnv om + supM om :=
              add_le_add (add_le_add le_rfl hint_le) (hom u hu)
  have hsupZ_pt : ∀ om, supZ om ^ q ≤
      (3 : ℝ) ^ q * (|Z' a x om| ^ q + driftEnv om ^ q + supM om ^ q) := fun om ↦ by
    have h3 := three_add_pow_le |Z' a x om| (driftEnv om) (supM om) (q := q)
    rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (hdr_nn om),
      abs_of_nonneg (hsm_nn om),
      abs_of_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (hdr_nn om)) (hsm_nn om))] at h3
    exact h3
  have hrhsZ_int : Integrable (fun om ↦
      (3 : ℝ) ^ q * (|Z' a x om| ^ q + driftEnv om ^ q + supM om ^ q)) μ :=
    ((hZa_int.add hdr_int).add hsm_int).const_mul _
  have hsupZ_int : Integrable (fun om ↦ supZ om ^ q) μ :=
    hrhsZ_int.mono (hsupZ_m.pow_const q).aestronglyMeasurable (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (hsupZ_nn om) _),
        Real.norm_of_nonneg (mul_nonneg (by positivity)
          (add_nonneg (add_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (hdr_nn om) _))
            (pow_nonneg (hsm_nn om) _)))]
      exact hsupZ_pt om)
  refine ⟨supZ, hsupZ_m, hsupZ_nn, hsupZ_ae, hsupZ_int,
    (integral_mono hsupZ_int hrhsZ_int hsupZ_pt).trans ?_⟩
  have ha12 := integral_add (hZa_int.add hdr_int) hsm_int
  have ha1 := integral_add hZa_int hdr_int
  dsimp only [Pi.add_apply] at ha12 ha1
  rw [integral_const_mul, ha12, ha1]
  have hdr_bd' : ∫ om, driftEnv om ^ q ∂μ ≤ C_d * B := by
    refine hdr_bd.trans ?_
    calc (b - a) ^ q * C_d * B ≤ 1 * C_d * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hba_pow (by dsimp only [C_d]; positivity)) hB0
      _ = C_d * B := by ring
  have hsum : ∫ om, |Z' a x om| ^ q ∂μ + ∫ om, driftEnv om ^ q ∂μ + ∫ om, supM om ^ q ∂μ ≤
      (1 + C_d + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * C_M) * B := by
    have h1 := hZ_bd a ⟨le_rfl, hab⟩ x hx_mem
    have hq1_lt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hq2)
    linarith [hsm_bd]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [C_sup]; ring)

/-- Refined $O(N^{-1/2})$ intervalwise $L^{2 \cdot 2^r}$ oscillation envelope `oscZ` dominating
`|Z' u x - Z' a x|` for all `u ∈ [a, b]` a.s., when `b - a ≤ 1`, combining Doob maximal
control and `integral_pathwiseKernelIntegral_rosenthal_of_upgraded` on `S = {x}`. -/
theorem exists_interval_osc_bound_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T) (hb_len : b - a ≤ 1)
    (x : ℤ) (r : ℕ)
    (hZ_int : ∀ u ∈ Icc a b, ∀ y ∈ ({x - 1, x, x + 1} : Finset ℤ),
      Integrable (fun om ↦ |Z' u y om| ^ (2 * 2 ^ r)) μ)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hZ_bd : ∀ u ∈ Icc a b, ∀ y ∈ ({x - 1, x, x + 1} : Finset ℤ),
      ∫ om, |Z' u y om| ^ (2 * 2 ^ r) ∂μ ≤ B) :
    let q : ℕ := 2 * 2 ^ r
    let C_d : ℝ := (3 : ℝ) ^ q * ((|α| / 2) ^ q + (|α| / 2) ^ q + (|α| + C_D) ^ q)
    let C_M : ℝ := (3 : ℝ) ^ q * (2 + C_d)
    let C_sup : ℝ := (3 : ℝ) ^ q * (1 + C_d + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * C_M)
    let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
    let C_ros : ℝ := DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
        C_cov ^ (2 ^ r) + DiscreteHeat.discreteRosenthalConst r * C_xi ^ q * C_sup
    let C_osc : ℝ := (2 : ℝ) ^ q * (C_d + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * C_ros)
    ∃ oscZ : Ω → ℝ, Measurable oscZ ∧ 0 ≤ oscZ ∧
      (∀ᵐ om ∂μ, ∀ u ∈ Icc a b, |Z' u x om - Z' a x om| ≤ oscZ om) ∧
      Integrable (fun om ↦ oscZ om ^ q) μ ∧
      ∫ om, oscZ om ^ q ∂μ ≤
        C_osc * ((b - a) ^ q + ((N : ℝ) ^ (2 ^ r))⁻¹) * B := by
  intro q C_d C_M C_sup C_cov C_ros C_osc
  let M' := microscopicHeatMartingale α Z' D'
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let T_N : ℝ := (N : ℝ) ^ 2 * T
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) T_N := Icc_subset_Icc ha hb
  have ha_TN : a ∈ Icc (0 : ℝ) T_N := hIcc ⟨le_rfl, hab⟩
  have hb_TN : b ∈ Icc (0 : ℝ) T_N := hIcc ⟨hab, le_rfl⟩
  have hq2 : 2 ≤ q := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    omega
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq2
  have hx_mem : x ∈ ({x - 1, x, x + 1} : Finset ℤ) := by simp
  obtain ⟨driftEnv, hdr_m, hdr_nn, hdr_ae, hdr_int, hdr_bd⟩ :=
    exists_drift_sup_bound_of_upgraded hN hCD hU hab ha hb x hq1 hZ_int hB0 hZ_bd
  obtain ⟨supZ, hsupZ_m, hsupZ_nn, hsupZ_ae, hsupZ_int, hsupZ_bd⟩ :=
    exists_interval_sup_bound_of_upgraded hN hCD hU hab ha hb hb_len x r hZ_int hB0 hZ_bd
  let cN : ℝ := C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ))
  have hcN_nn : 0 ≤ cN := mul_nonneg hCxi (by positivity)
  let J : Ω → ℝ := fun om ↦ cN * supZ om
  have hJ_meas : AEStronglyMeasurable J μ := (hsupZ_m.const_mul cN).aestronglyMeasurable
  have hJ_nn : 0 ≤ᵐ[μ] J := Eventually.of_forall fun om ↦ mul_nonneg hcN_nn (hsupZ_nn om)
  have hJ_pow_eq : (fun om ↦ J om ^ q) = fun om ↦ cN ^ q * supZ om ^ q := by
    ext om; dsimp only [J]; rw [mul_pow]
  have hJ_int : Integrable (fun om ↦ J om ^ q) μ := by
    rw [hJ_pow_eq]; exact hsupZ_int.const_mul _
  have hJ_jump : ∀ᵐ om ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
      (∀ y ∈ ({x} : Finset ℤ), Tendsto (fun u ↦ M' u y om)
        (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
      |∑ y ∈ ({x} : Finset ℤ), (1 : ℝ) * (M' τ y om - mLeft y)| ≤ J om := by
    refine hsupZ_ae.mono fun om hom τ hτ mLeft hmLeft ↦ ?_
    simp only [Finset.sum_singleton, one_mul]
    have hτ_Ioc : τ ∈ Ioc 0 T_N := ⟨ha.trans_lt hτ.1, hτ.2.trans hb⟩
    have hmem_filt : Icc a b ∈ 𝓝[Iio τ ∩ Icc 0 T_N] τ :=
      mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hτ.1,
        fun u ⟨hua, huτ, _⟩ ↦ ⟨hua.le, huτ.le.trans hτ.2⟩⟩
    have hle_filt : 𝓝[Iio τ ∩ Icc 0 T_N] τ ≤ 𝓝[Iio τ ∩ Icc a b] τ :=
      nhdsWithin_le_iff.mpr (inter_mem
        (mem_of_superset self_mem_nhdsWithin fun _ hu ↦ hu.1) hmem_filt)
    have hm_x : Tendsto (fun u ↦ M' u x om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 (mLeft x)) :=
      (hmLeft x (Finset.mem_singleton_self x)).mono_left hle_filt
    have hcad_left := (hU.M'_cad om x).2 ⟨τ, hIcc ⟨hτ.1.le, hτ.2⟩⟩
    have hZ_cad_left := (hU.Z'_cad om x).2 ⟨τ, hIcc ⟨hτ.1.le, hτ.2⟩⟩
    obtain ⟨zLeft, hzLeft_tend⟩ := hZ_cad_left
    have hz_tend : Tendsto (fun u ↦ Z' u x om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 zLeft) := by
      rw [Metric.tendsto_nhdsWithin_nhds] at hzLeft_tend ⊢
      intro δ hδ
      obtain ⟨ε, hε, h_ball⟩ := hzLeft_tend δ hδ
      refine ⟨ε, hε, fun u hu hdist ↦ ?_⟩
      exact h_ball (x := ⟨u, hu.2⟩) (Subtype.coe_lt_coe.mp hu.1) hdist
    have hjb := hU.jump_bd om x τ hτ_Ioc (mLeft x) zLeft hm_x hz_tend
    refine hjb.trans ?_
    have hle_zLeft : |zLeft| ≤ supZ om := by
      have := DiscreteHeat.nhdsWithin_Iio_inter_Icc_neBot hτ_Ioc
      refine le_of_tendsto hz_tend.abs ?_
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds hτ.1] with u hua hu
      exact hom u ⟨hua.le, hu.1.le.trans hτ.2⟩
    dsimp only [J, cN]
    exact mul_le_mul_of_nonneg_left hle_zLeft hcN_nn
  have hros := integral_pathwiseKernelIntegral_rosenthal_of_upgraded hN hCxi hCE hU hab ha hb
    {x} (fun _ _ ↦ 1) (fun _ _ ↦ 0) J r
    (fun y _ u _ ↦ hasDerivWithinAt_const u (Icc a b) 1)
    (fun y _ ↦ continuousOn_const)
    ⟨fun u hu y hy ↦ by
        rw [Finset.mem_singleton] at hy; rw [hy]
        exact hZ_int u hu x hx_mem,
      B, hB0, fun u hu y hy ↦ by
        rw [Finset.mem_singleton] at hy; rw [hy]
        exact hZ_bd u hu x hx_mem⟩
    hJ_meas hJ_nn hJ_int hJ_jump
  have hpi_eq : ∀ om, DiscreteHeat.pathwiseKernelIntegral a b ({x} : Finset ℤ)
      (fun _ _ ↦ 1) (fun _ _ ↦ 0)
      (fun t y ↦ microscopicHeatMartingale α Z' D' t y om -
        microscopicHeatMartingale α Z' D' a y om) =
      M' b x om - M' a x om := fun om ↦ by
    rw [DiscreteHeat.pathwiseKernelIntegral_def]
    simp [M']
  dsimp only at hros
  simp_rw [hpi_eq] at hros
  have hV_jm : Measurable (fun p : Icc a b × Ω ↦
      C_cov * (N : ℝ)⁻¹ * ∑ y ∈ ({x} : Finset ℤ), (1 * Z' p.1.1 y p.2) ^ 2) := by
    convert ((jointMeasurable_Z'_of_upgraded hU hab ha hb x).pow_const 2).const_mul
      (C_cov * (N : ℝ)⁻¹) using 1
    ext ⟨u, om⟩; simp
  have hV_cad : ∀ om, IsCadlag (fun u : Icc a b ↦
      C_cov * (N : ℝ)⁻¹ * ∑ y ∈ ({x} : Finset ℤ), (1 * Z' u.1 y om) ^ 2) := fun om ↦ by
    convert (isCadlag_restrict_Icc hIcc (fun τ ↦ Z' τ x om)
      (hU.Z'_cad om x)).continuous_comp
      (continuous_const.mul (continuous_pow 2) : Continuous fun z : ℝ ↦
        C_cov * (N : ℝ)⁻¹ * z ^ 2) using 1
    ext u; simp
  have hV_int : ∀ u ∈ Icc a b, Integrable (fun om ↦
      |C_cov * (N : ℝ)⁻¹ * ∑ y ∈ ({x} : Finset ℤ), (1 * Z' u y om) ^ 2| ^ (2 ^ r)) μ := by
    intro u hu
    have heq : (fun om ↦ |C_cov * (N : ℝ)⁻¹ * ∑ y ∈ ({x} : Finset ℤ),
        (1 * Z' u y om) ^ 2| ^ (2 ^ r)) =
        fun om ↦ (C_cov * (N : ℝ)⁻¹) ^ (2 ^ r) * |Z' u x om| ^ q := by
      ext om
      have hCcov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
      simp only [Finset.sum_singleton, one_mul]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hCcov_nn (inv_nonneg.mpr (Nat.cast_nonneg N)))
        (sq_nonneg _)), mul_pow, ← sq_abs (Z' u x om), ← pow_mul]
    rw [heq]; exact (hZ_int u hu x hx_mem).const_mul _
  have hV_bd : ∀ u ∈ Icc a b, ∫ om,
      |C_cov * (N : ℝ)⁻¹ * ∑ y ∈ ({x} : Finset ℤ), (1 * Z' u y om) ^ 2| ^ (2 ^ r) ∂μ ≤
      (C_cov * (N : ℝ)⁻¹) ^ (2 ^ r) * B := by
    intro u hu
    have heq : (fun om ↦ |C_cov * (N : ℝ)⁻¹ * ∑ y ∈ ({x} : Finset ℤ),
        (1 * Z' u y om) ^ 2| ^ (2 ^ r)) =
        fun om ↦ (C_cov * (N : ℝ)⁻¹) ^ (2 ^ r) * |Z' u x om| ^ q := by
      ext om
      have hCcov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
      simp only [Finset.sum_singleton, one_mul]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hCcov_nn (inv_nonneg.mpr (Nat.cast_nonneg N)))
        (sq_nonneg _)), mul_pow, ← sq_abs (Z' u x om), ← pow_mul]
    rw [heq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hZ_bd u hu x hx_mem) (by dsimp only [C_cov]; positivity)
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  obtain ⟨_, _, hV_int_bd⟩ := measurable_and_integral_intervalIntegral_abs_pow_le hab h2r_pos
    hV_jm hV_cad hV_int (by dsimp only [C_cov]; positivity) hV_bd
  have hV_abs_eq : (fun om ↦ (∫ u in a..b,
      |C_cov * (N : ℝ)⁻¹ * ∑ y ∈ ({x} : Finset ℤ), (1 * Z' u y om) ^ 2|) ^ (2 ^ r)) =
      fun om ↦ (∫ u in a..b,
        C_cov * (N : ℝ)⁻¹ * ∑ y ∈ ({x} : Finset ℤ), (1 * Z' u y om) ^ 2) ^ (2 ^ r) := by
    ext om; congr 1; refine intervalIntegral.integral_congr fun u _ ↦ abs_of_nonneg ?_
    have hCcov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
    simp only [Finset.sum_singleton, one_mul]
    exact mul_nonneg (mul_nonneg hCcov_nn (inv_nonneg.mpr (Nat.cast_nonneg N))) (sq_nonneg _)
  rw [hV_abs_eq] at hV_int_bd
  have hcN_pow : cN ^ q = C_xi ^ q * ((N : ℝ) ^ (2 ^ r))⁻¹ := by
    dsimp only [cN]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ))),
      ← Real.rpow_mul (Nat.cast_nonneg N)]
    have hexp : -(1 / 2 : ℝ) * (q : ℝ) = -((2 ^ r : ℕ) : ℝ) := by
      dsimp only [q]; push_cast; ring
    rw [hexp, Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast]
  have hba_2r : (b - a) ^ (2 ^ r - 1) * (b - a) = (b - a) ^ (2 ^ r) := by
    conv_rhs => rw [show 2 ^ r = 2 ^ r - 1 + 1 by omega, pow_succ]
  have hba_2r_le1 : (b - a) ^ (2 ^ r) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hab) hb_len
  have hN_inv_pow : ((N : ℝ)⁻¹) ^ (2 ^ r) = ((N : ℝ) ^ (2 ^ r))⁻¹ := inv_pow (N : ℝ) (2 ^ r)
  have hMb_ros_bd : ∫ om, |M' b x om - M' a x om| ^ q ∂μ ≤
      C_ros * ((N : ℝ) ^ (2 ^ r))⁻¹ * B := by
    have hV_term : ∫ om, (∫ u in a..b,
        C_cov * (N : ℝ)⁻¹ * ∑ y ∈ ({x} : Finset ℤ), (1 * Z' u y om) ^ 2) ^ (2 ^ r) ∂μ ≤
        C_cov ^ (2 ^ r) * ((N : ℝ) ^ (2 ^ r))⁻¹ * B := by
      refine hV_int_bd.trans ?_
      rw [hba_2r, mul_pow, hN_inv_pow]
      calc (b - a) ^ (2 ^ r) * (C_cov ^ (2 ^ r) * ((N : ℝ) ^ (2 ^ r))⁻¹ * B)
          ≤ 1 * (C_cov ^ (2 ^ r) * ((N : ℝ) ^ (2 ^ r))⁻¹ * B) :=
            mul_le_mul_of_nonneg_right hba_2r_le1 (by dsimp only [C_cov]; positivity)
        _ = C_cov ^ (2 ^ r) * ((N : ℝ) ^ (2 ^ r))⁻¹ * B := one_mul _
    have hJ_term : ∫ om, J om ^ q ∂μ ≤ C_xi ^ q * C_sup * ((N : ℝ) ^ (2 ^ r))⁻¹ * B := by
      rw [hJ_pow_eq, integral_const_mul, hcN_pow]
      have h1 := mul_le_mul_of_nonneg_left hsupZ_bd (by positivity :
        0 ≤ C_xi ^ q * ((N : ℝ) ^ (2 ^ r))⁻¹)
      exact h1.trans_eq (by ring)
    refine hros.2.trans ?_
    have hdr_nn : 0 ≤ DiscreteHeat.discreteRosenthalConst r :=
      (DiscreteHeat.discreteRosenthalConst_pos r).le
    calc DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
          ∫ om, (∫ u in a..b,
            C_cov * (N : ℝ)⁻¹ * ∑ y ∈ ({x} : Finset ℤ), (1 * Z' u y om) ^ 2) ^ (2 ^ r) ∂μ +
          DiscreteHeat.discreteRosenthalConst r * ∫ om, J om ^ q ∂μ
        ≤ DiscreteHeat.discreteRosenthalConst r * ((2 ^ r : ℝ) ^ (2 ^ r)) *
            (C_cov ^ (2 ^ r) * ((N : ℝ) ^ (2 ^ r))⁻¹ * B) +
          DiscreteHeat.discreteRosenthalConst r *
            (C_xi ^ q * C_sup * ((N : ℝ) ^ (2 ^ r))⁻¹ * B) :=
          add_le_add (mul_le_mul_of_nonneg_left hV_term (by positivity))
            (mul_le_mul_of_nonneg_left hJ_term hdr_nn)
      _ = C_ros * ((N : ℝ) ^ (2 ^ r))⁻¹ * B := by dsimp only [C_ros]; ring
  have hq1_lt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hq2)
  obtain ⟨supM, hsm_m, hsm_nn, hsm_ae, hsm_int, hsm_bd⟩ :=
    exists_martingale_sup_bound_of_upgraded hU hab ha hb x hq2 hros.1
      (by dsimp only [C_ros, C_cov, C_sup, C_M, C_d]
          have hdr := (DiscreteHeat.discreteRosenthalConst_pos r).le
          positivity)
      hMb_ros_bd
  let oscZ : Ω → ℝ := fun om ↦ driftEnv om + supM om
  have hosc_m : Measurable oscZ := hdr_m.add hsm_m
  have hosc_nn : 0 ≤ oscZ := fun om ↦ add_nonneg (hdr_nn om) (hsm_nn om)
  let f_drift : ℝ → Ω → ℝ := fun u om ↦
    (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om
  have hosc_ae : ∀ᵐ om ∂μ, ∀ u ∈ Icc a b, |Z' u x om - Z' a x om| ≤ oscZ om :=
    hsm_ae.mono fun om hom u hu ↦ by
      have hi_u := hU.drift_int om x u (hIcc hu)
      have hi_a := hU.drift_int om x a ha_TN
      have hi_au : IntervalIntegrable (fun v ↦ f_drift v om) volume a u :=
        hi_u.mono_set (by
          rw [uIcc_of_le hu.1, uIcc_of_le (hIcc hu).1]; exact Icc_subset_Icc_left ha)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_a hi_au
      have hZ_diff : Z' u x om - Z' a x om =
          (∫ v in a..u, f_drift v om) + (M' u x om - M' a x om) := by
        dsimp only [M', f_drift]
        simp only [microscopicHeatMartingale_def, intDiscreteLaplacian_eq_discreteLaplacian]
        linarith [hsplit]
      have hi_b : IntervalIntegrable (fun v ↦ |f_drift v om|) volume a b :=
        ((hU.drift_int om x b hb_TN).mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le hb_TN.1]; exact Icc_subset_Icc_left ha)).abs
      have hint_le : |∫ v in a..u, f_drift v om| ≤ driftEnv om := by
        calc |∫ v in a..u, f_drift v om|
            ≤ ∫ v in a..u, |f_drift v om| := intervalIntegral.abs_integral_le_integral_abs hu.1
          _ ≤ ∫ v in a..b, |f_drift v om| :=
              intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
                (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ abs_nonneg _) hi_b
          _ ≤ driftEnv om := hdr_ae om
      rw [hZ_diff]
      exact (abs_add_le _ _).trans (add_le_add hint_le (hom u hu))
  have hosc_pt : ∀ om, oscZ om ^ q ≤ (2 : ℝ) ^ q * (driftEnv om ^ q + supM om ^ q) := fun om ↦ by
    have h2 := two_add_pow_le (driftEnv om) (supM om) (q := q)
    rw [abs_of_nonneg (hdr_nn om), abs_of_nonneg (hsm_nn om),
      abs_of_nonneg (add_nonneg (hdr_nn om) (hsm_nn om))] at h2
    exact h2
  have hrhs_osc_int : Integrable (fun om ↦ (2 : ℝ) ^ q * (driftEnv om ^ q + supM om ^ q)) μ :=
    (hdr_int.add hsm_int).const_mul _
  have hosc_int : Integrable (fun om ↦ oscZ om ^ q) μ :=
    hrhs_osc_int.mono (hosc_m.pow_const q).aestronglyMeasurable (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (hosc_nn om) _),
        Real.norm_of_nonneg (mul_nonneg (by positivity)
          (add_nonneg (pow_nonneg (hdr_nn om) _) (pow_nonneg (hsm_nn om) _)))]
      exact hosc_pt om)
  refine ⟨oscZ, hosc_m, hosc_nn, hosc_ae, hosc_int,
    (integral_mono hosc_int hrhs_osc_int hosc_pt).trans ?_⟩
  have ha1 := integral_add hdr_int hsm_int
  rw [integral_const_mul, ha1]
  have hdr_bd' : ∫ om, driftEnv om ^ q ∂μ ≤ C_d * (b - a) ^ q * B :=
    hdr_bd.trans_eq (by dsimp only [C_d]; ring)
  have hsum : ∫ om, driftEnv om ^ q ∂μ + ∫ om, supM om ^ q ∂μ ≤
      (C_d * (b - a) ^ q + ((q : ℝ) / ((q : ℝ) - 1)) ^ q *
        (C_ros * ((N : ℝ) ^ (2 ^ r))⁻¹)) * B := by
    calc ∫ om, driftEnv om ^ q ∂μ + ∫ om, supM om ^ q ∂μ
        ≤ C_d * (b - a) ^ q * B + ((q : ℝ) / ((q : ℝ) - 1)) ^ q *
            (C_ros * ((N : ℝ) ^ (2 ^ r))⁻¹ * B) := add_le_add hdr_bd' hsm_bd
      _ = _ := by ring
  have hcoeff : C_d * (b - a) ^ q + ((q : ℝ) / ((q : ℝ) - 1)) ^ q *
      (C_ros * ((N : ℝ) ^ (2 ^ r))⁻¹) ≤
      (C_d + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * C_ros) *
        ((b - a) ^ q + ((N : ℝ) ^ (2 ^ r))⁻¹) := by
    have hba_nn : 0 ≤ (b - a) ^ q := pow_nonneg (sub_nonneg.mpr hab) q
    have hN_nn : 0 ≤ ((N : ℝ) ^ (2 ^ r))⁻¹ := by positivity
    have hCd_nn : 0 ≤ C_d := by dsimp only [C_d]; positivity
    have hCros_nn : 0 ≤ C_ros := by
      dsimp only [C_ros, C_cov, C_sup, C_M, C_d]
      have hdr := (DiscreteHeat.discreteRosenthalConst_pos r).le
      positivity
    have hq_nn : 0 ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ q := by positivity
    linarith [mul_nonneg hCd_nn hN_nn, mul_nonneg (mul_nonneg hq_nn hCros_nn) hba_nn,
      show (C_d + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * C_ros) *
          ((b - a) ^ q + ((N : ℝ) ^ (2 ^ r))⁻¹) =
        C_d * (b - a) ^ q + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * (C_ros * ((N : ℝ) ^ (2 ^ r))⁻¹) +
          (C_d * ((N : ℝ) ^ (2 ^ r))⁻¹ + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * C_ros * (b - a) ^ q)
        by ring]
  refine (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hcoeff hB0))
    (by positivity)).trans_eq ?_
  dsimp only [C_osc]; ring

end IntervalBounds

/-- `microscopicDriftPairing` reverses sign under negation of the drift field. -/
@[simp] lemma microscopicDriftPairing_neg (N : ℕ) (φ : ℝ → ℝ) (d : ℤ → ℝ) :
    microscopicDriftPairing N φ (-d) = -microscopicDriftPairing N φ d := by
  simp only [microscopicDriftPairing_def]
  split_ifs <;> simp [Pi.neg_apply, mul_neg, tsum_neg]

end ProbabilityTheory.MicroscopicLimit

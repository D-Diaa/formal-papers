module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowMartingale

/-!
# Narrow-Wedge Initial Trace and Fatou Moment Bounds

Proves:
- `tendsto_microscopic_narrowWedge_init_L2`: $L^2$ convergence of rescaled initial lattice sums
  $N^{-1}\sum_x \varphi(x/N) Z_N(0, x) \to \varphi(0)$ from `HasMicroscopicNarrowWedgeInit`.
- `narrowWedge_init_trace_of_tendsto_patchedNarrowTimeInterp`: the Dirac $\delta_0$ `init_trace`
  property for any subsequential weak limit `ν` on $C((0, T], C(\mathbb{R}))$.
- `narrowWedge_nu_weighted_L2_bound` and `narrowWedge_nu_weighted_L1_bound`: Fatou weighted
  $L^2$ and uniform-in-$s$ weighted $L^1$ bounds on `ν`.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section NarrowWedgeInitTrace

private lemma continuous_lineSpatialPairing_of_compact {φ : ℝ → ℝ} (hφ : Continuous φ)
    {K₀ C₀ : ℝ} (_hK₀ : 1 ≤ K₀) (_hC₀ : 0 ≤ C₀) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (_hbd : ∀ z : ℝ, |φ z| ≤ C₀) :
    Continuous (fun f : C(ℝ, ℝ) ↦ lineSpatialPairing f φ) := by
  have hs_φ : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K₀) (b := K₀))
      fun z hz ↦ by
        by_contra hnc; rw [mem_Icc, not_and_or, not_le, not_le] at hnc
        have hK : K₀ ≤ |z| := by
          rcases hnc with h | h
          · exact le_trans (by linarith) (neg_le_abs z)
          · exact le_trans h.le (le_abs_self z)
        exact hz (hsupp z hK)
  have hconst : Continuous (fun f : C(ℝ, ℝ) ↦ ContinuousMap.const Unit f) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  exact (continuous_lineSpatialPairing_eval (X := Unit) () hφ hs_φ).comp hconst

private lemma lineSpatialPairing_add_of_compact {f g φ : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hφ : Continuous φ) {K₀ : ℝ} (_hK₀ : 1 ≤ K₀)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) :
    lineSpatialPairing (f + g) φ = lineSpatialPairing f φ + lineSpatialPairing g φ := by
  have hint : ∀ h : ℝ → ℝ, Continuous h → Integrable (fun x : ℝ ↦ h x * φ x) := fun h hh ↦ by
    have hsupp_h : HasCompactSupport (fun x : ℝ ↦ h x * φ x) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K₀) (b := K₀))
        fun x hx ↦ by
          by_contra hnc; rw [mem_Icc, not_and_or, not_le, not_le] at hnc
          have hK : K₀ ≤ |x| := by
            rcases hnc with h1 | h1
            · exact le_trans (by linarith) (neg_le_abs x)
            · exact le_trans h1.le (le_abs_self x)
          exact hx (by simp [hsupp x hK])
    exact (hh.mul hφ).integrable_of_hasCompactSupport hsupp_h
  simp only [lineSpatialPairing_def, Pi.add_apply, add_mul]
  exact integral_add (hint f hf) (hint g hg)

private lemma lineSpatialPairing_smul_of_compact {c : ℝ} {f φ : ℝ → ℝ} :
    lineSpatialPairing (c • f) φ = c * lineSpatialPairing f φ := by
  simp only [lineSpatialPairing_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Initial-time $L^2$ convergence of rescaled lattice sums $N^{-1}\sum_{x \in \mathbb{Z}}
\varphi(x/N) Z_N(0, x)$ to $\varphi(0)$ under `HasMicroscopicNarrowWedgeInit`. -/
theorem tendsto_microscopic_narrowWedge_init_L2
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    (hZ0_am : ∀ᶠ N in atTop, ∀ x : ℤ, AEMeasurable (Z N 0 x) (P N))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun N : ℕ ↦ ∫ om, ((if N = 0 then 0 else (N : ℝ)⁻¹ *
        ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * Z N 0 x om) - φ 0) ^ 2 ∂P N)
      atTop (𝓝 0) := by
  obtain ⟨K₀, C₀, _, _, _, hK₀, hC₀, _, _, _, hout, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  let φb : ℝ →ᵇ ℝ := ⟨⟨φ, hφ.continuous⟩, 2 * C₀, fun x y ↦ by
    calc dist (φ x) (φ y) = |φ x - φ y| := Real.dist_eq _ _
      _ ≤ |φ x| + |φ y| := abs_sub _ _
      _ ≤ C₀ + C₀ := add_le_add (hbd x).1 (hbd y).1
      _ = 2 * C₀ := by ring⟩
  have hprob_φ := hInit.dirac_tendsto φb
  obtain ⟨C_init4, hC_init4, hInit_ev⟩ := hInit.weighted_moments 1 zero_lt_one 2 (by omega)
  let S : ∀ N : ℕ, Ω N → ℝ := fun N om ↦
    if N = 0 then 0 else (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * Z N 0 x om
  let X : ∀ N : ℕ, Ω N → ℝ := fun N om ↦ (S N om - φ 0) ^ 2
  have hX_am : ∀ᶠ N in atTop, AEMeasurable (X N) (P N) := by
    filter_upwards [eventually_ge_atTop 1, hZ0_am] with N hN hZ0
    have hN0 : N ≠ 0 := by omega
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    have hL_ge : ∀ x : ℤ, x ∉ DiscreteHeat.latticeBox L → φ ((x : ℝ) / (N : ℝ)) = 0 :=
      fun x hx ↦ phi_eq_zero_of_notMem_box (zero_le_one.trans hK₀) (fun z hz ↦ (hout z hz).1)
        hN hx
    have hS_eq : S N = fun om ↦ (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) * Z N 0 x om := by
      ext om; dsimp only [S]
      rw [ite_eq_right fun h ↦ absurd h hN0,
        tsum_eq_sum (s := DiscreteHeat.latticeBox L) fun x hx ↦ by rw [hL_ge x hx, zero_mul]]
    have hS_am : AEMeasurable (S N) (P N) := by
      rw [hS_eq]
      exact (Finset.aemeasurable_fun_sum _ fun x _ ↦
        aemeasurable_const.mul (hZ0 x)).const_mul _
    exact ((hS_am.sub aemeasurable_const).pow_const 2)
  have hX_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {om | δ < |X N om|}) atTop (𝓝 0) := fun δ hδ ↦ by
    have hsub := hprob_φ (√δ) (Real.sqrt_pos.mpr hδ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun N ↦ ?_) hsub
    refine measureReal_mono fun om hom ↦ ?_
    have hom' : δ < (S N om - φ 0) ^ 2 := by
      simpa only [Set.mem_ofPred_eq, X, abs_of_nonneg (sq_nonneg (S N om - φ 0))] using hom
    rw [Set.mem_ofPred_eq]
    have hsq : √δ < |S N om - φ 0| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt hδ.le hom'
    simpa only [S, φb, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk] using hsq
  let B : ℝ := 8 * (C₀ ^ 4 * C_init4 + |φ 0| ^ 4)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hX_sq : ∀ᶠ N in atTop,
      Integrable (fun om ↦ |X N om| ^ 2) (P N) ∧ ∫ om, |X N om| ^ 2 ∂P N ≤ B := by
    filter_upwards [eventually_ge_atTop 1, hZ0_am, hInit_ev] with N hN hZ0 hIn
    have hN0 : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    obtain ⟨hsum_ae, h_int4, h_bd4⟩ := hIn
    have h_int4' : Integrable (fun om ↦ ((N : ℝ)⁻¹ *
        ∑' x : ℤ, Real.exp (1 * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om|) ^ 4) (P N) := by
      simpa only [show 2 * 2 = 4 by norm_num] using h_int4
    have h_bd4' : ∫ om, ((N : ℝ)⁻¹ *
        ∑' x : ℤ, Real.exp (1 * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om|) ^ 4 ∂P N ≤ C_init4 := by
      simpa only [show 2 * 2 = 4 by norm_num] using h_bd4
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    have hL_ge : ∀ x : ℤ, x ∉ DiscreteHeat.latticeBox L → φ ((x : ℝ) / (N : ℝ)) = 0 :=
      fun x hx ↦ phi_eq_zero_of_notMem_box (zero_le_one.trans hK₀) (fun z hz ↦ (hout z hz).1)
        hN hx
    have hS_eq : S N = fun om ↦ (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        φ ((x : ℝ) / (N : ℝ)) * Z N 0 x om := by
      ext om; dsimp only [S]
      rw [ite_eq_right fun h ↦ absurd h hN0,
        tsum_eq_sum (s := DiscreteHeat.latticeBox L) fun x hx ↦ by rw [hL_ge x hx, zero_mul]]
    have hS_am : AEMeasurable (S N) (P N) := by
      rw [hS_eq]
      exact (Finset.aemeasurable_fun_sum _ fun x _ ↦
        aemeasurable_const.mul (hZ0 x)).const_mul _
    have hX_amN : AEMeasurable (X N) (P N) := (hS_am.sub aemeasurable_const).pow_const 2
    let W : Ω N → ℝ := fun om ↦ (N : ℝ)⁻¹ *
      ∑' x : ℤ, Real.exp (1 * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om|
    have hae_le : ∀ᵐ om ∂P N, |X N om| ^ 2 ≤ 8 * (C₀ ^ 4 * W om ^ 4 + |φ 0| ^ 4) := by
      filter_upwards [hsum_ae] with om hom
      have hS_abs : |S N om| ≤ C₀ * W om := by
        rw [hS_eq]
        have hsum_box : |∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * Z N 0 x om| ≤
            C₀ * ∑' x : ℤ, Real.exp (1 * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om| := by
          calc |∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * Z N 0 x om|
              ≤ ∑ x ∈ DiscreteHeat.latticeBox L, |φ ((x : ℝ) / (N : ℝ)) * Z N 0 x om| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ x ∈ DiscreteHeat.latticeBox L,
                  C₀ * (Real.exp (1 * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om|) := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                rw [abs_mul]
                refine mul_le_mul ((hbd _).1) ?_ (abs_nonneg _) hC₀
                exact le_mul_of_one_le_left (abs_nonneg _)
                  (Real.one_le_exp (div_nonneg (by positivity) hN_pos.le))
            _ = C₀ * ∑ x ∈ DiscreteHeat.latticeBox L,
                  Real.exp (1 * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om| := by
                rw [Finset.mul_sum]
            _ ≤ C₀ * ∑' x : ℤ, Real.exp (1 * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om| := by
                refine mul_le_mul_of_nonneg_left (hom.sum_le_tsum _ fun x _ ↦ ?_) hC₀
                exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        calc (N : ℝ)⁻¹ * |∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * Z N 0 x om|
            ≤ (N : ℝ)⁻¹ * (C₀ * ∑' x : ℤ, Real.exp (1 * |(x : ℝ)| / (N : ℝ)) * |Z N 0 x om|) :=
              mul_le_mul_of_nonneg_left hsum_box (inv_nonneg.mpr hN_pos.le)
          _ = C₀ * W om := by dsimp only [W]; ring
      have htri : |S N om - φ 0| ≤ C₀ * W om + |φ 0| :=
        (abs_sub _ _).trans (add_le_add hS_abs le_rfl)
      have hpow4 : |X N om| ^ 2 ≤ (C₀ * W om + |φ 0|) ^ 4 := by
        dsimp only [X]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (S N om - φ 0), ← pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) htri 4
      have h8 : (C₀ * W om + |φ 0|) ^ 4 ≤ 8 * ((C₀ * W om) ^ 4 + |φ 0| ^ 4) := by
        have h2 : (C₀ * W om + |φ 0|) ^ 2 ≤ 2 * ((C₀ * W om) ^ 2 + |φ 0| ^ 2) := by
          nlinarith [sq_nonneg (C₀ * W om - |φ 0|)]
        have h4 : (C₀ * W om + |φ 0|) ^ 4 ≤ 4 * ((C₀ * W om) ^ 2 + |φ 0| ^ 2) ^ 2 := by
          calc (C₀ * W om + |φ 0|) ^ 4 = ((C₀ * W om + |φ 0|) ^ 2) ^ 2 := by ring
            _ ≤ (2 * ((C₀ * W om) ^ 2 + |φ 0| ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
            _ = 4 * ((C₀ * W om) ^ 2 + |φ 0| ^ 2) ^ 2 := by ring
        have hsq : ((C₀ * W om) ^ 2 + |φ 0| ^ 2) ^ 2 ≤ 2 * ((C₀ * W om) ^ 4 + |φ 0| ^ 4) := by
          nlinarith [sq_nonneg ((C₀ * W om) ^ 2 - |φ 0| ^ 2)]
        linarith
      exact hpow4.trans (h8.trans_eq (by ring))
    have hmaj : Integrable (fun om ↦ 8 * (C₀ ^ 4 * W om ^ 4 + |φ 0| ^ 4)) (P N) :=
      ((h_int4'.const_mul (C₀ ^ 4)).add (integrable_const (|φ 0| ^ 4))).const_mul 8
    have hintX2 : Integrable (fun om ↦ |X N om| ^ 2) (P N) :=
      hmaj.mono' (((continuous_abs.measurable.comp_aemeasurable hX_amN).pow_const
          2).aestronglyMeasurable)
        (hae_le.mono fun om hom ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hom)
    refine ⟨hintX2, ?_⟩
    calc ∫ om, |X N om| ^ 2 ∂P N
        ≤ ∫ om, 8 * (C₀ ^ 4 * W om ^ 4 + |φ 0| ^ 4) ∂P N :=
          integral_mono_ae hintX2 hmaj hae_le
      _ = 8 * (C₀ ^ 4 * ∫ om, W om ^ 4 ∂P N + |φ 0| ^ 4) := by
          rw [integral_const_mul, integral_add (h_int4'.const_mul _) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ B := by dsimp only [B]; gcongr
  have hlim := tendsto_integral_abs_zero_of_tendsto_prob_zero_sq_bd hX_am hX_prob hB hX_sq
  refine hlim.congr fun N ↦ integral_congr_ae (.of_forall fun om ↦ ?_)
  dsimp only [X, S]
  rw [abs_of_nonneg (sq_nonneg _)]

private lemma lineSpatialPairing_spatialLinearInterp_sub_tsum_L2
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {N : ℕ} (hN : 1 ≤ N)
    {φ : ℝ → ℝ} {K₀ C₁ : ℝ} (hK₀ : 1 ≤ K₀) (hC₁ : 0 ≤ C₁) (hφ_cont : Continuous φ)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (hφ_lip : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ C₁ * |z₁ - z₂|)
    {u : ℤ → Ω → ℝ} (hu_m : ∀ x : ℤ, AEMeasurable (u x) μ)
    (hu_int : ∀ x : ℤ, Integrable (fun om ↦ |u x om| ^ 2) μ)
    {β B : ℝ} (_hβ : 0 < β) (_hB : 0 ≤ B)
    (hu_bd : ∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2),
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, u x om ^ 2 ∂μ ≤ (N : ℝ) * B) :
    let _L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    Integrable (fun om ↦ (lineSpatialPairing (spatialLinearInterp N (u · om)) φ -
        (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * u x om) ^ 2) μ ∧
    ∫ om, (lineSpatialPairing (spatialLinearInterp N (u · om)) φ -
        (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * u x om) ^ 2 ∂μ ≤
      4 * C₁ ^ 2 * (2 * K₀ + 7) * Real.exp (β * (K₀ + 3)) * ((N : ℝ) ^ 2)⁻¹ * B := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hL_ge : ∀ x : ℤ, x ∉ DiscreteHeat.latticeBox L → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ phi_eq_zero_of_notMem_box (zero_le_one.trans hK₀) hsupp hN hx
  have htsum_eq : ∀ om, (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * u x om =
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u x om := fun om ↦ by
    rw [tsum_eq_sum (s := DiscreteHeat.latticeBox L) fun x hx ↦ by rw [hL_ge x hx, zero_mul]]
  have h_diff_pt : ∀ om, (lineSpatialPairing (spatialLinearInterp N (u · om)) φ -
      (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * u x om) ^ 2 ≤
      4 * C₁ ^ 2 * ((N : ℝ) ^ 2)⁻¹ ^ 2 * (DiscreteHeat.latticeBox L).card *
        ∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2 := fun om ↦ by
    rw [htsum_eq]
    have h1 := abs_lineSpatialPairing_spatialLinearInterp_sub_le hK₀ hC₁ hφ_cont hsupp hφ_lip hN
      (u · om)
    have h2 : (lineSpatialPairing (spatialLinearInterp N (u · om)) φ -
        (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u x om) ^ 2 ≤
        (2 * C₁ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs : (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 2 ≤
        (DiscreteHeat.latticeBox L).card * ∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2 := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (DiscreteHeat.latticeBox L)
        (fun _ ↦ (1 : ℝ)) (fun x ↦ |u x om|)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        sq_abs] using hsq
    calc (lineSpatialPairing (spatialLinearInterp N (u · om)) φ -
          (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u x om) ^ 2
        ≤ (2 * C₁ * ((N : ℝ) ^ 2)⁻¹) ^ 2 *
            (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 2 := h2.trans_eq (by ring)
      _ ≤ (2 * C₁ * ((N : ℝ) ^ 2)⁻¹) ^ 2 *
            ((DiscreteHeat.latticeBox L).card *
              ∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2) := by gcongr
      _ = _ := by ring
  have hsum_int : Integrable (fun om ↦ ∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2) μ :=
    integrable_finsetSum _ fun x _ ↦ by simpa only [sq_abs] using hu_int x
  have h_am : AEMeasurable (fun om ↦ lineSpatialPairing (spatialLinearInterp N (u · om)) φ -
      (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * u x om) μ := by
    have h_m1 :
        AEMeasurable (fun om ↦ lineSpatialPairing (spatialLinearInterp N (u · om)) φ) μ := by
      obtain ⟨C₀, hφ_box⟩ := hφ_cont.bounded_above_of_compact_support
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K₀) (b := K₀))
          fun z hz ↦ by
            by_contra hnc; rw [mem_Icc, not_and_or, not_le, not_le] at hnc
            have hK : K₀ ≤ |z| := by
              rcases hnc with h | h
              · exact le_trans (by linarith) (neg_le_abs z)
              · exact le_trans h.le (le_abs_self z)
            exact hz (hsupp z hK))
      let cφ := continuous_lineSpatialPairing_of_compact hφ_cont hK₀ (le_max_right C₀ 0) hsupp
        fun z ↦ (by simpa [Real.norm_eq_abs] using hφ_box z : |φ z| ≤ C₀).trans (le_max_left _ _)
      have hs_m : AEMeasurable (fun om ↦ spatialLinearInterp N (u · om)) μ := by
        refine (ContinuousMap.measurable_iff_eval.mpr ?_).comp_aemeasurable
          (aemeasurable_pi_iff.mpr hu_m) (g := fun v : ℤ → ℝ ↦ spatialLinearInterp N v)
        exact fun y ↦ by
          simp_rw [spatialLinearInterp_apply_of_ne_zero (by omega : N ≠ 0)]
          exact ((measurable_pi_apply _).const_mul _).add ((measurable_pi_apply _).const_mul _)
      exact cφ.measurable.comp_aemeasurable hs_m
    have h_m2 : AEMeasurable (fun om ↦ (N : ℝ)⁻¹ * ∑' x : ℤ,
        φ ((x : ℝ) / (N : ℝ)) * u x om) μ := by
      simp_rw [htsum_eq]
      exact (Finset.aemeasurable_fun_sum _ fun x _ ↦
        aemeasurable_const.mul (hu_m x)).const_mul _
    exact h_m1.sub h_m2
  have hint : Integrable (fun om ↦ (lineSpatialPairing (spatialLinearInterp N (u · om)) φ -
      (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * u x om) ^ 2) μ := by
    refine (hsum_int.const_mul (4 * C₁ ^ 2 * ((N : ℝ) ^ 2)⁻¹ ^ 2 *
        (DiscreteHeat.latticeBox L).card)).mono'
      ((h_am.pow_const 2).aestronglyMeasurable) (.of_forall fun om ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h_diff_pt om
  refine ⟨hint, ?_⟩
  have hcard : ((DiscreteHeat.latticeBox L).card : ℝ) ≤ (2 * K₀ + 7) * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : (L : ℝ) ≤ K₀ * (N : ℝ) + 3 := by
      dsimp only [L]; push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ K₀ * (N : ℝ))]
    have hcard_nat : (DiscreteHeat.latticeBox L).card = 2 * L + 1 := by
      rw [DiscreteHeat.latticeBox_def, Int.card_Icc]; omega
    calc ((DiscreteHeat.latticeBox L).card : ℝ) = 2 * (L : ℝ) + 1 := by
          rw [hcard_nat]; push_cast; ring
      _ ≤ 2 * (K₀ * (N : ℝ) + 3) + 1 := by linarith
      _ = 2 * K₀ * (N : ℝ) + 7 := by ring
      _ ≤ 2 * K₀ * (N : ℝ) + 7 * (N : ℝ) := by linarith
      _ = (2 * K₀ + 7) * (N : ℝ) := by ring
  have hexp_sum : ∑ x ∈ DiscreteHeat.latticeBox L, ∫ om, u x om ^ 2 ∂μ ≤
      Real.exp (β * (K₀ + 3)) * (N : ℝ) * B := by
    have hx_le : ∀ x ∈ DiscreteHeat.latticeBox L,
        ∫ om, u x om ^ 2 ∂μ ≤
          Real.exp (β * (K₀ + 3)) * (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, u x om ^ 2 ∂μ) :=
      fun x hx ↦ by
        rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx
        have hceil : (L : ℝ) ≤ (K₀ + 3) * (N : ℝ) := by
          dsimp only [L]; push_cast
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ K₀ * (N : ℝ))
          nlinarith
        have hax : |(x : ℝ)| / (N : ℝ) ≤ K₀ + 3 := by
          rw [div_le_iff₀ hN_pos, abs_le]
          have h1 : -(L : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
          have h2 : (x : ℝ) ≤ (L : ℝ) := by exact_mod_cast hx.2
          constructor <;> linarith
        have hexp : 1 ≤ Real.exp (β * (K₀ + 3)) * Real.exp (-β * |(x : ℝ)| / (N : ℝ)) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have h1 : β * |(x : ℝ)| / (N : ℝ) ≤ β * (K₀ + 3) := by
            calc β * |(x : ℝ)| / (N : ℝ) = β * (|(x : ℝ)| / (N : ℝ)) := by ring
              _ ≤ β * (K₀ + 3) := mul_le_mul_of_nonneg_left hax _hβ.le
          have h2 : -β * |(x : ℝ)| / (N : ℝ) = -(β * |(x : ℝ)| / (N : ℝ)) := by ring
          linarith
        calc ∫ om, u x om ^ 2 ∂μ
            ≤ (Real.exp (β * (K₀ + 3)) * Real.exp (-β * |(x : ℝ)| / (N : ℝ))) *
                ∫ om, u x om ^ 2 ∂μ :=
              le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _) hexp
          _ = _ := by ring
    calc ∑ x ∈ DiscreteHeat.latticeBox L, ∫ om, u x om ^ 2 ∂μ
        ≤ ∑ x ∈ DiscreteHeat.latticeBox L,
            Real.exp (β * (K₀ + 3)) * (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
              ∫ om, u x om ^ 2 ∂μ) := Finset.sum_le_sum hx_le
      _ = Real.exp (β * (K₀ + 3)) * ∑ x ∈ DiscreteHeat.latticeBox L,
            Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, u x om ^ 2 ∂μ := by rw [Finset.mul_sum]
      _ ≤ Real.exp (β * (K₀ + 3)) * ((N : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hu_bd (Real.exp_pos _).le
      _ = Real.exp (β * (K₀ + 3)) * (N : ℝ) * B := by ring
  calc ∫ om, (lineSpatialPairing (spatialLinearInterp N (u · om)) φ -
        (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * u x om) ^ 2 ∂μ
      ≤ ∫ om, (4 * C₁ ^ 2 * ((N : ℝ) ^ 2)⁻¹ ^ 2 * (DiscreteHeat.latticeBox L).card *
          ∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2) ∂μ :=
        integral_mono hint (hsum_int.const_mul _) h_diff_pt
    _ = 4 * C₁ ^ 2 * ((N : ℝ) ^ 2)⁻¹ ^ 2 * (DiscreteHeat.latticeBox L).card *
          ∑ x ∈ DiscreteHeat.latticeBox L, ∫ om, u x om ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun x _ ↦ by
          simpa only [sq_abs] using hu_int x]
    _ ≤ 4 * C₁ ^ 2 * ((N : ℝ) ^ 2)⁻¹ ^ 2 * ((2 * K₀ + 7) * (N : ℝ)) *
          (Real.exp (β * (K₀ + 3)) * (N : ℝ) * B) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hcard (by positivity)) hexp_sum
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = 4 * C₁ ^ 2 * (2 * K₀ + 7) * Real.exp (β * (K₀ + 3)) * ((N : ℝ) ^ 2)⁻¹ * B := by
        field_simp [hN_ne]

private lemma narrowWedge_init_trace_grid_L2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {N : ℕ} (hN : 1 ≤ N)
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (hCD : 0 ≤ C_D) (hCE : 0 ≤ C_E)
    {κ₁ C₁m M_Q β : ℝ} (hκ₁ : 0 ≤ κ₁) (hC₁m : 0 ≤ C₁m) (hMQ : 0 ≤ M_Q)
    (hβ_eq : β = 2 * κ₁ + 1)
    (hMomN : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z ((N : ℝ) ^ 2 * s) x om| ^ (2 * 1)) μ ∧
      ∫ om, |Z ((N : ℝ) ^ 2 * s) x om| ^ (2 * 1) ∂μ ≤
        C₁m * ((s + ((N : ℝ) ^ 2)⁻¹) ^ 1)⁻¹ *
          Real.exp (2 * ((1 : ℕ) : ℝ) * κ₁ * |(x : ℝ)| / (N : ℝ)))
    (hEnvN : ∀ s ∈ Ioc (0 : ℝ) T, √s * ((N : ℝ)⁻¹ * ∑' x : ℤ,
      Real.exp (-(2 * κ₁ + 1) * |(x : ℝ)| / (N : ℝ)) *
        ∫ om, Z ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ) ≤ M_Q)
    {φ : ℝ → ℝ} {K₀ C₀ C₁_lip C_φ : ℝ} (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀)
    (hC₁_lip : 0 ≤ C₁_lip) (hCφ : 0 ≤ C_φ)
    (hφ_cont : Continuous φ) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (hbd_φ : ∀ z : ℝ, |φ z| ≤ C₀)
    (hφ_lip : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ C₁_lip * |z₁ - z₂|)
    (hφ_exp : ∀ z : ℝ, |φ z| ≤ C_φ * Real.exp (-β * |z|))
    (hφ''_exp : ∀ z : ℝ, |deriv (deriv φ) z| ≤ C_φ * Real.exp (-β * |z|))
    (hda : ∀ z : ℝ, HasDerivAt φ (deriv φ z) z ∧
      HasDerivAt (deriv φ) (deriv (deriv φ) z) z ∧
      HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) z) z)
    {t δ : ℝ} (_ht : t ∈ Ioc (0 : ℝ) T) (_hδ : 0 < δ)
    (hinit_lt : ∫ om, ((N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * Z 0 x om - φ 0) ^ 2 ∂μ <
      δ / 6)
    (herr_lt : 3 * (4 * C₁_lip ^ 2 * (2 * K₀ + 7) * Real.exp (β * (K₀ + 3)) *
      (M_Q / √(t / 2)) * ((N : ℝ) ^ 2)⁻¹) < δ / 2)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) (hs_ge : t / 2 ≤ s) (hs_le : s ≤ 2 * t) :
    let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
    let C_lap : ℝ := 2 * (α * Real.exp β * C_φ) ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T
    let C_dr : ℝ := 2 * (C_D * C_φ) ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T
    let C_mart : ℝ := 2 * C_cov * C_φ ^ 2 * M_Q
    let C_wp : ℝ := 3 * (C_lap + C_dr + C_mart)
    Integrable (fun om ↦ (lineSpatialPairing
      (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * s) · om)) φ - φ 0) ^ 2) μ ∧
    ∫ om, (lineSpatialPairing
      (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * s) · om)) φ - φ 0) ^ 2 ∂μ ≤
      3 * C_wp * √(2 * t) + δ := by
  intro C_cov C_lap C_dr C_mart C_wp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hβ : 0 < β := by rw [hβ_eq]; linarith
  have hκβ : 2 * κ₁ < β := by rw [hβ_eq]; linarith
  have hZ_eq_N : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Z' ((N : ℝ) ^ 2 * r) x =ᵐ[μ] Z ((N : ℝ) ^ 2 * r) x := fun r _ x ↦ by
    filter_upwards [ae_iff.mpr hU.good_null] with om hom
    exact hU.Z'_eq _ _ om (by simpa using hom)
  have hZ_am' : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : ℤ, AEMeasurable (Z' ((N : ℝ) ^ 2 * r) x) μ :=
    fun r hr x ↦ by
      have hτ : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
        ⟨mul_nonneg (sq_nonneg _) hr.1, mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩
      let 𝒢 := ℱ.ambientNullAugmentation μ
      exact ((hU.Z'_sm _ hτ x).measurable.mono (𝒢.rightCont.le _) le_rfl).aemeasurable
  have hZ_int' : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2) μ := fun r hr x ↦ by
    have h1 : Integrable (fun om ↦ |Z ((N : ℝ) ^ 2 * r) x om| ^ 2) μ := by
      simpa only [mul_one, Nat.cast_one] using (hMomN r hr x).1
    exact h1.congr ((hZ_eq_N r hr x).symm.fun_comp (fun v ↦ |v| ^ 2))
  have hZ_bd_N' : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ ≤
        (C₁m * (N : ℝ) ^ 2) * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) := fun r hr x ↦ by
    have heq : ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ =
        ∫ om, |Z ((N : ℝ) ^ 2 * r) x om| ^ 2 ∂μ :=
      integral_congr_ae ((hZ_eq_N r hr x).fun_comp (fun v ↦ |v| ^ 2))
    rw [heq]
    have hinv : ((r + ((N : ℝ) ^ 2)⁻¹) ^ 1)⁻¹ ≤ (N : ℝ) ^ 2 := by
      rw [pow_one, inv_le_iff_one_le_mul₀
        (add_pos_of_nonneg_of_pos hr.1 (inv_pos.mpr (sq_pos_of_pos hN_pos)))]
      have h0 : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
      nlinarith [hr.1, sq_nonneg (N : ℝ)]
    have h2 := (hMomN r hr x).2
    simp only [Nat.cast_one, mul_one] at h2
    exact h2.trans (by gcongr)
  have hEnv' : ∀ r ∈ Ioc (0 : ℝ) T, √r * ((N : ℝ)⁻¹ * ∑' x : ℤ,
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * r) x om ^ 2 ∂μ) ≤
      M_Q := fun r hr ↦ by
    have h_ae_eq : ∀ x : ℤ, ∫ om, Z' ((N : ℝ) ^ 2 * r) x om ^ 2 ∂μ =
        ∫ om, Z ((N : ℝ) ^ 2 * r) x om ^ 2 ∂μ := fun x ↦
      integral_congr_ae ((hZ_eq_N r ⟨hr.1.le, hr.2⟩ x).fun_comp (fun v ↦ v ^ 2))
    simp_rw [h_ae_eq, hβ_eq]
    exact hEnvN r hr
  have hs_pos : 0 < s := hs.1
  have hB_nn : 0 ≤ M_Q / √(t / 2) := by positivity
  have hsumm_s : Summable fun x : ℤ ↦ Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
      ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ := by
    have hmaj : Summable fun x : ℤ ↦ (C₁m * (N : ℝ) ^ 2) *
        Real.exp (-(β - 2 * κ₁) * |(x : ℝ)| / (N : ℝ)) := by
      have h0 := (summable_exp_neg_abs_int' (div_pos (sub_pos.mpr hκβ) hN_pos)).mul_left
        (C₁m * (N : ℝ) ^ 2)
      exact h0.congr fun x ↦ by congr 2; ring
    refine .of_nonneg_of_le (fun x ↦ mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ ↦ sq_nonneg _)) (fun x ↦ ?_) hmaj
    have hbx := hZ_bd_N' s ⟨hs.1.le, hs.2⟩ x
    simp_rw [sq_abs] at hbx
    calc Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ
        ≤ Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
            ((C₁m * (N : ℝ) ^ 2) * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hbx (Real.exp_pos _).le
      _ = (C₁m * (N : ℝ) ^ 2) * (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
            Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) := by ring
      _ = (C₁m * (N : ℝ) ^ 2) * Real.exp (-(β - 2 * κ₁) * |(x : ℝ)| / (N : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  let Lbox : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  have hu_bd : ∑ x ∈ DiscreteHeat.latticeBox Lbox,
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ ≤
      (N : ℝ) * (M_Q / √(t / 2)) := by
    have hts : (N : ℝ)⁻¹ * ∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
        ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ ≤ M_Q / √(t / 2) := by
      have h1 := (le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)).mpr (by
        simpa only [mul_comm (√s)] using hEnv' s hs)
      exact h1.trans (div_le_div_of_nonneg_left hMQ (Real.sqrt_pos.mpr (by linarith [hs.1, hs_ge]))
        (Real.sqrt_le_sqrt hs_ge))
    have hfin := hsumm_s.sum_le_tsum (DiscreteHeat.latticeBox Lbox) fun x _ ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
    exact hfin.trans ((inv_mul_le_iff₀ hN_pos).mp hts)
  have h_interp := lineSpatialPairing_spatialLinearInterp_sub_tsum_L2 hN hK₀ hC₁_lip
    hφ_cont hsupp hφ_lip (hZ_am' s ⟨hs.1.le, hs.2⟩) (hZ_int' s ⟨hs.1.le, hs.2⟩)
    hβ hB_nn hu_bd
  have h_wp := microscopic_weak_pairing_L2_le_of_upgraded hα.le hs.1 hs.2 hN hCD hCE hU
    hβ hκ₁ hκβ (by positivity) hMQ hCφ hZ_int' hZ_bd_N'
    (fun r hr ↦ hEnv' r ⟨hr.1, hr.2.trans hs.2⟩) (fun z ↦ (hda z).1) (fun z ↦ (hda z).2.1)
    hφ_exp hφ''_exp
  have h_wp_bd : ∫ om, ((N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) *
      (Z' ((N : ℝ) ^ 2 * s) x om - Z' 0 x om)) ^ 2 ∂μ ≤ C_wp * √(2 * t) := by
    have hCwp_nn : 0 ≤ C_wp := by dsimp only [C_wp, C_lap, C_dr, C_mart, C_cov]; positivity
    exact h_wp.2.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs_le) hCwp_nn)
  let Lf : Ω → ℝ := fun om ↦
    lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * s) · om)) φ
  let Sf : Ω → ℝ := fun om ↦
    (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * s) x om
  let S0f : Ω → ℝ := fun om ↦
    (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * Z' 0 x om
  have hL0 : ∀ x : ℤ, x ∉ DiscreteHeat.latticeBox Lbox → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ phi_eq_zero_of_notMem_box (zero_le_one.trans hK₀) hsupp hN hx
  have h_tsum_sub : ∀ᵐ om ∂μ, Sf om - S0f om =
      (N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * (Z' ((N : ℝ) ^ 2 * s) x om - Z' 0 x om) :=
    .of_forall fun om ↦ by
      have hs1 : Summable fun x : ℤ ↦ φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * s) x om :=
        summable_of_ne_finset_zero (s := DiscreteHeat.latticeBox Lbox) fun x hx ↦ by
          rw [hL0 x hx, zero_mul]
      have hs0 : Summable fun x : ℤ ↦ φ ((x : ℝ) / (N : ℝ)) * Z' 0 x om :=
        summable_of_ne_finset_zero (s := DiscreteHeat.latticeBox Lbox) fun x hx ↦ by
          rw [hL0 x hx, zero_mul]
      dsimp only [Sf, S0f]
      rw [← mul_sub, ← hs1.tsum_sub hs0]
      congr 1; exact tsum_congr fun x ↦ by ring
  have h_sq_ae : (fun om ↦ (Sf om - S0f om) ^ 2) =ᵐ[μ] fun om ↦
      ((N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) *
        (Z' ((N : ℝ) ^ 2 * s) x om - Z' 0 x om)) ^ 2 := by
    filter_upwards [h_tsum_sub] with om hom; rw [hom]
  have hint_wp : Integrable (fun om ↦ (Sf om - S0f om) ^ 2) μ :=
    h_wp.2.1.congr h_sq_ae.symm
  have hint_wp_bd : ∫ om, (Sf om - S0f om) ^ 2 ∂μ ≤ C_wp * √(2 * t) := by
    rw [integral_congr_ae h_sq_ae]; exact h_wp_bd
  have h_s0_ae : (fun om ↦ (S0f om - φ 0) ^ 2) =ᵐ[μ] fun om ↦
      ((N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * Z 0 x om - φ 0) ^ 2 := by
    filter_upwards [ae_iff.mpr hU.good_null] with om hom
    have h0' : ∀ x : ℤ, Z' 0 x om = Z 0 x om := fun x ↦ hU.Z'_eq 0 x om (by simpa using hom)
    dsimp only [S0f]; congr 3; exact tsum_congr fun x ↦ by rw [h0' x]
  have h_s0_int : Integrable (fun om ↦ (S0f om - φ 0) ^ 2) μ := by
    have h0m : AEMeasurable S0f μ := by
      have hsum_eq : S0f = fun om ↦ (N : ℝ)⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox Lbox, φ ((x : ℝ) / (N : ℝ)) * Z' 0 x om :=
        funext fun om ↦ by
          dsimp only [S0f]; congr 1
          exact tsum_eq_sum fun x hx ↦ by rw [hL0 x hx, zero_mul]
      rw [hsum_eq]
      exact (Finset.aemeasurable_fun_sum _ fun x _ ↦
        aemeasurable_const.mul
          (by simpa only [mul_zero] using hZ_am' 0 ⟨le_rfl, hT.le⟩ x)).const_mul _
    have hsum0_int : Integrable (fun om ↦ ∑ x ∈ DiscreteHeat.latticeBox Lbox, Z' 0 x om ^ 2) μ :=
      integrable_finsetSum _ fun x _ ↦ by
        simpa only [mul_zero, sq_abs] using hZ_int' 0 ⟨le_rfl, hT.le⟩ x
    let Cmax : ℝ := ∑ x ∈ DiscreteHeat.latticeBox Lbox, φ ((x : ℝ) / (N : ℝ)) ^ 2
    have hdom_0 : Integrable (fun om ↦ 2 * ((N : ℝ)⁻¹ ^ 2 * Cmax *
        ∑ x ∈ DiscreteHeat.latticeBox Lbox, Z' 0 x om ^ 2) + 2 * φ 0 ^ 2) μ :=
      ((hsum0_int.const_mul ((N : ℝ)⁻¹ ^ 2 * Cmax)).const_mul 2).add (integrable_const _)
    refine hdom_0.mono' (((h0m.sub aemeasurable_const).pow_const 2).aestronglyMeasurable)
      (.of_forall fun om ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hS0_eq : S0f om = (N : ℝ)⁻¹ *
        ∑ x ∈ DiscreteHeat.latticeBox Lbox, φ ((x : ℝ) / (N : ℝ)) * Z' 0 x om := by
      dsimp only [S0f]; congr 1
      exact tsum_eq_sum fun x hx ↦ by rw [hL0 x hx, zero_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (DiscreteHeat.latticeBox Lbox)
      (fun x ↦ φ ((x : ℝ) / (N : ℝ))) (fun x ↦ Z' 0 x om)
    have hsq2 : (S0f om - φ 0) ^ 2 ≤ 2 * S0f om ^ 2 + 2 * φ 0 ^ 2 := by
      nlinarith [sq_nonneg (S0f om + φ 0)]
    calc (S0f om - φ 0) ^ 2 ≤ 2 * S0f om ^ 2 + 2 * φ 0 ^ 2 := hsq2
      _ = 2 * ((N : ℝ)⁻¹ ^ 2 * (∑ x ∈ DiscreteHeat.latticeBox Lbox,
            φ ((x : ℝ) / (N : ℝ)) * Z' 0 x om) ^ 2) + 2 * φ 0 ^ 2 := by rw [hS0_eq]; ring
      _ ≤ 2 * ((N : ℝ)⁻¹ ^ 2 * (Cmax * ∑ x ∈ DiscreteHeat.latticeBox Lbox, Z' 0 x om ^ 2)) +
            2 * φ 0 ^ 2 := by gcongr
      _ = _ := by ring
  have h_s0_bd : ∫ om, (S0f om - φ 0) ^ 2 ∂μ ≤ δ / 6 := by
    rw [integral_congr_ae h_s0_ae]; exact hinit_lt.le
  have hs_m : AEMeasurable (fun om ↦ spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * s) · om)) μ := by
    refine (ContinuousMap.measurable_iff_eval.mpr ?_).comp_aemeasurable
      (aemeasurable_pi_iff.mpr (hZ_am' s ⟨hs.1.le, hs.2⟩))
      (g := fun v : ℤ → ℝ ↦ spatialLinearInterp N v)
    exact fun y ↦ by
      simp_rw [spatialLinearInterp_apply_of_ne_zero (by omega : N ≠ 0)]
      exact ((measurable_pi_apply _).const_mul _).add ((measurable_pi_apply _).const_mul _)
  have hc_pair : Continuous (fun g : C(ℝ, ℝ) ↦ lineSpatialPairing g φ) :=
    continuous_lineSpatialPairing_of_compact hφ_cont hK₀ hC₀ hsupp hbd_φ
  have hm_L : AEMeasurable Lf μ := hc_pair.measurable.comp_aemeasurable hs_m
  have hm_sq : AEStronglyMeasurable (fun om ↦ (Lf om - φ 0) ^ 2) μ :=
    ((hm_L.sub aemeasurable_const).pow_const 2).aestronglyMeasurable
  have hdom : Integrable (fun om ↦
      3 * ((Lf om - Sf om) ^ 2 + (Sf om - S0f om) ^ 2 + (S0f om - φ 0) ^ 2)) μ :=
    ((h_interp.1.add hint_wp).add h_s0_int).const_mul 3
  have hpt_le : ∀ om, (Lf om - φ 0) ^ 2 ≤
      3 * ((Lf om - Sf om) ^ 2 + (Sf om - S0f om) ^ 2 + (S0f om - φ 0) ^ 2) := fun om ↦ by
    have heq : Lf om - φ 0 = (Lf om - Sf om) + (Sf om - S0f om) + (S0f om - φ 0) := by ring
    rw [heq]; exact sq_add_three_le _ _ _
  have hint_L : Integrable (fun om ↦ (Lf om - φ 0) ^ 2) μ :=
    hdom.mono' hm_sq (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le om)
  refine ⟨hint_L, ?_⟩
  have hint_eq : ∫ om, 3 * ((Lf om - Sf om) ^ 2 + (Sf om - S0f om) ^ 2 + (S0f om - φ 0) ^ 2) ∂μ =
      3 * (∫ om, (Lf om - Sf om) ^ 2 ∂μ + ∫ om, (Sf om - S0f om) ^ 2 ∂μ +
        ∫ om, (S0f om - φ 0) ^ 2 ∂μ) :=
    (integral_const_mul _ _).trans (congr_arg (3 * ·)
      ((integral_add (h_interp.1.add hint_wp) h_s0_int).trans
        (congr_arg (· + _) (integral_add h_interp.1 hint_wp))))
  calc ∫ om, (Lf om - φ 0) ^ 2 ∂μ
      ≤ ∫ om, 3 * ((Lf om - Sf om) ^ 2 + (Sf om - S0f om) ^ 2 + (S0f om - φ 0) ^ 2) ∂μ :=
        integral_mono hint_L hdom hpt_le
    _ = 3 * (∫ om, (Lf om - Sf om) ^ 2 ∂μ + ∫ om, (Sf om - S0f om) ^ 2 ∂μ +
          ∫ om, (S0f om - φ 0) ^ 2 ∂μ) := hint_eq
    _ ≤ 3 * (4 * C₁_lip ^ 2 * (2 * K₀ + 7) * Real.exp (β * (K₀ + 3)) * ((N : ℝ) ^ 2)⁻¹ *
          (M_Q / √(t / 2)) + C_wp * √(2 * t) + δ / 6) := by
        gcongr; exact h_interp.2
    _ ≤ 3 * C_wp * √(2 * t) + δ := by
        have herr' : 3 * (4 * C₁_lip ^ 2 * (2 * K₀ + 7) * Real.exp (β * (K₀ + 3)) *
            ((N : ℝ) ^ 2)⁻¹ * (M_Q / √(t / 2))) < δ / 2 := by
          simpa only [mul_assoc, mul_comm ((N : ℝ) ^ 2)⁻¹] using herr_lt
        linarith

private lemma narrowWedge_init_trace_interp_L2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {N₀ N : ℕ} (hN₀ : N₀ ≤ N) (hN : 1 ≤ N)
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (hCD : 0 ≤ C_D) (hCE : 0 ≤ C_E)
    {κ₁ C₁m M_Q β : ℝ} (hκ₁ : 0 ≤ κ₁) (hC₁m : 0 ≤ C₁m) (hMQ : 0 ≤ M_Q)
    (hβ_eq : β = 2 * κ₁ + 1)
    (hMomN : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z ((N : ℝ) ^ 2 * s) x om| ^ (2 * 1)) μ ∧
      ∫ om, |Z ((N : ℝ) ^ 2 * s) x om| ^ (2 * 1) ∂μ ≤
        C₁m * ((s + ((N : ℝ) ^ 2)⁻¹) ^ 1)⁻¹ *
          Real.exp (2 * ((1 : ℕ) : ℝ) * κ₁ * |(x : ℝ)| / (N : ℝ)))
    (hEnvN : ∀ s ∈ Ioc (0 : ℝ) T, √s * ((N : ℝ)⁻¹ * ∑' x : ℤ,
      Real.exp (-(2 * κ₁ + 1) * |(x : ℝ)| / (N : ℝ)) *
        ∫ om, Z ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ) ≤ M_Q)
    {φ : ℝ → ℝ} {K₀ C₀ C₁_lip C_φ : ℝ} (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀)
    (hC₁_lip : 0 ≤ C₁_lip) (hCφ : 0 ≤ C_φ)
    (hφ_cont : Continuous φ) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (hbd_φ : ∀ z : ℝ, |φ z| ≤ C₀)
    (hφ_lip : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ C₁_lip * |z₁ - z₂|)
    (hφ_exp : ∀ z : ℝ, |φ z| ≤ C_φ * Real.exp (-β * |z|))
    (hφ''_exp : ∀ z : ℝ, |deriv (deriv φ) z| ≤ C_φ * Real.exp (-β * |z|))
    (hda : ∀ z : ℝ, HasDerivAt φ (deriv φ z) z ∧
      HasDerivAt (deriv φ) (deriv (deriv φ) z) z ∧
      HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) z) z)
    {t δ : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (hδ : 0 < δ)
    (hN_ceil : 2 * T / t ≤ (N : ℝ))
    (hinit_lt : ∫ om, ((N : ℝ)⁻¹ * ∑' x : ℤ, φ ((x : ℝ) / (N : ℝ)) * Z 0 x om - φ 0) ^ 2 ∂μ <
      δ / 6)
    (herr_lt : 3 * (4 * C₁_lip ^ 2 * (2 * K₀ + 7) * Real.exp (β * (K₀ + 3)) *
      (M_Q / √(t / 2)) * ((N : ℝ) ^ 2)⁻¹) < δ / 2) :
    let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
    let C_lap : ℝ := 2 * (α * Real.exp β * C_φ) ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T
    let C_dr : ℝ := 2 * (C_D * C_φ) ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T
    let C_mart : ℝ := 2 * C_cov * C_φ ^ 2 * M_Q
    let C_wp : ℝ := 3 * (C_lap + C_dr + C_mart)
    let M_lim : ℝ := 3 * C_wp * √(2 * t) + δ
    let G : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ := fun f ↦ (lineSpatialPairing (f ⟨t, ht⟩) φ - φ 0) ^ 2
    Integrable (fun om ↦ G (patchedNarrowTimeInterp hT (fun _ ↦ Z) N₀ N om)) μ ∧
    ∫ om, G (patchedNarrowTimeInterp hT (fun _ ↦ Z) N₀ N om) ∂μ ≤ M_lim := by
  intro C_cov C_lap C_dr C_mart C_wp M_lim G
  let aN : ℝ := posStartTime T N
  have haN_pos : 0 < aN := posStartTime_pos hT N
  have haN_lt : aN < T := posStartTime_lt hT N
  have haN_half : aN ≤ t / 2 := posStartTime_le_half hT ht.1 hN_ceil
  have hstep_half : (T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ t / 2 :=
    posTimeStep_le_half hT ht.1 hN_ceil
  have ht_ge_aN : aN ≤ t := haN_half.trans (by linarith [ht.1])
  let M : ℕ := N ^ 3 + 1
  have hM : 1 ≤ M := by omega
  obtain ⟨j, hj, ht_cell⟩ := exists_timeGridPt_mem_Icc haN_lt hM ⟨ht_ge_aN, ht.2⟩
  let h : ℝ := (T - aN) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr haN_lt) (by positivity)
  let θ : ℝ := (t - timeGridPt aN T M j) / h
  have ht_gap : timeGridPt aN T M (j + 1) - timeGridPt aN T M j = h := by
    rw [timeGridPt_sub_timeGridPt]; push_cast; ring
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht_cell.1) hh_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [ht_cell.2, ht_gap])
  let t₁ : ℝ := timeGridPt aN T M j
  let t₂ : ℝ := timeGridPt aN T M (j + 1)
  have ht₁_sub := timeGridPt_mem_Icc haN_lt.le hM (Nat.le_of_lt hj)
  have ht₂_sub := timeGridPt_mem_Icc haN_lt.le hM hj
  have ht₁_Ioc : t₁ ∈ Ioc (0 : ℝ) T := ⟨haN_pos.trans_le ht₁_sub.1, ht₁_sub.2⟩
  have ht₂_Ioc : t₂ ∈ Ioc (0 : ℝ) T := ⟨haN_pos.trans_le ht₂_sub.1, ht₂_sub.2⟩
  have ht₁_ge : t / 2 ≤ t₁ := by dsimp only [t₁]; linarith [ht_cell.2, ht_gap, hstep_half]
  have ht₁_le : t₁ ≤ 2 * t := ht_cell.1.trans (by linarith [ht.1])
  have ht₂_ge : t / 2 ≤ t₂ := (by linarith [ht₁_ge] : t / 2 ≤ t).trans ht_cell.2
  have ht₂_le : t₂ ≤ 2 * t := by dsimp only [t₂]; linarith [ht_cell.1, ht_gap, hstep_half]
  have hbd1 := narrowWedge_init_trace_grid_L2 hα hT hN hU hCD hCE hκ₁ hC₁m hMQ hβ_eq hMomN
    hEnvN hK₀ hC₀ hC₁_lip hCφ hφ_cont hsupp hbd_φ hφ_lip hφ_exp hφ''_exp hda ht hδ hinit_lt
    herr_lt ht₁_Ioc ht₁_ge ht₁_le
  have hbd2 := narrowWedge_init_trace_grid_L2 hα hT hN hU hCD hCE hκ₁ hC₁m hMQ hβ_eq hMomN
    hEnvN hK₀ hC₀ hC₁_lip hCφ hφ_cont hsupp hbd_φ hφ_lip hφ_exp hφ''_exp hda ht hδ hinit_lt
    herr_lt ht₂_Ioc ht₂_ge ht₂_le
  have hZN_eq : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Z' ((N : ℝ) ^ 2 * s) x =ᵐ[μ] Z ((N : ℝ) ^ 2 * s) x := fun s _ x ↦ by
    filter_upwards [ae_iff.mpr hU.good_null] with om hom
    exact hU.Z'_eq _ _ om (by simpa using hom)
  have hae_interp : G ∘ patchedNarrowTimeInterpUpgraded hT Z' N₀ N =ᵐ[μ]
      G ∘ patchedNarrowTimeInterp hT (fun _ ↦ Z) N₀ N := by
    filter_upwards [patchedNarrowTimeInterpUpgraded_ae_eq hT hU (fun _ ↦ Z) rfl N₀] with om hom
    simp only [Function.comp_apply, hom]
  have hG_eq_conv : ∀ om, G (patchedNarrowTimeInterpUpgraded hT Z' N₀ N om) =
      ((1 - θ) * (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)) φ -
          φ 0) +
        θ * (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)) φ -
          φ 0)) ^ 2 := fun om ↦ by
    dsimp only [G]
    have hval : patchedNarrowTimeInterpUpgraded hT Z' N₀ N om ⟨t, ht⟩ =
        (1 - θ) • spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om) +
        θ • spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om) := by
      rw [patchedNarrowTimeInterpUpgraded_def, ite_eq_left hN₀,
        piecewiseTimeInterpPos_apply_of_le haN_pos haN_lt _ _ ht_ge_aN,
        piecewiseTimeInterp_eq_of_mem_Icc haN_lt hM _ hj ht_cell]
    rw [hval, ContinuousMap.coe_add]
    have hadd := lineSpatialPairing_add_of_compact
      ((1 - θ) • spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)).continuous
      (θ • spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)).continuous
      hφ_cont hK₀ hsupp
    have hsm1 := lineSpatialPairing_smul_of_compact (c := 1 - θ)
      (f := spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)) (φ := φ)
    have hsm2 := lineSpatialPairing_smul_of_compact (c := θ)
      (f := spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)) (φ := φ)
    rw [hadd]
    change (lineSpatialPairing ((1 - θ) • ⇑(spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om))) φ +
      lineSpatialPairing (θ • ⇑(spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om))) φ -
        φ 0) ^ 2 = _
    rw [hsm1, hsm2]
    congr 1; ring
  have hG_pt_le : ∀ om, G (patchedNarrowTimeInterpUpgraded hT Z' N₀ N om) ≤
      (1 - θ) * (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)) φ -
          φ 0) ^ 2 +
        θ * (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)) φ -
          φ 0) ^ 2 := fun om ↦ by
    rw [hG_eq_conv om]
    have hdiff :
        (1 - θ) * (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)) φ -
            φ 0) ^ 2 +
          θ * (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)) φ -
            φ 0) ^ 2 -
          ((1 - θ) * (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)) φ -
              φ 0) +
            θ * (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)) φ -
              φ 0)) ^ 2 =
          θ * (1 - θ) * (lineSpatialPairing
            (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)) φ -
            lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)) φ) ^ 2 := by
      ring
    linarith [mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1))
      (sq_nonneg (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)) φ -
        lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)) φ))]
  have hdom_G : Integrable (fun om ↦
      (1 - θ) * (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)) φ -
          φ 0) ^ 2 +
        θ * (lineSpatialPairing (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)) φ -
          φ 0) ^ 2) μ :=
    (hbd1.1.const_mul (1 - θ)).add (hbd2.1.const_mul θ)
  have hc_pair : Continuous (fun g : C(ℝ, ℝ) ↦ lineSpatialPairing g φ) :=
    continuous_lineSpatialPairing_of_compact hφ_cont hK₀ hC₀ hsupp hbd_φ
  have hGc : Continuous G :=
    ((hc_pair.comp (continuous_eval_const (⟨t, ht⟩ : Ioc (0 : ℝ) T))).sub
      continuous_const).pow 2
  have hG_int_up : Integrable (fun om ↦
      G (patchedNarrowTimeInterpUpgraded hT Z' N₀ N om)) μ :=
    hdom_G.mono' (hGc.measurable.comp
      (measurable_patchedNarrowTimeInterp_upgraded hT hU N₀)).aestronglyMeasurable
      (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (by dsimp only [G]; exact sq_nonneg _)]
        exact hG_pt_le om)
  have hG_int_orig : Integrable (fun om ↦ G (patchedNarrowTimeInterp hT (fun _ ↦ Z) N₀ N om)) μ :=
    hG_int_up.congr hae_interp
  refine ⟨hG_int_orig, ?_⟩
  have h_int_eq : ∫ om, G (patchedNarrowTimeInterp hT (fun _ ↦ Z) N₀ N om) ∂μ =
      ∫ om, G (patchedNarrowTimeInterpUpgraded hT Z' N₀ N om) ∂μ :=
    integral_congr_ae hae_interp.symm
  rw [h_int_eq]
  calc ∫ om, G (patchedNarrowTimeInterpUpgraded hT Z' N₀ N om) ∂μ
      ≤ ∫ om, ((1 - θ) * (lineSpatialPairing
            (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)) φ - φ 0) ^ 2 +
          θ * (lineSpatialPairing
            (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)) φ - φ 0) ^ 2) ∂μ :=
        integral_mono hG_int_up hdom_G hG_pt_le
    _ = (1 - θ) * ∫ om, (lineSpatialPairing
            (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₁) · om)) φ - φ 0) ^ 2 ∂μ +
          θ * ∫ om, (lineSpatialPairing
            (spatialLinearInterp N (Z' ((N : ℝ) ^ 2 * t₂) · om)) φ - φ 0) ^ 2 ∂μ := by
        rw [integral_add (hbd1.1.const_mul _) (hbd2.1.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (1 - θ) * M_lim + θ * M_lim :=
        add_le_add (mul_le_mul_of_nonneg_left hbd1.2 (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left hbd2.2 hθ0)
    _ = M_lim := by ring

/-- Any subsequential weak limit `ν` on $C((0, T], C(\mathbb{R}))$ of the laws of
`patchedNarrowTimeInterp hT Z N₀ N` satisfies the Dirac $\delta_0$ initial-trace condition
`IsNarrowWedgeSheMartingaleSolution.init_trace`. -/
theorem narrowWedge_init_trace_of_tendsto_patchedNarrowTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) =
      (P N).map (patchedNarrowTimeInterp hT Z N₀ N))
    {ν : ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} {subseq : ℕ → ℕ}
    (hsub : StrictMono subseq) (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν)) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ if ht : t ∈ Ioc (0 : ℝ) T then
          ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
            (lineSpatialPairing (f ⟨t, ht⟩) φ - φ 0) ^ 2
            ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) else 0)
        (𝓝[>] 0) (𝓝 0) := by
  intro φ hφ hsupp
  obtain ⟨κ₁, hκ₁, C₁m, hC₁m, hMom1⟩ := hMom 1 le_rfl
  obtain ⟨M_Q, hMQ, hEnv⟩ := narrowWedge_L2_envelope_of_mom hα hT hSemi hκ₁ hC₁m hMom1 hInit
  let β : ℝ := 2 * κ₁ + 1
  have hβ : 0 < β := by dsimp only [β]; linarith
  obtain ⟨K₀, C₀, C₁_lip, _, _, hK₀, hC₀, hC₁_lip, _, _, hout, hda, hbd, hφ_lip, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  obtain ⟨C_φ, hCφ, hφ_exp, hφ''_exp⟩ :=
    exists_exp_bounds_of_contDiff_hasCompactSupport hφ hsupp hβ.le
  obtain ⟨C_D, _, C_E, R, hCD, _, hCE, hUp_ev⟩ :=
    eventually_exists_upgraded_microscopicHeat hT hSemi
  let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
  let C_lap : ℝ := 2 * (α * Real.exp β * C_φ) ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T
  let C_dr : ℝ := 2 * (C_D * C_φ) ^ 2 * (2 * (1 + β⁻¹)) * M_Q * T
  let C_mart : ℝ := 2 * C_cov * C_φ ^ 2 * M_Q
  let C_wp : ℝ := 3 * (C_lap + C_dr + C_mart)
  have hZ0_am : ∀ᶠ N in atTop, ∀ x : ℤ, AEMeasurable (Z N 0 x) (P N) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN x
    simpa only [mul_zero] using hZ_am N hN 0 ⟨le_rfl, hT.le⟩ x
  have hInit_L2 := tendsto_microscopic_narrowWedge_init_L2 hInit hZ0_am hφ hsupp
  have h_pt_bound : ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T),
      ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), (lineSpatialPairing (f ⟨t, ht⟩) φ - φ 0) ^ 2
        ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ≤ 3 * C_wp * √(2 * t) := by
    intro t ht
    let G : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ := fun f ↦
      (lineSpatialPairing (f ⟨t, ht⟩) φ - φ 0) ^ 2
    have hc_pair : Continuous (fun g : C(ℝ, ℝ) ↦ lineSpatialPairing g φ) :=
      continuous_lineSpatialPairing_of_compact hφ.continuous hK₀ hC₀ (fun z hz ↦ (hout z hz).1)
        fun z ↦ (hbd z).1
    have hGc : Continuous G :=
      ((hc_pair.comp (continuous_eval_const (⟨t, ht⟩ : Ioc (0 : ℝ) T))).sub
        continuous_const).pow 2
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let err_coeff : ℝ := 4 * C₁_lip ^ 2 * (2 * K₀ + 7) * Real.exp (β * (K₀ + 3)) *
      (M_Q / √(t / 2))
    have h_err_tend : Tendsto (fun N : ℕ ↦ 3 * (err_coeff * ((N : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop)
      simpa only [mul_zero] using (h0.const_mul err_coeff).const_mul 3
    have hev_err := h_err_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 2))
    have hev_init := hInit_L2.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 6))
    let N_thr : ℕ := max N₀ (max 1 (Nat.ceil (2 * T / t)))
    have h_ev := (eventually_ge_atTop N_thr).and (hev_err.and (hev_init.and
      (hMom1.and (hEnv.and hUp_ev))))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_ev
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsub.tendsto_atTop.eventually_ge_atTop N₁)
    have hlim_shift : Tendsto (fun k ↦ μN (subseq (k + k₀))) atTop (𝓝 ν) :=
      hlim.comp (tendsto_add_atTop_nat k₀)
    let M_lim : ℝ := 3 * C_wp * √(2 * t) + δ
    have hM_nn : 0 ≤ M_lim := by positivity
    have hG_int_bd : ∀ k : ℕ,
        Integrable G (μN (subseq (k + k₀)) : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ∧
        ∫ f, G f ∂(μN (subseq (k + k₀)) : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ≤ M_lim :=
      fun k ↦ by
        let N : ℕ := subseq (k + k₀)
        obtain ⟨hN_thr, herr_lt, hinit_lt, hMomN, ⟨⟨hN1, _⟩, hEnvN⟩,
          ⟨_, Good, Z', D', E', hU⟩⟩ := hN₁ N (hk₀ _ (Nat.le_add_left k₀ k))
        have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN_thr
        have hN_ceil : 2 * T / t ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
          exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN_thr))
        have hinit_lt' : ∫ om, ((N : ℝ)⁻¹ * ∑' x : ℤ,
            φ ((x : ℝ) / (N : ℝ)) * Z N 0 x om - φ 0) ^ 2 ∂P N < δ / 6 := by
          simpa only [show ¬ N = 0 by omega, ite_false] using hinit_lt
        have herr_lt' : 3 * (4 * C₁_lip ^ 2 * (2 * K₀ + 7) * Real.exp (β * (K₀ + 3)) *
            (M_Q / √(t / 2)) * ((N : ℝ) ^ 2)⁻¹) < δ / 2 := herr_lt
        have h_am_N : AEMeasurable (patchedNarrowTimeInterp hT Z N₀ N) (P N) :=
          aemeasurable_patchedNarrowTimeInterp hT hZ_am N
        have h_res := narrowWedge_init_trace_interp_L2 hα hT hN₀ hN1 hU hCD hCE
          hκ₁ hC₁m hMQ rfl hMomN hEnvN hK₀ hC₀ hC₁_lip hCφ
          hφ.continuous (fun z hz ↦ (hout z hz).1) (fun z ↦ (hbd z).1) hφ_lip hφ_exp hφ''_exp
          hda ht hδ hN_ceil hinit_lt' herr_lt'
        have h_eq_fn : (fun om ↦ G (patchedNarrowTimeInterp hT Z N₀ N om)) =
            fun om ↦ G (patchedNarrowTimeInterp hT (fun _ ↦ Z N) N₀ N om) := by
          ext om
          rw [patchedNarrowTimeInterp_of_le hT Z hN₀ om,
            patchedNarrowTimeInterp_of_le hT (fun _ ↦ Z N) hN₀ om]
        rw [hμN_eq, integrable_map_measure hGc.aestronglyMeasurable h_am_N,
          integral_map h_am_N hGc.aestronglyMeasurable, h_eq_fn]
        exact h_res
    have hliminf := integral_le_liminf_of_tendsto_nonneg hlim_shift hGc (fun _ ↦ sq_nonneg _) hM_nn
      (fun k ↦ (hG_int_bd k).1) (fun k ↦ (hG_int_bd k).2)
    exact hliminf.2
  have h_env_tend : Tendsto (fun t : ℝ ↦ 3 * C_wp * √(2 * t)) (𝓝[>] 0) (𝓝 0) := by
    have h2t : Tendsto (fun t : ℝ ↦ √(2 * t)) (𝓝[>] 0) (𝓝 (√(2 * 0))) :=
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousWithinAt
    rw [mul_zero, Real.sqrt_zero] at h2t
    simpa only [mul_zero] using h2t.const_mul (3 * C_wp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_env_tend ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    by_cases hmem : t ∈ Ioc (0 : ℝ) T
    · simp only [dite_eq_left hmem]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    · simp only [dite_eq_right hmem, le_rfl]
  · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have hmem : t ∈ Ioc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    simp only [dite_eq_left hmem]
    exact h_pt_bound t hmem

/-- Fatou-transferred uniform weighted $L^2$ moment bound on $\nu$ at every
$(r, x) \in (0, T] \times \mathbb{R}$, with explicit $r^{-1} e^{2\kappa |x|}$ dependence. -/
theorem narrowWedge_nu_weighted_L2_bound {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)}
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {N₀ : ℕ}
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hZ_am : ∀ N, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) =
      Measure.map (patchedNarrowTimeInterp hT Z N₀ N) (P N))
    {ν : ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    {subseq : ℕ → ℕ} (hsub : StrictMono subseq) (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν)) :
    ∃ (κ M : ℝ), 0 ≤ κ ∧ 0 ≤ M ∧ ∀ (r : Ioc (0 : ℝ) T) (x : ℝ),
      Integrable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f r x ^ 2)
        (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ∧
      ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), f r x ^ 2 ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ≤
        M * r.1⁻¹ * Real.exp (2 * κ * |x|) := by
  obtain ⟨κ, hκ, C₀, hC₀, hMom1⟩ := hMom 1 le_rfl
  let M : ℝ := 4 * C₀ * Real.exp (2 * κ)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨κ, M, hκ, hM, fun r x ↦ ?_⟩
  let G : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ := fun f ↦ f r x ^ 2
  have hGc : Continuous G :=
    ((continuous_eval_const x).comp (continuous_eval_const r)).pow 2
  let ε : ℝ := r.1 / 2
  have hε : 0 < ε := half_pos r.2.1
  let N_thr : ℕ := max N₀ (max 1 (Nat.ceil (2 * T / ε)))
  let B : ℝ := M * r.1⁻¹ * Real.exp (2 * κ * |x|)
  have hr_pos : 0 < r.1 := r.2.1
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg hM (inv_nonneg.mpr hr_pos.le)) (Real.exp_pos _).le
  have hev_N : ∀ᶠ N : ℕ in atTop,
      Integrable (fun om ↦ G (patchedNarrowTimeInterp hT Z N₀ N om)) (P N) ∧
      ∫ om, G (patchedNarrowTimeInterp hT Z N₀ N om) ∂P N ≤ B := by
    filter_upwards [hMom1, eventually_ge_atTop N_thr] with N hMN hN
    have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
    have hN1 : 1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN_ceil : 2 * T / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let aN : ℝ := posStartTime T N
    have haN_pos : 0 < aN := posStartTime_pos hT N
    have haN_lt : aN < T := posStartTime_lt hT N
    have haN_half : aN ≤ ε / 2 := posStartTime_le_half hT hε hN_ceil
    have hstep_half : (T - aN) / ((N ^ 3 + 1 : ℕ) : ℝ) ≤ ε / 2 :=
      posTimeStep_le_half hT hε hN_ceil
    have ht_ge_aN : aN ≤ r.1 := haN_half.trans (by dsimp only [ε]; linarith [r.2.1])
    let Mg : ℕ := N ^ 3 + 1
    have hMg : 1 ≤ Mg := by omega
    obtain ⟨j, hj, hr_cell⟩ := exists_timeGridPt_mem_Icc haN_lt hMg ⟨ht_ge_aN, r.2.2⟩
    let hstep : ℝ := (T - aN) / (Mg : ℝ)
    have hh_pos : 0 < hstep := div_pos (sub_pos.mpr haN_lt) (by positivity)
    let θ : ℝ := (r.1 - timeGridPt aN T Mg j) / hstep
    have ht_gap : timeGridPt aN T Mg (j + 1) - timeGridPt aN T Mg j = hstep := by
      rw [timeGridPt_sub_timeGridPt]; push_cast; ring
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hr_cell.1) hh_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [hr_cell.2, ht_gap])
    have heq : (fun om ↦ patchedNarrowTimeInterp hT Z N₀ N om r x) =
        fun om ↦ (1 - θ) * spatialLinearInterp N
            (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg j) · om) x +
          θ * spatialLinearInterp N
            (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg (j + 1)) · om) x := by
      ext om
      rw [patchedNarrowTimeInterp_of_le hT Z hN₀ om]
      change (piecewiseTimeInterpPos haN_pos haN_lt Mg
        (fun k ↦ spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg k.1) · om)) r) x = _
      rw [piecewiseTimeInterpPos_apply_of_le haN_pos haN_lt Mg _ ht_ge_aN]
      exact piecewiseTimeInterp_apply_of_mem_Icc haN_lt hMg _ hj hr_cell x
    let Ck : ℝ := 4 * C₀ * r.1⁻¹
    have hCk : 0 ≤ Ck := by
      dsimp only [Ck]; exact mul_nonneg (by linarith) (inv_nonneg.mpr hr_pos.le)
    have hm_grid : ∀ k : ℕ, k ≤ Mg → ε / 2 ≤ timeGridPt aN T Mg k →
        AEMeasurable (fun om ↦
          spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg k) · om) x) (P N) ∧
        Integrable (fun om ↦
          |spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg k) · om) x| ^ 2) (P N) ∧
        ∫ om, |spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg k) · om) x| ^ 2 ∂P N ≤
          B := fun k hk hk_ge ↦ by
      have hk_sub := timeGridPt_mem_Icc haN_lt.le hMg hk
      have hk_mem : timeGridPt aN T Mg k ∈ Icc (0 : ℝ) T :=
        ⟨haN_pos.le.trans hk_sub.1, hk_sub.2⟩
      have hres := abs_spatialLinearInterp_pow_integral_le hN1 (by norm_num : 1 ≤ 2)
        (fun z ↦ hZ_am N hN₀ _ hk_mem z) hCk (by linarith : (0 : ℝ) ≤ 2 * κ) (fun z ↦ ?_) x
      · refine ⟨hres.1, hres.2.1, hres.2.2.trans_eq ?_⟩
        dsimp only [Ck, B, M]
        rw [show 2 * κ * (|x| + 1) = 2 * κ + 2 * κ * |x| by ring, Real.exp_add]
        ring
      have hbd := hMN (timeGridPt aN T Mg k) hk_mem z
      refine ⟨by simpa only [mul_one, Real.norm_eq_abs] using hbd.1, ?_⟩
      have hpos1 : 0 < timeGridPt aN T Mg k + ((N : ℝ) ^ 2)⁻¹ :=
        add_pos_of_nonneg_of_pos hk_mem.1 (inv_pos.mpr (sq_pos_of_pos hN_pos))
      have hinv_le : (timeGridPt aN T Mg k + ((N : ℝ) ^ 2)⁻¹)⁻¹ ≤ 4 * r.1⁻¹ := by
        have hpos2 : 0 < r.1 / 4 := by linarith [r.2.1]
        have hle2 : r.1 / 4 ≤ timeGridPt aN T Mg k + ((N : ℝ) ^ 2)⁻¹ := by
          dsimp only [ε] at hk_ge
          linarith [inv_pos.mpr (sq_pos_of_pos hN_pos)]
        calc (timeGridPt aN T Mg k + ((N : ℝ) ^ 2)⁻¹)⁻¹
            ≤ (r.1 / 4)⁻¹ := inv_anti₀ hpos2 hle2
          _ = 4 * r.1⁻¹ := by field_simp [r.2.1.ne']
      calc ∫ om, |Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg k) z om| ^ 2 ∂P N
          = ∫ om, |Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg k) z om| ^ (2 * 1) ∂P N := by simp
        _ ≤ C₀ * ((timeGridPt aN T Mg k + ((N : ℝ) ^ 2)⁻¹) ^ 1)⁻¹ *
              Real.exp (2 * ((1 : ℕ) : ℝ) * κ * |(z : ℝ)| / (N : ℝ)) := hbd.2
        _ ≤ C₀ * (4 * r.1⁻¹) * Real.exp (2 * κ * |(z : ℝ)| / (N : ℝ)) := by
              rw [pow_one, Nat.cast_one, mul_one]; gcongr
        _ = Ck * Real.exp (2 * κ * |(z : ℝ)| / (N : ℝ)) := by dsimp only [Ck]; ring
    have hj_ge : ε / 2 ≤ timeGridPt aN T Mg j := by
      dsimp only [ε] at *; linarith [hr_cell.2, ht_gap, hstep_half]
    have hjp1_ge : ε / 2 ≤ timeGridPt aN T Mg (j + 1) := by linarith [hj_ge, hr_cell.1, hr_cell.2]
    have h0 := hm_grid j (by omega) hj_ge
    have h1 := hm_grid (j + 1) (by omega) hjp1_ge
    have hm_eval : AEMeasurable (fun om ↦ patchedNarrowTimeInterp hT Z N₀ N om r x) (P N) := by
      rw [heq]; exact (h0.1.const_mul _).add (h1.1.const_mul _)
    have hpt : ∀ om : Ω N, G (patchedNarrowTimeInterp hT Z N₀ N om) ≤
        (1 - θ) * |spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg j) · om) x| ^ 2 +
          θ * |spatialLinearInterp N
            (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg (j + 1)) · om) x| ^ 2 := fun om ↦ by
      dsimp only [G]
      rw [← sq_abs, congr_fun heq om]
      exact abs_convex_pow_le (by omega) hθ0 hθ1 _ _
    have hmaj : Integrable (fun om ↦
        (1 - θ) * |spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg j) · om) x| ^ 2 +
          θ * |spatialLinearInterp N
            (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg (j + 1)) · om) x| ^ 2) (P N) :=
      (h0.2.1.const_mul _).add (h1.2.1.const_mul _)
    have hint : Integrable (fun om ↦ G (patchedNarrowTimeInterp hT Z N₀ N om)) (P N) :=
      hmaj.mono' ((hm_eval.pow_const 2).aestronglyMeasurable)
        (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
    refine ⟨hint, ?_⟩
    calc ∫ om, G (patchedNarrowTimeInterp hT Z N₀ N om) ∂P N
        ≤ ∫ om, ((1 - θ) * |spatialLinearInterp N
              (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg j) · om) x| ^ 2 +
            θ * |spatialLinearInterp N
              (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg (j + 1)) · om) x| ^ 2) ∂P N :=
          integral_mono hint hmaj hpt
      _ = (1 - θ) * ∫ om, |spatialLinearInterp N
              (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg j) · om) x| ^ 2 ∂P N +
            θ * ∫ om, |spatialLinearInterp N
              (Z N ((N : ℝ) ^ 2 * timeGridPt aN T Mg (j + 1)) · om) x| ^ 2 ∂P N := by
          rw [integral_add (h0.2.1.const_mul _) (h1.2.1.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (1 - θ) * B + θ * B :=
          add_le_add (mul_le_mul_of_nonneg_left h0.2.2 (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left h1.2.2 hθ0)
      _ = B := by ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_N
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsub.tendsto_atTop.eventually_ge_atTop N₁)
  have hlim_shift : Tendsto (fun k ↦ μN (subseq (k + k₀))) atTop (𝓝 ν) :=
    hlim.comp (tendsto_add_atTop_nat k₀)
  have h_mu_bd : ∀ k : ℕ,
      Integrable G (μN (subseq (k + k₀)) : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ∧
      ∫ f, G f ∂(μN (subseq (k + k₀)) : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ≤ B := fun k ↦ by
    have hk := hN₁ (subseq (k + k₀)) (hk₀ _ (Nat.le_add_left k₀ k))
    have h_am := aemeasurable_patchedNarrowTimeInterp hT hZ_am (subseq (k + k₀))
    rw [hμN_eq, integrable_map_measure hGc.aestronglyMeasurable h_am,
      integral_map h_am hGc.aestronglyMeasurable]
    exact hk
  exact integral_le_liminf_of_tendsto_nonneg hlim_shift hGc (fun _ ↦ sq_nonneg _) hB
    (fun k ↦ (h_mu_bd k).1) (fun k ↦ (h_mu_bd k).2)

end NarrowWedgeInitTrace

/-- `microscopicCovDensity` is even in the lattice field $Z$. -/
@[simp] lemma microscopicCovDensity_neg_field {Ω : Type*} (lam : ℝ) (N : ℕ)
    (Z : ℝ → ℤ → Ω → ℝ) (E : ℝ → ℤ → ℤ → Ω → ℝ) (u : ℝ) (x y : ℤ) (om : Ω) :
    microscopicCovDensity lam N (-Z) E u x y om = microscopicCovDensity lam N Z E u x y om := by
  simp [microscopicCovDensity_def]

end ProbabilityTheory.MicroscopicLimit

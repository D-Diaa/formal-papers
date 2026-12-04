module

public import PaperLib.Probability.RandomMatrixUniversality.DysonOscillation

/-!
# Two-Scale Dyson Flow Transfer and Short-Range Gap Comparison

This module bridges the multi-scale parabolic oscillation decay theorem
`prob_dysonProp_oscillation_decay_compl_le` to fixed-initial bulk gap expectations of
`matrixOUMix t_flow (diagReal d) g`:

1. `exists_min_gap_of_ae_strictMono`: extracts a uniform initial minimum gap `δ₀ > 0`
   outside arbitrary small probability from `∀ᵐ ω, StrictMono (d ω)`.
2. `exists_macro_step_params`: selects a macro-step count `J` and operator-norm cap
   `R_G = J^(1/40)` satisfying all step-size, noise-cap, and remainder inequalities.
3. `dyson_short_range_gap_comparison`: combines `map_dysonChain_marginal_eq_matrixOUMix`,
   `alpha_linearization_dysonChain`, `two_scale_block_averaging`,
   `map_dysonChain_block_snapshots`, Weyl contraction `abs_dysonChain_sub_le`, and
   `prob_dysonProp_oscillation_decay_compl_le` to compare short-range initial data `d₀, d₁`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace ProbabilityTheory

section DysonGapTransfer

/-- `dysonProp B h 0 J` depends only on the rates `B j` for `j < J`. -/
private lemma dysonProp_congr_zero {N : ℕ} {B₁ B₂ : ℕ → Fin N → Fin N → ℝ} (h : ℝ) :
    ∀ J : ℕ, (∀ j < J, B₁ j = B₂ j) → dysonProp B₁ h 0 J = dysonProp B₂ h 0 J
  | 0, _ => by simp
  | J + 1, hB => by
    rw [dysonProp_succ_right B₁ h (Nat.zero_le J), dysonProp_succ_right B₂ h (Nat.zero_le J),
      hB J (Nat.lt_succ_self J),
      dysonProp_congr_zero h J (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj))]

/-- `Measure.real` of a finite union of two arbitrary sets (no measurability needed). -/
private lemma measureReal_union_le' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s t : Set α) :
    μ.real (s ∪ t) ≤ μ.real s + μ.real t :=
  measureReal_union_le s t

/-- For any a.s. strictly increasing measurable vector `d : Ω → Fin N → ℝ`, there exists
a positive minimum gap `δ₀ > 0` holding outside probability at most `η`. -/
theorem exists_min_gap_of_ae_strictMono {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} {d : Ω → Fin N → ℝ}
    (hd_meas : ∀ a : Fin N, Measurable fun ω ↦ d ω a)
    (hd_sm : ∀ᵐ ω ∂μ, StrictMono (d ω)) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > (0 : ℝ),
      μ.real {ω | ¬ ∀ a b : Fin N, a < b → δ₀ ≤ d ω b - d ω a} ≤ η := by
  let A : ℕ → Set Ω := fun n ↦
    {ω | ∃ a b : Fin N, a < b ∧ d ω b - d ω a < 1 / ((n : ℝ) + 1)}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ by
    have heq : A n = ⋃ a : Fin N, ⋃ b : Fin N, ⋃ (_ : a < b),
        {ω : Ω | d ω b - d ω a < 1 / ((n : ℝ) + 1)} := by
      ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨a, b, hab, hlt⟩ ↦ ⟨a, b, hab, hlt⟩, fun ⟨a, b, hab, hlt⟩ ↦ ⟨a, b, hab, hlt⟩⟩
    rw [heq]
    refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
      MeasurableSet.iUnion fun _ ↦ ?_
    exact measurableSet_lt ((hd_meas b).sub (hd_meas a)) measurable_const
  have hA_anti : Antitone A := fun m n hmn ω ⟨a, b, hab, hlt⟩ ↦ by
    refine ⟨a, b, hab, hlt.trans_le ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hInter_sub : (⋂ n : ℕ, A n) ⊆ {ω | ¬ StrictMono (d ω)} := fun ω hω hsm ↦ by
    let S : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
    by_cases hS : S.Nonempty
    · let m₀ : ℝ := S.inf' hS fun p ↦ d ω p.2 - d ω p.1
      have hm₀_pos : 0 < m₀ := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact sub_pos.mpr (hsm (Finset.mem_filter.mp hp).2)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm₀_pos
      rcases Set.mem_iInter.mp hω n with ⟨a, b, hab, hlt⟩
      have hmem : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      have hge : m₀ ≤ d ω b - d ω a := Finset.inf'_le (fun p ↦ d ω p.2 - d ω p.1) hmem
      linarith only [hn, hlt, hge]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      rcases Set.mem_iInter.mp hω 0 with ⟨a, b, hab, _⟩
      have hmem : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      rw [hS] at hmem; exact Finset.notMem_empty _ hmem
  have hInter_zero : μ (⋂ n : ℕ, A n) = 0 :=
    measure_mono_null hInter_sub (ae_iff.mp hd_sm)
  have htend_enn : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
    rw [← hInter_zero]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top μ (A 0)⟩
  have htend_real : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn
    simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real] using h1
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp htend_real) η hη
  have hle : μ.real (A n) ≤ η := by
    have h1 := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
    exact h1.le
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  have heq : {ω | ¬ ∀ a b : Fin N, a < b → 1 / ((n : ℝ) + 1) ≤ d ω b - d ω a} = A n := by
    ext ω; simp only [A, Set.mem_ofPred_eq]; push Not; rfl
  rw [heq]; exact hle

/-- Elementary selection of macro-step count `J ≥ max 1 J_min` and operator-norm cap
`R_G = J ^ (1 / 40)` satisfying all step-size, noise-cap, remainder, and tail bounds. -/
theorem exists_macro_step_params {N : ℕ} (hN : 1 ≤ N)
    {h_tot r_gap C_h ε_J : ℝ} (hht0 : 0 < h_tot) (hht1 : h_tot ≤ 1 / 2)
    (hr_gap : 0 < r_gap) (hCh : 0 < C_h) (hε : 0 < ε_J) (J_min : ℕ) :
    ∃ J : ℕ, max 1 J_min ≤ J ∧
      let h : ℝ := h_tot / (J : ℝ)
      let δ : ℝ := 1 - Real.exp (-h)
      let R_G : ℝ := (J : ℝ) ^ ((1 : ℝ) / 40)
      h ≤ 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ (J : ℝ) * δ ≤ h_tot ∧
      Real.sqrt δ * R_G ≤ Real.sqrt (1 - δ) * r_gap / 8 ∧
      C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6 ≤ ε_J ∧
      (J : ℝ) * (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) * R_G ^ 2) / 4) ≤ ε_J := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let B₁ : ℝ := (16 * Real.sqrt h_tot / r_gap) ^ ((40 : ℝ) / 19)
  let B₂ : ℝ :=
    (512 * C_h * Real.sqrt h_tot * (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6 / ε_J) ^ ((40 : ℝ) / 11)
  let B₃ : ℝ := (Real.sqrt 2) ^ (N ^ 2) * (Nat.factorial 40 : ℝ) / (((N : ℝ) / 4) ^ 40 * ε_J)
  obtain ⟨J_big, hJ_big⟩ := exists_nat_ge (max B₁ (max B₂ B₃))
  let J : ℕ := max (max 1 J_min) J_big
  have hJ_ge_min : max 1 J_min ≤ J := le_max_left _ _
  have hJ1 : 1 ≤ J := le_trans (le_max_left 1 J_min) hJ_ge_min
  have hJ_ge1 : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ1
  have hJ_pos : (0 : ℝ) < J := by linarith only [hJ_ge1]
  have hJ_ge_B1 : B₁ ≤ (J : ℝ) :=
    (le_max_left _ _).trans (hJ_big.trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hJ_ge_B2 : B₂ ≤ (J : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      (hJ_big.trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hJ_ge_B3 : B₃ ≤ (J : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans
      (hJ_big.trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨J, hJ_ge_min, ?_⟩
  intro h δ R_G
  have hh_pos : 0 < h := div_pos hht0 hJ_pos
  have hh_le_ht : h ≤ h_tot := div_le_self hht0.le hJ_ge1
  have hh_half : h ≤ 1 / 2 := hh_le_ht.trans hht1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; linarith only [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh_pos)]
  have hδ_le_h : δ ≤ h := by
    dsimp only [δ]; linarith only [Real.add_one_le_exp (-h)]
  have hδ_half : δ ≤ 1 / 2 := hδ_le_h.trans hh_half
  have hJδ_le : (J : ℝ) * δ ≤ h_tot := by
    calc (J : ℝ) * δ ≤ (J : ℝ) * h := mul_le_mul_of_nonneg_left hδ_le_h hJ_pos.le
      _ = h_tot := mul_div_cancel₀ h_tot hJ_pos.ne'
  have hRG_ge1 : 1 ≤ R_G := Real.one_le_rpow hJ_ge1 (by norm_num)
  have hRG_pos : 0 < R_G := by linarith only [hRG_ge1]
  have hsh_eq : Real.sqrt h = Real.sqrt h_tot * (J : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [h]
    rw [Real.sqrt_div hht0.le, div_eq_mul_inv, Real.sqrt_eq_rpow (J : ℝ), ← Real.rpow_neg hJ_pos.le]
  have hcond_small : Real.sqrt δ * R_G ≤ Real.sqrt (1 - δ) * r_gap / 8 := by
    have hsqrt_1m : (1 / 2 : ℝ) ≤ Real.sqrt (1 - δ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith only [hδ_half])
    have hpow19 : 16 * Real.sqrt h_tot / r_gap ≤ (J : ℝ) ^ ((19 : ℝ) / 40) := by
      have h1 := Real.rpow_le_rpow (by dsimp only [B₁]; positivity) hJ_ge_B1
        (show (0 : ℝ) ≤ 19 / 40 by norm_num)
      dsimp only [B₁] at h1
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    have hJ19_pos : 0 < (J : ℝ) ^ ((19 : ℝ) / 40) := Real.rpow_pos_of_pos hJ_pos _
    calc Real.sqrt δ * R_G ≤ Real.sqrt h * R_G :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hδ_le_h) hRG_pos.le
      _ = Real.sqrt h_tot * ((J : ℝ) ^ (-(1 / 2 : ℝ)) * (J : ℝ) ^ ((1 : ℝ) / 40)) := by
          rw [hsh_eq]; dsimp only [R_G]; ring
      _ = Real.sqrt h_tot / (J : ℝ) ^ ((19 : ℝ) / 40) := by
          rw [← Real.rpow_add hJ_pos, show -(1 / 2 : ℝ) + 1 / 40 = -((19 : ℝ) / 40) by norm_num,
            Real.rpow_neg hJ_pos.le, ← div_eq_mul_inv]
      _ ≤ r_gap / 16 := by
          rw [div_le_div_iff₀ hJ19_pos (by norm_num)]
          have h2 := (div_le_iff₀ hr_gap).mp hpow19
          linarith only [h2]
      _ ≤ Real.sqrt (1 - δ) * r_gap / 8 := by
          nlinarith only [hsqrt_1m, hr_gap]
  have hcond_err :
      C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6 ≤ ε_J := by
    have h1RG9 : (1 + R_G) ^ 9 ≤ 512 * (J : ℝ) ^ ((9 : ℝ) / 40) := by
      calc (1 + R_G) ^ 9 ≤ (2 * R_G) ^ 9 := pow_le_pow_left₀ (by positivity) (by linarith) 9
        _ = 512 * R_G ^ 9 := by rw [mul_pow]; norm_num
        _ = 512 * (J : ℝ) ^ ((9 : ℝ) / 40) := by
            dsimp only [R_G]
            rw [← Real.rpow_natCast ((J : ℝ) ^ ((1 : ℝ) / 40)) 9,
              ← Real.rpow_mul hJ_pos.le]; norm_num
    have hpow11 :
        512 * C_h * Real.sqrt h_tot * (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6 / ε_J ≤
          (J : ℝ) ^ ((11 : ℝ) / 40) := by
      have h1 := Real.rpow_le_rpow (by dsimp only [B₂]; positivity) hJ_ge_B2
        (show (0 : ℝ) ≤ 11 / 40 by norm_num)
      dsimp only [B₂] at h1
      rw [← Real.rpow_mul (by positivity),
        show ((40 : ℝ) / 11) * ((11 : ℝ) / 40) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hJ11_pos : 0 < (J : ℝ) ^ ((11 : ℝ) / 40) := Real.rpow_pos_of_pos hJ_pos _
    have hprod : Real.sqrt h * (1 + R_G) ^ 9 ≤
        512 * Real.sqrt h_tot / (J : ℝ) ^ ((11 : ℝ) / 40) := by
      calc Real.sqrt h * (1 + R_G) ^ 9
          ≤ (Real.sqrt h_tot * (J : ℝ) ^ (-(1 / 2 : ℝ))) * (512 * (J : ℝ) ^ ((9 : ℝ) / 40)) := by
            rw [hsh_eq]; exact mul_le_mul_of_nonneg_left h1RG9 (by positivity)
        _ = 512 * Real.sqrt h_tot * ((J : ℝ) ^ (-(1 / 2 : ℝ)) * (J : ℝ) ^ ((9 : ℝ) / 40)) := by
            ring
        _ = 512 * Real.sqrt h_tot / (J : ℝ) ^ ((11 : ℝ) / 40) := by
            rw [← Real.rpow_add hJ_pos,
              show -(1 / 2 : ℝ) + 9 / 40 = -((11 : ℝ) / 40) by norm_num,
              Real.rpow_neg hJ_pos.le, ← div_eq_mul_inv]
    calc C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6
        = C_h * (Real.sqrt h * (1 + R_G) ^ 9) * (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6 := by ring
      _ ≤ C_h * (512 * Real.sqrt h_tot / (J : ℝ) ^ ((11 : ℝ) / 40)) *
            (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hCh.le) (by positivity))
            (by positivity)
      _ = (512 * C_h * Real.sqrt h_tot * (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6) /
            (J : ℝ) ^ ((11 : ℝ) / 40) := by ring
      _ ≤ ε_J := by
          rw [div_le_iff₀ hJ11_pos]
          have h2 := (div_le_iff₀ hε).mp hpow11
          linarith only [h2]
  have hcond_op :
      (J : ℝ) * (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) * R_G ^ 2) / 4) ≤ ε_J := by
    let x : ℝ := (N : ℝ) * R_G ^ 2 / 4
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hx40_eq : x ^ 40 = ((N : ℝ) / 4) ^ 40 * (J : ℝ) ^ 2 := by
      have hRG2 : R_G ^ 2 = (J : ℝ) ^ ((1 : ℝ) / 20) := by
        dsimp only [R_G]
        rw [← Real.rpow_natCast ((J : ℝ) ^ ((1 : ℝ) / 40)) 2,
          ← Real.rpow_mul hJ_pos.le]; norm_num
      have hJ2 : ((J : ℝ) ^ ((1 : ℝ) / 20)) ^ 40 = (J : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((J : ℝ) ^ ((1 : ℝ) / 20)) 40,
          ← Real.rpow_mul hJ_pos.le]
        norm_num
      dsimp only [x]; rw [hRG2, show (N : ℝ) * (J : ℝ) ^ ((1 : ℝ) / 20) / 4 =
        ((N : ℝ) / 4) * (J : ℝ) ^ ((1 : ℝ) / 20) by ring, mul_pow, hJ2]
    have hexp_le : Real.exp (-x) ≤ (Nat.factorial 40 : ℝ) / x ^ 40 := by
      have h1 := Real.pow_div_factorial_le_exp x hx_pos.le 40
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial 40 : ℝ))).mp h1
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity), one_mul]
      linarith only [h2]
    have hfac_eq : -((N : ℝ) * R_G ^ 2) / 4 = -x := by dsimp only [x]; ring
    rw [hfac_eq]
    calc (J : ℝ) * (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-x)
        ≤ (J : ℝ) * (Real.sqrt 2) ^ (N ^ 2) * ((Nat.factorial 40 : ℝ) / x ^ 40) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((Real.sqrt 2) ^ (N ^ 2) * (Nat.factorial 40 : ℝ) / ((N : ℝ) / 4) ^ 40) / (J : ℝ) := by
          rw [hx40_eq]; field_simp [hJ_pos.ne', hN_pos.ne']
      _ ≤ ε_J := by
          rw [div_le_iff₀ hJ_pos]
          have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((N : ℝ) / 4) ^ 40 * ε_J)).mp hJ_ge_B3
          have h3 : (Real.sqrt 2) ^ (N ^ 2) * (Nat.factorial 40 : ℝ) / ((N : ℝ) / 4) ^ 40 ≤
              ε_J * (J : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith only [h2]
          exact h3
  exact ⟨hh_half, hδ_pos, hδ_half, hJδ_le, hcond_small, hcond_err, hcond_op⟩

/-- Core two-scale `L¹` oscillation bound for a single `α`-fiber `(dα, v)` and coordinate pair
`(i, i_r)`: transfers `dysonTangentProp` on the micro chain `(J * B, δ_micro)` to `dysonProp` on
the macro chain `(J, δ_macro)` via block averaging + `map_dysonChain_block_snapshots`. -/
private lemma dyson_tangent_osc_integral_le {N J B : ℕ} (hJ : 1 ≤ J) (hB : 1 ≤ B)
    {h_tot κ' δ_rig r_gap R_G U_max C_osc c_osc p_ba p_nc p_osc p_traj : ℝ}
    (hht0 : 0 < h_tot) (hU : 0 ≤ U_max) (hCosc : 0 ≤ C_osc)
    (dα v : Fin N → ℝ) (hv : ∀ a : Fin N, |v a| ≤ U_max) (i i_r : Fin N)
    (hba :
      let h : ℝ := h_tot / (J : ℝ)
      let δ_micro : ℝ := 1 - Real.exp (-(h / (B : ℝ)))
      let Good : Set (Fin (J * B) → Fin N × Fin N → ℝ) :=
        {g | ∀ k ≤ J * B, ∀ p q : Fin N, p < q →
          r_gap ≤ dysonChain δ_micro (extendNoise g) dα k q -
            dysonChain δ_micro (extendNoise g) dα k p}
      ∫ g, (if g ∈ Good then
        ∑ a : Fin N, ∑ b : Fin N,
          |dysonTangentProp δ_micro (extendNoise g) dα 0 (J * B) a b -
           dysonProp (fun j ↦ dysonRate (dysonChain δ_micro (extendNoise g) dα (j * B)))
             h 0 J a b|
        else 0) ∂dysonChainMeasure N (J * B) ≤ p_ba)
    (hnc :
      let h : ℝ := h_tot / (J : ℝ)
      let δ_micro : ℝ := 1 - Real.exp (-(h / (B : ℝ)))
      (dysonChainMeasure N (J * B)).real
        {g | ¬ ∀ k ≤ J * B, ∀ p q : Fin N, p < q →
          r_gap ≤ dysonChain δ_micro (extendNoise g) dα k q -
            dysonChain δ_micro (extendNoise g) dα k p} ≤ p_nc)
    (hosc :
      let h : ℝ := h_tot / (J : ℝ)
      let δ_macro : ℝ := 1 - Real.exp (-h)
      ∃ Bad : Set (Fin J → Fin N × Fin N → ℝ),
        (dysonChainMeasure N J).real Bad ≤ p_osc ∧
        ∀ g, g ∉ Bad →
          dysonGoodTraj 0 J (Nat.zero_add J).le δ_macro dα κ' δ_rig r_gap R_G g →
          |(dysonProp (fun j ↦ dysonRate (dysonChain δ_macro (extendNoise g) dα j))
              h 0 J *ᵥ v) i_r -
           (dysonProp (fun j ↦ dysonRate (dysonChain δ_macro (extendNoise g) dα j))
              h 0 J *ᵥ v) i| ≤ C_osc * U_max * (N : ℝ) ^ (-c_osc))
    (htraj :
      let h : ℝ := h_tot / (J : ℝ)
      let δ_macro : ℝ := 1 - Real.exp (-h)
      (dysonChainMeasure N J).real
        {g | ¬ dysonGoodTraj 0 J (Nat.zero_add J).le δ_macro dα κ' δ_rig r_gap R_G g} ≤ p_traj) :
    let h : ℝ := h_tot / (J : ℝ)
    let δ_micro : ℝ := 1 - Real.exp (-(h / (B : ℝ)))
    ∫ g, |(dysonTangentProp δ_micro (extendNoise g) dα 0 (J * B) *ᵥ v) i_r -
          (dysonTangentProp δ_micro (extendNoise g) dα 0 (J * B) *ᵥ v) i|
      ∂dysonChainMeasure N (J * B) ≤
      C_osc * U_max * (N : ℝ) ^ (-c_osc) + 2 * U_max * (p_ba + p_nc + p_osc + p_traj) := by
  intro h δ_micro
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hh_pos : 0 < h := div_pos hht0 hJ_pos
  let δ_macro : ℝ := 1 - Real.exp (-h)
  have hδm0 : 0 ≤ δ_macro := by
    dsimp only [δ_macro]; linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh_pos.le)]
  have hδm1 : δ_macro < 1 := by
    dsimp only [δ_macro]; linarith only [Real.exp_pos (-h)]
  have hδ_rel : 1 - (1 - δ_macro) ^ ((B : ℝ)⁻¹) = δ_micro := by
    dsimp only [δ_macro, δ_micro]
    rw [sub_sub_cancel, ← Real.exp_mul, neg_mul, ← div_eq_mul_inv]
  let Good : Set (Fin (J * B) → Fin N × Fin N → ℝ) :=
    {g | ∀ k ≤ J * B, ∀ p q : Fin N, p < q →
      r_gap ≤ dysonChain δ_micro (extendNoise g) dα k q -
        dysonChain δ_micro (extendNoise g) dα k p}
  have hGood_meas : MeasurableSet Good := by
    have heq : Good = ⋂ k : Fin (J * B + 1), ⋂ p : Fin N, ⋂ q : Fin N, ⋂ (_ : p < q),
        {g : Fin (J * B) → Fin N × Fin N → ℝ |
          r_gap ≤ dysonChain δ_micro (extendNoise g) dα k.val q -
            dysonChain δ_micro (extendNoise g) dα k.val p} := by
      ext g; simp only [Good, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun hg k p q hpq ↦ hg k.val (Nat.lt_succ_iff.mp k.isLt) p q hpq,
        fun hg k hk p q hpq ↦ hg ⟨k, Nat.lt_succ_of_le hk⟩ p q hpq⟩
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun p ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le measurable_const
      (((measurable_pi_apply q).comp (measurable_dysonChain (J * B) δ_micro dα k.val)).sub
        ((measurable_pi_apply p).comp (measurable_dysonChain (J * B) δ_micro dα k.val)))
  let P_mat (g : Fin (J * B) → Fin N × Fin N → ℝ) :=
    dysonTangentProp δ_micro (extendNoise g) dα 0 (J * B)
  let Q_micro (g : Fin (J * B) → Fin N × Fin N → ℝ) :=
    dysonProp (fun j ↦ dysonRate (dysonChain δ_micro (extendNoise g) dα (j * B))) h 0 J
  let Q_macro (g : Fin J → Fin N × Fin N → ℝ) :=
    dysonProp (fun j ↦ dysonRate (dysonChain δ_macro (extendNoise g) dα j)) h 0 J
  let f_tan (g : Fin (J * B) → Fin N × Fin N → ℝ) : ℝ :=
    |(P_mat g *ᵥ v) i_r - (P_mat g *ᵥ v) i|
  let f_pm (g : Fin (J * B) → Fin N × Fin N → ℝ) : ℝ :=
    |(Q_micro g *ᵥ v) i_r - (Q_micro g *ᵥ v) i|
  let f_diff (g : Fin (J * B) → Fin N × Fin N → ℝ) : ℝ :=
    if g ∈ Good then ∑ a : Fin N, ∑ b : Fin N, |P_mat g a b - Q_micro g a b| else 0
  let f_ind (g : Fin (J * B) → Fin N × Fin N → ℝ) : ℝ :=
    Goodᶜ.indicator (fun _ ↦ (1 : ℝ)) g
  have hP_abs : ∀ g a, |(P_mat g *ᵥ v) a| ≤ U_max := fun g a ↦ by
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ b : Fin N, P_mat g a b * v b|
        ≤ ∑ b : Fin N, |P_mat g a b * v b| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : Fin N, P_mat g a b * |v b| := Finset.sum_congr rfl fun b _ ↦ by
          rw [abs_mul, abs_of_nonneg (dysonTangentProp_nonneg _ _ _ _ _ _ _)]
      _ ≤ ∑ b : Fin N, P_mat g a b * U_max := Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (hv b) (dysonTangentProp_nonneg _ _ _ _ _ _ _)
      _ = (∑ b : Fin N, P_mat g a b) * U_max := (Finset.sum_mul _ _ _).symm
      _ = U_max := by rw [dysonTangentProp_row_sum, one_mul]
  have hftan_bd : ∀ g, f_tan g ≤ 2 * U_max := fun g ↦ by
    dsimp only [f_tan]
    calc |(P_mat g *ᵥ v) i_r - (P_mat g *ᵥ v) i|
        ≤ |(P_mat g *ᵥ v) i_r| + |(P_mat g *ᵥ v) i| := abs_sub _ _
      _ ≤ U_max + U_max := add_le_add (hP_abs g i_r) (hP_abs g i)
      _ = 2 * U_max := by ring
  have hQ_abs : ∀ (B_r : ℕ → Fin N → Fin N → ℝ), (∀ j a b, 0 ≤ B_r j a b) →
      ∀ a, |(dysonProp B_r h 0 J *ᵥ v) a| ≤ U_max := fun B_r hB_nn a ↦
    (dysonProp_mulVec_mem_Icc_and_abs_le hh_pos.le hB_nn 0 J
      (fun b ↦ abs_le.mp (hv b)) hv a).2
  have hfpm_bd : ∀ g, f_pm g ≤ 2 * U_max := fun g ↦ by
    dsimp only [f_pm]
    calc |(Q_micro g *ᵥ v) i_r - (Q_micro g *ᵥ v) i|
        ≤ |(Q_micro g *ᵥ v) i_r| + |(Q_micro g *ᵥ v) i| := abs_sub _ _
      _ ≤ U_max + U_max := add_le_add
          (hQ_abs _ (fun _ _ _ ↦ dysonRate_nonneg _ _ _) i_r)
          (hQ_abs _ (fun _ _ _ ↦ dysonRate_nonneg _ _ _) i)
      _ = 2 * U_max := by ring
  have hpt : ∀ g, f_tan g ≤ f_pm g + 2 * U_max * f_diff g + 2 * U_max * f_ind g := fun g ↦ by
    by_cases hg : g ∈ Good
    · have hrow : ∀ a : Fin N, |(P_mat g *ᵥ v) a - (Q_micro g *ᵥ v) a| ≤
          U_max * ∑ a' : Fin N, ∑ b : Fin N, |P_mat g a' b - Q_micro g a' b| := fun a ↦ by
        have hsub : (P_mat g *ᵥ v) a - (Q_micro g *ᵥ v) a =
            ∑ b : Fin N, (P_mat g a b - Q_micro g a b) * v b := by
          simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
        rw [hsub]
        calc |∑ b : Fin N, (P_mat g a b - Q_micro g a b) * v b|
            ≤ ∑ b : Fin N, |(P_mat g a b - Q_micro g a b) * v b| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : Fin N, |P_mat g a b - Q_micro g a b| * U_max :=
              Finset.sum_le_sum fun b _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv b) (abs_nonneg _)
          _ = U_max * ∑ b : Fin N, |P_mat g a b - Q_micro g a b| := by
              rw [← Finset.sum_mul, mul_comm]
          _ ≤ U_max * ∑ a' : Fin N, ∑ b : Fin N, |P_mat g a' b - Q_micro g a' b| :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun a' ↦ ∑ b : Fin N, |P_mat g a' b - Q_micro g a' b|)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)) hU
      have htri : f_tan g ≤ f_pm g + |(P_mat g *ᵥ v) i_r - (Q_micro g *ᵥ v) i_r| +
          |(P_mat g *ᵥ v) i - (Q_micro g *ᵥ v) i| := by
        dsimp only [f_tan, f_pm]
        have h1 : (P_mat g *ᵥ v) i_r - (P_mat g *ᵥ v) i =
            ((Q_micro g *ᵥ v) i_r - (Q_micro g *ᵥ v) i) +
            (((P_mat g *ᵥ v) i_r - (Q_micro g *ᵥ v) i_r) -
              ((P_mat g *ᵥ v) i - (Q_micro g *ᵥ v) i)) := by ring
        rw [h1]
        have h2 := abs_add_le ((Q_micro g *ᵥ v) i_r - (Q_micro g *ᵥ v) i)
          (((P_mat g *ᵥ v) i_r - (Q_micro g *ᵥ v) i_r) -
            ((P_mat g *ᵥ v) i - (Q_micro g *ᵥ v) i))
        have h3 := abs_sub ((P_mat g *ᵥ v) i_r - (Q_micro g *ᵥ v) i_r)
          ((P_mat g *ᵥ v) i - (Q_micro g *ᵥ v) i)
        linarith only [h2, h3]
      have hfd : f_diff g = ∑ a' : Fin N, ∑ b : Fin N, |P_mat g a' b - Q_micro g a' b| := by
        simp only [f_diff, hg, ↓reduceIte]
      have hfi : 0 ≤ f_ind g := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) g
      have h2 := hrow i_r
      have h3 := hrow i
      rw [← hfd] at h2 h3
      nlinarith only [htri, h2, h3, hfi, hU]
    · have hfi : f_ind g = 1 := Set.indicator_of_mem hg _
      have hfd : f_diff g = 0 := by simp only [f_diff, hg, ↓reduceIte]
      have hpm0 : 0 ≤ f_pm g := abs_nonneg _
      rw [hfi, hfd, mul_zero, mul_one, add_zero]
      linarith only [hftan_bd g, hpm0]
  have hm_P : ∀ a b, Measurable fun g ↦ P_mat g a b :=
    fun a b ↦ measurable_dysonTangentProp δ_micro dα 0 (J * B) a b
  have hm_Qm : ∀ a b, Measurable fun g ↦ Q_micro g a b := fun a b ↦
    measurable_dysonProp_of_nonneg hh_pos.le (fun _ _ _ _ ↦ dysonRate_nonneg _ _ _)
      (fun j u v' ↦ measurable_dysonRate (measurable_dysonChain (J * B) δ_micro dα (j * B)) u v')
      (Nat.zero_le J) a b
  have hm_ftan : Measurable f_tan := by
    have hrow : ∀ a, Measurable fun g ↦ (P_mat g *ᵥ v) a := fun a ↦ by
      simp_rw [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun b _ ↦ (hm_P a b).mul_const (v b)
    exact continuous_abs.measurable.comp ((hrow i_r).sub (hrow i))
  have hm_fpm : Measurable f_pm := by
    have hrow : ∀ a, Measurable fun g ↦ (Q_micro g *ᵥ v) a := fun a ↦ by
      simp_rw [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun b _ ↦ (hm_Qm a b).mul_const (v b)
    exact continuous_abs.measurable.comp ((hrow i_r).sub (hrow i))
  have hm_fdiff : Measurable f_diff :=
    Measurable.ite hGood_meas
      (Finset.measurable_sum Finset.univ fun a _ ↦
        Finset.measurable_sum Finset.univ fun b _ ↦
          continuous_abs.measurable.comp ((hm_P a b).sub (hm_Qm a b)))
      measurable_const
  have hm_find : Measurable f_ind := measurable_const.indicator hGood_meas.compl
  have hint_tan : Integrable f_tan (dysonChainMeasure N (J * B)) :=
    Integrable.of_bound hm_ftan.aestronglyMeasurable (2 * U_max)
      (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hftan_bd g)
  have hint_pm : Integrable f_pm (dysonChainMeasure N (J * B)) :=
    Integrable.of_bound hm_fpm.aestronglyMeasurable (2 * U_max)
      (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hfpm_bd g)
  have hint_diff : Integrable f_diff (dysonChainMeasure N (J * B)) :=
    Integrable.of_bound hm_fdiff.aestronglyMeasurable (2 * (N : ℝ))
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs]
        have hnn : 0 ≤ f_diff g := by
          dsimp only [f_diff]; split_ifs
          · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          · exact le_rfl
        rw [abs_of_nonneg hnn]
        dsimp only [f_diff]; split_ifs
        · calc ∑ a : Fin N, ∑ b : Fin N, |P_mat g a b - Q_micro g a b|
              ≤ ∑ a : Fin N, ∑ b : Fin N, (P_mat g a b + Q_micro g a b) :=
                Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
                  dsimp only [P_mat, Q_micro]
                  have h1 := dysonTangentProp_nonneg δ_micro (extendNoise g) dα 0 (J * B) a b
                  have h2 := dysonProp_nonneg
                    (B := fun j ↦ dysonRate (dysonChain δ_micro (extendNoise g) dα (j * B)))
                    hh_pos.le (fun _ _ _ ↦ dysonRate_nonneg _ _ _) 0 J a b
                  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
            _ = ∑ a : Fin N, ((∑ b : Fin N, P_mat g a b) + ∑ b : Fin N, Q_micro g a b) :=
                Finset.sum_congr rfl fun a _ ↦ Finset.sum_add_distrib
            _ = 2 * (N : ℝ) := by
                dsimp only [P_mat, Q_micro]
                simp only [dysonTangentProp_row_sum, dysonProp_row_sum]
                norm_num; ring
        · positivity)
  have hint_ind : Integrable f_ind (dysonChainMeasure N (J * B)) :=
    (integrable_const (1 : ℝ)).indicator hGood_meas.compl
  have hint_step1 : ∫ g, f_tan g ∂dysonChainMeasure N (J * B) ≤
      (∫ g, f_pm g ∂dysonChainMeasure N (J * B)) + 2 * U_max * p_ba + 2 * U_max * p_nc := by
    have h12 : Integrable (fun g ↦ f_pm g + 2 * U_max * f_diff g)
        (dysonChainMeasure N (J * B)) :=
      hint_pm.add (hint_diff.const_mul (2 * U_max))
    have hle := integral_mono hint_tan
      (h12.add (hint_ind.const_mul (2 * U_max))) hpt
    dsimp only [Pi.add_apply] at hle
    rw [integral_add h12 (hint_ind.const_mul _),
      integral_add hint_pm (hint_diff.const_mul _),
      integral_const_mul, integral_const_mul] at hle
    have h1 : ∫ g, f_ind g ∂dysonChainMeasure N (J * B) =
        (dysonChainMeasure N (J * B)).real Goodᶜ := by
      change ∫ g, Goodᶜ.indicator 1 g ∂dysonChainMeasure N (J * B) = _
      rw [integral_indicator_one hGood_meas.compl]
    rw [h1] at hle
    have h2 : (dysonChainMeasure N (J * B)).real Goodᶜ ≤ p_nc := hnc
    nlinarith only [hle, hba, h2, hU]
  let F_snap (tr : Fin (J + 1) → Fin N → ℝ) : ℝ :=
    |(dysonProp (fun j ↦ if hj : j < J then dysonRate (tr ⟨j, by omega⟩) else 0) h 0 J *ᵥ v) i_r -
     (dysonProp (fun j ↦ if hj : j < J then dysonRate (tr ⟨j, by omega⟩) else 0) h 0 J *ᵥ v) i|
  have hm_Fsnap : Measurable F_snap := by
    have hB_nn : ∀ (tr : Fin (J + 1) → Fin N → ℝ) j u w,
        0 ≤ (if hj : j < J then dysonRate (tr ⟨j, by omega⟩) else 0) u w := fun tr j u w ↦ by
      split_ifs
      · exact dysonRate_nonneg _ u w
      · exact le_rfl
    have hB_meas : ∀ j u w, Measurable fun tr : Fin (J + 1) → Fin N → ℝ ↦
        (if hj : j < J then dysonRate (tr ⟨j, by omega⟩) else 0) u w := fun j u w ↦ by
      by_cases hj : j < J
      · simp only [hj, ↓reduceDIte]
        exact measurable_dysonRate (measurable_pi_apply (⟨j, by omega⟩ : Fin (J + 1))) u w
      · simp only [hj, ↓reduceDIte]; exact measurable_const
    have hrow : ∀ a, Measurable fun tr : Fin (J + 1) → Fin N → ℝ ↦
        (dysonProp (fun j ↦ if hj : j < J then dysonRate (tr ⟨j, by omega⟩) else 0)
          h 0 J *ᵥ v) a := fun a ↦ by
      simp_rw [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun b _ ↦
        (measurable_dysonProp_of_nonneg hh_pos.le hB_nn hB_meas (Nat.zero_le J) a b).mul_const (v b)
    exact continuous_abs.measurable.comp ((hrow i_r).sub (hrow i))
  let snap_micro : (Fin (J * B) → Fin N × Fin N → ℝ) → Fin (J + 1) → Fin N → ℝ :=
    fun g j ↦ dysonChain δ_micro (extendNoise g) dα (j.val * B)
  let snap_macro : (Fin J → Fin N × Fin N → ℝ) → Fin (J + 1) → Fin N → ℝ :=
    fun g j ↦ dysonChain δ_macro (extendNoise g) dα j.val
  have hm_smicro : Measurable snap_micro :=
    measurable_pi_iff.mpr fun j ↦ measurable_dysonChain (J * B) δ_micro dα (j.val * B)
  have hm_smacro : Measurable snap_macro :=
    measurable_pi_iff.mpr fun j ↦ measurable_dysonChain J δ_macro dα j.val
  have hlaw : (dysonChainMeasure N (J * B)).map snap_micro =
      (dysonChainMeasure N J).map snap_macro := by
    have h := map_dysonChain_block_snapshots hB hδm0 hδm1 dα J
    simpa only [hδ_rel] using h
  have hpm_eq : ∀ g, f_pm g = F_snap (snap_micro g) := fun g ↦ by
    dsimp only [f_pm, F_snap, Q_micro, snap_micro]
    have hc := dysonProp_congr_zero (B₁ := fun j ↦ dysonRate
        (dysonChain δ_micro (extendNoise g) dα (j * B)))
      (B₂ := fun j ↦ if hj : j < J then dysonRate
        (dysonChain δ_micro (extendNoise g) dα (j * B)) else 0)
      h J (fun j hj ↦ by simp [hj])
    rw [hc]
  have hpmac_eq : ∀ g, |(Q_macro g *ᵥ v) i_r - (Q_macro g *ᵥ v) i| = F_snap (snap_macro g) :=
    fun g ↦ by
      dsimp only [F_snap, Q_macro, snap_macro]
      have hc := dysonProp_congr_zero (B₁ := fun j ↦ dysonRate
          (dysonChain δ_macro (extendNoise g) dα j))
        (B₂ := fun j ↦ if hj : j < J then dysonRate
          (dysonChain δ_macro (extendNoise g) dα j) else 0)
        h J (fun j hj ↦ by simp [hj])
      rw [hc]
  have hint_eq : ∫ g, f_pm g ∂dysonChainMeasure N (J * B) =
      ∫ g, |(Q_macro g *ᵥ v) i_r - (Q_macro g *ᵥ v) i| ∂dysonChainMeasure N J := by
    simp_rw [hpm_eq, hpmac_eq]
    rw [← integral_map hm_smicro.aemeasurable hm_Fsnap.aestronglyMeasurable, hlaw,
      integral_map hm_smacro.aemeasurable hm_Fsnap.aestronglyMeasurable]
  let f_mac (g : Fin J → Fin N × Fin N → ℝ) : ℝ := |(Q_macro g *ᵥ v) i_r - (Q_macro g *ᵥ v) i|
  have hm_fmac : Measurable f_mac := by
    have : f_mac = F_snap ∘ snap_macro := funext hpmac_eq
    rw [this]; exact hm_Fsnap.comp hm_smacro
  have hfmac_bd : ∀ g, f_mac g ≤ 2 * U_max := fun g ↦ by
    dsimp only [f_mac]
    calc |(Q_macro g *ᵥ v) i_r - (Q_macro g *ᵥ v) i|
        ≤ |(Q_macro g *ᵥ v) i_r| + |(Q_macro g *ᵥ v) i| := abs_sub _ _
      _ ≤ U_max + U_max := add_le_add
          (hQ_abs _ (fun _ _ _ ↦ dysonRate_nonneg _ _ _) i_r)
          (hQ_abs _ (fun _ _ _ ↦ dysonRate_nonneg _ _ _) i)
      _ = 2 * U_max := by ring
  obtain ⟨Bad_osc, hBad_prob, hBad_good⟩ := hosc
  let thr : ℝ := C_osc * U_max * (N : ℝ) ^ (-c_osc)
  let E_big : Set (Fin J → Fin N × Fin N → ℝ) := {g | thr < f_mac g}
  have hEbig_meas : MeasurableSet E_big := measurableSet_lt measurable_const hm_fmac
  have hEbig_sub : E_big ⊆ Bad_osc ∪
      {g | ¬ dysonGoodTraj 0 J (Nat.zero_add J).le δ_macro dα κ' δ_rig r_gap R_G g} := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hnot
    have hle := hBad_good g hnot.1 hnot.2
    exact not_lt_of_ge hle hg
  have hEbig_prob : (dysonChainMeasure N J).real E_big ≤ p_osc + p_traj :=
    calc (dysonChainMeasure N J).real E_big
        ≤ (dysonChainMeasure N J).real
            (Bad_osc ∪
              {g | ¬ dysonGoodTraj 0 J (Nat.zero_add J).le δ_macro dα κ' δ_rig r_gap R_G g}) :=
          measureReal_mono hEbig_sub
      _ ≤ (dysonChainMeasure N J).real Bad_osc +
            (dysonChainMeasure N J).real
              {g | ¬ dysonGoodTraj 0 J (Nat.zero_add J).le δ_macro dα κ' δ_rig r_gap R_G g} :=
          measureReal_union_le' _ _ _
      _ ≤ p_osc + p_traj := add_le_add hBad_prob htraj
  have hmac_pt : ∀ g, f_mac g ≤ thr + 2 * U_max * E_big.indicator (fun _ ↦ (1 : ℝ)) g := fun g ↦ by
    by_cases hg : g ∈ E_big
    · rw [Set.indicator_of_mem hg, mul_one]
      have hthr_nn : 0 ≤ thr := by dsimp only [thr]; positivity
      linarith only [hfmac_bd g, hthr_nn]
    · rw [Set.indicator_of_notMem hg, mul_zero, add_zero]
      exact le_of_not_gt hg
  have hint_mac : Integrable f_mac (dysonChainMeasure N J) :=
    Integrable.of_bound hm_fmac.aestronglyMeasurable (2 * U_max)
      (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hfmac_bd g)
  have hint_ebig : Integrable (E_big.indicator (fun _ ↦ (1 : ℝ))) (dysonChainMeasure N J) :=
    (integrable_const (1 : ℝ)).indicator hEbig_meas
  have hmac_int : ∫ g, f_mac g ∂dysonChainMeasure N J ≤ thr + 2 * U_max * (p_osc + p_traj) := by
    have hle := integral_mono hint_mac
      ((integrable_const thr).add (hint_ebig.const_mul (2 * U_max))) hmac_pt
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (integrable_const thr) (hint_ebig.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hle
    change _ ≤ thr + 2 * U_max * ∫ a, E_big.indicator 1 a ∂dysonChainMeasure N J at hle
    rw [integral_indicator_one hEbig_meas] at hle
    nlinarith only [hle, hEbig_prob, hU]
  have hcomb : ∫ g, f_tan g ∂dysonChainMeasure N (J * B) ≤
      thr + 2 * U_max * (p_ba + p_nc + p_osc + p_traj) := by
    have h1 : ∫ g, f_pm g ∂dysonChainMeasure N (J * B) = ∫ g, f_mac g ∂dysonChainMeasure N J :=
      hint_eq
    linarith only [hint_step1, h1, hmac_int]
  exact hcomb

/-- **Short-range fixed-initial Dyson gap comparison**: given monotone initial eigenvalue vectors
`d₀, d₁ : Fin N → ℝ` within `L^∞` distance `U_max ≤ 1`, bounded by `3`, with uniform initial gap
`δ₀ > 0`, and with `d₀` satisfying the conditioned GUE trajectory bulk rigidity (`N^(-1 + 1/400)`)
and spectral edge (`≤ 4`) bounds along `(J, δ_macro)`, the bulk `m`-gap expectations at time
`t_flow = 1 - exp(-h_tot)` differ by at most the oscillation decay bound plus small error terms. -/
theorem dyson_short_range_gap_comparison {N m J B : ℕ}
    (hN : 1 ≤ N) (hJ : 1 ≤ J) (hB : 1 ≤ B)
    {κ' h_tot δ₀ r_gap R_G U_max C_osc c_osc p_ba p_nc p_osc p_rig p_edge p_op : ℝ}
    (hht0 : 0 < h_tot) (hht1 : h_tot ≤ 1 / 2)
    (hU0 : 0 ≤ U_max) (hU1 : U_max ≤ 1)
    (hU_rig : (N : ℝ) ^ (-(1 : ℝ) + 1 / 400) + U_max ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 200))
    (hCosc : 0 ≤ C_osc)
    {i : Fin N} (him : i.val + 1 + m ≤ N)
    {O : (Fin m → ℝ) → ℝ} {L_O B_O : ℝ} (hLO : 0 ≤ L_O)
    (hO_meas : Measurable O) (hO_bd : ∀ w : Fin m → ℝ, |O w| ≤ B_O)
    (hO_lip : ∀ u v : Fin m → ℝ, |O u - O v| ≤ L_O * ∑ r : Fin m, |u r - v r|)
    {d₀ d₁ : Fin N → ℝ}
    (hd₀_mono : Monotone d₀) (hd₁_mono : Monotone d₁)
    (hd₀_bd : ∀ a : Fin N, |d₀ a| ≤ 3) (hd₁_bd : ∀ a : Fin N, |d₁ a| ≤ 3)
    (hd₀_gap : ∀ a b : Fin N, a < b → δ₀ ≤ d₀ b - d₀ a)
    (hd₁_gap : ∀ a b : Fin N, a < b → δ₀ ≤ d₁ b - d₁ a)
    (hdiff : ∀ a : Fin N, |d₁ a - d₀ a| ≤ U_max)
    (hba_all : ∀ x₀ : Fin N → ℝ, Monotone x₀ → (∀ a : Fin N, |x₀ a| ≤ 3) →
      let h : ℝ := h_tot / (J : ℝ)
      let δ_micro : ℝ := 1 - Real.exp (-(h / (B : ℝ)))
      let Good : Set (Fin (J * B) → Fin N × Fin N → ℝ) :=
        {g | ∀ k ≤ J * B, ∀ p q : Fin N, p < q →
          r_gap ≤ dysonChain δ_micro (extendNoise g) x₀ k q -
            dysonChain δ_micro (extendNoise g) x₀ k p}
      ∫ g, (if g ∈ Good then
        ∑ a : Fin N, ∑ b : Fin N,
          |dysonTangentProp δ_micro (extendNoise g) x₀ 0 (J * B) a b -
           dysonProp (fun j ↦ dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j * B)))
             h 0 J a b|
        else 0) ∂dysonChainMeasure N (J * B) ≤ p_ba)
    (hnc_all : ∀ (K : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → (K : ℝ) * δ ≤ 1 / 2 →
      ∀ x₀ : Fin N → ℝ, Monotone x₀ → (∑ a : Fin N, (x₀ a) ^ 2 ≤ 9 * (N : ℝ)) →
      (∀ a b : Fin N, a < b → δ₀ ≤ x₀ b - x₀ a) →
      (dysonChainMeasure N K).real
        {g | ¬ ∀ k ≤ K, ∀ p q : Fin N, p < q →
          r_gap < dysonChain δ (extendNoise g) x₀ k q -
            dysonChain δ (extendNoise g) x₀ k p} ≤ p_nc)
    (hosc_all : ∀ x₀ : Fin N → ℝ,
      let h : ℝ := h_tot / (J : ℝ)
      let δ_macro : ℝ := 1 - Real.exp (-h)
      let v : Fin N → ℝ := fun a ↦ d₁ a - d₀ a
      ∃ Bad : Set (Fin J → Fin N × Fin N → ℝ),
        (dysonChainMeasure N J).real Bad ≤ p_osc ∧
        ∀ g, g ∉ Bad →
          dysonGoodTraj 0 J (Nat.zero_add J).le δ_macro x₀ κ'
            ((N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) r_gap R_G g →
          ∀ r : Fin m,
            |(dysonProp (fun j ↦ dysonRate (dysonChain δ_macro (extendNoise g) x₀ j))
                h 0 J *ᵥ v) ⟨i.val + (r.val + 1), by omega⟩ -
             (dysonProp (fun j ↦ dysonRate (dysonChain δ_macro (extendNoise g) x₀ j))
                h 0 J *ᵥ v) i| ≤ C_osc * U_max * (N : ℝ) ^ (-c_osc))
    (hrig_d₀ :
      let h : ℝ := h_tot / (J : ℝ)
      let δ_macro : ℝ := 1 - Real.exp (-h)
      (dysonChainMeasure N J).real
        {g | ¬ ∀ k ≤ J, ∀ a : Fin N,
          (κ' / 4) * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) →
          |dysonChain δ_macro (extendNoise g) d₀ k a - semicircleClassicalLocation N a.rev| ≤
            (N : ℝ) ^ (-(1 : ℝ) + 1 / 400)} ≤ p_rig)
    (hedge_d₀ :
      let h : ℝ := h_tot / (J : ℝ)
      let δ_macro : ℝ := 1 - Real.exp (-h)
      (dysonChainMeasure N J).real
        {g | ¬ ∀ k ≤ J, ∀ a : Fin N,
          |dysonChain δ_macro (extendNoise g) d₀ k a| ≤ 4} ≤ p_edge)
    (hop : (dysonChainMeasure N J).real
      {g | ∃ j : Fin J, R_G < ‖gaussianEnsemble 2 N (g j)‖} ≤ p_op) :
    let t_flow : ℝ := 1 - Real.exp (-h_tot)
    |(∫ g, O (bulkGapTuple (matrixOUMix t_flow (diagReal d₁) g)
          (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d₁) g) i m)
        ∂gaussianMatrixMeasure N) -
     (∫ g, O (bulkGapTuple (matrixOUMix t_flow (diagReal d₀) g)
          (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d₀) g) i m)
        ∂gaussianMatrixMeasure N)| ≤
      L_O * (N : ℝ) * (m : ℝ) *
        (C_osc * U_max * (N : ℝ) ^ (-c_osc) +
          2 * U_max * (p_ba + 2 * p_nc + p_osc + p_rig + p_edge + p_op)) := by
  intro t_flow
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  let h : ℝ := h_tot / (J : ℝ)
  have hh_pos : 0 < h := div_pos hht0 hJ_pos
  have hh_half : h ≤ 1 / 2 := (div_le_self hht0.le (Nat.one_le_cast.mpr hJ)).trans hht1
  let δ_macro : ℝ := 1 - Real.exp (-h)
  have hδmac0 : 0 < δ_macro := by
    dsimp only [δ_macro]; linarith only [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh_pos)]
  have hδmac_le_h : δ_macro ≤ h := by
    dsimp only [δ_macro]; linarith only [Real.add_one_le_exp (-h)]
  have hδmac1 : δ_macro ≤ 1 / 2 := hδmac_le_h.trans hh_half
  have hJδmac : (J : ℝ) * δ_macro ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hδmac_le_h hJ_pos.le).trans
      ((mul_div_cancel₀ h_tot hJ_pos.ne').le.trans hht1)
  let δ_micro : ℝ := 1 - Real.exp (-(h / (B : ℝ)))
  have hhm_pos : 0 < h / (B : ℝ) := div_pos hh_pos hB_pos
  have hδmic0 : 0 < δ_micro := by
    dsimp only [δ_micro]; linarith only [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hhm_pos)]
  have hδmic_le : δ_micro ≤ h / (B : ℝ) := by
    dsimp only [δ_micro]; linarith only [Real.add_one_le_exp (-(h / (B : ℝ)))]
  have hδmic1 : δ_micro ≤ 1 / 2 :=
    hδmic_le.trans ((div_le_self hh_pos.le (Nat.one_le_cast.mpr hB)).trans hh_half)
  have hJB_pos : 1 ≤ J * B := Nat.mul_pos hJ hB
  have hJBδmic : ((J * B : ℕ) : ℝ) * δ_micro ≤ 1 / 2 := by
    calc ((J * B : ℕ) : ℝ) * δ_micro
        ≤ ((J * B : ℕ) : ℝ) * (h / (B : ℝ)) := mul_le_mul_of_nonneg_left hδmic_le (by positivity)
      _ = h_tot := by push_cast; dsimp only [h]; field_simp [hJ_pos.ne', hB_pos.ne']
      _ ≤ 1 / 2 := hht1
  have ht_flow_eq : 1 - (1 - δ_micro) ^ (J * B) = t_flow := by
    dsimp only [δ_micro, t_flow]
    rw [sub_sub_cancel, ← Real.exp_nat_mul]
    congr 2; push_cast; dsimp only [h]; field_simp [hJ_pos.ne', hB_pos.ne']
  have hrew_int : ∀ (d : Fin N → ℝ), Monotone d →
      ∫ g, O (bulkGapTuple (matrixOUMix t_flow (diagReal d) g)
            (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d) g) i m)
          ∂gaussianMatrixMeasure N =
      ∫ g, O (vecGapTuple (dysonChain δ_micro (extendNoise g) d (J * B)) i m)
          ∂dysonChainMeasure N (J * B) := fun d hd_mono ↦ by
    have hmap := map_dysonChain_marginal_eq_matrixOUMix (N := N) (δ := δ_micro) hδmic0.le
      (by linarith only [hδmic1]) (isHermitian_diagReal d) (le_refl (J * B))
    rw [eigAsc_diagReal_of_monotone hd_mono, ht_flow_eq] at hmap
    have hm_Ovec : Measurable fun x : Fin N → ℝ ↦ O (vecGapTuple x i m) := by
      refine hO_meas.comp (measurable_pi_iff.mpr fun r ↦ ?_)
      change Measurable fun x : Fin N → ℝ ↦
        (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
          (if h : i.val + (r.val + 1) < N then x ⟨i.val + (r.val + 1), h⟩ - x i else 0)
      by_cases h : i.val + (r.val + 1) < N
      · simp only [h, ↓reduceDIte]
        exact measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
      · simp only [h, ↓reduceDIte]; exact measurable_const
    have hm_dc : Measurable fun g : Fin (J * B) → Fin N × Fin N → ℝ ↦
        dysonChain δ_micro (extendNoise g) d (J * B) :=
      measurable_dysonChain (J * B) δ_micro d (J * B)
    have hm_ou : Measurable fun g : Fin N × Fin N → ℝ ↦
        eigAsc (matrixOUMix t_flow (diagReal d) g)
          (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d) g) := by
      refine measurable_eigAsc_of_measurable ?_ _
      change Measurable fun g : Fin N × Fin N → ℝ ↦
        fun a b ↦ matrixOUMix t_flow (diagReal d) g a b
      rw [measurable_pi_iff]; intro a; rw [measurable_pi_iff]; intro b
      simp_rw [matrixOUMix_apply]
      exact measurable_const.add
        (measurable_const.mul (measurable_gaussianEnsemble_two_apply N a b))
    have h1 := integral_map (μ := dysonChainMeasure N (J * B))
      hm_dc.aemeasurable hm_Ovec.aestronglyMeasurable
    have h2 := integral_map (μ := gaussianMatrixMeasure N)
      hm_ou.aemeasurable hm_Ovec.aestronglyMeasurable
    rw [hmap] at h1
    simpa only [vecGapTuple_eigAsc] using h2.symm.trans h1
  rw [hrew_int d₁ hd₁_mono, hrew_int d₀ hd₀_mono]
  refine alpha_linearization_dysonChain hN hJB_pos hδmic0 (by linarith only [hδmic1]) him hLO
    hO_meas hO_bd hO_lip d₀ d₁ ?_
  intro α hα v dα
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α ≤ 1 := hα.2
  have hdα_conv : ∀ a, dα a = (1 - α) * d₀ a + α * d₁ a := fun a ↦ by
    dsimp only [dα, v]; ring
  have hdα_mono : Monotone dα := fun a b hab ↦ by
    rw [hdα_conv a, hdα_conv b]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd₀_mono hab) (by linarith))
      (mul_le_mul_of_nonneg_left (hd₁_mono hab) hα0)
  have hdα_bd : ∀ a, |dα a| ≤ 3 := fun a ↦ by
    rw [hdα_conv a]
    calc |(1 - α) * d₀ a + α * d₁ a|
        ≤ |(1 - α) * d₀ a| + |α * d₁ a| := abs_add_le _ _
      _ = (1 - α) * |d₀ a| + α * |d₁ a| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hα0]
      _ ≤ (1 - α) * 3 + α * 3 := add_le_add
          (mul_le_mul_of_nonneg_left (hd₀_bd a) (by linarith))
          (mul_le_mul_of_nonneg_left (hd₁_bd a) hα0)
      _ = 3 := by ring
  have hdα_sq : ∑ a : Fin N, (dα a) ^ 2 ≤ 9 * (N : ℝ) := by
    calc ∑ a : Fin N, (dα a) ^ 2
        ≤ ∑ _a : Fin N, (9 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
          have h1 := hdα_bd a
          rw [← sq_abs]
          nlinarith only [h1, abs_nonneg (dα a)]
      _ = 9 * (N : ℝ) := by simp [mul_comm]
  have hdα_gap : ∀ a b : Fin N, a < b → δ₀ ≤ dα b - dα a := fun a b hab ↦ by
    rw [hdα_conv b, hdα_conv a]
    have h1 : (1 - α) * d₀ b + α * d₁ b - ((1 - α) * d₀ a + α * d₁ a) =
        (1 - α) * (d₀ b - d₀ a) + α * (d₁ b - d₁ a) := by ring
    rw [h1]
    nlinarith only [hd₀_gap a b hab, hd₁_gap a b hab, hα0, hα1]
  have hdα_sub_d₀ : ∀ a, |dα a - d₀ a| ≤ U_max := fun a ↦ by
    have heq : dα a - d₀ a = α * (d₁ a - d₀ a) := by dsimp only [dα, v]; ring
    rw [heq, abs_mul, abs_of_nonneg hα0]
    exact (mul_le_mul_of_nonneg_left (hdiff a) hα0).trans (mul_le_of_le_one_left hU0 hα1)
  have hnc_mic : (dysonChainMeasure N (J * B)).real
      {g | ¬ ∀ k ≤ J * B, ∀ p q : Fin N, p < q →
        r_gap ≤ dysonChain δ_micro (extendNoise g) dα k q -
          dysonChain δ_micro (extendNoise g) dα k p} ≤ p_nc := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (hnc_all (J * B) δ_micro hδmic0 hδmic1 hJBδmic dα hdα_mono hdα_sq hdα_gap)
    intro g hg hstrict
    exact hg fun k hk p q hpq ↦ (hstrict k hk p q hpq).le
  have htraj_dα : (dysonChainMeasure N J).real
      {g | ¬ dysonGoodTraj 0 J (Nat.zero_add J).le δ_macro dα κ'
        ((N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) r_gap R_G g} ≤
      p_nc + p_rig + p_edge + p_op := by
    let E1 : Set (Fin J → Fin N × Fin N → ℝ) :=
      {g | ¬ ∀ k ≤ J, ∀ p q : Fin N, p < q →
        r_gap < dysonChain δ_macro (extendNoise g) dα k q -
          dysonChain δ_macro (extendNoise g) dα k p}
    let E2 : Set (Fin J → Fin N × Fin N → ℝ) :=
      {g | ¬ ∀ k ≤ J, ∀ a : Fin N,
        (κ' / 4) * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) →
        |dysonChain δ_macro (extendNoise g) d₀ k a - semicircleClassicalLocation N a.rev| ≤
          (N : ℝ) ^ (-(1 : ℝ) + 1 / 400)}
    let E3 : Set (Fin J → Fin N × Fin N → ℝ) :=
      {g | ¬ ∀ k ≤ J, ∀ a : Fin N, |dysonChain δ_macro (extendNoise g) d₀ k a| ≤ 4}
    let E4 : Set (Fin J → Fin N × Fin N → ℝ) :=
      {g | ∃ j : Fin J, R_G < ‖gaussianEnsemble 2 N (g j)‖}
    have hsub : {g | ¬ dysonGoodTraj 0 J (Nat.zero_add J).le δ_macro dα κ'
        ((N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) r_gap R_G g} ⊆ ((E1 ∪ E2) ∪ E3) ∪ E4 := by
      intro g hg
      by_contra hnot
      simp only [Set.mem_union, not_or, E1, E2, E3, E4, Set.mem_ofPred_eq, not_not,
        not_exists] at hnot
      rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hweyl : ∀ k a, |dysonChain δ_macro (extendNoise g) dα k a -
          dysonChain δ_macro (extendNoise g) d₀ k a| ≤ U_max := fun k a ↦ by
        have hstep := abs_dysonChain_sub_le δ_macro (extendNoise g) hU0 hdα_sub_d₀ k a
        have hsq : Real.sqrt (1 - δ_macro) ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hδmac0])
        have hpow : Real.sqrt (1 - δ_macro) ^ k ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) hsq
        exact hstep.trans (mul_le_of_le_one_left hU0 hpow)
      apply hg
      rw [dysonGoodTraj_def]
      refine ⟨fun m hm p q hpq ↦ by simpa only [zero_add] using (h1 m hm p q hpq).le,
        fun m hm a ↦ ?_, fun m hm a ha1 ha2 ↦ ?_, fun m ↦ ?_⟩
      · simp only [zero_add]
        have hw := hweyl m a
        have he := h3 m hm a
        have htri : |dysonChain δ_macro (extendNoise g) dα m a| ≤
            |dysonChain δ_macro (extendNoise g) dα m a -
              dysonChain δ_macro (extendNoise g) d₀ m a| +
            |dysonChain δ_macro (extendNoise g) d₀ m a| := by
          have := abs_add_le (dysonChain δ_macro (extendNoise g) dα m a -
              dysonChain δ_macro (extendNoise g) d₀ m a)
            (dysonChain δ_macro (extendNoise g) d₀ m a)
          simpa only [sub_add_cancel] using this
        linarith only [htri, hw, he, hU1]
      · simp only [zero_add]
        have hw := hweyl m a
        have hr := h2 m hm a ha1 ha2
        have htri : |dysonChain δ_macro (extendNoise g) dα m a -
            semicircleClassicalLocation N a.rev| ≤
            |dysonChain δ_macro (extendNoise g) dα m a -
              dysonChain δ_macro (extendNoise g) d₀ m a| +
            |dysonChain δ_macro (extendNoise g) d₀ m a -
              semicircleClassicalLocation N a.rev| := by
          have := abs_add_le (dysonChain δ_macro (extendNoise g) dα m a -
              dysonChain δ_macro (extendNoise g) d₀ m a)
            (dysonChain δ_macro (extendNoise g) d₀ m a - semicircleClassicalLocation N a.rev)
          simpa only [sub_add_sub_cancel] using this
        linarith only [htri, hw, hr, hU_rig]
      · have hidx : (⟨0 + m.val, by omega⟩ : Fin J) = m := Fin.ext (zero_add _)
        rw [hidx]; exact not_lt.mp (h4 m)
    have hE1 : (dysonChainMeasure N J).real E1 ≤ p_nc :=
      hnc_all J δ_macro hδmac0 hδmac1 hJδmac dα hdα_mono hdα_sq hdα_gap
    have hE2 : (dysonChainMeasure N J).real E2 ≤ p_rig := hrig_d₀
    have hE3 : (dysonChainMeasure N J).real E3 ≤ p_edge := hedge_d₀
    have hE4 : (dysonChainMeasure N J).real E4 ≤ p_op := hop
    calc (dysonChainMeasure N J).real _
        ≤ (dysonChainMeasure N J).real (((E1 ∪ E2) ∪ E3) ∪ E4) := measureReal_mono hsub
      _ ≤ (dysonChainMeasure N J).real ((E1 ∪ E2) ∪ E3) + (dysonChainMeasure N J).real E4 :=
          measureReal_union_le' _ _ _
      _ ≤ ((dysonChainMeasure N J).real (E1 ∪ E2) + (dysonChainMeasure N J).real E3) +
            (dysonChainMeasure N J).real E4 :=
          add_le_add (measureReal_union_le' _ _ _) le_rfl
      _ ≤ (((dysonChainMeasure N J).real E1 + (dysonChainMeasure N J).real E2) +
            (dysonChainMeasure N J).real E3) + (dysonChainMeasure N J).real E4 :=
          add_le_add (add_le_add (measureReal_union_le' _ _ _) le_rfl) le_rfl
      _ ≤ p_nc + p_rig + p_edge + p_op := by
          linarith only [hE1, hE2, hE3, hE4]
  obtain ⟨Bad_osc, hBad_prob, hBad_good⟩ := hosc_all dα
  have hsum_r : ∑ r : Fin m,
      ∫ g, |(dysonTangentProp δ_micro (extendNoise g) dα 0 (J * B) *ᵥ v)
          ⟨i.val + (r.val + 1), by omega⟩ -
        (dysonTangentProp δ_micro (extendNoise g) dα 0 (J * B) *ᵥ v) i|
        ∂dysonChainMeasure N (J * B) ≤
      (m : ℝ) * (C_osc * U_max * (N : ℝ) ^ (-c_osc) +
        2 * U_max * (p_ba + 2 * p_nc + p_osc + p_rig + p_edge + p_op)) := by
    calc ∑ r : Fin m, _
        ≤ ∑ _r : Fin m, (C_osc * U_max * (N : ℝ) ^ (-c_osc) +
            2 * U_max * (p_ba + p_nc + p_osc + (p_nc + p_rig + p_edge + p_op))) :=
          Finset.sum_le_sum fun r _ ↦ dyson_tangent_osc_integral_le hJ hB hht0 hU0 hCosc dα v
            hdiff i ⟨i.val + (r.val + 1), by omega⟩
            (hba_all dα hdα_mono hdα_bd) hnc_mic
            ⟨Bad_osc, hBad_prob, fun g hg htr ↦ hBad_good g hg htr r⟩ htraj_dα
      _ = (m : ℝ) * (C_osc * U_max * (N : ℝ) ^ (-c_osc) +
            2 * U_max * (p_ba + 2 * p_nc + p_osc + p_rig + p_edge + p_op)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc L_O * (N : ℝ) * ∑ r : Fin m, _
      ≤ L_O * (N : ℝ) * ((m : ℝ) * (C_osc * U_max * (N : ℝ) ^ (-c_osc) +
          2 * U_max * (p_ba + 2 * p_nc + p_osc + p_rig + p_edge + p_op))) :=
        mul_le_mul_of_nonneg_left hsum_r (by positivity)
    _ = L_O * (N : ℝ) * (m : ℝ) * (C_osc * U_max * (N : ℝ) ^ (-c_osc) +
          2 * U_max * (p_ba + 2 * p_nc + p_osc + p_rig + p_edge + p_op)) := by ring

end DysonGapTransfer

end ProbabilityTheory

module

public import PaperLib.Probability.RandomMatrixUniversality.DysonEnergyBounds

/-!
# High-Probability Localized Energy, Caccioppoli, Moser, and De Giorgi Bounds

This module builds the localized probabilistic parabolic estimates for the discrete Dyson
semigroup `dysonProp` along `dysonChain`, using the unified step-expansion martingale bounds
from `DysonEnergyBounds`:

1. `prob_energy2_upper_compl_le`: weighted `L²` upper bound via `polyWeight_sq_drift_ito_le`
   and `discrete_gronwall_martingale_upper`.
2. `prob_trunc_caccioppoli_compl_le`: localized De Giorgi truncation Caccioppoli inequality
   with sharp quadratic-variation bound `V_cap ≥ (16 / (N * w²)) * S_prev * I_prev`.
3. `prob_moser_log_dirichlet_compl_le`: localized Moser logarithmic Dirichlet integral bound
   with deterministic quadratic-variation cap `V_cap ≥ 80 * (L * h) * (r₂ / w²) * (log (2 / ε))²`.
4. De Giorgi iteration helpers (`dgTime`, `idxBall_card_ge_of_bulk`, `spectralBall_subset_idxBall`,
   `degiorgi_seq_le_one`, `degiorgi_nash_step_det`) feeding the full `L² → L^∞` iteration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix BigOperators

namespace ProbabilityTheory

/-! ### Section 1: High-probability weighted `L²` energy upper bound -/

section WeightedL2Energy

/-- High-probability upper bound for the weighted `L²` energy
`E2 m = ∑ x, polyWeight (γ_i) d (z m x) ^ 2 * v m x ^ 2` along `dysonChain` and `dysonProp`. -/
theorem prob_energy2_upper_compl_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C_2 > (0 : ℝ), ∃ C_e > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (N K k₀ L : ℕ), N₀ ≤ N → ∀ (hkL : k₀ + L ≤ K),
      ∀ {h δ_rig d r_gap R_G M_v E1_cap E2_0 V_cap lam_diag lam_err : ℝ},
        0 < h → h ≤ 1 / 2 → 0 ≤ δ_rig → δ_rig ≤ κ' / 32 →
        0 < d → d ≤ 1 → 1 ≤ (N : ℝ) * d → 8 * δ_rig ≤ d →
        0 < r_gap → 0 ≤ R_G → 0 ≤ M_v → 0 ≤ E1_cap → 0 ≤ E2_0 →
        0 < V_cap → 0 ≤ lam_diag → 0 < lam_err →
        Real.sqrt (1 - Real.exp (-h)) * R_G ≤
          Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8 →
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 → (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
          ∀ {f₀ : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ},
            (∀ x : Fin N, Measurable fun g ↦ f₀ g x) →
            (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
              (∀ r : Fin K, r.val < k₀ → g₁ r = g₂ r) → f₀ g₁ = f₀ g₂) →
            (∀ g x, 0 ≤ f₀ g x ∧ f₀ g x ≤ M_v) →
            let δ : ℝ := 1 - Real.exp (-h)
            let z₀ : ℝ := semicircleClassicalLocation N i.rev
            let w := polyWeight z₀ d
            let z (g : Fin K → Fin N × Fin N → ℝ) (m : ℕ) :=
              dysonChain δ (extendNoise g) x₀ (k₀ + m)
            let v g m := dysonProp
              (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ f₀ g
            let B_det : ℝ :=
              5 + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
            let Rem_step : ℝ :=
              (N : ℝ) * (4 * (2 * M_v * M_v + 2 * M_v ^ 2) * (h / r_gap ^ 2) ^ 2 +
                M_v ^ 2 * ((2 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
                    h ^ 2 * (5 / 2 + 2 / r_gap)) +
                  (14 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
                    h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
                  (84 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
                2 * (2 / d) * (2 * M_v) * M_v * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2)
            let F_add : ℝ :=
              (4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2 + C_e * (N : ℝ) * d ^ 2 * M_v ^ 2
            let M_pert : ℝ := lam_diag + 2 * lam_err + (L : ℝ) * (Rem_step + h * F_add)
            let E2_cap : ℝ := Real.exp (C_2 * (L : ℝ) * h / d) * (E2_0 + M_pert)
            (4 * (L : ℝ) * h / ((N : ℝ) * d ^ 2)) * M_v ^ 2 * E2_cap ≤ V_cap →
            ∃ Bad : Set (Fin K → Fin N × Fin N → ℝ),
              (dysonChainMeasure N K).real Bad ≤
                2 * Real.exp (-(lam_diag ^ 2) / (2 * V_cap)) +
                  ((L : ℝ) * h ^ 2 * (((14 / d ^ 2) * M_v ^ 2) ^ 2 / 2 +
                    8 * (N : ℝ) ^ 2 * ((2 / d) * M_v ^ 2 / r_gap) ^ 2)) / lam_err ^ 2 ∧
              ∀ g, g ∉ Bad →
                dysonGoodTraj k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g →
                (∀ m < L, ∑ x : Fin N, w (z g m x) * v g m x ≤ E1_cap) →
                (∑ x : Fin N, w (z g 0 x) ^ 2 * v g 0 x ^ 2) ≤ E2_0 →
                ∀ n ≤ L, ∑ x : Fin N, w (z g n x) ^ 2 * v g n x ^ 2 ≤ E2_cap := by
  obtain ⟨C_2, hC2_pos, C_e, hCe_pos, N₀, hN₀, hdrift⟩ := polyWeight_sq_drift_ito_le hκ'
  refine ⟨C_2, hC2_pos, C_e, hCe_pos, N₀, hN₀, ?_⟩
  intro N K k₀ L hN hkL h δ_rig d r_gap R_G M_v E1_cap E2_0 V_cap lam_diag lam_err
    hh0 hh1 hδ0 hδκ hd hd1 hNd hδd hr hRG hMv hE1 hE2_0 hV hlam_d hlam_e hsmall x₀ i hi1 hi2
    f₀ hf₀_meas hf₀_adapt hf₀_bd δ z₀ w z v B_det Rem_step F_add M_pert E2_cap hV_ge
  have hN1 : 1 ≤ N := le_trans hN₀ hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  obtain ⟨hφ1, hφ2, hφ'bd, hφ''bd, hφ''lip⟩ := polyWeight_sq_c21 (z₀ := z₀) hd
  have hw_le1 : ∀ u, w u ^ 2 ≤ 1 := fun u ↦ by
    have h1 := polyWeight_le_one z₀ d u; have h0 := (polyWeight_pos z₀ d u).le
    nlinarith only [h1, h0]
  have hφ0 : ∀ u, |w u ^ 2| ≤ 1 := fun u ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; exact hw_le1 u
  have hφ'unif : ∀ u, |2 * w u * polyWeightDeriv z₀ d u| ≤ 2 / d := fun u ↦
    (hφ'bd u).trans (by
      calc 2 * w u ^ 2 / d ≤ 2 * 1 / d :=
            div_le_div_of_nonneg_right (by linarith only [hw_le1 u]) hd.le
        _ = 2 / d := by ring)
  have hφ''unif : ∀ u, |2 * polyWeightDeriv z₀ d u ^ 2 + 2 * w u * polyWeightDeriv2 z₀ d u| ≤
      14 / d ^ 2 := fun u ↦
    (hφ''bd u).trans (by
      calc 14 * w u ^ 2 / d ^ 2 ≤ 14 * 1 / d ^ 2 :=
            div_le_div_of_nonneg_right (by linarith only [hw_le1 u]) (sq_nonneg d)
        _ = 14 / d ^ 2 := by ring)
  obtain ⟨Bad, hBad_prob, hBad_good⟩ := prob_step_expansion_martingales_compl_le hN1 hkL hh0 hh1
    hr hRG (by positivity : (0 : ℝ) ≤ 2 / d) (by positivity : (0 : ℝ) ≤ 14 / d ^ 2)
    (by positivity : (0 : ℝ) ≤ 84 / d ^ 3) (sq_nonneg M_v) (by positivity : (0 : ℝ) ≤ 2 * M_v)
    (by norm_num : (0 : ℝ) ≤ 2) hMv hV hlam_d hlam_e hsmall x₀
    hf₀_meas hf₀_adapt (fun g x ↦ hf₀_bd g x)
    (fun g x ↦ by rw [abs_of_nonneg (hf₀_bd g x).1]; exact (hf₀_bd g x).2)
    hφ0 hφ1 hφ2 hφ'unif hφ''unif hφ''lip (measurable_id.pow_const 2)
    (fun u _ ↦ by
      have hd' : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      exact hd'.hasDerivWithinAt)
    (fun u hu ↦ by
      dsimp only [id]
      rw [abs_of_nonneg (sq_nonneg u)]; exact pow_le_pow_left₀ hu.1 hu.2 2)
    (fun u hu ↦ by
      rw [abs_of_nonneg (by linarith only [hu.1])]; linarith only [hu.2])
    (fun u₁ _ u₂ _ ↦ by rw [← mul_sub, abs_mul, abs_of_pos two_pos])
  refine ⟨Bad, hBad_prob, fun g hg htraj hE1_all hE2_0_le ↦ ?_⟩
  rw [dysonGoodTraj_def] at htraj
  obtain ⟨hgap_all, hedge_all, hrig_all, hH_all⟩ := htraj
  obtain ⟨M, S_err, hM0, hS0, hS_bd, hM_bd, hstep_exp⟩ := hBad_good g hg
    (fun m hm ↦ hgap_all m (Nat.le_of_lt hm)) (fun m hm ↦ hedge_all m (Nat.le_of_lt hm)) hH_all
  let E2 : ℕ → ℝ := fun n ↦ ∑ x : Fin N, w (z g n x) ^ 2 * v g n x ^ 2
  let Q : ℕ → ℝ := fun m ↦ (h / (N : ℝ)) *
    ∑ x : Fin N, (2 * w (z g m x) * polyWeightDeriv z₀ d (z g m x) * v g m x ^ 2) ^ 2
  let D : ℕ → ℝ := fun m ↦ ∑ x : Fin N,
    (w (z g m x) ^ 2 * (2 * v g m x) * (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x +
      (-(1 / 2 : ℝ) * z g m x +
        (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z g m x - z g m y)⁻¹) *
        (2 * w (z g m x) * polyWeightDeriv z₀ d (z g m x)) * v g m x ^ 2 +
      (1 / (2 * (N : ℝ))) *
        (2 * polyWeightDeriv z₀ d (z g m x) ^ 2 +
          2 * w (z g m x) * polyWeightDeriv2 z₀ d (z g m x)) * v g m x ^ 2)
  have hstep_exp' : ∀ m < L,
      |(E2 (m + 1) - E2 m) - (h * D m + (M (m + 1) - M m) + (S_err (m + 1) - S_err m))| ≤
        Rem_step := fun m hm ↦ hstep_exp m hm
  have hv_mem : ∀ m x, 0 ≤ v g m x ∧ v g m x ≤ M_v := fun m x ↦
    (dysonProp_mulVec_mem_Icc_and_abs_le hh0.le (fun _ u' v' ↦ dysonRate_nonneg _ u' v')
      k₀ (k₀ + m) (fun a ↦ hf₀_bd g a)
      (fun a ↦ by rw [abs_of_nonneg (hf₀_bd g a).1]; exact (hf₀_bd g a).2) x).1
  have hE2_nn : 0 ≤ E2 0 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hRem_add_nn : 0 ≤ Rem_step + h * F_add := by
    dsimp only [Rem_step, B_det, F_add]; positivity
  have hdrift_bd : ∀ m < L, D m ≤ (C_2 / d) * E2 m + F_add := fun m hm ↦ by
    have hsm : StrictMono (z g m) := fun a b hab ↦ by
      linarith only [hr, hgap_all m (Nat.le_of_lt hm) a b hab]
    have hd_m := hdrift N hN (z g m) hsm (hedge_all m (Nat.le_of_lt hm)) δ_rig d hδ0 hδκ hd hd1
      hNd hδd (hrig_all m (Nat.le_of_lt hm)) i hi1 hi2 (v g m) M_v
      (fun a ↦ (hv_mem m a).1) (fun a ↦ (hv_mem m a).2)
    have hD_eq : D m = ∑ x : Fin N,
        (w (z g m x) ^ 2 * (2 * v g m x * (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x) +
          (-(1 / 2 : ℝ) * z g m x +
            (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z g m x - z g m y)⁻¹) *
            (2 * w (z g m x) * polyWeightDeriv z₀ d (z g m x)) * v g m x ^ 2 +
          (1 / (2 * (N : ℝ))) *
            (2 * polyWeightDeriv z₀ d (z g m x) ^ 2 +
              2 * w (z g m x) * polyWeightDeriv2 z₀ d (z g m x)) * v g m x ^ 2) :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    have hdir_nn : 0 ≤ ∑ x : Fin N, ∑ y : Fin N,
        dysonRate (z g m) x y * (w (z g m x) * v g m x - w (z g m y) * v g m y) ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (dysonRate_nonneg _ x y) (sq_nonneg _)
    have hE1_nn : 0 ≤ ∑ x : Fin N, w (z g m x) * v g m x :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (polyWeight_pos z₀ d _).le (hv_mem m x).1
    have hE1_sq : (∑ x : Fin N, w (z g m x) * v g m x) ^ 2 ≤ E1_cap ^ 2 :=
      pow_le_pow_left₀ hE1_nn (hE1_all m hm) 2
    have hE1_term : (4 / ((N : ℝ) * d ^ 2)) * (∑ x : Fin N, w (z g m x) * v g m x) ^ 2 ≤
        (4 / ((N : ℝ) * d ^ 2)) * E1_cap ^ 2 :=
      mul_le_mul_of_nonneg_left hE1_sq (by positivity)
    rw [hD_eq]; dsimp only [E2, F_add]; linarith only [hd_m, hdir_nn, hE1_term]
  have hQ_step : ∀ m, E2 m ≤ E2_cap →
      Q m ≤ (4 * h / ((N : ℝ) * d ^ 2)) * M_v ^ 2 * E2_cap := fun m hEm ↦ by
    have hsum : ∑ x : Fin N, (2 * w (z g m x) * polyWeightDeriv z₀ d (z g m x) *
          v g m x ^ 2) ^ 2 ≤ (4 * M_v ^ 2 / d ^ 2) * E2 m := by
      dsimp only [E2]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
      have h1 : |2 * w (z g m x) * polyWeightDeriv z₀ d (z g m x) * v g m x ^ 2| ≤
          (2 * w (z g m x) ^ 2 / d) * v g m x ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (v g m x))]
        exact mul_le_mul_of_nonneg_right (hφ'bd (z g m x)) (sq_nonneg _)
      have hprod : w (z g m x) ^ 2 * v g m x ^ 2 ≤ M_v ^ 2 :=
        (mul_le_mul (hw_le1 (z g m x)) (pow_le_pow_left₀ (hv_mem m x).1 (hv_mem m x).2 2)
          (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc (2 * w (z g m x) * polyWeightDeriv z₀ d (z g m x) * v g m x ^ 2) ^ 2
          ≤ ((2 * w (z g m x) ^ 2 / d) * v g m x ^ 2) ^ 2 := by
            rw [← sq_abs (2 * w (z g m x) * polyWeightDeriv z₀ d (z g m x) * v g m x ^ 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 * (w (z g m x) ^ 2 * v g m x ^ 2) * (w (z g m x) ^ 2 * v g m x ^ 2) / d ^ 2 := by
            ring
        _ ≤ 4 * M_v ^ 2 * (w (z g m x) ^ 2 * v g m x ^ 2) / d ^ 2 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith only [hprod])
                (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg d)
        _ = (4 * M_v ^ 2 / d ^ 2) * (w (z g m x) ^ 2 * v g m x ^ 2) := by ring
    calc Q m ≤ (h / (N : ℝ)) * ((4 * M_v ^ 2 / d ^ 2) * E2 m) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (h / (N : ℝ)) * ((4 * M_v ^ 2 / d ^ 2) * E2_cap) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEm (by positivity)) (by positivity)
      _ = (4 * h / ((N : ℝ) * d ^ 2)) * M_v ^ 2 * E2_cap := by ring
  have hα_nn : 0 ≤ C_2 * h / d := by positivity
  have hEcap_eq : Real.exp ((L : ℝ) * (C_2 * h / d)) * (E2_0 + M_pert) = E2_cap := by
    dsimp only [E2_cap]; congr 2; ring
  have hQmax_nn : 0 ≤ (4 * h / ((N : ℝ) * d ^ 2)) * M_v ^ 2 * E2_cap := by
    have : 0 ≤ E2_cap := by dsimp only [E2_cap, M_pert]; positivity
    positivity
  have hV_ge' : (L : ℝ) * ((4 * h / ((N : ℝ) * d ^ 2)) * M_v ^ 2 * E2_cap) ≤ V_cap := by
    linarith only [hV_ge, show (L : ℝ) * ((4 * h / ((N : ℝ) * d ^ 2)) * M_v ^ 2 * E2_cap) =
      (4 * (L : ℝ) * h / ((N : ℝ) * d ^ 2)) * M_v ^ 2 * E2_cap by ring]
  intro n hn
  rw [← hEcap_eq]
  exact discrete_gronwall_martingale_upper hα_nn hE2_0 hlam_d hlam_e.le hRem_add_nn hQmax_nn hV_ge'
    hE2_nn hE2_0_le hM0 hS0 hS_bd hM_bd (fun m _ hEm ↦ hQ_step m (hEcap_eq ▸ hEm)) (fun m hm ↦ by
      have h1 := (abs_le.mp (hstep_exp' m hm)).2
      have h2 := mul_le_mul_of_nonneg_left (hdrift_bd m hm) hh0.le
      linarith only [h1, h2, show h * ((C_2 / d) * E2 m + F_add) =
        (C_2 * h / d) * E2 m + h * F_add by ring]) n hn

end WeightedL2Energy

/-! ### Section 2: High-probability localized De Giorgi truncation Caccioppoli bound -/

section TruncCaccioppoli

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} {s : Finset ι}
    {a : ι → ℝ} (ha : ∀ x ∈ s, 0 ≤ a x) :
    ∑ x ∈ s, a x ^ 2 ≤ (∑ x ∈ s, a x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs : ∀ y ∈ s, 0 ≤ a y := fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)
    have hsum_nn : 0 ≤ ∑ y ∈ s, a y := Finset.sum_nonneg hs
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
    have hih := ih hs
    nlinarith only [hih, hx, hsum_nn]

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {s n : ℕ} (hsn : s ≤ n) :
    ∑ m ∈ Finset.Ico s n, (f (m + 1) - f m) = f n - f s := by
  induction n with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hsn
    simp
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hsn with hlt | rfl
    · have hsk : s ≤ k := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hsk, ih hsk]; ring
    · simp

/-- High-probability localized De Giorgi truncation Caccioppoli inequality on `[k₀, k₀ + L]`:
controls `X n - X s + (1/2) ∑_{m ∈ [s, n)} h Dir m` uniformly for all `0 ≤ s ≤ n ≤ L` with
martingale quadratic variation bounded sharply by `(16 / (N * w²)) * S_prev * I_prev`. -/
theorem prob_trunc_caccioppoli_compl_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C_tr > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (N K k₀ L : ℕ), N₀ ≤ N → ∀ (hkL : k₀ + L ≤ K),
      ∀ {h δ_rig r₁ r₂ d r_gap R_G M_v lam₁ lam₂ E1_q_cap S_prev I_prev V_cap lam_diag lam_err : ℝ},
        0 < h → h ≤ 1 / 2 → 0 ≤ δ_rig → δ_rig ≤ κ' / 32 →
        0 < r₁ → r₁ < r₂ → r₂ + (r₂ - r₁) ≤ d → r₂ + (r₂ - r₁) ≤ κ' / 16 →
        1 ≤ (N : ℝ) * (r₂ - r₁) → 8 * δ_rig ≤ r₂ - r₁ →
        0 < r_gap → 0 ≤ R_G → 0 ≤ M_v → 0 ≤ lam₁ → lam₁ < lam₂ →
        0 ≤ S_prev → 0 < V_cap → 0 ≤ lam_diag → 0 < lam_err →
        Real.sqrt (1 - Real.exp (-h)) * R_G ≤
          Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8 →
        (16 / ((N : ℝ) * (r₂ - r₁) ^ 2)) * S_prev * I_prev ≤ V_cap →
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 → (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
          ∀ {f₀ : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ},
            (∀ x : Fin N, Measurable fun g ↦ f₀ g x) →
            (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
              (∀ r : Fin K, r.val < k₀ → g₁ r = g₂ r) → f₀ g₁ = f₀ g₂) →
            (∀ g x, 0 ≤ f₀ g x ∧ f₀ g x ≤ M_v) →
            let δ : ℝ := 1 - Real.exp (-h)
            let z₀ : ℝ := semicircleClassicalLocation N i.rev
            let w := r₂ - r₁
            let φ := smoothBump z₀ r₁ r₂
            let z (g : Fin K → Fin N × Fin N → ℝ) (m : ℕ) :=
              dysonChain δ (extendNoise g) x₀ (k₀ + m)
            let v g m := dysonProp
              (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ f₀ g
            let q₁ : (Fin K → Fin N × Fin N → ℝ) → ℕ → Fin N → ℝ :=
              fun g m x ↦ max (v g m x - lam₁) 0
            let q₂ : (Fin K → Fin N × Fin N → ℝ) → ℕ → Fin N → ℝ :=
              fun g m x ↦ max (v g m x - lam₂) 0
            let S₃ : (Fin K → Fin N × Fin N → ℝ) → ℕ → Finset (Fin N) :=
              fun g m ↦ Finset.univ.filter (fun x : Fin N ↦ |z g m x - z₀| ≤ r₂ + w)
            let B_det : ℝ :=
              5 + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
            let Rem_step : ℝ :=
              (N : ℝ) * (4 * (2 * M_v * M_v + 2 * M_v ^ 2) * (h / r_gap ^ 2) ^ 2 +
                M_v ^ 2 * ((4 / w) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
                    h ^ 2 * (5 / 2 + 2 / r_gap)) +
                  (38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
                    h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
                  (300 / w ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
                2 * (4 / w) * (2 * M_v) * M_v * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2)
            let C_step : ℝ :=
              (C_tr + 16 + 64 / κ' ^ 2) / w +
                4 * E1_q_cap / ((N : ℝ) * w ^ 2 * (lam₂ - lam₁))
            ∃ Bad : Set (Fin K → Fin N × Fin N → ℝ),
              (dysonChainMeasure N K).real Bad ≤
                2 * Real.exp (-(lam_diag ^ 2) / (2 * V_cap)) +
                  ((L : ℝ) * h ^ 2 * (((38 / w ^ 2) * M_v ^ 2) ^ 2 / 2 +
                    8 * (N : ℝ) ^ 2 * ((4 / w) * M_v ^ 2 / r_gap) ^ 2)) / lam_err ^ 2 ∧
              ∀ g, g ∉ Bad →
                dysonGoodTraj k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g →
                (∀ m < L, ∑ y : Fin N, polyWeight z₀ d (z g m y) * q₁ g m y ≤ E1_q_cap) →
                (∀ m < L, ∑ x ∈ S₃ g m, q₁ g m x ^ 2 ≤ S_prev) →
                (∑ m ∈ Finset.range L, h * ∑ x ∈ S₃ g m, q₁ g m x ^ 2) ≤ I_prev →
                ∀ s n, s ≤ n → n ≤ L →
                  ((∑ x : Fin N, φ (z g n x) ^ 2 * q₂ g n x ^ 2) -
                    ∑ x : Fin N, φ (z g s x) ^ 2 * q₂ g s x ^ 2) +
                    (1 / 2 : ℝ) * ∑ m ∈ Finset.Ico s n, h *
                      (∑ x : Fin N, ∑ y : Fin N, dysonRate (z g m) x y *
                        (φ (z g m x) * q₂ g m x - φ (z g m y) * q₂ g m y) ^ 2) ≤
                    C_step * ∑ m ∈ Finset.Ico s n, h * (∑ x ∈ S₃ g m, q₁ g m x ^ 2) +
                      2 * lam_diag + 4 * lam_err + (L : ℝ) * Rem_step := by
  obtain ⟨C_tr, hCtr_pos, N_tr, hN_tr, hdrift⟩ := smoothBump_drift_trunc_le hκ'
  refine ⟨C_tr, hCtr_pos, max N_tr (Nat.ceil (32 / κ') + 1), le_trans hN_tr (le_max_left _ _), ?_⟩
  intro N K k₀ L hN hkL h δ_rig r₁ r₂ d r_gap R_G M_v lam₁ lam₂ E1_q_cap S_prev I_prev V_cap
    lam_diag lam_err hh0 hh1 hδ0 hδκ hr1 hr12 hr3d hr3κ hNw hδw hr hRG hMv hlam1 hlam12
    hSprev hV hlam_d hlam_e hsmall hV_ge x₀ i hi1 hi2 f₀ hf₀_meas hf₀_adapt hf₀_bd
    δ z₀ w φ z v q₁ q₂ S₃ B_det Rem_step C_step
  have hN_tr' : N_tr ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans hN_tr hN_tr'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hκN32 : 32 ≤ κ' * (N : ℝ) := by
    have h1 : (Nat.ceil (32 / κ') : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le (le_trans (le_max_right _ _) hN)
    linarith only [(div_le_iff₀ hκ'.1).mp (le_trans (Nat.le_ceil _) h1)]
  have hw_pos : 0 < w := by dsimp only [w]; linarith only [hr12]
  have hΔlam : 0 < lam₂ - lam₁ := by linarith only [hlam12]
  obtain ⟨hφ1, hφ2, hφ'bd, hφ''bd, hφ''lip⟩ := smoothBump_sq_c21 (z₀ := z₀) hr1 hr12
  have hφ0 : ∀ u, |φ u ^ 2| ≤ 1 := fun u ↦ by
    have hm := smoothBump_mem_Icc z₀ r₁ r₂ u
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [hm.1, hm.2]
  obtain ⟨hΦd, hΦlip⟩ := hasDerivAt_max_sub_sq lam₂
  have hq2_le_Mv : ∀ u ∈ Set.Icc (0 : ℝ) M_v, max (u - lam₂) 0 ≤ M_v := fun u hu ↦
    max_le (by linarith only [hu.2, hlam1, hlam12]) hMv
  obtain ⟨Bad, hBad_prob, hBad_good⟩ := prob_step_expansion_martingales_compl_le hN1 hkL hh0 hh1
    hr hRG (by positivity : (0 : ℝ) ≤ 4 / w) (by positivity : (0 : ℝ) ≤ 38 / w ^ 2)
    (by positivity : (0 : ℝ) ≤ 300 / w ^ 3) (sq_nonneg M_v) (by positivity : (0 : ℝ) ≤ 2 * M_v)
    (by norm_num : (0 : ℝ) ≤ 2) hMv hV hlam_d hlam_e hsmall x₀
    hf₀_meas hf₀_adapt (fun g x ↦ hf₀_bd g x)
    (fun g x ↦ by rw [abs_of_nonneg (hf₀_bd g x).1]; exact (hf₀_bd g x).2)
    hφ0 hφ1 hφ2 hφ'bd hφ''bd hφ''lip
    (((measurable_id.sub_const lam₂).max measurable_const).pow_const 2)
    (fun u _ ↦ (hΦd u).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _) (hq2_le_Mv u hu) 2)
    (fun u hu ↦ by
      rw [abs_of_nonneg (mul_nonneg zero_le_two (le_max_right _ _))]
      linarith only [hq2_le_Mv u hu])
    (fun u₁ _ u₂ _ ↦ hΦlip u₁ u₂)
  refine ⟨Bad, hBad_prob, fun g hg htraj hE1_all hS_all hI_le s n hsn hnL ↦ ?_⟩
  rw [dysonGoodTraj_def] at htraj
  obtain ⟨hgap_all, hedge_all, hrig_all, hH_all⟩ := htraj
  obtain ⟨M, S_err, hM0, hS0, hS_bd, hM_bd, hstep_exp⟩ := hBad_good g hg
    (fun m hm ↦ hgap_all m (Nat.le_of_lt hm)) (fun m hm ↦ hedge_all m (Nat.le_of_lt hm)) hH_all
  let X : ℕ → ℝ := fun k ↦ ∑ x : Fin N, φ (z g k x) ^ 2 * q₂ g k x ^ 2
  let Dir : ℕ → ℝ := fun m ↦ ∑ x : Fin N, ∑ y : Fin N,
    dysonRate (z g m) x y * (φ (z g m x) * q₂ g m x - φ (z g m y) * q₂ g m y) ^ 2
  let D : ℕ → ℝ := fun m ↦ ∑ x : Fin N,
    (φ (z g m x) ^ 2 * (2 * q₂ g m x) * (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x +
      (-(1 / 2 : ℝ) * z g m x +
        (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z g m x - z g m y)⁻¹) *
        (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x)) * q₂ g m x ^ 2 +
      (1 / (2 * (N : ℝ))) *
        (2 * smoothBumpDeriv z₀ r₁ r₂ (z g m x) ^ 2 +
          2 * φ (z g m x) * smoothBumpDeriv2 z₀ r₁ r₂ (z g m x)) * q₂ g m x ^ 2)
  have hstep_exp' : ∀ m < L,
      |(X (m + 1) - X m) - (h * D m + (M (m + 1) - M m) + (S_err (m + 1) - S_err m))| ≤
        Rem_step := fun m hm ↦ hstep_exp m hm
  have hq2_le_q1 : ∀ m x, q₂ g m x ≤ q₁ g m x := fun m x ↦
    max_le_max_right 0 (by linarith only [hlam12])
  have hQ_all : ∀ k ≤ L,
      (∑ m ∈ Finset.range k, (h / (N : ℝ)) * ∑ x : Fin N,
        (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * q₂ g m x ^ 2) ^ 2) ≤
        V_cap := fun k hk ↦ by
    have hpt_m : ∀ m < L, (h / (N : ℝ)) * ∑ x : Fin N,
        (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * q₂ g m x ^ 2) ^ 2 ≤
        (16 / ((N : ℝ) * w ^ 2)) * S_prev * (h * ∑ x ∈ S₃ g m, q₁ g m x ^ 2) := fun m hm ↦ by
      have hsum_x : ∑ x : Fin N,
            (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * q₂ g m x ^ 2) ^ 2 ≤
          (16 / w ^ 2) * (∑ x ∈ S₃ g m, q₁ g m x ^ 2) ^ 2 := by
        have h1 : ∀ x : Fin N,
            (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * q₂ g m x ^ 2) ^ 2 ≤
              if x ∈ S₃ g m then (16 / w ^ 2) * (q₁ g m x ^ 2) ^ 2 else 0 := fun x ↦ by
          by_cases hx : x ∈ S₃ g m
          · simp only [hx, ↓reduceIte]
            have ha : |2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * q₂ g m x ^ 2| ≤
                (4 / w) * q₁ g m x ^ 2 := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg (q₂ g m x))]
              exact mul_le_mul (hφ'bd (z g m x))
                (pow_le_pow_left₀ (le_max_right _ _) (hq2_le_q1 m x) 2)
                (sq_nonneg _) (by positivity)
            calc (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * q₂ g m x ^ 2) ^ 2
                ≤ ((4 / w) * q₁ g m x ^ 2) ^ 2 := by
                  rw [← sq_abs (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) *
                    q₂ g m x ^ 2)]
                  exact pow_le_pow_left₀ (abs_nonneg _) ha 2
              _ = (16 / w ^ 2) * (q₁ g m x ^ 2) ^ 2 := by rw [mul_pow, div_pow]; norm_num
          · simp only [hx, ↓reduceIte]
            have hgt : r₂ ≤ |z g m x - z₀| := by
              simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
              linarith only [hx, hw_pos]
            have h0 : φ (z g m x) = 0 := smoothBump_of_le_abs hr12 hgt
            simp [h0]
        calc ∑ x : Fin N,
              (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * q₂ g m x ^ 2) ^ 2
            ≤ ∑ x : Fin N, if x ∈ S₃ g m then (16 / w ^ 2) * (q₁ g m x ^ 2) ^ 2 else 0 :=
              Finset.sum_le_sum fun x _ ↦ h1 x
          _ = ∑ x ∈ S₃ g m, (16 / w ^ 2) * (q₁ g m x ^ 2) ^ 2 := by
              rw [← Finset.sum_filter]; congr 1; ext x; simp
          _ = (16 / w ^ 2) * ∑ x ∈ S₃ g m, (q₁ g m x ^ 2) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ (16 / w ^ 2) * (∑ x ∈ S₃ g m, q₁ g m x ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (sum_sq_le_sq_sum_of_nonneg fun x _ ↦ sq_nonneg _) (by positivity)
      have hsq_le : (∑ x ∈ S₃ g m, q₁ g m x ^ 2) ^ 2 ≤ S_prev * ∑ x ∈ S₃ g m, q₁ g m x ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hS_all m hm)
          (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)
      calc (h / (N : ℝ)) * ∑ x : Fin N,
            (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * q₂ g m x ^ 2) ^ 2
          ≤ (h / (N : ℝ)) * ((16 / w ^ 2) * (S_prev * ∑ x ∈ S₃ g m, q₁ g m x ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (hsum_x.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))) (by positivity)
        _ = (16 / ((N : ℝ) * w ^ 2)) * S_prev * (h * ∑ x ∈ S₃ g m, q₁ g m x ^ 2) := by
            field_simp [hN_pos.ne', hw_pos.ne']
    calc ∑ m ∈ Finset.range k, (h / (N : ℝ)) * ∑ x : Fin N,
          (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * q₂ g m x ^ 2) ^ 2
        ≤ ∑ m ∈ Finset.range k,
            (16 / ((N : ℝ) * w ^ 2)) * S_prev * (h * ∑ x ∈ S₃ g m, q₁ g m x ^ 2) :=
          Finset.sum_le_sum fun m hm ↦ hpt_m m (lt_of_lt_of_le (Finset.mem_range.mp hm) hk)
      _ = (16 / ((N : ℝ) * w ^ 2)) * S_prev *
            ∑ m ∈ Finset.range k, h * ∑ x ∈ S₃ g m, q₁ g m x ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (16 / ((N : ℝ) * w ^ 2)) * S_prev *
            ∑ m ∈ Finset.range L, h * ∑ x ∈ S₃ g m, q₁ g m x ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
              fun m _ _ ↦ mul_nonneg hh0.le (Finset.sum_nonneg fun x _ ↦ sq_nonneg _))
            (by positivity)
      _ ≤ (16 / ((N : ℝ) * w ^ 2)) * S_prev * I_prev :=
          mul_le_mul_of_nonneg_left hI_le (by positivity)
      _ ≤ V_cap := hV_ge
  have hM_all : ∀ k ≤ L, |M k| ≤ lam_diag := fun k hk ↦ hM_bd k hk (hQ_all k hk)
  have hdrift_m : ∀ m < L, D m ≤ -(1 / 2 : ℝ) * Dir m + C_step * ∑ x ∈ S₃ g m, q₁ g m x ^ 2 :=
      fun m hm ↦ by
    have hsm : StrictMono (z g m) := fun a b hab ↦ by
      linarith only [hr, hgap_all m (Nat.le_of_lt hm) a b hab]
    have hgen : ∑ x : Fin N, φ (z g m x) ^ 2 * (2 * q₂ g m x) *
          (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x ≤
        -Dir m + ∑ x : Fin N, ∑ y : Fin N, dysonRate (z g m) x y *
          (φ (z g m x) - φ (z g m y)) ^ 2 * (q₂ g m x * q₂ g m y) := by
      have h1 := trunc_cutoff_dirichlet_le (dysonRate_symm (z g m)) (dysonRate_nonneg (z g m))
        (fun a ↦ φ (z g m a)) (v g m) lam₂
      have heq : ∑ x : Fin N, φ (z g m x) ^ 2 * (2 * q₂ g m x) *
            (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x =
          2 * ∑ x : Fin N, φ (z g m x) ^ 2 * q₂ g m x *
            (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [heq]; exact h1
    have hnonloc : ∑ x : Fin N, ∑ y : Fin N, dysonRate (z g m) x y *
          (φ (z g m x) - φ (z g m y)) ^ 2 * (q₂ g m x * q₂ g m y) ≤
        ((16 + 64 / κ' ^ 2) / w + 4 * E1_q_cap / ((N : ℝ) * w ^ 2 * (lam₂ - lam₁))) *
          ∑ x ∈ S₃ g m, q₁ g m x ^ 2 := by
      have hnl := smoothBump_trunc_nonlocal_le hκ' hκN32 hsm hδκ hr1 hr12
        (by linarith only [hw_pos] : r₂ < r₂ + w) hr3d hr3κ hNw hδw
        (hrig_all m (Nat.le_of_lt hm)) hi1 hi2 (v := v g m) hlam12
      rw [show r₂ + w - r₂ = w by ring] at hnl
      refine hnl.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ ↦ sq_nonneg _))
      refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
      linarith only [hE1_all m hm]
    have hsing := hdrift N hN_tr' (z g m) hsm (hedge_all m (Nat.le_of_lt hm)) δ_rig r₁ r₂ hδ0 hδκ
      hr1 hr12 hr3κ hNw hδw (hrig_all m (Nat.le_of_lt hm)) i hi1 hi2 (q₂ g m)
      (fun a ↦ le_max_right _ _)
    have hq2_sum : ∑ x ∈ S₃ g m, q₂ g m x ^ 2 ≤ ∑ x ∈ S₃ g m, q₁ g m x ^ 2 :=
      Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ (le_max_right _ _) (hq2_le_q1 m x) 2
    have hD_split : D m =
        (∑ x : Fin N, φ (z g m x) ^ 2 * (2 * q₂ g m x) *
          (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x) +
        (∑ x : Fin N, ((-(1 / 2 : ℝ) * z g m x +
            (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z g m x - z g m y)⁻¹) *
            (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x)) * q₂ g m x ^ 2 +
          (1 / (2 * (N : ℝ))) *
            (2 * smoothBumpDeriv z₀ r₁ r₂ (z g m x) ^ 2 +
              2 * φ (z g m x) * smoothBumpDeriv2 z₀ r₁ r₂ (z g m x)) * q₂ g m x ^ 2)) := by
      dsimp only [D]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hmul_q : (C_tr / w) * ∑ x ∈ S₃ g m, q₂ g m x ^ 2 ≤
        (C_tr / w) * ∑ x ∈ S₃ g m, q₁ g m x ^ 2 :=
      mul_le_mul_of_nonneg_left hq2_sum (by positivity)
    rw [hD_split]; dsimp only [C_step]
    have hc_eq : ((16 + 64 / κ' ^ 2) / w + 4 * E1_q_cap / ((N : ℝ) * w ^ 2 * (lam₂ - lam₁))) *
          ∑ x ∈ S₃ g m, q₁ g m x ^ 2 + (C_tr / w) * ∑ x ∈ S₃ g m, q₁ g m x ^ 2 =
        ((C_tr + 16 + 64 / κ' ^ 2) / w + 4 * E1_q_cap / ((N : ℝ) * w ^ 2 * (lam₂ - lam₁))) *
          ∑ x ∈ S₃ g m, q₁ g m x ^ 2 := by ring
    linarith only [hgen, hnonloc, hsing, hmul_q, hc_eq]
  have hstep_sum : ∀ m ∈ Finset.Ico s n,
      (X (m + 1) - X m) + (1 / 2 : ℝ) * (h * Dir m) ≤
        C_step * (h * ∑ x ∈ S₃ g m, q₁ g m x ^ 2) +
          (M (m + 1) - M m) + (S_err (m + 1) - S_err m) + Rem_step := fun m hm ↦ by
    have hmL : m < L := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hnL
    have h1 := (abs_le.mp (hstep_exp' m hmL)).2
    have h2 := mul_le_mul_of_nonneg_left (hdrift_m m hmL) hh0.le
    linarith only [h1, h2]
  have hsum := Finset.sum_le_sum hstep_sum
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  rw [← Finset.mul_sum (Finset.Ico s n) (fun m ↦ h * Dir m) (1 / 2 : ℝ),
    ← Finset.mul_sum (Finset.Ico s n) (fun m ↦ h * ∑ x ∈ S₃ g m, q₁ g m x ^ 2) C_step] at hsum
  rw [sum_Ico_sub_succ X hsn, sum_Ico_sub_succ M hsn, sum_Ico_sub_succ S_err hsn] at hsum
  have hM_diff : M n - M s ≤ 2 * lam_diag := by
    have h1 := abs_le.mp (hM_all n hnL); have h2 := abs_le.mp (hM_all s (le_trans hsn hnL))
    linarith only [h1.2, h2.1]
  have hS_diff : S_err n - S_err s ≤ 4 * lam_err := by
    have h1 := abs_le.mp (hS_bd n hnL); have h2 := abs_le.mp (hS_bd s (le_trans hsn hnL))
    linarith only [h1.2, h2.1]
  have hRem_nn : 0 ≤ Rem_step := by dsimp only [Rem_step, B_det]; positivity
  have hcard_le : ((n - s : ℕ) : ℝ) * Rem_step ≤ (L : ℝ) * Rem_step :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hRem_nn
  dsimp only [X, Dir] at hsum
  linarith only [hsum, hM_diff, hS_diff, hcard_le]

end TruncCaccioppoli

/-! ### Section 3: High-probability localized Moser logarithmic Dirichlet bound -/

section MoserLogDirichlet

private lemma hasDerivAt_neg_log_add {ε : ℝ} (hε : 0 < ε) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x : ℝ ↦ -Real.log (x + ε) + Real.log (1 + ε)) (-(u + ε)⁻¹) u := by
  have hpos : u + ε ≠ 0 := by linarith only [hε, hu]
  have h1 : HasDerivAt (fun x : ℝ ↦ x + ε) 1 u := (hasDerivAt_id u).add_const ε
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (x + ε)) (1 / (u + ε)) u := by
    simpa only [one_div] using h1.log hpos
  have h3 := h2.neg.add_const (Real.log (1 + ε))
  simpa only [one_div, Pi.neg_apply] using h3

/-- High-probability localized Moser logarithmic Dirichlet integral bound for `0 ≤ v ≤ 1` along
`dysonChain` and `dysonProp`. -/
theorem prob_moser_log_dirichlet_compl_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C_mos > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (N K k₀ L : ℕ), N₀ ≤ N → ∀ (hkL : k₀ + L ≤ K),
      ∀ {h δ_rig r₁ r₂ ε r_gap R_G V_cap lam_diag lam_err : ℝ},
        0 < h → h ≤ 1 / 2 → 0 ≤ δ_rig → δ_rig ≤ κ' / 32 →
        0 < r₁ → r₁ < r₂ → r₂ + (r₂ - r₁) ≤ κ' / 16 →
        1 ≤ (N : ℝ) * (r₂ - r₁) → 8 * δ_rig ≤ r₂ - r₁ →
        0 < ε → ε ≤ 1 → 0 < r_gap → 0 ≤ R_G →
        0 < V_cap → 0 ≤ lam_diag → 0 < lam_err →
        Real.sqrt (1 - Real.exp (-h)) * R_G ≤
          Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8 →
        80 * ((L : ℝ) * h) * (r₂ / (r₂ - r₁) ^ 2) * (Real.log (2 / ε)) ^ 2 ≤ V_cap →
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 → (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
          ∀ {f₀ : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ},
            (∀ x : Fin N, Measurable fun g ↦ f₀ g x) →
            (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
              (∀ r : Fin K, r.val < k₀ → g₁ r = g₂ r) → f₀ g₁ = f₀ g₂) →
            (∀ g x, 0 ≤ f₀ g x ∧ f₀ g x ≤ 1) →
            let δ : ℝ := 1 - Real.exp (-h)
            let z₀ : ℝ := semicircleClassicalLocation N i.rev
            let w := r₂ - r₁
            let φ := smoothBump z₀ r₁ r₂
            let z (g : Fin K → Fin N × Fin N → ℝ) (m : ℕ) :=
              dysonChain δ (extendNoise g) x₀ (k₀ + m)
            let v g m := dysonProp
              (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h k₀ (k₀ + m) *ᵥ f₀ g
            let L_ε : ℝ := Real.log (2 / ε)
            let B_det : ℝ :=
              5 + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
            let Rem_step : ℝ :=
              (N : ℝ) * (4 * ((1 / ε) * 1 + (1 / ε ^ 2) * 1 ^ 2) * (h / r_gap ^ 2) ^ 2 +
                L_ε * ((4 / w) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
                    h ^ 2 * (5 / 2 + 2 / r_gap)) +
                  (38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
                    h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
                  (300 / w ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
                2 * (4 / w) * (1 / ε) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2)
            ∃ Bad : Set (Fin K → Fin N × Fin N → ℝ),
              (dysonChainMeasure N K).real Bad ≤
                2 * Real.exp (-(lam_diag ^ 2) / (2 * V_cap)) +
                  ((L : ℝ) * h ^ 2 * (((38 / w ^ 2) * L_ε) ^ 2 / 2 +
                    8 * (N : ℝ) ^ 2 * ((4 / w) * L_ε / r_gap) ^ 2)) / lam_err ^ 2 ∧
              ∀ g, g ∉ Bad →
                dysonGoodTraj k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g →
                ∑ m ∈ Finset.range L, h *
                    (∑ x : Fin N, ∑ y : Fin N, dysonRate (z g m) x y *
                      (φ (z g m x) * Real.sqrt ((v g m y + ε) / (v g m x + ε)) -
                        φ (z g m y) * Real.sqrt ((v g m x + ε) / (v g m y + ε))) ^ 2) ≤
                  20 * (N : ℝ) * r₂ * L_ε +
                    4 * C_mos * ((L : ℝ) * h) * ((N : ℝ) * r₂ / w) * (1 + L_ε) +
                    4 * lam_diag + 8 * lam_err + 4 * (L : ℝ) * Rem_step := by
  obtain ⟨C_m, hCm_pos, N_m, hN_m, hdrift⟩ := smoothBump_drift_moser_le hκ'
  set C_mos : ℝ := C_m + 5 * (16 + 64 / κ' ^ 2)
  have hCmos_pos : 0 < C_mos := by
    have hκ'_pos : 0 < κ' := hκ'.1
    dsimp only [C_mos]; positivity
  refine ⟨C_mos, hCmos_pos, max N_m (Nat.ceil (32 / κ') + 1),
    le_trans hN_m (le_max_left _ _), ?_⟩
  intro N K k₀ L hN hkL h δ_rig r₁ r₂ ε r_gap R_G V_cap lam_diag lam_err
    hh0 hh1 hδ0 hδκ hr1 hr12 hr3κ hNw hδw hε0 hε1 hr hRG hV hlam_d hlam_e hsmall hV_ge
    x₀ i hi1 hi2 f₀ hf₀_meas hf₀_adapt hf₀_bd δ z₀ w φ z v L_ε B_det Rem_step
  have hN_m' : N_m ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans hN_m hN_m'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hκN32 : 32 ≤ κ' * (N : ℝ) := by
    have h1 : (Nat.ceil (32 / κ') : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le (le_trans (le_max_right _ _) hN)
    linarith only [(div_le_iff₀ hκ'.1).mp (le_trans (Nat.le_ceil _) h1)]
  have hw_pos : 0 < w := by dsimp only [w]; linarith only [hr12]
  have hr2_pos : 0 < r₂ := lt_trans hr1 hr12
  have hLε_nn : 0 ≤ L_ε := by
    dsimp only [L_ε]; exact Real.log_nonneg ((one_le_div hε0).mpr (by linarith only [hε1]))
  obtain ⟨hφ1, hφ2, hφ'bd, hφ''bd, hφ''lip⟩ := smoothBump_sq_c21 (z₀ := z₀) hr1 hr12
  have hφ0 : ∀ x, |φ x ^ 2| ≤ 1 := fun x ↦ by
    have hm := smoothBump_mem_Icc z₀ r₁ r₂ x
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [hm.1, hm.2]
  let Φ : ℝ → ℝ := fun x ↦ -Real.log (x + ε) + Real.log (1 + ε)
  have hΦ_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Φ x ∧ Φ x ≤ L_ε := fun x hx ↦ by
    dsimp only [Φ, L_ε]
    have h1 : Real.log (x + ε) ≤ Real.log (1 + ε) :=
      Real.log_le_log (by linarith only [hx.1, hε0]) (by linarith only [hx.2])
    have h2 : Real.log (1 + ε) ≤ Real.log 2 :=
      Real.log_le_log (by linarith only [hε0]) (by linarith only [hε1])
    have h3 : Real.log ε ≤ Real.log (x + ε) :=
      Real.log_le_log hε0 (by linarith only [hx.1])
    rw [Real.log_div two_ne_zero hε0.ne']
    exact ⟨by linarith only [h1], by linarith only [h2, h3]⟩
  obtain ⟨Bad, hBad_prob, hBad_good⟩ := prob_step_expansion_martingales_compl_le hN1 hkL hh0 hh1
    hr hRG (by positivity : (0 : ℝ) ≤ 4 / w) (by positivity : (0 : ℝ) ≤ 38 / w ^ 2)
    (by positivity : (0 : ℝ) ≤ 300 / w ^ 3) hLε_nn (by positivity : (0 : ℝ) ≤ 1 / ε)
    (by positivity : (0 : ℝ) ≤ 1 / ε ^ 2) zero_le_one hV hlam_d hlam_e hsmall x₀
    hf₀_meas hf₀_adapt (fun g x ↦ hf₀_bd g x)
    (fun g x ↦ by rw [abs_of_nonneg (hf₀_bd g x).1]; exact (hf₀_bd g x).2)
    hφ0 hφ1 hφ2 hφ'bd hφ''bd hφ''lip
    (((measurable_id.add_const ε).log.neg).add_const (Real.log (1 + ε)))
    (fun x hx ↦ (hasDerivAt_neg_log_add hε0 hx.1).hasDerivWithinAt)
    (fun x hx ↦ by
      dsimp only [id, Pi.neg_apply]
      rw [abs_of_nonneg (hΦ_mem x hx).1]; exact (hΦ_mem x hx).2)
    (fun x hx ↦ by
      rw [abs_neg, abs_inv, abs_of_pos (by linarith only [hx.1, hε0]), one_div]
      exact inv_anti₀ hε0 (by linarith only [hx.1]))
    (fun x₁ hx₁ x₂ hx₂ ↦ by
      have hp1 : 0 < x₁ + ε := by linarith only [hx₁.1, hε0]
      have hp2 : 0 < x₂ + ε := by linarith only [hx₂.1, hε0]
      have hdiff : -(x₁ + ε)⁻¹ - -(x₂ + ε)⁻¹ = (x₁ - x₂) / ((x₁ + ε) * (x₂ + ε)) := by
        field_simp [hp1.ne', hp2.ne']; ring
      rw [hdiff, abs_div, abs_of_pos (mul_pos hp1 hp2), div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by
          rw [one_div]
          exact inv_anti₀ (sq_pos_of_pos hε0) (by nlinarith only [hx₁.1, hx₂.1, hε0]))
        (abs_nonneg _))
  refine ⟨Bad, hBad_prob, fun g hg htraj ↦ ?_⟩
  rw [dysonGoodTraj_def] at htraj
  obtain ⟨hgap_all, hedge_all, hrig_all, hH_all⟩ := htraj
  obtain ⟨M, S_err, hM0, hS0, hS_bd, hM_bd, hstep_exp⟩ := hBad_good g hg
    (fun m hm ↦ hgap_all m (Nat.le_of_lt hm)) (fun m hm ↦ hedge_all m (Nat.le_of_lt hm)) hH_all
  let X : ℕ → ℝ := fun k ↦ ∑ x : Fin N, φ (z g k x) ^ 2 * Φ (v g k x)
  let DirLog : ℕ → ℝ := fun m ↦ ∑ x : Fin N, ∑ y : Fin N, dysonRate (z g m) x y *
    (φ (z g m x) * Real.sqrt ((v g m y + ε) / (v g m x + ε)) -
      φ (z g m y) * Real.sqrt ((v g m x + ε) / (v g m y + ε))) ^ 2
  let D : ℕ → ℝ := fun m ↦ ∑ x : Fin N,
    (φ (z g m x) ^ 2 * (-(v g m x + ε)⁻¹) * (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x +
      (-(1 / 2 : ℝ) * z g m x +
        (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z g m x - z g m y)⁻¹) *
        (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x)) * Φ (v g m x) +
      (1 / (2 * (N : ℝ))) *
        (2 * smoothBumpDeriv z₀ r₁ r₂ (z g m x) ^ 2 +
          2 * φ (z g m x) * smoothBumpDeriv2 z₀ r₁ r₂ (z g m x)) * Φ (v g m x))
  have hstep_exp' : ∀ m < L,
      |(X (m + 1) - X m) - (h * D m + (M (m + 1) - M m) + (S_err (m + 1) - S_err m))| ≤
        Rem_step := fun m hm ↦ hstep_exp m hm
  have hv_mem : ∀ m x, 0 ≤ v g m x ∧ v g m x ≤ 1 := fun m x ↦
    (dysonProp_mulVec_mem_Icc_and_abs_le hh0.le (fun _ a b ↦ dysonRate_nonneg _ a b)
      k₀ (k₀ + m) (fun a ↦ hf₀_bd g a)
      (fun a ↦ by rw [abs_of_nonneg (hf₀_bd g a).1]; exact (hf₀_bd g a).2) x).1
  have hcard_S2 : ∀ m ≤ L,
      ((Finset.univ.filter (fun x : Fin N ↦ |z g m x - z₀| ≤ r₂)).card : ℝ) ≤
        5 * (N : ℝ) * r₂ := fun m hm ↦ by
    have hsm : StrictMono (z g m) := fun a b hab ↦ by linarith only [hr, hgap_all m hm a b hab]
    exact smoothBump_support_card_le hκ' hκN32 hsm.monotone hδκ (by linarith only [hr3κ, hw_pos])
      (by linarith only [hδw, hr1, hr12]) (by nlinarith only [hNw, hr1, hN_pos]) (hrig_all m hm)
      hi1 hi2
  have hQ_all : ∀ k ≤ L,
      (∑ m ∈ Finset.range k, (h / (N : ℝ)) * ∑ x : Fin N,
        (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * Φ (v g m x)) ^ 2) ≤
        V_cap := fun k hk ↦ by
    have hpt_m : ∀ m < L, (h / (N : ℝ)) * ∑ x : Fin N,
        (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * Φ (v g m x)) ^ 2 ≤
        80 * h * (r₂ / w ^ 2) * L_ε ^ 2 := fun m hm ↦ by
      let S₂m := Finset.univ.filter (fun x : Fin N ↦ |z g m x - z₀| ≤ r₂)
      have h1 : ∀ x : Fin N,
          (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * Φ (v g m x)) ^ 2 ≤
            if x ∈ S₂m then (16 / w ^ 2) * L_ε ^ 2 else 0 := fun x ↦ by
        by_cases hx : x ∈ S₂m
        · simp only [hx, ↓reduceIte]
          have ha : |2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * Φ (v g m x)| ≤
              (4 / w) * L_ε := by
            rw [abs_mul, abs_of_nonneg (hΦ_mem _ (hv_mem m x)).1]
            exact mul_le_mul (hφ'bd (z g m x)) (hΦ_mem _ (hv_mem m x)).2
              (hΦ_mem _ (hv_mem m x)).1 (by positivity)
          calc (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * Φ (v g m x)) ^ 2
              ≤ ((4 / w) * L_ε) ^ 2 := by
                rw [← sq_abs (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * Φ (v g m x))]
                exact pow_le_pow_left₀ (abs_nonneg _) ha 2
            _ = (16 / w ^ 2) * L_ε ^ 2 := by rw [mul_pow, div_pow]; norm_num
        · simp only [hx, ↓reduceIte]
          have hgt : r₂ ≤ |z g m x - z₀| := by
            simp only [S₂m, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
            exact hx.le
          have h0 : φ (z g m x) = 0 := smoothBump_of_le_abs hr12 hgt
          simp [h0]
      have hsum_x : ∑ x : Fin N,
          (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x) * Φ (v g m x)) ^ 2 ≤
            5 * (N : ℝ) * r₂ * ((16 / w ^ 2) * L_ε ^ 2) := by
        calc ∑ x : Fin N, _
            ≤ ∑ x : Fin N, if x ∈ S₂m then (16 / w ^ 2) * L_ε ^ 2 else 0 :=
              Finset.sum_le_sum fun x _ ↦ h1 x
          _ = (S₂m.card : ℝ) * ((16 / w ^ 2) * L_ε ^ 2) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
          _ ≤ (5 * (N : ℝ) * r₂) * ((16 / w ^ 2) * L_ε ^ 2) :=
              mul_le_mul_of_nonneg_right (hcard_S2 m (Nat.le_of_lt hm)) (by positivity)
      calc (h / (N : ℝ)) * ∑ x : Fin N, _
          ≤ (h / (N : ℝ)) * (5 * (N : ℝ) * r₂ * ((16 / w ^ 2) * L_ε ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_x (by positivity)
        _ = 80 * h * (r₂ / w ^ 2) * L_ε ^ 2 := by field_simp [hN_pos.ne', hw_pos.ne']; ring
    calc ∑ m ∈ Finset.range k, _
        ≤ ∑ _m ∈ Finset.range k, (80 * h * (r₂ / w ^ 2) * L_ε ^ 2) :=
          Finset.sum_le_sum fun m hm ↦ hpt_m m (lt_of_lt_of_le (Finset.mem_range.mp hm) hk)
      _ = (k : ℝ) * (80 * h * (r₂ / w ^ 2) * L_ε ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (80 * h * (r₂ / w ^ 2) * L_ε ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
      _ = 80 * ((L : ℝ) * h) * (r₂ / w ^ 2) * L_ε ^ 2 := by ring
      _ ≤ V_cap := hV_ge
  have hdrift_m : ∀ m < L,
      D m ≤ -(1 / 4 : ℝ) * DirLog m + C_mos * ((N : ℝ) * r₂ / w) * (1 + L_ε) := fun m hm ↦ by
    have hsm : StrictMono (z g m) := fun a b hab ↦ by
      linarith only [hr, hgap_all m (Nat.le_of_lt hm) a b hab]
    have hgen := moser_log_dirichlet_eq (dysonRate_symm (z g m)) (fun a ↦ φ (z g m a)) (v g m)
      hε0 (fun a ↦ (hv_mem m a).1)
    have hcut := smoothBump_cutoff_dirichlet_sum_le hκ' hκN32 hsm hδκ hr1 hr12
      (by linarith only [hr3κ, hw_pos]) hNw hδw (hrig_all m (Nat.le_of_lt hm)) hi1 hi2
    have hsing := hdrift N hN_m' (z g m) hsm (hedge_all m (Nat.le_of_lt hm)) δ_rig r₁ r₂
      hδ0 hδκ hr1 hr12 hr3κ hNw hδw (hrig_all m (Nat.le_of_lt hm)) i hi1 hi2
      (v g m) ε (fun a ↦ (hv_mem m a).1) (fun a ↦ (hv_mem m a).2) hε0 hε1
    have hD_split : D m =
        (∑ x : Fin N, φ (z g m x) ^ 2 * (-(v g m x + ε)⁻¹) *
          (dysonGenerator (dysonRate (z g m)) *ᵥ v g m) x) +
        (∑ x : Fin N,
          ((-(1 / 2 : ℝ) * z g m x +
            (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z g m x - z g m y)⁻¹) *
            (2 * φ (z g m x) * smoothBumpDeriv z₀ r₁ r₂ (z g m x)) * Φ (v g m x) +
          (1 / (2 * (N : ℝ))) *
            (2 * smoothBumpDeriv z₀ r₁ r₂ (z g m x) ^ 2 +
              2 * φ (z g m x) * smoothBumpDeriv2 z₀ r₁ r₂ (z g m x)) * Φ (v g m x))) := by
      dsimp only [D]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hcut_mul : (1 / 2 : ℝ) * (10 * (16 + 64 / κ' ^ 2) * (N : ℝ) * r₂ / w) ≤
        5 * (16 + 64 / κ' ^ 2) * ((N : ℝ) * r₂ / w) * (1 + L_ε) := by
      have hpos_t : 0 ≤ 5 * (16 + 64 / κ' ^ 2) * ((N : ℝ) * r₂ / w) := by
        have hκ'_pos : 0 < κ' := hκ'.1; positivity
      have heq : (1 / 2 : ℝ) * (10 * (16 + 64 / κ' ^ 2) * (N : ℝ) * r₂ / w) =
          5 * (16 + 64 / κ' ^ 2) * ((N : ℝ) * r₂ / w) := by ring
      rw [heq]; nlinarith only [hpos_t, hLε_nn]
    rw [hD_split, hgen]
    have hsum_c : C_m * ((N : ℝ) * r₂ / w) * (1 + L_ε) +
          5 * (16 + 64 / κ' ^ 2) * ((N : ℝ) * r₂ / w) * (1 + L_ε) =
        C_mos * ((N : ℝ) * r₂ / w) * (1 + L_ε) := by dsimp only [C_mos]; ring
    dsimp only [DirLog, L_ε, w] at hsing hcut hcut_mul hsum_c ⊢
    linarith only [hcut, hsing, hcut_mul, hsum_c]
  have hstep_sum : ∀ m ∈ Finset.Ico 0 L,
      (X (m + 1) - X m) + (1 / 4 : ℝ) * (h * DirLog m) ≤
        h * (C_mos * ((N : ℝ) * r₂ / w) * (1 + L_ε)) +
          (M (m + 1) - M m) + (S_err (m + 1) - S_err m) + Rem_step := fun m hm ↦ by
    have hmL : m < L := (Finset.mem_Ico.mp hm).2
    have h1 := (abs_le.mp (hstep_exp' m hmL)).2
    have h2 := mul_le_mul_of_nonneg_left (hdrift_m m hmL) hh0.le
    linarith only [h1, h2]
  have hsum := Finset.sum_le_sum hstep_sum
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    Nat.sub_zero, nsmul_eq_mul] at hsum
  rw [← Finset.mul_sum (Finset.Ico 0 L) (fun m ↦ h * DirLog m) (1 / 4 : ℝ)] at hsum
  rw [sum_Ico_sub_succ X (Nat.zero_le L), sum_Ico_sub_succ M (Nat.zero_le L),
    sum_Ico_sub_succ S_err (Nat.zero_le L), hM0, hS0, sub_zero, sub_zero] at hsum
  have hXL_nn : 0 ≤ X L :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (hΦ_mem _ (hv_mem L x)).1
  have hX0_le : X 0 ≤ 5 * (N : ℝ) * r₂ * L_ε := by
    let S₂0 := Finset.univ.filter (fun x : Fin N ↦ |z g 0 x - z₀| ≤ r₂)
    have h1 : ∀ x : Fin N, φ (z g 0 x) ^ 2 * Φ (v g 0 x) ≤ if x ∈ S₂0 then L_ε else 0 := fun x ↦ by
      by_cases hx : x ∈ S₂0
      · simp only [hx, ↓reduceIte]
        have hm := smoothBump_mem_Icc z₀ r₁ r₂ (z g 0 x)
        have hsq1 : φ (z g 0 x) ^ 2 ≤ 1 := by nlinarith only [hm.1, hm.2]
        exact (mul_le_mul hsq1 (hΦ_mem _ (hv_mem 0 x)).2
          (hΦ_mem _ (hv_mem 0 x)).1 zero_le_one).trans_eq (one_mul _)
      · simp only [hx, ↓reduceIte]
        have hgt : r₂ ≤ |z g 0 x - z₀| := by
          simp only [S₂0, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx; exact hx.le
        have h0 : φ (z g 0 x) = 0 := smoothBump_of_le_abs hr12 hgt
        simp [h0]
    calc X 0 ≤ ∑ x : Fin N, if x ∈ S₂0 then L_ε else 0 := Finset.sum_le_sum fun x _ ↦ h1 x
      _ = (S₂0.card : ℝ) * L_ε := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * (N : ℝ) * r₂) * L_ε := mul_le_mul_of_nonneg_right (hcard_S2 0 (Nat.zero_le L)) hLε_nn
  have hML : M L ≤ lam_diag := (abs_le.mp (hM_bd L le_rfl (hQ_all L le_rfl))).2
  have hSL : S_err L ≤ 2 * lam_err := (abs_le.mp (hS_bd L le_rfl)).2
  have hIco_eq : Finset.Ico 0 L = Finset.range L := by ext m; simp
  rw [hIco_eq] at hsum
  dsimp only [DirLog] at hsum
  linarith only [hsum, hXL_nn, hX0_le, hML, hSL,
    show (L : ℝ) * (h * (C_mos * ((N : ℝ) * r₂ / w) * (1 + L_ε))) =
      C_mos * ((L : ℝ) * h) * ((N : ℝ) * r₂ / w) * (1 + L_ε) by ring]

end MoserLogDirichlet

/-! ### Section 4: Two-phase De Giorgi `L² → L^∞` iteration -/

section DeGiorgiLinfty

/-- Dyadic De Giorgi start-time schedule `dgTime L k = ∑_{j < k} ⌊L / 2^{j+3}⌋`. -/
def dgTime (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => dgTime L k + L / 2 ^ (k + 3)

@[simp] theorem dgTime_zero (L : ℕ) : dgTime L 0 = 0 := rfl

@[simp] theorem dgTime_succ (L k : ℕ) : dgTime L (k + 1) = dgTime L k + L / 2 ^ (k + 3) := rfl

/-- `dgTime L` is monotone in the De Giorgi level `k`. -/
theorem dgTime_mono (L : ℕ) : Monotone (dgTime L) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

private lemma dgTime_mul_le (L k : ℕ) : 2 ^ (k + 2) * dgTime L k ≤ (2 ^ k - 1) * L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dgTime_succ, mul_add]
    have h1 : 2 ^ (k + 3) * dgTime L k = 2 * (2 ^ (k + 2) * dgTime L k) := by ring
    have h2 : 2 ^ (k + 3) * (L / 2 ^ (k + 3)) ≤ L := Nat.mul_div_le L (2 ^ (k + 3))
    have h3 : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    calc 2 ^ (k + 3) * dgTime L k + 2 ^ (k + 3) * (L / 2 ^ (k + 3))
        ≤ 2 * ((2 ^ k - 1) * L) + L := by linarith only [h1, ih, h2]
      _ = (2 * (2 ^ k - 1) + 1) * L := by ring
      _ = (2 ^ (k + 1) - 1) * L := by rw [h3]

/-- Every De Giorgi start time satisfies `4 * dgTime L k ≤ L`. -/
theorem dgTime_le_quarter (L k : ℕ) : 4 * dgTime L k ≤ L := by
  have h1 := dgTime_mul_le L k
  have h2 : (2 ^ k - 1) * L ≤ 2 ^ k * L := Nat.mul_le_mul_right L (Nat.sub_le _ _)
  have h3 : 2 ^ (k + 2) * dgTime L k = 2 ^ k * (4 * dgTime L k) := by ring
  exact Nat.le_of_mul_le_mul_left (by linarith only [h1, h2, h3]) (by positivity : 0 < 2 ^ k)

/-- Lower bound on the De Giorgi step width `L / 2^{k+3}` whenever `2^{k+4} ≤ L`. -/
theorem dgTime_step_ge {L k : ℕ} (hL : 2 ^ (k + 4) ≤ L) :
    (L : ℝ) / (2 : ℝ) ^ (k + 4) ≤ ((L / 2 ^ (k + 3) : ℕ) : ℝ) := by
  have hpow_pos : 0 < 2 ^ (k + 3) := by positivity
  have hmod : L % 2 ^ (k + 3) < 2 ^ (k + 3) := Nat.mod_lt L hpow_pos
  have hdiv := Nat.div_add_mod L (2 ^ (k + 3))
  have hnat : L ≤ 2 * (2 ^ (k + 3) * (L / 2 ^ (k + 3))) := by
    have h2 : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by ring
    omega
  have hreal : (L : ℝ) ≤ (2 : ℝ) ^ (k + 4) * ((L / 2 ^ (k + 3) : ℕ) : ℝ) := by
    have hnat' : (L : ℝ) ≤ (2 * (2 ^ (k + 3) * (L / 2 ^ (k + 3))) : ℕ) := Nat.cast_le.mpr hnat
    push_cast at hnat'
    linarith only [hnat', show (2 : ℝ) * ((2 : ℝ) ^ (k + 3) * ((L / 2 ^ (k + 3) : ℕ) : ℝ)) =
      (2 : ℝ) ^ (k + 4) * ((L / 2 ^ (k + 3) : ℕ) : ℝ) by ring]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 4))).mpr (by linarith only [hreal])

/-- Lower bound `R_box ≤ (idxBall i R_box).card` for bulk centers `i`. -/
theorem idxBall_card_ge_of_bulk {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN4 : 4 ≤ κ' * (N : ℝ)) {i : Fin N}
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    {R_box : ℝ} (hR0 : 0 ≤ R_box) (hRκ : R_box ≤ (κ' / 2) * (N : ℝ)) :
    R_box ≤ ((idxBall i R_box).card : ℝ) := by
  let M : ℕ := Nat.floor R_box
  have hM_le : (M : ℝ) ≤ R_box := Nat.floor_le hR0
  have hR_lt : R_box < (M : ℝ) + 1 := Nat.lt_floor_add_one R_box
  have hiM : i.val + M < N := by
    have h1 : (i.val : ℝ) + (M : ℝ) < (N : ℝ) := by
      have hκN : (0 : ℝ) < (κ' / 2) * (N : ℝ) := by linarith only [hκN4]
      have hκ'_pos : 0 < κ' := hκ'.1
      linarith only [hi2, hM_le, hRκ, hκN, hκ'_pos]
    exact_mod_cast h1
  let f : Fin (M + 1) ↪ Fin N :=
    ⟨fun j ↦ ⟨i.val + j.val, by omega⟩, fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; dsimp only at this; omega)⟩
  have hsub : Finset.univ.map f ⊆ idxBall i R_box := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
    rw [mem_idxBall, idxDist_def]
    have hval : ((f j).val : ℝ) = (i.val : ℝ) + (j.val : ℝ) := by
      change ((i.val + j.val : ℕ) : ℝ) = _; push_cast; rfl
    rw [hval, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)).trans hM_le
  have hcard : M + 1 ≤ (idxBall i R_box).card := by
    simpa [Finset.card_map] using Finset.card_le_card hsub
  have hcard_r : (M : ℝ) + 1 ≤ ((idxBall i R_box).card : ℝ) := by exact_mod_cast hcard
  linarith only [hR_lt, hcard_r]

/-- Any site inside the spectral ball `|z x - γ_i| ≤ r` lies in `idxBall i (2 * N * r)` under
bulk rigidity. -/
theorem spectralBall_subset_idxBall {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_mono : Monotone z)
    {δ r : ℝ} (hδκ : δ ≤ κ' / 32) (hrκ : r ≤ κ' / 16) (hδr : δ ≤ r)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    {x : Fin N} (hx : |z x - semicircleClassicalLocation N i.rev| ≤ r) :
    x ∈ idxBall i (2 * (N : ℝ) * r) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hκ'.2]⟩
  have hκ2N4 : 4 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hκN32]
  have hN_pos : (0 : ℝ) < N := by nlinarith only [hκ'_pos, hκN32]
  have hrig2 : ∀ a : Fin N, ((κ' / 2) / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - (κ' / 2) / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ := fun a ha1 ha2 ↦
    hrig a (by linarith only [ha1]) (by linarith only [ha2])
  have hbx := smoothBump_mem_bulk hκ' (by linarith only [hκN32]) hz_mono hδκ hrκ hrig hi1 hi2 hx
  have hzi : |z i - semicircleClassicalLocation N i.rev| ≤ δ :=
    hrig i (by linarith only [hi1, hκN32]) (by linarith only [hi2, hκN32])
  have hzx_zi : |z x - z i| ≤ 2 * r := by
    have heq : z x - z i = (z x - semicircleClassicalLocation N i.rev) -
        (z i - semicircleClassicalLocation N i.rev) := by ring
    rw [heq]; linarith only [abs_sub (z x - semicircleClassicalLocation N i.rev)
      (z i - semicircleClassicalLocation N i.rev), hx, hzi, hδr]
  rw [mem_idxBall]
  by_cases hsep : 2 * (N : ℝ) * δ ≤ idxDist x i
  · have hbg := abs_sub_ge_idxDist_div_N hκ2_mem hκ2N4 hrig2
      (by linarith only [hbx.1, hκN32]) (by linarith only [hbx.2, hκN32])
      (by linarith only [hi1, hκN32]) (by linarith only [hi2, hκN32]) hsep
    exact ((div_le_iff₀ hN_pos).mp (hbg.trans hzx_zi)).trans_eq (by ring)
  · push Not at hsep; nlinarith only [hsep, hδr, hN_pos]

/-- Under the two-phase De Giorgi hypotheses, every iterate `V k` (`k ≤ K_tot`) satisfies
`V k ≤ 1`. -/
theorem degiorgi_seq_le_one {V : ℕ → ℝ} {C₁ ρ η : ℝ} {K_tot : ℕ}
    (hV0 : ∀ k, 0 ≤ V k) (hC₁ : 1 ≤ C₁) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hS_lin : 3 * C₁ * (16 : ℝ) ^ K_tot * ρ ≤ 1)
    (hS_err : (3 * C₁ * (16 : ℝ) ^ K_tot) ^ 2 * (3 * η) ≤ 1)
    (hinit : V 0 ≤ (1 / (9 * C₁ ^ 2 * (16 : ℝ) ^ 4)) * (1 / 2 : ℝ))
    (hstep : ∀ k < K_tot,
      V (k + 1) ≤ C₁ * (16 : ℝ) ^ k * V k * Real.sqrt (V k) +
        C₁ * (16 : ℝ) ^ k * ρ * V k + η) :
    ∀ k ≤ K_tot, V k ≤ 1 := by
  intro k hk
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁]
  let ρ' : ℝ := 1 / (3 * C₁ * (16 : ℝ) ^ k)
  have hρ'_pos : 0 < ρ' := by dsimp only [ρ']; positivity
  have h16_le : (16 : ℝ) ^ k ≤ (16 : ℝ) ^ K_tot := pow_le_pow_right₀ (by norm_num) hk
  have hρ_le_ρ' : ρ ≤ ρ' := by
    dsimp only [ρ']; rw [le_div_iff₀ (by positivity)]
    have h1 : 3 * C₁ * (16 : ℝ) ^ k * ρ ≤ 3 * C₁ * (16 : ℝ) ^ K_tot * ρ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16_le (by positivity)) hρ.le
    linarith only [h1, hS_lin]
  have hS_err_k : (3 * C₁ * (16 : ℝ) ^ (k + 0)) ^ 2 * (3 * η) ≤ 1 := by
    simp only [Nat.add_zero]
    have h1 : (3 * C₁ * (16 : ℝ) ^ k) ^ 2 ≤ (3 * C₁ * (16 : ℝ) ^ K_tot) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h16_le (by positivity)) 2
    exact (mul_le_mul_of_nonneg_right h1 (by linarith only [hη])).trans hS_err
  have hK1 : (1 / (9 * C₁ ^ 2 * (16 : ℝ) ^ 4)) * (1 / (16 : ℝ) ^ 2) ^ k *
      (1 / 2 : ℝ) ^ (degiorgiExp k) ≤ ρ' ^ 2 := by
    have h1 : (1 / 2 : ℝ) ^ (degiorgiExp k) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (degiorgiExp_pos k).le
    have h2 : (1 / (9 * C₁ ^ 2 * (16 : ℝ) ^ 4)) * (1 / (16 : ℝ) ^ 2) ^ k ≤ ρ' ^ 2 := by
      dsimp only [ρ']
      have heq : (1 / (3 * C₁ * (16 : ℝ) ^ k)) ^ 2 =
          (1 / (9 * C₁ ^ 2)) * (1 / (16 : ℝ) ^ 2) ^ k := by
        rw [div_pow, one_pow, mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow]
        ring
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [sq_nonneg C₁])
    calc _ ≤ (1 / (9 * C₁ ^ 2 * (16 : ℝ) ^ 4)) * (1 / (16 : ℝ) ^ 2) ^ k * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ρ' ^ 2 := by linarith only [h2]
  have hres := degiorgi_two_phase_decay (V := V) (C₁ := C₁) (B := 16) (ρ := ρ') (η := η)
    (K₁ := k) (K₂ := 0) hV0 hC₁ (by norm_num) hρ'_pos hη
    (by simp only [Nat.add_zero]; dsimp only [ρ']; field_simp [hC₁_pos.ne']; exact le_rfl)
    hS_err_k hinit hK1 (fun m hm ↦ by
      have hm' : m < K_tot := lt_of_lt_of_le (by omega) hk
      have hst := hstep m hm'
      have hlin : C₁ * (16 : ℝ) ^ m * ρ * V m ≤ C₁ * (16 : ℝ) ^ m * ρ' * V m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ_le_ρ' (by positivity)) (hV0 m)
      linarith only [hst, hlin])
  simp only [Nat.add_zero, pow_zero, one_mul] at hres
  have hρ'1 : ρ' ^ 2 ≤ 1 := by
    have h1 : ρ' ≤ 1 := by
      dsimp only [ρ']; rw [div_le_one (by positivity)]
      have hp : (1 : ℝ) ≤ (16 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith only [hC₁, hp]
    nlinarith only [hρ'_pos, h1]
  have h3η1 : 3 * η ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (16 : ℝ) ^ K_tot := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ 3 * C₁ * (16 : ℝ) ^ K_tot := by nlinarith only [hC₁, h1]
    have hp : (1 : ℝ) ≤ (3 * C₁ * (16 : ℝ) ^ K_tot) ^ 2 := by nlinarith only [h3]
    nlinarith only [hS_err, hp, hη]
  exact hres.trans (max_le hρ'1 h3η1)

/-- Deterministic single-step De Giorgi Nash bound on `[s₁, L)`: converts the `L^∞_t L²_x` and
integrated Dirichlet bounds from Caccioppoli into the next-level `L²_t L²_x` integral bound. -/
theorem degiorgi_nash_step_det {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N s₁ L : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ))
    {h δ_rig r_inf r₁ r₂ r_prev R_min Δlam E_bd I_prev : ℝ}
    (hh0 : 0 < h) (hδκ : δ_rig ≤ κ' / 32) (hr_inf : 0 < r_inf) (hr_κ : r_inf ≤ κ' / 100)
    (hr12 : r₁ < r₂) (hr2_prev : r₂ ≤ r_prev) (hprev_le : r_prev ≤ 2 * r_inf)
    (hδr : δ_rig ≤ r_inf) (hR1 : 1 ≤ (N : ℝ) * r_inf)
    (hRmin1 : 1 ≤ R_min) (hRmin_le : R_min ≤ (N : ℝ) * r_inf)
    (hNδ : (N : ℝ) * δ_rig ≤ R_min) (hΔlam : 0 < Δlam) (hE : 0 ≤ E_bd) (hI : 0 ≤ I_prev)
    {i : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    {z v : ℕ → Fin N → ℝ} {lam₁ lam₂ : ℝ} (hlam : lam₂ - lam₁ = Δlam)
    (hsm : ∀ m ∈ Finset.Ico s₁ L, StrictMono (z m))
    (hrig : ∀ m ∈ Finset.Ico s₁ L,
      ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
        (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
        |z m a - semicircleClassicalLocation N a.rev| ≤ δ_rig)
    (hX_le : ∀ m ∈ Finset.Ico s₁ L,
      ∑ x : Fin N, smoothBump (semicircleClassicalLocation N i.rev) r₁ r₂ (z m x) ^ 2 *
        max (v m x - lam₂) 0 ^ 2 ≤ E_bd)
    (hDir_le : ∑ m ∈ Finset.Ico s₁ L, h *
      (∑ x : Fin N, ∑ y : Fin N, dysonRate (z m) x y *
        (smoothBump (semicircleClassicalLocation N i.rev) r₁ r₂ (z m x) * max (v m x - lam₂) 0 -
          smoothBump (semicircleClassicalLocation N i.rev) r₁ r₂ (z m y) *
            max (v m y - lam₂) 0) ^ 2) ≤ 2 * E_bd)
    (hI_le : ∑ m ∈ Finset.Ico s₁ L, h *
      (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦
        |z m x - semicircleClassicalLocation N i.rev| ≤ r_prev),
        max (v m x - lam₁) 0 ^ 2) ≤ I_prev) :
    let c_N : ℝ := bulkMinDensity κ' ^ 2 / 2
    let z₀ : ℝ := semicircleClassicalLocation N i.rev
    ∑ m ∈ Finset.Ico s₁ L, h *
      (∑ x : Fin N, smoothBump z₀ r₁ r₂ (z m x) ^ 2 * max (v m x - lam₂) 0 ^ 2) ≤
      Real.sqrt (40 / c_N) * (1 / Δlam) * E_bd * Real.sqrt (I_prev / (N : ℝ)) +
        (16 / c_N) * (R_min / (N : ℝ)) * E_bd := by
  intro c_N z₀
  have hκ'_pos : 0 < κ' := hκ'.1
  have hN_pos : (0 : ℝ) < N := by nlinarith only [hκ'_pos, hκN32]
  have hN_nat_pos : 0 < N := by exact_mod_cast hN_pos
  have hcN_pos : 0 < c_N := by
    dsimp only [c_N]; have := bulkMinDensity_pos hκ'; positivity
  have hRmin0 : 0 ≤ R_min := by linarith only [hRmin1]
  let R : ℝ := (N : ℝ) * r_inf
  let R_box : ℝ := 50 * R
  let φ := smoothBump z₀ r₁ r₂
  let g_m : ℕ → Fin N → ℝ := fun m x ↦ φ (z m x) * max (v m x - lam₂) 0
  let Dir_m : ℕ → ℝ := fun m ↦ ∑ x : Fin N, ∑ y : Fin N, dysonRate (z m) x y *
    (g_m m x - g_m m y) ^ 2
  let Q1_m : ℕ → ℝ := fun m ↦
    ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r_prev),
      max (v m x - lam₁) 0 ^ 2
  have hDir_nn : ∀ m, 0 ≤ Dir_m m := fun m ↦
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (dysonRate_nonneg _ x y) (sq_nonneg _)
  have hQ1_nn : ∀ m, 0 ≤ Q1_m m := fun m ↦ Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hpt : ∀ m ∈ Finset.Ico s₁ L,
      ∑ x : Fin N, g_m m x ^ 2 ≤
        Real.sqrt (20 / c_N) * (1 / Δlam) * Real.sqrt E_bd *
          (Real.sqrt (Q1_m m) * Real.sqrt (Dir_m m / (N : ℝ))) +
        (8 / c_N) * R_min * (Dir_m m / (N : ℝ)) := fun m hm ↦ by
    have hg_nn : ∀ x, 0 ≤ g_m m x := fun x ↦
      mul_nonneg (smoothBump_mem_Icc z₀ r₁ r₂ (z m x)).1 (le_max_right _ _)
    have hA_nn : 0 ≤ ∑ x : Fin N, g_m m x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · have hD0 : 0 ≤ Dir_m m := hDir_nn m
      rw [← hA0]; positivity
    · let S₂m := Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r_prev)
      have hg_zero_out : ∀ x, x ∉ S₂m → g_m m x = 0 := fun x hx ↦ by
        simp only [S₂m, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
        have hφ0 : φ (z m x) = 0 := smoothBump_of_le_abs hr12 (by linarith only [hx, hr2_prev])
        dsimp only [g_m]; rw [hφ0, zero_mul]
      have hS₂_sub : S₂m ⊆ idxBall i R_box := fun x hx ↦ by
        simp only [S₂m, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hx2 : |z m x - z₀| ≤ 2 * r_inf := le_trans hx hprev_le
        have h1 := spectralBall_subset_idxBall hκ' hκN32 (hsm m hm).monotone hδκ
          (by linarith only [hr_κ, hκ'_pos]) (by linarith only [hδr, hr_inf])
          (hrig m hm) hi1 hi2 hx2
        rw [mem_idxBall] at h1 ⊢
        dsimp only [R_box, R]; linarith only [h1, hR1]
      have htail : ∑ x ∈ Finset.univ \ idxBall i R_box, g_m m x ^ 2 ≤
          (∑ x : Fin N, g_m m x ^ 2) / 4 := by
        have h0 : ∑ x ∈ Finset.univ \ idxBall i R_box, g_m m x ^ 2 = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hnot : x ∉ S₂m := fun hmem ↦ (Finset.mem_sdiff.mp hx).2 (hS₂_sub hmem)
            rw [hg_zero_out x hnot, sq, zero_mul]
        rw [h0]; linarith only [hA_pos]
      have hcard_S2 : (S₂m.card : ℝ) ≤ 10 * R := by
        have hsub2 : S₂m ⊆ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf) := by
          intro x hx
          simp only [S₂m, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact le_trans hx hprev_le
        have hc := smoothBump_support_card_le hκ' hκN32 (hsm m hm).monotone hδκ
          (by linarith only [hr_κ, hκ'_pos] : 2 * r_inf ≤ κ' / 16)
          (by linarith only [hδr, hr_inf]) (by linarith only [hR1] : 1 ≤ (N : ℝ) * (2 * r_inf))
          (hrig m hm) hi1 hi2
        have hc_le : (S₂m.card : ℝ) ≤
            ((Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub2)
        dsimp only [R]; linarith only [hc_le, hc]
      have hS_sq : (∑ x : Fin N, g_m m x) ^ 2 ≤ (10 * R) * ∑ x : Fin N, g_m m x ^ 2 := by
        have hsum_eq : ∑ x : Fin N, g_m m x = ∑ x ∈ S₂m, (1 : ℝ) * g_m m x := by
          rw [← Finset.sum_subset (Finset.subset_univ S₂m) (fun x _ hx ↦ hg_zero_out x hx)]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hsum_eq]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S₂m (fun _ ↦ (1 : ℝ)) (fun x ↦ g_m m x)
        simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hsub_sq : ∑ x ∈ S₂m, g_m m x ^ 2 ≤ ∑ x : Fin N, g_m m x ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg _
        exact hcs.trans (mul_le_mul hcard_S2 hsub_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by linarith only [hR1]))
      have h4SA : 4 * (∑ x : Fin N, g_m m x) ^ 2 / (∑ x : Fin N, g_m m x ^ 2) ≤ 40 * R := by
        rw [div_le_iff₀ hA_pos]; linarith only [hS_sq]
      let ℓ_cut : ℕ := Nat.ceil (40 * R)
      have hL_cut : max (Nat.ceil (4 * (∑ x : Fin N, g_m m x) ^ 2 /
          (∑ x : Fin N, g_m m x ^ 2))) (Nat.ceil R_min) ≤ ℓ_cut :=
        max_le (Nat.ceil_mono h4SA)
          (Nat.ceil_mono (by dsimp only [R]; linarith only [hRmin_le, hR1]))
      have hL_card : max (Nat.ceil (4 * (∑ x : Fin N, g_m m x) ^ 2 /
          (∑ x : Fin N, g_m m x ^ 2))) (Nat.ceil R_min) + 1 ≤ (idxBall i R_box).card := by
        have hcard_ge : R_box ≤ ((idxBall i R_box).card : ℝ) :=
          idxBall_card_ge_of_bulk hκ' (by linarith only [hκN32]) hi2
            (by dsimp only [R_box, R]; linarith only [hR1])
            (by dsimp only [R_box, R]; nlinarith only [hr_κ, hN_pos])
        have hℓ_le : (ℓ_cut : ℝ) + 1 ≤ R_box := by
          have h1 : (ℓ_cut : ℝ) < 40 * R + 1 :=
            Nat.ceil_lt_add_one (by dsimp only [R]; linarith only [hR1])
          dsimp only [R_box]; linarith only [h1, hR1]
        have hlt_r : ((max (Nat.ceil (4 * (∑ x : Fin N, g_m m x) ^ 2 /
            (∑ x : Fin N, g_m m x ^ 2))) (Nat.ceil R_min) + 1 : ℕ) : ℝ) ≤
            ((idxBall i R_box).card : ℝ) := by
          have h1 : ((max (Nat.ceil (4 * (∑ x : Fin N, g_m m x) ^ 2 /
              (∑ x : Fin N, g_m m x ^ 2))) (Nat.ceil R_min) + 1 : ℕ) : ℝ) ≤ (ℓ_cut : ℝ) + 1 := by
            have hnat : max (Nat.ceil (4 * (∑ x : Fin N, g_m m x) ^ 2 /
                (∑ x : Fin N, g_m m x ^ 2))) (Nat.ceil R_min) + 1 ≤ ℓ_cut + 1 :=
              Nat.add_le_add_right hL_cut 1
            exact_mod_cast hnat
          linarith only [h1, hℓ_le, hcard_ge]
        exact_mod_cast hlt_r
      have hB_low : ∀ x ∈ idxBall i R_box, ∀ y ∈ idxBall i R_box, x ≠ y →
          idxDist x y ≤ (ℓ_cut : ℝ) →
          (N : ℝ) * c_N / (idxDist x y ^ 2 + R_min ^ 2) ≤ dysonRate (z m) x y :=
          fun x hx y hy hxy _ ↦ by
        have hbulk : ∀ a ∈ idxBall i R_box,
            (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 ∧
              (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := fun a ha ↦ by
          rw [mem_idxBall, idxDist_def] at ha
          have h1 := abs_le.mp ha
          have hR_le : R_box ≤ (κ' / 2) * (N : ℝ) := by
            dsimp only [R_box, R]; nlinarith only [hr_κ, hN_pos]
          exact ⟨by linarith only [h1.1, hi1, hR_le], by linarith only [h1.2, hi2, hR_le]⟩
        exact dysonRate_lower_of_rigidity hκ' (by linarith only [hκN32]) (by linarith only [hRmin1])
          hNδ (hsm m hm) (fun a ha1 ha2 ↦ hrig m hm a (by linarith only [ha1, hκN32])
            (by linarith only [ha2, hκN32])) hxy (hbulk x hx).1 (hbulk x hx).2
          (hbulk y hy).1 (hbulk y hy).2
      have hnash := nash_l2_le_add hN_nat_pos hg_nn hRmin1 hcN_pos hA_pos htail hL_cut hL_card
        (dysonRate_nonneg (z m)) hB_low
      have hS_le : ∑ x : Fin N, g_m m x ≤
          (1 / Δlam) * Real.sqrt (Q1_m m) * Real.sqrt E_bd := by
        have hsum_le : ∑ x : Fin N, g_m m x ≤
            (1 / Δlam) * ∑ x ∈ S₂m, max (v m x - lam₁) 0 * g_m m x := by
          rw [← Finset.sum_subset (Finset.subset_univ S₂m) (fun x _ hx ↦ hg_zero_out x hx),
            Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hv : lam₂ < v m x
          · have hq1 : Δlam ≤ max (v m x - lam₁) 0 :=
              le_trans (by linarith only [hv, hlam]) (le_max_left _ _)
            have hratio : 1 ≤ (1 / Δlam) * max (v m x - lam₁) 0 := by
              rw [one_div_mul_eq_div, one_le_div hΔlam]; exact hq1
            nlinarith only [hratio, hg_nn x]
          · have hq2 : max (v m x - lam₂) 0 = 0 := max_eq_right (by linarith only [hv])
            have hg0 : g_m m x = 0 := by dsimp only [g_m]; rw [hq2, mul_zero]
            rw [hg0, mul_zero, mul_zero]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S₂m
          (fun x ↦ max (v m x - lam₁) 0) (fun x ↦ g_m m x)
        have hprod_nn : 0 ≤ ∑ x ∈ S₂m, max (v m x - lam₁) 0 * g_m m x :=
          Finset.sum_nonneg fun x _ ↦ mul_nonneg (le_max_right _ _) (hg_nn x)
        have hA_le_E : ∑ x ∈ S₂m, g_m m x ^ 2 ≤ E_bd := by
          have hsub : ∑ x ∈ S₂m, g_m m x ^ 2 ≤ ∑ x : Fin N, g_m m x ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg _
          have hEq : ∑ x : Fin N, g_m m x ^ 2 =
              ∑ x : Fin N, φ (z m x) ^ 2 * max (v m x - lam₂) 0 ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ by dsimp only [g_m]; ring
          linarith only [hsub, hEq, hX_le m hm]
        have hsqrt : ∑ x ∈ S₂m, max (v m x - lam₁) 0 * g_m m x ≤
            Real.sqrt (Q1_m m) * Real.sqrt E_bd := by
          rw [← Real.sqrt_mul (hQ1_nn m), ← Real.sqrt_sq hprod_nn]
          exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left hA_le_E (hQ1_nn m)))
        exact hsum_le.trans (by
          calc (1 / Δlam) * ∑ x ∈ S₂m, max (v m x - lam₁) 0 * g_m m x
              ≤ (1 / Δlam) * (Real.sqrt (Q1_m m) * Real.sqrt E_bd) :=
                mul_le_mul_of_nonneg_left hsqrt (by positivity)
            _ = (1 / Δlam) * Real.sqrt (Q1_m m) * Real.sqrt E_bd := by ring)
      have h1 : Real.sqrt (20 / c_N) * (∑ x : Fin N, g_m m x) *
            Real.sqrt (Dir_m m / (N : ℝ)) ≤
          Real.sqrt (20 / c_N) * (1 / Δlam) * Real.sqrt E_bd *
            (Real.sqrt (Q1_m m) * Real.sqrt (Dir_m m / (N : ℝ))) := by
        calc Real.sqrt (20 / c_N) * (∑ x : Fin N, g_m m x) * Real.sqrt (Dir_m m / (N : ℝ))
            ≤ Real.sqrt (20 / c_N) * ((1 / Δlam) * Real.sqrt (Q1_m m) * Real.sqrt E_bd) *
                Real.sqrt (Dir_m m / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hS_le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
          _ = Real.sqrt (20 / c_N) * (1 / Δlam) * Real.sqrt E_bd *
                (Real.sqrt (Q1_m m) * Real.sqrt (Dir_m m / (N : ℝ))) := by ring
      dsimp only [Dir_m] at h1 ⊢
      linarith only [hnash, h1]
  have hsum := Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hpt m hm) hh0.le
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hcs_t : ∑ m ∈ Finset.Ico s₁ L,
      h * (Real.sqrt (Q1_m m) * Real.sqrt (Dir_m m / (N : ℝ))) ≤
      Real.sqrt I_prev * Real.sqrt (2 * E_bd / (N : ℝ)) := by
    have hrew : ∑ m ∈ Finset.Ico s₁ L,
        h * (Real.sqrt (Q1_m m) * Real.sqrt (Dir_m m / (N : ℝ))) =
        ∑ m ∈ Finset.Ico s₁ L, Real.sqrt (h * Q1_m m) * Real.sqrt (h * (Dir_m m / (N : ℝ))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Real.sqrt_mul hh0.le, Real.sqrt_mul hh0.le]
      calc h * (Real.sqrt (Q1_m m) * Real.sqrt (Dir_m m / (N : ℝ)))
          = (Real.sqrt h * Real.sqrt h) *
              (Real.sqrt (Q1_m m) * Real.sqrt (Dir_m m / (N : ℝ))) := by
              rw [Real.mul_self_sqrt hh0.le]
        _ = Real.sqrt h * Real.sqrt (Q1_m m) *
              (Real.sqrt h * Real.sqrt (Dir_m m / (N : ℝ))) := by
              ring
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico s₁ L)
      (fun m ↦ Real.sqrt (h * Q1_m m)) (fun m ↦ Real.sqrt (h * (Dir_m m / (N : ℝ))))
    have hsq1 : ∑ m ∈ Finset.Ico s₁ L, Real.sqrt (h * Q1_m m) ^ 2 ≤ I_prev := by
      have heq : ∑ m ∈ Finset.Ico s₁ L, Real.sqrt (h * Q1_m m) ^ 2 =
          ∑ m ∈ Finset.Ico s₁ L, h * Q1_m m :=
        Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (mul_nonneg hh0.le (hQ1_nn m))
      rw [heq]; exact hI_le
    have hsq2 : ∑ m ∈ Finset.Ico s₁ L, Real.sqrt (h * (Dir_m m / (N : ℝ))) ^ 2 ≤
        2 * E_bd / (N : ℝ) := by
      have heq : ∑ m ∈ Finset.Ico s₁ L, Real.sqrt (h * (Dir_m m / (N : ℝ))) ^ 2 =
          (∑ m ∈ Finset.Ico s₁ L, h * Dir_m m) / (N : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Real.sq_sqrt (mul_nonneg hh0.le (div_nonneg (hDir_nn m) hN_pos.le))]; ring
      rw [heq]; exact div_le_div_of_nonneg_right hDir_le hN_pos.le
    have hnn : 0 ≤ ∑ m ∈ Finset.Ico s₁ L,
        Real.sqrt (h * Q1_m m) * Real.sqrt (h * (Dir_m m / (N : ℝ))) :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_mul hI, ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul hsq1 hsq2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hI))
  have hterm1 : ∑ m ∈ Finset.Ico s₁ L,
      h * (Real.sqrt (20 / c_N) * (1 / Δlam) * Real.sqrt E_bd *
        (Real.sqrt (Q1_m m) * Real.sqrt (Dir_m m / (N : ℝ)))) ≤
      Real.sqrt (40 / c_N) * (1 / Δlam) * E_bd * Real.sqrt (I_prev / (N : ℝ)) := by
    have hpull : ∑ m ∈ Finset.Ico s₁ L,
        h * (Real.sqrt (20 / c_N) * (1 / Δlam) * Real.sqrt E_bd *
          (Real.sqrt (Q1_m m) * Real.sqrt (Dir_m m / (N : ℝ)))) =
        (Real.sqrt (20 / c_N) * (1 / Δlam) * Real.sqrt E_bd) *
          ∑ m ∈ Finset.Ico s₁ L, h * (Real.sqrt (Q1_m m) * Real.sqrt (Dir_m m / (N : ℝ))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hpull]
    have h1 := mul_le_mul_of_nonneg_left hcs_t
      (by positivity : 0 ≤ Real.sqrt (20 / c_N) * (1 / Δlam) * Real.sqrt E_bd)
    have hsimp : (Real.sqrt (20 / c_N) * (1 / Δlam) * Real.sqrt E_bd) *
          (Real.sqrt I_prev * Real.sqrt (2 * E_bd / (N : ℝ))) =
        Real.sqrt (40 / c_N) * (1 / Δlam) * E_bd * Real.sqrt (I_prev / (N : ℝ)) := by
      rw [Real.sqrt_div (by positivity : 0 ≤ 2 * E_bd), Real.sqrt_mul zero_le_two,
        Real.sqrt_div hI]
      have hsq20 : Real.sqrt (20 / c_N) * Real.sqrt 2 = Real.sqrt (40 / c_N) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hsqE : Real.sqrt E_bd * Real.sqrt E_bd = E_bd := Real.mul_self_sqrt hE
      calc Real.sqrt (20 / c_N) * (1 / Δlam) * Real.sqrt E_bd *
            (Real.sqrt I_prev * (Real.sqrt 2 * Real.sqrt E_bd / Real.sqrt (N : ℝ)))
          = (Real.sqrt (20 / c_N) * Real.sqrt 2) * (1 / Δlam) *
              (Real.sqrt E_bd * Real.sqrt E_bd) *
              (Real.sqrt I_prev / Real.sqrt (N : ℝ)) := by ring
        _ = Real.sqrt (40 / c_N) * (1 / Δlam) * E_bd *
              (Real.sqrt I_prev / Real.sqrt (N : ℝ)) := by
              rw [hsq20, hsqE]
    linarith only [h1, hsimp]
  have hterm2 : ∑ m ∈ Finset.Ico s₁ L, h * ((8 / c_N) * R_min * (Dir_m m / (N : ℝ))) ≤
      (16 / c_N) * (R_min / (N : ℝ)) * E_bd := by
    have hpull : ∑ m ∈ Finset.Ico s₁ L, h * ((8 / c_N) * R_min * (Dir_m m / (N : ℝ))) =
        ((8 / c_N) * (R_min / (N : ℝ))) * ∑ m ∈ Finset.Ico s₁ L, h * Dir_m m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hpull]
    have h1 := mul_le_mul_of_nonneg_left hDir_le
      (by positivity : 0 ≤ (8 / c_N) * (R_min / (N : ℝ)))
    linarith only [h1, show ((8 / c_N) * (R_min / (N : ℝ))) * (2 * E_bd) =
      (16 / c_N) * (R_min / (N : ℝ)) * E_bd by ring]
  have hlhs : ∑ m ∈ Finset.Ico s₁ L, h * ∑ x : Fin N, g_m m x ^ 2 =
      ∑ m ∈ Finset.Ico s₁ L, h *
        ∑ x : Fin N, φ (z m x) ^ 2 * max (v m x - lam₂) 0 ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (h * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    dsimp only [g_m]; ring
  linarith only [hlhs, hsum, hterm1, hterm2]

end DeGiorgiLinfty

end ProbabilityTheory

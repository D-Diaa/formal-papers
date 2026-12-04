module

public import PaperLib.Probability.RandomMatrixUniversality.IsotropicTailBound

/-!
# Isotropic High-Moment Self-Consistent Recursion

Proves `integral_norm_pow_isoOffDiag_le`, the `2p`-th moment self-consistent recursion for the
off-diagonal isotropic resolvent quadratic form `isoOffDiag`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

section MomentRecursion

private lemma isoRecursion_sum_bound {Ω : Type*} [MeasurableSpace Ω] {N p d_max : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {v : Fin N → ℂ} {E_good E_ent_set : Set Ω} {Z : Ω → ℂ}
    {rem_term main_term : Fin N → ℕ → ℕ → Ω → ℂ}
    {Φ C_main C_row K Y_rhs : ℝ}
    (hN : 1 ≤ N) (hp : 1 ≤ p) (hK : 1 ≤ K)
    (hΦ_nn : 0 ≤ Φ) (hΦ_le1 : Φ ≤ 1)
    (hCmain_nn : 0 ≤ C_main) (hCrow_nn : 0 ≤ C_row) (hYrhs_nn : 0 ≤ Y_rhs)
    (hv_sum_le : ∑ i : Fin N, ‖v i‖ ≤ Real.sqrt N)
    (hZ_meas : Measurable Z) (hZ_bd : ∀ ω, ‖Z ω‖ ≤ 2 * (N : ℝ))
    (hrem_int : ∀ i a b, a < p → b ≤ p → Integrable (E_good.indicator (rem_term i a b)) P)
    (hrem_pt : ∀ ω ∈ E_good, ∀ i a b, a < p → b ≤ p →
      ‖rem_term i a b ω‖ ≤
        (2 * p : ℝ) * (8 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ *
          Φ ^ (a + b + 1) * (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)))
    (hmain_int_bd : ∀ i a b, a < p → b ≤ p →
      Integrable (E_good.indicator (main_term i a b)) P ∧
      ‖∫ ω, E_good.indicator (main_term i a b) ω ∂P‖ ≤
        C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) *
          (∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P +
            (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) +
        C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
        C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max *
          Real.sqrt (P.real E_ent_set))
    (habsorb : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * p →
      Φ ^ k * ∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - k) ∂P ≤ Y_rhs)
    (hchoose_sum : ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
      (Nat.choose (p - 1) a : ℝ) * (Nat.choose p b : ℝ) ≤ (4 : ℝ) ^ p) :
    let E_bad := 2 * p + d_max + 1
    let E_ent := 2 * p + d_max + 2
    let coeff_ab (i : Fin N) (a b : ℕ) : ℂ :=
      -star (v i) * ((Nat.choose (p - 1) a : ℝ) : ℂ) * ((Nat.choose p b : ℝ) : ℂ)
    ‖∫ ω, (∑ i : Fin N, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
      coeff_ab i a b *
        (E_good.indicator (rem_term i a b) ω + E_good.indicator (main_term i a b) ω)) ∂P‖ ≤
      (4 : ℝ) ^ p * ((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) + C_main) * Y_rhs +
      (4 : ℝ) ^ p * (C_main + C_row) * (2 * (N : ℝ)) ^ E_bad * P.real E_goodᶜ +
      (4 : ℝ) ^ p * C_row * K ^ d_max * (2 * (N : ℝ)) ^ E_ent *
        Real.sqrt (P.real E_ent_set) := by
  intro E_bad E_ent coeff_ab
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have h2N_ge1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
  have hint_iab (i : Fin N) (a b : ℕ) (ha : a < p) (hb : b ≤ p) :
      Integrable (fun ω ↦ coeff_ab i a b *
        (E_good.indicator (rem_term i a b) ω + E_good.indicator (main_term i a b) ω)) P :=
    ((hrem_int i a b ha hb).add (hmain_int_bd i a b ha hb).1).const_mul _
  have hpush : ∫ ω, (∑ i : Fin N, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
        coeff_ab i a b *
          (E_good.indicator (rem_term i a b) ω + E_good.indicator (main_term i a b) ω)) ∂P =
      ∑ i : Fin N, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
        coeff_ab i a b *
          ((∫ ω, E_good.indicator (rem_term i a b) ω ∂P) +
           (∫ ω, E_good.indicator (main_term i a b) ω ∂P)) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun a ha ↦
      integrable_finsetSum _ fun b hb ↦
        hint_iab i a b (Finset.mem_range.mp ha) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun a ha ↦ integrable_finsetSum _ fun b hb ↦
      hint_iab i a b (Finset.mem_range.mp ha) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [integral_finsetSum _ fun b hb ↦
      hint_iab i a b (Finset.mem_range.mp ha) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [integral_const_mul, integral_add
      (hrem_int i a b (Finset.mem_range.mp ha) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))
      (hmain_int_bd i a b (Finset.mem_range.mp ha)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))).1]
  rw [hpush]
  have hterm_iab (i : Fin N) (a b : ℕ) (ha : a < p) (hb : b ≤ p) :
      ‖coeff_ab i a b *
        ((∫ ω, E_good.indicator (rem_term i a b) ω ∂P) +
         (∫ ω, E_good.indicator (main_term i a b) ω ∂P))‖ ≤
      (Nat.choose (p - 1) a : ℝ) * (Nat.choose p b : ℝ) *
        (‖v i‖ * (Real.sqrt N)⁻¹ *
          (((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) + C_main) * Y_rhs +
            C_main * (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) +
         ‖v i‖ * (C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
           C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max *
             Real.sqrt (P.real E_ent_set))) := by
    have hcoeff_norm : ‖coeff_ab i a b‖ =
        ‖v i‖ * (Nat.choose (p - 1) a : ℝ) * (Nat.choose p b : ℝ) := by
      dsimp only [coeff_ab]
      rw [norm_mul, norm_mul, norm_neg, norm_star, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hrem_i : ‖∫ ω, E_good.indicator (rem_term i a b) ω ∂P‖ ≤
        (2 * p : ℝ) * (8 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ * Y_rhs := by
      have hZsh_int : Integrable (fun ω ↦ (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1))) P :=
        Integrable.of_bound
          ((hZ_meas.norm.add measurable_const).pow_const _).aestronglyMeasurable
          ((2 * (N : ℝ) + 8 * Φ) ^ (2 * p - (a + b + 1)))
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
            exact pow_le_pow_left₀ (by positivity) (add_le_add (hZ_bd ω) le_rfl) _)
      calc ‖∫ ω, E_good.indicator (rem_term i a b) ω ∂P‖
          ≤ ∫ ω, ‖E_good.indicator (rem_term i a b) ω‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1)) *
              (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P :=
            integral_mono (hrem_int i a b ha hb).norm (hZsh_int.const_mul _) fun ω ↦ by
              by_cases hω : ω ∈ E_good
              · rw [Set.indicator_of_mem hω]; exact hrem_pt ω hω i a b ha hb
              · rw [Set.indicator_of_notMem hω, norm_zero]; positivity
        _ = (2 * p : ℝ) * (8 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ *
              (Φ ^ (a + b + 1) * ∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P) := by
            rw [integral_const_mul]; ring
        _ ≤ (2 * p : ℝ) * (8 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ * Y_rhs :=
            mul_le_mul_of_nonneg_left
              (habsorb (a + b + 1) (by omega) (by omega)) (by positivity)
    have hmain_i : ‖∫ ω, E_good.indicator (main_term i a b) ω ∂P‖ ≤
        (Real.sqrt N)⁻¹ * (C_main * Y_rhs +
          C_main * (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) +
        C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
        C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max *
          Real.sqrt (P.real E_ent_set) := by
      have hm0 := (hmain_int_bd i a b ha hb).2
      have hΦpow_le1 : Φ ^ (a + b + 1) ≤ 1 := pow_le_one₀ hΦ_nn hΦ_le1
      have h1 : C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) *
          (∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P +
            (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) ≤
          (Real.sqrt N)⁻¹ * (C_main * Y_rhs +
            C_main * (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) := by
        have hpart1 : C_main * (Real.sqrt N)⁻¹ *
            (Φ ^ (a + b + 1) * ∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P) ≤
            (Real.sqrt N)⁻¹ * (C_main * Y_rhs) := by
          rw [show C_main * (Real.sqrt N)⁻¹ = (Real.sqrt N)⁻¹ * C_main by ring, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (habsorb (a + b + 1) (by omega) (by omega)) hCmain_nn)
            (by positivity)
        have hpart2 : C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) *
            ((2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) ≤
            (Real.sqrt N)⁻¹ * (C_main * (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) := by
          calc C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) *
                ((2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ)
              ≤ C_main * (Real.sqrt N)⁻¹ * 1 * ((2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hΦpow_le1 (by positivity))
                  (mul_nonneg (by positivity) measureReal_nonneg)
            _ = (Real.sqrt N)⁻¹ * (C_main * (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) := by
                ring
        have hdist : C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) *
            (∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P +
              (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) =
            C_main * (Real.sqrt N)⁻¹ *
              (Φ ^ (a + b + 1) * ∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P) +
            C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) *
              ((2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) := by ring
        rw [hdist, mul_add]
        exact add_le_add hpart1 hpart2
      linarith
    rw [norm_mul, hcoeff_norm]
    have hadd := (norm_add_le _ _).trans (add_le_add hrem_i hmain_i)
    calc ‖v i‖ * (Nat.choose (p - 1) a : ℝ) * (Nat.choose p b : ℝ) *
          ‖(∫ ω, E_good.indicator (rem_term i a b) ω ∂P) +
           (∫ ω, E_good.indicator (main_term i a b) ω ∂P)‖
        ≤ ‖v i‖ * (Nat.choose (p - 1) a : ℝ) * (Nat.choose p b : ℝ) *
          ((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ * Y_rhs +
            ((Real.sqrt N)⁻¹ * (C_main * Y_rhs +
              C_main * (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) +
            C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
            C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max *
              Real.sqrt (P.real E_ent_set))) :=
          mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = _ := by ring
  have hsqrt_le_2N : Real.sqrt N ≤ 2 * (N : ℝ) := by
    have h1 : Real.sqrt N ≤ (N : ℝ) := by
      conv_rhs => rw [← Real.sqrt_sq hN_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hN1_le_2N : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
  have hpow_bad : (2 * (N : ℝ)) ^ (2 * p) ≤ (2 * (N : ℝ)) ^ E_bad :=
    pow_le_pow_right₀ h2N_ge1 (by dsimp only [E_bad]; omega)
  have hpow_bad2 : Real.sqrt N * ((2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max) ≤
      (2 * (N : ℝ)) ^ E_bad := by
    calc Real.sqrt N * ((2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max)
        ≤ (2 * (N : ℝ)) * ((2 * (N : ℝ)) ^ (2 * p) * (2 * (N : ℝ)) ^ d_max) :=
          mul_le_mul hsqrt_le_2N
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hN1_le_2N d_max) (by positivity))
            (by positivity) (by positivity)
      _ = (2 * (N : ℝ)) ^ E_bad := by rw [← pow_add, ← pow_succ']
  have hpow_ent : Real.sqrt N * ((2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1)) ≤
      (2 * (N : ℝ)) ^ E_ent := by
    calc Real.sqrt N * ((2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1))
        ≤ (2 * (N : ℝ)) * ((2 * (N : ℝ)) ^ (2 * p) * (2 * (N : ℝ)) ^ (d_max + 1)) :=
          mul_le_mul hsqrt_le_2N
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hN1_le_2N (d_max + 1)) (by positivity))
            (by positivity) (by positivity)
      _ = (2 * (N : ℝ)) ^ E_ent := by
          rw [← pow_add, ← pow_succ',
            show 2 * p + (d_max + 1) + 1 = E_ent by dsimp only [E_ent]; omega]
  have hsum_v_cancel : (∑ i : Fin N, ‖v i‖) * (Real.sqrt N)⁻¹ ≤ 1 := by
    calc (∑ i : Fin N, ‖v i‖) * (Real.sqrt N)⁻¹
        ≤ Real.sqrt N * (Real.sqrt N)⁻¹ :=
          mul_le_mul_of_nonneg_right hv_sum_le (by positivity)
      _ = 1 := mul_inv_cancel₀ hsqrt_pos.ne'
  set A_val := ((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) + C_main) * Y_rhs +
      C_main * (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ
  set B_val := C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
      C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max *
        Real.sqrt (P.real E_ent_set)
  have hA_nn : 0 ≤ A_val := by
    have := measureReal_nonneg (μ := P) (s := E_goodᶜ)
    dsimp only [A_val]; positivity
  have hB_nn : 0 ≤ B_val := by
    have := measureReal_nonneg (μ := P) (s := E_goodᶜ)
    dsimp only [B_val]; positivity
  calc ‖∑ i : Fin N, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
          coeff_ab i a b *
            ((∫ ω, E_good.indicator (rem_term i a b) ω ∂P) +
             (∫ ω, E_good.indicator (main_term i a b) ω ∂P))‖
      ≤ ∑ i : Fin N, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
          (Nat.choose (p - 1) a : ℝ) * (Nat.choose p b : ℝ) *
            (‖v i‖ * (Real.sqrt N)⁻¹ * A_val + ‖v i‖ * B_val) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
        exact hterm_iab i a b (Finset.mem_range.mp ha)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
    _ = (∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
          (Nat.choose (p - 1) a : ℝ) * (Nat.choose p b : ℝ)) *
        (((∑ i : Fin N, ‖v i‖) * (Real.sqrt N)⁻¹) * A_val +
         (∑ i : Fin N, ‖v i‖) * B_val) := by
        simp_rw [← Finset.sum_mul]
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp_rw [← Finset.sum_mul]
    _ ≤ (4 : ℝ) ^ p * (1 * A_val + Real.sqrt N * B_val) :=
        mul_le_mul hchoose_sum
          (add_le_add (mul_le_mul_of_nonneg_right hsum_v_cancel hA_nn)
            (mul_le_mul_of_nonneg_right hv_sum_le hB_nn))
          (by positivity) (by positivity)
    _ ≤ (4 : ℝ) ^ p * ((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) + C_main) * Y_rhs +
        (4 : ℝ) ^ p * (C_main + C_row) * (2 * (N : ℝ)) ^ E_bad * P.real E_goodᶜ +
        (4 : ℝ) ^ p * C_row * K ^ d_max * (2 * (N : ℝ)) ^ E_ent *
          Real.sqrt (P.real E_ent_set) := by
        have hPE_nn : 0 ≤ P.real E_goodᶜ := measureReal_nonneg
        have h1 : C_main * (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ ≤
            C_main * (2 * (N : ℝ)) ^ E_bad * P.real E_goodᶜ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_bad hCmain_nn) hPE_nn
        have h2 : Real.sqrt N * (C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max *
              P.real E_goodᶜ) ≤ C_row * (2 * (N : ℝ)) ^ E_bad * P.real E_goodᶜ := by
          calc Real.sqrt N * (C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max *
                P.real E_goodᶜ)
              = C_row * (Real.sqrt N * ((2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max)) *
                  P.real E_goodᶜ := by ring
            _ ≤ C_row * (2 * (N : ℝ)) ^ E_bad * P.real E_goodᶜ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_bad2 hCrow_nn) hPE_nn
        have h3 : Real.sqrt N * (C_row * (2 * (N : ℝ)) ^ (2 * p) *
              ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max * Real.sqrt (P.real E_ent_set)) ≤
            C_row * K ^ d_max * (2 * (N : ℝ)) ^ E_ent * Real.sqrt (P.real E_ent_set) := by
          calc Real.sqrt N * (C_row * (2 * (N : ℝ)) ^ (2 * p) *
                ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max * Real.sqrt (P.real E_ent_set))
              = C_row * K ^ d_max *
                  (Real.sqrt N * ((2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1))) *
                  Real.sqrt (P.real E_ent_set) := by ring
            _ ≤ C_row * K ^ d_max * (2 * (N : ℝ)) ^ E_ent * Real.sqrt (P.real E_ent_set) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_ent (by positivity)) (Real.sqrt_nonneg _)
        have hcomb : 1 * A_val + Real.sqrt N * B_val ≤
            ((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) + C_main) * Y_rhs +
            (C_main + C_row) * (2 * (N : ℝ)) ^ E_bad * P.real E_goodᶜ +
            C_row * K ^ d_max * (2 * (N : ℝ)) ^ E_ent * Real.sqrt (P.real E_ent_set) := by
          dsimp only [A_val, B_val]; linarith
        calc (4 : ℝ) ^ p * (1 * A_val + Real.sqrt N * B_val)
            ≤ (4 : ℝ) ^ p * (((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) + C_main) * Y_rhs +
                (C_main + C_row) * (2 * (N : ℝ)) ^ E_bad * P.real E_goodᶜ +
                C_row * K ^ d_max * (2 * (N : ℝ)) ^ E_ent * Real.sqrt (P.real E_ent_set)) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
          _ = _ := by ring

/-- Main `2p`-th moment recursion for `isoOffDiag (H ω) ∅ z v`.
Produces explicit `(N, z, v, B)`-independent constants `(C_mom, C_bad, C_ent)` controlling
`∫ ‖Z‖^(2p) ∂P` in terms of `Φ^(2p)`, `P.real (isoGoodEvent)ᶜ`, and `√(P.real E_entry)`. -/
theorem integral_norm_pow_isoOffDiag_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N)
    {τ δ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hδ0 : 0 < δ)
    {z : ℂ} (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹)
    {v : Fin N → ℂ} (hv : ∑ c : Fin N, ‖v c‖ ^ 2 = 1)
    {B : ℝ} (hB0 : 0 ≤ B)
    (p M : ℕ) (hp : 1 ≤ p) (hM1 : 1 ≤ M) (hMτ : (1 / 2 : ℝ) ≤ (M : ℝ) * (τ / 4))
    {K : ℝ} (hK : 1 ≤ K)
    (hmom : ∀ x y : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 2 * (2 * M + 2) * (2 * p) →
      Integrable (fun ω ↦ ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m) P ∧
      ∫ ω, ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m ∂P ≤ K ^ m)
    -- Smallness conditions matching `isoGoodEvent_deterministic_transfer`
    (hΦ_hi : 6 * (N : ℝ) ^ (2 * δ) * isoControl N z B ≤ 1 / 4)
    (hΨ_small : (N : ℝ) ^ δ * localLawControl N z ≤ (1 / 2) * (1 + 2 * τ⁻¹)⁻¹)
    (hτ_small : 2 * (1 + 2 * τ⁻¹) ≤ 6 * (N : ℝ) ^ δ)
    (hquad_small : 2 * (N : ℝ) ^ (2 * δ) * ((N : ℝ) * z.im)⁻¹ ≤ 1 / 4)
    (hD_err : (c₃ + c₂) / (N : ℝ) + (1 + c₃ / (N : ℝ)) * (2 * (N : ℝ) ^ δ * localLawControl N z) ≤
      (1 / 8) * (N : ℝ) ^ (-(τ / 4)))
    (hR_err : 2 * (1 + 2 * τ⁻¹) ^ 2 * ((N : ℝ) ^ δ * localLawControl N z) ≤
      (1 / 8) * (N : ℝ) ^ (-(τ / 4))) :
    let Φ : ℝ := 6 * (N : ℝ) ^ (2 * δ) * isoControl N z B
    let C_main : ℝ := ∑ k ∈ Finset.range (2 * p), isoMainTermConst M k K c₂
    let C_row : ℝ := ∑ k ∈ Finset.range (2 * p), isoRowPolyConst M k c₂
    let C_lead : ℝ := 16 * (p : ℝ) + (4 : ℝ) ^ p * ((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) + C_main)
    let θ : ℝ := (2 * max (C_lead * (2 : ℝ) ^ (2 * p)) 1)⁻¹
    let C_mom : ℝ := 2 * C_lead * (2 : ℝ) ^ (2 * p) * (θ⁻¹ ^ (2 * p) + (8 : ℝ) ^ (2 * p))
    let d_max : ℕ := (2 * M + 2) * (2 * p)
    let E_bad : ℕ := 2 * p + d_max + 1
    let E_ent : ℕ := 2 * p + d_max + 2
    let C_bad : ℝ := 2 * (1 + (4 : ℝ) ^ p * (C_main + C_row)) * (2 : ℝ) ^ E_bad
    let C_ent : ℝ := 2 * (4 : ℝ) ^ p * C_row * K ^ d_max * (2 : ℝ) ^ E_ent
    Integrable (fun ω ↦ ‖isoOffDiag (H ω) ∅ z v‖ ^ (2 * p)) P ∧
      ∫ ω, ‖isoOffDiag (H ω) ∅ z v‖ ^ (2 * p) ∂P ≤
        C_mom * Φ ^ (2 * p) +
        C_bad * (N : ℝ) ^ E_bad * P.real (isoGoodEvent H z v δ B)ᶜ +
        C_ent * (N : ℝ) ^ E_ent * Real.sqrt (P.real {ω | ∃ x y : Fin N, 1 < ‖H ω x y‖}) := by
  intro Φ C_main C_row C_lead θ C_mom d_max E_bad E_ent C_bad C_ent
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc2_nn : 0 ≤ c₂ := hWd.1.le.trans hWd.2.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN hz
  have hzim_ne : z.im ≠ 0 := hzim.ne'
  have hΦ_nn : 0 ≤ Φ := by
    dsimp only [Φ]; exact mul_nonneg (by positivity) (isoControl_nonneg hzim B)
  have hΦ_le1 : Φ ≤ 1 := hΦ_hi.trans (by norm_num)
  have hΦ_lo : (Real.sqrt N)⁻¹ ≤ Φ := by
    have h1 := localLawControl_ge_inv_sqrt hN hτ.1 hz
    have h2 : localLawControl N z ≤ isoControl N z B := localLawControl_le_isoControl hzim hB0
    have hNδ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ0.le
    have hN2δ_ge : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h3 : 1 + 2 * τ⁻¹ ≤ 6 * (N : ℝ) ^ (2 * δ) := by
      have : 0 < 1 + 2 * τ⁻¹ := by have := hτ.1; positivity
      linarith
    have hpos : 0 < 1 + 2 * τ⁻¹ := by have := hτ.1; positivity
    calc (Real.sqrt N)⁻¹
        = (1 + 2 * τ⁻¹) * ((1 + 2 * τ⁻¹)⁻¹ * (Real.sqrt N)⁻¹) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ (6 * (N : ℝ) ^ (2 * δ)) * isoControl N z B :=
          mul_le_mul h3 (h1.trans h2) (by positivity) (by positivity)
      _ = Φ := rfl
  have hCmain_nn : 0 ≤ C_main :=
    Finset.sum_nonneg fun k _ ↦ isoMainTermConst_nonneg M k (by linarith) hc2_nn
  have hCrow_nn : 0 ≤ C_row :=
    Finset.sum_nonneg fun k _ ↦ isoRowPolyConst_nonneg M k hc2_nn
  have hClead_nn : 0 ≤ C_lead := by dsimp only [C_lead]; positivity
  have hθ0 : 0 < θ := by
    dsimp only [θ]
    exact inv_pos.mpr (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [inv_le_one₀ (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))]
    linarith [le_max_right (C_lead * (2 : ℝ) ^ (2 * p)) 1]
  have hClead_theta : C_lead * (2 : ℝ) ^ (2 * p) * θ ≤ 1 / 2 := by
    dsimp only [θ]
    set M0 := max (C_lead * (2 : ℝ) ^ (2 * p)) 1
    have hM0 : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc C_lead * (2 : ℝ) ^ (2 * p) * (2 * M0)⁻¹
        ≤ M0 * (2 * M0)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = 1 / 2 := by field_simp [hM0.ne']
  -- Uniform deterministic bound `‖isoOffDiag (H ω) T z v‖ ≤ 2 * N`
  have hzim_ge_inv : (N : ℝ)⁻¹ ≤ z.im := by
    have h1 := (mem_localLawDomain_iff.mp hz).2.1
    have h2 : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(1 : ℝ) + τ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hτ.1])
    rw [Real.rpow_neg_one] at h2
    exact h2.trans h1
  have hinv_im_le : z.im⁻¹ ≤ (N : ℝ) := by
    rw [← inv_inv (N : ℝ)]
    exact inv_anti₀ (by positivity) hzim_ge_inv
  have hZ_det (T : Finset (Fin N)) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
      ‖isoOffDiag A T z v‖ ≤ 2 * (N : ℝ) := by
    have h1 := norm_isoOffDiag_le hA T hzim_ne v
    rw [hv, mul_one, abs_of_pos hzim, div_eq_mul_inv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hinv_im_le zero_le_two)
  -- Measurability & integrability of `Z` and `Z_i`
  have hwu : Measurable (wignerUpper H) := (measurePreserving_wignerUpper hW).measurable
  have hZ_meas (T : Finset (Fin N)) : Measurable (fun ω ↦ isoOffDiag (H ω) T z v) := by
    have heq : (fun ω ↦ isoOffDiag (H ω) T z v) =
        fun ω ↦ isoOffDiag (upperMatrix (wignerUpper H ω)) T z v :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_isoOffDiag_upperMatrix T z v).comp hwu
  set E_good : Set Ω := isoGoodEvent H z v δ B
  have hEgood_meas : MeasurableSet E_good := measurableSet_isoGoodEvent hW z v δ B
  set E_ent_set : Set Ω := {ω | ∃ x y : Fin N, 1 < ‖H ω x y‖}
  set Z : Ω → ℂ := fun ω ↦ isoOffDiag (H ω) ∅ z v
  have hZ2p_int : Integrable (fun ω ↦ ‖Z ω‖ ^ (2 * p)) P :=
    Integrable.of_bound ((hZ_meas ∅).norm.pow_const (2 * p)).aestronglyMeasurable
      ((2 * (N : ℝ)) ^ (2 * p))
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hZ_det ∅ (H ω) (hW.isHermitian ω)) _)
  refine ⟨hZ2p_int, ?_⟩
  -- Deterministic transfer on `E_good`
  have hdet (ω : Ω) (hω : ω ∈ E_good) :=
    isoGoodEvent_deterministic_transfer hW hN hτ hδ0 hz hv hB0 M hM1 hMτ
      hΦ_hi hΨ_small hτ_small hquad_small hD_err hR_err ω hω.1 hω.2.1 hω.2.2.1 hω.2.2.2
  have hv_le1 (c : Fin N) : ‖v c‖ ≤ 1 := by
    have hsq : ‖v c‖ ^ 2 ≤ 1 := by
      rw [← hv]
      exact Finset.single_le_sum (f := fun k ↦ ‖v k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
    nlinarith [norm_nonneg (v c)]
  have hv_sum_le : ∑ c : Fin N, ‖v c‖ ≤ Real.sqrt N := sum_norm_le_sqrt_of_sum_sq_eq_one hv
  have h2N_ge1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
  -- Split `∫ ‖Z‖^(2p)` on `E_good` vs `E_goodᶜ`
  have hsplit_int : ∫ ω, ‖Z ω‖ ^ (2 * p) ∂P =
      (∫ ω, E_good.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)) ω ∂P) +
      (∫ ω, E_goodᶜ.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)) ω ∂P) := by
    rw [← integral_add (hZ2p_int.indicator hEgood_meas) (hZ2p_int.indicator hEgood_meas.compl)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ E_good
    · simp [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω)]
    · simp [Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω)]
  -- Part A: off `E_good`
  have hpartA : ∫ ω, E_goodᶜ.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)) ω ∂P ≤
      (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ := by
    have hdom : Integrable (E_goodᶜ.indicator (fun _ ↦ (2 * (N : ℝ)) ^ (2 * p))) P :=
      (integrable_const _).indicator hEgood_meas.compl
    have hpt (ω : Ω) : E_goodᶜ.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)) ω ≤
        E_goodᶜ.indicator (fun _ ↦ (2 * (N : ℝ)) ^ (2 * p)) ω := by
      by_cases hω : ω ∈ E_goodᶜ
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        exact pow_le_pow_left₀ (norm_nonneg _) (hZ_det ∅ (H ω) (hW.isHermitian ω)) _
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    calc ∫ ω, E_goodᶜ.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)) ω ∂P
        ≤ ∫ ω, E_goodᶜ.indicator (fun _ ↦ (2 * (N : ℝ)) ^ (2 * p)) ω ∂P :=
          integral_mono (hZ2p_int.indicator hEgood_meas.compl) hdom hpt
      _ = (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ := by
          rw [integral_indicator_const _ hEgood_meas.compl, smul_eq_mul, mul_comm]
  -- Part B: algebraic decomposition of `((‖Z ω‖^(2p) : ℝ) : ℂ)` on `E_good`
  let Z_i : Fin N → Ω → ℂ := fun i ω ↦ isoOffDiag (H ω) (insert i ∅) z v
  let W0 : Fin N → Ω → ℂ := fun i ω ↦ Z_i i ω + isoDeltaZero (H ω) z v i
  let tele : Ω → ℂ := fun ω ↦ ∑ i : Fin N, star (v i) * isoY (H ω) z v i *
      ((Z ω ^ (p - 1) - W0 i ω ^ (p - 1)) * star (Z ω) ^ p +
        W0 i ω ^ (p - 1) * (star (Z ω) ^ p - star (W0 i ω) ^ p))
  let coeff_ab : Fin N → ℕ → ℕ → ℂ := fun i a b ↦
    -(star (v i)) * ((Nat.choose (p - 1) a : ℝ) : ℂ) * ((Nat.choose p b : ℝ) : ℂ)
  let rem_term : Fin N → ℕ → ℕ → Ω → ℂ := fun i a b ω ↦
    Z_i i ω ^ (p - 1 - a) * star (Z_i i ω) ^ (p - b) *
      ((minorResolvent (H ω) ∅ z i i ^ (a + 1) * star (minorResolvent (H ω) ∅ z i i) ^ b -
        isoDiagApprox H P (H ω) z M i ^ (a + 1) *
          star (isoDiagApprox H P (H ω) z M i) ^ b) *
        isoLin (H ω) z v i * isoT (H ω) z v i ^ a * star (isoT (H ω) z v i) ^ b)
  let main_term : Fin N → ℕ → ℕ → Ω → ℂ := fun i a b ω ↦
    Z_i i ω ^ (p - 1 - a) * star (Z_i i ω) ^ (p - b) *
      isoMainTerm H P (H ω) z v M a b i
  have hdecomp_pt (ω : Ω) :
      ((‖Z ω‖ ^ (2 * p) : ℝ) : ℂ) =
        tele ω +
        ∑ i : Fin N, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
          coeff_ab i a b * (rem_term i a b ω + main_term i a b ω) := by
    have hnorm_eq : ((‖Z ω‖ ^ (2 * p) : ℝ) : ℂ) = Z ω * Z ω ^ (p - 1) * star (Z ω) ^ p := by
      have hsq : Z ω * star (Z ω) = ((‖Z ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hpow : Z ω ^ p = Z ω * Z ω ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      calc ((‖Z ω‖ ^ (2 * p) : ℝ) : ℂ)
          = ((‖Z ω‖ ^ 2 : ℝ) : ℂ) ^ p := by rw [← Complex.ofReal_pow, ← pow_mul]
        _ = (Z ω * star (Z ω)) ^ p := by rw [hsq]
        _ = Z ω ^ p * star (Z ω) ^ p := mul_pow _ _ _
        _ = Z ω * Z ω ^ (p - 1) * star (Z ω) ^ p := by rw [hpow]
    rw [hnorm_eq]
    have hsumY : Z ω = ∑ i : Fin N, star (v i) * isoY (H ω) z v i :=
      isoOffDiag_eq_sum_isoY (H ω) z v
    rw [show Z ω * Z ω ^ (p - 1) * star (Z ω) ^ p =
        (∑ i : Fin N, star (v i) * isoY (H ω) z v i) * (Z ω ^ (p - 1) * star (Z ω) ^ p) by
      rw [← hsumY, mul_assoc], Finset.sum_mul]
    rw [show tele ω + ∑ i : Fin N, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
        coeff_ab i a b * (rem_term i a b ω + main_term i a b ω) =
        ∑ i : Fin N, (star (v i) * isoY (H ω) z v i *
          ((Z ω ^ (p - 1) - W0 i ω ^ (p - 1)) * star (Z ω) ^ p +
            W0 i ω ^ (p - 1) * (star (Z ω) ^ p - star (W0 i ω) ^ p)) +
          ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
            coeff_ab i a b * (rem_term i a b ω + main_term i a b ω)) by
      dsimp only [tele]; rw [Finset.sum_add_distrib]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htele_id : Z ω ^ (p - 1) * star (Z ω) ^ p =
        ((Z ω ^ (p - 1) - W0 i ω ^ (p - 1)) * star (Z ω) ^ p +
          W0 i ω ^ (p - 1) * (star (Z ω) ^ p - star (W0 i ω) ^ p)) +
        W0 i ω ^ (p - 1) * star (W0 i ω) ^ p := by ring
    rw [htele_id, mul_add]
    congr 1
    -- Expand `W0 i ω ^ (p - 1) * star (W0 i ω) ^ p` via `add_pow`
    have h1 : W0 i ω ^ (p - 1) =
        ∑ a ∈ Finset.range p, isoDeltaZero (H ω) z v i ^ a * Z_i i ω ^ (p - 1 - a) *
          ((Nat.choose (p - 1) a : ℝ) : ℂ) := by
      have hp1 : p - 1 + 1 = p := by omega
      dsimp only [W0]
      rw [add_comm, add_pow, hp1]
      exact Finset.sum_congr rfl fun a _ ↦ by push_cast; rfl
    have h2 : star (W0 i ω) ^ p =
        ∑ b ∈ Finset.range (p + 1), star (isoDeltaZero (H ω) z v i) ^ b *
          star (Z_i i ω) ^ (p - b) * ((Nat.choose p b : ℝ) : ℂ) := by
      dsimp only [W0]
      rw [star_add, add_comm, add_pow]
      exact Finset.sum_congr rfl fun b _ ↦ by push_cast; rfl
    rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hY := isoY_eq_neg_mul_isoLin (hW.isHermitian ω) hzim_ne v i
    have hD0 : isoDeltaZero (H ω) z v i = minorResolvent (H ω) ∅ z i i * isoT (H ω) z v i := rfl
    dsimp only [coeff_ab, rem_term, main_term]
    rw [isoMainTerm_def, hY, hD0, mul_pow, star_mul, mul_pow]
    ring
  -- Measurability helpers for `tele`, `rem_term`, `main_term`
  have hY_meas (i : Fin N) : Measurable (fun ω ↦ isoY (H ω) z v i) := by
    have heq : (fun ω ↦ isoY (H ω) z v i) =
        fun ω ↦ -minorResolvent (upperMatrix (wignerUpper H ω)) ∅ z i i *
          isoLin (upperMatrix (wignerUpper H ω)) z v i :=
      funext fun ω ↦ by
        rw [isoY_eq_neg_mul_isoLin (hW.isHermitian ω) hzim_ne v i,
          upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]
    exact ((measurable_minorResolvent_upperMatrix ∅ z i i).comp hwu).neg.mul
      ((measurable_isoLin_upperMatrix z v i).comp hwu)
  have hGii_meas (i : Fin N) : Measurable (fun ω ↦ minorResolvent (H ω) ∅ z i i) := by
    have heq : (fun ω ↦ minorResolvent (H ω) ∅ z i i) =
        fun ω ↦ minorResolvent (upperMatrix (wignerUpper H ω)) ∅ z i i :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_minorResolvent_upperMatrix ∅ z i i).comp hwu
  have hLin_meas (i : Fin N) : Measurable (fun ω ↦ isoLin (H ω) z v i) := by
    have heq : (fun ω ↦ isoLin (H ω) z v i) =
        fun ω ↦ isoLin (upperMatrix (wignerUpper H ω)) z v i :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_isoLin_upperMatrix z v i).comp hwu
  have hT_meas (i : Fin N) : Measurable (fun ω ↦ isoT (H ω) z v i) := by
    have heq : (fun ω ↦ isoT (H ω) z v i) =
        fun ω ↦ isoT (upperMatrix (wignerUpper H ω)) z v i :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_isoT_upperMatrix z v i).comp hwu
  have hS_meas (i : Fin N) : Measurable (fun ω ↦ isoDiagApprox H P (H ω) z M i) := by
    have heq : (fun ω ↦ isoDiagApprox H P (H ω) z M i) =
        fun ω ↦ isoDiagApprox H P (upperMatrix (wignerUpper H ω)) z M i :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_isoDiagApprox_upperMatrix H P z M i).comp hwu
  have hD0_meas (i : Fin N) : Measurable (fun ω ↦ isoDeltaZero (H ω) z v i) :=
    (hGii_meas i).mul (hT_meas i)
  have hW0_meas (i : Fin N) : Measurable (W0 i) :=
    (hZ_meas (insert i ∅)).add (hD0_meas i)
  have htele_meas : Measurable tele := by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    refine (measurable_const.mul (hY_meas i)).mul ?_
    exact ((((hZ_meas ∅).pow_const (p - 1)).sub ((hW0_meas i).pow_const (p - 1))).mul
      ((Complex.continuous_conj.measurable.comp (hZ_meas ∅)).pow_const p)).add
      (((hW0_meas i).pow_const (p - 1)).mul
        (((Complex.continuous_conj.measurable.comp (hZ_meas ∅)).pow_const p).sub
          ((Complex.continuous_conj.measurable.comp (hW0_meas i)).pow_const p)))
  have hrem_meas (i : Fin N) (a b : ℕ) : Measurable (rem_term i a b) := by
    refine (((hZ_meas (insert i ∅)).pow_const _).mul
      ((Complex.continuous_conj.measurable.comp (hZ_meas (insert i ∅))).pow_const _)).mul ?_
    have hdiff : Measurable fun ω ↦
        minorResolvent (H ω) ∅ z i i ^ (a + 1) * star (minorResolvent (H ω) ∅ z i i) ^ b -
          isoDiagApprox H P (H ω) z M i ^ (a + 1) *
            star (isoDiagApprox H P (H ω) z M i) ^ b :=
      (((hGii_meas i).pow_const _).mul
        ((Complex.continuous_conj.measurable.comp (hGii_meas i)).pow_const _)).sub
      (((hS_meas i).pow_const _).mul
        ((Complex.continuous_conj.measurable.comp (hS_meas i)).pow_const _))
    exact (((hdiff.mul (hLin_meas i)).mul ((hT_meas i).pow_const a)).mul
      ((Complex.continuous_conj.measurable.comp (hT_meas i)).pow_const b))
  -- Pointwise bound on `tele` on `E_good`
  have htele_pt (ω : Ω) (hω : ω ∈ E_good) :
      ‖tele ω‖ ≤ 16 * (p : ℝ) * Φ ^ 2 * (‖Z ω‖ + 8 * Φ) ^ (2 * p - 2) := by
    set Bz := ‖Z ω‖ + 8 * Φ
    have hBz_nn : 0 ≤ Bz := by dsimp only [Bz]; positivity
    have hZ_le_Bz : ‖Z ω‖ ≤ Bz := by dsimp only [Bz]; linarith
    calc ‖tele ω‖
        ≤ ∑ i : Fin N, 16 * (p : ℝ) * ‖v i‖ ^ 2 * Φ ^ 2 * Bz ^ (2 * p - 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          have hdi := hdet ω hω i
          have hY_bd : ‖isoY (H ω) z v i‖ ≤ 2 * Φ := hdi.2.2.2.2.1
          have hDV_bd : ‖isoDeltaV (H ω) z v i‖ ≤ 4 * ‖v i‖ * Φ := hdi.2.2.2.2.2.2.1
          have hdiff_eq : Z ω - W0 i ω = isoDeltaV (H ω) z v i := by
            have hsp := isoOffDiag_eq_add_deltas (hW.isHermitian ω) hzim_ne v i
            dsimp only [Z, W0, Z_i]; linear_combination hsp
          have hW0_le_Bz : ‖W0 i ω‖ ≤ Bz := by
            have heq : W0 i ω = Z ω - isoDeltaV (H ω) z v i := by linear_combination -hdiff_eq
            rw [heq]
            have hDV4 : ‖isoDeltaV (H ω) z v i‖ ≤ 4 * Φ := by
              calc ‖isoDeltaV (H ω) z v i‖ ≤ 4 * ‖v i‖ * Φ := hDV_bd
                _ ≤ 4 * 1 * Φ := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hv_le1 i) (by norm_num)) hΦ_nn
                _ = 4 * Φ := by ring
            exact (norm_sub_le _ _).trans (by dsimp only [Bz]; linarith)
          have hterm1 : ‖(Z ω ^ (p - 1) - W0 i ω ^ (p - 1)) * star (Z ω) ^ p‖ ≤
              (p : ℝ) * Bz ^ (2 * p - 2) * (4 * ‖v i‖ * Φ) := by
            rcases Nat.eq_or_lt_of_le hp with rfl | hp2
            · simp only [tsub_self, pow_zero, sub_self, RCLike.star_def, pow_one, zero_mul,
                norm_zero, Nat.cast_one, mul_one, one_mul]
              positivity
            · rw [norm_mul, norm_pow, norm_star]
              have hd := norm_pow_sub_pow_le hZ_le_Bz hW0_le_Bz (p - 1)
              rw [hdiff_eq] at hd
              have hp_sub : (p - 1 - 1) + p = 2 * p - 2 := by omega
              have hple : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
              calc ‖Z ω ^ (p - 1) - W0 i ω ^ (p - 1)‖ * ‖Z ω‖ ^ p
                  ≤ (((p - 1 : ℕ) : ℝ) * Bz ^ (p - 1 - 1) * (4 * ‖v i‖ * Φ)) * Bz ^ p :=
                    mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hDV_bd (by positivity)))
                      (pow_le_pow_left₀ (norm_nonneg _) hZ_le_Bz p) (by positivity) (by positivity)
                _ = ((p - 1 : ℕ) : ℝ) * (Bz ^ (p - 1 - 1) * Bz ^ p) * (4 * ‖v i‖ * Φ) := by ring
                _ = ((p - 1 : ℕ) : ℝ) * Bz ^ (2 * p - 2) * (4 * ‖v i‖ * Φ) := by
                    rw [← pow_add, hp_sub]
                _ ≤ (p : ℝ) * Bz ^ (2 * p - 2) * (4 * ‖v i‖ * Φ) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hple (pow_nonneg hBz_nn _)) (by positivity)
          have hterm2 : ‖W0 i ω ^ (p - 1) * (star (Z ω) ^ p - star (W0 i ω) ^ p)‖ ≤
              (p : ℝ) * Bz ^ (2 * p - 2) * (4 * ‖v i‖ * Φ) := by
            rw [norm_mul, norm_pow]
            have hstar_diff : star (Z ω) ^ p - star (W0 i ω) ^ p =
                star (Z ω ^ p - W0 i ω ^ p) := by simp
            rw [hstar_diff, norm_star]
            have hd := norm_pow_sub_pow_le hZ_le_Bz hW0_le_Bz p
            rw [hdiff_eq] at hd
            have hp_sub : (p - 1) + (p - 1) = 2 * p - 2 := by omega
            calc ‖W0 i ω‖ ^ (p - 1) * ‖Z ω ^ p - W0 i ω ^ p‖
                ≤ Bz ^ (p - 1) * ((p : ℝ) * Bz ^ (p - 1) * (4 * ‖v i‖ * Φ)) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hW0_le_Bz _)
                    (hd.trans (mul_le_mul_of_nonneg_left hDV_bd (by positivity)))
                    (norm_nonneg _) (by positivity)
              _ = (p : ℝ) * (Bz ^ (p - 1) * Bz ^ (p - 1)) * (4 * ‖v i‖ * Φ) := by ring
              _ = (p : ℝ) * Bz ^ (2 * p - 2) * (4 * ‖v i‖ * Φ) := by rw [← pow_add, hp_sub]
          rw [norm_mul, norm_mul, norm_star]
          calc ‖v i‖ * ‖isoY (H ω) z v i‖ *
                ‖(Z ω ^ (p - 1) - W0 i ω ^ (p - 1)) * star (Z ω) ^ p +
                  W0 i ω ^ (p - 1) * (star (Z ω) ^ p - star (W0 i ω) ^ p)‖
              ≤ ‖v i‖ * (2 * Φ) * (2 * ((p : ℝ) * Bz ^ (2 * p - 2) * (4 * ‖v i‖ * Φ))) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hY_bd (norm_nonneg _))
                  ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) (by positivity)
            _ = 16 * (p : ℝ) * ‖v i‖ ^ 2 * Φ ^ 2 * Bz ^ (2 * p - 2) := by ring
      _ = 16 * (p : ℝ) * (∑ i : Fin N, ‖v i‖ ^ 2) * Φ ^ 2 * Bz ^ (2 * p - 2) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 16 * (p : ℝ) * Φ ^ 2 * Bz ^ (2 * p - 2) := by rw [hv, mul_one]
  -- Pointwise bound on `rem_term` on `E_good`
  have hrem_pt (ω : Ω) (hω : ω ∈ E_good) (i : Fin N) (a b : ℕ) (ha : a < p) (hb : b ≤ p) :
      ‖rem_term i a b ω‖ ≤
        (2 * p : ℝ) * (8 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ *
          Φ ^ (a + b + 1) * (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) := by
    have hdi := hdet ω hω i
    have hG_le4 : ‖minorResolvent (H ω) ∅ z i i‖ ≤ 4 := hdi.2.1.trans (by norm_num)
    have hS_le4 : ‖isoDiagApprox H P (H ω) z M i‖ ≤ 4 := hdi.2.2.2.2.2.2.2.2.2.1
    have hE_le : ‖isoDiagRem H P (H ω) z M i‖ ≤ (Real.sqrt N)⁻¹ :=
      hdi.2.2.2.2.2.2.2.2.2.2.1
    have hD_ne : isoDiagDenom H P (H ω) z i ≠ 0 := hdi.2.2.2.2.2.2.2.2.2.2.2.1
    have hGS_diff : minorResolvent (H ω) ∅ z i i - isoDiagApprox H P (H ω) z M i =
        isoDiagRem H P (H ω) z M i := by
      have h := minorResolvent_self_eq_isoDiagApprox_add_rem H P (hW.isHermitian ω) hzim_ne
        i hD_ne M
      linear_combination h
    have hpow_diff :
        ‖minorResolvent (H ω) ∅ z i i ^ (a + 1) * star (minorResolvent (H ω) ∅ z i i) ^ b -
          isoDiagApprox H P (H ω) z M i ^ (a + 1) *
            star (isoDiagApprox H P (H ω) z M i) ^ b‖ ≤
        (2 * p : ℝ) * (4 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ := by
      set G := minorResolvent (H ω) ∅ z i i
      set S := isoDiagApprox H P (H ω) z M i
      have hsplit : G ^ (a + 1) * star G ^ b - S ^ (a + 1) * star S ^ b =
          (G ^ (a + 1) - S ^ (a + 1)) * star G ^ b + S ^ (a + 1) * (star G ^ b - star S ^ b) := by
        ring
      rw [hsplit]
      have h1 : ‖(G ^ (a + 1) - S ^ (a + 1)) * star G ^ b‖ ≤
          ((a + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (a + b) * (Real.sqrt N)⁻¹ := by
        rw [norm_mul, norm_pow, norm_star]
        have hd := norm_pow_sub_pow_le hG_le4 hS_le4 (a + 1)
        rw [Nat.add_sub_cancel, hGS_diff] at hd
        calc ‖G ^ (a + 1) - S ^ (a + 1)‖ * ‖G‖ ^ b
            ≤ (((a + 1 : ℕ) : ℝ) * (4 : ℝ) ^ a * (Real.sqrt N)⁻¹) * (4 : ℝ) ^ b :=
              mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hE_le (by positivity)))
                (pow_le_pow_left₀ (norm_nonneg _) hG_le4 b) (by positivity) (by positivity)
          _ = ((a + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ a * (4 : ℝ) ^ b) * (Real.sqrt N)⁻¹ := by ring
          _ = ((a + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (a + b) * (Real.sqrt N)⁻¹ := by rw [← pow_add]
      have h2 : ‖S ^ (a + 1) * (star G ^ b - star S ^ b)‖ ≤
          (b : ℝ) * (4 : ℝ) ^ (a + b) * (Real.sqrt N)⁻¹ := by
        rcases b with _ | b'
        · simp
        · rw [norm_mul, norm_pow]
          have hst : star G ^ (b' + 1) - star S ^ (b' + 1) =
              star (G ^ (b' + 1) - S ^ (b' + 1)) := by simp
          rw [hst, norm_star]
          have hd := norm_pow_sub_pow_le hG_le4 hS_le4 (b' + 1)
          rw [Nat.add_sub_cancel, hGS_diff] at hd
          calc ‖S‖ ^ (a + 1) * ‖G ^ (b' + 1) - S ^ (b' + 1)‖
              ≤ (4 : ℝ) ^ (a + 1) * (((b' + 1 : ℕ) : ℝ) * (4 : ℝ) ^ b' * (Real.sqrt N)⁻¹) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS_le4 _)
                  (hd.trans (mul_le_mul_of_nonneg_left hE_le (by positivity)))
                  (norm_nonneg _) (by positivity)
            _ = ((b' + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ (a + 1) * (4 : ℝ) ^ b') * (Real.sqrt N)⁻¹ := by
                ring
            _ = ((b' + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (a + (b' + 1)) * (Real.sqrt N)⁻¹ := by
                rw [← pow_add]; congr 3; omega
      have hab_le : a + 1 + b ≤ 2 * p := by omega
      have hab_real : ((a + 1 : ℕ) : ℝ) + (b : ℝ) ≤ (2 * p : ℝ) := by exact_mod_cast hab_le
      have h4le : (4 : ℝ) ^ (a + b) ≤ (4 : ℝ) ^ (2 * p) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc ‖(G ^ (a + 1) - S ^ (a + 1)) * star G ^ b + S ^ (a + 1) * (star G ^ b - star S ^ b)‖
          ≤ ((a + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (a + b) * (Real.sqrt N)⁻¹ +
            (b : ℝ) * (4 : ℝ) ^ (a + b) * (Real.sqrt N)⁻¹ :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = (((a + 1 : ℕ) : ℝ) + (b : ℝ)) * (4 : ℝ) ^ (a + b) * (Real.sqrt N)⁻¹ := by ring
        _ ≤ (2 * p : ℝ) * (4 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hab_real h4le (by positivity) (by positivity)) (by positivity)
    have hWT_bd : ‖isoLin (H ω) z v i‖ * ‖isoT (H ω) z v i‖ ^ a * ‖isoT (H ω) z v i‖ ^ b ≤
        (2 : ℝ) ^ (2 * p) * Φ ^ (a + b + 1) := by
      have hW_le := hdi.2.2.1
      have hT_le := hdi.2.2.2.2.2.2.2.1
      have h2le : (2 : ℝ) ^ (a + b) ≤ (2 : ℝ) ^ (2 * p) :=
        pow_le_pow_right₀ one_le_two (by omega)
      have hΦpow : Φ ^ (2 * (a + b) + 1) ≤ Φ ^ (a + b + 1) :=
        pow_le_pow_of_le_one hΦ_nn hΦ_le1 (by omega)
      calc ‖isoLin (H ω) z v i‖ * ‖isoT (H ω) z v i‖ ^ a * ‖isoT (H ω) z v i‖ ^ b
          ≤ Φ * (2 * Φ ^ 2) ^ a * (2 * Φ ^ 2) ^ b :=
            mul_le_mul (mul_le_mul hW_le (pow_le_pow_left₀ (norm_nonneg _) hT_le a)
              (by positivity) hΦ_nn) (pow_le_pow_left₀ (norm_nonneg _) hT_le b)
              (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ a * (2 : ℝ) ^ b) * (Φ * (Φ ^ (2 * a) * Φ ^ (2 * b))) := by
            simp_rw [mul_pow, ← pow_mul]; ring
        _ = (2 : ℝ) ^ (a + b) * Φ ^ (2 * (a + b) + 1) := by
            rw [← pow_add, ← pow_add, ← pow_succ']
            congr 2; omega
        _ ≤ (2 : ℝ) ^ (2 * p) * Φ ^ (a + b + 1) :=
            mul_le_mul h2le hΦpow (by positivity) (by positivity)
    have hZi_le : ‖Z_i i ω‖ ≤ ‖Z ω‖ + 8 * Φ := hdi.2.2.2.2.2.2.2.2.2.2.2.2
    have hexp_eq : (p - 1 - a) + (p - b) = 2 * p - (a + b + 1) := by omega
    dsimp only [rem_term]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_star,
      norm_pow, norm_pow, norm_star, ← pow_add, hexp_eq]
    calc ‖Z_i i ω‖ ^ (2 * p - (a + b + 1)) *
          (‖minorResolvent (H ω) ∅ z i i ^ (a + 1) * star (minorResolvent (H ω) ∅ z i i) ^ b -
              isoDiagApprox H P (H ω) z M i ^ (a + 1) *
                star (isoDiagApprox H P (H ω) z M i) ^ b‖ *
            ‖isoLin (H ω) z v i‖ * ‖isoT (H ω) z v i‖ ^ a * ‖isoT (H ω) z v i‖ ^ b)
        ≤ (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) *
          (((2 * p : ℝ) * (4 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹) *
            ((2 : ℝ) ^ (2 * p) * Φ ^ (a + b + 1))) := by
          refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hZi_le _) ?_
            (by positivity) (by positivity)
          rw [mul_assoc _ ‖isoLin (H ω) z v i‖, mul_assoc _ (‖isoLin (H ω) z v i‖ * _)]
          exact mul_le_mul hpow_diff hWT_bd (by positivity) (by positivity)
      _ = (2 * p : ℝ) * (8 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ *
            Φ ^ (a + b + 1) * (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) := by
          have h42 : (4 : ℝ) ^ (2 * p) * (2 : ℝ) ^ (2 * p) = (8 : ℝ) ^ (2 * p) := by
            rw [← mul_pow]; norm_num
          rw [← h42]; ring
  -- Bound `‖∫ E_good.indicator (main_term i a b) ∂P‖` via `norm_integral_indicator_isoMainTerm_le`
  have hmain_int_bd (i : Fin N) (a b : ℕ) (ha : a < p) (hb : b ≤ p) :
      Integrable (E_good.indicator (main_term i a b)) P ∧
      ‖∫ ω, E_good.indicator (main_term i a b) ω ∂P‖ ≤
        C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) *
          (∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P +
            (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) +
        C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
        C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max *
          Real.sqrt (P.real E_ent_set) :=
    norm_integral_indicator_isoMainTerm_le hW hN hτ hz hv hΦ_lo hΦ_le1 p M a b hp ha hb i hK hmom
      hEgood_meas (fun ω hω ↦ (hdet ω hω i).1)
      (fun ω hω ↦ (hdet ω hω i).2.2.2.2.2.2.2.2.2.2.2.2)
  -- Integrability of `E_good.indicator tele` and `E_good.indicator (rem_term i a b)`
  have htele_int : Integrable (E_good.indicator tele) P :=
    Integrable.of_bound (htele_meas.indicator hEgood_meas).aestronglyMeasurable
      (16 * (p : ℝ) * Φ ^ 2 * (2 * (N : ℝ) + 8 * Φ) ^ (2 * p - 2))
      (.of_forall fun ω ↦ by
        by_cases hω : ω ∈ E_good
        · rw [Set.indicator_of_mem hω]
          exact (htele_pt ω hω).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity)
              (add_le_add (hZ_det ∅ (H ω) (hW.isHermitian ω)) le_rfl) _) (by positivity))
        · rw [Set.indicator_of_notMem hω, norm_zero]; positivity)
  have hrem_int (i : Fin N) (a b : ℕ) (ha : a < p) (hb : b ≤ p) :
      Integrable (E_good.indicator (rem_term i a b)) P :=
    Integrable.of_bound ((hrem_meas i a b).indicator hEgood_meas).aestronglyMeasurable
      ((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) *
        (2 * (N : ℝ) + 8 * Φ) ^ (2 * p - (a + b + 1)))
      (.of_forall fun ω ↦ by
        by_cases hω : ω ∈ E_good
        · rw [Set.indicator_of_mem hω]
          exact (hrem_pt ω hω i a b ha hb).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity)
              (add_le_add (hZ_det ∅ (H ω) (hW.isHermitian ω)) le_rfl) _) (by positivity))
        · rw [Set.indicator_of_notMem hω, norm_zero]; positivity)
  -- Helper: absorb `Φ^k * ∫ (‖Z‖ + 8Φ)^(2p - k)` via `iso_young_absorb`
  have habsorb (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * p) :
      Φ ^ k * ∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - k) ∂P ≤
        (2 : ℝ) ^ (2 * p) * θ * (∫ ω, ‖Z ω‖ ^ (2 * p) ∂P) +
        (2 : ℝ) ^ (2 * p) * (θ⁻¹ ^ (2 * p) + (8 : ℝ) ^ (2 * p)) * Φ ^ (2 * p) := by
    have hZsh_int : Integrable (fun ω ↦ (‖Z ω‖ + 8 * Φ) ^ (2 * p - k)) P :=
      Integrable.of_bound (((hZ_meas ∅).norm.add measurable_const).pow_const _).aestronglyMeasurable
        ((2 * (N : ℝ) + 8 * Φ) ^ (2 * p - k))
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
          exact pow_le_pow_left₀ (by positivity)
            (add_le_add (hZ_det ∅ (H ω) (hW.isHermitian ω)) le_rfl) _)
    rw [← integral_const_mul]
    have hdom : Integrable (fun ω ↦
        (2 : ℝ) ^ (2 * p) * θ * ‖Z ω‖ ^ (2 * p) +
          (2 : ℝ) ^ (2 * p) * (θ⁻¹ ^ (2 * p) + (8 : ℝ) ^ (2 * p)) * Φ ^ (2 * p)) P :=
      (hZ2p_int.const_mul _).add (integrable_const _)
    calc ∫ ω, Φ ^ k * (‖Z ω‖ + 8 * Φ) ^ (2 * p - k) ∂P
        ≤ ∫ ω, ((2 : ℝ) ^ (2 * p) * θ * ‖Z ω‖ ^ (2 * p) +
            (2 : ℝ) ^ (2 * p) * (θ⁻¹ ^ (2 * p) + (8 : ℝ) ^ (2 * p)) * Φ ^ (2 * p)) ∂P :=
          integral_mono (hZsh_int.const_mul _) hdom fun ω ↦
            iso_young_absorb (norm_nonneg _) hΦ_nn hθ0 hθ1 hk1 hk2
      _ = (2 : ℝ) ^ (2 * p) * θ * (∫ ω, ‖Z ω‖ ^ (2 * p) ∂P) +
          (2 : ℝ) ^ (2 * p) * (θ⁻¹ ^ (2 * p) + (8 : ℝ) ^ (2 * p)) * Φ ^ (2 * p) := by
          rw [integral_add (hZ2p_int.const_mul _) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
  -- Combine Part B integral bound
  set I_tot := ∫ ω, ‖Z ω‖ ^ (2 * p) ∂P
  set Y_rhs := (2 : ℝ) ^ (2 * p) * θ * I_tot +
      (2 : ℝ) ^ (2 * p) * (θ⁻¹ ^ (2 * p) + (8 : ℝ) ^ (2 * p)) * Φ ^ (2 * p)
  have hYrhs_nn : 0 ≤ Y_rhs := by
    have hI_nn : 0 ≤ I_tot := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
    dsimp only [Y_rhs]; positivity
  have hchoose_sum :
      ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
        ((Nat.choose (p - 1) a : ℝ) * (Nat.choose p b : ℝ)) ≤ (4 : ℝ) ^ p := by
    have hc1 : ∑ a ∈ Finset.range p, (Nat.choose (p - 1) a : ℝ) = (2 : ℝ) ^ (p - 1) := by
      rw [show p = (p - 1) + 1 by omega]
      exact_mod_cast Nat.sum_range_choose (p - 1)
    have hc2 : ∑ b ∈ Finset.range (p + 1), (Nat.choose p b : ℝ) = (2 : ℝ) ^ p := by
      exact_mod_cast Nat.sum_range_choose p
    calc ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
          ((Nat.choose (p - 1) a : ℝ) * (Nat.choose p b : ℝ))
        = (∑ a ∈ Finset.range p, (Nat.choose (p - 1) a : ℝ)) *
          (∑ b ∈ Finset.range (p + 1), (Nat.choose p b : ℝ)) := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ p := by rw [hc1, hc2]
      _ ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le p 1)) (by positivity)
      _ = (4 : ℝ) ^ p := by rw [← mul_pow]; norm_num
  have hpartB : ∫ ω, E_good.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)) ω ∂P ≤
      C_lead * Y_rhs +
      (4 : ℝ) ^ p * (C_main + C_row) * (2 * (N : ℝ)) ^ E_bad * P.real E_goodᶜ +
      (4 : ℝ) ^ p * C_row * K ^ d_max * (2 * (N : ℝ)) ^ E_ent * Real.sqrt (P.real E_ent_set) := by
    have hnn_int : 0 ≤ ∫ ω, E_good.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)) ω ∂P :=
      integral_nonneg fun ω ↦ by
        by_cases hω : ω ∈ E_good
        · rw [Set.indicator_of_mem hω]; positivity
        · simp [Set.indicator_of_notMem hω]
    have hcast_int :
        ((∫ ω, E_good.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)) ω ∂P : ℝ) : ℂ) =
          ∫ ω, ((E_good.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)) ω : ℝ) : ℂ) ∂P :=
      (integral_ofReal (f := E_good.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)))).symm
    rw [← Real.norm_of_nonneg hnn_int, ← Complex.norm_real, hcast_int]
    have hfn_eq : (fun ω ↦ ((E_good.indicator (fun ω ↦ ‖Z ω‖ ^ (2 * p)) ω : ℝ) : ℂ)) =
        fun ω ↦ E_good.indicator tele ω +
          ∑ i : Fin N, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
            coeff_ab i a b *
              (E_good.indicator (rem_term i a b) ω + E_good.indicator (main_term i a b) ω) := by
      funext ω
      by_cases hω : ω ∈ E_good
      · simp only [Set.indicator_of_mem hω]
        exact hdecomp_pt ω
      · simp only [Set.indicator_of_notMem hω, Complex.ofReal_zero, add_zero, mul_zero,
          Finset.sum_const_zero]
    rw [hfn_eq]
    have hsum_int : Integrable (fun ω ↦
        ∑ i : Fin N, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
          coeff_ab i a b *
            (E_good.indicator (rem_term i a b) ω + E_good.indicator (main_term i a b) ω)) P :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun a ha ↦
        integrable_finsetSum _ fun b hb ↦
          ((hrem_int i a b (Finset.mem_range.mp ha)
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))).add
            (hmain_int_bd i a b (Finset.mem_range.mp ha)
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))).1).const_mul _
    rw [integral_add htele_int hsum_int]
    -- Bound integral of `E_good.indicator tele`
    have htele_bd : ‖∫ ω, E_good.indicator tele ω ∂P‖ ≤ 16 * (p : ℝ) * Y_rhs := by
      have hZsh_int : Integrable (fun ω ↦ (‖Z ω‖ + 8 * Φ) ^ (2 * p - 2)) P :=
        Integrable.of_bound
          (((hZ_meas ∅).norm.add measurable_const).pow_const _).aestronglyMeasurable
          ((2 * (N : ℝ) + 8 * Φ) ^ (2 * p - 2))
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
            exact pow_le_pow_left₀ (by positivity)
              (add_le_add (hZ_det ∅ (H ω) (hW.isHermitian ω)) le_rfl) _)
      calc ‖∫ ω, E_good.indicator tele ω ∂P‖
          ≤ ∫ ω, ‖E_good.indicator tele ω‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, 16 * (p : ℝ) * Φ ^ 2 * (‖Z ω‖ + 8 * Φ) ^ (2 * p - 2) ∂P :=
            integral_mono htele_int.norm (hZsh_int.const_mul _) fun ω ↦ by
              by_cases hω : ω ∈ E_good
              · rw [Set.indicator_of_mem hω]; exact htele_pt ω hω
              · rw [Set.indicator_of_notMem hω, norm_zero]; positivity
        _ = 16 * (p : ℝ) * (Φ ^ 2 * ∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - 2) ∂P) := by
            rw [integral_const_mul, mul_assoc]
        _ ≤ 16 * (p : ℝ) * Y_rhs :=
            mul_le_mul_of_nonneg_left (habsorb 2 (by norm_num) (by omega)) (by positivity)
    -- Bound integral of `∑ i, ∑ a, ∑ b, coeff_ab * (rem + main)`
    have hsum_bd : ‖∫ ω, (∑ i : Fin N, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p + 1),
          coeff_ab i a b *
            (E_good.indicator (rem_term i a b) ω + E_good.indicator (main_term i a b) ω)) ∂P‖ ≤
        (4 : ℝ) ^ p * ((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) + C_main) * Y_rhs +
        (4 : ℝ) ^ p * (C_main + C_row) * (2 * (N : ℝ)) ^ E_bad * P.real E_goodᶜ +
        (4 : ℝ) ^ p * C_row * K ^ d_max * (2 * (N : ℝ)) ^ E_ent *
          Real.sqrt (P.real E_ent_set) :=
      isoRecursion_sum_bound hN hp hK hΦ_nn hΦ_le1 hCmain_nn hCrow_nn hYrhs_nn hv_sum_le
        (hZ_meas ∅) (fun ω ↦ hZ_det ∅ (H ω) (hW.isHermitian ω)) hrem_int hrem_pt hmain_int_bd
        habsorb hchoose_sum
    exact (norm_add_le _ _).trans (by dsimp only [C_lead]; linarith)
  -- Final absorption: `I_tot ≤ (1/2) * I_tot + RHS/2`
  have hpow_bad_A : (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ ≤
      (2 * (N : ℝ)) ^ E_bad * P.real E_goodᶜ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2N_ge1 (by dsimp only [E_bad]; omega))
      measureReal_nonneg
  have hI_nn : 0 ≤ I_tot := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hClead_Y : C_lead * Y_rhs ≤
      (1 / 2) * I_tot +
      C_lead * (2 : ℝ) ^ (2 * p) * (θ⁻¹ ^ (2 * p) + (8 : ℝ) ^ (2 * p)) * Φ ^ (2 * p) := by
    dsimp only [Y_rhs]
    have h1 : C_lead * ((2 : ℝ) ^ (2 * p) * θ * I_tot) ≤ (1 / 2) * I_tot := by
      rw [show C_lead * ((2 : ℝ) ^ (2 * p) * θ * I_tot) =
        (C_lead * (2 : ℝ) ^ (2 * p) * θ) * I_tot by ring]
      exact mul_le_mul_of_nonneg_right hClead_theta hI_nn
    linarith
  have h2pow_bad : (2 * (N : ℝ)) ^ E_bad = (2 : ℝ) ^ E_bad * (N : ℝ) ^ E_bad := mul_pow _ _ _
  have h2pow_ent : (2 * (N : ℝ)) ^ E_ent = (2 : ℝ) ^ E_ent * (N : ℝ) ^ E_ent := mul_pow _ _ _
  have htot : I_tot ≤
      (1 / 2) * I_tot +
      C_lead * (2 : ℝ) ^ (2 * p) * (θ⁻¹ ^ (2 * p) + (8 : ℝ) ^ (2 * p)) * Φ ^ (2 * p) +
      (1 + (4 : ℝ) ^ p * (C_main + C_row)) * ((2 : ℝ) ^ E_bad * (N : ℝ) ^ E_bad) *
        P.real E_goodᶜ +
      (4 : ℝ) ^ p * C_row * K ^ d_max * ((2 : ℝ) ^ E_ent * (N : ℝ) ^ E_ent) *
        Real.sqrt (P.real E_ent_set) := by
    change I_tot = _ at hsplit_int
    rw [← h2pow_bad, ← h2pow_ent]
    linarith [hsplit_int, hpartA, hpartB, hpow_bad_A, hClead_Y]
  change I_tot ≤ _
  dsimp only [C_mom, C_bad, C_ent]
  linarith

end MomentRecursion

end ProbabilityTheory

module

public import PaperLib.Probability.ParabolicSPDE.ShigaRiemann

@[expose] public section

namespace ProbabilityTheory.Shiga

open MeasureTheory ProbabilityTheory Filter Topology Real Finset Set
open scoped NNReal ENNReal
open TauCeti

/-! ### Step-wise `L²` / `L¹` proximity of discrete and canonical mode functionals -/

section StepwiseModeProximity

private lemma abs_le_mul_exp_of_tem' {u₀ : ℝ → ℝ} {lam C : ℝ}
    (hC : ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C) (x : ℝ) :
    |u₀ x| ≤ C * exp (lam * |x|) := by
  have h1 := hC x
  have h2 : exp (-lam * |x|) = (exp (lam * |x|))⁻¹ := by rw [neg_mul, exp_neg]
  rw [h2, mul_inv_le_iff₀ (exp_pos _)] at h1
  exact h1

private lemma memLp_exp_neg_abs : MemLp (fun y : ℝ ↦ exp (-|y|)) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (continuous_exp.comp continuous_abs.neg).aestronglyMeasurable).2 ?_
  have heq : (fun y : ℝ ↦ (exp ∘ (-abs)) y ^ 2) = fun y ↦ exp (-(2 : ℝ) * |y|) := by
    ext y; dsimp only [Function.comp_apply, Pi.neg_apply]
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [heq]; exact integrable_exp_neg_mul_abs two_pos

private lemma shigaStepSize_props
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ) (n : ℕ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    0 < shigaStepSize b M_h n ∧ shigaStepSize b M_h n ≤ 1 ∧
      shigaStepSize b M_h n ≤ 1 / ((n : ℝ) + 1) ∧
      Continuous (fun y ↦ shigaHeatFlow (shigaStepSize b M_h n) φ y) := by
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hsupp
  exact ⟨shigaStepSize_pos b M_h n, shigaStepSize_le_one b M_h n,
    shigaStepSize_le_inv b M_h n,
    continuous_shigaHeatFlow_space_of_bounded (shigaStepSize_pos b M_h n)
      hφ.aestronglyMeasurable (M := Mφ) fun y ↦ by simpa [Real.norm_eq_abs] using hMφ y⟩

private lemma shigaDiscU_canU_props
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) {C_half : ℝ}
    (hChalf : ∀ x, |u₀ x| * exp (-(1 / 2 : ℝ) * |x|) ≤ C_half)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n j : ℕ) (u : ℝ≥0) (ω : ShigaCoin) :
    Continuous (fun y ↦ shigaDiscU γ u₀ b h M_h n j ω y) ∧
      Continuous (fun y ↦ shigaCanU γ u₀ b h M_h n u ω y) ∧
      (∀ y, 0 ≤ shigaDiscU γ u₀ b h M_h n j ω y) ∧
      (∀ y, 0 ≤ shigaCanU γ u₀ b h M_h n u ω y) :=
  ⟨continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω,
    (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω).comp
      (continuous_const.prodMk continuous_id),
    fun y ↦ shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω y,
    fun y ↦ shigaCanU_nonneg γ u₀ b h M_h n u ω y⟩

/-- Uniform step-wise `L²` proximity between `shigaDiscA` and `shigaCanModeB` for fixed `k`. -/
lemma tendsto_sup_integral_sq_shigaDiscA_sub_modeB
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (T k : ℕ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, (shigaDiscA γ u₀ b h M_h n φ j k ω -
          shigaCanModeB γ u₀ b h M_h n φ k u ω) ^ 2 ∂shigaCoinMeasure ≤ ε := by
  have hγpos : 0 < γ := by linarith
  have hφc : Continuous φ := hφ.continuous
  have hh_bdd : ∀ l y, |h l y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hu₀_tem (1 / 4) (by norm_num)
  have hC₀0 : 0 ≤ C₀ := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC₀ 0)
  have hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp ((1 / 4 : ℝ) * |x|) :=
    abs_le_mul_exp_of_tem' hC₀
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaDiscU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn (by norm_num : (0 : ℝ) < 1 / 4)
      hC₀0 hu₀_exp b hh_meas hh_summ hh_sum (T + 1) (p := 1) le_rfl
  obtain ⟨C₁, hC₁0, hC₁⟩ := shigaHeatFlow_first_order_bound hφ hsupp
  have hφ2_supp : HasCompactSupport (fun y : ℝ ↦ (φ y) ^ 2) :=
    hsupp.comp_left (zero_pow two_ne_zero)
  obtain ⟨Cφ2, hCφ20, hCφ2⟩ :=
    exists_abs_le_exp_neg_of_hasCompactSupport (hφc.pow 2) hφ2_supp
  have hφ2_int : Integrable (fun y : ℝ ↦ (φ y) ^ 2) volume :=
    (hφc.pow 2).integrable_of_hasCompactSupport hφ2_supp
  set Iφ : ℝ := ∫ y : ℝ, (φ y) ^ 2
  have hIφ0 : 0 ≤ Iφ := integral_nonneg fun _ ↦ sq_nonneg _
  set Iexp : ℝ := ∫ y : ℝ, exp (-(1 / 2 : ℝ) * |y|)
  have hIexp0 : 0 ≤ Iexp := integral_nonneg fun _ ↦ (exp_pos _).le
  have hφ_lp : MemLp φ 2 volume := hφc.memLp_of_hasCompactSupport hsupp
  intro ε hε
  set K₁ : ℝ := 12 * C₁ ^ 2 * (1 + CU) * Iexp
  have hK₁0 : 0 ≤ K₁ := by positivity
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, K₁ * (1 / ((N₁ : ℝ) + 1)) ≤ ε / 4 := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 * K₁ / ε)
    refine ⟨N₁, ?_⟩
    have hpos : (0 : ℝ) < (N₁ : ℝ) + 1 := by positivity
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have h1 : 4 * K₁ < ((N₁ : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).1 (lt_trans hN₁ (lt_add_one _))
    linarith
  set K₂ : ℝ := 4 * Cφ2 * (1 + CU) * Iexp
  have hK₂0 : 0 ≤ K₂ := by positivity
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, K₂ * (2 : ℝ)⁻¹ ^ N₂ ≤ ε / 4 := by
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one
      (show (0 : ℝ) < ε / (4 * (K₂ + 1)) by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨N₂, ?_⟩
    have hpos : (0 : ℝ) < 4 * (K₂ + 1) := by positivity
    calc K₂ * (2 : ℝ)⁻¹ ^ N₂
        ≤ K₂ * (ε / (4 * (K₂ + 1))) := mul_le_mul_of_nonneg_left hN₂.le hK₂0
      _ ≤ (K₂ + 1) * (ε / (4 * (K₂ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp [hpos.ne']
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, 4 * Iφ * (1 / ((N₃ : ℝ) + 1)) ≤ ε / 4 := by
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (16 * Iφ / ε)
    refine ⟨N₃, ?_⟩
    have hpos : (0 : ℝ) < (N₃ : ℝ) + 1 := by positivity
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have h1 : 16 * Iφ < ((N₃ : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).1 (lt_trans hN₃ (lt_add_one _))
    linarith
  obtain ⟨N₄, hN₄⟩ :=
    tendsto_sup_integral_rpow_sub_rpow_sq_mul_sq hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφc hsupp T (ε / 16) (by positivity)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn j hj u hu hdist ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn4 : N₄ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  set δ : ℝ := shigaStepSize b M_h n
  obtain ⟨hδpos, hδle1, hδinv, hPφ_cont⟩ := shigaStepSize_props b M_h n hφc hsupp
  obtain ⟨Mj, hMj0, hMj⟩ :=
    exists_shigaDiscU_le (γ := γ) hu₀_cont hu₀_nn b hh_bdd n j
  have h1len : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hCU' : ∀ y, ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure ≤
      CU * exp ((1 / 2 : ℝ) * |y|) := fun y ↦ by
    have h1 := hCU n j hj y
    have hcoef : 2 * ((1 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [hcoef] at h1; simpa using h1
  have hpt : ∀ ω,
      (shigaDiscA γ u₀ b h M_h n φ j k ω - shigaCanModeB γ u₀ b h M_h n φ k u ω) ^ 2 ≤
        4 * (3 * (C₁ * δ) ^ 2 *
            (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|)) +
          (2 : ℝ)⁻¹ ^ (n + k + 2) *
            (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2) +
          ((n + 1 : ℝ)⁻¹) ^ 2 * Iφ +
          ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
            (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) := fun ω ↦ by
    set d : ℝ → ℝ := fun y ↦ shigaDiscU γ u₀ b h M_h n j ω y
    set U : ℝ → ℝ := fun y ↦ shigaCanU γ u₀ b h M_h n u ω y
    obtain ⟨hd_cont, hU_cont, hd_nn, hU_nn⟩ :=
      shigaDiscU_canU_props (γ := γ) hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n j u ω
    have hs_meas : Measurable (fun y ↦ shigaSigma γ (n + 1 : ℝ) (d y)) :=
      (measurable_shigaSigma γ (n + 1 : ℝ)).comp hd_cont.measurable
    have hs_nn : ∀ y, 0 ≤ shigaSigma γ (n + 1 : ℝ) (d y) := fun y ↦
      shigaSigma_nonneg (by positivity)
    have hs_le_rpow : ∀ y, shigaSigma γ (n + 1 : ℝ) (d y) ≤ (d y) ^ γ := fun y ↦
      shigaSigma_le_rpow (hd_nn y)
    have hs_le_M : ∀ y, shigaSigma γ (n + 1 : ℝ) (d y) ≤ Mj ^ γ := fun y ↦
      (hs_le_rpow y).trans (rpow_le_rpow (hd_nn y) (hMj ω y) hγpos.le)
    let g₁ : ℝ → ℝ := fun y ↦
      shigaSigma γ (n + 1 : ℝ) (d y) * (shigaHeatFlow δ φ y - φ y)
    let g₂ : ℝ → ℝ := fun y ↦ shigaSigma γ (n + 1 : ℝ) (d y) * φ y
    let g₃ : ℝ → ℝ := fun y ↦ (shigaSigma γ (n + 1 : ℝ) (d y) - (d y) ^ γ) * φ y
    let g₄ : ℝ → ℝ := fun y ↦ ((d y) ^ γ - (U y) ^ γ) * φ y
    have hg₁_lp : MemLp g₁ 2 volume :=
      (memLp_exp_neg_abs.const_mul (Mj ^ γ * (C₁ * δ))).mono
        (hs_meas.mul (hPφ_cont.sub hφc).measurable).aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (by positivity) (exp_pos _).le)]
          dsimp only [g₁]; rw [abs_mul, abs_of_nonneg (hs_nn y), mul_assoc]
          exact mul_le_mul (hs_le_M y) (hC₁ δ ⟨hδpos.le, hδle1⟩ y)
            (abs_nonneg _) (by positivity))
    have hg₂_lp : MemLp g₂ 2 volume :=
      (hφ_lp.const_mul (Mj ^ γ)).mono (hs_meas.mul hφc.measurable).aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (rpow_nonneg hMj0 _), abs_of_nonneg (hs_nn y)]
          exact mul_le_mul_of_nonneg_right (hs_le_M y) (abs_nonneg _))
    have hg₃_lp : MemLp g₃ 2 volume :=
      (hφ_lp.const_mul ((n + 1 : ℝ)⁻¹)).mono
        (((hs_meas.sub (hd_cont.measurable.pow_const γ)).mul hφc.measurable).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))]
          exact mul_le_mul_of_nonneg_right
            (abs_shigaSigma_sub_rpow_le hγ₁ hγ₂ h1len (hd_nn y)) (abs_nonneg _))
    have hg₄_cont : Continuous g₄ :=
      ((hd_cont.rpow_const fun _ ↦ Or.inr hγpos.le).sub
        (hU_cont.rpow_const fun _ ↦ Or.inr hγpos.le)).mul hφc
    have hg₄_lp : MemLp g₄ 2 volume :=
      hg₄_cont.memLp_of_hasCompactSupport hsupp.mul_left
    have hf₁_int : Integrable (fun y ↦ g₁ y * shigaBasisClamp b n k y) volume :=
      hg₁_lp.integrable_mul (memLp_shigaBasisClamp b n k)
    have hf₂_int : Integrable
        (fun y ↦ g₂ y * (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y)) volume :=
      hg₂_lp.integrable_mul ((memLp_shigaBasisClamp b n k).sub (Lp.memLp (b k)))
    have hf₃_int : Integrable (fun y ↦ g₃ y * (b k : ℝ → ℝ) y) volume :=
      hg₃_lp.integrable_mul (Lp.memLp (b k))
    have hf₄_int : Integrable (fun y ↦ g₄ y * (b k : ℝ → ℝ) y) volume :=
      hg₄_lp.integrable_mul (Lp.memLp (b k))
    have hA_eq : shigaDiscA γ u₀ b h M_h n φ j k ω =
        ∫ y : ℝ, shigaSigma γ (n + 1 : ℝ) (d y) *
          shigaBasisClamp b n k y * shigaHeatFlow δ φ y := rfl
    have hA_int : Integrable (fun y ↦ shigaSigma γ (n + 1 : ℝ) (d y) *
        shigaBasisClamp b n k y * shigaHeatFlow δ φ y) volume := by
      have heq : (fun y ↦ shigaSigma γ (n + 1 : ℝ) (d y) *
            shigaBasisClamp b n k y * shigaHeatFlow δ φ y) =
          fun y ↦ g₁ y * shigaBasisClamp b n k y + g₂ y * shigaBasisClamp b n k y := by
        ext y; dsimp only [g₁, g₂]; ring
      rw [heq]; exact hf₁_int.add (hg₂_lp.integrable_mul (memLp_shigaBasisClamp b n k))
    have hB_int : Integrable (fun y ↦ (U y) ^ γ * (b k : ℝ → ℝ) y * φ y) volume := by
      have hUφ_lp : MemLp (fun y ↦ (U y) ^ γ * φ y) 2 volume :=
        ((hU_cont.rpow_const fun _ ↦ Or.inr hγpos.le).mul hφc).memLp_of_hasCompactSupport
          hsupp.mul_left
      have heq : (fun y ↦ (U y) ^ γ * (b k : ℝ → ℝ) y * φ y) =
          fun y ↦ ((U y) ^ γ * φ y) * (b k : ℝ → ℝ) y := by ext y; ring
      rw [heq]; exact hUφ_lp.integrable_mul (Lp.memLp (b k))
    have hdiff_eq : shigaDiscA γ u₀ b h M_h n φ j k ω -
          shigaCanModeB γ u₀ b h M_h n φ k u ω =
        (∫ y : ℝ, g₁ y * shigaBasisClamp b n k y) +
        (∫ y : ℝ, g₂ y * (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y)) +
        (∫ y : ℝ, g₃ y * (b k : ℝ → ℝ) y) +
        (∫ y : ℝ, g₄ y * (b k : ℝ → ℝ) y) := by
      have hf₁₂ : Integrable (fun y ↦ g₁ y * shigaBasisClamp b n k y +
          g₂ y * (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y)) volume :=
        hf₁_int.add hf₂_int
      have hf₁₂₃ : Integrable (fun y ↦ (g₁ y * shigaBasisClamp b n k y +
          g₂ y * (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y)) +
          g₃ y * (b k : ℝ → ℝ) y) volume :=
        hf₁₂.add hf₃_int
      rw [hA_eq, shigaCanModeB_def, ← integral_sub hA_int hB_int,
        ← integral_add hf₁_int hf₂_int,
        ← integral_add hf₁₂ hf₃_int,
        ← integral_add hf₁₂₃ hf₄_int]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [g₁, g₂, g₃, g₄, d, U]; ring
    set a₁ : ℝ := ∫ y : ℝ, g₁ y * shigaBasisClamp b n k y
    set a₂ : ℝ := ∫ y : ℝ, g₂ y * (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y)
    set a₃ : ℝ := ∫ y : ℝ, g₃ y * (b k : ℝ → ℝ) y
    set a₄ : ℝ := ∫ y : ℝ, g₄ y * (b k : ℝ → ℝ) y
    have hsq4 : (a₁ + a₂ + a₃ + a₄) ^ 2 ≤
        4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
        sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]
    have ha₁ : a₁ ^ 2 ≤ 3 * (C₁ * δ) ^ 2 * ∫ y : ℝ, (d y) ^ (2 * γ) * exp (-|y|) := by
      have hg₁_sq : ∫ y : ℝ, (g₁ y) ^ 2 ≤
          (C₁ * δ) ^ 2 * ∫ y : ℝ, (d y) ^ (2 * γ) * exp (-|y|) := by
        have hdom_int : Integrable (fun y : ℝ ↦ (d y) ^ (2 * γ) * exp (-|y|)) volume := by
          have hexp1 : Integrable (fun y : ℝ ↦ exp (-|y|)) volume := by
            simpa [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
          refine (hexp1.const_mul (Mj ^ (2 * γ))).mono'
            (((hd_cont.measurable.pow_const (2 * γ)).mul
              (continuous_exp.comp continuous_abs.neg).measurable).aestronglyMeasurable)
            (.of_forall fun y ↦ ?_)
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (rpow_nonneg (hd_nn y) _) (exp_pos _).le)]
          exact mul_le_mul_of_nonneg_right
            (rpow_le_rpow (hd_nn y) (hMj ω y) (by positivity)) (exp_pos _).le
        rw [← integral_const_mul]
        refine integral_mono hg₁_lp.integrable_sq (hdom_int.const_mul _) fun y ↦ ?_
        have h2γ : (d y ^ γ) ^ 2 = (d y) ^ (2 * γ) := by
          rw [← rpow_natCast, ← rpow_mul (hd_nn y), Nat.cast_ofNat, mul_comm γ 2]
        have hexp_le : (exp (-|y|)) ^ 2 ≤ exp (-|y|) := by
          have h1 : exp (-|y|) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))
          nlinarith [exp_pos (-|y|)]
        have hdiff_sq : (shigaHeatFlow δ φ y - φ y) ^ 2 ≤ (C₁ * δ) ^ 2 * exp (-|y|) := by
          rw [← sq_abs]
          calc |shigaHeatFlow δ φ y - φ y| ^ 2
              ≤ (C₁ * δ * exp (-|y|)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hC₁ δ ⟨hδpos.le, hδle1⟩ y) 2
            _ = (C₁ * δ) ^ 2 * (exp (-|y|)) ^ 2 := mul_pow _ _ _
            _ ≤ (C₁ * δ) ^ 2 * exp (-|y|) :=
                mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
        dsimp only [g₁]; rw [mul_pow]
        calc (shigaSigma γ (n + 1 : ℝ) (d y)) ^ 2 * (shigaHeatFlow δ φ y - φ y) ^ 2
            ≤ ((d y) ^ γ) ^ 2 * ((C₁ * δ) ^ 2 * exp (-|y|)) :=
              mul_le_mul (pow_le_pow_left₀ (hs_nn y) (hs_le_rpow y) 2)
                hdiff_sq (sq_nonneg _) (sq_nonneg _)
          _ = (C₁ * δ) ^ 2 * ((d y) ^ (2 * γ) * exp (-|y|)) := by rw [h2γ]; ring
      calc a₁ ^ 2
          ≤ (∫ y : ℝ, (g₁ y) ^ 2) * (∫ y : ℝ, (shigaBasisClamp b n k y) ^ 2) :=
            sq_integral_mul_le_sq hg₁_lp (memLp_shigaBasisClamp b n k)
        _ ≤ ((C₁ * δ) ^ 2 * ∫ y : ℝ, (d y) ^ (2 * γ) * exp (-|y|)) * 3 :=
            mul_le_mul hg₁_sq (integral_sq_shigaBasisClamp_le_three b n k)
              (integral_nonneg fun _ ↦ sq_nonneg _)
              (mul_nonneg (sq_nonneg _)
                (integral_nonneg fun y ↦ mul_nonneg (rpow_nonneg (hd_nn y) _) (exp_pos _).le))
        _ = 3 * (C₁ * δ) ^ 2 * ∫ y : ℝ, (d y) ^ (2 * γ) * exp (-|y|) := by ring
    have ha₂ : a₂ ^ 2 ≤ (2 : ℝ)⁻¹ ^ (n + k + 2) *
        ∫ y : ℝ, (d y) ^ (2 * γ) * (φ y) ^ 2 := by
      have hg₂_sq : ∫ y : ℝ, (g₂ y) ^ 2 ≤ ∫ y : ℝ, (d y) ^ (2 * γ) * (φ y) ^ 2 := by
        have hdom_int : Integrable (fun y : ℝ ↦ (d y) ^ (2 * γ) * (φ y) ^ 2) volume :=
          ((hd_cont.rpow_const fun _ ↦ Or.inr (by positivity)).mul
            (hφc.pow 2)).integrable_of_hasCompactSupport hφ2_supp.mul_left
        refine integral_mono hg₂_lp.integrable_sq hdom_int fun y ↦ ?_
        have h2γ : (d y ^ γ) ^ 2 = (d y) ^ (2 * γ) := by
          rw [← rpow_natCast, ← rpow_mul (hd_nn y), Nat.cast_ofNat, mul_comm γ 2]
        dsimp only [g₂]; rw [mul_pow, ← h2γ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hs_nn y) (hs_le_rpow y) 2) (sq_nonneg _)
      calc a₂ ^ 2
          ≤ (∫ y : ℝ, (g₂ y) ^ 2) *
              (∫ y : ℝ, (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y) ^ 2) :=
            sq_integral_mul_le_sq hg₂_lp ((memLp_shigaBasisClamp b n k).sub (Lp.memLp (b k)))
        _ ≤ (∫ y : ℝ, (d y) ^ (2 * γ) * (φ y) ^ 2) * (2 : ℝ)⁻¹ ^ (n + k + 2) :=
            mul_le_mul hg₂_sq (integral_sq_shigaBasisClamp_sub_le b n k)
              (integral_nonneg fun _ ↦ sq_nonneg _)
              (integral_nonneg fun y ↦ mul_nonneg (rpow_nonneg (hd_nn y) _) (sq_nonneg _))
        _ = (2 : ℝ)⁻¹ ^ (n + k + 2) *
              ∫ y : ℝ, (d y) ^ (2 * γ) * (φ y) ^ 2 := mul_comm _ _
    have ha₃ : a₃ ^ 2 ≤ ((n + 1 : ℝ)⁻¹) ^ 2 * Iφ := by
      refine (sq_integral_mul_basis_le b hg₃_lp k).trans ?_
      rw [← integral_const_mul]
      refine integral_mono hg₃_lp.integrable_sq (hφ2_int.const_mul _) fun y ↦ ?_
      dsimp only [g₃]; rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_shigaSigma_sub_rpow_le hγ₁ hγ₂ h1len (hd_nn y)) 2
    have ha₄ : a₄ ^ 2 ≤ ∫ y : ℝ, ((d y) ^ γ - (U y) ^ γ) ^ 2 * (φ y) ^ 2 := by
      refine (sq_integral_mul_basis_le b hg₄_lp k).trans (le_of_eq ?_)
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [g₄]; ring)
    rw [hdiff_eq]
    calc (a₁ + a₂ + a₃ + a₄) ^ 2
        ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := hsq4
      _ ≤ _ := by linarith
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨ω_rep, hC_rep, _, hD_rep⟩ :=
    shigaCanU_shigaDiscU_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hint_lhs : Integrable (fun ω ↦ (shigaDiscA γ u₀ b h M_h n φ j k ω -
      shigaCanModeB γ u₀ b h M_h n φ k u ω) ^ 2) shigaCoinMeasure := by
    have heq : (fun ω ↦ (shigaDiscA γ u₀ b h M_h n φ j k ω -
          shigaCanModeB γ u₀ b h M_h n φ k u ω) ^ 2) =
        fun ω ↦ (shigaDiscA γ u₀ b h M_h n φ j k (ω_rep (shigaCoinPrefix (n + 1) r ω)) -
          shigaCanModeB γ u₀ b h M_h n φ k u
            (ω_rep (shigaCoinPrefix (n + 1) r ω))) ^ 2 := by
      ext ω; congr 1
      have hA1 : shigaDiscA γ u₀ b h M_h n φ j k ω =
          shigaDiscA γ u₀ b h M_h n φ j k (ω_rep (shigaCoinPrefix (n + 1) r ω)) :=
        integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hD_rep j hj ω y])
      have hB1 : shigaCanModeB γ u₀ b h M_h n φ k u ω =
          shigaCanModeB γ u₀ b h M_h n φ k u (ω_rep (shigaCoinPrefix (n + 1) r ω)) := by
        rw [shigaCanModeB_def, shigaCanModeB_def]
        exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hC_rep u hu ω y])
      rw [hA1, hB1]
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ (shigaDiscA γ u₀ b h M_h n φ j k (ω_rep v) -
        shigaCanModeB γ u₀ b h M_h n φ k u (ω_rep v)) ^ 2)
  have hint1 : Integrable (fun ω ↦
      ∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|))
      shigaCoinMeasure :=
    integrable_comp_shigaDiscU γ u₀ b h M_h n j
      fun f ↦ ∫ y : ℝ, (f y) ^ (2 * γ) * exp (-|y|)
  have hint2 : Integrable (fun ω ↦
      ∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2)
      shigaCoinMeasure :=
    integrable_comp_shigaDiscU γ u₀ b h M_h n j
      fun f ↦ ∫ y : ℝ, (f y) ^ (2 * γ) * (φ y) ^ 2
  have hint4 : Integrable (fun ω ↦
      ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) shigaCoinMeasure := by
    have heq : (fun ω ↦ ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) =
        fun ω ↦ ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j
            (ω_rep (shigaCoinPrefix (n + 1) r ω)) y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u
            (ω_rep (shigaCoinPrefix (n + 1) r ω)) y) ^ γ) ^ 2 * (φ y) ^ 2 :=
      funext fun ω ↦ integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [hC_rep u hu ω y, hD_rep j hj ω y])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j (ω_rep v) y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u (ω_rep v) y) ^ γ) ^ 2 * (φ y) ^ 2)
  have hB1 : ∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|))
      ∂shigaCoinMeasure ≤ 1 * (1 + CU) * Iexp :=
    integral_shigaDiscU_rpow_mul_le hγ₁ hγ₂ hu₀_cont hu₀_nn b hh_meas hh_bdd hCU0 n j hCU'
      (continuous_exp.comp continuous_abs.neg).measurable (fun _ ↦ (exp_pos _).le)
      (fun y ↦ by rw [one_mul])
  have hB2 : ∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2)
      ∂shigaCoinMeasure ≤ Cφ2 * (1 + CU) * Iexp :=
    integral_shigaDiscU_rpow_mul_le hγ₁ hγ₂ hu₀_cont hu₀_nn b hh_meas hh_bdd hCU0 n j hCU'
      (hφc.pow 2).measurable (fun _ ↦ sq_nonneg _)
      (fun y ↦ by simpa [abs_of_nonneg (sq_nonneg (φ y))] using hCφ2 y)
  have hB4 : ∫ ω, (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2)
      ∂shigaCoinMeasure ≤ ε / 16 :=
    hN₄ n hn4 j hj u hu hdist
  have hT1 : 4 * (3 * (C₁ * δ) ^ 2 * (1 * (1 + CU) * Iexp)) ≤ ε / 4 := by
    have hδsq : δ ^ 2 ≤ 1 / ((N₁ : ℝ) + 1) := by
      calc δ ^ 2 ≤ δ := by nlinarith
        _ ≤ 1 / ((n : ℝ) + 1) := hδinv
        _ ≤ 1 / ((N₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn1)
    calc 4 * (3 * (C₁ * δ) ^ 2 * (1 * (1 + CU) * Iexp))
        = K₁ * δ ^ 2 := by dsimp only [K₁]; ring
      _ ≤ K₁ * (1 / ((N₁ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hδsq hK₁0
      _ ≤ ε / 4 := hN₁
  have hT2 : 4 * ((2 : ℝ)⁻¹ ^ (n + k + 2) * (Cφ2 * (1 + CU) * Iexp)) ≤ ε / 4 := by
    have hpow : (2 : ℝ)⁻¹ ^ (n + k + 2) ≤ (2 : ℝ)⁻¹ ^ N₂ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc 4 * ((2 : ℝ)⁻¹ ^ (n + k + 2) * (Cφ2 * (1 + CU) * Iexp))
        = K₂ * (2 : ℝ)⁻¹ ^ (n + k + 2) := by dsimp only [K₂]; ring
      _ ≤ K₂ * (2 : ℝ)⁻¹ ^ N₂ := mul_le_mul_of_nonneg_left hpow hK₂0
      _ ≤ ε / 4 := hN₂
  have hT3 : 4 * (((n + 1 : ℝ)⁻¹) ^ 2 * Iφ) ≤ ε / 4 := by
    have hinv : ((n + 1 : ℝ)⁻¹) ^ 2 ≤ 1 / ((N₃ : ℝ) + 1) := by
      have h1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1len
      have h0 : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.2 (by positivity)
      calc ((n + 1 : ℝ)⁻¹) ^ 2 = (n + 1 : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹ := sq _
        _ ≤ (n + 1 : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h0
        _ = 1 / ((n : ℝ) + 1) := by rw [mul_one, one_div]
        _ ≤ 1 / ((N₃ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn3)
    calc 4 * (((n + 1 : ℝ)⁻¹) ^ 2 * Iφ)
        = 4 * Iφ * ((n + 1 : ℝ)⁻¹) ^ 2 := by ring
      _ ≤ 4 * Iφ * (1 / ((N₃ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ ε / 4 := hN₃
  have hint_12 : Integrable (fun ω ↦
      3 * (C₁ * δ) ^ 2 *
        (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|)) +
      (2 : ℝ)⁻¹ ^ (n + k + 2) *
        (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2))
      shigaCoinMeasure :=
    (hint1.const_mul _).add (hint2.const_mul _)
  have hint_123 : Integrable (fun ω ↦
      (3 * (C₁ * δ) ^ 2 *
        (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|)) +
      (2 : ℝ)⁻¹ ^ (n + k + 2) *
        (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2)) +
      ((n + 1 : ℝ)⁻¹) ^ 2 * Iφ) shigaCoinMeasure :=
    hint_12.add (integrable_const _)
  have hint_rhs : Integrable (fun ω ↦
      4 * (3 * (C₁ * δ) ^ 2 *
          (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|)) +
        (2 : ℝ)⁻¹ ^ (n + k + 2) *
          (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2) +
        ((n + 1 : ℝ)⁻¹) ^ 2 * Iφ +
        ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2)) shigaCoinMeasure :=
    (hint_123.add hint4).const_mul 4
  calc ∫ ω, (shigaDiscA γ u₀ b h M_h n φ j k ω -
          shigaCanModeB γ u₀ b h M_h n φ k u ω) ^ 2 ∂shigaCoinMeasure
      ≤ ∫ ω, 4 * (3 * (C₁ * δ) ^ 2 *
            (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|)) +
          (2 : ℝ)⁻¹ ^ (n + k + 2) *
            (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2) +
          ((n + 1 : ℝ)⁻¹) ^ 2 * Iφ +
          ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
            (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2)
          ∂shigaCoinMeasure :=
        integral_mono hint_lhs hint_rhs hpt
    _ = 4 * (3 * (C₁ * δ) ^ 2 *
          (∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|))
            ∂shigaCoinMeasure) +
        (2 : ℝ)⁻¹ ^ (n + k + 2) *
          (∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2)
            ∂shigaCoinMeasure) +
        ((n + 1 : ℝ)⁻¹) ^ 2 * Iφ +
        ∫ ω, (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) ∂shigaCoinMeasure) := by
        rw [integral_const_mul, integral_add hint_123 hint4,
          integral_add hint_12 (integrable_const _),
          integral_add (hint1.const_mul _) (hint2.const_mul _),
          integral_const_mul, integral_const_mul, integral_const]
        simp [Measure.real]
    _ ≤ 4 * (3 * (C₁ * δ) ^ 2 * (1 * (1 + CU) * Iexp) +
          (2 : ℝ)⁻¹ ^ (n + k + 2) * (Cφ2 * (1 + CU) * Iexp) +
          ((n + 1 : ℝ)⁻¹) ^ 2 * Iφ + ε / 16) := by
        have h1 : 3 * (C₁ * δ) ^ 2 *
            (∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|))
              ∂shigaCoinMeasure) ≤ 3 * (C₁ * δ) ^ 2 * (1 * (1 + CU) * Iexp) :=
          mul_le_mul_of_nonneg_left hB1 (by positivity)
        have h2 : (2 : ℝ)⁻¹ ^ (n + k + 2) *
            (∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2)
              ∂shigaCoinMeasure) ≤ (2 : ℝ)⁻¹ ^ (n + k + 2) * (Cφ2 * (1 + CU) * Iexp) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
        linarith
    _ ≤ ε := by linarith

/-- Uniform step-wise `L²` proximity between `shigaDiscB` and `shigaCanModeH` for fixed `k`. -/
lemma tendsto_sup_integral_sq_shigaDiscB_sub_modeH
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (T k : ℕ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, (shigaDiscB γ u₀ b h M_h n φ j k ω -
          shigaCanModeH γ u₀ b h M_h n φ k u ω) ^ 2 ∂shigaCoinMeasure ≤ ε := by
  have hφc : Continuous φ := hφ.continuous
  have hh_bdd : ∀ l y, |h l y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaDiscU_pairing_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum (T + 1) (p := 1) le_rfl
  obtain ⟨C₁, hC₁0, hC₁⟩ := shigaHeatFlow_first_order_bound hφ hsupp
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hsupp.isBounded
  set R' : ℝ := max R 0
  have hφR : ∀ y, R' < |y| → φ y = 0 := fun y hy ↦ by
    by_contra hne
    have hb := hR (subset_tsupport _ (Function.mem_support.2 hne))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    have : R ≤ R' := le_max_left R 0
    linarith
  have hφ2_supp : HasCompactSupport (fun y : ℝ ↦ (φ y) ^ 2) :=
    hsupp.comp_left (zero_pow two_ne_zero)
  have hφ2_int : Integrable (fun y : ℝ ↦ (φ y) ^ 2) volume :=
    (hφc.pow 2).integrable_of_hasCompactSupport hφ2_supp
  set Iφ : ℝ := ∫ y : ℝ, (φ y) ^ 2
  have hIφ0 : 0 ≤ Iφ := integral_nonneg fun _ ↦ sq_nonneg _
  have hcut_lp : MemLp (shigaCutoff R') 2 volume :=
    (continuous_shigaCutoff R').memLp_of_hasCompactSupport (hasCompactSupport_shigaCutoff R')
  set Icut : ℝ := ∫ y : ℝ, (shigaCutoff R' y) ^ 2
  have hIcut0 : 0 ≤ Icut := integral_nonneg fun _ ↦ sq_nonneg _
  have hcut_eq : ∀ y, |y| ≤ R' → shigaCutoff R' y = 1 := fun _ hy ↦ shigaCutoff_of_abs_le hy
  set Bh : ℝ := √(max M_h 0)
  have hBh0 : 0 ≤ Bh := Real.sqrt_nonneg _
  intro ε hε
  set K₁ : ℝ := 2 * (2 * Bh * C₁) ^ 2 * CU * 2
  have hK₁0 : 0 ≤ K₁ := by positivity
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, K₁ * (1 / ((N₁ : ℝ) + 1)) ≤ ε / 2 := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * K₁ / ε)
    refine ⟨N₁, ?_⟩
    have hpos : (0 : ℝ) < (N₁ : ℝ) + 1 := by positivity
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have h1 : 2 * K₁ < ((N₁ : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).1 (lt_trans hN₁ (lt_add_one _))
    linarith
  set K₂ : ℝ := 2 * (Bh ^ 2 * Icut)
  have hK₂0 : 0 ≤ K₂ := by positivity
  set εU : ℝ := ε / (2 * (K₂ * Iφ + 1))
  have hεU : 0 < εU := by positivity
  obtain ⟨N₂, hN₂⟩ :=
    tendsto_sup_integral_sq_shigaCanU_sub_shigaDiscU hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum T R' εU hεU
  refine ⟨max N₁ N₂, fun n hn j hj u hu hdist ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  set δ : ℝ := shigaStepSize b M_h n
  obtain ⟨hδpos, hδle1, hδinv, hPφ_cont⟩ := shigaStepSize_props b M_h n hφc hsupp
  obtain ⟨Mj, hMj0, hMj⟩ :=
    exists_shigaDiscU_le (γ := γ) hu₀_cont hu₀_nn b hh_bdd n j
  let g₁ : ℝ → ℝ := fun y ↦ h k y * (shigaHeatFlow δ φ y - φ y)
  have hg₁_meas : Measurable g₁ := (hh_meas k).mul (hPφ_cont.sub hφc).measurable
  have hg₁_le : ∀ y, |g₁ y| ≤ (Bh * C₁ * δ) * exp (-|y|) := fun y ↦ by
    dsimp only [g₁, Bh]; rw [abs_mul, mul_assoc, mul_assoc, ← mul_assoc C₁]
    exact mul_le_mul (hh_bdd k y) (hC₁ δ ⟨hδpos.le, hδle1⟩ y) (abs_nonneg _)
      (Real.sqrt_nonneg _)
  have hexp1 : Integrable (fun y : ℝ ↦ exp (-|y|)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
  have hpt : ∀ ω,
      (shigaDiscB γ u₀ b h M_h n φ j k ω - shigaCanModeH γ u₀ b h M_h n φ k u ω) ^ 2 ≤
        2 * (∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y * g₁ y) ^ 2 +
        K₂ * ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
          shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2 := fun ω ↦ by
    set d : ℝ → ℝ := fun y ↦ shigaDiscU γ u₀ b h M_h n j ω y
    set U : ℝ → ℝ := fun y ↦ shigaCanU γ u₀ b h M_h n u ω y
    obtain ⟨hd_cont, hU_cont, hd_nn, _⟩ :=
      shigaDiscU_canU_props (γ := γ) hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n j u ω
    have hdg₁_int : Integrable (fun y : ℝ ↦ d y * g₁ y) volume := by
      refine (hexp1.const_mul (Mj * (Bh * C₁ * δ))).mono'
        (hd_cont.measurable.mul hg₁_meas).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd_nn y), mul_assoc]
      exact mul_le_mul (hMj ω y) (hg₁_le y) (abs_nonneg _) hMj0
    have hφ_int_dom : ∀ F : ℝ → ℝ, Continuous F →
        Integrable (fun y : ℝ ↦ F y * h k y * φ y) volume := fun F hF ↦ by
      obtain ⟨MF, hMF⟩ :=
        (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn hF.continuousOn
      have hφ1 : Integrable (fun y : ℝ ↦ |φ y|) volume :=
        hφc.abs.integrable_of_hasCompactSupport hsupp.abs
      refine (hφ1.const_mul (max MF 0 * Bh)).mono'
        (((hF.measurable.mul (hh_meas k)).mul hφc.measurable).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      by_cases hy : |y| ≤ R'
      · have h1 := hMF y (abs_le.1 hy)
        rw [Real.norm_eq_abs] at h1 ⊢
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (h1.trans (le_max_left MF 0)) (hh_bdd k y) (abs_nonneg _)
            (le_max_right MF 0))
          (abs_nonneg _)
      · have h0 : φ y = 0 := hφR y (lt_of_not_ge hy)
        simp [h0]
    have hdU_int : Integrable (fun y : ℝ ↦ (d y - U y) * h k y * φ y) volume :=
      hφ_int_dom (fun y ↦ d y - U y) (hd_cont.sub hU_cont)
    have hU_int : Integrable (fun y : ℝ ↦ U y * h k y * φ y) volume :=
      hφ_int_dom U hU_cont
    have hB_eq : shigaDiscB γ u₀ b h M_h n φ j k ω =
        ∫ y : ℝ, d y * h k y * shigaHeatFlow δ φ y := rfl
    have hB_int : Integrable (fun y : ℝ ↦ d y * h k y * shigaHeatFlow δ φ y) volume := by
      have heq : (fun y : ℝ ↦ d y * h k y * shigaHeatFlow δ φ y) =
          fun y ↦ d y * g₁ y + d y * h k y * φ y := by ext y; dsimp only [g₁]; ring
      rw [heq]; exact hdg₁_int.add (hφ_int_dom d hd_cont)
    have hdiff_eq : shigaDiscB γ u₀ b h M_h n φ j k ω -
          shigaCanModeH γ u₀ b h M_h n φ k u ω =
        (∫ y : ℝ, d y * g₁ y) + (∫ y : ℝ, (d y - U y) * h k y * φ y) := by
      rw [hB_eq, shigaCanModeH_def, ← integral_sub hB_int hU_int,
        ← integral_add hdg₁_int hdU_int]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [g₁, d, U]; ring
    have hf2_lp : MemLp (fun y : ℝ ↦ (d y - U y) * h k y * φ y) 2 volume := by
      obtain ⟨Mdu, hMdu⟩ :=
        (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
          (hd_cont.sub hU_cont).continuousOn
      have hφ_lp : MemLp φ 2 volume := hφc.memLp_of_hasCompactSupport hsupp
      refine (hφ_lp.const_mul (max Mdu 0 * Bh)).mono
        ((((hd_cont.sub hU_cont).measurable.mul (hh_meas k)).mul
          hφc.measurable).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      by_cases hy : |y| ≤ R'
      · have h1 := hMdu y (abs_le.1 hy)
        rw [Real.norm_eq_abs] at h1
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (mul_nonneg (le_max_right Mdu 0) hBh0)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (h1.trans (le_max_left Mdu 0)) (hh_bdd k y) (abs_nonneg _)
            (le_max_right Mdu 0))
          (abs_nonneg _)
      · have h0 : φ y = 0 := hφR y (lt_of_not_ge hy)
        simp [h0]
    have hcut_rew : ∫ y : ℝ, (d y - U y) * h k y * φ y =
        ∫ y : ℝ, ((d y - U y) * h k y * φ y) * shigaCutoff R' y := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : |y| ≤ R'
      · dsimp only; rw [hcut_eq y hy, mul_one]
      · simp [hφR y (lt_of_not_ge hy)]
    have hsq2 : (∫ y : ℝ, (d y - U y) * h k y * φ y) ^ 2 ≤
        Bh ^ 2 * Icut * ∫ y : ℝ, (U y - d y) ^ 2 * (φ y) ^ 2 := by
      have hdom : Integrable (fun y : ℝ ↦ (U y - d y) ^ 2 * (φ y) ^ 2) volume :=
        (((hU_cont.sub hd_cont).pow 2).mul (hφc.pow 2)).integrable_of_hasCompactSupport
          hφ2_supp.mul_left
      have hsq_le : ∫ y : ℝ, ((d y - U y) * h k y * φ y) ^ 2 ≤
          Bh ^ 2 * ∫ y : ℝ, (U y - d y) ^ 2 * (φ y) ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono hf2_lp.integrable_sq (hdom.const_mul _) fun y ↦ ?_
        have hhk : (h k y) ^ 2 ≤ Bh ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd k y) 2
        have hsub : (d y - U y) ^ 2 = (U y - d y) ^ 2 := by ring
        calc ((d y - U y) * h k y * φ y) ^ 2
            = (h k y) ^ 2 * ((U y - d y) ^ 2 * (φ y) ^ 2) := by rw [← hsub]; ring
          _ ≤ Bh ^ 2 * ((U y - d y) ^ 2 * (φ y) ^ 2) :=
              mul_le_mul_of_nonneg_right hhk (by positivity)
      rw [hcut_rew]
      calc (∫ y : ℝ, ((d y - U y) * h k y * φ y) * shigaCutoff R' y) ^ 2
          ≤ (∫ y : ℝ, ((d y - U y) * h k y * φ y) ^ 2) * Icut :=
            sq_integral_mul_le_sq hf2_lp hcut_lp
        _ ≤ (Bh ^ 2 * ∫ y : ℝ, (U y - d y) ^ 2 * (φ y) ^ 2) * Icut :=
            mul_le_mul_of_nonneg_right hsq_le hIcut0
        _ = Bh ^ 2 * Icut * ∫ y : ℝ, (U y - d y) ^ 2 * (φ y) ^ 2 := by ring
    rw [hdiff_eq]
    have h2ab : ∀ a b' : ℝ, (a + b') ^ 2 ≤ 2 * a ^ 2 + 2 * b' ^ 2 := fun a b' ↦ by
      nlinarith [sq_nonneg (a - b')]
    calc ((∫ y : ℝ, d y * g₁ y) + (∫ y : ℝ, (d y - U y) * h k y * φ y)) ^ 2
        ≤ 2 * (∫ y : ℝ, d y * g₁ y) ^ 2 +
          2 * (∫ y : ℝ, (d y - U y) * h k y * φ y) ^ 2 := h2ab _ _
      _ ≤ 2 * (∫ y : ℝ, d y * g₁ y) ^ 2 +
          K₂ * ∫ y : ℝ, (U y - d y) ^ 2 * (φ y) ^ 2 := by
          dsimp only [K₂]; linarith
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨ω_rep, hC_rep, _, hD_rep⟩ :=
    shigaCanU_shigaDiscU_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hint_lhs : Integrable (fun ω ↦ (shigaDiscB γ u₀ b h M_h n φ j k ω -
      shigaCanModeH γ u₀ b h M_h n φ k u ω) ^ 2) shigaCoinMeasure := by
    have heq : (fun ω ↦ (shigaDiscB γ u₀ b h M_h n φ j k ω -
          shigaCanModeH γ u₀ b h M_h n φ k u ω) ^ 2) =
        fun ω ↦ (shigaDiscB γ u₀ b h M_h n φ j k (ω_rep (shigaCoinPrefix (n + 1) r ω)) -
          shigaCanModeH γ u₀ b h M_h n φ k u
            (ω_rep (shigaCoinPrefix (n + 1) r ω))) ^ 2 := by
      ext ω; congr 1
      have hB1 : shigaDiscB γ u₀ b h M_h n φ j k ω =
          shigaDiscB γ u₀ b h M_h n φ j k (ω_rep (shigaCoinPrefix (n + 1) r ω)) :=
        integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hD_rep j hj ω y])
      have hH1 : shigaCanModeH γ u₀ b h M_h n φ k u ω =
          shigaCanModeH γ u₀ b h M_h n φ k u (ω_rep (shigaCoinPrefix (n + 1) r ω)) := by
        rw [shigaCanModeH_def, shigaCanModeH_def]
        exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hC_rep u hu ω y])
      rw [hB1, hH1]
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ (shigaDiscB γ u₀ b h M_h n φ j k (ω_rep v) -
        shigaCanModeH γ u₀ b h M_h n φ k u (ω_rep v)) ^ 2)
  have hint1 : Integrable (fun ω ↦
      (∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y * g₁ y) ^ 2) shigaCoinMeasure :=
    integrable_comp_shigaDiscU γ u₀ b h M_h n j fun f ↦ (∫ y : ℝ, f y * g₁ y) ^ 2
  have hint2 : Integrable (fun ω ↦
      ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
        shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2) shigaCoinMeasure := by
    have heq : (fun ω ↦ ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
          shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2) =
        fun ω ↦ ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u
            (ω_rep (shigaCoinPrefix (n + 1) r ω)) y -
          shigaDiscU γ u₀ b h M_h n j
            (ω_rep (shigaCoinPrefix (n + 1) r ω)) y) ^ 2 * (φ y) ^ 2 :=
      funext fun ω ↦ integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [hC_rep u hu ω y, hD_rep j hj ω y])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u (ω_rep v) y -
        shigaDiscU γ u₀ b h M_h n j (ω_rep v) y) ^ 2 * (φ y) ^ 2)
  have hB1 : ∫ ω, (∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y * g₁ y) ^ 2
      ∂shigaCoinMeasure ≤ (2 * (Bh * C₁ * δ)) ^ 2 * CU * 2 := by
    simpa using hCU n j hj (by positivity : 0 ≤ Bh * C₁ * δ) hg₁_meas hg₁_le
  have hB2 : ∫ ω, (∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
        shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2) ∂shigaCoinMeasure ≤ εU * Iφ :=
    integral_sq_shigaCanU_sub_shigaDiscU_mul_le (γ := γ) hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_bdd (hφc.pow 2).measurable (fun _ ↦ sq_nonneg _)
      (fun y hy ↦ by simp [hφR y hy]) hφ2_int hj hu
      (fun y hy ↦ hN₂ n hn2 j hj u hu hdist y hy)
  have hT1 : 2 * ((2 * (Bh * C₁ * δ)) ^ 2 * CU * 2) ≤ ε / 2 := by
    have hδsq : δ ^ 2 ≤ 1 / ((N₁ : ℝ) + 1) := by
      calc δ ^ 2 ≤ δ := by nlinarith
        _ ≤ 1 / ((n : ℝ) + 1) := hδinv
        _ ≤ 1 / ((N₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn1)
    calc 2 * ((2 * (Bh * C₁ * δ)) ^ 2 * CU * 2)
        = K₁ * δ ^ 2 := by dsimp only [K₁]; ring
      _ ≤ K₁ * (1 / ((N₁ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hδsq hK₁0
      _ ≤ ε / 2 := hN₁
  have hT2 : K₂ * (εU * Iφ) ≤ ε / 2 := by
    dsimp only [εU]
    have hpos : (0 : ℝ) < 2 * (K₂ * Iφ + 1) := by positivity
    calc K₂ * (ε / (2 * (K₂ * Iφ + 1)) * Iφ)
        = (K₂ * Iφ) * (ε / (2 * (K₂ * Iφ + 1))) := by ring
      _ ≤ (K₂ * Iφ + 1) * (ε / (2 * (K₂ * Iφ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hpos.ne']
  calc ∫ ω, (shigaDiscB γ u₀ b h M_h n φ j k ω -
          shigaCanModeH γ u₀ b h M_h n φ k u ω) ^ 2 ∂shigaCoinMeasure
      ≤ ∫ ω, (2 * (∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y * g₁ y) ^ 2 +
          K₂ * ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
            shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2) ∂shigaCoinMeasure :=
        integral_mono hint_lhs ((hint1.const_mul 2).add (hint2.const_mul K₂)) hpt
    _ = 2 * (∫ ω, (∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y * g₁ y) ^ 2
            ∂shigaCoinMeasure) +
        K₂ * ∫ ω, (∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
          shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2) ∂shigaCoinMeasure := by
        rw [integral_add (hint1.const_mul 2) (hint2.const_mul K₂),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * ((2 * (Bh * C₁ * δ)) ^ 2 * CU * 2) + K₂ * (εU * Iφ) :=
        add_le_add (mul_le_mul_of_nonneg_left hB1 zero_le_two)
          (mul_le_mul_of_nonneg_left hB2 hK₂0)
    _ ≤ ε := by linarith

private lemma abs_shigaDiscQuad_sub_canQuad_le
    {γ : ℝ} (hγpos : 0 < γ)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) {C_half : ℝ}
    (hChalf : ∀ x, |u₀ x| * exp (-(1 / 2 : ℝ) * |x|) ≤ C_half)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hsupp : HasCompactSupport φ)
    {Mφ C₁ c Mj : ℝ} (hc : 0 < c)
    {n j : ℕ}
    (hδpos : 0 < shigaStepSize b M_h n) (hδle1 : shigaStepSize b M_h n ≤ 1)
    (hPφ_cont : Continuous (fun y ↦ shigaHeatFlow (shigaStepSize b M_h n) φ y))
    (hMj0 : 0 ≤ Mj) (hMj : ∀ ω y, shigaDiscU γ u₀ b h M_h n j ω y ≤ Mj)
    (hdiff_sq_le : ∀ y, |(shigaHeatFlow (shigaStepSize b M_h n) φ y) ^ 2 - (φ y) ^ 2| ≤
      (2 * Mφ * C₁ * shigaStepSize b M_h n) * exp (-|y|))
    (u : ℝ≥0) (ω : ShigaCoin) :
    |shigaDiscQuad γ u₀ b h M_h n φ j ω - shigaCanQuad γ u₀ b h M_h n φ u ω| ≤
      (2 * Mφ * C₁ * shigaStepSize b M_h n) *
        (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|)) +
      (2 * c)⁻¹ * (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) +
      c * (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2) +
      c * shigaCanQuad γ u₀ b h M_h n φ u ω := by
  set δ : ℝ := shigaStepSize b M_h n
  have hφ2_supp : HasCompactSupport (fun y : ℝ ↦ (φ y) ^ 2) :=
    hsupp.comp_left (zero_pow two_ne_zero)
  have hexp1 : Integrable (fun y : ℝ ↦ exp (-|y|)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
  set d : ℝ → ℝ := fun y ↦ shigaDiscU γ u₀ b h M_h n j ω y
  set U : ℝ → ℝ := fun y ↦ shigaCanU γ u₀ b h M_h n u ω y
  obtain ⟨hd_cont, hU_cont, hd_nn, hU_nn⟩ :=
    shigaDiscU_canU_props (γ := γ) hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n j u ω
  have hDQ_int : Integrable (fun y : ℝ ↦ (d y) ^ (2 * γ) * (shigaHeatFlow δ φ y) ^ 2)
      volume := by
    obtain ⟨Cφ, hCφ0, hCφ⟩ :=
      exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport hφc hsupp
    refine (hexp1.const_mul (Mj ^ (2 * γ) * Cφ ^ 2)).mono'
      (((hd_cont.measurable.pow_const (2 * γ)).mul
        (hPφ_cont.pow 2).measurable).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (rpow_nonneg (hd_nn y) _) (sq_nonneg _))]
    have h1 : (shigaHeatFlow δ φ y) ^ 2 ≤ Cφ ^ 2 * exp (-|y|) := by
      have he : (exp (-|y|)) ^ 2 ≤ exp (-|y|) := by
        have := exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg y))
        nlinarith [exp_pos (-|y|)]
      rw [← sq_abs]
      calc |shigaHeatFlow δ φ y| ^ 2
          ≤ (Cφ * exp (-|y|)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hCφ δ ⟨hδpos.le, hδle1⟩ y) 2
        _ = Cφ ^ 2 * (exp (-|y|)) ^ 2 := mul_pow _ _ _
        _ ≤ Cφ ^ 2 * exp (-|y|) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    calc (d y) ^ (2 * γ) * (shigaHeatFlow δ φ y) ^ 2
        ≤ Mj ^ (2 * γ) * (Cφ ^ 2 * exp (-|y|)) :=
          mul_le_mul (rpow_le_rpow (hd_nn y) (hMj ω y) (by positivity)) h1
            (sq_nonneg _) (by positivity)
      _ = Mj ^ (2 * γ) * Cφ ^ 2 * exp (-|y|) := by ring
  have hCQ_int : Integrable (fun y : ℝ ↦ (U y) ^ (2 * γ) * (φ y) ^ 2) volume :=
    ((hU_cont.rpow_const fun _ ↦ Or.inr (by positivity)).mul
      (hφc.pow 2)).integrable_of_hasCompactSupport hφ2_supp.mul_left
  have hDQ_exp_int : Integrable (fun y : ℝ ↦ (d y) ^ (2 * γ) * exp (-|y|)) volume := by
    refine (hexp1.const_mul (Mj ^ (2 * γ))).mono'
      (((hd_cont.measurable.pow_const (2 * γ)).mul
        (continuous_exp.comp continuous_abs.neg).measurable).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (rpow_nonneg (hd_nn y) _) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (hd_nn y) (hMj ω y) (by positivity)) (exp_pos _).le
  have hDφ2_int : Integrable (fun y : ℝ ↦ (d y) ^ (2 * γ) * (φ y) ^ 2) volume :=
    ((hd_cont.rpow_const fun _ ↦ Or.inr (by positivity)).mul
      (hφc.pow 2)).integrable_of_hasCompactSupport hφ2_supp.mul_left
  have hdiff_rpow_int : Integrable
      (fun y : ℝ ↦ ((d y) ^ γ - (U y) ^ γ) ^ 2 * (φ y) ^ 2) volume :=
    ((((hd_cont.rpow_const fun _ ↦ Or.inr hγpos.le).sub
      (hU_cont.rpow_const fun _ ↦ Or.inr hγpos.le)).pow 2).mul
        (hφc.pow 2)).integrable_of_hasCompactSupport hφ2_supp.mul_left
  have h_i12 : Integrable (fun y : ℝ ↦
      (2 * Mφ * C₁ * δ) * ((d y) ^ (2 * γ) * exp (-|y|)) +
      (2 * c)⁻¹ * (((d y) ^ γ - (U y) ^ γ) ^ 2 * (φ y) ^ 2)) volume :=
    (hDQ_exp_int.const_mul _).add (hdiff_rpow_int.const_mul _)
  have h_i123 : Integrable (fun y : ℝ ↦
      ((2 * Mφ * C₁ * δ) * ((d y) ^ (2 * γ) * exp (-|y|)) +
        (2 * c)⁻¹ * (((d y) ^ γ - (U y) ^ γ) ^ 2 * (φ y) ^ 2)) +
      c * ((d y) ^ (2 * γ) * (φ y) ^ 2)) volume :=
    h_i12.add (hDφ2_int.const_mul c)
  rw [shigaDiscQuad_def, shigaCanQuad_def, ← integral_sub hDQ_int hCQ_int]
  calc |∫ y : ℝ, ((d y) ^ (2 * γ) * (shigaHeatFlow δ φ y) ^ 2 -
          (U y) ^ (2 * γ) * (φ y) ^ 2)|
      ≤ ∫ y : ℝ, |(d y) ^ (2 * γ) * (shigaHeatFlow δ φ y) ^ 2 -
          (U y) ^ (2 * γ) * (φ y) ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ, (((2 * Mφ * C₁ * δ) * ((d y) ^ (2 * γ) * exp (-|y|)) +
          (2 * c)⁻¹ * (((d y) ^ γ - (U y) ^ γ) ^ 2 * (φ y) ^ 2)) +
          c * ((d y) ^ (2 * γ) * (φ y) ^ 2) +
          c * ((U y) ^ (2 * γ) * (φ y) ^ 2)) := by
        refine integral_mono (hDQ_int.sub hCQ_int).abs (h_i123.add (hCQ_int.const_mul c))
          fun y ↦ ?_
        have hsplit : (d y) ^ (2 * γ) * (shigaHeatFlow δ φ y) ^ 2 -
              (U y) ^ (2 * γ) * (φ y) ^ 2 =
            (d y) ^ (2 * γ) * ((shigaHeatFlow δ φ y) ^ 2 - (φ y) ^ 2) +
            ((d y) ^ (2 * γ) - (U y) ^ (2 * γ)) * (φ y) ^ 2 := by ring
        have h1 : |(d y) ^ (2 * γ) * ((shigaHeatFlow δ φ y) ^ 2 - (φ y) ^ 2)| ≤
            (2 * Mφ * C₁ * δ) * ((d y) ^ (2 * γ) * exp (-|y|)) := by
          rw [abs_mul, abs_of_nonneg (rpow_nonneg (hd_nn y) _)]
          calc (d y) ^ (2 * γ) * |(shigaHeatFlow δ φ y) ^ 2 - (φ y) ^ 2|
              ≤ (d y) ^ (2 * γ) * ((2 * Mφ * C₁ * δ) * exp (-|y|)) :=
                mul_le_mul_of_nonneg_left (hdiff_sq_le y) (rpow_nonneg (hd_nn y) _)
            _ = (2 * Mφ * C₁ * δ) * ((d y) ^ (2 * γ) * exp (-|y|)) := by ring
        have h2 : |((d y) ^ (2 * γ) - (U y) ^ (2 * γ)) * (φ y) ^ 2| ≤
            (2 * c)⁻¹ * (((d y) ^ γ - (U y) ^ γ) ^ 2 * (φ y) ^ 2) +
            c * ((d y) ^ (2 * γ) * (φ y) ^ 2) +
            c * ((U y) ^ (2 * γ) * (φ y) ^ 2) := by
          set a : ℝ := (d y) ^ γ
          set b' : ℝ := (U y) ^ γ
          have ha2 : a ^ 2 = (d y) ^ (2 * γ) := by
            dsimp only [a]
            rw [← rpow_natCast, ← rpow_mul (hd_nn y), Nat.cast_ofNat, mul_comm γ 2]
          have hb2 : b' ^ 2 = (U y) ^ (2 * γ) := by
            dsimp only [b']
            rw [← rpow_natCast, ← rpow_mul (hU_nn y), Nat.cast_ofNat, mul_comm γ 2]
          have ha0 : 0 ≤ a := rpow_nonneg (hd_nn y) _
          have hb0 : 0 ≤ b' := rpow_nonneg (hU_nn y) _
          have hdiff_ab : |a ^ 2 - b' ^ 2| ≤
              (2 * c)⁻¹ * (a - b') ^ 2 + c * (a ^ 2 + b' ^ 2) := by
            have hfac : a ^ 2 - b' ^ 2 = (a - b') * (a + b') := by ring
            rw [hfac, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
            have hquad : 0 ≤ (2 * c)⁻¹ * (|a - b'| - c * (a + b')) ^ 2 := by positivity
            have h2c : (2 * c)⁻¹ * (c * (a + b')) ^ 2 = (c / 2) * (a + b') ^ 2 := by
              field_simp [hc.ne']
            have hcross : (2 * c)⁻¹ * (2 * |a - b'| * (c * (a + b'))) =
                |a - b'| * (a + b') := by
              field_simp [hc.ne']
            have hexp : (2 * c)⁻¹ * (|a - b'| - c * (a + b')) ^ 2 =
                (2 * c)⁻¹ * |a - b'| ^ 2 - |a - b'| * (a + b') + (c / 2) * (a + b') ^ 2 := by
              have h1' : (|a - b'| - c * (a + b')) ^ 2 =
                  |a - b'| ^ 2 - 2 * |a - b'| * (c * (a + b')) + (c * (a + b')) ^ 2 := by ring
              rw [h1', mul_add, mul_sub, hcross, h2c]
            rw [sq_abs] at hexp
            nlinarith [sq_nonneg (a - b')]
          rw [abs_mul, abs_of_nonneg (sq_nonneg (φ y)), ← ha2, ← hb2]
          have hmul := mul_le_mul_of_nonneg_right hdiff_ab (sq_nonneg (φ y))
          linarith
        rw [hsplit]
        linarith [abs_add_le
          ((d y) ^ (2 * γ) * ((shigaHeatFlow δ φ y) ^ 2 - (φ y) ^ 2))
          (((d y) ^ (2 * γ) - (U y) ^ (2 * γ)) * (φ y) ^ 2)]
    _ = (2 * Mφ * C₁ * δ) * (∫ y : ℝ, (d y) ^ (2 * γ) * exp (-|y|)) +
        (2 * c)⁻¹ * (∫ y : ℝ, ((d y) ^ γ - (U y) ^ γ) ^ 2 * (φ y) ^ 2) +
        c * (∫ y : ℝ, (d y) ^ (2 * γ) * (φ y) ^ 2) +
        c * shigaCanQuad γ u₀ b h M_h n φ u ω := by
        rw [integral_add h_i123 (hCQ_int.const_mul c),
          integral_add h_i12 (hDφ2_int.const_mul c),
          integral_add (hDQ_exp_int.const_mul _) (hdiff_rpow_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          shigaCanQuad_def]

/-- Uniform step-wise `L¹` proximity between `shigaDiscQuad` and `shigaCanQuad`. -/
lemma tendsto_sup_integral_abs_shigaDiscQuad_sub_canQuad
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (T : ℕ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, |shigaDiscQuad γ u₀ b h M_h n φ j ω -
          shigaCanQuad γ u₀ b h M_h n φ u ω| ∂shigaCoinMeasure ≤ ε := by
  have hγpos : 0 < γ := by linarith
  have hφc : Continuous φ := hφ.continuous
  have hh_bdd : ∀ l y, |h l y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hu₀_tem (1 / 4) (by norm_num)
  have hC₀0 : 0 ≤ C₀ := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC₀ 0)
  have hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp ((1 / 4 : ℝ) * |x|) :=
    abs_le_mul_exp_of_tem' hC₀
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaDiscU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn (by norm_num : (0 : ℝ) < 1 / 4)
      hC₀0 hu₀_exp b hh_meas hh_summ hh_sum (T + 1) (p := 1) le_rfl
  obtain ⟨C_CQ, hCCQ0, hCCQ⟩ :=
    shigaCanQuad_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφc hsupp (T + 1)
  obtain ⟨C₁, hC₁0, hC₁⟩ := shigaHeatFlow_first_order_bound hφ hsupp
  have hφ2_supp : HasCompactSupport (fun y : ℝ ↦ (φ y) ^ 2) :=
    hsupp.comp_left (zero_pow two_ne_zero)
  obtain ⟨Cφ2, hCφ20, hCφ2⟩ :=
    exists_abs_le_exp_neg_of_hasCompactSupport (hφc.pow 2) hφ2_supp
  obtain ⟨Mφ, hMφ⟩ := hφc.bounded_above_of_compact_support hsupp
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  set Iexp : ℝ := ∫ y : ℝ, exp (-(1 / 2 : ℝ) * |y|)
  have hIexp0 : 0 ≤ Iexp := integral_nonneg fun _ ↦ (exp_pos _).le
  set M_Q1 : ℝ := Cφ2 * (1 + CU) * Iexp
  set M_Q2 : ℝ := 1 + C_CQ
  have hMQ0 : 0 ≤ M_Q1 + M_Q2 := by positivity
  intro ε hε
  set K₁ : ℝ := 2 * Mφ * C₁ * (1 + CU) * Iexp
  have hK₁0 : 0 ≤ K₁ := by positivity
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, K₁ * (1 / ((N₁ : ℝ) + 1)) ≤ ε / 3 := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (3 * K₁ / ε)
    refine ⟨N₁, ?_⟩
    have hpos : (0 : ℝ) < (N₁ : ℝ) + 1 := by positivity
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have h1 : 3 * K₁ < ((N₁ : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).1 (lt_trans hN₁ (lt_add_one _))
    linarith
  set c : ℝ := ε / (3 * (M_Q1 + M_Q2 + 1))
  have hc : 0 < c := by positivity
  have hcM : c * (M_Q1 + M_Q2) ≤ ε / 3 := by
    dsimp only [c]
    have hpos : (0 : ℝ) < 3 * (M_Q1 + M_Q2 + 1) := by positivity
    calc ε / (3 * (M_Q1 + M_Q2 + 1)) * (M_Q1 + M_Q2)
        ≤ ε / (3 * (M_Q1 + M_Q2 + 1)) * (M_Q1 + M_Q2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 3 := by field_simp [hpos.ne']
  obtain ⟨N₂, hN₂⟩ :=
    tendsto_sup_integral_rpow_sub_rpow_sq_mul_sq hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφc hsupp T (2 * c * (ε / 3)) (by positivity)
  refine ⟨max N₁ N₂, fun n hn j hj u hu hdist ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  set δ : ℝ := shigaStepSize b M_h n
  obtain ⟨hδpos, hδle1, hδinv, hPφ_cont⟩ := shigaStepSize_props b M_h n hφc hsupp
  have hPφ_le : ∀ y, |shigaHeatFlow δ φ y| ≤ Mφ := fun y ↦
    abs_shigaHeatFlow_le_of_bounded (fun z ↦ by simpa [Real.norm_eq_abs] using hMφ z) y
  obtain ⟨Mj, hMj0, hMj⟩ :=
    exists_shigaDiscU_le (γ := γ) hu₀_cont hu₀_nn b hh_bdd n j
  have hCU' : ∀ y, ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure ≤
      CU * exp ((1 / 2 : ℝ) * |y|) := fun y ↦ by
    have h1 := hCU n j hj y
    have hcoef : 2 * ((1 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [hcoef] at h1; simpa using h1
  have hdiff_sq_le : ∀ y, |(shigaHeatFlow δ φ y) ^ 2 - (φ y) ^ 2| ≤
      (2 * Mφ * C₁ * δ) * exp (-|y|) := fun y ↦ by
    have hfac : (shigaHeatFlow δ φ y) ^ 2 - (φ y) ^ 2 =
        (shigaHeatFlow δ φ y - φ y) * (shigaHeatFlow δ φ y + φ y) := by ring
    have hsum : |shigaHeatFlow δ φ y + φ y| ≤ 2 * Mφ := by
      have hφy : |φ y| ≤ Mφ := by simpa [Real.norm_eq_abs] using hMφ y
      linarith [abs_add_le (shigaHeatFlow δ φ y) (φ y), hPφ_le y]
    rw [hfac, abs_mul]
    calc |shigaHeatFlow δ φ y - φ y| * |shigaHeatFlow δ φ y + φ y|
        ≤ (C₁ * δ * exp (-|y|)) * (2 * Mφ) :=
          mul_le_mul (hC₁ δ ⟨hδpos.le, hδle1⟩ y) hsum (abs_nonneg _) (by positivity)
      _ = (2 * Mφ * C₁ * δ) * exp (-|y|) := by ring
  have hexp1 : Integrable (fun y : ℝ ↦ exp (-|y|)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
  have hpt : ∀ ω,
      |shigaDiscQuad γ u₀ b h M_h n φ j ω - shigaCanQuad γ u₀ b h M_h n φ u ω| ≤
        (2 * Mφ * C₁ * δ) *
          (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|)) +
        (2 * c)⁻¹ * (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
            (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) +
        c * (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2) +
        c * shigaCanQuad γ u₀ b h M_h n φ u ω :=
    abs_shigaDiscQuad_sub_canQuad_le hγpos hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd hφc hsupp
      hc hδpos hδle1 hPφ_cont hMj0 hMj hdiff_sq_le u
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨ω_rep, hC_rep, _, hD_rep⟩ :=
    shigaCanU_shigaDiscU_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hint_lhs : Integrable (fun ω ↦ |shigaDiscQuad γ u₀ b h M_h n φ j ω -
      shigaCanQuad γ u₀ b h M_h n φ u ω|) shigaCoinMeasure := by
    have heq : (fun ω ↦ |shigaDiscQuad γ u₀ b h M_h n φ j ω -
          shigaCanQuad γ u₀ b h M_h n φ u ω|) =
        fun ω ↦ |shigaDiscQuad γ u₀ b h M_h n φ j (ω_rep (shigaCoinPrefix (n + 1) r ω)) -
          shigaCanQuad γ u₀ b h M_h n φ u
            (ω_rep (shigaCoinPrefix (n + 1) r ω))| := by
      ext ω; congr 1
      have h1 : shigaDiscQuad γ u₀ b h M_h n φ j ω =
          shigaDiscQuad γ u₀ b h M_h n φ j (ω_rep (shigaCoinPrefix (n + 1) r ω)) := by
        rw [shigaDiscQuad_def, shigaDiscQuad_def]
        exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hD_rep j hj ω y])
      have h2 : shigaCanQuad γ u₀ b h M_h n φ u ω =
          shigaCanQuad γ u₀ b h M_h n φ u (ω_rep (shigaCoinPrefix (n + 1) r ω)) := by
        rw [shigaCanQuad_def, shigaCanQuad_def]
        exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hC_rep u hu ω y])
      rw [h1, h2]
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ |shigaDiscQuad γ u₀ b h M_h n φ j (ω_rep v) -
        shigaCanQuad γ u₀ b h M_h n φ u (ω_rep v)|)
  have hint1 : Integrable (fun ω ↦
      ∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|))
      shigaCoinMeasure :=
    integrable_comp_shigaDiscU γ u₀ b h M_h n j
      fun f ↦ ∫ y : ℝ, (f y) ^ (2 * γ) * exp (-|y|)
  have hint2 : Integrable (fun ω ↦
      ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) shigaCoinMeasure := by
    have heq : (fun ω ↦ ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) =
        fun ω ↦ ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j
            (ω_rep (shigaCoinPrefix (n + 1) r ω)) y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u
            (ω_rep (shigaCoinPrefix (n + 1) r ω)) y) ^ γ) ^ 2 * (φ y) ^ 2 :=
      funext fun ω ↦ integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [hC_rep u hu ω y, hD_rep j hj ω y])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j (ω_rep v) y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u (ω_rep v) y) ^ γ) ^ 2 * (φ y) ^ 2)
  have hint3 : Integrable (fun ω ↦
      ∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2)
      shigaCoinMeasure :=
    integrable_comp_shigaDiscU γ u₀ b h M_h n j
      fun f ↦ ∫ y : ℝ, (f y) ^ (2 * γ) * (φ y) ^ 2
  have hint4 : Integrable (fun ω ↦ shigaCanQuad γ u₀ b h M_h n φ u ω) shigaCoinMeasure := by
    have heq : (fun ω ↦ shigaCanQuad γ u₀ b h M_h n φ u ω) =
        fun ω ↦ shigaCanQuad γ u₀ b h M_h n φ u (ω_rep (shigaCoinPrefix (n + 1) r ω)) := by
      ext ω; rw [shigaCanQuad_def, shigaCanQuad_def]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hC_rep u hu ω y])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ shigaCanQuad γ u₀ b h M_h n φ u (ω_rep v))
  have hint4_sq : Integrable (fun ω ↦ (shigaCanQuad γ u₀ b h M_h n φ u ω) ^ 2)
      shigaCoinMeasure := by
    have heq : (fun ω ↦ (shigaCanQuad γ u₀ b h M_h n φ u ω) ^ 2) =
        fun ω ↦ (shigaCanQuad γ u₀ b h M_h n φ u
          (ω_rep (shigaCoinPrefix (n + 1) r ω))) ^ 2 := by
      ext ω; congr 1; rw [shigaCanQuad_def, shigaCanQuad_def]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hC_rep u hu ω y])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ (shigaCanQuad γ u₀ b h M_h n φ u (ω_rep v)) ^ 2)
  have hB1 : ∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|))
      ∂shigaCoinMeasure ≤ 1 * (1 + CU) * Iexp :=
    integral_shigaDiscU_rpow_mul_le hγ₁ hγ₂ hu₀_cont hu₀_nn b hh_meas hh_bdd hCU0 n j hCU'
      (continuous_exp.comp continuous_abs.neg).measurable (fun _ ↦ (exp_pos _).le)
      (fun y ↦ by rw [one_mul])
  have hB2 : ∫ ω, (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) ∂shigaCoinMeasure ≤
      2 * c * (ε / 3) := hN₂ n hn2 j hj u hu hdist
  have hB3 : ∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2)
      ∂shigaCoinMeasure ≤ M_Q1 :=
    integral_shigaDiscU_rpow_mul_le hγ₁ hγ₂ hu₀_cont hu₀_nn b hh_meas hh_bdd hCU0 n j hCU'
      (hφc.pow 2).measurable (fun _ ↦ sq_nonneg _)
      (fun y ↦ by simpa [abs_of_nonneg (sq_nonneg (φ y))] using hCφ2 y)
  have hB4 : ∫ ω, shigaCanQuad γ u₀ b h M_h n φ u ω ∂shigaCoinMeasure ≤ M_Q2 := by
    calc ∫ ω, shigaCanQuad γ u₀ b h M_h n φ u ω ∂shigaCoinMeasure
        ≤ ∫ ω, (1 + (shigaCanQuad γ u₀ b h M_h n φ u ω) ^ 2) ∂shigaCoinMeasure :=
          integral_mono hint4 ((integrable_const 1).add hint4_sq) fun ω ↦ by
            nlinarith [sq_nonneg (shigaCanQuad γ u₀ b h M_h n φ u ω - 1)]
      _ = 1 + ∫ ω, (shigaCanQuad γ u₀ b h M_h n φ u ω) ^ 2 ∂shigaCoinMeasure := by
          rw [integral_add (integrable_const 1) hint4_sq, integral_const, probReal_univ, one_smul]
      _ ≤ 1 + C_CQ := add_le_add le_rfl (hCCQ n u (by rw [Nat.cast_add, Nat.cast_one]; exact hu))
  have hT1 : (2 * Mφ * C₁ * δ) * (1 * (1 + CU) * Iexp) ≤ ε / 3 := by
    have hδle : δ ≤ 1 / ((N₁ : ℝ) + 1) :=
      hδinv.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn1))
    calc (2 * Mφ * C₁ * δ) * (1 * (1 + CU) * Iexp)
        = K₁ * δ := by dsimp only [K₁]; ring
      _ ≤ K₁ * (1 / ((N₁ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hδle hK₁0
      _ ≤ ε / 3 := hN₁
  have hT2 : (2 * c)⁻¹ * (2 * c * (ε / 3)) = ε / 3 := by
    have h2c : (2 * c) ≠ 0 := mul_ne_zero two_ne_zero hc.ne'
    field_simp [h2c]
  have hint_12 : Integrable (fun ω ↦
      (2 * Mφ * C₁ * δ) *
        (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|)) +
      (2 * c)⁻¹ * (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2)) shigaCoinMeasure :=
    (hint1.const_mul _).add (hint2.const_mul _)
  have hint_123 : Integrable (fun ω ↦
      ((2 * Mφ * C₁ * δ) *
        (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|)) +
      (2 * c)⁻¹ * (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2)) +
      c * (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2))
      shigaCoinMeasure :=
    hint_12.add (hint3.const_mul c)
  calc ∫ ω, |shigaDiscQuad γ u₀ b h M_h n φ j ω -
          shigaCanQuad γ u₀ b h M_h n φ u ω| ∂shigaCoinMeasure
      ≤ ∫ ω, (((2 * Mφ * C₁ * δ) *
            (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|)) +
          (2 * c)⁻¹ * (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
            (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2)) +
          c * (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2) +
          c * shigaCanQuad γ u₀ b h M_h n φ u ω) ∂shigaCoinMeasure :=
        integral_mono hint_lhs (hint_123.add (hint4.const_mul c)) hpt
    _ = (2 * Mφ * C₁ * δ) *
          (∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * exp (-|y|))
            ∂shigaCoinMeasure) +
        (2 * c)⁻¹ * (∫ ω, (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) ∂shigaCoinMeasure) +
        c * (∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (φ y) ^ 2)
          ∂shigaCoinMeasure) +
        c * (∫ ω, shigaCanQuad γ u₀ b h M_h n φ u ω ∂shigaCoinMeasure) := by
        rw [integral_add hint_123 (hint4.const_mul c),
          integral_add hint_12 (hint3.const_mul c),
          integral_add (hint1.const_mul _) (hint2.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ (2 * Mφ * C₁ * δ) * (1 * (1 + CU) * Iexp) +
        (2 * c)⁻¹ * (2 * c * (ε / 3)) + c * M_Q1 + c * M_Q2 := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact mul_le_mul_of_nonneg_left hB1 (by positivity)
        · exact mul_le_mul_of_nonneg_left hB2 (by positivity)
        · exact mul_le_mul_of_nonneg_left hB3 hc.le
        · exact mul_le_mul_of_nonneg_left hB4 hc.le
    _ ≤ ε := by linarith

end StepwiseModeProximity

end ProbabilityTheory.Shiga

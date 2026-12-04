module

public import PaperLib.Probability.ParabolicSPDE.ShigaApprox

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Canonical Diffusion Modes and Uniform Moment Bounds

This module defines the continuous-time canonical diffusion coefficients `shigaCanModeB`,
`shigaCanModeH`, and quadratic-variation integrands `shigaCanQuad`, `shigaDiscQuad`, and proves
their continuity and uniform `L¹`/`L²`/`L⁴` moment bounds.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Filter Finset

namespace ProbabilityTheory.Shiga

section ModeHelpers

/-- For `1 / 2 ≤ γ < 1` and `u ≥ 0`, `u ^ (2 * γ) ≤ 1 + u ^ 2`. -/
lemma rpow_two_mul_le_one_add_sq {γ u : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    (hu : 0 ≤ u) :
    u ^ (2 * γ) ≤ 1 + u ^ 2 := by
  have h2γ0 : 0 < 2 * γ := by linarith
  by_cases hu1 : u ≤ 1
  · have h1 : u ^ (2 * γ) ≤ (1 : ℝ) ^ (2 * γ) := rpow_le_rpow hu hu1 h2γ0.le
    rw [one_rpow] at h1
    linarith [sq_nonneg u]
  · have h1 : 1 ≤ u := le_of_not_ge hu1
    have h2 : u ^ (2 * γ) ≤ u ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le h1 (by linarith)
    rw [rpow_two] at h2
    linarith

/-- For `1 / 2 ≤ γ < 1`, `x ≥ 0`, and `0 < η ≤ 1`,
`x ^ (2 * γ) ≤ η + η⁻¹ * x ^ 2`. -/
lemma rpow_two_mul_le_add_inv_mul_sq {γ x η : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    (hx : 0 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    x ^ (2 * γ) ≤ η + η⁻¹ * x ^ 2 := by
  have h2γ0 : 0 < 2 * γ := by linarith
  by_cases hle : x ≤ η
  · have h1 : x ^ (2 * γ) ≤ η ^ (2 * γ) := rpow_le_rpow hx hle h2γ0.le
    have h2 : η ^ (2 * γ) ≤ η ^ (1 : ℝ) := rpow_le_rpow_of_exponent_ge hη0 hη1 hγ₁
    rw [rpow_one] at h2
    have h3 : 0 ≤ η⁻¹ * x ^ 2 := by positivity
    linarith
  · have hlt : η < x := lt_of_not_ge hle
    have hq1 : 1 ≤ x / η := (one_le_div hη0).2 hlt.le
    have h1 : (x / η) ^ (2 * γ) ≤ (x / η) ^ (2 : ℝ) :=
      rpow_le_rpow_of_exponent_le hq1 (by linarith)
    rw [div_rpow hx hη0.le, rpow_two, div_pow, div_le_div_iff₀ (rpow_pos_of_pos hη0 _)
      (pow_pos hη0 2)] at h1
    have h2 : x ^ (2 * γ) ≤ η ^ (2 * γ - 2) * x ^ 2 := by
      have hmul : x ^ (2 * γ) * η ^ 2 ≤ x ^ 2 * η ^ (2 * γ) := h1
      have hdiv : x ^ (2 * γ) ≤ x ^ 2 * η ^ (2 * γ) / η ^ 2 :=
        (le_div_iff₀ (pow_pos hη0 2)).2 hmul
      calc x ^ (2 * γ) ≤ x ^ 2 * (η ^ (2 * γ) / η ^ (2 : ℝ)) := by
            rw [rpow_two, ← mul_div_assoc]; exact hdiv
        _ = η ^ (2 * γ - 2) * x ^ 2 := by rw [← rpow_sub hη0, mul_comm]
    have h3 : η ^ (2 * γ - 2) ≤ η⁻¹ := by
      rw [← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_ge hη0 hη1 (by linarith)
    have h4 : η ^ (2 * γ - 2) * x ^ 2 ≤ η⁻¹ * x ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg x)
    linarith

/-- Cauchy–Schwarz inequality for `L²(ℝ)` functions. -/
lemma sq_integral_mul_le_sq {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x : ℝ, f x * g x) ^ 2 ≤ (∫ x : ℝ, (f x) ^ 2) * (∫ x : ℝ, (g x) ^ 2) := by
  let F : Lp ℝ 2 (volume : Measure ℝ) := hf.toLp f
  let G : Lp ℝ 2 (volume : Measure ℝ) := hg.toLp g
  have hinner : inner ℝ F G = ∫ x : ℝ, f x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]
  have hF : ‖F‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hfx
    rw [RCLike.inner_apply, conj_trivial, hfx, sq]
  have hG : ‖G‖ ^ 2 = ∫ x : ℝ, (g x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hgx
    rw [RCLike.inner_apply, conj_trivial, hgx, sq]
  calc (∫ x : ℝ, f x * g x) ^ 2 = |inner ℝ F G| ^ 2 := by rw [hinner, sq_abs]
    _ ≤ (‖F‖ * ‖G‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm F G) 2
    _ = ‖F‖ ^ 2 * ‖G‖ ^ 2 := mul_pow _ _ _
    _ = (∫ x : ℝ, (f x) ^ 2) * (∫ x : ℝ, (g x) ^ 2) := by rw [hF, hG]

/-- Single-mode Bessel inequality `(∫ f b_k) ^ 2 ≤ ∫ f ^ 2` for `f ∈ L²(ℝ)`. -/
lemma sq_integral_mul_basis_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) (k : ℕ) :
    (∫ x : ℝ, f x * (b k : ℝ → ℝ) x) ^ 2 ≤ ∫ x : ℝ, (f x) ^ 2 :=
  (Finset.single_le_sum (f := fun i ↦ (∫ x : ℝ, f x * (b i : ℝ → ℝ) x) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self k))).trans
    (sum_sq_integral_mul_basis_le b hf (k + 1))

/-- Continuity of `t ↦ ∫ x, (F t x) ^ q * G x` for `q > 0`, jointly continuous nonnegative `F`,
and integrable `G` vanishing outside `[-R, R]`. -/
lemma continuous_integral_rpow_mul {F : ℝ≥0 → ℝ → ℝ}
    (hF_cont : Continuous fun p : ℝ≥0 × ℝ ↦ F p.1 p.2)
    (hF_nn : ∀ t x, 0 ≤ F t x) {q : ℝ} (hq : 0 < q)
    {G : ℝ → ℝ} (hG_int : Integrable G volume) {R : ℝ} (hGR : ∀ x, R < |x| → G x = 0) :
    Continuous (fun t : ℝ≥0 ↦ ∫ x : ℝ, (F t x) ^ q * G x) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let K : Set (ℝ≥0 × ℝ) := Set.Icc (0 : ℝ≥0) (t₀ + 1) ×ˢ Set.Icc (-max R 0) (max R 0)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hF_cont.continuousOn
  set M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hF_le : ∀ t : ℝ≥0, t ≤ t₀ + 1 → ∀ x : ℝ, |x| ≤ max R 0 → F t x ≤ M :=
    fun t ht x hx ↦ by
      have hmem : (t, x) ∈ K := ⟨⟨t.2, ht⟩, abs_le.1 hx⟩
      have h1 := hM₀ (t, x) hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn t x)] at h1
      exact h1.trans (le_max_left _ _)
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun x : ℝ ↦ M ^ q * |G x|) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun t ↦ ?_
    have hFc : Continuous (fun x : ℝ ↦ (F t x) ^ q) :=
      (hF_cont.comp (continuous_const.prodMk continuous_id)).rpow_const fun _ ↦ Or.inr hq.le
    exact hFc.aestronglyMeasurable.mul hG_int.aestronglyMeasurable
  · filter_upwards [Iic_mem_nhds (lt_add_one t₀)] with t ht
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (hF_nn t x) q)]
    by_cases hx : |x| ≤ max R 0
    · exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow (hF_nn t x) (hF_le t ht x hx) hq.le) (abs_nonneg _)
    · have hGx : G x = 0 := hGR x (lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hx))
      rw [hGx, abs_zero, mul_zero, mul_zero]
  · exact hG_int.abs.const_mul (M ^ q)
  · refine Eventually.of_forall fun x ↦ ?_
    have hcont : Continuous (fun t : ℝ≥0 ↦ (F t x) ^ q * G x) :=
      ((hF_cont.comp (continuous_id.prodMk continuous_const)).rpow_const
        fun _ ↦ Or.inr hq.le).mul continuous_const
    exact hcont.continuousAt

end ModeHelpers

section CanonicalModes

/-- Canonical first-channel diffusion coefficient
`∫ x, (shigaCanU ... t ω x) ^ γ * b_k(x) * φ(x)`. -/
def shigaCanModeB (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ)
    (k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) : ℝ :=
  ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ γ * (b k : ℝ → ℝ) x * φ x

/-- Canonical second-channel diffusion coefficient
`∫ x, shigaCanU ... t ω x * h_k(x) * φ(x)`. -/
def shigaCanModeH (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ)
    (k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) : ℝ :=
  ∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * h k x * φ x

/-- Canonical first-channel quadratic-variation integrand
`∫ x, (shigaCanU ... t ω x) ^ (2 * γ) * (φ x) ^ 2`. -/
def shigaCanQuad (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ)
    (t : ℝ≥0) (ω : ShigaCoin) : ℝ :=
  ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * γ) * (φ x) ^ 2

/-- Discrete first-channel quadratic-variation integrand
`∫ y, (shigaDiscU ... j ω y) ^ (2 * γ) * (P_{δ_n} φ y) ^ 2`. -/
def shigaDiscQuad (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ)
    (j : ℕ) (ω : ShigaCoin) : ℝ :=
  ∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) *
    (shigaHeatFlow (shigaStepSize b M_h n) φ y) ^ 2

lemma shigaCanModeB_def (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ)
    (k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    shigaCanModeB γ u₀ b h M_h n φ k t ω =
      ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ γ * (b k : ℝ → ℝ) x * φ x := rfl

lemma shigaCanModeH_def (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ)
    (k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    shigaCanModeH γ u₀ b h M_h n φ k t ω =
      ∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * h k x * φ x := rfl

lemma shigaCanQuad_def (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ)
    (t : ℝ≥0) (ω : ShigaCoin) :
    shigaCanQuad γ u₀ b h M_h n φ t ω =
      ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * γ) * (φ x) ^ 2 := rfl

lemma shigaDiscQuad_def (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (j : ℕ) (ω : ShigaCoin) :
    shigaDiscQuad γ u₀ b h M_h n φ j ω =
      ∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) *
        (shigaHeatFlow (shigaStepSize b M_h n) φ y) ^ 2 := rfl

@[simp] lemma shigaCanModeB_zero_fun (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    shigaCanModeB γ u₀ b h M_h n 0 k t ω = 0 := by
  simp [shigaCanModeB]

@[simp] lemma shigaCanModeH_zero_fun (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    shigaCanModeH γ u₀ b h M_h n 0 k t ω = 0 := by
  simp [shigaCanModeH]

@[simp] lemma shigaCanQuad_zero_fun (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    shigaCanQuad γ u₀ b h M_h n 0 t ω = 0 := by
  simp [shigaCanQuad]

@[simp] lemma shigaDiscQuad_zero_fun (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n j : ℕ) (ω : ShigaCoin) :
    shigaDiscQuad γ u₀ b h M_h n 0 j ω = 0 := by
  have h0 : ∀ y : ℝ, shigaHeatFlow (shigaStepSize b M_h n) (0 : ℝ → ℝ) y = 0 :=
    fun y ↦ by
      rw [shigaHeatFlow_of_pos (shigaStepSize_pos b M_h n)]
      simp
  simp [shigaDiscQuad, h0]

lemma shigaCanQuad_nonneg (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ)
    (t : ℝ≥0) (ω : ShigaCoin) :
    0 ≤ shigaCanQuad γ u₀ b h M_h n φ t ω :=
  integral_nonneg fun x ↦
    mul_nonneg (rpow_nonneg (shigaCanU_nonneg γ u₀ b h M_h n t ω x) _) (sq_nonneg _)

lemma shigaDiscQuad_nonneg {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) (φ : ℝ → ℝ) (j : ℕ) (ω : ShigaCoin) :
    0 ≤ shigaDiscQuad γ u₀ b h M_h n φ j ω :=
  integral_nonneg fun y ↦
    mul_nonneg (rpow_nonneg (shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω y) _) (sq_nonneg _)

/-- Bessel dominance `(shigaCanModeB ... k t ω) ^ 2 ≤ shigaCanQuad ... t ω`. -/
lemma sq_shigaCanModeB_le_shigaCanQuad {γ : ℝ} (hγ0 : 0 ≤ γ)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    {C_half : ℝ} (hChalf : ∀ x : ℝ, |u₀ x| * exp (-(1 / 2) * |x|) ≤ C_half)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    (shigaCanModeB γ u₀ b h M_h n φ k t ω) ^ 2 ≤
      shigaCanQuad γ u₀ b h M_h n φ t ω := by
  let f : ℝ → ℝ := fun x ↦ (shigaCanU γ u₀ b h M_h n t ω x) ^ γ * φ x
  have hf_cont : Continuous f :=
    (((continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω).comp
      (continuous_const.prodMk continuous_id)).rpow_const fun _ ↦ Or.inr hγ0).mul hφ
  have hf_lp : MemLp f 2 volume :=
    hf_cont.memLp_of_hasCompactSupport hsupp.mul_left
  have h1 : shigaCanModeB γ u₀ b h M_h n φ k t ω =
      ∫ x : ℝ, f x * (b k : ℝ → ℝ) x := by
    rw [shigaCanModeB_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [f]; ring
  have h2 : ∫ x : ℝ, (f x) ^ 2 = shigaCanQuad γ u₀ b h M_h n φ t ω := by
    rw [shigaCanQuad_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [f]
    rw [mul_pow, ← rpow_natCast ((shigaCanU γ u₀ b h M_h n t ω x) ^ γ) 2,
      ← rpow_mul (shigaCanU_nonneg γ u₀ b h M_h n t ω x), Nat.cast_ofNat, mul_comm γ 2]
  rw [h1, ← h2]
  exact sq_integral_mul_basis_le b hf_lp k

lemma continuous_shigaCanModeB {γ : ℝ} (hγ0 : 0 < γ)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    {C_half : ℝ} (hChalf : ∀ x : ℝ, |u₀ x| * exp (-(1 / 2) * |x|) ≤ C_half)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (n k : ℕ) (ω : ShigaCoin) :
    Continuous (fun t : ℝ≥0 ↦ shigaCanModeB γ u₀ b h M_h n φ k t ω) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hsupp.isBounded
  have hφ_lp : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport hsupp
  have hG_int : Integrable (fun x : ℝ ↦ (b k : ℝ → ℝ) x * φ x) volume :=
    (Lp.memLp (b k)).integrable_mul hφ_lp
  have hGR : ∀ x : ℝ, R < |x| → (b k : ℝ → ℝ) x * φ x = 0 := fun x hx ↦ by
    have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have h1 := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      linarith
    rw [hφ0, mul_zero]
  have heq : (fun t : ℝ≥0 ↦ shigaCanModeB γ u₀ b h M_h n φ k t ω) =
      fun t : ℝ≥0 ↦ ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ γ *
        ((b k : ℝ → ℝ) x * φ x) := by
    ext t; rw [shigaCanModeB_def]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [heq]
  exact continuous_integral_rpow_mul
    (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω)
    (shigaCanU_nonneg γ u₀ b h M_h n · ω ·) hγ0 hG_int hGR

lemma continuous_shigaCanModeH
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    {C_half : ℝ} (hChalf : ∀ x : ℝ, |u₀ x| * exp (-(1 / 2) * |x|) ≤ C_half)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (n k : ℕ) (ω : ShigaCoin) :
    Continuous (fun t : ℝ≥0 ↦ shigaCanModeH γ u₀ b h M_h n φ k t ω) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hsupp.isBounded
  have hG_int : Integrable (fun x : ℝ ↦ h k x * φ x) volume := by
    refine ((hφ.abs.integrable_of_hasCompactSupport hsupp.abs).const_mul (√(max M_h 0))).mono'
      ((hh_meas k).aestronglyMeasurable.mul hφ.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hh_bdd k x) (abs_nonneg _)
  have hGR : ∀ x : ℝ, R < |x| → h k x * φ x = 0 := fun x hx ↦ by
    have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have h1 := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      linarith
    rw [hφ0, mul_zero]
  have heq : (fun t : ℝ≥0 ↦ shigaCanModeH γ u₀ b h M_h n φ k t ω) =
      fun t : ℝ≥0 ↦ ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ (1 : ℝ) *
        (h k x * φ x) := by
    ext t; rw [shigaCanModeH_def]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [rpow_one]; ring)
  rw [heq]
  exact continuous_integral_rpow_mul
    (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω)
    (shigaCanU_nonneg γ u₀ b h M_h n · ω ·) zero_lt_one hG_int hGR

lemma continuous_shigaCanQuad {γ : ℝ} (hγ0 : 0 < γ)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    {C_half : ℝ} (hChalf : ∀ x : ℝ, |u₀ x| * exp (-(1 / 2) * |x|) ≤ C_half)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (n : ℕ) (ω : ShigaCoin) :
    Continuous (fun t : ℝ≥0 ↦ shigaCanQuad γ u₀ b h M_h n φ t ω) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hsupp.isBounded
  have hsupp2 : HasCompactSupport (fun x : ℝ ↦ (φ x) ^ 2) :=
    hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0))
  have hG_int : Integrable (fun x : ℝ ↦ (φ x) ^ 2) volume :=
    (hφ.pow 2).integrable_of_hasCompactSupport hsupp2
  have hGR : ∀ x : ℝ, R < |x| → (φ x) ^ 2 = 0 := fun x hx ↦ by
    have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have h1 := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      linarith
    rw [hφ0, zero_pow (by norm_num)]
  exact continuous_integral_rpow_mul
    (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω)
    (shigaCanU_nonneg γ u₀ b h M_h n · ω ·) (by linarith) hG_int hGR

/-- Uniform `L²` moment bound for `shigaCanQuad` on `[0, T]`. -/
theorem shigaCanQuad_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T : ℕ) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧
      ∀ n : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) →
        ∫ ω, (shigaCanQuad γ u₀ b h M_h n φ t ω) ^ 2 ∂shigaCoinMeasure ≤ C_Q := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hu₀_tem (1 / 8) (by norm_num)
  have hC₀0 : 0 ≤ C₀ := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC₀ 0)
  have hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp ((1 / 8 : ℝ) * |x|) := fun x ↦ by
    have h1 := hC₀ x
    have h2 : exp (-(1 / 8 : ℝ) * |x|) = (exp ((1 / 8 : ℝ) * |x|))⁻¹ := by
      rw [neg_mul, exp_neg]
    rw [h2, mul_inv_le_iff₀ (exp_pos _)] at h1; exact h1
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaCanU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn (by norm_num : (0 : ℝ) < 1 / 8)
      hC₀0 hu₀_exp b hh_meas hh_summ hh_sum T (p := 2) (by omega)
  have hsupp2 : HasCompactSupport (fun x : ℝ ↦ (φ x) ^ 2) :=
    hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0))
  have hφ2_int : Integrable (fun x : ℝ ↦ (φ x) ^ 2) volume :=
    (hφ.pow 2).integrable_of_hasCompactSupport hsupp2
  have hφ2exp_int : Integrable (fun x : ℝ ↦ (φ x) ^ 2 * exp ((1 / 2 : ℝ) * |x|)) volume :=
    ((hφ.pow 2).mul (continuous_exp.comp
      (continuous_const.mul continuous_abs))).integrable_of_hasCompactSupport
      hsupp2.mul_right
  set Iφ2 : ℝ := ∫ x : ℝ, (φ x) ^ 2
  set Jφ : ℝ := ∫ x : ℝ, (φ x) ^ 2 * exp ((1 / 2 : ℝ) * |x|)
  refine ⟨2 * Iφ2 ^ 2 + 2 * Iφ2 * (CU * Jφ), by positivity, fun n t ht ↦ ?_⟩
  set r : ℕ := (T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨Ψ, hΨ⟩ :=
    shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hcont_Ψ : ∀ v, Continuous (fun x ↦ Ψ v t x) := fun v ↦ by
    obtain ⟨ω, hω⟩ := shigaCoinPrefix_surjective (n + 1) r v
    have heq : (fun x ↦ Ψ v t x) = fun x ↦ shigaCanU γ u₀ b h M_h n t ω x := by
      ext x; rw [hΨ t ht ω x, hω]
    rw [heq]
    exact (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω).comp
      (continuous_const.prodMk continuous_id)
  have hpt : ∀ ω, (shigaCanQuad γ u₀ b h M_h n φ t ω) ^ 2 ≤
      2 * Iφ2 ^ 2 + 2 * Iφ2 *
        (∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2) := fun ω ↦ by
    have huc : Continuous (fun x ↦ shigaCanU γ u₀ b h M_h n t ω x) :=
      (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω).comp
        (continuous_const.prodMk continuous_id)
    have hq_int : Integrable (fun x ↦
        (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * γ) * (φ x) ^ 2) volume :=
      ((huc.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        (hφ.pow 2)).integrable_of_hasCompactSupport hsupp2.mul_left
    have hu2_int : Integrable (fun x ↦
        (shigaCanU γ u₀ b h M_h n t ω x) ^ 2 * (φ x) ^ 2) volume :=
      ((huc.pow 2).mul (hφ.pow 2)).integrable_of_hasCompactSupport hsupp2.mul_left
    have hq_le : shigaCanQuad γ u₀ b h M_h n φ t ω ≤
        Iφ2 + ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 2 * (φ x) ^ 2 := by
      rw [shigaCanQuad_def, ← integral_add hφ2_int hu2_int]
      refine integral_mono hq_int (hφ2_int.add hu2_int) fun x ↦ ?_
      have h1 :=
        rpow_two_mul_le_one_add_sq hγ₁ hγ₂ (shigaCanU_nonneg γ u₀ b h M_h n t ω x)
      nlinarith [sq_nonneg (φ x)]
    have hcs : (∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 2 * (φ x) ^ 2) ^ 2 ≤
        (∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2) * Iφ2 := by
      let f1 : ℝ → ℝ := fun x ↦ (shigaCanU γ u₀ b h M_h n t ω x) ^ 2 * |φ x|
      let f2 : ℝ → ℝ := fun x ↦ |φ x|
      have hf1 : MemLp f1 2 volume :=
        ((huc.pow 2).mul hφ.abs).memLp_of_hasCompactSupport hsupp.abs.mul_left
      have hf2 : MemLp f2 2 volume := hφ.abs.memLp_of_hasCompactSupport hsupp.abs
      have h1 := sq_integral_mul_le_sq hf1 hf2
      have heq1 : (fun x ↦ f1 x * f2 x) =
          fun x ↦ (shigaCanU γ u₀ b h M_h n t ω x) ^ 2 * (φ x) ^ 2 := by
        ext x; dsimp only [f1, f2]; rw [mul_assoc, ← sq, sq_abs]
      have heq2 : (fun x ↦ (f1 x) ^ 2) =
          fun x ↦ (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2 := by
        ext x; dsimp only [f1]; rw [mul_pow, sq_abs]; ring
      have heq3 : (fun x ↦ (f2 x) ^ 2) = fun x ↦ (φ x) ^ 2 := by
        ext x; dsimp only [f2]; rw [sq_abs]
      rw [heq1, heq2, heq3] at h1; exact h1
    have hq_nn := shigaCanQuad_nonneg γ u₀ b h M_h n φ t ω
    calc (shigaCanQuad γ u₀ b h M_h n φ t ω) ^ 2
        ≤ (Iφ2 + ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 2 * (φ x) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hq_nn hq_le 2
      _ ≤ 2 * Iφ2 ^ 2 +
            2 * (∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 2 * (φ x) ^ 2) ^ 2 := by
          nlinarith [sq_nonneg
            (Iφ2 - ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 2 * (φ x) ^ 2)]
      _ ≤ 2 * Iφ2 ^ 2 +
            2 * ((∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2) * Iφ2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs zero_le_two)
      _ = 2 * Iφ2 ^ 2 +
            2 * Iφ2 *
              (∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2) := by ring
  have hint_lhs : Integrable (fun ω ↦ (shigaCanQuad γ u₀ b h M_h n φ t ω) ^ 2)
      shigaCoinMeasure := by
    have heq : (fun ω ↦ (shigaCanQuad γ u₀ b h M_h n φ t ω) ^ 2) = fun ω ↦
        (∫ x : ℝ, (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ (2 * γ) * (φ x) ^ 2) ^ 2 := by
      ext ω; rw [shigaCanQuad_def]; congr 1
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hΨ t ht ω x])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ (∫ x : ℝ, (Ψ v t x) ^ (2 * γ) * (φ x) ^ 2) ^ 2)
  have hint_u4 : Integrable (fun ω ↦
      ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2) shigaCoinMeasure := by
    have heq : (fun ω ↦ ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2) =
        fun ω ↦ ∫ x : ℝ, (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ 4 * (φ x) ^ 2 := by
      ext ω
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hΨ t ht ω x])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ ∫ x : ℝ, (Ψ v t x) ^ 4 * (φ x) ^ 2)
  have hswap : ∫ ω, (∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2)
        ∂shigaCoinMeasure ≤ CU * Jφ := by
    have hL : (fun ω ↦ ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2) =
        fun ω ↦ ∫ x : ℝ, (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ 4 * (φ x) ^ 2 := by
      ext ω; exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hΨ t ht ω x])
    rw [hL, integral_shigaCoin_integral_swap_gen volume (n + 1) r
      (fun v x ↦ (Ψ v t x) ^ 4 * (φ x) ^ 2) (fun v ↦
        (((hcont_Ψ v).pow 4).mul (hφ.pow 2)).integrable_of_hasCompactSupport
          hsupp2.mul_left)]
    have hint_x : Integrable (fun x : ℝ ↦
        ∫ ω, (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ 4 * (φ x) ^ 2
          ∂shigaCoinMeasure) volume := by
      have hrew : (fun x : ℝ ↦
          ∫ ω, (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ 4 * (φ x) ^ 2 ∂shigaCoinMeasure) =
          fun x ↦ ∑ v : Fin r → Bool,
            (shigaCoinMeasure (shigaCoinPrefix (n + 1) r ⁻¹' {v})).toReal *
              ((Ψ v t x) ^ 4 * (φ x) ^ 2) := by
        ext x; exact integral_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Ψ v t x) ^ 4 * (φ x) ^ 2)
      rw [hrew]
      exact integrable_finsetSum Finset.univ fun v _ ↦
        ((((hcont_Ψ v).pow 4).mul (hφ.pow 2)).integrable_of_hasCompactSupport
          hsupp2.mul_left).const_mul _
    calc ∫ x : ℝ, (∫ ω, (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ 4 * (φ x) ^ 2
            ∂shigaCoinMeasure)
        ≤ ∫ x : ℝ, CU * ((φ x) ^ 2 * exp ((1 / 2 : ℝ) * |x|)) := by
          refine integral_mono hint_x (hφ2exp_int.const_mul CU) fun x ↦ ?_
          rw [integral_mul_const]
          have h1 : (fun ω ↦ (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ 4) =
              fun ω ↦ (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * 2) := by
            ext ω; rw [hΨ t ht ω x]
          rw [h1]
          have h2 := hCU n t ht x
          have hcoef : 2 * ((2 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 / 2 := by norm_num
          rw [hcoef] at h2
          calc (∫ ω, (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * 2) ∂shigaCoinMeasure) *
                  (φ x) ^ 2
              ≤ (CU * exp ((1 / 2 : ℝ) * |x|)) * (φ x) ^ 2 :=
                mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
            _ = CU * ((φ x) ^ 2 * exp ((1 / 2 : ℝ) * |x|)) := by ring
      _ = CU * Jφ := integral_const_mul _ _
  calc ∫ ω, (shigaCanQuad γ u₀ b h M_h n φ t ω) ^ 2 ∂shigaCoinMeasure
      ≤ ∫ ω, (2 * Iφ2 ^ 2 +
          2 * Iφ2 * ∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2)
          ∂shigaCoinMeasure :=
        integral_mono hint_lhs ((integrable_const _).add (hint_u4.const_mul _)) hpt
    _ = 2 * Iφ2 ^ 2 +
          2 * Iφ2 * ∫ ω, (∫ x : ℝ, (shigaCanU γ u₀ b h M_h n t ω x) ^ 4 * (φ x) ^ 2)
            ∂shigaCoinMeasure := by
        rw [integral_add (integrable_const _) (hint_u4.const_mul _),
          integral_const, integral_const_mul]; simp [Measure.real]
    _ ≤ 2 * Iφ2 ^ 2 + 2 * Iφ2 * (CU * Jφ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hswap (by positivity))

/-- Uniform `L⁴` moment bound for `shigaCanModeB` on `[0, T]`, uniform in `n, k, t ≤ T`. -/
theorem shigaCanModeB_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T : ℕ) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧
      ∀ n k : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) →
        ∫ ω, (shigaCanModeB γ u₀ b h M_h n φ k t ω) ^ 4 ∂shigaCoinMeasure ≤ C_B := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C_Q, hCQ0, hCQ⟩ :=
    shigaCanQuad_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφ hsupp T
  refine ⟨C_Q, hCQ0, fun n k t ht ↦ ?_⟩
  set r : ℕ := (T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨Ψ, hΨ⟩ :=
    shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hint_lhs : Integrable (fun ω ↦ (shigaCanModeB γ u₀ b h M_h n φ k t ω) ^ 4)
      shigaCoinMeasure := by
    have heq : (fun ω ↦ (shigaCanModeB γ u₀ b h M_h n φ k t ω) ^ 4) = fun ω ↦
        (∫ x : ℝ,
          (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ γ * (b k : ℝ → ℝ) x * φ x) ^ 4 := by
      ext ω; rw [shigaCanModeB_def]; congr 1
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hΨ t ht ω x])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ (∫ x : ℝ, (Ψ v t x) ^ γ * (b k : ℝ → ℝ) x * φ x) ^ 4)
  have hint_rhs : Integrable (fun ω ↦ (shigaCanQuad γ u₀ b h M_h n φ t ω) ^ 2)
      shigaCoinMeasure := by
    have heq : (fun ω ↦ (shigaCanQuad γ u₀ b h M_h n φ t ω) ^ 2) = fun ω ↦
        (∫ x : ℝ, (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ (2 * γ) * (φ x) ^ 2) ^ 2 := by
      ext ω; rw [shigaCanQuad_def]; congr 1
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hΨ t ht ω x])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ (∫ x : ℝ, (Ψ v t x) ^ (2 * γ) * (φ x) ^ 2) ^ 2)
  calc ∫ ω, (shigaCanModeB γ u₀ b h M_h n φ k t ω) ^ 4 ∂shigaCoinMeasure
      ≤ ∫ ω, (shigaCanQuad γ u₀ b h M_h n φ t ω) ^ 2 ∂shigaCoinMeasure := by
        refine integral_mono hint_lhs hint_rhs fun ω ↦ ?_
        have h1 := sq_shigaCanModeB_le_shigaCanQuad (γ := γ) (by linarith) hu₀_cont hChalf
          hu₀_nn b hh_meas hh_bdd hφ hsupp n k t ω
        have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        simpa [← pow_mul] using h2
    _ ≤ C_Q := hCQ n t ht

/-- Uniform `L⁴` moment bound for `shigaCanModeH` on `[0, T]`, uniform in `n, k, t ≤ T`. -/
theorem shigaCanModeH_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T : ℕ) :
    ∃ C_H : ℝ, 0 ≤ C_H ∧
      ∀ n k : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) →
        ∫ ω, (shigaCanModeH γ u₀ b h M_h n φ k t ω) ^ 4 ∂shigaCoinMeasure ≤ C_H := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hu₀_tem (1 / 8) (by norm_num)
  have hC₀0 : 0 ≤ C₀ := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC₀ 0)
  have hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp ((1 / 8 : ℝ) * |x|) := fun x ↦ by
    have h1 := hC₀ x
    have h2 : exp (-(1 / 8 : ℝ) * |x|) = (exp ((1 / 8 : ℝ) * |x|))⁻¹ := by
      rw [neg_mul, exp_neg]
    rw [h2, mul_inv_le_iff₀ (exp_pos _)] at h1; exact h1
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaCanU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn (by norm_num : (0 : ℝ) < 1 / 8)
      hC₀0 hu₀_exp b hh_meas hh_summ hh_sum T (p := 2) (by omega)
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_abs_le_exp_neg_of_hasCompactSupport hφ hsupp
  set Cg : ℝ := √(max M_h 0) * Cφ
  refine ⟨(2 * Cg) ^ 4 * CU * 2, by positivity, fun n k t ht ↦ ?_⟩
  set r : ℕ := (T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨Ψ, hΨ⟩ :=
    shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hcont_Ψ : ∀ v, Continuous (fun x ↦ Ψ v t x) := fun v ↦ by
    obtain ⟨ω, hω⟩ := shigaCoinPrefix_surjective (n + 1) r v
    have heq : (fun x ↦ Ψ v t x) = fun x ↦ shigaCanU γ u₀ b h M_h n t ω x := by
      ext x; rw [hΨ t ht ω x, hω]
    rw [heq]
    exact (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω).comp
      (continuous_const.prodMk continuous_id)
  let g : ℝ → ℝ := fun x ↦ h k x * φ x
  have hg_meas : Measurable g := (hh_meas k).mul hφ.measurable
  have hg_le : ∀ x, |g x| ≤ Cg * exp (-|x|) := fun x ↦ by
    dsimp only [g, Cg]; rw [abs_mul, mul_assoc]
    exact mul_le_mul (hh_bdd k x) (hCφ x) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hrew : (fun ω ↦ (shigaCanModeH γ u₀ b h M_h n φ k t ω) ^ 4) =
      fun ω ↦ (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) r ω) t x * g x) ^ (2 * 2) := by
    ext ω; rw [shigaCanModeH_def]; congr 1
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [g]; rw [hΨ t ht ω x]; ring)
  rw [hrew]
  refine integral_pow_pairing_le (p := 2) (lam := 1 / 8) (by omega) (by positivity)
    hCU0 (by norm_num) hg_meas hg_le (fun v ↦ (hcont_Ψ v).measurable)
    (fun v ↦ ?_) (fun x ↦ ?_)
  · refine (((hφ.abs.mul ((hcont_Ψ v).abs.pow 4)).integrable_of_hasCompactSupport
      hsupp.abs.mul_right).const_mul (√(max M_h 0))).mono'
      ((continuous_abs.measurable.comp hg_meas).mul
        (((hcont_Ψ v).abs.pow 4).measurable) |>.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) 4))]
    dsimp only [g]; rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh_bdd k x) (by positivity)
  · have heq : (fun ω ↦ (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ (2 * 2)) =
        fun ω ↦ (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * 2) := by
      ext ω; rw [hΨ t ht ω x]
    rw [heq]
    exact hCU n t ht x

/-- Generic weighted `L¹` bound for `∫ y, (shigaDiscU ... j ω y) ^ (2 * γ) * w y` when
`0 ≤ w y ≤ Cw * exp (-|y|)` and `E[(shigaDiscU ... j y) ^ 2] ≤ CU * exp ((1/2) * |y|)`. -/
lemma integral_shigaDiscU_rpow_mul_le
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {CU Cw : ℝ} (hCU0 : 0 ≤ CU) (n j : ℕ)
    (hCU : ∀ y, ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure ≤
      CU * exp ((1 / 2 : ℝ) * |y|))
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ y, 0 ≤ w y)
    (hw_le : ∀ y, w y ≤ Cw * exp (-|y|)) :
    ∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * w y)
        ∂shigaCoinMeasure ≤
      Cw * (1 + CU) * ∫ y : ℝ, exp (-(1 / 2 : ℝ) * |y|) := by
  have hexp_half : Integrable (fun y : ℝ ↦ exp (-(1 / 2 : ℝ) * |y|)) volume :=
    integrable_exp_neg_mul_abs (by norm_num)
  have hexp_one : Integrable (fun y : ℝ ↦ exp (-|y|)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
  obtain ⟨M₀, hM₀⟩ :=
    (continuous_shigaInitCutoff hu₀_cont n).bounded_above_of_compact_support
      (hasCompactSupport_shigaInitCutoff u₀ n)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hM₀_le : ∀ y, shigaInitCutoff u₀ n y ≤ M₀ := fun y ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ y)
  set Mj : ℝ := (3 / 2 : ℝ) ^ j * M₀
  have hMj0 : 0 ≤ Mj := by positivity
  set r : ℕ := j * (2 * (n + 1))
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_factors_prefix γ u₀ b h M_h n j
  have hΦ_meas : ∀ v : Fin r → Bool, Measurable (Φ v) := fun v ↦ by
    obtain ⟨ω, hω⟩ := shigaCoinPrefix_surjective (n + 1) r v
    have heq : Φ v = shigaDiscU γ u₀ b h M_h n j ω := by ext y; rw [hΦ ω y, hω]
    rw [heq]
    exact (continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω).measurable
  have hΦ_nn : ∀ v y, 0 ≤ Φ v y := fun v y ↦ by
    obtain ⟨ω, hω⟩ := shigaCoinPrefix_surjective (n + 1) r v
    rw [← hω, ← hΦ ω y]
    exact shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω y
  have hΦ_le : ∀ v y, Φ v y ≤ Mj := fun v y ↦ by
    obtain ⟨ω, hω⟩ := shigaCoinPrefix_surjective (n + 1) r v
    rw [← hω, ← hΦ ω y]
    exact shigaDiscU_le_pow hu₀_nn b hh_bdd n hM₀_le j ω y
  have hΦ_int : ∀ v : Fin r → Bool,
      Integrable (fun y : ℝ ↦ (Φ v y) ^ (2 * γ) * w y) volume := fun v ↦ by
    refine (hexp_one.const_mul (Mj ^ (2 * γ) * Cw)).mono'
      ((((hΦ_meas v).pow_const (2 * γ)).mul hw_meas).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (rpow_nonneg (hΦ_nn v y) _) (hw_nn y))]
    calc (Φ v y) ^ (2 * γ) * w y
        ≤ Mj ^ (2 * γ) * (Cw * exp (-|y|)) :=
          mul_le_mul (rpow_le_rpow (hΦ_nn v y) (hΦ_le v y) (by linarith)) (hw_le y)
            (hw_nn y) (rpow_nonneg hMj0 _)
      _ = (Mj ^ (2 * γ) * Cw) * exp (-|y|) := by ring
  have hrew : (fun ω ↦ ∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * w y) =
      fun ω ↦ ∫ y : ℝ, (Φ (shigaCoinPrefix (n + 1) r ω) y) ^ (2 * γ) * w y := by
    ext ω; exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hΦ ω y])
  rw [hrew, integral_shigaCoin_integral_swap_gen volume (n + 1) r
    (fun v y ↦ (Φ v y) ^ (2 * γ) * w y) hΦ_int]
  have hint_y : Integrable (fun y : ℝ ↦
      ∫ ω, (Φ (shigaCoinPrefix (n + 1) r ω) y) ^ (2 * γ) * w y
        ∂shigaCoinMeasure) volume := by
    have heq : (fun y : ℝ ↦
        ∫ ω, (Φ (shigaCoinPrefix (n + 1) r ω) y) ^ (2 * γ) * w y ∂shigaCoinMeasure) =
        fun y ↦ ∑ v : Fin r → Bool,
          (shigaCoinMeasure (shigaCoinPrefix (n + 1) r ⁻¹' {v})).toReal *
            ((Φ v y) ^ (2 * γ) * w y) := by
      ext y; exact integral_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Φ v y) ^ (2 * γ) * w y)
    rw [heq]
    exact integrable_finsetSum Finset.univ fun v _ ↦ (hΦ_int v).const_mul _
  calc ∫ y : ℝ, (∫ ω, (Φ (shigaCoinPrefix (n + 1) r ω) y) ^ (2 * γ) * w y
          ∂shigaCoinMeasure)
      ≤ ∫ y : ℝ, (Cw * (1 + CU)) * exp (-(1 / 2 : ℝ) * |y|) := by
        refine integral_mono hint_y (hexp_half.const_mul _) fun y ↦ ?_
        rw [integral_mul_const]
        have heq_y : (fun ω ↦ (Φ (shigaCoinPrefix (n + 1) r ω) y) ^ (2 * γ)) =
            fun ω ↦ (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) := by
          ext ω; rw [hΦ ω y]
        have hint_u2 : Integrable (fun ω ↦ (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2)
            shigaCoinMeasure := by
          have h1 : (fun ω ↦ (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) =
              fun ω ↦ (Φ (shigaCoinPrefix (n + 1) r ω) y) ^ 2 := by
            ext ω; rw [hΦ ω y]
          rw [h1]; exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Φ v y) ^ 2)
        have hint_u2γ : Integrable (fun ω ↦ (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ))
            shigaCoinMeasure := by
          rw [← heq_y]
          exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Φ v y) ^ (2 * γ))
        have h1 : ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) ∂shigaCoinMeasure ≤
            1 + CU * exp ((1 / 2 : ℝ) * |y|) := by
          calc ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) ∂shigaCoinMeasure
              ≤ ∫ ω, (1 + (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) ∂shigaCoinMeasure :=
                integral_mono hint_u2γ ((integrable_const _).add hint_u2) fun ω ↦
                  rpow_two_mul_le_one_add_sq hγ₁ hγ₂
                    (shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω y)
            _ = 1 + ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure := by
                rw [integral_add (integrable_const _) hint_u2, integral_const]; simp [Measure.real]
            _ ≤ 1 + CU * exp ((1 / 2 : ℝ) * |y|) := add_le_add le_rfl (hCU y)
        have h2 : 1 + CU * exp ((1 / 2 : ℝ) * |y|) ≤ (1 + CU) * exp ((1 / 2 : ℝ) * |y|) := by
          have hexp1 : (1 : ℝ) ≤ exp ((1 / 2 : ℝ) * |y|) := one_le_exp (by positivity)
          nlinarith
        have h3 : exp ((1 / 2 : ℝ) * |y|) * exp (-|y|) = exp (-(1 / 2 : ℝ) * |y|) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [heq_y]
        calc (∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) ∂shigaCoinMeasure) * w y
            ≤ ((1 + CU) * exp ((1 / 2 : ℝ) * |y|)) * (Cw * exp (-|y|)) :=
              mul_le_mul (h1.trans h2) (hw_le y) (hw_nn y) (by positivity)
          _ = (Cw * (1 + CU)) * (exp ((1 / 2 : ℝ) * |y|) * exp (-|y|)) := by ring
          _ = (Cw * (1 + CU)) * exp (-(1 / 2 : ℝ) * |y|) := by rw [h3]
    _ = Cw * (1 + CU) * ∫ y : ℝ, exp (-(1 / 2 : ℝ) * |y|) := integral_const_mul _ _

/-- Uniform `L¹` moment bound for `shigaDiscQuad` on grid nodes `j ≤ T * N_n`. -/
lemma shigaDiscQuad_L1_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T : ℕ) :
    ∃ C_DQ : ℝ, 0 ≤ C_DQ ∧
      ∀ n : ℕ, ∀ j ≤ T * shigaStepsPerUnit b M_h n,
        ∫ ω, shigaDiscQuad γ u₀ b h M_h n φ j ω ∂shigaCoinMeasure ≤ C_DQ := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C₀, hC₀⟩ := hu₀_tem (1 / 4) (by norm_num)
  have hC₀0 : 0 ≤ C₀ := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC₀ 0)
  have hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp ((1 / 4 : ℝ) * |x|) := fun x ↦ by
    have h1 := hC₀ x
    have h2 : exp (-(1 / 4 : ℝ) * |x|) = (exp ((1 / 4 : ℝ) * |x|))⁻¹ := by
      rw [neg_mul, exp_neg]
    rw [h2, mul_inv_le_iff₀ (exp_pos _)] at h1; exact h1
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaDiscU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn (by norm_num : (0 : ℝ) < 1 / 4)
      hC₀0 hu₀_exp b hh_meas hh_summ hh_sum T (p := 1) le_rfl
  obtain ⟨Cφ, hCφ0, hCφ⟩ :=
    exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport hφ hsupp
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hsupp
  refine ⟨Cφ ^ 2 * (1 + CU) * ∫ y : ℝ, exp (-(1 / 2 : ℝ) * |y|),
    by positivity, fun n j hj ↦ ?_⟩
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  have hPφ_cont : Continuous (fun y ↦ shigaHeatFlow δ φ y) :=
    continuous_shigaHeatFlow_space_of_bounded hδpos hφ.aestronglyMeasurable
      (M := Mφ) fun y ↦ by simpa [Real.norm_eq_abs] using hMφ y
  have hCU' : ∀ y, ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure ≤
      CU * exp ((1 / 2 : ℝ) * |y|) := fun y ↦ by
    have h1 := hCU n j hj y
    have hcoef : 2 * ((1 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [hcoef] at h1; simpa using h1
  have hw_le : ∀ y, (shigaHeatFlow δ φ y) ^ 2 ≤ Cφ ^ 2 * exp (-|y|) := fun y ↦ by
    have h1 := hCφ δ ⟨hδpos.le, hδle1⟩ y
    have hexp_le : exp (-|y|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))
    calc (shigaHeatFlow δ φ y) ^ 2 = |shigaHeatFlow δ φ y| ^ 2 := (sq_abs _).symm
      _ ≤ (Cφ * exp (-|y|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = Cφ ^ 2 * (exp (-|y|) * exp (-|y|)) := by ring
      _ ≤ Cφ ^ 2 * (1 * exp (-|y|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_le (exp_pos _).le) (sq_nonneg Cφ)
      _ = Cφ ^ 2 * exp (-|y|) := by ring
  have hw_meas : Measurable (fun y : ℝ ↦ (shigaHeatFlow δ φ y) ^ 2) :=
    (hPφ_cont.pow 2).measurable
  simpa only [shigaDiscQuad_def] using
    integral_shigaDiscU_rpow_mul_le hγ₁ hγ₂ hu₀_cont hu₀_nn b hh_meas hh_bdd hCU0
      n j hCU' hw_meas (fun _ ↦ sq_nonneg _) hw_le

/-- Pointwise Bessel dominance `(shigaDiscA ... j k ω) ^ 2 ≤ 3 * shigaDiscQuad ... j ω`
for ALL `n, j, k : ℕ` and `ω : ShigaCoin`. -/
lemma sq_shigaDiscA_le_three_mul_shigaDiscQuad
    {γ : ℝ} (hγ0 : 0 ≤ γ) {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (n j k : ℕ) (ω : ShigaCoin) :
    (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 ≤
      3 * shigaDiscQuad γ u₀ b h M_h n φ j ω := by
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hsupp
  obtain ⟨Cφ, hCφ0, hCφ⟩ :=
    exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport hφ hsupp
  obtain ⟨M₀, hM₀⟩ :=
    (continuous_shigaInitCutoff hu₀_cont n).bounded_above_of_compact_support
      (hasCompactSupport_shigaInitCutoff u₀ n)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hM₀_le : ∀ y, shigaInitCutoff u₀ n y ≤ M₀ := fun y ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ y)
  set Mj : ℝ := (3 / 2 : ℝ) ^ j * M₀
  have hMj0 : 0 ≤ Mj := by positivity
  have hPφ_cont : Continuous (fun y ↦ shigaHeatFlow δ φ y) :=
    continuous_shigaHeatFlow_space_of_bounded hδpos hφ.aestronglyMeasurable
      (M := Mφ) fun y ↦ by simpa [Real.norm_eq_abs] using hMφ y
  have hdu_cont : Continuous (shigaDiscU γ u₀ b h M_h n j ω) :=
    continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
  let f : ℝ → ℝ := fun y ↦
    shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) * shigaHeatFlow δ φ y
  have hf_meas : Measurable f :=
    ((measurable_shigaSigma γ _).comp hdu_cont.measurable).mul hPφ_cont.measurable
  have hf_le : ∀ y, |f y| ≤ (Mj ^ γ * Cφ) * exp (-|y|) := fun y ↦ by
    have hu_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω y
    have hu_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀_le j ω y
    have hs_nn : 0 ≤ shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) :=
      shigaSigma_nonneg (by positivity)
    have hs_le : shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) ≤ Mj ^ γ :=
      (shigaSigma_le_rpow hu_nn).trans (rpow_le_rpow hu_nn hu_le hγ0)
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg hs_nn, mul_assoc]
    exact mul_le_mul hs_le (hCφ δ ⟨hδpos.le, hδle1⟩ y) (abs_nonneg _)
      (rpow_nonneg (hu_nn.trans hu_le) _)
  have hexp_lp : MemLp (fun y : ℝ ↦ exp (-|y|)) 2 volume := by
    refine (memLp_two_iff_integrable_sq
      (continuous_exp.comp continuous_abs.neg).aestronglyMeasurable).2 ?_
    have heq : (fun y : ℝ ↦ (exp ∘ (-abs)) y ^ 2) = fun y ↦ exp (-(2 : ℝ) * |y|) := by
      ext y; dsimp only [Function.comp_apply, Pi.neg_apply]
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [heq]; exact integrable_exp_neg_mul_abs two_pos
  have hf_lp : MemLp f 2 volume :=
    (hexp_lp.const_mul (Mj ^ γ * Cφ)).mono hf_meas.aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg hMj0 _) hCφ0) (exp_pos _).le)]
        exact hf_le y)
  have hA_eq : shigaDiscA γ u₀ b h M_h n φ j k ω =
      ∫ y : ℝ, f y * shigaBasisClamp b n k y := by
    change ∫ y : ℝ, shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
        shigaBasisClamp b n k y * shigaHeatFlow δ φ y = _
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [f]; ring)
  have hb_norm : ∫ y : ℝ, (shigaBasisClamp b n k y) ^ 2 ≤ 3 := by
    have hdiff_int : Integrable (fun y ↦ (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y) ^ 2)
        volume := ((memLp_shigaBasisClamp b n k).sub (Lp.memLp (b k))).integrable_sq
    have hbk_int : Integrable (fun y ↦ ((b k : ℝ → ℝ) y) ^ 2) volume :=
      (Lp.memLp (b k)).integrable_sq
    have hbk_sq : ∫ y : ℝ, ((b k : ℝ → ℝ) y) ^ 2 = 1 := by
      have h1 : ‖b k‖ ^ 2 = ∫ y : ℝ, ((b k : ℝ → ℝ) y) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (.of_forall fun y ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
      rw [← h1, b.orthonormal.1 k, one_pow]
    have hclamp_int : Integrable (fun y ↦ (shigaBasisClamp b n k y) ^ 2) volume :=
      (memLp_shigaBasisClamp b n k).integrable_sq
    calc ∫ y : ℝ, (shigaBasisClamp b n k y) ^ 2
        ≤ ∫ y : ℝ, (2 * ((b k : ℝ → ℝ) y) ^ 2 +
            2 * (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y) ^ 2) :=
          integral_mono hclamp_int ((hbk_int.const_mul 2).add (hdiff_int.const_mul 2)) fun y ↦ by
            nlinarith [sq_nonneg (shigaBasisClamp b n k y - 2 * (b k : ℝ → ℝ) y)]
      _ = 2 * (∫ y : ℝ, ((b k : ℝ → ℝ) y) ^ 2) +
            2 * (∫ y : ℝ, (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y) ^ 2) := by
          rw [integral_add (hbk_int.const_mul 2) (hdiff_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * 1 + 2 * (2 : ℝ)⁻¹ ^ (n + k + 2) := by
          rw [hbk_sq]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (integral_sq_shigaBasisClamp_sub_le b n k) zero_le_two)
      _ ≤ 3 := by
          have hpow : (2 : ℝ)⁻¹ ^ (n + k + 2) ≤ (2 : ℝ)⁻¹ ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          norm_num at hpow; linarith
  have hf2_le : ∫ y : ℝ, (f y) ^ 2 ≤ shigaDiscQuad γ u₀ b h M_h n φ j ω := by
    have hq_int : Integrable (fun y ↦ (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) *
        (shigaHeatFlow δ φ y) ^ 2) volume := by
      have hexp2 : Integrable (fun y : ℝ ↦ exp (-(2 : ℝ) * |y|)) volume :=
        integrable_exp_neg_mul_abs two_pos
      refine (hexp2.const_mul (Mj ^ (2 * γ) * Cφ ^ 2)).mono'
        (((hdu_cont.measurable.pow_const (2 * γ)).mul
          (hPφ_cont.pow 2).measurable).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      have hu_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω y
      have hu_le := shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀_le j ω y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hu_nn _) (sq_nonneg _))]
      have h1 : (shigaHeatFlow δ φ y) ^ 2 ≤ Cφ ^ 2 * exp (-(2 : ℝ) * |y|) := by
        calc (shigaHeatFlow δ φ y) ^ 2 = |shigaHeatFlow δ φ y| ^ 2 := (sq_abs _).symm
          _ ≤ (Cφ * exp (-|y|)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hCφ δ ⟨hδpos.le, hδle1⟩ y) 2
          _ = Cφ ^ 2 * exp (-(2 : ℝ) * |y|) := by
              rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
      calc (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) * (shigaHeatFlow δ φ y) ^ 2
          ≤ Mj ^ (2 * γ) * (Cφ ^ 2 * exp (-(2 : ℝ) * |y|)) :=
            mul_le_mul (rpow_le_rpow hu_nn hu_le (by linarith)) h1 (sq_nonneg _)
              (rpow_nonneg (hu_nn.trans hu_le) _)
        _ = (Mj ^ (2 * γ) * Cφ ^ 2) * exp (-(2 : ℝ) * |y|) := by ring
    rw [shigaDiscQuad_def]
    refine integral_mono hf_lp.integrable_sq hq_int fun y ↦ ?_
    have hu_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω y
    have hs_nn : 0 ≤ shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) :=
      shigaSigma_nonneg (by positivity)
    have hsq : (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y)) ^ 2 ≤
        (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) := by
      calc (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y)) ^ 2
          ≤ ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ) ^ 2 :=
            pow_le_pow_left₀ hs_nn (shigaSigma_le_rpow hu_nn) 2
        _ = (shigaDiscU γ u₀ b h M_h n j ω y) ^ (2 * γ) := by
            rw [← rpow_natCast, ← rpow_mul hu_nn]; norm_num; ring_nf
    dsimp only [f]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  rw [hA_eq]
  calc (∫ y : ℝ, f y * shigaBasisClamp b n k y) ^ 2
      ≤ (∫ y : ℝ, (f y) ^ 2) * (∫ y : ℝ, (shigaBasisClamp b n k y) ^ 2) :=
        sq_integral_mul_le_sq hf_lp (memLp_shigaBasisClamp b n k)
    _ ≤ shigaDiscQuad γ u₀ b h M_h n φ j ω * 3 :=
        mul_le_mul hf2_le hb_norm (integral_nonneg fun _ ↦ sq_nonneg _)
          (shigaDiscQuad_nonneg hu₀_nn b hh_bdd n φ j ω)
    _ = 3 * shigaDiscQuad γ u₀ b h M_h n φ j ω := mul_comm _ _

/-- Uniform `L²` bound for `shigaDiscA` on grid nodes `j ≤ T * N_n`, uniform in `n, j, k`. -/
lemma shigaDiscA_sq_L1_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T : ℕ) :
    ∃ C_A : ℝ, 0 ≤ C_A ∧
      ∀ n k : ℕ, ∀ j ≤ T * shigaStepsPerUnit b M_h n,
        ∫ ω, (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 ∂shigaCoinMeasure ≤ C_A := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_DQ, hCDQ0, hCDQ⟩ :=
    shigaDiscQuad_L1_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum
      hφ hsupp T
  refine ⟨3 * C_DQ, by positivity, fun n k j hj ↦ ?_⟩
  have hint_A : Integrable (fun ω ↦ (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2)
      shigaCoinMeasure :=
    integrable_comp_shigaDiscU γ u₀ b h M_h n j fun f ↦
      (∫ y : ℝ, shigaSigma γ (n + 1 : ℝ) (f y) * shigaBasisClamp b n k y *
        shigaHeatFlow (shigaStepSize b M_h n) φ y) ^ 2
  have hint_Q : Integrable (fun ω ↦ shigaDiscQuad γ u₀ b h M_h n φ j ω) shigaCoinMeasure :=
    integrable_comp_shigaDiscU γ u₀ b h M_h n j fun f ↦
      ∫ y : ℝ, (f y) ^ (2 * γ) * (shigaHeatFlow (shigaStepSize b M_h n) φ y) ^ 2
  calc ∫ ω, (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 ∂shigaCoinMeasure
      ≤ ∫ ω, 3 * shigaDiscQuad γ u₀ b h M_h n φ j ω ∂shigaCoinMeasure :=
        integral_mono hint_A (hint_Q.const_mul 3) fun ω ↦
          sq_shigaDiscA_le_three_mul_shigaDiscQuad (by linarith) hu₀_cont hu₀_nn b
            hh_meas hh_bdd hφ hsupp n j k ω
    _ = 3 * ∫ ω, shigaDiscQuad γ u₀ b h M_h n φ j ω ∂shigaCoinMeasure :=
        integral_const_mul _ _
    _ ≤ 3 * C_DQ := mul_le_mul_of_nonneg_left (hCDQ n j hj) (by norm_num)

/-- Uniform `L²` bound for `shigaDiscB` on grid nodes `j ≤ T * N_n`, uniform in `n, j, k`. -/
lemma shigaDiscB_sq_L1_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T : ℕ) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧
      ∀ n k : ℕ, ∀ j ≤ T * shigaStepsPerUnit b M_h n,
        ∫ ω, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 ∂shigaCoinMeasure ≤ C_B := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaDiscU_pairing_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum T (p := 1) le_rfl
  obtain ⟨Cφ, hCφ0, hCφ⟩ :=
    exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport hφ hsupp
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hsupp
  set Cg : ℝ := √(max M_h 0) * Cφ
  refine ⟨(2 * Cg) ^ 2 * CU * 2, by positivity, fun n k j hj ↦ ?_⟩
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  have hPφ_cont : Continuous (fun y ↦ shigaHeatFlow δ φ y) :=
    continuous_shigaHeatFlow_space_of_bounded hδpos hφ.aestronglyMeasurable
      (M := Mφ) fun y ↦ by simpa [Real.norm_eq_abs] using hMφ y
  let g : ℝ → ℝ := fun y ↦ h k y * shigaHeatFlow δ φ y
  have hg_meas : Measurable g := (hh_meas k).mul hPφ_cont.measurable
  have hg_le : ∀ y, |g y| ≤ Cg * exp (-|y|) := fun y ↦ by
    dsimp only [g, Cg]; rw [abs_mul, mul_assoc]
    exact mul_le_mul (hh_bdd k y) (hCφ δ ⟨hδpos.le, hδle1⟩ y)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  have heq : (fun ω ↦ (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) =
      fun ω ↦ (∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y * g y) ^ (2 * 1) := by
    ext ω; rw [mul_one]; congr 1
    change ∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaHeatFlow δ φ y = _
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [g]; ring)
  rw [heq]
  exact hCU n j hj (by positivity) hg_meas hg_le

end CanonicalModes

end ProbabilityTheory.Shiga

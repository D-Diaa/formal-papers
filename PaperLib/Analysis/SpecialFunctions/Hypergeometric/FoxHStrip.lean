module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH
public import PaperLib.Analysis.SpecialFunctions.MeijerG

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Mellin--Barnes Strip Theory for Fox's $H$-Function with General Numerator Pole Avoidance

This module extends `PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH` with strip
holomorphicity, Stirling vertical-line decay, contour-abscissa invariance, continuity, Schwarz
reflection, and the Kilbas--Saigo Mellin transform theorem under exact numerator-pole avoidance
(`IsFoxHNumOpenStrip`), together with the all-lower-numerator (`n = 0, m = q`) Mellin
specialization, the `Real.meijerG` bridge, and a quadratic-moment sign-change witness:

1. **Numerator-pole-avoiding strips** (`Hypergeometric.IsFoxHNumOpenStrip`,
   `Hypergeometric.isFoxHNumOpenStrip_iff`, `Hypergeometric.IsFoxHOpenStrip.isFoxHNumOpenStrip`,
   `Hypergeometric.differentiableOn_foxHKernel_of_num`): denominator Gamma factors are handled via
   entire reciprocal Gamma holomorphicity (`Complex.differentiable_one_div_Gamma`).
2. **Stirling vertical-line bounds and vertical integrability**:
   `Hypergeometric.exists_norm_foxHKernel_le_exp_neg_mul_of_num`,
   `Hypergeometric.verticalIntegrable_foxHKernel_of_num`, and `Hypergeometric.isFoxHStrip_of_num`.
3. **Contour invariance, continuity, Schwarz reflection, and Mellin inversion**:
   `Hypergeometric.foxHReal_eq_of_num_strip`, `Hypergeometric.continuousOn_foxHReal_of_num`,
   `Hypergeometric.foxHKernel_conj`, `Hypergeometric.foxHReal_conj`,
   `Hypergeometric.foxHReal_im_eq_zero`, `Hypergeometric.hasMellin_foxHReal_of_num_strip`,
   `Hypergeometric.mellin_foxHReal_of_num_strip`.
4. **Upper-empty (`n = 0, m = q`) specialization and `Real.meijerG` bridge**:
   `Hypergeometric.hasMellin_foxHReal_of_upperEmpty`,
   `Hypergeometric.mellin_foxHReal_of_upperEmpty`,
   `Hypergeometric.continuousOn_foxHReal_of_upperEmpty`,
   `Hypergeometric.foxHReal_eq_of_upperEmpty`, `Hypergeometric.meijerGKernel_eq_foxHKernel`, and
   `Hypergeometric.ofReal_meijerG_eq_foxHReal`.
5. **Sign-change witness**: `Hypergeometric.exists_pos_foxHReal_re_neg_upperEmpty_witness` shows
   that $H_{1, 2}^{2, 0}[x \mid (-3/4, 1); (0, 1), (1, 1)]_c$ takes strictly negative real values
   on `(0, ∞)` for every `c > 0`.
-/

public section

noncomputable section

namespace Hypergeometric

open Complex Filter MeasureTheory Set Finset
open scoped Topology ComplexConjugate Real

/-! ### 1. Numerator-Pole-Avoiding Open Strips and Kernel Holomorphicity -/

/-- Open vertical strip `(σ₁, σ₂)` on which `m ≤ q`, `n ≤ p`, `A_i > 0`, `B_j > 0`,
`0 < foxHConvergenceCoeff m n A B`, and the numerator Gamma arguments `b_j + B_j * s` (`j < m`)
and `1 - a_i - A_i * s` (`i < n`) avoid `-ℕ`. Denominator Gamma poles are harmless because
`z ↦ (Gamma z)⁻¹` is entire. -/
def IsFoxHNumOpenStrip {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (σ₁ σ₂ : ℝ) : Prop :=
  σ₁ < σ₂ ∧ m ≤ q ∧ n ≤ p ∧ (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
  0 < foxHConvergenceCoeff m n A B ∧
  (∀ s : ℂ, σ₁ < s.re → s.re < σ₂ →
    ∀ j : Fin q, j.1 < m → ∀ k : ℕ, b j + (B j : ℂ) * s ≠ -(k : ℂ)) ∧
  (∀ s : ℂ, σ₁ < s.re → s.re < σ₂ →
    ∀ i : Fin p, i.1 < n → ∀ k : ℕ, 1 - a i - (A i : ℂ) * s ≠ -(k : ℂ))

/-- Equivalence characterizing `Hypergeometric.IsFoxHNumOpenStrip`. -/
@[simp, grind =]
theorem isFoxHNumOpenStrip_iff {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (σ₁ σ₂ : ℝ) :
    IsFoxHNumOpenStrip m n a A b B σ₁ σ₂ ↔
      σ₁ < σ₂ ∧ m ≤ q ∧ n ≤ p ∧ (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
      0 < foxHConvergenceCoeff m n A B ∧
      (∀ s : ℂ, σ₁ < s.re → s.re < σ₂ →
        ∀ j : Fin q, j.1 < m → ∀ k : ℕ, b j + (B j : ℂ) * s ≠ -(k : ℂ)) ∧
      (∀ s : ℂ, σ₁ < s.re → s.re < σ₂ →
        ∀ i : Fin p, i.1 < n → ∀ k : ℕ, 1 - a i - (A i : ℂ) * s ≠ -(k : ℂ)) :=
  Iff.rfl

/-- Every `IsFoxHOpenStrip` is in particular an `IsFoxHNumOpenStrip`. -/
theorem IsFoxHOpenStrip.isFoxHNumOpenStrip {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {σ₁ σ₂ : ℝ}
    (h : IsFoxHOpenStrip m n a A b B σ₁ σ₂) :
    IsFoxHNumOpenStrip m n a A b B σ₁ σ₂ := by
  obtain ⟨hσ, hm, hn, hA, hB, hΩ, hb, ha, _, _⟩ := h
  refine ⟨hσ, hm, hn, hA, hB, hΩ, fun s hs₁ _ j hj k hpole ↦ ?_, fun s _ hs₂ i hi k hpole ↦ ?_⟩
  · have hre := congrArg re hpole
    have hre' : (b j).re + B j * s.re = -(k : ℝ) := by simpa using hre
    have hpos : 0 < (b j).re + B j * s.re := by nlinarith [hb j hj, hB j]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hre := congrArg re hpole
    have hre' : 1 - (a i).re - A i * s.re = -(k : ℝ) := by simpa using hre
    have hpos : 0 < 1 - (a i).re - A i * s.re := by nlinarith [ha i hi, hA i]
    linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma foxHKernel_eq_prod_mul_inv {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) (A : Fin p → ℝ) (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℂ) :
    foxHKernel m n a A b B s =
      (∏ j : Fin q with j.1 < m, Gamma (b j + (B j : ℂ) * s)) *
        (∏ i : Fin p with i.1 < n, Gamma (1 - a i - (A i : ℂ) * s)) *
        (∏ j : Fin q with m ≤ j.1, (Gamma (1 - b j - (B j : ℂ) * s))⁻¹) *
        (∏ i : Fin p with n ≤ i.1, (Gamma (a i + (A i : ℂ) * s))⁻¹) := by
  rw [foxHKernel_def, div_eq_mul_inv, mul_inv, prod_inv_distrib, prod_inv_distrib]; ring

private lemma differentiableAt_finset_prod_c {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {s : ℂ}
    (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) s) :
    DifferentiableAt ℂ (fun z ↦ ∏ i ∈ S, f i z) s := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [show (fun z ↦ ∏ i ∈ insert a S, f i z) = fun z ↦ f a z * ∏ i ∈ S, f i z from
      funext fun _ ↦ prod_insert ha]
    exact (hf a (mem_insert_self a S)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma differentiableAt_foxHKernel_of_num {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {s : ℂ}
    (hpole_b : ∀ j : Fin q, j.1 < m → ∀ k : ℕ, b j + (B j : ℂ) * s ≠ -(k : ℂ))
    (hpole_a : ∀ i : Fin p, i.1 < n → ∀ k : ℕ, 1 - a i - (A i : ℂ) * s ≠ -(k : ℂ)) :
    DifferentiableAt ℂ (foxHKernel m n a A b B) s := by
  rw [funext (foxHKernel_eq_prod_mul_inv m n a A b B)]
  refine (((differentiableAt_finset_prod_c _ fun j hj ↦
      (differentiableAt_Gamma _ (hpole_b j (mem_filter.mp hj).2)).comp s
        (by fun_prop)).mul
    (differentiableAt_finset_prod_c _ fun i hi ↦
      (differentiableAt_Gamma _ (hpole_a i (mem_filter.mp hi).2)).comp s
        (by fun_prop))).mul
    (differentiableAt_finset_prod_c _ fun j _ ↦
      differentiable_one_div_Gamma.differentiableAt.comp s (by fun_prop))).mul
    (differentiableAt_finset_prod_c _ fun i _ ↦
      differentiable_one_div_Gamma.differentiableAt.comp s (by fun_prop))

/-- **Holomorphicity on a numerator-pole-avoiding strip**: `foxHKernel m n a A b B` is complex
differentiable on `{s : ℂ | σ₁ < s.re ∧ s.re < σ₂}` whenever `IsFoxHNumOpenStrip` holds. -/
theorem differentiableOn_foxHKernel_of_num {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {σ₁ σ₂ : ℝ}
    (hstrip : IsFoxHNumOpenStrip m n a A b B σ₁ σ₂) :
    DifferentiableOn ℂ (foxHKernel m n a A b B) {s : ℂ | σ₁ < s.re ∧ s.re < σ₂} :=
  fun s hs ↦ (differentiableAt_foxHKernel_of_num
    (hstrip.2.2.2.2.2.2.1 s hs.1 hs.2) (hstrip.2.2.2.2.2.2.2 s hs.1 hs.2)).differentiableWithinAt

/-! ### 2. Stirling Vertical-Line Exponential Decay and Vertical Integrability -/

private lemma stirling_vertical_gamma_bounds (w : ℂ) {γ : ℝ} (hγ : 0 < γ) (σ₁ σ₂ : ℝ) :
    ∃ T₀ ≥ 1, ∃ B > 0, ∃ k : ℕ, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖Gamma (w + (γ : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        B * (1 + |t|) ^ k * Real.exp (-(Real.pi / 2) * γ * |t|) ∧
      ‖(Gamma (w + (γ : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
        B * (1 + |t|) ^ k * Real.exp ((Real.pi / 2) * γ * |t|) := by
  let x₀ : ℝ := w.re + γ * σ₁
  let x₁ : ℝ := w.re + γ * σ₂
  obtain ⟨c₁, c₂, hc₁, hc₂, hG⟩ := exists_vertical_strip_Gamma_bounds x₀ x₁
  let k : ℕ := ⌈max |x₀ - 1 / 2| |x₁ - 1 / 2|⌉₊
  let T₀ : ℝ := max 1 ((2 * |w.im| + 4) / γ)
  let M : ℝ := |w.im| + γ + 1
  let B : ℝ := max c₂ c₁⁻¹ * M ^ k * Real.exp (Real.pi * |w.im| / 2)
  have hM : 1 ≤ M := by
    have hnn : 0 ≤ |w.im| + γ := by positivity
    dsimp [M]; linarith
  refine ⟨T₀, le_max_left _ _, B, by positivity, k, fun σ hσm t ht ↦ ?_⟩
  set z : ℂ := w + (γ : ℂ) * ((σ : ℂ) + (t : ℂ) * I)
  have hx_mem : z.re ∈ Icc x₀ x₁ := by
    have hzre : z.re = w.re + γ * σ := by simp [z]
    rw [hzre]; exact ⟨by dsimp [x₀]; nlinarith [hσm.1], by dsimp [x₁]; nlinarith [hσm.2]⟩
  have hzim_eq : z.im = w.im + γ * t := by simp [z]
  have hγt : 2 * |w.im| + 4 ≤ γ * |t| := by
    have h1 := (div_le_iff₀ hγ).mp ((le_max_right _ _).trans ht); linarith [mul_comm |t| γ]
  have hy1 : 1 ≤ |z.im| := by
    have h := abs_sub_abs_le_abs_sub (γ * t) (-w.im)
    rw [abs_mul, abs_of_pos hγ, abs_neg, sub_neg_eq_add, add_comm, ← hzim_eq] at h
    linarith [abs_nonneg w.im]
  have hy_pos : 0 < |z.im| := lt_of_lt_of_le zero_lt_one hy1
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  have hy_hi : |z.im| ≤ M * (1 + |t|) := by
    have h1 := abs_add_le w.im (γ * t); rw [abs_mul, abs_of_pos hγ, ← hzim_eq] at h1
    dsimp [M]; nlinarith [abs_nonneg w.im]
  have hz_eq : ((z.re : ℂ) + (z.im : ℂ) * I) = z := by apply Complex.ext <;> simp
  obtain ⟨hlo, hhi⟩ := hG z.re hx_mem z.im hy1
  rw [hz_eq] at hlo hhi
  have hk_abs : |z.re - 1 / 2| ≤ k := by
    have h1 : x₀ - 1 / 2 ≤ z.re - 1 / 2 := by linarith [hx_mem.1]
    have h2 : z.re - 1 / 2 ≤ x₁ - 1 / 2 := by linarith [hx_mem.2]
    have h3 : |z.re - 1 / 2| ≤ max |x₀ - 1 / 2| |x₁ - 1 / 2| := abs_le.mpr
      ⟨by linarith [neg_abs_le (x₀ - 1 / 2), le_max_left |x₀ - 1 / 2| |x₁ - 1 / 2|],
       by linarith [le_abs_self (x₁ - 1 / 2), le_max_right |x₀ - 1 / 2| |x₁ - 1 / 2|]⟩
    exact h3.trans (Nat.le_ceil _)
  have hpow_le : ∀ e : ℝ, e ≤ (k : ℝ) → |z.im| ^ e ≤ M ^ k * (1 + |t|) ^ k := fun e he ↦ by
    have h1 : |z.im| ^ e ≤ |z.im| ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 he
    rw [Real.rpow_natCast] at h1
    exact h1.trans ((pow_le_pow_left₀ hy_pos.le hy_hi k).trans_eq (mul_pow _ _ _))
  have hpow_up := hpow_le (z.re - 1 / 2) (le_trans (le_abs_self _) hk_abs)
  have hpow_dn := hpow_le (-(z.re - 1 / 2)) (le_trans (neg_le_abs _) hk_abs)
  have hy_diff : abs (|z.im| - γ * |t|) ≤ |w.im| := by
    have h1 := (abs_add_le w.im (γ * t)).trans_eq (by rw [abs_mul, abs_of_pos hγ])
    have h2 := abs_sub_abs_le_abs_sub (γ * t) (-w.im)
    rw [abs_mul, abs_of_pos hγ, abs_neg, sub_neg_eq_add] at h2
    rw [add_comm w.im] at h1
    rw [hzim_eq, add_comm w.im]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp_up : Real.exp (-Real.pi * |z.im| / 2) ≤
      Real.exp (Real.pi * |w.im| / 2) * Real.exp (-(Real.pi / 2) * γ * |t|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr
      (by nlinarith [(abs_le.mp hy_diff).1, Real.pi_pos])
  have hexp_dn : Real.exp (Real.pi * |z.im| / 2) ≤
      Real.exp (Real.pi * |w.im| / 2) * Real.exp ((Real.pi / 2) * γ * |t|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr
      (by nlinarith [(abs_le.mp hy_diff).2, Real.pi_pos])
  constructor
  · calc ‖Gamma z‖ ≤ c₂ * |z.im| ^ (z.re - 1 / 2) * Real.exp (-Real.pi * |z.im| / 2) := hhi
      _ ≤ max c₂ c₁⁻¹ * (M ^ k * (1 + |t|) ^ k) *
            (Real.exp (Real.pi * |w.im| / 2) * Real.exp (-(Real.pi / 2) * γ * |t|)) := by
          gcongr; exact le_max_left _ _
      _ = B * (1 + |t|) ^ k * Real.exp (-(Real.pi / 2) * γ * |t|) := by dsimp [B]; ring
  · have hpos_lb : 0 < c₁ * |z.im| ^ (z.re - 1 / 2) * Real.exp (-Real.pi * |z.im| / 2) := by
      positivity
    have hinv_le : ‖Gamma z‖⁻¹ ≤
        c₁⁻¹ * |z.im| ^ (-(z.re - 1 / 2)) * Real.exp (Real.pi * |z.im| / 2) := by
      refine (inv_anti₀ hpos_lb hlo).trans_eq ?_
      rw [mul_inv, mul_inv, ← Real.rpow_neg hy_pos.le, ← Real.exp_neg,
        show -(-Real.pi * |z.im| / 2) = Real.pi * |z.im| / 2 by ring]
    rw [norm_inv]
    calc ‖Gamma z‖⁻¹ ≤ c₁⁻¹ * |z.im| ^ (-(z.re - 1 / 2)) * Real.exp (Real.pi * |z.im| / 2) :=
          hinv_le
      _ ≤ max c₂ c₁⁻¹ * (M ^ k * (1 + |t|) ^ k) *
            (Real.exp (Real.pi * |w.im| / 2) * Real.exp ((Real.pi / 2) * γ * |t|)) := by
          gcongr; exact le_max_right _ _
      _ = B * (1 + |t|) ^ k * Real.exp ((Real.pi / 2) * γ * |t|) := by dsimp [B]; ring

private lemma stirling_vertical_gamma_sub_bounds (w : ℂ) {γ : ℝ} (hγ : 0 < γ) (σ₁ σ₂ : ℝ) :
    ∃ T₀ ≥ 1, ∃ B > 0, ∃ k : ℕ, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖Gamma (w - (γ : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        B * (1 + |t|) ^ k * Real.exp (-(Real.pi / 2) * γ * |t|) ∧
      ‖(Gamma (w - (γ : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
        B * (1 + |t|) ^ k * Real.exp ((Real.pi / 2) * γ * |t|) := by
  obtain ⟨T₀, hT₀, B, hB, k, hbd⟩ :=
    stirling_vertical_gamma_bounds w hγ (-σ₂) (-σ₁)
  refine ⟨T₀, hT₀, B, hB, k, fun σ hσm t ht ↦ ?_⟩
  have h := hbd (-σ) ⟨neg_le_neg hσm.2, neg_le_neg hσm.1⟩ (-t) (by rwa [abs_neg])
  rwa [show w + (γ : ℂ) * (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) =
    w - (γ : ℂ) * ((σ : ℂ) + (t : ℂ) * I) by push_cast; ring, abs_neg] at h

private lemma finset_prod_gamma_vertical_bound {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (γ : ι → ℝ) (σ₁ σ₂ : ℝ)
    (hfactor : ∀ i ∈ S, ∃ T₀ ≥ 1, ∃ B > 0, ∃ m : ℕ, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖f i ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B * (1 + |t|) ^ m * Real.exp (γ i * |t|)) :
    ∃ T₀ ≥ 1, ∃ B > 0, ∃ m : ℕ, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖∏ i ∈ S, f i ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        B * (1 + |t|) ^ m * Real.exp ((∑ i ∈ S, γ i) * |t|) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, le_rfl, 1, one_pos, 0, fun _ _ _ _ ↦ by simp⟩
  | insert a S ha ih =>
    obtain ⟨T₁, hT₁, B₁, hB₁, m₁, h1⟩ := hfactor a (mem_insert_self a S)
    obtain ⟨T₂, _, B₂, hB₂, m₂, h2⟩ := ih (fun i hi ↦ hfactor i (mem_insert_of_mem hi))
    refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), B₁ * B₂, mul_pos hB₁ hB₂, m₁ + m₂,
      fun σ hσ t ht ↦ ?_⟩
    rw [prod_insert ha, sum_insert ha, norm_mul]
    calc ‖f a ((σ : ℂ) + (t : ℂ) * I)‖ * ‖∏ i ∈ S, f i ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ (B₁ * (1 + |t|) ^ m₁ * Real.exp (γ a * |t|)) *
            (B₂ * (1 + |t|) ^ m₂ * Real.exp ((∑ i ∈ S, γ i) * |t|)) :=
          mul_le_mul (h1 σ hσ t ((le_max_left _ _).trans ht))
            (h2 σ hσ t ((le_max_right _ _).trans ht)) (norm_nonneg _) (by positivity)
      _ = B₁ * B₂ * (1 + |t|) ^ (m₁ + m₂) * Real.exp ((γ a + ∑ i ∈ S, γ i) * |t|) := by
          rw [pow_add, add_mul, Real.exp_add]; ring

private lemma pow_le_factorial_mul_exp {ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) (m : ℕ) :
    u ^ m ≤ (m.factorial : ℝ) * ε⁻¹ ^ m * Real.exp (ε * u) := by
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmul := mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (ε * u) (mul_nonneg hε.le hu) m)
    (by positivity : 0 ≤ (m.factorial : ℝ) * ε⁻¹ ^ m)
  have hε_cancel : ε⁻¹ ^ m * ε ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
  have hcancel : (m.factorial : ℝ) * ε⁻¹ ^ m * ((ε * u) ^ m / (m.factorial : ℝ)) = u ^ m := by
    rw [mul_pow]; field_simp [hfac]; linear_combination u ^ m * hε_cancel
  linarith

/-- **Stirling vertical-line exponential decay of `foxHKernel`**: when `A_i > 0`, `B_j > 0`,
and `0 < foxHConvergenceCoeff m n A B`, on every compact interval `[σ₁, σ₂]` and for every rate
`η < (π / 2) * foxHConvergenceCoeff m n A B`,
`‖foxHKernel m n a A b B (σ + t * I)‖ ≤ C * exp (-η * |t|)` for large `|t|`. -/
theorem exists_norm_foxHKernel_le_exp_neg_mul_of_num {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) {A : Fin p → ℝ} (b : Fin q → ℂ) {B : Fin q → ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j)
    (σ₁ σ₂ : ℝ)
    {η : ℝ} (hη : η < (Real.pi / 2) * foxHConvergenceCoeff m n A B) :
    ∃ T₀ ≥ 1, ∃ C > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖foxHKernel m n a A b B ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.exp (-η * |t|) := by
  obtain ⟨T₁, hT₁, B₁, hB₁, k₁, h1⟩ := finset_prod_gamma_vertical_bound
    (univ.filter (fun j : Fin q ↦ j.1 < m)) (fun j z ↦ Gamma (b j + (B j : ℂ) * z))
    (fun j ↦ -(Real.pi / 2) * B j) σ₁ σ₂ fun j _ ↦ by
      obtain ⟨T, hT, Bd, hBd, k, h⟩ := stirling_vertical_gamma_bounds (b j) (hB j) σ₁ σ₂
      exact ⟨T, hT, Bd, hBd, k, fun σ hm t ht ↦ (h σ hm t ht).1⟩
  obtain ⟨T₂, _, B₂, hB₂, k₂, h2⟩ := finset_prod_gamma_vertical_bound
    (univ.filter (fun i : Fin p ↦ i.1 < n)) (fun i z ↦ Gamma (1 - a i - (A i : ℂ) * z))
    (fun i ↦ -(Real.pi / 2) * A i) σ₁ σ₂ fun i _ ↦ by
      obtain ⟨T, hT, Bd, hBd, k, h⟩ := stirling_vertical_gamma_sub_bounds (1 - a i) (hA i) σ₁ σ₂
      exact ⟨T, hT, Bd, hBd, k, fun σ hm t ht ↦ by
        simpa only [sub_eq_add_neg] using (h σ hm t ht).1⟩
  obtain ⟨T₃, _, B₃, hB₃, k₃, h3⟩ := finset_prod_gamma_vertical_bound
    (univ.filter (fun j : Fin q ↦ m ≤ j.1)) (fun j z ↦ (Gamma (1 - b j - (B j : ℂ) * z))⁻¹)
    (fun j ↦ (Real.pi / 2) * B j) σ₁ σ₂ fun j _ ↦ by
      obtain ⟨T, hT, Bd, hBd, k, h⟩ := stirling_vertical_gamma_sub_bounds (1 - b j) (hB j) σ₁ σ₂
      exact ⟨T, hT, Bd, hBd, k, fun σ hm t ht ↦ by
        simpa only [sub_eq_add_neg] using (h σ hm t ht).2⟩
  obtain ⟨T₄, _, B₄, hB₄, k₄, h4⟩ := finset_prod_gamma_vertical_bound
    (univ.filter (fun i : Fin p ↦ n ≤ i.1)) (fun i z ↦ (Gamma (a i + (A i : ℂ) * z))⁻¹)
    (fun i ↦ (Real.pi / 2) * A i) σ₁ σ₂ fun i _ ↦ by
      obtain ⟨T, hT, Bd, hBd, k, h⟩ := stirling_vertical_gamma_bounds (a i) (hA i) σ₁ σ₂
      exact ⟨T, hT, Bd, hBd, k, fun σ hm t ht ↦ (h σ hm t ht).2⟩
  let T₀ : ℝ := max (max T₁ T₂) (max T₃ T₄)
  let M : ℕ := k₁ + k₂ + k₃ + k₄
  let ε : ℝ := (Real.pi / 2) * foxHConvergenceCoeff m n A B - η
  have hε : 0 < ε := sub_pos.mpr hη
  let C : ℝ := (B₁ * B₂ * B₃ * B₄) * ((M.factorial : ℝ) * ε⁻¹ ^ M * Real.exp ε)
  refine ⟨T₀, hT₁.trans ((le_max_left _ _).trans (le_max_left _ _)), C, by positivity,
    fun σ hm t ht ↦ ?_⟩
  rw [foxHKernel_eq_prod_mul_inv, norm_mul, norm_mul, norm_mul]
  have hb1 := h1 σ hm t (((le_max_left T₁ T₂).trans (le_max_left _ _)).trans ht)
  have hb2 := h2 σ hm t (((le_max_right T₁ T₂).trans (le_max_left _ _)).trans ht)
  have hb3 := h3 σ hm t (((le_max_left T₃ T₄).trans (le_max_right _ _)).trans ht)
  have hb4 := h4 σ hm t (((le_max_right T₃ T₄).trans (le_max_right _ _)).trans ht)
  have hdom := pow_le_factorial_mul_exp hε (by positivity : 0 ≤ 1 + |t|) M
  set E₁ := Real.exp ((∑ j ∈ univ.filter (fun j : Fin q ↦ j.1 < m), -(Real.pi / 2) * B j) * |t|)
  set E₂ := Real.exp ((∑ i ∈ univ.filter (fun i : Fin p ↦ i.1 < n), -(Real.pi / 2) * A i) * |t|)
  set E₃ := Real.exp ((∑ j ∈ univ.filter (fun j : Fin q ↦ m ≤ j.1), (Real.pi / 2) * B j) * |t|)
  set E₄ := Real.exp ((∑ i ∈ univ.filter (fun i : Fin p ↦ n ≤ i.1), (Real.pi / 2) * A i) * |t|)
  have hexp : E₁ * E₂ * E₃ * E₄ =
      Real.exp (-(Real.pi / 2) * foxHConvergenceCoeff m n A B * |t|) := by
    dsimp only [E₁, E₂, E₃, E₄]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    rw [foxHConvergenceCoeff_def, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]; ring
  have hexp_eq : Real.exp (ε * (1 + |t|)) *
      Real.exp (-(Real.pi / 2) * foxHConvergenceCoeff m n A B * |t|) =
      Real.exp ε * Real.exp (-η * |t|) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [ε]; ring
  calc _ ≤ (B₁ * (1 + |t|) ^ k₁ * E₁) * (B₂ * (1 + |t|) ^ k₂ * E₂) *
          (B₃ * (1 + |t|) ^ k₃ * E₃) * (B₄ * (1 + |t|) ^ k₄ * E₄) := by gcongr
    _ = (B₁ * B₂ * B₃ * B₄) * (1 + |t|) ^ M *
          Real.exp (-(Real.pi / 2) * foxHConvergenceCoeff m n A B * |t|) := by
        dsimp only [M]; rw [pow_add, pow_add, pow_add, ← hexp]; ring
    _ ≤ (B₁ * B₂ * B₃ * B₄) * ((M.factorial : ℝ) * ε⁻¹ ^ M * Real.exp (ε * (1 + |t|))) *
          Real.exp (-(Real.pi / 2) * foxHConvergenceCoeff m n A B * |t|) := by gcongr
    _ = C * Real.exp (-η * |t|) := by
        calc _ = (B₁ * B₂ * B₃ * B₄) * ((M.factorial : ℝ) * ε⁻¹ ^ M) *
            (Real.exp (ε * (1 + |t|)) *
              Real.exp (-(Real.pi / 2) * foxHConvergenceCoeff m n A B * |t|)) := by ring
          _ = C * Real.exp (-η * |t|) := by rw [hexp_eq]; dsimp only [C]; ring

private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- **Vertical integrability of `foxHKernel` on any numerator-pole-avoiding vertical line**:
if `A_i > 0`, `B_j > 0`, `0 < foxHConvergenceCoeff m n A B`, and the numerator Gamma factors
avoid `-ℕ` along `Re s = σ`, then `foxHKernel m n a A b B` is vertically integrable at `σ`. -/
theorem verticalIntegrable_foxHKernel_of_num {p q : ℕ} (m n : ℕ)
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {σ : ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j)
    (hΩ : 0 < foxHConvergenceCoeff m n A B)
    (hpole_b : ∀ t : ℝ, ∀ j : Fin q, j.1 < m →
      ∀ k : ℕ, b j + (B j : ℂ) * ((σ : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ))
    (hpole_a : ∀ t : ℝ, ∀ i : Fin p, i.1 < n →
      ∀ k : ℕ, 1 - a i - (A i : ℂ) * ((σ : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ)) :
    VerticalIntegrable (foxHKernel m n a A b B) σ := by
  let η : ℝ := (Real.pi / 4) * foxHConvergenceCoeff m n A B
  have hη : 0 < η := mul_pos (by positivity) hΩ
  have hη_lt : η < (Real.pi / 2) * foxHConvergenceCoeff m n A B := by
    dsimp only [η]; nlinarith [Real.pi_pos]
  obtain ⟨T₀, _, C₁, _, htail⟩ :=
    exists_norm_foxHKernel_le_exp_neg_mul_of_num m n a b hA hB σ σ hη_lt
  have hcont : Continuous (fun t : ℝ ↦ foxHKernel m n a A b B ((σ : ℂ) + (t : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun t ↦ ContinuousAt.comp
      (g := foxHKernel m n a A b B) (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I)
      (differentiableAt_foxHKernel_of_num (hpole_b t) (hpole_a t)).continuousAt (by fun_prop)
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T₀) T₀)
    (f := fun t : ℝ ↦ ‖foxHKernel m n a A b B ((σ : ℂ) + (t : ℂ) * I)‖ * Real.exp (η * |t|))
    ((continuous_norm.comp hcont).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).continuousOn
  let M : ℝ := max C₁ (max C₂ 0)
  refine ((integrable_exp_neg_mul_abs hη).const_mul M).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : T₀ ≤ |t|
  · exact (htail σ ⟨le_rfl, le_rfl⟩ t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push Not at ht
    have hbd := hC₂ t (abs_le.mp ht.le)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)] at hbd
    calc ‖foxHKernel m n a A b B ((σ : ℂ) + (t : ℂ) * I)‖
        = (‖foxHKernel m n a A b B ((σ : ℂ) + (t : ℂ) * I)‖ * Real.exp (η * |t|)) *
            Real.exp (-η * |t|) := by
          rw [mul_assoc, ← Real.exp_add, show η * |t| + -η * |t| = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ M * Real.exp (-η * |t|) := mul_le_mul_of_nonneg_right
          (hbd.trans ((le_max_left C₂ 0).trans (le_max_right _ _))) (Real.exp_pos _).le

/-- Sufficiency for `Hypergeometric.IsFoxHStrip` even when denominator Gamma factors hit poles
along `Re s = c`. -/
theorem isFoxHStrip_of_num {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) (A : Fin p → ℝ) (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ)
    (hm : m ≤ q) (hn : n ≤ p) (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j)
    (hΩ : 0 < foxHConvergenceCoeff m n A B)
    (hb_num : ∀ j : Fin q, j.1 < m → 0 < (b j).re + B j * c)
    (ha_num : ∀ i : Fin p, i.1 < n → 0 < 1 - (a i).re - A i * c) :
    IsFoxHStrip m n a A b B c := by
  refine ⟨hm, hn, hA, hB, hb_num, ha_num,
    verticalIntegrable_foxHKernel_of_num m n hA hB hΩ (fun t j hj k h ↦ ?_)
      (fun t i hi k h ↦ ?_)⟩
  · have hre := congrArg re h
    have hre' : (b j).re + B j * c = -(k : ℝ) := by simpa using hre
    linarith [hb_num j hj, Nat.cast_nonneg (α := ℝ) k]
  · have hre := congrArg re h
    have hre' : 1 - (a i).re - A i * c = -(k : ℝ) := by simpa using hre
    linarith [ha_num i hi, Nat.cast_nonneg (α := ℝ) k]

/-! ### 3. Contour Invariance, Continuity, Schwarz Reflection, and Mellin Transform -/

private lemma uniform_horizontal_decay_foxHKernel {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) {A : Fin p → ℝ} (b : Fin q → ℂ) {B : Fin q → ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j)
    (hΩ : 0 < foxHConvergenceCoeff m n A B) (σ₁ σ₂ : ℝ) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Icc σ₁ σ₂,
      ‖foxHKernel m n a A b B ((σ : ℂ) + (t : ℂ) * I)‖ ≤ ε := by
  intro ε hε
  let η : ℝ := (Real.pi / 4) * foxHConvergenceCoeff m n A B
  have hη : 0 < η := mul_pos (by positivity) hΩ
  have hη_lt : η < (Real.pi / 2) * foxHConvergenceCoeff m n A B := by
    dsimp only [η]; nlinarith [Real.pi_pos]
  obtain ⟨T₁, _, C, hC, hbd⟩ :=
    exists_norm_foxHKernel_le_exp_neg_mul_of_num m n a b hA hB σ₁ σ₂ hη_lt
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-η * t)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul C
    rwa [mul_zero] at h1
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max T₁ T₂, fun t ht σ hm ↦ ?_⟩
  have hdist := hT₂ |t| ((le_max_right T₁ T₂).trans ht)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
  exact (hbd σ hm t ((le_max_left T₁ T₂).trans ht)).trans hdist.le

/-- **Contour-abscissa independence on `IsFoxHNumOpenStrip`**: for any `c₁, c₂ ∈ (σ₁, σ₂)` and
`0 < x`, `foxHReal m n a A b B c₁ x = foxHReal m n a A b B c₂ x`. -/
theorem foxHReal_eq_of_num_strip {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    {σ₁ σ₂ c₁ c₂ x : ℝ}
    (hstrip : IsFoxHNumOpenStrip m n a A b B σ₁ σ₂)
    (hc₁ : c₁ ∈ Ioo σ₁ σ₂) (hc₂ : c₂ ∈ Ioo σ₁ σ₂) (hx : 0 < x) :
    foxHReal m n a A b B c₁ x = foxHReal m n a A b B c₂ x := by
  have ⟨_, _, _, hA, hB, hΩ, hpole_b, hpole_a⟩ := hstrip
  rw [foxHReal_eq_mellinInv, foxHReal_eq_mellinInv]
  exact MeasureTheory.mellinInv_eq_of_differentiableOn_strip hc₁ hc₂ hx
    (differentiableOn_foxHKernel_of_num hstrip)
    (verticalIntegrable_foxHKernel_of_num m n hA hB hΩ
      (fun t ↦ hpole_b _ (by simpa using hc₁.1) (by simpa using hc₁.2))
      (fun t ↦ hpole_a _ (by simpa using hc₁.1) (by simpa using hc₁.2)))
    (verticalIntegrable_foxHKernel_of_num m n hA hB hΩ
      (fun t ↦ hpole_b _ (by simpa using hc₂.1) (by simpa using hc₂.2))
      (fun t ↦ hpole_a _ (by simpa using hc₂.1) (by simpa using hc₂.2)))
    (uniform_horizontal_decay_foxHKernel m n a b hA hB hΩ (min c₁ c₂) (max c₁ c₂))

/-- **Continuity on `(0, ∞)`** of `foxHReal m n a A b B c` for `c ∈ (σ₁, σ₂)` inside
`IsFoxHNumOpenStrip`. -/
theorem continuousOn_foxHReal_of_num {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    {σ₁ σ₂ c : ℝ} (hstrip : IsFoxHNumOpenStrip m n a A b B σ₁ σ₂) (hc : c ∈ Ioo σ₁ σ₂) :
    ContinuousOn (foxHReal m n a A b B c) (Ioi 0) := by
  obtain ⟨_, _, _, hA, hB, hΩ, hpole_b, hpole_a⟩ := hstrip
  rw [show foxHReal m n a A b B c = mellinInv c (foxHKernel m n a A b B) from
    funext (foxHReal_eq_mellinInv m n a A b B c)]
  exact MeasureTheory.continuousOn_mellinInv (verticalIntegrable_foxHKernel_of_num m n hA hB hΩ
    (fun t ↦ hpole_b _ (by simpa using hc.1) (by simpa using hc.2))
    (fun t ↦ hpole_a _ (by simpa using hc.1) (by simpa using hc.2)))

/-- **Schwarz reflection symmetry of `Hypergeometric.foxHKernel`**. -/
theorem foxHKernel_conj {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) (A : Fin p → ℝ) (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℂ) :
    foxHKernel m n (fun i ↦ conj (a i)) A (fun j ↦ conj (b j)) B (conj s) =
      conj (foxHKernel m n a A b B s) := by
  simp only [foxHKernel_def, map_div₀, map_mul, map_prod]
  refine congrArg₂ _
    (congrArg₂ _ (prod_congr rfl fun j _ ↦ by rw [← Gamma_conj]; simp)
      (prod_congr rfl fun i _ ↦ by rw [← Gamma_conj]; simp))
    (congrArg₂ _ (prod_congr rfl fun j _ ↦ by rw [← Gamma_conj]; simp)
      (prod_congr rfl fun i _ ↦ by rw [← Gamma_conj]; simp))

/-- **Schwarz reflection symmetry of `Hypergeometric.foxHReal`** on `(0, ∞)`. -/
theorem foxHReal_conj {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ) (A : Fin p → ℝ) (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℝ)
    {x : ℝ} (hx : 0 < x) :
    conj (foxHReal m n a A b B c x) =
      foxHReal m n (fun i ↦ conj (a i)) A (fun j ↦ conj (b j)) B c x := by
  rw [foxHReal_eq_mellinInv, foxHReal_eq_mellinInv, mellinInv, mellinInv, real_smul, real_smul,
    map_mul, conj_ofReal, ← integral_conj]
  congr 1; rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← foxHKernel_conj, ← TauCeti.ofReal_cpow_conj hx.le,
    map_neg, show conj ((c : ℂ) + ((-t : ℝ) : ℂ) * I) = (c : ℂ) + (t : ℂ) * I by simp]

/-- **Real-valuedness of `Hypergeometric.foxHReal`** on `(0, ∞)` for real parameter vectors. -/
theorem foxHReal_im_eq_zero {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℝ) (A : Fin p → ℝ) (b : Fin q → ℝ) (B : Fin q → ℝ) (c : ℝ)
    {x : ℝ} (hx : 0 < x) :
    (foxHReal m n (fun i ↦ (a i : ℂ)) A (fun j ↦ (b j : ℂ)) B c x).im = 0 := by
  rw [← conj_eq_iff_im, foxHReal_conj m n _ A _ B c hx]; simp only [conj_ofReal]

/-- **Kilbas--Saigo Mellin transform (`HasMellin` form) on `IsFoxHNumOpenStrip`**: for every
`c ∈ (σ₁, σ₂)` and `σ₁ < s.re < σ₂`, `HasMellin (foxHReal m n a A b B c) s`
` (foxHKernel m n a A b B s)`. -/
theorem hasMellin_foxHReal_of_num_strip {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    {σ₁ σ₂ c : ℝ} {s : ℂ}
    (hstrip : IsFoxHNumOpenStrip m n a A b B σ₁ σ₂)
    (hc : c ∈ Ioo σ₁ σ₂) (hs₀ : σ₁ < s.re) (hs₁ : s.re < σ₂) :
    HasMellin (foxHReal m n a A b B c) s (foxHKernel m n a A b B s) := by
  have ⟨_, _, _, hA, hB, hΩ, hpole_b, hpole_a⟩ := hstrip
  have hm := MeasureTheory.hasMellin_mellinInv_of_strip hc hs₀ hs₁
    (differentiableOn_foxHKernel_of_num hstrip)
    (fun σ hσ ↦ verticalIntegrable_foxHKernel_of_num m n hA hB hΩ
      (fun t ↦ hpole_b _ (by simpa using hσ.1) (by simpa using hσ.2))
      (fun t ↦ hpole_a _ (by simpa using hσ.1) (by simpa using hσ.2)))
    (fun σ_a σ_b _ _ ↦ uniform_horizontal_decay_foxHKernel m n a b hA hB hΩ σ_a σ_b)
  refine ⟨hm.1.congr_fun
    (fun x _ ↦ by dsimp only; rw [foxHReal_eq_mellinInv]) measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by rw [foxHReal_eq_mellinInv])]
  exact hm.2

/-- **Kilbas--Saigo Mellin transform (`mellin` equality form) on `IsFoxHNumOpenStrip`**. -/
theorem mellin_foxHReal_of_num_strip {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    {σ₁ σ₂ c : ℝ} {s : ℂ}
    (hstrip : IsFoxHNumOpenStrip m n a A b B σ₁ σ₂)
    (hc : c ∈ Ioo σ₁ σ₂) (hs₀ : σ₁ < s.re) (hs₁ : s.re < σ₂) :
    mellin (foxHReal m n a A b B c) s = foxHKernel m n a A b B s :=
  (hasMellin_foxHReal_of_num_strip hstrip hc hs₀ hs₁).2

/-! ### 4. Upper-Empty (`n = 0, m = q`) Specialization and `Real.meijerG` Bridge -/

private lemma isFoxHNumOpenStrip_upperEmpty {p q : ℕ}
    (a : Fin p → ℂ) {A : Fin p → ℝ} (b : Fin q → ℂ) {B : Fin q → ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j) (hΩ : 0 < foxHConvergenceCoeff q 0 A B)
    {σ₀ σ₁ : ℝ} (hσ : σ₀ < σ₁) (hσ₀ : ∀ j : Fin q, 0 ≤ (b j).re + B j * σ₀) :
    IsFoxHNumOpenStrip q 0 a A b B σ₀ σ₁ := by
  refine ⟨hσ, le_rfl, Nat.zero_le p, hA, hB, hΩ, fun s hs _ j _ k hk ↦ ?_,
    fun _ _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  have hre : (b j).re + B j * s.re = -(k : ℝ) := by simpa using congrArg re hk
  have hpos : 0 < (b j).re + B j * s.re := by nlinarith [hσ₀ j, hB j]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- **`HasMellin` for `H_{p, q}^{q, 0}` across `σ₀ < Re s`**. -/
theorem hasMellin_foxHReal_of_upperEmpty {p q : ℕ}
    (a : Fin p → ℂ) {A : Fin p → ℝ} (b : Fin q → ℂ) {B : Fin q → ℝ} {σ₀ c : ℝ} {s : ℂ}
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j) (hΩ : 0 < foxHConvergenceCoeff q 0 A B)
    (hσ₀ : ∀ j : Fin q, 0 ≤ (b j).re + B j * σ₀) (hc : σ₀ < c) (hs : σ₀ < s.re) :
    HasMellin (foxHReal q 0 a A b B c) s (foxHKernel q 0 a A b B s) :=
  hasMellin_foxHReal_of_num_strip
    (isFoxHNumOpenStrip_upperEmpty a b hA hB hΩ
      (by linarith [le_max_left c s.re] : σ₀ < max c s.re + 1) hσ₀)
    ⟨hc, by linarith [le_max_left c s.re]⟩
    hs (by linarith [le_max_right c s.re])

/-- **Mellin transform equality for `H_{p, q}^{q, 0}` across `σ₀ < Re s`**. -/
theorem mellin_foxHReal_of_upperEmpty {p q : ℕ}
    (a : Fin p → ℂ) {A : Fin p → ℝ} (b : Fin q → ℂ) {B : Fin q → ℝ} {σ₀ c : ℝ} {s : ℂ}
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j) (hΩ : 0 < foxHConvergenceCoeff q 0 A B)
    (hσ₀ : ∀ j : Fin q, 0 ≤ (b j).re + B j * σ₀) (hc : σ₀ < c) (hs : σ₀ < s.re) :
    mellin (foxHReal q 0 a A b B c) s = foxHKernel q 0 a A b B s :=
  (hasMellin_foxHReal_of_upperEmpty a b hA hB hΩ hσ₀ hc hs).2

/-- **Continuity on `(0, ∞)`** of `foxHReal q 0 a A b B c` for `c > σ₀`. -/
theorem continuousOn_foxHReal_of_upperEmpty {p q : ℕ}
    (a : Fin p → ℂ) {A : Fin p → ℝ} (b : Fin q → ℂ) {B : Fin q → ℝ} {σ₀ c : ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j) (hΩ : 0 < foxHConvergenceCoeff q 0 A B)
    (hσ₀ : ∀ j : Fin q, 0 ≤ (b j).re + B j * σ₀) (hc : σ₀ < c) :
    ContinuousOn (foxHReal q 0 a A b B c) (Ioi 0) :=
  continuousOn_foxHReal_of_num
    (isFoxHNumOpenStrip_upperEmpty a b hA hB hΩ (lt_add_one c |>.trans_le' hc.le) hσ₀)
    ⟨hc, lt_add_one c⟩

/-- **Contour-abscissa invariance for `H_{p, q}^{q, 0}`** on `c₁, c₂ > σ₀` and `0 < x`. -/
theorem foxHReal_eq_of_upperEmpty {p q : ℕ}
    (a : Fin p → ℂ) {A : Fin p → ℝ} (b : Fin q → ℂ) {B : Fin q → ℝ} {σ₀ c₁ c₂ x : ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ j, 0 < B j) (hΩ : 0 < foxHConvergenceCoeff q 0 A B)
    (hσ₀ : ∀ j : Fin q, 0 ≤ (b j).re + B j * σ₀)
    (hc₁ : σ₀ < c₁) (hc₂ : σ₀ < c₂) (hx : 0 < x) :
    foxHReal q 0 a A b B c₁ x = foxHReal q 0 a A b B c₂ x :=
  foxHReal_eq_of_num_strip
    (isFoxHNumOpenStrip_upperEmpty a b hA hB hΩ
      (by linarith [le_max_left c₁ c₂] : σ₀ < max c₁ c₂ + 1) hσ₀)
    ⟨hc₁, by linarith [le_max_left c₁ c₂]⟩ ⟨hc₂, by linarith [le_max_right c₁ c₂]⟩ hx

/-- Exact kernel identity between `Complex.meijerGKernel` and `Hypergeometric.foxHKernel`
with unit slope parameters `fun _ ↦ 1`. -/
theorem meijerGKernel_eq_foxHKernel (m n : ℕ) {p q : ℕ}
    (a : Fin p → ℂ) (b : Fin q → ℂ) (s : ℂ) :
    meijerGKernel m n a b s = foxHKernel m n a (fun _ ↦ 1) b (fun _ ↦ 1) s := by
  rw [meijerGKernel_def, foxHKernel_def]
  simp only [ofReal_one, one_mul, Finset.prod_ite, not_lt, Finset.prod_inv_distrib]
  rw [div_eq_mul_inv, mul_inv, mul_mul_mul_comm]

/-- Identification of `(Real.meijerG m n a b z : ℂ)` with `Hypergeometric.foxHReal` at any contour
abscissa `c` lying in the same `IsFoxHNumOpenStrip` as `Real.meijerGAbscissa m n a b`. -/
theorem ofReal_meijerG_eq_foxHReal {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {σ_lo σ_hi c z : ℝ}
    (hsep : Real.MeijerGSeparated m n a b)
    (hstrip : IsFoxHNumOpenStrip m n (fun i ↦ (a i : ℂ)) (fun _ ↦ 1)
      (fun j ↦ (b j : ℂ)) (fun _ ↦ 1) σ_lo σ_hi)
    (hσ : Real.meijerGAbscissa m n a b ∈ Ioo σ_lo σ_hi)
    (hc : c ∈ Ioo σ_lo σ_hi) (hz : 0 < z) :
    (Real.meijerG m n a b z : ℂ) =
      foxHReal m n (fun i ↦ (a i : ℂ)) (fun _ ↦ 1) (fun j ↦ (b j : ℂ)) (fun _ ↦ 1) c z := by
  rw [Real.ofReal_meijerG_eq_mellinInv hz hsep,
    show meijerGKernel m n (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) =
      foxHKernel m n (fun i ↦ (a i : ℂ)) (fun _ ↦ 1) (fun j ↦ (b j : ℂ)) (fun _ ↦ 1) from
      funext (meijerGKernel_eq_foxHKernel m n _ _),
    ← foxHReal_eq_mellinInv]
  exact foxHReal_eq_of_num_strip hstrip hσ hc hz

/-! ### 5. Sign-Change Witness for $H_{1, 2}^{2, 0}$ -/

/-- **Quadratic-moment sign-change witness for $H_{1, 2}^{2, 0}$**: for every `c > 0`,
`foxHReal 2 0 ![(-3 / 4 : ℂ)] ![1] ![0, 1] ![1, 1] c` takes strictly negative real values on
`(0, ∞)` because `∫_0^∞ (r - 4)^2 Re(h(r)) dr = -48 / (5 Γ(1/4)) < 0`. -/
theorem exists_pos_foxHReal_re_neg_upperEmpty_witness {c : ℝ} (hc : 0 < c) :
    ∃ x > 0,
      (foxHReal 2 0 ![(-3 / 4 : ℂ)] ![(1 : ℝ)] ![(0 : ℂ), 1] ![(1 : ℝ), 1] c x).re < 0 := by
  let a : Fin 1 → ℂ := ![(-3 / 4 : ℂ)]
  let A : Fin 1 → ℝ := ![1]
  let b : Fin 2 → ℂ := ![(0 : ℂ), 1]
  let B : Fin 2 → ℝ := ![1, 1]
  let h : ℝ → ℂ := foxHReal 2 0 a A b B c
  have hA : ∀ i, 0 < A i := fun i ↦ by fin_cases i; norm_num [A]
  have hB : ∀ j, 0 < B j := fun j ↦ by fin_cases j <;> norm_num [B]
  have hΩ : 0 < foxHConvergenceCoeff 2 0 A B := by
    simp [foxHConvergenceCoeff_def, Finset.sum_filter, A, B]
  have hσ₀ : ∀ j : Fin 2, 0 ≤ (b j).re + B j * 0 := fun j ↦ by
    fin_cases j <;> norm_num [b, B]
  have hM (k : ℕ) : HasMellin h ((k : ℂ) + 1)
      ((Gamma ((k : ℂ) + 1) * Gamma ((k : ℂ) + 2)) / Gamma (1 / 4 + (k : ℂ))) := by
    have hm := hasMellin_foxHReal_of_upperEmpty a b hA hB hΩ hσ₀ hc
      (s := (k : ℂ) + 1) (by simp only [add_re, natCast_re, one_re]; positivity)
    have hker : foxHKernel 2 0 a A b B ((k : ℂ) + 1) =
        (Gamma ((k : ℂ) + 1) * Gamma ((k : ℂ) + 2)) / Gamma (1 / 4 + (k : ℂ)) := by
      rw [foxHKernel_def]
      simp only [Finset.prod_filter, Fin.prod_univ_two, Fin.prod_univ_one, a, A, b, B]
      simp [show (1 : ℂ) + ((k : ℂ) + 1) = (k : ℂ) + 2 by ring,
        show (-3 / 4 : ℂ) + ((k : ℂ) + 1) = 1 / 4 + (k : ℂ) by ring]
    rwa [← hker]
  have h0 := hM 0; have h1 := hM 1; have h2 := hM 2
  have hG14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG54 : Real.Gamma (1 / 4 + 1) = (1 / 4) * Real.Gamma (1 / 4) :=
    Real.Gamma_add_one (by norm_num)
  have hG94 : Real.Gamma (1 / 4 + 2) = (5 / 16) * Real.Gamma (1 / 4) := by
    rw [show (1 / 4 + 2 : ℝ) = (1 / 4 + 1) + 1 by ring, Real.Gamma_add_one (by norm_num), hG54]
    ring
  have hval0 : (mellin h (((0 : ℕ) : ℂ) + 1)).re = 1 / Real.Gamma (1 / 4) := by
    rw [h0.2, show ((0 : ℕ) : ℂ) + 1 = ((1 : ℝ) : ℂ) by norm_num,
      show ((0 : ℕ) : ℂ) + 2 = ((2 : ℝ) : ℂ) by norm_num,
      show (1 / 4 : ℂ) + ((0 : ℕ) : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      Gamma_ofReal, Gamma_ofReal, Gamma_ofReal, ← ofReal_mul, ← ofReal_div, ofReal_re,
      Real.Gamma_one, Real.Gamma_two, one_mul]
  have hval1 : (mellin h (((1 : ℕ) : ℂ) + 1)).re = 8 / Real.Gamma (1 / 4) := by
    rw [h1.2, show ((1 : ℕ) : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num,
      show ((1 : ℕ) : ℂ) + 2 = ((3 : ℝ) : ℂ) by norm_num,
      show (1 / 4 : ℂ) + ((1 : ℕ) : ℂ) = ((1 / 4 + 1 : ℝ) : ℂ) by norm_num,
      Gamma_ofReal, Gamma_ofReal, Gamma_ofReal, ← ofReal_mul, ← ofReal_div, ofReal_re,
      Real.Gamma_two, show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      hG54]
    norm_num; field_simp [hG14.ne']; ring
  have hval2 : (mellin h (((2 : ℕ) : ℂ) + 1)).re = 192 / (5 * Real.Gamma (1 / 4)) := by
    rw [h2.2, show ((2 : ℕ) : ℂ) + 1 = ((3 : ℝ) : ℂ) by norm_num,
      show ((2 : ℕ) : ℂ) + 2 = ((4 : ℝ) : ℂ) by norm_num,
      show (1 / 4 : ℂ) + ((2 : ℕ) : ℂ) = ((1 / 4 + 2 : ℝ) : ℂ) by norm_num,
      Gamma_ofReal, Gamma_ofReal, Gamma_ofReal, ← ofReal_mul, ← ofReal_div, ofReal_re, hG94,
      show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num; field_simp [hG14.ne']; ring
  by_contra h_all_nn; push Not at h_all_nn
  set f0 : ℝ → ℂ := fun r ↦ (r : ℂ) ^ ((((0 : ℕ) : ℂ) + 1) - 1) • h r
  set f1 : ℝ → ℂ := fun r ↦ (r : ℂ) ^ ((((1 : ℕ) : ℂ) + 1) - 1) • h r
  set f2 : ℝ → ℂ := fun r ↦ (r : ℂ) ^ ((((2 : ℕ) : ℂ) + 1) - 1) • h r
  set Q : ℝ → ℂ := fun r ↦ f2 r - (8 : ℂ) * f1 r + (16 : ℂ) * f0 r
  have hQ_int : Integrable Q (volume.restrict (Ioi 0)) :=
    (h2.1.sub (h1.1.const_mul (8 : ℂ))).add (h0.1.const_mul (16 : ℂ))
  have hQ_re_eq : ∀ r ∈ Ioi (0 : ℝ), (Q r).re = (r - 4) ^ 2 * (h r).re := fun r _ ↦ by
    have hp2 : (r : ℂ) ^ ((((2 : ℕ) : ℂ) + 1) - 1) = ((r ^ 2 : ℝ) : ℂ) := by
      rw [show (((2 : ℕ) : ℂ) + 1) - 1 = (2 : ℕ) by norm_num, cpow_natCast]; push_cast; rfl
    dsimp only [Q, f0, f1, f2]
    rw [show (r : ℂ) ^ ((((0 : ℕ) : ℂ) + 1) - 1) = 1 by norm_num,
      show (r : ℂ) ^ ((((1 : ℕ) : ℂ) + 1) - 1) = (r : ℂ) by norm_num, hp2, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    simp only [one_mul, add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      re_ofNat, im_ofNat]; ring
  have hQ_re_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), (Q r).re := by
    rw [setIntegral_congr_fun measurableSet_Ioi hQ_re_eq]
    exact setIntegral_nonneg measurableSet_Ioi fun r hr ↦ mul_nonneg (sq_nonneg _) (h_all_nn r hr)
  have hQ_val : ∫ r in Ioi (0 : ℝ), Q r =
      mellin h (((2 : ℕ) : ℂ) + 1) - (8 : ℂ) * mellin h (((1 : ℕ) : ℂ) + 1) +
        (16 : ℂ) * mellin h (((0 : ℕ) : ℂ) + 1) := by
    have h12 := integral_sub h2.1 (h1.1.const_mul (8 : ℂ))
    have h123 := integral_add (h2.1.sub (h1.1.const_mul (8 : ℂ))) (h0.1.const_mul (16 : ℂ))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123
    change ∫ r in Ioi (0 : ℝ), (f2 r - (8 : ℂ) * f1 r) + (16 : ℂ) * f0 r = _
    rw [h123, h12, integral_const_mul, integral_const_mul]; rfl
  have hcomm := Complex.reCLM.integral_comp_comm hQ_int
  change (∫ r in Ioi (0 : ℝ), (Q r).re) = (∫ r in Ioi (0 : ℝ), Q r).re at hcomm
  rw [hcomm, hQ_val] at hQ_re_nn
  simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
    hval2, hval1, hval0] at hQ_re_nn
  have hneg : 192 / (5 * Real.Gamma (1 / 4)) - 8 * (8 / Real.Gamma (1 / 4)) +
      16 * (1 / Real.Gamma (1 / 4)) < 0 := by
    rw [show 192 / (5 * Real.Gamma (1 / 4)) - 8 * (8 / Real.Gamma (1 / 4)) +
      16 * (1 / Real.Gamma (1 / 4)) = -48 / (5 * Real.Gamma (1 / 4)) by
      field_simp [hG14.ne']; ring]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

end Hypergeometric

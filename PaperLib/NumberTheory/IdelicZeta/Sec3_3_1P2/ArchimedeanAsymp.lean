module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.VerticalStirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Vertical Asymptotics of Gamma Ratios and Archimedean Local Tate `ρ`-Factors

Higher-derivative vertical asymptotics for `gammaRatio c α s = Γ(c s + α) / Γ(c (1 - s) + α)`
(`namespace Complex`) and their application to real and complex archimedean local Tate `ρ`-factors
(`namespace NumberField.IdelicZeta`).

## Main declarations

* `Complex.gammaRatio`, `Complex.exists_iteratedDeriv_gammaRatio_vertical_bound`,
  `Complex.exists_norm_gammaRatio_vertical_lower_bound`,
  `Complex.exists_iteratedDeriv_finset_prod_vertical_bound`: higher-derivative vertical asymptotics
  and lower bounds for Gamma ratios and finite products of analytic functions.
* `NumberField.IdelicZeta.localRhoReal`, `NumberField.IdelicZeta.localRhoComplex`: real and complex
  archimedean local Tate `ρ`-factors on `ℝˣ →ₜ* ℂˣ` and `ℂˣ →ₜ* ℂˣ`.
* `NumberField.IdelicZeta.localRhoReal_mul_dual`, `NumberField.IdelicZeta.star_localRhoReal`,
  `NumberField.IdelicZeta.norm_localRhoReal_half_add_mul_I`,
  `NumberField.IdelicZeta.exists_iteratedDeriv_localRhoReal_twist_bound`: duality, conjugation,
  critical-line unitarity, and vertical derivative bounds at real places.
* `NumberField.IdelicZeta.localRhoComplex_mul_dual`, `NumberField.IdelicZeta.star_localRhoComplex`,
  `NumberField.IdelicZeta.norm_localRhoComplex_half_add_mul_I`,
  `NumberField.IdelicZeta.exists_iteratedDeriv_localRhoComplex_twist_bound`: duality, conjugation,
  critical-line unitarity, and vertical derivative bounds at complex places.
-/

public section

open Filter Set Topology
open scoped Real ComplexConjugate

namespace Complex

/-! ### Part 1: Unified Gamma-Ratio Higher-Derivative Vertical Asymptotics -/

/-- The Gamma ratio `Γ(c s + α) / Γ(c (1 - s) + α)` appearing in archimedean Tate `ρ`-factors. -/
noncomputable def gammaRatio (c α : ℝ) (s : ℂ) : ℂ := Gamma (c * s + α) / Gamma (c * (1 - s) + α)

/-- Unfolding lemma for `Complex.gammaRatio`. -/
@[simp] theorem gammaRatio_apply (c α : ℝ) (s : ℂ) :
    gammaRatio c α s = Gamma (c * s + α) / Gamma (c * (1 - s) + α) := by rfl

/-- For `c > 0` and `α ≥ 0`, `gammaRatio c α` is complex analytic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_gammaRatio {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α) :
    AnalyticOnNhd ℂ (gammaRatio c α) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hnum : AnalyticOnNhd ℂ (fun s : ℂ ↦ Gamma ((c : ℂ) * s + α)) {s : ℂ | 0 < s.re} :=
    DifferentiableOn.analyticOnNhd (fun s hs ↦ ((differentiableAt_Gamma _ fun m hm ↦ by
      have h := congrArg Complex.re hm; simp at h; nlinarith [hs.out, Nat.cast_nonneg (α := ℝ) m]
      ).comp s ((differentiableAt_id.const_mul (c : ℂ)).add_const (α : ℂ))).differentiableWithinAt)
      hopen
  rw [show gammaRatio c α = fun s ↦ Gamma ((c : ℂ) * s + α) * (Gamma ((c : ℂ) * (1 - s) + α))⁻¹
    from funext fun s ↦ by simp [gammaRatio, div_eq_mul_inv]]
  exact hnum.mul (((by simpa only [one_div] using differentiable_one_div_Gamma :
    Differentiable ℂ fun z : ℂ ↦ (Gamma z)⁻¹).comp (by fun_prop)).differentiableOn.analyticOnNhd
      hopen)

private lemma mem_symmIcc {R τ : ℝ} (h2 : 2 ≤ |τ|) (hR : |τ| ≤ R) :
    τ ∈ Icc (-R) (-2) ∪ Icc 2 R := (le_total 0 τ).elim
  (fun h ↦ Or.inr ⟨by rwa [abs_of_nonneg h] at h2, by rwa [abs_of_nonneg h] at hR⟩)
  (fun h ↦ Or.inl ⟨by linarith [abs_of_nonpos h], by linarith [abs_of_nonpos h]⟩)

private lemma ne_zero_of_mem_symmIcc {R τ : ℝ} (hτ : τ ∈ Icc (-R) (-2) ∪ Icc 2 R) : τ ≠ 0 := by
  rcases hτ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma add_mul_I_add_nat_ne_zero (a : ℝ) {b : ℝ} (hb : b ≠ 0) (k : ℕ) :
    (a : ℂ) + (b : ℂ) * I + k ≠ 0 := fun h ↦ hb (by simpa using congrArg Complex.im h)

private lemma im_add_mul_I_ne_zero {σ τ : ℝ} (hτ : 2 ≤ |τ|) : ((σ : ℂ) + (τ : ℂ) * I).im ≠ 0 := by
  simpa using abs_pos.mp (by linarith : 0 < |τ|)

private lemma continuousOn_polygamma_scaled (m : ℕ) (a : ℝ) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ polygamma m ((a : ℂ) + ((c * τ : ℝ) : ℂ) * I))
      (Icc (-R) (-2) ∪ Icc 2 R) := fun τ hτ ↦
  ((analyticAt_polygamma m (add_mul_I_add_nat_ne_zero a
    (mul_ne_zero hc.ne' (ne_zero_of_mem_symmIcc hτ)))).continuousAt.comp
    (f := fun t : ℝ ↦ (a : ℂ) + ((c * t : ℝ) : ℂ) * I)
    (by fun_prop : Continuous _).continuousAt).continuousWithinAt

private lemma analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {V : Set ℂ}
    (hf : AnalyticOnNhd ℂ f V) (m : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv m f) V := by
  induction m with | zero => simpa using hf | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma bound_of_symmIcc_and_tail {f w : ℝ → ℝ} {R C : ℝ} (hC : 0 < C)
    (hcont : ContinuousOn f (Icc (-R) (-2) ∪ Icc 2 R)) (hw_pos : ∀ τ, 2 ≤ |τ| → 0 < w τ)
    (hw_lo : ∃ δ > 0, ∀ τ, 2 ≤ |τ| → |τ| ≤ R → δ ≤ w τ) (htail : ∀ τ, R ≤ |τ| → f τ ≤ C * w τ) :
    ∃ C' > 0, ∀ τ : ℝ, 2 ≤ |τ| → f τ ≤ C' * w τ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.union isCompact_Icc).exists_bound_of_continuousOn hcont
  obtain ⟨δ, hδ, hlo⟩ := hw_lo
  refine ⟨max C (max M 0 / δ + 1), lt_max_of_lt_left hC, fun τ hτ2 ↦ ?_⟩
  have hw := hw_pos τ hτ2; rcases le_total |τ| R with hleR | hgeR
  · have h1 := (le_abs_self (f τ)).trans ((hM τ (mem_symmIcc hτ2 hleR)).trans (le_max_left _ 0))
    have hm := (mul_le_mul_of_nonneg_left (hlo τ hτ2 hleR) (div_nonneg (le_max_right M 0) hδ.le)
      ).trans_eq' (div_mul_cancel₀ (max M 0) hδ.ne')
    exact h1.trans ((by nlinarith : max M 0 ≤ (max M 0 / δ + 1) * w τ).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le))
  · exact (htail τ hgeR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le)

private lemma bound_log_of_symmIcc_and_tail {f : ℝ → ℝ} {R C : ℝ} (hC : 0 < C)
    (hcont : ContinuousOn f (Icc (-R) (-2) ∪ Icc 2 R))
    (htail : ∀ τ, R ≤ |τ| → f τ ≤ C * Real.log |τ|) :
    ∃ C' > 0, ∀ τ : ℝ, 2 ≤ |τ| → f τ ≤ C' * Real.log |τ| :=
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  bound_of_symmIcc_and_tail hC hcont (fun _ h ↦ hl.trans_le (Real.log_le_log two_pos h))
    ⟨Real.log 2, hl, fun _ h _ ↦ Real.log_le_log two_pos h⟩ htail

private lemma log_pow_le_const_mul_log_pow {τ : ℝ} (hτ : 2 ≤ |τ|) {j k : ℕ} (hjk : j ≤ k) :
    (Real.log |τ|) ^ j ≤ (1 / Real.log 2) ^ (k - j) * (Real.log |τ|) ^ k :=
  ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
    (one_le_pow₀ ((one_le_div (Real.log_pos one_lt_two)).mpr (Real.log_le_log two_pos hτ)))
    (pow_nonneg (Real.log_nonneg (by linarith)) j))).trans_eq (by
      rw [div_pow, one_div, inv_pow, mul_div_assoc', ← pow_add, Nat.add_sub_of_le hjk,
        div_eq_inv_mul])

private lemma rpow_add_shift_bounds {e t₀ τ : ℝ} (hτ : max 2 (2 * |t₀| + 4) ≤ |τ|) :
    2 ≤ |τ + t₀| ∧ |τ + t₀| ≤ 2 * |τ| ∧
      min ((1 / 2 : ℝ) ^ e) ((2 : ℝ) ^ e) * |τ| ^ e ≤ |τ + t₀| ^ e ∧
      |τ + t₀| ^ e ≤ max ((2 : ℝ) ^ e) ((1 / 2 : ℝ) ^ e) * |τ| ^ e := by
  have hτ2 : 2 ≤ |τ| := (le_max_left _ _).trans hτ
  have ht0 : 2 * |t₀| + 4 ≤ |τ| := (le_max_right _ _).trans hτ
  have hlo : |τ| / 2 ≤ |τ + t₀| := by linarith [abs_sub_abs_le_abs_add τ t₀]
  have hhi : |τ + t₀| ≤ 2 * |τ| := (abs_add_le τ t₀).trans (by linarith [abs_nonneg t₀])
  have hnn := Real.rpow_nonneg (abs_nonneg τ) e
  have hh : (1 / 2 : ℝ) ^ e * |τ| ^ e = (|τ| / 2) ^ e := by
    rw [← Real.mul_rpow (by positivity) (abs_nonneg τ), one_div, inv_mul_eq_div]
  have ht : (2 : ℝ) ^ e * |τ| ^ e = (2 * |τ|) ^ e := (Real.mul_rpow two_pos.le (abs_nonneg _)).symm
  refine ⟨by linarith [abs_nonneg t₀], hhi, ?_, ?_⟩ <;> rcases le_total 0 e with he | he
  · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) hnn).trans_eq hh).trans
      (Real.rpow_le_rpow (by linarith) hlo he)
  · exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) hnn).trans_eq ht).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith) hhi he)
  · exact ((Real.rpow_le_rpow (abs_nonneg _) hhi he).trans_eq ht.symm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  · exact ((Real.rpow_le_rpow_of_nonpos (by linarith) hlo he).trans_eq hh.symm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)

private lemma exists_iteratedDeriv_mul_vertical_bound {f g : ℂ → ℂ} {e₁ e₂ σ : ℝ} {d k : ℕ}
    (hfc : ∀ τ : ℝ, 2 ≤ |τ| → ContDiffAt ℂ k f (σ + τ * I))
    (hgc : ∀ τ : ℝ, 2 ≤ |τ| → ContDiffAt ℂ k g (σ + τ * I))
    (hfb : ∀ j ≤ k, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j f (σ + τ * I)‖ ≤ C * |τ| ^ e₁ * (Real.log |τ|) ^ j)
    (hgb : ∀ j ≤ k, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j g (σ + τ * I)‖ ≤ C * |τ| ^ e₂ * (Real.log |τ|) ^ (j + d)) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| → ‖iteratedDeriv k (fun s ↦ f s * g s) (σ + τ * I)‖ ≤
      C * |τ| ^ (e₁ + e₂) * (Real.log |τ|) ^ (k + d) := by
  choose Cf hCf_pos hCf using fun j : Fin (k + 1) ↦ hfb j.val (Nat.le_of_lt_succ j.isLt)
  choose Cg hCg_pos hCg using fun j : Fin (k + 1) ↦ hgb (k - j.val) (Nat.sub_le k j.val)
  set Csum : ℝ := ∑ j : Fin (k + 1), (k.choose j.val : ℝ) * Cf j * Cg j
  have hCsum : 0 ≤ Csum := Finset.sum_nonneg fun j _ ↦ by
    have := (hCf_pos j).le; have := (hCg_pos j).le; positivity
  refine ⟨Csum + 1, by linarith, fun τ hτ2 ↦ ?_⟩
  rw [iteratedDeriv_fun_mul (hfc τ hτ2) (hgc τ hτ2)]
  refine ((norm_sum_le _ _).trans ?_).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : Csum ≤ Csum + 1) (Real.rpow_nonneg (abs_nonneg τ) _))
    (pow_nonneg (Real.log_nonneg (by linarith)) _))
  rw [← Fin.sum_univ_eq_sum_range _ (k + 1), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [norm_mul, norm_mul, Complex.norm_natCast]
  have h1 := hCf j τ hτ2; have h2 := hCg j τ hτ2; have := (hCf_pos j).le; have := (hCg_pos j).le
  have := Real.rpow_nonneg (abs_nonneg τ) e₁; have := Real.rpow_nonneg (abs_nonneg τ) e₂
  have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ |τ|)
  exact (by gcongr : _ ≤ (k.choose j.val : ℝ) * (Cf j * |τ| ^ e₁ * (Real.log |τ|) ^ j.val) *
    (Cg j * |τ| ^ e₂ * (Real.log |τ|) ^ (k - j.val + d))).trans_eq (by
      rw [Real.rpow_add (by linarith), show k + d = j.val + (k - j.val + d) by omega, pow_add]
      ring)

private lemma abs_arg_add_mul_I_le {a b : ℝ} (hb : b ≠ 0) (hab : |a| ≤ |b|) :
    |((a : ℂ) + (b : ℂ) * I).arg| ≤ π - π / 4 := by
  have hpos {t : ℝ} (ht : 0 < t) (hat : |a| ≤ t) : |((a : ℂ) + (t : ℂ) * I).arg| ≤ π - π / 4 := by
    rw [arg_add_mul_I_of_pos ht]
    have ⟨hlo, hhi⟩ := abs_le.mp (show |a / t| ≤ 1 by rwa [abs_div, abs_of_pos ht, div_le_one ht])
    have ⟨h1, h2⟩ := abs_le.mp (show |Real.arctan (a / t)| ≤ π / 4 from abs_le.mpr
      ⟨by rw [← Real.arctan_one, ← Real.arctan_neg]; exact Real.arctan_mono hlo,
       by rw [← Real.arctan_one]; exact Real.arctan_mono hhi⟩)
    exact abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have hbd := hpos (neg_pos.mpr hlt) (by rwa [abs_of_neg hlt] at hab)
    rw [show (a : ℂ) + (b : ℂ) * I = conj ((a : ℂ) + ((-b : ℝ) : ℂ) * I) by
      apply Complex.ext <;> simp, Complex.arg_conj]
    split_ifs with hpi
    · rw [hpi, abs_of_pos Real.pi_pos] at hbd; linarith [Real.pi_pos]
    · rwa [abs_neg]
  · exact hpos hgt (by rwa [abs_of_pos hgt] at hab)

/-- Logarithmic vertical-line growth bound for `Complex.digamma`. -/
theorem exists_norm_digamma_vertical_le (a : ℝ) :
    ∃ C > 0, ∀ b : ℝ, 2 ≤ |b| → ‖digamma (a + b * I)‖ ≤ C * Real.log |b| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcos : 0 < 1 - Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]; nlinarith [Real.sq_sqrt zero_le_two]
  set R : ℝ := max 2 |a|; set K : ℝ := π + 1 / 4 + 2 / ((1 - Real.cos (π / 4)) ^ 3 * 4)
  refine bound_log_of_symmIcc_and_tail (R := R) (C := 2 + K / Real.log 2) (by positivity)
    (by simpa [polygamma_zero] using (continuousOn_polygamma_scaled 0 a one_pos R).norm)
    fun b hgeR ↦ ?_
  set s : ℂ := (a : ℂ) + (b : ℂ) * I; have hb2 : 2 ≤ |b| := (le_max_left 2 |a|).trans hgeR
  have hab : |a| ≤ |b| := (le_max_right 2 |a|).trans hgeR
  have hsec := norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le (by positivity : 0 < π / 4)
    (by linarith [Real.pi_pos]) (abs_arg_add_mul_I_le (abs_pos.mp (by linarith)) hab)
  have hns : 2 ≤ ‖s‖ := hb2.trans (by simpa [s] using Complex.abs_im_le_norm s)
  have hns_le : ‖s‖ ≤ 2 * |b| := by
    rw [Complex.norm_add_mul_I]; exact (Real.sqrt_le_sqrt (show a ^ 2 + b ^ 2 ≤ (2 * |b|) ^ 2 by
      have := sq_le_sq' (by linarith [abs_nonneg a]) hab
      rw [sq_abs, sq_abs] at this; rw [mul_pow, sq_abs]; nlinarith [sq_nonneg b])).trans_eq
      (Real.sqrt_sq (by positivity))
  have hlog_s : ‖Complex.log s‖ ≤ 2 * Real.log |b| + π := by
    have h1 : ‖Complex.log s‖ ≤ Real.log ‖s‖ + |s.arg| := (norm_add_le _ _).trans <| by
      simp [Complex.norm_real, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ ‖s‖))]
    have := (Real.log_le_log (by linarith) hns_le).trans_eq (Real.log_mul two_ne_zero (by linarith))
    linarith [Complex.abs_arg_le_pi s, Real.log_le_log two_pos hb2]
  have hinv_s : ‖(2 * s)⁻¹‖ ≤ 1 / 4 := by
    rw [norm_inv, norm_mul, Complex.norm_two, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have herr_s : 2 / ((1 - Real.cos (π / 4)) ^ 3 * ‖s‖ ^ 2) ≤ 2 / ((1 - Real.cos (π / 4)) ^ 3 * 4) :=
    div_le_div_of_nonneg_left zero_le_two (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith : (4 : ℝ) ≤ ‖s‖ ^ 2) (by positivity))
  have h1 := (norm_add_le (Complex.log s - (2 * s)⁻¹)
    (digamma s - Complex.log s + (2 * s)⁻¹)).trans (add_le_add_left (norm_sub_le _ _) _)
  rw [show Complex.log s - (2 * s)⁻¹ + (digamma s - Complex.log s + (2 * s)⁻¹) = digamma s
    by ring] at h1
  have hK := (mul_le_mul_of_nonneg_left (Real.log_le_log two_pos hb2)
    (div_nonneg (by positivity : 0 ≤ K) hlog2.le)).trans_eq' (div_mul_cancel₀ K hlog2.ne')
  dsimp only [K] at *; linarith

/-- Uniform vertical-line boundedness for higher polygamma functions `ψ^{(m)}` (`m ≥ 1`). -/
theorem exists_norm_polygamma_vertical_le (m : ℕ) (hm : 1 ≤ m) (a : ℝ) :
    ∃ C > 0, ∀ b : ℝ, 1 ≤ |b| → ‖polygamma m (a + b * I)‖ ≤ C := by
  set N : ℕ := ⌈|a|⌉₊ + 1
  have hps : Summable fun j : ℕ ↦ (m.factorial : ℝ) / ((j : ℝ) + 1) ^ (m + 1) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < m + 1)))
      |>.mul_left (m.factorial : ℝ)).congr fun j ↦ by push_cast; ring
  set S : ℝ := ∑' j : ℕ, (m.factorial : ℝ) / ((j : ℝ) + 1) ^ (m + 1)
  have : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨(N : ℝ) * (m.factorial : ℝ) + S + 1, by positivity, fun b hb ↦ ?_⟩
  set z : ℂ := (a : ℂ) + (b : ℂ) * I
  have hterm (k : ℕ) : ‖((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ)) / (z + k) ^ (m + 1)‖ =
      (m.factorial : ℝ) / ‖z + k‖ ^ (m + 1) := by simp
  have hns := (summable_norm_polygamma_series hm z).congr hterm
  have hhead : ∑ k ∈ Finset.range N, (m.factorial : ℝ) / ‖z + k‖ ^ (m + 1) ≤
      (N : ℝ) * (m.factorial : ℝ) := (Finset.sum_le_sum fun k _ ↦ div_le_self (Nat.cast_nonneg _)
    (one_le_pow₀ (hb.trans (by simpa [z] using Complex.abs_im_le_norm (z + k))))).trans_eq (by simp)
  have htail : ∑' j : ℕ, (m.factorial : ℝ) / ‖z + ((j + N : ℕ) : ℂ)‖ ^ (m + 1) ≤ S :=
    Summable.tsum_le_tsum (fun j ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) ((show (j : ℝ) + 1 ≤ (z + ((j + N : ℕ) : ℂ)).re by
        simp [z, N]; linarith [neg_abs_le a, Nat.le_ceil |a|]).trans
          ((le_abs_self _).trans (Complex.abs_re_le_norm _))) _))
      ((summable_nat_add_iff N).mpr hns) hps
  rw [← (hasSum_polygamma hm (add_mul_I_add_nat_ne_zero a (abs_pos.mp (by linarith)))).tsum_eq]
  exact (((norm_tsum_le_tsum_norm (summable_norm_polygamma_series hm z)).trans_eq
    (tsum_congr hterm)).trans_eq (hns.sum_add_tsum_nat_add N).symm).trans (by linarith)

private lemma iteratedDeriv_comp_affine {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f V) (a b : ℂ) (m : ℕ) : ∀ z : ℂ, a * z + b ∈ V →
      iteratedDeriv m (fun s ↦ f (a * s + b)) z = a ^ m * iteratedDeriv m f (a * z + b) := by
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro z hz
    have hev : iteratedDeriv m (fun s ↦ f (a * s + b)) =ᶠ[𝓝 z]
        fun s ↦ a ^ m * iteratedDeriv m f (a * s + b) := Filter.eventually_of_mem
      ((hV.preimage (by fun_prop : Continuous fun s : ℂ ↦ a * s + b)).mem_nhds hz) ih
    have hd_f : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f (a * z + b)) (a * z + b) :=
      by rw [iteratedDeriv_succ]
         exact (analyticOnNhd_iteratedDeriv hf m (a * z + b) hz).differentiableAt.hasDerivAt
    have hd_aff : HasDerivAt (fun s : ℂ ↦ a * s + b) a z := by
      simpa using ((hasDerivAt_id z).const_mul a).add_const b
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (((hd_f.comp z hd_aff).const_mul (a ^ m)).deriv).trans (by ring)

private lemma exists_norm_gammaRatio_vertical_bounds (c α σ : ℝ) (hc : 0 < c) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ τ : ℝ, 2 ≤ |τ| →
      c₁ * |τ| ^ (2 * c * (σ - 1 / 2)) ≤ ‖gammaRatio c α (σ + τ * I)‖ ∧
      ‖gammaRatio c α (σ + τ * I)‖ ≤ c₂ * |τ| ^ (2 * c * (σ - 1 / 2)) := by
  set a₁ : ℝ := c * σ + α; set a₂ : ℝ := c * (1 - σ) + α; set e : ℝ := 2 * c * (σ - 1 / 2)
  obtain ⟨l₀, u₀, hl₀, hu₀, hbd⟩ := exists_vertical_Gamma_div_sub_bounds a₁ a₂
  rw [show a₁ - a₂ = e by dsimp [a₁, a₂, e]; ring] at hbd
  set R : ℝ := max 2 (1 / c); let q : ℝ → ℝ := fun τ ↦ ‖gammaRatio c α (σ + τ * I)‖ / |τ| ^ e
  have hge (τ : ℝ) : gammaRatio c α (σ + τ * I) =
      Gamma ((a₁ : ℂ) + ((c * τ : ℝ) : ℂ) * I) / Gamma ((a₂ : ℂ) + (((-c) * τ : ℝ) : ℂ) * I) := by
    simp only [gammaRatio, a₁, a₂]; congr 2 <;> push_cast <;> ring
  have hgc (a d : ℝ) (hd : d ≠ 0) : ContinuousOn (fun τ : ℝ ↦
      Gamma ((a : ℂ) + ((d * τ : ℝ) : ℂ) * I)) (Icc (-R) (-2) ∪ Icc 2 R) := fun τ hτ ↦
    ((differentiableAt_Gamma _ fun m hm ↦ mul_ne_zero hd (ne_zero_of_mem_symmIcc hτ)
      (by simpa using congrArg Complex.im hm)).continuousAt.comp
      (f := fun t : ℝ ↦ (a : ℂ) + ((d * t : ℝ) : ℂ) * I) (by fun_prop : Continuous _).continuousAt
      ).continuousWithinAt
  have hqc : ContinuousOn q (Icc (-R) (-2) ∪ Icc 2 R) := (ContinuousOn.norm (by
    rw [funext hge]; exact (hgc a₁ c hc.ne').div (hgc a₂ (-c) (neg_ne_zero.mpr hc.ne')) fun τ hτ ↦
      Gamma_add_mul_I_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc.ne') (ne_zero_of_mem_symmIcc hτ)))
    ).div (continuous_abs.continuousOn.rpow_const fun _ hτ ↦
      Or.inl (abs_pos.mpr (ne_zero_of_mem_symmIcc hτ)).ne')
    fun _ hτ ↦ (Real.rpow_pos_of_pos (abs_pos.mpr (ne_zero_of_mem_symmIcc hτ)) _).ne'
  have hqp : ∀ τ ∈ Icc (-R) (-2) ∪ Icc 2 R, 0 < q τ := fun τ hτ ↦ by
    have hτ0 := ne_zero_of_mem_symmIcc hτ; dsimp only [q]; rw [hge]
    exact div_pos (norm_pos_iff.mpr (div_ne_zero (Gamma_add_mul_I_ne_zero (mul_ne_zero hc.ne' hτ0))
      (Gamma_add_mul_I_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc.ne') hτ0))))
      (Real.rpow_pos_of_pos (abs_pos.mpr hτ0) _)
  have hKne : (Icc (-R) (-2) ∪ Icc 2 R).Nonempty := ⟨2, Or.inr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨τ₁, h₁K, hmin⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMinOn hKne hqc
  obtain ⟨τ₂, h₂K, hmax⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMaxOn hKne hqc
  refine ⟨min (q τ₁) (l₀ * c ^ e), max (q τ₂) (u₀ * c ^ e),
    lt_min (hqp τ₁ h₁K) (by positivity), lt_max_of_lt_left (hqp τ₂ h₂K), fun τ hτ2 ↦ ?_⟩
  have hpow : 0 < |τ| ^ e := Real.rpow_pos_of_pos (by linarith) _
  rcases le_total |τ| R with hleR | hgeR
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hpow.le).trans
        ((le_div_iff₀ hpow).mp (hmin (mem_symmIcc hτ2 hleR))),
      ((div_le_iff₀ hpow).mp (hmax (mem_symmIcc hτ2 hleR))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le)⟩
  · have ⟨hlo, hhi⟩ := hbd (c * τ) (by
      rw [abs_mul, abs_of_pos hc]; exact (mul_le_mul_of_nonneg_left
        ((le_max_right 2 (1 / c)).trans hgeR) hc.le).trans_eq' (mul_one_div_cancel hc.ne'))
    rw [show Gamma ((a₁ : ℂ) + ((c * τ : ℝ) : ℂ) * I) / Gamma ((a₂ : ℂ) - ((c * τ : ℝ) : ℂ) * I) =
        gammaRatio c α (σ + τ * I) by rw [hge]; congr 2; push_cast; ring,
      abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (by linarith), ← mul_assoc] at hlo hhi
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hpow.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow.le)⟩

private lemma exists_norm_polygamma_scaled_log_le {c : ℝ} (hc : 0 < c) (m : ℕ) (a : ℝ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖polygamma m ((a : ℂ) + ((c * τ : ℝ) : ℂ) * I)‖ ≤ C * Real.log |τ| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsc {M τ : ℝ} (hge : max 2 (M / c) ≤ |τ|) : M ≤ |c * τ| := by
    rw [abs_mul, abs_of_pos hc]; exact (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans hge) hc.le).trans_eq' (mul_div_cancel₀ M hc.ne')
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_digamma_vertical_le a
    refine bound_log_of_symmIcc_and_tail (R := max 2 (2 / c))
      (C := C₀ * (|Real.log c| / Real.log 2 + 1)) (by positivity)
      (continuousOn_polygamma_scaled 0 a hc _).norm fun τ hgeR ↦ ?_
    have hlc : Real.log |c * τ| ≤ (|Real.log c| / Real.log 2 + 1) * Real.log |τ| := by
      have hτ2 : 2 ≤ |τ| := (le_max_left _ _).trans hgeR
      rw [abs_mul, abs_of_pos hc, Real.log_mul hc.ne' (by linarith)]
      have h := (mul_le_mul_of_nonneg_left (Real.log_le_log two_pos hτ2)
        (div_nonneg (abs_nonneg (Real.log c)) hlog2.le)).trans_eq'
          (div_mul_cancel₀ |Real.log c| hlog2.ne')
      linarith [le_abs_self (Real.log c)]
    rw [polygamma_zero, mul_assoc]
    exact (hbd (c * τ) (hsc hgeR)).trans (mul_le_mul_of_nonneg_left hlc hC₀.le)
  · obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_polygamma_vertical_le m hm a
    refine bound_log_of_symmIcc_and_tail (R := max 2 (1 / c)) (C := C₀ / Real.log 2) (by positivity)
      (continuousOn_polygamma_scaled m a hc _).norm fun τ hgeR ↦
      (hbd (c * τ) (hsc hgeR)).trans ((mul_le_mul_of_nonneg_left
        (Real.log_le_log two_pos ((le_max_left _ _).trans hgeR)) (div_nonneg hC₀.le hlog2.le)
        ).trans_eq' (div_mul_cancel₀ C₀ hlog2.ne'))

/-- **Higher-derivative vertical asymptotics for `Complex.gammaRatio`**. -/
theorem exists_iteratedDeriv_gammaRatio_vertical_bound (c α σ : ℝ) (hc : 0 < c) (hα : 0 ≤ α)
    (hσ : 0 < σ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| → ‖iteratedDeriv k (gammaRatio c α) (σ + τ * I)‖ ≤
      C * |τ| ^ (2 * c * (σ - 1 / 2)) * (Real.log |τ|) ^ k := by
  let L : ℂ → ℂ := fun s ↦ (c : ℂ) * (digamma (c * s + α) + digamma (c * (1 - s) + α))
  let U : Set ℂ := {z : ℂ | z.im ≠ 0}
  have hdig_an : AnalyticOnNhd ℂ digamma {w : ℂ | ∀ n : ℕ, w + n ≠ 0} := by
    simpa [funext polygamma_zero] using analyticOnNhd_polygamma 0
  have hmem (b d : ℝ) (hb : b ≠ 0) {z : ℂ} (hz : z ∈ U) (n : ℕ) :
      (b : ℂ) * z + (d : ℂ) + n ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; exact hz (him.resolve_left hb)
  have hmem2 {z : ℂ} (hz : z ∈ U) (n : ℕ) : (c : ℂ) * (1 - z) + (α : ℂ) + n ≠ 0 := by
    rw [show (c : ℂ) * (1 - z) + (α : ℂ) + n = ((-c : ℝ) : ℂ) * z + ((c + α : ℝ) : ℂ) + n by
      push_cast; ring]; exact hmem (-c) (c + α) (neg_ne_zero.mpr hc.ne') hz n
  have hL_an : AnalyticOnNhd ℂ L U := analyticOnNhd_const.mul
    ((hdig_an.comp (by fun_prop) fun _ hz ↦ hmem c α hc.ne' hz).add
      (hdig_an.comp (by fun_prop) fun _ hz ↦ hmem2 hz))
  have hderiv_eq : ∀ z ∈ U, deriv (gammaRatio c α) z = gammaRatio c α z * L z := fun z hz ↦ by
    have hp1 : ∀ n : ℕ, (c : ℂ) * z + α ≠ -n := fun n hn ↦
      hmem c α hc.ne' hz n (by linear_combination hn)
    have hp2 : ∀ n : ℕ, (c : ℂ) * (1 - z) + α ≠ -n := fun n hn ↦
      hmem2 hz n (by linear_combination hn)
    have hd1 : HasDerivAt (fun s : ℂ ↦ Gamma ((c : ℂ) * s + α)) _ z :=
      (differentiableAt_Gamma _ hp1).hasDerivAt.comp z
        (by simpa using ((hasDerivAt_id z).const_mul (c : ℂ)).add_const (α : ℂ))
    have hd2 : HasDerivAt (fun s : ℂ ↦ Gamma ((c : ℂ) * (1 - s) + α)) _ z :=
      (differentiableAt_Gamma _ hp2).hasDerivAt.comp z
        (by simpa using (((hasDerivAt_id z).const_sub 1).const_mul (c : ℂ)).add_const (α : ℂ))
    rw [show gammaRatio c α = (fun s ↦ Gamma ((c : ℂ) * s + α)) /
        (fun s ↦ Gamma ((c : ℂ) * (1 - s) + α)) from rfl, (hd1.div hd2 (Gamma_ne_zero hp2)).deriv]
    simp only [Pi.div_apply, L, digamma_def, logDeriv_apply]
    field_simp [Gamma_ne_zero hp1, Gamma_ne_zero hp2]; ring
  have hL_bd (m : ℕ) : ∃ D > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv m L (σ + τ * I)‖ ≤ D * |τ| ^ (0 : ℝ) * (Real.log |τ|) ^ (m + 1) := by
    obtain ⟨D₁, hD₁, h1⟩ := exists_norm_polygamma_scaled_log_le hc m (c * σ + α)
    obtain ⟨D₂, hD₂, h2⟩ := exists_norm_polygamma_scaled_log_le hc m (c * (1 - σ) + α)
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨c * (c ^ m * (D₁ + D₂)) * (1 / Real.log 2) ^ m, by positivity, fun τ hτ2 ↦ ?_⟩
    set z : ℂ := (σ : ℂ) + (τ : ℂ) * I; have hz : z ∈ U := im_add_mul_I_ne_zero hτ2
    have hiter : iteratedDeriv m L z = (c : ℂ) * ((c : ℂ) ^ m * polygamma m ((c : ℂ) * z + α) +
        (-(c : ℂ)) ^ m * polygamma m ((c : ℂ) * (1 - z) + α)) := by
      dsimp only [L]
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_add
        (f := fun s : ℂ ↦ digamma ((c : ℂ) * s + α))
        (g := fun s : ℂ ↦ digamma ((c : ℂ) * (1 - s) + α))
        ((hdig_an.comp (by fun_prop) fun _ hw ↦ hmem c α hc.ne' hw) z hz).contDiffAt
        ((hdig_an.comp (by fun_prop) fun _ hw ↦ hmem2 hw) z hz).contDiffAt,
        iteratedDeriv_comp_affine isOpen_forall_add_natCast_ne_zero hdig_an (c : ℂ) (α : ℂ) m z
          (hmem c α hc.ne' hz),
        show (fun s : ℂ ↦ digamma ((c : ℂ) * (1 - s) + α)) =
          fun s ↦ digamma (-(c : ℂ) * s + ((c : ℂ) + α)) from funext fun s ↦ by congr 1; ring,
        iteratedDeriv_comp_affine isOpen_forall_add_natCast_ne_zero hdig_an (-(c : ℂ))
          ((c : ℂ) + α) m z fun n hn ↦ hmem2 hz n (by linear_combination hn),
        show -(c : ℂ) * z + ((c : ℂ) + α) = (c : ℂ) * (1 - z) + α by ring]; simp_rw [polygamma_def]
    rw [hiter, show (c : ℂ) * z + (α : ℂ) = ((c * σ + α : ℝ) : ℂ) + ((c * τ : ℝ) : ℂ) * I by
        dsimp only [z]; push_cast; ring,
      show (c : ℂ) * (1 - z) + (α : ℂ) = ((c * (1 - σ) + α : ℝ) : ℂ) + ((c * (-τ) : ℝ) : ℂ) * I by
        dsimp only [z]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Real.rpow_zero, mul_one]
    have h2' := h2 (-τ) (by rwa [abs_neg]); rw [abs_neg] at h2'
    have hlp := log_pow_le_const_mul_log_pow hτ2 (Nat.le_add_left 1 m)
    rw [pow_one, Nat.add_sub_cancel] at hlp
    refine ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hc.le).trans_eq
      (by ring : c * (c ^ m * (D₁ + D₂) * Real.log |τ|) = c * (c ^ m * (D₁ + D₂)) * Real.log |τ|)
      ).trans ((mul_le_mul_of_nonneg_left hlp (by positivity)).trans_eq (by ring))
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hc.le]; nlinarith [h1 τ hτ2, h2', pow_nonneg hc.le m]
  suffices hstrong : ∀ k : ℕ, ∀ j ≤ k, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j (gammaRatio c α) (σ + τ * I)‖ ≤
        C * |τ| ^ (2 * c * (σ - 1 / 2)) * (Real.log |τ|) ^ j from hstrong k k le_rfl
  intro k; induction k with
  | zero =>
    rintro _ hj; obtain rfl := Nat.le_zero.mp hj
    have ⟨_, c₂, _, hc₂, hbd⟩ := exists_norm_gammaRatio_vertical_bounds c α σ hc
    exact ⟨c₂, hc₂, fun τ hτ ↦ by simpa using (hbd τ hτ).2⟩
  | succ k ih =>
    intro j hj; rcases Nat.le_or_eq_of_le_succ hj with hjk | rfl
    · exact ih j hjk
    · obtain ⟨C, hC, hbd⟩ := exists_iteratedDeriv_mul_vertical_bound (f := gammaRatio c α) (g := L)
        (e₁ := 2 * c * (σ - 1 / 2)) (e₂ := 0) (σ := σ) (d := 1) (k := k)
        (fun _ _ ↦ (analyticOnNhd_gammaRatio hc hα _ (by simpa using hσ)).contDiffAt)
        (fun _ hτ ↦ (hL_an _ (im_add_mul_I_ne_zero hτ)).contDiffAt) ih (fun m _ ↦ hL_bd m)
      exact ⟨C, hC, fun τ hτ ↦ by
        have hev : deriv (gammaRatio c α) =ᶠ[𝓝 ((σ : ℂ) + (τ : ℂ) * I)]
            fun s ↦ gammaRatio c α s * L s :=
          Filter.eventually_of_mem ((isOpen_ne.preimage Complex.continuous_im).mem_nhds
            (im_add_mul_I_ne_zero hτ)) hderiv_eq
        rw [Nat.succ_eq_add_one, iteratedDeriv_succ', hev.iteratedDeriv_eq k]
        simpa only [add_zero] using hbd τ hτ⟩

/-- Vertical-line lower bound for `Complex.gammaRatio`. -/
theorem exists_norm_gammaRatio_vertical_lower_bound (c α σ : ℝ) (hc : 0 < c) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| → C * |τ| ^ (2 * c * (σ - 1 / 2)) ≤ ‖gammaRatio c α (σ + τ * I)‖ :=
  let ⟨c₁, _, hc₁, _, hbd⟩ := exists_norm_gammaRatio_vertical_bounds c α σ hc
  ⟨c₁, hc₁, fun τ hτ ↦ (hbd τ hτ).1⟩

/-- Exact modulus identity for `gammaRatio 1 (1 / 2)` on the vertical line `Re s = 1`. -/
theorem norm_gammaRatio_one_half_one_add_mul_I (τ : ℝ) :
    ‖gammaRatio 1 (1 / 2) (1 + τ * I)‖ = Real.sqrt (1 / 4 + τ ^ 2) := by
  rw [gammaRatio_apply, ofReal_one, show (1 : ℂ) * (1 + (τ : ℂ) * I) + (1 / 2 : ℝ) =
      (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) + 1 by push_cast; ring,
    show (1 : ℂ) * (1 - (1 + (τ : ℂ) * I)) + (1 / 2 : ℝ) = ((1 / 2 : ℝ) : ℂ) - (τ : ℂ) * I by
      push_cast; ring,
    Gamma_add_one _ (fun h ↦ by have := congrArg Complex.re h; norm_num at this), norm_div,
    norm_mul, norm_Gamma_sub_mul_I (1 / 2) τ,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos (by simp))),
    Complex.norm_add_mul_I]; norm_num

/-- Sharpness refutation: `gammaRatio 1 (1 / 2)` on `Re s = 1` grows linearly in `|τ|`. -/
theorem not_exists_gammaRatio_one_half_bound_half :
    ¬ ∃ C : ℝ, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖gammaRatio 1 (1 / 2) (1 + τ * I)‖ ≤ C * |τ| ^ ((1 : ℝ) - 1 / 2) := by
  rintro ⟨C, hC⟩; set τ : ℝ := max 2 (C ^ 2 + 1)
  have hτ2 : 2 ≤ τ := le_max_left _ _; have hτpos : 0 < τ := by linarith
  have h1 := hC τ (by rwa [abs_of_pos hτpos])
  rw [norm_gammaRatio_one_half_one_add_mul_I, abs_of_pos hτpos,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h1
  have h2 : τ < C * Real.sqrt τ := ((Real.sqrt_sq hτpos.le).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg τ) (by linarith))).trans_le h1
  have hsq : τ ^ 2 < C ^ 2 * τ := by
    have : τ ^ 2 < (C * Real.sqrt τ) ^ 2 := by nlinarith [Real.sqrt_nonneg τ]
    rwa [mul_pow, Real.sq_sqrt hτpos.le] at this
  linarith [le_max_right 2 (C ^ 2 + 1), (show τ < C ^ 2 by nlinarith)]

private lemma iteratedDeriv_const_mul_exp (A B : ℂ) (j : ℕ) (s : ℂ) :
    iteratedDeriv j (fun w : ℂ ↦ A * Complex.exp (B * w)) s = A * B ^ j * Complex.exp (B * s) := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact ((((Complex.hasDerivAt_exp (B * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul B)).const_mul (A * B ^ j)).deriv).trans (by ring)

/-- Vertical-line derivative composition with `A * exp (B * s)` (`B ∈ ℝ`) and shift `s + t₀ * I`. -/
theorem exists_iteratedDeriv_exp_mul_shift_vertical_bound {f : ℂ → ℂ} {σ α t₀ : ℝ}
    (hσ : 0 < σ) (A : ℂ) (B : ℝ) (hf_an : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re})
    (hf_bd : ∀ j : ℕ, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j f (σ + τ * I)‖ ≤ C * |τ| ^ α * (Real.log |τ|) ^ j) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun s ↦ A * Complex.exp ((B : ℂ) * s) * f (s + (t₀ : ℂ) * I))
          (σ + τ * I)‖ ≤ C * |τ| ^ α * (Real.log |τ|) ^ k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set R : ℝ := max 2 (2 * |t₀| + 4); have hR2 : 2 ≤ R := le_max_left _ _
  have hshift_bd (m : ℕ) : ∃ D > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv m (fun s ↦ f (s + (t₀ : ℂ) * I)) (σ + τ * I)‖ ≤
        D * |τ| ^ α * (Real.log |τ|) ^ m := by
    obtain ⟨C₀, hC₀, hbd⟩ := hf_bd m
    obtain ⟨D, hD, hDbd⟩ := bound_of_symmIcc_and_tail
      (f := fun τ : ℝ ↦ ‖iteratedDeriv m (fun s ↦ f (s + (t₀ : ℂ) * I)) (σ + τ * I)‖) (R := R)
      (C := C₀ * max ((2 : ℝ) ^ α) ((1 / 2 : ℝ) ^ α) * (2 : ℝ) ^ m)
      (w := fun τ ↦ |τ| ^ α * (Real.log |τ|) ^ m) (by positivity)
      (ContinuousOn.norm fun τ _ ↦ by
        rw [show (fun t : ℝ ↦ iteratedDeriv m (fun s ↦ f (s + (t₀ : ℂ) * I)) (σ + t * I)) =
            fun t : ℝ ↦ iteratedDeriv m f ((σ : ℂ) + ((t + t₀ : ℝ) : ℂ) * I) from funext fun t ↦ by
              rw [iteratedDeriv_comp_add_const]; dsimp only; congr 1; push_cast; ring]
        exact ((analyticOnNhd_iteratedDeriv hf_an m _ (by simpa using hσ)).continuousAt.comp
          (f := fun t : ℝ ↦ (σ : ℂ) + ((t + t₀ : ℝ) : ℂ) * I)
          (by fun_prop : Continuous _).continuousAt).continuousWithinAt)
      (fun τ hτ ↦ mul_pos (Real.rpow_pos_of_pos (by linarith) _)
        (pow_pos (hlog2.trans_le (Real.log_le_log two_pos hτ)) m))
      ⟨min ((2 : ℝ) ^ α) (R ^ α) * (Real.log 2) ^ m, mul_pos (lt_min (by positivity)
          (Real.rpow_pos_of_pos (by linarith) _)) (by positivity), fun τ hτ2 hleR ↦ mul_le_mul
        ((le_total 0 α).elim (fun h ↦ (min_le_left _ _).trans (Real.rpow_le_rpow two_pos.le hτ2 h))
          (fun h ↦ (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) hleR h)))
        (pow_le_pow_left₀ hlog2.le (Real.log_le_log two_pos hτ2) m)
        (by positivity) (Real.rpow_nonneg (abs_nonneg τ) _)⟩
      fun τ hgeR ↦ by
        rw [iteratedDeriv_comp_add_const]; dsimp only
        rw [show ((σ : ℂ) + (τ : ℂ) * I) + (t₀ : ℂ) * I = (σ : ℂ) + ((τ + t₀ : ℝ) : ℂ) * I by
          push_cast; ring]
        have ⟨h2, hhi, _, hrpow_le⟩ := rpow_add_shift_bounds (e := α) hgeR
        have hlog_pow : (Real.log |τ + t₀|) ^ m ≤ (2 : ℝ) ^ m * (Real.log |τ|) ^ m := by
          rw [← mul_pow]; refine pow_le_pow_left₀ (Real.log_nonneg (by linarith)) ?_ m
          have hlm := Real.log_mul two_ne_zero (by linarith : |τ| ≠ 0)
          linarith [Real.log_le_log (by linarith) hhi, Real.log_le_log two_pos (hR2.trans hgeR)]
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ |τ + t₀|)
        have := Real.rpow_nonneg (abs_nonneg (τ + t₀)) α
        exact (hbd (τ + t₀) h2).trans ((by gcongr : _ ≤ C₀ * (max ((2 : ℝ) ^ α) ((1 / 2 : ℝ) ^ α) *
          |τ| ^ α) * ((2 : ℝ) ^ m * (Real.log |τ|) ^ m)).trans_eq (by ring))
    exact ⟨D, hD, fun τ hτ ↦ by simpa only [mul_assoc] using hDbd τ hτ⟩
  have hexp_bd (j : ℕ) : ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j (fun s : ℂ ↦ A * Complex.exp ((B : ℂ) * s)) (σ + τ * I)‖ ≤
        C * |τ| ^ (0 : ℝ) * (Real.log |τ|) ^ j := by
    refine ⟨(‖A‖ * |B| ^ j * Real.exp (B * σ) + 1) * (1 / Real.log 2) ^ j, by positivity,
      fun τ hτ2 ↦ ?_⟩
    rw [iteratedDeriv_const_mul_exp, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp, Real.rpow_zero, mul_one]
    have hlp := log_pow_le_const_mul_log_pow hτ2 (Nat.zero_le j); rw [pow_zero, Nat.sub_zero] at hlp
    exact ((by simp : _ ≤ (‖A‖ * |B| ^ j * Real.exp (B * σ) + 1) * 1).trans
      (mul_le_mul_of_nonneg_left hlp (by positivity))).trans_eq (by ring)
  simpa only [zero_add, add_zero] using exists_iteratedDeriv_mul_vertical_bound
    (f := fun s : ℂ ↦ A * Complex.exp ((B : ℂ) * s)) (g := fun s : ℂ ↦ f (s + (t₀ : ℂ) * I))
    (e₁ := 0) (e₂ := α) (σ := σ) (d := 0) (k := k) (fun _ _ ↦ by fun_prop)
    (fun _ _ ↦ (AnalyticAt.comp (g := f) (f := fun s : ℂ ↦ s + (t₀ : ℂ) * I)
      (hf_an _ (by simpa using hσ)) (analyticAt_id.add analyticAt_const)).contDiffAt)
    (fun j _ ↦ hexp_bd j) (fun j _ ↦ hshift_bd j)

/-- Vertical-line derivative bound for finite products of analytic functions. -/
theorem exists_iteratedDeriv_finset_prod_vertical_bound {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (e : ι → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hf_an : ∀ i ∈ S, AnalyticOnNhd ℂ (f i) {s : ℂ | 0 < s.re})
    (hf_bd : ∀ i ∈ S, ∀ j : ℕ, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv j (f i) (σ + τ * I)‖ ≤ C * |τ| ^ (e i) * (Real.log |τ|) ^ j) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| → ‖iteratedDeriv k (fun s ↦ ∏ i ∈ S, f i s) (σ + τ * I)‖ ≤
      C * |τ| ^ (∑ i ∈ S, e i) * (Real.log |τ|) ^ k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    refine ⟨1, one_pos, fun τ hτ2 ↦ ?_⟩
    simp only [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero, mul_one, one_mul]
    cases k with
    | zero => simp
    | succ _ =>
      rw [iteratedDeriv_succ', show deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 from funext fun _ ↦
        deriv_const _ _, iteratedDeriv_const_zero, norm_zero]
      exact pow_nonneg (Real.log_nonneg (by linarith)) _
  | insert a s ha ih =>
    rw [show (fun w ↦ ∏ i ∈ insert a s, f i w) = fun w ↦ f a w * ∏ i ∈ s, f i w from
        funext fun w ↦ Finset.prod_insert ha, Finset.sum_insert ha]
    simpa only [add_zero] using exists_iteratedDeriv_mul_vertical_bound
      (f := f a) (g := fun w ↦ ∏ i ∈ s, f i w) (e₁ := e a) (e₂ := ∑ i ∈ s, e i) (σ := σ) (d := 0)
      (k := k) (fun _ _ ↦ (hf_an a (Finset.mem_insert_self a s) _ (by simpa using hσ)).contDiffAt)
      (fun _ _ ↦ (Finset.analyticOnNhd_fun_prod s (fun i hi ↦
        hf_an i (Finset.mem_insert_of_mem hi)) _ (by simpa using hσ)).contDiffAt)
      (fun j _ ↦ hf_bd a (Finset.mem_insert_self a s) j)
      (fun j _ ↦ ih (fun i hi ↦ hf_an i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_bd i (Finset.mem_insert_of_mem hi)) j)
end Complex

namespace NumberField.IdelicZeta

open Complex TauCeti
open Multiplicative (toAdd)

/-! ### Part 2: Real and Complex Local Tate `ρ`-Factors -/

/-- Complex conjugation as a continuous automorphism of `ℂˣ`. -/
noncomputable def complexUnitsConj : ℂˣ →ₜ* ℂˣ where
  toMonoidHom := Units.map (starRingEnd ℂ : ℂ →* ℂ)
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    Complex.continuous_conj.comp Units.continuous_val

/-- Evaluation of `complexUnitsConj` in `ℂ`. -/
@[simp] theorem coe_complexUnitsConj_apply (z : ℂˣ) :
    (complexUnitsConj z : ℂ) = starRingEnd ℂ (z : ℂ) := by rfl

/-- Dual (functional-equation) quasicharacter of `ℝˣ`: `c ↦ |·|¹ * c⁻¹`. -/
noncomputable def dualRealChar (c : ℝˣ →ₜ* ℂˣ) : ℝˣ →ₜ* ℂˣ := normCpowCharacter ℝ 1 * c⁻¹

theorem dualRealChar_def (c : ℝˣ →ₜ* ℂˣ) : dualRealChar c = normCpowCharacter ℝ 1 * c⁻¹ := by rfl

@[simp] theorem dualRealChar_apply (c : ℝˣ →ₜ* ℂˣ) (x : ℝˣ) :
    dualRealChar c x = normCpowCharacter ℝ 1 x * (c x)⁻¹ := by rfl

/-- Pointwise complex-conjugate quasicharacter of `ℝˣ`. -/
noncomputable def conjRealChar (c : ℝˣ →ₜ* ℂˣ) : ℝˣ →ₜ* ℂˣ := complexUnitsConj.comp c

/-- Norm-power twist of a quasicharacter of `ℝˣ`: `χ ↦ χ * |·|^s`. -/
noncomputable def twistRealChar (χ : ℝˣ →ₜ* ℂˣ) (s : ℂ) : ℝˣ →ₜ* ℂˣ := χ * normCpowCharacter ℝ s

theorem twistRealChar_def (χ : ℝˣ →ₜ* ℂˣ) (s : ℂ) :
    twistRealChar χ s = χ * normCpowCharacter ℝ s := by rfl

@[simp] theorem twistRealChar_apply (χ : ℝˣ →ₜ* ℂˣ) (s : ℂ) (x : ℝˣ) :
    twistRealChar χ s x = χ x * normCpowCharacter ℝ s x := by rfl

/-- Dual (functional-equation) quasicharacter of `ℂˣ`: `c ↦ |·|_ℂ¹ * c⁻¹ = ‖·‖² * c⁻¹`. -/
noncomputable def dualComplexChar (c : ℂˣ →ₜ* ℂˣ) : ℂˣ →ₜ* ℂˣ := normCpowCharacter ℂ 2 * c⁻¹

theorem dualComplexChar_def (c : ℂˣ →ₜ* ℂˣ) :
    dualComplexChar c = normCpowCharacter ℂ 2 * c⁻¹ := by rfl

@[simp] theorem dualComplexChar_apply (c : ℂˣ →ₜ* ℂˣ) (z : ℂˣ) :
    dualComplexChar c z = normCpowCharacter ℂ 2 z * (c z)⁻¹ := by rfl

/-- Pointwise complex-conjugate quasicharacter of `ℂˣ`. -/
noncomputable def conjComplexChar (c : ℂˣ →ₜ* ℂˣ) : ℂˣ →ₜ* ℂˣ := complexUnitsConj.comp c

/-- Normalized norm-power twist of a quasicharacter of `ℂˣ`: `χ ↦ χ * |·|_ℂ^s = χ * ‖·‖^(2s)`. -/
noncomputable def twistComplexChar (χ : ℂˣ →ₜ* ℂˣ) (s : ℂ) : ℂˣ →ₜ* ℂˣ :=
  χ * normCpowCharacter ℂ (2 * s)

theorem twistComplexChar_def (χ : ℂˣ →ₜ* ℂˣ) (s : ℂ) :
    twistComplexChar χ s = χ * normCpowCharacter ℂ (2 * s) := by rfl

@[simp] theorem twistComplexChar_apply (χ : ℂˣ →ₜ* ℂˣ) (s : ℂ) (z : ℂˣ) :
    twistComplexChar χ s z = χ z * normCpowCharacter ℂ (2 * s) z := by rfl

/-- Evaluation of `conjRealChar` in `ℂ`. -/
@[simp] theorem coe_conjRealChar_apply (c : ℝˣ →ₜ* ℂˣ) (x : ℝˣ) :
    (conjRealChar c x : ℂ) = starRingEnd ℂ (c x : ℂ) := by rfl

/-- Evaluation of `conjComplexChar` in `ℂ`. -/
@[simp] theorem coe_conjComplexChar_apply (c : ℂˣ →ₜ* ℂˣ) (z : ℂˣ) :
    (conjComplexChar c z : ℂ) = starRingEnd ℂ (c z : ℂ) := by rfl

private lemma rpow_two_eq_one_imp {x : ℝ} (h : (2 : ℝ) ^ x = 1) : x = 0 :=
  (mul_eq_zero.mp (by simpa [Real.log_rpow two_pos] using congrArg Real.log h)).resolve_right
    (Real.log_pos one_lt_two).ne'

private lemma star_ofReal_cpow {r : ℝ} (hr : 0 ≤ r) (a : ℂ) :
    starRingEnd ℂ ((r : ℂ) ^ a) = (r : ℂ) ^ (star a) := by
  simpa using (Complex.cpow_conj (r : ℂ) a
    (by rw [Complex.arg_ofReal_of_nonneg hr]; exact Real.pi_pos.ne)).symm

/-- Effect of `dualRealChar` on `TauCeti.realUnitsCharacter a ε`. -/
@[simp] theorem dualRealChar_realUnitsCharacter (a : ℂ) (ε : ZMod 2) :
    dualRealChar (realUnitsCharacter a ε) = realUnitsCharacter (1 - a) ε := by
  have hε : ε + ε = 0 := CharTwo.add_self_eq_zero ε
  have hinv : (realUnitsCharacter a ε)⁻¹ = realUnitsCharacter (-a) ε :=
    inv_eq_of_mul_eq_one_right <| by rw [← realUnitsCharacter_add, add_neg_cancel, hε,
      realUnitsCharacter_zero_right, normCpowCharacter_zero]
  rw [dualRealChar, hinv, ← realUnitsCharacter_zero_right 1, ← realUnitsCharacter_add, zero_add,
    sub_eq_add_neg]

/-- Effect of `conjRealChar` on `TauCeti.realUnitsCharacter a ε`. -/
@[simp] theorem conjRealChar_realUnitsCharacter (a : ℂ) (ε : ZMod 2) :
    conjRealChar (realUnitsCharacter a ε) = realUnitsCharacter (star a) ε :=
  ContinuousMonoidHom.ext fun x ↦ Units.ext <| by
    rw [coe_conjRealChar_apply, coe_realUnitsCharacter_apply, coe_realUnitsCharacter_apply, map_mul,
      map_pow, star_ofReal_cpow (abs_nonneg _), show starRingEnd ℂ (SignType.sign (x : ℝ) : ℂ) =
        (SignType.sign (x : ℝ) : ℂ) by rcases lt_or_gt_of_ne x.ne_zero with h | h <;> simp [h]]

/-- Effect of `twistRealChar` on `TauCeti.realUnitsCharacter a ε`. -/
@[simp] theorem twistRealChar_realUnitsCharacter (a : ℂ) (ε : ZMod 2) (s : ℂ) :
    twistRealChar (realUnitsCharacter a ε) s = realUnitsCharacter (a + s) ε := by
  rw [twistRealChar, ← realUnitsCharacter_zero_right s, ← realUnitsCharacter_add, add_zero]

/-- Parameter transformation of `realUnitsCharacterEquiv.symm` under `dualRealChar`. -/
theorem realUnitsCharacterEquiv_symm_dual (c : ℝˣ →ₜ* ℂˣ) :
    toAdd (realUnitsCharacterEquiv.symm (dualRealChar c)) =
      (1 - (toAdd (realUnitsCharacterEquiv.symm c)).1,
        (toAdd (realUnitsCharacterEquiv.symm c)).2) :=
  let ⟨_, _, h⟩ := exists_eq_realUnitsCharacter c; by subst h; simp

/-- Parameter transformation of `realUnitsCharacterEquiv.symm` under `conjRealChar`. -/
theorem realUnitsCharacterEquiv_symm_conj (c : ℝˣ →ₜ* ℂˣ) :
    toAdd (realUnitsCharacterEquiv.symm (conjRealChar c)) =
      (star (toAdd (realUnitsCharacterEquiv.symm c)).1,
        (toAdd (realUnitsCharacterEquiv.symm c)).2) :=
  let ⟨_, _, h⟩ := exists_eq_realUnitsCharacter c; by subst h; simp

/-- Parameter transformation of `realUnitsCharacterEquiv.symm` under `twistRealChar`. -/
theorem realUnitsCharacterEquiv_symm_twist (χ : ℝˣ →ₜ* ℂˣ) (s : ℂ) :
    toAdd (realUnitsCharacterEquiv.symm (twistRealChar χ s)) =
      ((toAdd (realUnitsCharacterEquiv.symm χ)).1 + s,
        (toAdd (realUnitsCharacterEquiv.symm χ)).2) :=
  let ⟨_, _, h⟩ := exists_eq_realUnitsCharacter χ; by subst h; simp

/-- A real quasicharacter `TauCeti.realUnitsCharacter a ε` is unitary iff `a.re = 0`. -/
theorem realUnitsCharacter_unitary_iff (a : ℂ) (ε : ZMod 2) :
    (∀ x : ℝˣ, ‖(realUnitsCharacter a ε x : ℂ)‖ = 1) ↔ a.re = 0 :=
  ⟨fun h ↦ rpow_two_eq_one_imp (by
      have h2 := h (Units.mk0 (2 : ℝ) two_ne_zero); rw [norm_coe_realUnitsCharacter_apply] at h2
      simpa using h2),
    fun ha x ↦ by rw [norm_coe_realUnitsCharacter_apply, ha, Real.rpow_zero]⟩

/-- Effect of `dualComplexChar` on `TauCeti.complexUnitsCharacter a k`. -/
@[simp] theorem dualComplexChar_complexUnitsCharacter (a : ℂ) (k : ℤ) :
    dualComplexChar (complexUnitsCharacter a k) = complexUnitsCharacter (2 - a) (-k) := by
  have hinv : (complexUnitsCharacter a k)⁻¹ = complexUnitsCharacter (-a) (-k) :=
    inv_eq_of_mul_eq_one_right <| by rw [← complexUnitsCharacter_add, add_neg_cancel,
      add_neg_cancel, complexUnitsCharacter_zero_right, normCpowCharacter_zero]
  rw [dualComplexChar, hinv, ← complexUnitsCharacter_zero_right 2, ← complexUnitsCharacter_add,
    zero_add, sub_eq_add_neg]

/-- Effect of `conjComplexChar` on `TauCeti.complexUnitsCharacter a k`. -/
@[simp] theorem conjComplexChar_complexUnitsCharacter (a : ℂ) (k : ℤ) :
    conjComplexChar (complexUnitsCharacter a k) = complexUnitsCharacter (star a) (-k) :=
  ContinuousMonoidHom.ext fun z ↦ Units.ext <| by
    rw [coe_conjComplexChar_apply, coe_complexUnitsCharacter_apply, coe_complexUnitsCharacter_apply,
      map_mul, map_zpow₀, star_ofReal_cpow (norm_nonneg _),
      show (starRingEnd ℂ) ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ))⁻¹ by
        rw [map_div₀, Complex.conj_ofReal, inv_div, div_eq_div_iff (by simp [z.ne_zero]) z.ne_zero,
          ← sq, ← ofReal_pow, ← normSq_eq_norm_sq, ← mul_conj, mul_comm], inv_zpow', zpow_neg]

/-- Effect of `twistComplexChar` on `TauCeti.complexUnitsCharacter a k`. -/
@[simp] theorem twistComplexChar_complexUnitsCharacter (a : ℂ) (k : ℤ) (s : ℂ) :
    twistComplexChar (complexUnitsCharacter a k) s = complexUnitsCharacter (a + 2 * s) k := by
  rw [twistComplexChar, ← complexUnitsCharacter_zero_right (2 * s), ← complexUnitsCharacter_add,
    add_zero]

/-- Parameter transformation of `complexUnitsCharacterEquiv.symm` under `dualComplexChar`. -/
theorem complexUnitsCharacterEquiv_symm_dual (c : ℂˣ →ₜ* ℂˣ) :
    toAdd (complexUnitsCharacterEquiv.symm (dualComplexChar c)) =
      (2 - (toAdd (complexUnitsCharacterEquiv.symm c)).1,
        -(toAdd (complexUnitsCharacterEquiv.symm c)).2) :=
  let ⟨_, _, h⟩ := exists_eq_complexUnitsCharacter c; by subst h; simp

/-- Parameter transformation of `complexUnitsCharacterEquiv.symm` under `conjComplexChar`. -/
theorem complexUnitsCharacterEquiv_symm_conj (c : ℂˣ →ₜ* ℂˣ) :
    toAdd (complexUnitsCharacterEquiv.symm (conjComplexChar c)) =
      (star (toAdd (complexUnitsCharacterEquiv.symm c)).1,
        -(toAdd (complexUnitsCharacterEquiv.symm c)).2) :=
  let ⟨_, _, h⟩ := exists_eq_complexUnitsCharacter c; by subst h; simp

/-- Parameter transformation of `complexUnitsCharacterEquiv.symm` under `twistComplexChar`. -/
theorem complexUnitsCharacterEquiv_symm_twist (χ : ℂˣ →ₜ* ℂˣ) (s : ℂ) :
    toAdd (complexUnitsCharacterEquiv.symm (twistComplexChar χ s)) =
      ((toAdd (complexUnitsCharacterEquiv.symm χ)).1 + 2 * s,
        (toAdd (complexUnitsCharacterEquiv.symm χ)).2) :=
  let ⟨_, _, h⟩ := exists_eq_complexUnitsCharacter χ; by subst h; simp

/-- A complex quasicharacter `TauCeti.complexUnitsCharacter a k` is unitary iff `a.re = 0`. -/
theorem complexUnitsCharacter_unitary_iff (a : ℂ) (k : ℤ) :
    (∀ z : ℂˣ, ‖(complexUnitsCharacter a k z : ℂ)‖ = 1) ↔ a.re = 0 :=
  ⟨fun h ↦ rpow_two_eq_one_imp (by
      have h2 := h (Units.mk0 (2 : ℂ) two_ne_zero); rw [norm_coe_complexUnitsCharacter_apply] at h2
      simpa using h2),
    fun ha z ↦ by rw [norm_coe_complexUnitsCharacter_apply, ha, Real.rpow_zero]⟩

/-- Duality commutes with twisting by negating and shifting the exponent:
`dualRealChar (twistRealChar χ s) = twistRealChar χ⁻¹ (1 - s)`. -/
@[simp] theorem dualRealChar_twistRealChar (χ : ℝˣ →ₜ* ℂˣ) (s : ℂ) :
    dualRealChar (twistRealChar χ s) = twistRealChar χ⁻¹ (1 - s) := by
  obtain ⟨a, ε, rfl⟩ := exists_eq_realUnitsCharacter χ
  have hε : ε + ε = 0 := CharTwo.add_self_eq_zero ε
  have hinv : (realUnitsCharacter a ε)⁻¹ = realUnitsCharacter (-a) ε :=
    inv_eq_of_mul_eq_one_right <| by rw [← realUnitsCharacter_add, add_neg_cancel, hε,
      realUnitsCharacter_zero_right, normCpowCharacter_zero]
  rw [twistRealChar_realUnitsCharacter, dualRealChar_realUnitsCharacter, hinv,
    twistRealChar_realUnitsCharacter]
  congr 1; ring

/-- Conjugation commutes with twisting on unitary real characters:
`conjRealChar (twistRealChar χ s) = twistRealChar χ⁻¹ (star s)`. -/
@[simp] theorem conjRealChar_twistRealChar {χ : ℝˣ →ₜ* ℂˣ} (hχ : ∀ x : ℝˣ, ‖(χ x : ℂ)‖ = 1)
    (s : ℂ) : conjRealChar (twistRealChar χ s) = twistRealChar χ⁻¹ (star s) := by
  obtain ⟨a, ε, rfl⟩ := exists_eq_realUnitsCharacter χ
  have hε : ε + ε = 0 := CharTwo.add_self_eq_zero ε
  have ha := (realUnitsCharacter_unitary_iff a ε).mp hχ
  have hstar_a : star a = -a := Complex.ext (by simp [ha]) (by simp)
  have hinv : (realUnitsCharacter a ε)⁻¹ = realUnitsCharacter (-a) ε :=
    inv_eq_of_mul_eq_one_right <| by rw [← realUnitsCharacter_add, add_neg_cancel, hε,
      realUnitsCharacter_zero_right, normCpowCharacter_zero]
  rw [twistRealChar_realUnitsCharacter, conjRealChar_realUnitsCharacter, hinv,
    twistRealChar_realUnitsCharacter, star_add, hstar_a]

/-- Duality commutes with twisting on `ℂˣ`:
`dualComplexChar (twistComplexChar χ s) = twistComplexChar χ⁻¹ (1 - s)`. -/
@[simp] theorem dualComplexChar_twistComplexChar (χ : ℂˣ →ₜ* ℂˣ) (s : ℂ) :
    dualComplexChar (twistComplexChar χ s) = twistComplexChar χ⁻¹ (1 - s) := by
  obtain ⟨a, k, rfl⟩ := exists_eq_complexUnitsCharacter χ
  have hinv : (complexUnitsCharacter a k)⁻¹ = complexUnitsCharacter (-a) (-k) :=
    inv_eq_of_mul_eq_one_right <| by rw [← complexUnitsCharacter_add, add_neg_cancel,
      add_neg_cancel, complexUnitsCharacter_zero_right, normCpowCharacter_zero]
  rw [twistComplexChar_complexUnitsCharacter, dualComplexChar_complexUnitsCharacter, hinv,
    twistComplexChar_complexUnitsCharacter]
  congr 1; ring

/-- Conjugation commutes with twisting on unitary complex characters:
`conjComplexChar (twistComplexChar χ s) = twistComplexChar χ⁻¹ (star s)`. -/
@[simp] theorem conjComplexChar_twistComplexChar {χ : ℂˣ →ₜ* ℂˣ}
    (hχ : ∀ z : ℂˣ, ‖(χ z : ℂ)‖ = 1) (s : ℂ) :
    conjComplexChar (twistComplexChar χ s) = twistComplexChar χ⁻¹ (star s) := by
  obtain ⟨a, k, rfl⟩ := exists_eq_complexUnitsCharacter χ
  have ha := (complexUnitsCharacter_unitary_iff a k).mp hχ
  have hstar_a : star a = -a := Complex.ext (by simp [ha]) (by simp)
  have hinv : (complexUnitsCharacter a k)⁻¹ = complexUnitsCharacter (-a) (-k) :=
    inv_eq_of_mul_eq_one_right <| by rw [← complexUnitsCharacter_add, add_neg_cancel,
      add_neg_cancel, complexUnitsCharacter_zero_right, normCpowCharacter_zero]
  rw [twistComplexChar_complexUnitsCharacter, conjComplexChar_complexUnitsCharacter, hinv,
    twistComplexChar_complexUnitsCharacter, star_add, star_mul', star_ofNat, hstar_a]

/-! #### Local `ρ`-factors and their properties -/
/-- The real archimedean local Tate `ρ`-factor. -/
noncomputable def localRhoReal (c : ℝˣ →ₜ* ℂˣ) : ℂ :=
  let p := toAdd (realUnitsCharacterEquiv.symm c)
  (Complex.I : ℂ) ^ p.2.val * (Gammaℝ (p.1 + p.2.val) / Gammaℝ (1 - p.1 + p.2.val))

/-- Closed-form evaluation of `localRhoReal` on `TauCeti.realUnitsCharacter a ε`. -/
@[simp] theorem localRhoReal_realUnitsCharacter (a : ℂ) (ε : ZMod 2) :
    localRhoReal (realUnitsCharacter a ε) =
      (Complex.I : ℂ) ^ ε.val * (Gammaℝ (a + ε.val) / Gammaℝ (1 - a + ε.val)) := by
  simp [localRhoReal]

/-- The complex archimedean local Tate `ρ`-factor. -/
noncomputable def localRhoComplex (c : ℂˣ →ₜ* ℂˣ) : ℂ :=
  let p := toAdd (complexUnitsCharacterEquiv.symm c)
  (Complex.I : ℂ) ^ p.2.natAbs * (Gammaℂ (p.1 / 2 + (p.2.natAbs : ℂ) / 2) /
    Gammaℂ (1 - p.1 / 2 + (p.2.natAbs : ℂ) / 2))

/-- Closed-form evaluation of `localRhoComplex` on `TauCeti.complexUnitsCharacter a k`. -/
@[simp] theorem localRhoComplex_complexUnitsCharacter (a : ℂ) (k : ℤ) :
    localRhoComplex (complexUnitsCharacter a k) = (Complex.I : ℂ) ^ k.natAbs *
      (Gammaℂ (a / 2 + (k.natAbs : ℂ) / 2) / Gammaℂ (1 - a / 2 + (k.natAbs : ℂ) / 2)) := by
  simp [localRhoComplex]

/-- Conjugation invariance on `ℂˣ`: pulling back by conjugation preserves `localRhoComplex`. -/
theorem localRhoComplex_comp_conj (c : ℂˣ →ₜ* ℂˣ) :
    localRhoComplex (c.comp complexUnitsConj) = localRhoComplex c := by
  obtain ⟨a, k, rfl⟩ := exists_eq_complexUnitsCharacter c
  rw [show (complexUnitsCharacter a k).comp complexUnitsConj = complexUnitsCharacter a (-k) from
      ContinuousMonoidHom.ext fun z ↦ complexUnitsCharacter_map_conj a k z,
    localRhoComplex_complexUnitsCharacter, localRhoComplex_complexUnitsCharacter, Int.natAbs_neg]

private lemma complexUnitsChar_neg_one (a : ℂ) (k : ℤ) :
    (complexUnitsCharacter a k (-1) : ℂ) = (-1 : ℂ) ^ k.natAbs := by
  rw [coe_complexUnitsCharacter_apply]; simp only [Units.val_neg, Units.val_one, norm_neg,
    norm_one, ofReal_one, one_cpow, one_mul, div_one]
  rcases Int.natAbs_eq k with h | h <;> conv_lhs => rw [h]
  · exact zpow_natCast (-1 : ℂ) k.natAbs
  · rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

private lemma cpow_div_cpow_eq_cpow_mul_exp {r b : ℝ} (hr : 0 < r) {u v d s : ℂ}
    (h : u - v = d + (-(b : ℂ)) * s) : (r : ℂ) ^ u / (r : ℂ) ^ v =
      (r : ℂ) ^ d * Complex.exp (((-b * Real.log r : ℝ) : ℂ) * s) := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [← Complex.cpow_sub _ _ hr0, h, Complex.cpow_add _ _ hr0,
    show (r : ℂ) ^ (-(b : ℂ) * s) = Complex.exp (((-b * Real.log r : ℝ) : ℂ) * s) by
      rw [Complex.cpow_def_of_ne_zero hr0, ← Complex.ofReal_log hr.le]; congr 1; push_cast; ring]

private abbrev TwistBounds (f : ℂ → ℂ) (e : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} ∧
  (∀ {σ : ℝ}, 0 < σ → ∀ k : ℕ, ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
    ‖iteratedDeriv k f (σ + τ * I)‖ ≤ C * |τ| ^ e σ * (Real.log |τ|) ^ k) ∧
  (∀ σ : ℝ, ∃ T ≥ (2 : ℝ), ∃ C > 0, ∀ τ : ℝ, T ≤ |τ| → C * |τ| ^ e σ ≤ ‖f (σ + τ * I)‖) ∧
  (∀ {σ : ℝ}, 0 < σ → σ < 1 → ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| → C * |τ| ^ e σ ≤ ‖f (σ + τ * I)‖)

private lemma localRho_twist_pkg {f : ℂ → ℂ} {c α t₀ B : ℝ} {A : ℂ}
    (hc : 0 < c) (hα : 0 ≤ α) (hA : A ≠ 0)
    (hf : f = fun s ↦ A * Complex.exp ((B : ℂ) * s) * gammaRatio c α (s + (t₀ : ℂ) * I)) :
    TwistBounds f (fun σ ↦ 2 * c * (σ - 1 / 2)) := by
  subst hf
  have han : AnalyticOnNhd ℂ (fun s ↦ A * Complex.exp ((B : ℂ) * s) *
      gammaRatio c α (s + (t₀ : ℂ) * I)) {s : ℂ | 0 < s.re} :=
    (analyticOnNhd_const.mul (((differentiable_id.const_mul _).cexp).differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re))).mul
      ((analyticOnNhd_gammaRatio hc hα).comp (by fun_prop) fun _ hs ↦ by simpa using hs)
  have hlo (σ : ℝ) : ∃ T ≥ (2 : ℝ), ∃ C > 0, ∀ τ : ℝ, T ≤ |τ| →
      C * |τ| ^ (2 * c * (σ - 1 / 2)) ≤ ‖A * Complex.exp ((B : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)) *
        gammaRatio c α (((σ : ℂ) + (τ : ℂ) * I) + (t₀ : ℂ) * I)‖ := by
    obtain ⟨C₀, hC₀, hlb⟩ := exists_norm_gammaRatio_vertical_lower_bound c α σ hc
    set e : ℝ := 2 * c * (σ - 1 / 2); have := norm_pos_iff.mpr hA
    refine ⟨max 2 (2 * |t₀| + 4), le_max_left _ _, ‖A‖ * Real.exp (B * σ) * C₀ *
      min ((1 / 2 : ℝ) ^ e) ((2 : ℝ) ^ e), by positivity, fun τ hτT ↦ ?_⟩
    have ⟨h2_t, _, hpg, _⟩ := rpow_add_shift_bounds (e := e) hτT
    rw [norm_mul, show ‖A * Complex.exp ((B : ℂ) * ((σ : ℂ) + (τ : ℂ) * I))‖ =
        ‖A‖ * Real.exp (B * σ) by rw [norm_mul, Complex.norm_exp]; simp,
      show ((σ : ℂ) + (τ : ℂ) * I) + (t₀ : ℂ) * I = (σ : ℂ) + ((τ + t₀ : ℝ) : ℂ) * I by
        push_cast; ring, mul_assoc (‖A‖ * Real.exp (B * σ)), mul_assoc (‖A‖ * Real.exp (B * σ)),
      mul_assoc C₀]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hpg hC₀.le).trans
      (hlb (τ + t₀) h2_t)) (by positivity)
  refine ⟨han, fun hσ k ↦ exists_iteratedDeriv_exp_mul_shift_vertical_bound hσ A B
    (analyticOnNhd_gammaRatio hc hα) (exists_iteratedDeriv_gammaRatio_vertical_bound c α _ hc hα hσ)
    k, hlo, fun {σ} hσ hσ1 ↦ ?_⟩
  obtain ⟨T, hT2, Ct, hCt, htail⟩ := hlo σ; set e : ℝ := 2 * c * (σ - 1 / 2)
  let g : ℝ → ℝ := fun τ ↦ ‖A * Complex.exp ((B : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)) *
      gammaRatio c α (((σ : ℂ) + (τ : ℂ) * I) + (t₀ : ℂ) * I)‖
  have hgp (τ : ℝ) : 0 < g τ := norm_pos_iff.mpr <|
    mul_ne_zero (mul_ne_zero hA (Complex.exp_ne_zero _)) (div_ne_zero
      (Gamma_ne_zero_of_re_pos (by simp; nlinarith)) (Gamma_ne_zero_of_re_pos (by simp; nlinarith)))
  obtain ⟨τ₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by linarith, by linarith⟩
    (ContinuousOn.norm fun τ _ ↦ ((han _ (by simpa using hσ)).continuousAt.comp
      (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) (by fun_prop : Continuous _).continuousAt
      ).continuousWithinAt : ContinuousOn g (Icc (-T) T))
  set rm : ℝ := max ((2 : ℝ) ^ e) (T ^ e); have hrm : 0 < rm := lt_max_of_lt_left (by positivity)
  refine ⟨min Ct (g τ₀ / rm), lt_min hCt (div_pos (hgp τ₀) hrm), fun τ hτ2 ↦ (le_total |τ| T).elim
    (fun hleT ↦ ?_) (fun hgeT ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (abs_nonneg τ) _)).trans (htail τ hgeT))⟩
  have hpl : |τ| ^ e ≤ rm := (le_total 0 e).elim
    (fun he ↦ (Real.rpow_le_rpow (by linarith) hleT he).trans (le_max_right _ _))
    (fun he ↦ (Real.rpow_le_rpow_of_nonpos two_pos hτ2 he).trans (le_max_left _ _))
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (abs_nonneg τ) _)).trans
    (((mul_le_mul_of_nonneg_left hpl (div_nonneg (hgp τ₀).le hrm.le)).trans_eq
      (div_mul_cancel₀ _ hrm.ne')).trans (hmin (abs_le.mp hleT)))

private lemma localRhoReal_twist_pkg {χ : ℝˣ →ₜ* ℂˣ} (hχ : ∀ x : ℝˣ, ‖(χ x : ℂ)‖ = 1) :
    TwistBounds (fun s ↦ localRhoReal (twistRealChar χ s)) (fun σ ↦ σ - 1 / 2) := by
  obtain ⟨a, ε, rfl⟩ := exists_eq_realUnitsCharacter χ
  have ha_eq : (a.im : ℂ) * I = a := by
    apply Complex.ext <;> simp [(realUnitsCharacter_unitary_iff a ε).mp hχ]
  have heq : (fun s ↦ localRhoReal (twistRealChar (realUnitsCharacter a ε) s)) = fun s ↦
      ((Complex.I : ℂ) ^ ε.val * (π : ℂ) ^ ((1 / 2 : ℂ) - a)) *
        Complex.exp (((-1 * Real.log Real.pi : ℝ) : ℂ) * s) *
        gammaRatio (1 / 2) ((ε.val : ℝ) / 2) (s + (a.im : ℂ) * I) := funext fun s ↦ by
    rw [twistRealChar_realUnitsCharacter, localRhoReal_realUnitsCharacter, Gammaℝ_def, Gammaℝ_def,
      gammaRatio_apply, show ((1 / 2 : ℝ) : ℂ) * (s + (a.im : ℂ) * I) + ((ε.val : ℝ) / 2 : ℝ) =
        (a + s + ε.val) / 2 by rw [ha_eq]; push_cast; ring,
      show ((1 / 2 : ℝ) : ℂ) * (1 - (s + (a.im : ℂ) * I)) + ((ε.val : ℝ) / 2 : ℝ) =
        (1 - (a + s) + ε.val) / 2 by rw [ha_eq]; push_cast; ring, mul_div_mul_comm,
      cpow_div_cpow_eq_cpow_mul_exp Real.pi_pos (b := 1) (d := (1 / 2 : ℂ) - a) (s := s)
        (by push_cast; ring)]; ring
  simpa only [show ∀ σ : ℝ, 2 * (1 / 2 : ℝ) * (σ - 1 / 2) = σ - 1 / 2 by intro; ring] using
    localRho_twist_pkg (c := 1 / 2) (α := (ε.val : ℝ) / 2) (by norm_num) (by positivity)
      (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (by simp [Real.pi_ne_zero])) heq

private lemma localRhoComplex_twist_pkg {χ : ℂˣ →ₜ* ℂˣ} (hχ : ∀ z : ℂˣ, ‖(χ z : ℂ)‖ = 1) :
    TwistBounds (fun s ↦ localRhoComplex (twistComplexChar χ s)) (fun σ ↦ 2 * (σ - 1 / 2)) := by
  obtain ⟨a, k, rfl⟩ := exists_eq_complexUnitsCharacter χ
  have hah : ((a.im / 2 : ℝ) : ℂ) * I = a / 2 := by
    apply Complex.ext <;> simp [(complexUnitsCharacter_unitary_iff a k).mp hχ]
  have heq : (fun s ↦ localRhoComplex (twistComplexChar (complexUnitsCharacter a k) s)) = fun s ↦
      ((Complex.I : ℂ) ^ k.natAbs * ((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) - a)) *
        Complex.exp (((-2 * Real.log (2 * Real.pi) : ℝ) : ℂ) * s) *
        gammaRatio 1 ((k.natAbs : ℝ) / 2) (s + ((a.im / 2 : ℝ) : ℂ) * I) := funext fun s ↦ by
    rw [twistComplexChar_complexUnitsCharacter, localRhoComplex_complexUnitsCharacter, Gammaℂ_def,
      Gammaℂ_def, gammaRatio_apply,
      show (1 : ℝ) * (s + ((a.im / 2 : ℝ) : ℂ) * I) + ((k.natAbs : ℝ) / 2 : ℝ) =
        (a + 2 * s) / 2 + (k.natAbs : ℂ) / 2 by rw [hah]; push_cast; ring,
      show (1 : ℝ) * (1 - (s + ((a.im / 2 : ℝ) : ℂ) * I)) + ((k.natAbs : ℝ) / 2 : ℝ) =
        1 - (a + 2 * s) / 2 + (k.natAbs : ℂ) / 2 by rw [hah]; push_cast; ring,
      mul_assoc 2, mul_assoc 2, mul_div_mul_left _ _ two_ne_zero, mul_div_mul_comm,
      show (2 * (π : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      cpow_div_cpow_eq_cpow_mul_exp (by positivity : (0 : ℝ) < 2 * Real.pi) (b := 2)
        (d := (1 : ℂ) - a) (s := s) (by push_cast; ring)]; ring
  simpa only [show ∀ σ : ℝ, 2 * (1 : ℝ) * (σ - 1 / 2) = 2 * (σ - 1 / 2) by intro; ring] using
    localRho_twist_pkg (c := 1) (α := (k.natAbs : ℝ) / 2) one_pos (by positivity)
      (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (by simp [Real.pi_ne_zero])) heq

/-- Functional-equation duality identity for `localRhoReal`. -/
theorem localRhoReal_mul_dual (c : ℝˣ →ₜ* ℂˣ)
    (h₁ : let p := toAdd (realUnitsCharacterEquiv.symm c); Gammaℝ (p.1 + p.2.val) ≠ 0)
    (h₂ : let p := toAdd (realUnitsCharacterEquiv.symm c); Gammaℝ (1 - p.1 + p.2.val) ≠ 0) :
    localRhoReal c * localRhoReal (dualRealChar c) = (c (-1) : ℂ) := by
  obtain ⟨a, ε, rfl⟩ := exists_eq_realUnitsCharacter c
  simp only [realUnitsCharacterEquiv_symm_apply, toAdd_ofAdd] at h₁ h₂
  rw [dualRealChar_realUnitsCharacter, localRhoReal_realUnitsCharacter,
    localRhoReal_realUnitsCharacter, realUnitsCharacter_neg_one,
    show (1 : ℂ) - (1 - a) + (ε.val : ℂ) = a + (ε.val : ℂ) by ring, mul_mul_mul_comm, ← mul_pow,
    Complex.I_mul_I, ← mul_div_mul_comm, mul_comm (Gammaℝ (1 - a + ε.val)),
    div_self (mul_ne_zero h₁ h₂), mul_one]

/-- Convenience duality identity for a unitary real character twisted into `0 < Re s < 1`. -/
theorem localRhoReal_twist_mul_dual {χ : ℝˣ →ₜ* ℂˣ} (hχ : ∀ x : ℝˣ, ‖(χ x : ℂ)‖ = 1)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    localRhoReal (twistRealChar χ s) * localRhoReal (dualRealChar (twistRealChar χ s)) =
      (twistRealChar χ s (-1) : ℂ) := by
  obtain ⟨a, ε, rfl⟩ := exists_eq_realUnitsCharacter χ
  have ha := (realUnitsCharacter_unitary_iff a ε).mp hχ
  refine localRhoReal_mul_dual _ ?_ ?_ <;>
    simp only [twistRealChar_realUnitsCharacter, realUnitsCharacterEquiv_symm_apply, toAdd_ofAdd]
  · exact Gammaℝ_ne_zero_of_re_pos (by
      simp only [add_re, natCast_re, ha, zero_add]; linarith [Nat.cast_nonneg (α := ℝ) ε.val])
  · exact Gammaℝ_ne_zero_of_re_pos (by
      simp only [add_re, sub_re, one_re, natCast_re, ha, zero_add]
      linarith [Nat.cast_nonneg (α := ℝ) ε.val])

/-- Conjugation identity for `localRhoReal`, valid unconditionally for all `c : ℝˣ →ₜ* ℂˣ`. -/
theorem star_localRhoReal (c : ℝˣ →ₜ* ℂˣ) :
    star (localRhoReal c) = (c (-1) : ℂ) * localRhoReal (conjRealChar c) := by
  obtain ⟨a, ε, rfl⟩ := exists_eq_realUnitsCharacter c
  rw [conjRealChar_realUnitsCharacter, localRhoReal_realUnitsCharacter,
    localRhoReal_realUnitsCharacter, realUnitsCharacter_neg_one, star_mul', star_div₀, star_pow,
    Complex.star_def, Complex.conj_I, ← Gammaℝ_conj, ← Gammaℝ_conj]
  simp only [map_add, map_sub, map_one, map_natCast, ← Complex.star_def, ← mul_assoc, ← mul_pow,
    neg_one_mul]

/-- Critical-line unitarity of `localRhoReal`. -/
theorem norm_localRhoReal_half_add_mul_I {χ : ℝˣ →ₜ* ℂˣ} (hχ : ∀ x : ℝˣ, ‖(χ x : ℂ)‖ = 1)
    (t : ℝ) : ‖localRhoReal (twistRealChar χ (1 / 2 + (t : ℂ) * I))‖ = 1 := by
  obtain ⟨a, ε, rfl⟩ := exists_eq_realUnitsCharacter χ
  have ha := (realUnitsCharacter_unitary_iff a ε).mp hχ
  rw [twistRealChar_realUnitsCharacter, localRhoReal_realUnitsCharacter, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, norm_div]; generalize ε.val = n
  rw [show 1 - (a + (1 / 2 + (t : ℂ) * I)) + (n : ℂ) = conj (a + (1 / 2 + (t : ℂ) * I) + (n : ℂ))
      by apply Complex.ext <;> simp [ha] <;> ring,
    Gammaℝ_conj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr
      (Gammaℝ_ne_zero_of_re_pos (by simp [ha]; linarith [Nat.cast_nonneg (α := ℝ) n])))]

/-- Analyticity of `s ↦ localRhoReal (twistRealChar χ s)` on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_localRhoReal_twist {χ : ℝˣ →ₜ* ℂˣ} (hχ : ∀ x : ℝˣ, ‖(χ x : ℂ)‖ = 1) :
    AnalyticOnNhd ℂ (fun s ↦ localRhoReal (twistRealChar χ s)) {s : ℂ | 0 < s.re} :=
  (localRhoReal_twist_pkg hχ).1

/-- Higher-derivative vertical-line upper bound for `localRhoReal`. -/
theorem exists_iteratedDeriv_localRhoReal_twist_bound {χ : ℝˣ →ₜ* ℂˣ}
    (hχ : ∀ x : ℝˣ, ‖(χ x : ℂ)‖ = 1) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun s ↦ localRhoReal (twistRealChar χ s)) (σ + τ * I)‖ ≤
        C * |τ| ^ (σ - 1 / 2) * (Real.log |τ|) ^ k := (localRhoReal_twist_pkg hχ).2.1 hσ k

/-- Asymptotic vertical-line lower bound for `localRhoReal` for arbitrary `σ : ℝ`. -/
theorem exists_norm_localRhoReal_twist_lower_bound {χ : ℝˣ →ₜ* ℂˣ}
    (hχ : ∀ x : ℝˣ, ‖(χ x : ℂ)‖ = 1) (σ : ℝ) : ∃ T ≥ (2 : ℝ), ∃ C > 0, ∀ τ : ℝ, T ≤ |τ| →
      C * |τ| ^ (σ - 1 / 2) ≤ ‖localRhoReal (twistRealChar χ (σ + τ * I))‖ :=
  (localRhoReal_twist_pkg hχ).2.2.1 σ

/-- Full vertical-line lower bound (`2 ≤ |τ|`) for `localRhoReal` inside `0 < σ < 1`. -/
theorem exists_norm_localRhoReal_twist_lower_bound_of_lt_one {χ : ℝˣ →ₜ* ℂˣ}
    (hχ : ∀ x : ℝˣ, ‖(χ x : ℂ)‖ = 1) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      C * |τ| ^ (σ - 1 / 2) ≤ ‖localRhoReal (twistRealChar χ (σ + τ * I))‖ :=
  (localRhoReal_twist_pkg hχ).2.2.2 hσ hσ1

/-- Functional-equation duality identity for `localRhoComplex`. -/
theorem localRhoComplex_mul_dual (c : ℂˣ →ₜ* ℂˣ)
    (h₁ : let p := toAdd (complexUnitsCharacterEquiv.symm c)
      Gammaℂ (p.1 / 2 + (p.2.natAbs : ℂ) / 2) ≠ 0)
    (h₂ : let p := toAdd (complexUnitsCharacterEquiv.symm c)
      Gammaℂ (1 - p.1 / 2 + (p.2.natAbs : ℂ) / 2) ≠ 0) :
    localRhoComplex c * localRhoComplex (dualComplexChar c) = (c (-1) : ℂ) := by
  obtain ⟨a, k, rfl⟩ := exists_eq_complexUnitsCharacter c
  simp only [complexUnitsCharacterEquiv_symm_apply, toAdd_ofAdd] at h₁ h₂
  rw [dualComplexChar_complexUnitsCharacter, localRhoComplex_complexUnitsCharacter,
    localRhoComplex_complexUnitsCharacter, Int.natAbs_neg, complexUnitsChar_neg_one,
    show (2 - a) / 2 + (k.natAbs : ℂ) / 2 = 1 - a / 2 + (k.natAbs : ℂ) / 2 by ring,
    show 1 - (2 - a) / 2 + (k.natAbs : ℂ) / 2 = a / 2 + (k.natAbs : ℂ) / 2 by ring,
    mul_mul_mul_comm, ← mul_pow, Complex.I_mul_I, ← mul_div_mul_comm,
    mul_comm (Gammaℂ (1 - a / 2 + (k.natAbs : ℂ) / 2)), div_self (mul_ne_zero h₁ h₂), mul_one]

/-- Convenience duality identity for a unitary complex character twisted into `0 < Re s < 1`. -/
theorem localRhoComplex_twist_mul_dual {χ : ℂˣ →ₜ* ℂˣ} (hχ : ∀ z : ℂˣ, ‖(χ z : ℂ)‖ = 1)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    localRhoComplex (twistComplexChar χ s) *
        localRhoComplex (dualComplexChar (twistComplexChar χ s)) =
      (twistComplexChar χ s (-1) : ℂ) := by
  obtain ⟨a, k, rfl⟩ := exists_eq_complexUnitsCharacter χ
  have ha := (complexUnitsCharacter_unitary_iff a k).mp hχ
  refine localRhoComplex_mul_dual _ ?_ ?_ <;>
    simp only [twistComplexChar_complexUnitsCharacter, complexUnitsCharacterEquiv_symm_apply,
      toAdd_ofAdd, Gammaℂ_def] <;>
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by simp [Real.pi_ne_zero]))
      (Gamma_ne_zero_of_re_pos (by simp [ha]; linarith [abs_nonneg (k : ℝ)]))

/-- Conjugation identity for `localRhoComplex`, valid unconditionally for all `c : ℂˣ →ₜ* ℂˣ`. -/
theorem star_localRhoComplex (c : ℂˣ →ₜ* ℂˣ) :
    star (localRhoComplex c) = (c (-1) : ℂ) * localRhoComplex (conjComplexChar c) := by
  obtain ⟨a, k, rfl⟩ := exists_eq_complexUnitsCharacter c
  rw [conjComplexChar_complexUnitsCharacter, localRhoComplex_complexUnitsCharacter,
    localRhoComplex_complexUnitsCharacter, Int.natAbs_neg, star_mul', star_div₀, star_pow,
    complexUnitsChar_neg_one, Complex.star_def, Complex.conj_I, ← Gammaℂ_conj, ← Gammaℂ_conj]
  simp only [map_add, map_sub, map_one, map_div₀, map_natCast, map_ofNat, ← Complex.star_def,
    ← mul_assoc, ← mul_pow, neg_one_mul]

/-- Critical-line unitarity of `localRhoComplex`. -/
theorem norm_localRhoComplex_half_add_mul_I {χ : ℂˣ →ₜ* ℂˣ} (hχ : ∀ z : ℂˣ, ‖(χ z : ℂ)‖ = 1)
    (t : ℝ) : ‖localRhoComplex (twistComplexChar χ (1 / 2 + (t : ℂ) * I))‖ = 1 := by
  obtain ⟨a, k, rfl⟩ := exists_eq_complexUnitsCharacter χ
  have ha := (complexUnitsCharacter_unitary_iff a k).mp hχ
  rw [twistComplexChar_complexUnitsCharacter, localRhoComplex_complexUnitsCharacter, norm_mul,
    norm_pow, Complex.norm_I, one_pow, one_mul, norm_div,
    show 1 - (a + 2 * (1 / 2 + (t : ℂ) * I)) / 2 + (k.natAbs : ℂ) / 2 =
      conj ((a + 2 * (1 / 2 + (t : ℂ) * I)) / 2 + (k.natAbs : ℂ) / 2) by
        apply Complex.ext <;> simp [ha, map_ofNat] <;> ring,
    Gammaℂ_conj, Complex.norm_conj, Gammaℂ_def, div_self (norm_ne_zero_iff.mpr (mul_ne_zero
      (mul_ne_zero two_ne_zero (by simp [Real.pi_ne_zero]))
      (Gamma_ne_zero_of_re_pos (by simp [ha]; linarith [abs_nonneg (k : ℝ)]))))]

/-- Analyticity of `s ↦ localRhoComplex (twistComplexChar χ s)` on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_localRhoComplex_twist {χ : ℂˣ →ₜ* ℂˣ} (hχ : ∀ z : ℂˣ, ‖(χ z : ℂ)‖ = 1) :
    AnalyticOnNhd ℂ (fun s ↦ localRhoComplex (twistComplexChar χ s)) {s : ℂ | 0 < s.re} :=
  (localRhoComplex_twist_pkg hχ).1

/-- Higher-derivative vertical-line upper bound for `localRhoComplex`. -/
theorem exists_iteratedDeriv_localRhoComplex_twist_bound {χ : ℂˣ →ₜ* ℂˣ}
    (hχ : ∀ z : ℂˣ, ‖(χ z : ℂ)‖ = 1) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun s ↦ localRhoComplex (twistComplexChar χ s)) (σ + τ * I)‖ ≤
        C * |τ| ^ (2 * (σ - 1 / 2)) * (Real.log |τ|) ^ k := (localRhoComplex_twist_pkg hχ).2.1 hσ k

/-- Asymptotic vertical-line lower bound for `localRhoComplex` for arbitrary `σ : ℝ`. -/
theorem exists_norm_localRhoComplex_twist_lower_bound {χ : ℂˣ →ₜ* ℂˣ}
    (hχ : ∀ z : ℂˣ, ‖(χ z : ℂ)‖ = 1) (σ : ℝ) : ∃ T ≥ (2 : ℝ), ∃ C > 0, ∀ τ : ℝ, T ≤ |τ| →
      C * |τ| ^ (2 * (σ - 1 / 2)) ≤ ‖localRhoComplex (twistComplexChar χ (σ + τ * I))‖ :=
  (localRhoComplex_twist_pkg hχ).2.2.1 σ

/-- Full vertical-line lower bound (`2 ≤ |τ|`) for `localRhoComplex` inside `0 < σ < 1`. -/
theorem exists_norm_localRhoComplex_twist_lower_bound_of_lt_one {χ : ℂˣ →ₜ* ℂˣ}
    (hχ : ∀ z : ℂˣ, ‖(χ z : ℂ)‖ = 1) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      C * |τ| ^ (2 * (σ - 1 / 2)) ≤ ‖localRhoComplex (twistComplexChar χ (σ + τ * I))‖ :=
  (localRhoComplex_twist_pkg hχ).2.2.2 hσ hσ1
end NumberField.IdelicZeta

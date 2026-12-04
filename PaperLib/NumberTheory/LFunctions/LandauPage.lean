module

public import PaperLib.NumberTheory.Analytic.PolyaVinogradov
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.Data.Nat.GCD

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import PaperLib.NumberTheory.ExplicitPrimeBounds.ChebyshevDiff
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.Primitive
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LSeries.Quadratic.Character
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Effective Landau–Page Zero Repulsion and Non-Exceptional Character Sums

This module establishes Landau's four-character real-zero repulsion theorem for distinct primitive
quadratic Dirichlet characters, Page's effective zero-free region modulo an at-most-single
exceptional primitive quadratic character of conductor `q_ex ≤ Q`, and the resulting uniform
exponential-saving bounds for twisted Chebyshev sums `Chebyshev.psiTwist` and logarithmic prime
sums modulo non-exceptional characters up to `log Q ≤ A * √(log x)`. All proofs are under standard
Lean axioms and are completely independent of Siegel's ineffective theorem.

## Main declarations

- `DirichletCharacter.one_add_pair_quad_neg_re_logDeriv_nonneg`: the four-character
  real-axis positivity inequality
  `0 ≤ (-Re ζ'/ζ(σ)) + (-Re L'/L(σ, χ₁)) + (-Re L'/L(σ, χ₂)) + (-Re L'/L(σ, χ₁ * χ₂))`
  for quadratic characters `χ₁, χ₂` and real `σ > 1`.
- `DirichletCharacter.exists_landau_real_zero_repulsion`: Landau's effective zero repulsion
  `min β₁ β₂ < 1 - c / (log (q₁ * q₂) + 2)` for real zeros `β₁, β₂` of distinct primitive
  nonprincipal quadratic characters `χ₁, χ₂`.
- `DirichletCharacter.exists_page_zeroFree_region`: Page's effective zero-free region for all
  nonprincipal characters of level `q ≤ Q` whose primitive character differs from at most one
  exceptional primitive quadratic character `(q_ex, ψ_ex)`.
- `DirichletCharacter.exists_page_psiTwist_exp_bound` and
  `DirichletCharacter.exists_page_primeSum_exp_bound`: uniform exponential-saving bounds
  `O(x * exp (-c * √(log x)))` for `Chebyshev.psiTwist χ x` and
  `∑ p ≤ x, χ(p) log p` over all non-exceptional nonprincipal characters of level `q ≤ Q` with
  `log Q ≤ A * √(log x)`.
- `DirichletCharacter.quadraticChar_modThree_pos_of_pos`,
  `DirichletCharacter.quadraticChar_modThree_witness`,
  `DirichletCharacter.distinct_primitive_quadratic_witnesses`,
  `DirichletCharacter.eq_one_of_level_lt_three`,
  `DirichletCharacter.landau_repulsion_distinctness_sharpness`: non-vacuity witnesses at
  levels `3` and `5`, level sharpness for `q < 3`, and distinctness sharpness showing that
  dropping distinctness in Landau repulsion produces `χ.mul χ = 1` with a pole at `s = 1`.
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Topology
open MeasureTheory.PolynomialSiegelWalfisz
open scoped LSeries.notation

namespace DirichletCharacter

/-! ### Section 1: Four-Character Real-Axis Positivity Inequality -/

/-- For quadratic Dirichlet characters `χ₁` and `χ₂` and any real `σ > 1`,
`0 ≤ (-Re ζ'/ζ(σ)) + (-Re L'/L(σ, χ₁)) + (-Re L'/L(σ, χ₂)) + (-Re L'/L(σ, χ₁ * χ₂))`. -/
theorem one_add_pair_quad_neg_re_logDeriv_nonneg {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hχ₁ : χ₁.IsQuadratic) (hχ₂ : χ₂.IsQuadratic) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv riemannZeta σ).re + (-logDeriv χ₁.LFunction σ).re +
      (-logDeriv χ₂.LFunction σ).re + (-logDeriv (χ₁.mul χ₂).LFunction σ).re := by
  have h1 : 1 < (σ : ℂ).re := by simpa using hσ
  have hsζ : -logDeriv riemannZeta σ =
      LSeries (fun n ↦ (vonMangoldt n : ℂ)) σ :=
    neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt h1
  have hsχ₁ : -logDeriv χ₁.LFunction σ = LSeries (↗χ₁ * ↗Λ) σ := by
    rw [χ₁.logDeriv_LFunction_eq_neg_LSeries h1, neg_neg]
  have hsχ₂ : -logDeriv χ₂.LFunction σ = LSeries (↗χ₂ * ↗Λ) σ := by
    rw [χ₂.logDeriv_LFunction_eq_neg_LSeries h1, neg_neg]
  have hsχ₁₂ : -logDeriv (χ₁.mul χ₂).LFunction σ = LSeries (↗(χ₁.mul χ₂) * ↗Λ) σ := by
    rw [(χ₁.mul χ₂).logDeriv_LFunction_eq_neg_LSeries h1, neg_neg]
  rw [hsζ, hsχ₁, hsχ₂, hsχ₁₂]
  have hs_vM : LSeriesSummable (fun n ↦ (vonMangoldt n : ℂ)) σ :=
    LSeriesSummable_vonMangoldt h1
  have hχ₁_sum := LSeriesSummable_twist_vonMangoldt χ₁ h1
  have hχ₂_sum := LSeriesSummable_twist_vonMangoldt χ₂ h1
  have hχ₁₂_sum := LSeriesSummable_twist_vonMangoldt (χ₁.mul χ₂) h1
  have hsum0 : Summable fun n ↦
      (LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) σ n).re :=
    (Complex.hasSum_re hs_vM.hasSum).summable
  have hsum1 : Summable fun n ↦ (LSeries.term (↗χ₁ * ↗Λ) σ n).re :=
    (Complex.hasSum_re hχ₁_sum.hasSum).summable
  have hsum2 : Summable fun n ↦ (LSeries.term (↗χ₂ * ↗Λ) σ n).re :=
    (Complex.hasSum_re hχ₂_sum.hasSum).summable
  have hsum3 : Summable fun n ↦ (LSeries.term (↗(χ₁.mul χ₂) * ↗Λ) σ n).re :=
    (Complex.hasSum_re hχ₁₂_sum.hasSum).summable
  rw [LSeries, LSeries, LSeries, LSeries,
    Complex.re_tsum hs_vM, Complex.re_tsum hχ₁_sum, Complex.re_tsum hχ₂_sum,
    Complex.re_tsum hχ₁₂_sum,
    ← hsum0.tsum_add hsum1, ← (hsum0.add hsum1).tsum_add hsum2,
    ← ((hsum0.add hsum1).add hsum2).tsum_add hsum3]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hpow_σ : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
    have hmul_re : ((χ₁.mul χ₂) n).re = (χ₁ n).re * (χ₂ n).re := by
      have him1 : (χ₁ n).im = 0 := by rcases hχ₁ n with h | h | h <;> simp [h]
      have him2 : (χ₂ n).im = 0 := by rcases hχ₂ n with h | h | h <;> simp [h]
      rw [mul_natCast, Complex.mul_re, him1, him2, mul_zero, sub_zero]
    have hnn1 : 0 ≤ 1 + (χ₁ n).re := by rcases hχ₁ n with h | h | h <;> simp [h]
    have hnn2 : 0 ≤ 1 + (χ₂ n).re := by rcases hχ₂ n with h | h | h <;> simp [h]
    rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0,
      LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0,
      Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hpow_σ,
      Complex.div_ofReal_re, Complex.div_ofReal_re,
      Complex.div_ofReal_re, Complex.div_ofReal_re,
      Complex.ofReal_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal,
      Complex.re_mul_ofReal, hmul_re]
    have heq : vonMangoldt n / (n : ℝ) ^ σ +
        (χ₁ n).re * vonMangoldt n / (n : ℝ) ^ σ +
        (χ₂ n).re * vonMangoldt n / (n : ℝ) ^ σ +
        (χ₁ n).re * (χ₂ n).re * vonMangoldt n / (n : ℝ) ^ σ =
        (1 + (χ₁ n).re) * (1 + (χ₂ n).re) * (vonMangoldt n / (n : ℝ) ^ σ) := by ring
    rw [heq]
    exact mul_nonneg (mul_nonneg hnn1 hnn2)
      (div_nonneg vonMangoldt_nonneg (by positivity))

/-! ### Section 2: Landau Real-Zero Repulsion -/

private lemma log_twelve_le_three : Real.log 12 ≤ 3 := by
  have he := Real.exp_one_gt_d9
  have h3 : (2.718 : ℝ) ^ 3 ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 3
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr
    (by linarith [show (12 : ℝ) ≤ (2.718 : ℝ) ^ 3 by norm_num])

private lemma contradiction_of_quad_linear {α β γ K lg : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hK : 1 ≤ K) (hlg : 1 ≤ lg)
    (hK_big : (β + γ) / α < K)
    (hmain : 0 ≤ -α * (K ^ 2 * lg) + β * lg + γ * K) : False := by
  have h1 : α * K ^ 2 * lg ≤ β * lg + γ * K := by linarith
  have h2diff : (β + γ) * (K * lg) - (β * lg + γ * K) =
      β * lg * (K - 1) + γ * K * (lg - 1) := by ring
  have h2nn : 0 ≤ β * lg * (K - 1) + γ * K * (lg - 1) := by
    have hK1 : 0 ≤ K - 1 := by linarith
    have hlg1 : 0 ≤ lg - 1 := by linarith
    positivity
  have h2 : β * lg + γ * K ≤ (β + γ) * (K * lg) := by linarith
  have hlt : β + γ < α * K := by
    have h := (div_lt_iff₀ hα).mp hK_big
    linarith
  have hpos : 0 < K * lg := by positivity
  have h3 : (β + γ) * (K * lg) < α * K ^ 2 * lg := by
    have := mul_lt_mul_of_pos_right hlt hpos
    linarith
  linarith

private lemma log_ratio_le_three_lg_add_two_K {a B K : ℝ}
    (ha0 : 0 < a) (hB : 1 ≤ B) (hK : 1 ≤ K) (hale : a ≤ 12 * B) :
    Real.log (a / (1 / (K ^ 2 * (Real.log B + 2)))) ≤ 3 * (Real.log B + 2) + 2 * K := by
  let lg : ℝ := Real.log B + 2
  have hlg_ge2 : 2 ≤ lg := by
    have : 0 ≤ Real.log B := Real.log_nonneg hB
    dsimp only [lg]; linarith
  have hlg_log : Real.log lg ≤ lg := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hK_log : Real.log (K ^ 2) ≤ 2 * K := by
    rw [Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < K)]
  have hle : a / (1 / (K ^ 2 * lg)) ≤ ((12 * B) * K ^ 2) * lg := by
    rw [div_div_eq_mul_div, div_one]
    have hmul : a * (K ^ 2 * lg) ≤ (12 * B) * (K ^ 2 * lg) :=
      mul_le_mul_of_nonneg_right hale (by positivity)
    linarith
  calc
    Real.log (a / (1 / (K ^ 2 * lg)))
      ≤ Real.log (((12 * B) * K ^ 2) * lg) := Real.log_le_log (by positivity) hle
    _ = Real.log 12 + Real.log B + Real.log (K ^ 2) + Real.log lg := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    _ ≤ 3 + (lg - 2) + 2 * K + lg := by linarith [log_twelve_le_three]
    _ ≤ 3 * lg + 2 * K := by linarith

private lemma neg_re_logDeriv_LFunction_le_of_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, ρ ∈ closedBall ((1 + η : ℝ) : ℂ) (1 / 4) ∧ χ.LFunction ρ = 0) :
    (-logDeriv χ.LFunction ((1 + η : ℝ) : ℂ)).re ≤
      100 * Real.log (12 * (q : ℝ) / η) -
        ∑ ρ ∈ T, ((((1 + η : ℝ) : ℂ) - ρ)⁻¹).re := by
  let s₀ : ℂ := ((1 + η : ℝ) : ℂ)
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = 0 := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hs₀_ne : χ.LFunction s₀ ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs₀_gt1.le
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hinv_s₀ : ‖(χ.LFunction s₀)⁻¹‖ ≤ 2 / η := by
    have hbd := norm_inv_LFunction_le χ hs₀_gt1
    rw [hs₀_re, add_sub_cancel_left] at hbd
    have h2le : (2 : ℝ) ≤ η⁻¹ := by rw [le_inv_comm₀ zero_lt_two hη0]; linarith
    calc
      ‖(χ.LFunction s₀)⁻¹‖ ≤ η⁻¹ + 2 := hbd
      _ ≤ η⁻¹ + η⁻¹ := by linarith
      _ = 2 / η := by ring
  let M : ℝ := Real.log (12 * (q : ℝ) / η)
  have hM_pos : 0 < M := by
    have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hgt1 : 1 < 12 * (q : ℝ) / η := by rw [one_lt_div hη0]; nlinarith
    exact Real.log_pos hgt1
  have hbd : ∀ z ∈ closedBall s₀ (1 / 2), ‖χ.LFunction z‖ ≤ Real.exp M * ‖χ.LFunction s₀‖ := by
    intro z hz
    have hdz : ‖z - s₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hz_re : 1 / 2 ≤ z.re := by
      have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_re, hs₀_re] at this
      linarith [(abs_le.mp this).1]
    have hz_re_hi : z.re ≤ 2 := by
      have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_re, hs₀_re] at this
      linarith [(abs_le.mp this).2]
    have hz_im : |z.im| ≤ 1 / 2 := by
      have := (Complex.abs_im_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_im, hs₀_im, sub_zero] at this
      exact this
    have hzn : ‖z‖ ≤ 3 := by
      calc
        ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 2 + 1 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
        _ ≤ 3 := by norm_num
    have hL_le : ‖χ.LFunction z‖ ≤ 6 * (q : ℝ) := by
      have h1 := χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < z.re)
      refine h1.trans ?_
      rw [div_le_iff₀ (by linarith : 0 < z.re)]
      nlinarith
    have hM_exp : Real.exp M = 12 * (q : ℝ) / η := Real.exp_log (by positivity)
    rw [hM_exp]
    have hpos_s₀ : 0 < ‖χ.LFunction s₀‖ := norm_pos_iff.mpr hs₀_ne
    rw [← div_le_iff₀ hpos_s₀, div_eq_mul_inv, ← norm_inv]
    calc
      ‖χ.LFunction z‖ * ‖(χ.LFunction s₀)⁻¹‖
        ≤ (6 * (q : ℝ)) * (2 / η) := mul_le_mul hL_le hinv_s₀ (norm_nonneg _) (by positivity)
      _ = 12 * (q : ℝ) / η := by ring
  have hre_zeros : ∀ ρ ∈ closedBall s₀ ((1 / 2 : ℝ) / 2), χ.LFunction ρ = 0 → ρ.re ≤ s₀.re := by
    intro ρ _ hρ0
    by_contra hgt
    push Not at hgt
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (hs₀_gt1.trans hgt).le hρ0
  have hT' : ∀ ρ ∈ T, ρ ∈ closedBall s₀ ((1 / 2 : ℝ) / 2) ∧ χ.LFunction ρ = 0 := by
    intro ρ hρ
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
    exact hT ρ hρ
  have hlandau := neg_re_logDeriv_le_sub_sum_of_re_le (R := 1 / 2) (by norm_num) hM_pos
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
      |>.mono (Set.subset_univ _))
    hs₀_ne hbd hre_zeros T hT'
  have h50 : 50 * M / (1 / 2) = 100 * Real.log (12 * (q : ℝ) / η) := by
    dsimp only [M]; ring
  rw [h50] at hlandau
  simpa [s₀] using hlandau

private lemma neg_re_logDeriv_real_zero_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {B K η β : ℝ}
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hqB : (q : ℝ) ≤ B)
    (hη_def : η = 1 / (K ^ 2 * (Real.log B + 2))) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hβ0 : χ.LFunction (β : ℂ) = 0) (h1sub_le : 1 - β ≤ η / 10) :
    (-logDeriv χ.LFunction ((1 + η : ℝ) : ℂ)).re ≤
      100 * (3 * (Real.log B + 2) + 2 * K) - 10 / (11 * η) := by
  have hβ1 : β < 1 := by
    by_contra h
    push Not at h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hβ0
  have hball : (β : ℂ) ∈ closedBall ((1 + η : ℝ) : ℂ) (1 / 4) := by
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith
  have hL := neg_re_logDeriv_LFunction_le_of_zero hχ hη0 hη1 {(β : ℂ)}
    (fun ρ hρ ↦ by rw [Finset.mem_singleton.mp hρ]; exact ⟨hball, hβ0⟩)
  simp only [Finset.sum_singleton] at hL
  have hpole : ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re = (η + (1 - β))⁻¹ := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
    ring_nf
  have hpole_ge : 10 / (11 * η) ≤ (η + (1 - β))⁻¹ := by
    have hpos : 0 < η + (1 - β) := by linarith
    rw [div_le_iff₀ (by positivity)]
    have hdiv := (le_div_iff₀ hpos).mpr (by linarith : (10 / 11 : ℝ) * (η + (1 - β)) ≤ η)
    calc
      (10 : ℝ) ≤ 11 * (η / (η + (1 - β))) := by linarith
      _ = (η + (1 - β))⁻¹ * (11 * η) := by ring
  have hlog : Real.log (12 * (q : ℝ) / η) ≤ 3 * (Real.log B + 2) + 2 * K := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    rw [hη_def]
    exact log_ratio_le_three_lg_add_two_K (by positivity) hB hK (by nlinarith)
  rw [hpole] at hL
  linarith

/-- **Landau's effective real-zero repulsion theorem.**
There exists an absolute effective constant `c > 0` such that any two distinct primitive
nonprincipal quadratic Dirichlet characters `χ₁` (mod `q₁`) and `χ₂` (mod `q₂`) with real zeros
`β₁` and `β₂` satisfy `min β₁ β₂ < 1 - c / (log (q₁ * q₂) + 2)`. -/
theorem exists_landau_real_zero_repulsion :
    ∃ c : ℝ, 0 < c ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
      (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
      χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ≠ 1 → χ₂ ≠ 1 →
      χ₁.IsQuadratic → χ₂.IsQuadratic →
      (¬ ∃ h : q₁ = q₂, h ▸ χ₁ = χ₂) →
      ∀ (β₁ β₂ : ℝ), χ₁.LFunction (β₁ : ℂ) = 0 → χ₂.LFunction (β₂ : ℂ) = 0 →
        min β₁ β₂ < 1 - c / (Real.log ((q₁ : ℝ) * q₂) + 2) := by
  obtain ⟨Cζ, hCζ⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  let M₀ : ℝ := max Cζ 0
  have hM0_nn : 0 ≤ M₀ := le_max_right _ _
  let K : ℝ := max (100000 + 20 * M₀) 64
  have hK_ge64 : 64 ≤ K := le_max_right _ _
  have hK_big0 : 100000 + 20 * M₀ ≤ K := le_max_left _ _
  let c : ℝ := 1 / (10 * K ^ 2)
  refine ⟨c, by positivity, fun q₁ q₂ _ _ χ₁ χ₂ hprim₁ hprim₂ hχ₁ hχ₂ hquad₁ hquad₂
      hdistinct β₁ β₂ hβ₁ hβ₂ ↦ ?_⟩
  by_contra hge
  push Not at hge
  have h1q₁ : (1 : ℝ) ≤ q₁ := by exact_mod_cast NeZero.pos q₁
  have h1q₂ : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.pos q₂
  let B : ℝ := (q₁ : ℝ) * q₂
  have hB1 : 1 ≤ B := by dsimp only [B]; nlinarith
  let lg : ℝ := Real.log B + 2
  have hlg_ge2 : 2 ≤ lg := by
    have : 0 ≤ Real.log B := Real.log_nonneg hB1
    dsimp only [lg]; linarith
  let η : ℝ := 1 / (K ^ 2 * lg)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 16 := by
    dsimp only [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hη_div10 : c / lg = η / 10 := by dsimp only [c, η]; field_simp
  have h1sub₁ : 1 - β₁ ≤ η / 10 := by linarith [min_le_left β₁ β₂]
  have h1sub₂ : 1 - β₂ ≤ η / 10 := by linarith [min_le_right β₁ β₂]
  have hχ₁₂_ne : χ₁.mul χ₂ ≠ 1 :=
    (IsPrimitive.mul_eq_one_iff hprim₁ hprim₂ hquad₂).not.mpr hdistinct
  have hpair := one_add_pair_quad_neg_re_logDeriv_nonneg hquad₁ hquad₂
    (by linarith : 1 < 1 + η)
  have hζ_term : (-logDeriv riemannZeta (1 + η : ℝ)).re ≤ η⁻¹ + M₀ := by
    have hbd := hCζ η hη_pos (by linarith)
    have hre := (Complex.abs_re_le_norm _).trans hbd
    rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
    have hcast : ((1 + η : ℝ) : ℂ) = 1 + (η : ℂ) := by push_cast; ring
    rw [hcast]
    linarith [le_abs_self ((-logDeriv riemannZeta (1 + (η : ℂ))).re - η⁻¹), le_max_left Cζ 0]
  have hq₁B : (q₁ : ℝ) ≤ B := le_mul_of_one_le_right (by positivity) h1q₂
  have hq₂B : (q₂ : ℝ) ≤ B := le_mul_of_one_le_left (by positivity) h1q₁
  have hL₁ := neg_re_logDeriv_real_zero_le hχ₁ hB1 (by linarith) hq₁B rfl hη_pos hη_le hβ₁ h1sub₁
  have hL₂ := neg_re_logDeriv_real_zero_le hχ₂ hB1 (by linarith) hq₂B rfl hη_pos hη_le hβ₂ h1sub₂
  have hL₁₂ := neg_re_logDeriv_LFunction_le_of_zero hχ₁₂_ne hη_pos hη_le ∅ (by simp)
  simp only [Finset.sum_empty, sub_zero] at hL₁₂
  have hlcm_le : (Nat.lcm q₁ q₂ : ℝ) ≤ B := by
    have hdvd : Nat.lcm q₁ q₂ ∣ q₁ * q₂ := Nat.lcm_dvd (dvd_mul_right q₁ q₂) (dvd_mul_left q₂ q₁)
    have hnat : Nat.lcm q₁ q₂ ≤ q₁ * q₂ :=
      Nat.le_of_dvd (mul_pos (NeZero.pos q₁) (NeZero.pos q₂)) hdvd
    exact (Nat.cast_le (α := ℝ)).mpr hnat |>.trans_eq (by push_cast; rfl)
  have hlcm_pos : (0 : ℝ) < Nat.lcm q₁ q₂ :=
    Nat.cast_pos.mpr (Nat.lcm_pos (NeZero.pos q₁) (NeZero.pos q₂))
  have hlog₁₂ : Real.log (12 * (Nat.lcm q₁ q₂ : ℝ) / η) ≤ 3 * lg + 2 * K :=
    log_ratio_le_three_lg_add_two_K (by positivity) hB1 (by linarith) (by nlinarith)
  have hinv_eq : η⁻¹ = K ^ 2 * lg := by dsimp only [η]; simp
  have hmain : 0 ≤ -(1 / 2 : ℝ) * (K ^ 2 * lg) + (900 + M₀) * lg + 600 * K := by
    have hring : (η⁻¹ + M₀) + (100 * (3 * lg + 2 * K) - 10 / (11 * η)) +
        (100 * (3 * lg + 2 * K) - 10 / (11 * η)) + 100 * (3 * lg + 2 * K) =
        (1 - 20 / 11) * η⁻¹ + M₀ + 900 * lg + 600 * K := by
      field_simp; ring
    have hcoeff : (1 - 20 / 11 : ℝ) ≤ -(1 / 2 : ℝ) := by norm_num
    have hterm_le : (1 - 20 / 11) * η⁻¹ ≤ -(1 / 2 : ℝ) * η⁻¹ :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hM0_le : M₀ ≤ M₀ * lg := le_mul_of_one_le_right hM0_nn (by linarith)
    rw [← hinv_eq]
    linarith only [hpair, hζ_term, hL₁, hL₂, hL₁₂, hlog₁₂, hring, hterm_le, hM0_le]
  have hK_big : (900 + M₀ + 600) / (1 / 2 : ℝ) < K := by linarith
  exact contradiction_of_quad_linear (by norm_num) (by positivity) (by norm_num)
    (by linarith) (by linarith) hK_big hmain

/-! ### Section 3: Page's Effective Zero-Free Region -/

private lemma quadraticChar_modPrime_props {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    let χ : DirichletCharacter ℂ p :=
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.IsQuadratic := by
  have hp_nz : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hchar : ringChar ℂ ≠ 2 := by rw [ringChar.eq_zero]; decide
  let χ : DirichletCharacter ℂ p :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hprim : χ.IsPrimitive := by
    rw [isPrimitive_def]
    have hcond := conductor_changeLevel_quadraticChar (R := ℂ) hchar hp2 (dvd_refl p)
    simpa [DirichletCharacter.changeLevel_self] using hcond
  have hne1 : χ ≠ 1 := quadraticChar_ringHomComp_ne_one (R := ℂ) hchar hp2
  have hquad : χ.IsQuadratic :=
    (isQuadratic_iff_eq_one_or_eq_quadraticChar χ).mpr (Or.inr rfl)
  exact ⟨hprim, hne1, hquad⟩

/-- **Page's effective zero-free region.**
There exists an absolute effective constant `c > 0` such that for every `Q ≥ 1`, there is a
primitive nonprincipal quadratic character `(q_ex, ψ_ex)` (`q_ex ≤ Q` whenever `3 ≤ Q`) such that
every nonprincipal Dirichlet character `χ` of level `q ≤ Q` whose primitive character differs from
`ψ_ex` has no zeros in `1 - c / (log (Q * (|Im s| + 3)) + 2) ≤ Re s`. -/
theorem exists_page_zeroFree_region :
    ∃ c : ℝ, 0 < c ∧ ∀ (Q : ℕ), 1 ≤ Q →
      ∃ (q_ex : ℕ) (_ : NeZero q_ex) (ψ_ex : DirichletCharacter ℂ q_ex),
        ψ_ex.IsPrimitive ∧ ψ_ex ≠ 1 ∧ ψ_ex.IsQuadratic ∧ (3 ≤ Q → q_ex ≤ Q) ∧
        ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          (¬ ∃ h : χ.conductor = q_ex, h ▸ χ.primitiveCharacter = ψ_ex) →
          ∀ s : ℂ, 1 - c / (Real.log ((Q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re →
            χ.LFunction s ≠ 0 := by
  classical
  obtain ⟨c_VP, hc_VP_pos, hVP⟩ := exists_LFunction_zeroFree_region
  obtain ⟨c_L, hc_L_pos, hL⟩ := exists_landau_real_zero_repulsion
  let c : ℝ := min c_VP (min (c_L / 2) (1 / 2))
  have hc_pos : 0 < c := lt_min hc_VP_pos (lt_min (by positivity) (by norm_num))
  have hc_VP : c ≤ c_VP := min_le_left _ _
  have hc_L : c ≤ c_L / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_half : c ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc_pos, fun Q hQ ↦ ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hVP_step : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      q ≤ Q → χ ≠ 1 → ∀ s : ℂ,
      1 - c / (Real.log ((Q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re →
      (¬ χ.IsQuadratic ∨ s.im ≠ 0) → χ.LFunction s ≠ 0 := by
    intro q _ χ hqQ hχ s hs hcond
    refine hVP q χ hχ s ?_ hcond
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have him3 : 0 < |s.im| + 3 := by linarith [abs_nonneg s.im]
    have him3_ge : 3 ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
    have h1q : (1 : ℝ) ≤ (q : ℝ) * (|s.im| + 3) := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      nlinarith
    have hlog_le : Real.log ((q : ℝ) * (|s.im| + 3)) + 2 ≤
        Real.log ((Q : ℝ) * (|s.im| + 3)) + 2 := by
      have hlog : Real.log ((q : ℝ) * (|s.im| + 3)) ≤ Real.log ((Q : ℝ) * (|s.im| + 3)) :=
        Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) him3.le)
      linarith
    have hlog_q_pos : 0 < Real.log ((q : ℝ) * (|s.im| + 3)) + 2 := by
      linarith [Real.log_nonneg h1q]
    have hdiv : c / (Real.log ((Q : ℝ) * (|s.im| + 3)) + 2) ≤
        c_VP / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2) :=
      div_le_div₀ hc_VP_pos.le hc_VP hlog_q_pos hlog_le
    linarith
  let ExCond : Prop := ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁),
    q₁ ≤ Q ∧ χ₁.IsPrimitive ∧ χ₁ ≠ 1 ∧ χ₁.IsQuadratic ∧
      ∃ β : ℝ, 1 - c / (Real.log ((Q : ℝ) * 3) + 2) ≤ β ∧ χ₁.LFunction (β : ℂ) = 0
  have him_zero_prim : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      q ≤ Q → χ ≠ 1 → χ.IsQuadratic → ∀ s : ℂ,
      1 - c / (Real.log ((Q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re → s.im = 0 →
      χ.LFunction s = 0 →
      let q₂ : ℕ := χ.conductor
      let _ : NeZero q₂ := ⟨χ.conductor_ne_zero⟩
      let χ₂ : DirichletCharacter ℂ q₂ := χ.primitiveCharacter
      q₂ ≤ Q ∧ χ₂.IsPrimitive ∧ χ₂ ≠ 1 ∧ χ₂.IsQuadratic ∧
        1 - c / (Real.log ((Q : ℝ) * 3) + 2) ≤ s.re ∧ χ₂.LFunction (s.re : ℂ) = 0 := by
    intro q _ χ hqQ hχ hquad s hs him hLs
    let q₂ : ℕ := χ.conductor
    have hq₂_nz : NeZero q₂ := ⟨χ.conductor_ne_zero⟩
    let χ₂ : DirichletCharacter ℂ q₂ := χ.primitiveCharacter
    have hq₂_le : q₂ ≤ Q := (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level).trans hqQ
    have hχ₂_prim : χ₂.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hχ₂_ne1 : χ₂ ≠ 1 := by
      intro h1
      apply hχ
      rw [← χ.changeLevel_primitiveCharacter]
      change changeLevel χ.conductor_dvd_level χ₂ = 1
      rw [h1, changeLevel_one]
    have hχ₂_quad : χ₂.IsQuadratic := by
      rw [← isQuadratic_changeLevel_iff χ.conductor_dvd_level]
      change (changeLevel χ.conductor_dvd_level χ₂).IsQuadratic
      rwa [χ.changeLevel_primitiveCharacter]
    have hlog3_ge2 : 2 ≤ Real.log ((Q : ℝ) * 3) + 2 := by
      have : 0 ≤ Real.log ((Q : ℝ) * 3) := Real.log_nonneg (by linarith)
      linarith
    have hs_re_pos : 0 < s.re := by
      have hdiv : c / (Real.log ((Q : ℝ) * 3) + 2) ≤ (1 / 2) / 2 :=
        div_le_div₀ (by norm_num) hc_half (by norm_num) hlog3_ge2
      have hs' : 1 - c / (Real.log ((Q : ℝ) * 3) + 2) ≤ s.re := by
        simpa [him] using hs
      linarith
    have hχ₂_zero : χ₂.LFunction (s.re : ℂ) = 0 := by
      have hs_eq : (s.re : ℂ) = s := Complex.ext rfl (by simp [him])
      rw [hs_eq]
      refine (LFunction_changeLevel_eq_zero_iff χ₂ χ.conductor_dvd_level hs_re_pos
        (Or.inl hχ₂_ne1)).mp ?_
      change (changeLevel χ.conductor_dvd_level χ.primitiveCharacter).LFunction s = 0
      rwa [χ.changeLevel_primitiveCharacter]
    exact ⟨hq₂_le, hχ₂_prim, hχ₂_ne1, hχ₂_quad, by simpa [him] using hs, hχ₂_zero⟩
  by_cases hEx : ExCond
  · obtain ⟨q_ex, hq_ex_nz, ψ_ex, hq_ex_le, hψ_prim, hψ_ne1, hψ_quad, β_ex, hβ_ge, hβ_zero⟩ := hEx
    refine ⟨q_ex, hq_ex_nz, ψ_ex, hψ_prim, hψ_ne1, hψ_quad, fun _ ↦ hq_ex_le, ?_⟩
    intro q _ hqQ χ hχ hnot_ex s hs hLs
    by_cases hcond : ¬ χ.IsQuadratic ∨ s.im ≠ 0
    · exact hVP_step χ hqQ hχ s hs hcond hLs
    · push Not at hcond
      obtain ⟨hq₂_le, hχ₂_prim, hχ₂_ne1, hχ₂_quad, hs_ge, hχ₂_zero⟩ :=
        him_zero_prim χ hqQ hχ hcond.1 s hs hcond.2 hLs
      have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      have hrep := hL q_ex χ.conductor ψ_ex χ.primitiveCharacter hψ_prim hχ₂_prim
        hψ_ne1 hχ₂_ne1 hψ_quad hχ₂_quad
        (fun ⟨h, he⟩ ↦ hnot_ex ⟨h.symm, by subst h; simpa using he.symm⟩)
        β_ex s.re hβ_zero hχ₂_zero
      have hq_ex_pos : (0 : ℝ) < q_ex := Nat.cast_pos.mpr (NeZero.pos q_ex)
      have hq₂_pos : (0 : ℝ) < χ.conductor :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      have hprod_le : (q_ex : ℝ) * (χ.conductor : ℝ) ≤ ((Q : ℝ) * 3) ^ 2 := by
        have h1 : (q_ex : ℝ) ≤ (Q : ℝ) * 3 := by
          have : (q_ex : ℝ) ≤ Q := by exact_mod_cast hq_ex_le
          linarith
        have h2 : (χ.conductor : ℝ) ≤ (Q : ℝ) * 3 := by
          have : (χ.conductor : ℝ) ≤ Q := by exact_mod_cast hq₂_le
          linarith
        nlinarith
      have hlog_cmp : Real.log ((q_ex : ℝ) * (χ.conductor : ℝ)) + 2 ≤
          2 * (Real.log ((Q : ℝ) * 3) + 2) := by
        have h1 : Real.log ((q_ex : ℝ) * (χ.conductor : ℝ)) ≤ Real.log (((Q : ℝ) * 3) ^ 2) :=
          Real.log_le_log (by positivity) hprod_le
        rw [Real.log_pow] at h1
        push_cast at h1
        linarith
      have hlog_q_pos : 0 < Real.log ((q_ex : ℝ) * (χ.conductor : ℝ)) + 2 := by
        have h1q : (1 : ℝ) ≤ (q_ex : ℝ) * (χ.conductor : ℝ) := by
          have h1 : (1 : ℝ) ≤ q_ex := by exact_mod_cast NeZero.pos q_ex
          have h2 : (1 : ℝ) ≤ χ.conductor := by
            exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
          nlinarith
        linarith [Real.log_nonneg h1q]
      have hc_div : c / (Real.log ((Q : ℝ) * 3) + 2) ≤
          c_L / (Real.log ((q_ex : ℝ) * (χ.conductor : ℝ)) + 2) := by
        calc
          c / (Real.log ((Q : ℝ) * 3) + 2)
            ≤ (c_L / 2) / (Real.log ((Q : ℝ) * 3) + 2) := by
                refine div_le_div_of_nonneg_right hc_L ?_
                have : 0 ≤ Real.log ((Q : ℝ) * 3) := Real.log_nonneg (by linarith)
                linarith
          _ = c_L / (2 * (Real.log ((Q : ℝ) * 3) + 2)) := by rw [div_div]
          _ ≤ c_L / (Real.log ((q_ex : ℝ) * (χ.conductor : ℝ)) + 2) :=
                div_le_div_of_nonneg_left hc_L_pos.le hlog_q_pos hlog_cmp
      have hmin_ge : 1 - c / (Real.log ((Q : ℝ) * 3) + 2) ≤ min β_ex s.re :=
        le_min hβ_ge hs_ge
      linarith
  · have h3pr : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨hψ_prim, hψ_ne1, hψ_quad⟩ := quadraticChar_modPrime_props (p := 3) (by decide)
    refine ⟨3, ⟨by decide⟩, (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ),
      hψ_prim, hψ_ne1, hψ_quad, fun h3Q ↦ h3Q, ?_⟩
    intro q _ hqQ χ hχ _ s hs hLs
    by_cases hcond : ¬ χ.IsQuadratic ∨ s.im ≠ 0
    · exact hVP_step χ hqQ hχ s hs hcond hLs
    · push Not at hcond
      obtain ⟨hq₂_le, hχ₂_prim, hχ₂_ne1, hχ₂_quad, hs_ge, hχ₂_zero⟩ :=
        him_zero_prim χ hqQ hχ hcond.1 s hs hcond.2 hLs
      exact hEx ⟨χ.conductor, ⟨χ.conductor_ne_zero⟩, χ.primitiveCharacter,
        hq₂_le, hχ₂_prim, hχ₂_ne1, hχ₂_quad, s.re, hs_ge, hχ₂_zero⟩

/-! ### Section 4: Uniform Exponential Character Sum Bounds -/

private lemma norm_psiTwist_le_mul_log {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 1 ≤ x) : ‖Chebyshev.psiTwist χ x‖ ≤ x * Real.log x := by
  rw [Chebyshev.psiTwist_def]
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  calc
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖
      ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, ‖(vonMangoldt n : ℂ) * χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt n := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one n)
    _ ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, Real.log x := Finset.sum_le_sum fun n hn ↦ by
        have hn1 : 1 ≤ n := (mem_Ioc.mp hn).1
        have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans
          (Nat.floor_le (by linarith))
        exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) hnx)
    _ = (⌊x⌋₊ : ℝ) * Real.log x := by simp
    _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) hlog_nn

private lemma log_div_r_mul_inv_r_le_page {C_r M A c₀ u : ℝ}
    (hC_r : 0 < C_r) (hM : 0 < M) (hA : 0 < A) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hu4 : 4 ≤ u) (hlogM : Real.log M + 2 ≤ (2 * A + 2) * Real.sqrt u) :
    C_r * (Real.log (M / (c₀ / Real.sqrt u)) + 1) / (c₀ / Real.sqrt u) ≤
      (C_r * (2 * A + 4) / c₀ ^ 2) * u ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < c₀ / Real.sqrt u := div_pos hc₀ hsqrt_pos
  have hsq_le : Real.sqrt u ≤ u := by
    have : Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have hlogr := neg_log_div_sqrt_le hc₀ hc₀_le hu4
  have hM_le : Real.log M + 1 ≤ (2 * A + 2) * u / c₀ := by
    have h1 : (2 * A + 2) * Real.sqrt u ≤ (2 * A + 2) * u :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have h2 : (2 * A + 2) * u ≤ (2 * A + 2) * u / c₀ :=
      le_div_self (by positivity) hc₀ hc₀_le
    linarith
  have hlog_bd : Real.log (M / (c₀ / Real.sqrt u)) + 1 ≤ (2 * A + 4) * u / c₀ := by
    rw [Real.log_div hM.ne' hr_pos.ne']
    have heq : (2 * A + 2) * u / c₀ + 2 * u / c₀ = (2 * A + 4) * u / c₀ := by ring
    linarith
  have hsq_mul : u * Real.sqrt u ≤ u ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hsq_le (by linarith)
  calc
    C_r * (Real.log (M / (c₀ / Real.sqrt u)) + 1) / (c₀ / Real.sqrt u)
      ≤ C_r * ((2 * A + 4) * u / c₀) / (c₀ / Real.sqrt u) := by gcongr
    _ = (C_r * (2 * A + 4) / c₀ ^ 2) * (u * Real.sqrt u) := by field_simp
    _ ≤ (C_r * (2 * A + 4) / c₀ ^ 2) * u ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_mul (by positivity)

/-- **Page's uniform exponential bound for twisted Chebyshev sums `Chebyshev.psiTwist`.**
For every `A > 0`, there exist effective constants `C, c > 0` such that for every `Q ≥ 1`, there
is an at-most-single exceptional primitive quadratic character `(q_ex, ψ_ex)` (`q_ex ≤ Q` whenever
`3 ≤ Q`) such that every nonprincipal character `χ` modulo `q ≤ Q` whose primitive character
differs from `ψ_ex` satisfies `‖ψ(x, χ)‖ ≤ C x exp(-c √(log x))` whenever `x ≥ 3` and
`log Q ≤ A √(log x)`. -/
theorem exists_page_psiTwist_exp_bound (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (Q : ℕ), 1 ≤ Q →
      ∃ (q_ex : ℕ) (_ : NeZero q_ex) (ψ_ex : DirichletCharacter ℂ q_ex),
        ψ_ex.IsPrimitive ∧ ψ_ex ≠ 1 ∧ ψ_ex.IsQuadratic ∧ (3 ≤ Q → q_ex ≤ Q) ∧
        ∀ (x : ℝ), 3 ≤ x → Real.log (Q : ℝ) ≤ A * Real.sqrt (Real.log x) →
          ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            (¬ ∃ h : χ.conductor = q_ex, h ▸ χ.primitiveCharacter = ψ_ex) →
            ‖Chebyshev.psiTwist χ x‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c_P, hc_P_pos, hP⟩ := exists_page_zeroFree_region
  obtain ⟨C_p, hC_p_pos, hperron⟩ := exists_perron_vonMangoldt_error
  obtain ⟨C_r, hC_r_pos, hrect⟩ := exists_logDeriv_LFunction_bound_of_zeroFree
  let c₀ : ℝ := min (c_P / (10 * (A + 1))) (1 / 20)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by norm_num)
  have hc₀_20 : c₀ ≤ 1 / 20 := min_le_right _ _
  have hc₀_P : 10 * (A + 1) * c₀ ≤ c_P := by
    have hle : c₀ ≤ c_P / (10 * (A + 1)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at hle
    linarith
  let u₀ : ℝ := max 32 (2 * ((Real.log 2 / c₀) ^ 2 + 1))
  have hu₀_ge32 : 32 ≤ u₀ := le_max_left _ _
  obtain ⟨K_abs, hK_abs_pos, hK_abs⟩ := rpow_log_mul_exp_neg_sqrt_le (c₀ / 2) 3 (by positivity)
  let M_coef : ℝ := C_r * (2 * A + 4) / c₀ ^ 2
  let C_big : ℝ := 2 * (C_p + 20 * M_coef) * K_abs
  let C_small : ℝ := u₀ * Real.exp (c₀ / 4 * Real.sqrt u₀)
  refine ⟨max C_big C_small, c₀ / 4, lt_max_of_lt_left (by positivity), by positivity,
    fun Q hQ ↦ ?_⟩
  obtain ⟨q_ex, hq_ex_nz, ψ_ex, hψ_prim, hψ_ne1, hψ_quad, hq_ex_le, hzf_Q⟩ := hP Q hQ
  refine ⟨q_ex, hq_ex_nz, ψ_ex, hψ_prim, hψ_ne1, hψ_quad, hq_ex_le,
    fun x hx hQ_le q _ hq_le χ hχ hnot_ex ↦ ?_⟩
  have hlogx_gt1 : 1 < Real.log x := by
    have : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  by_cases hsmall : Real.log x ≤ u₀
  · have htriv := norm_psiTwist_le_mul_log χ (x := x) (by linarith)
    have hexp_ge : 1 ≤ Real.exp (c₀ / 4 * Real.sqrt u₀) *
        Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hsmall])
    calc
      ‖Chebyshev.psiTwist χ x‖ ≤ x * Real.log x := htriv
      _ ≤ x * u₀ := mul_le_mul_of_nonneg_left hsmall (by linarith)
      _ ≤ (x * u₀) * (Real.exp (c₀ / 4 * Real.sqrt u₀) *
            Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x))) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          dsimp only [C_small]; ring
      _ ≤ max C_big C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _
  · push Not at hsmall
    let N : ℕ := ⌊x⌋₊
    have hN3 : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
    let y : ℝ := (N : ℝ) + 1 / 2
    have hy3 : (3 : ℝ) ≤ y := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      dsimp only [y]; linarith
    have hy_pos : 0 < y := by linarith
    have hy_le_2x : y ≤ 2 * x := by
      have : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
      dsimp only [y]; linarith
    have hx_le_2y : x ≤ 2 * y := by
      have : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
      dsimp only [y]; linarith
    let u : ℝ := Real.log y
    have hlog2_le_1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlogx_le_log2_u : Real.log x ≤ Real.log 2 + u := by
      have h1 : Real.log x ≤ Real.log (2 * y) := Real.log_le_log (by linarith) hx_le_2y
      rwa [Real.log_mul two_ne_zero hy_pos.ne'] at h1
    have hu16 : 16 ≤ u := by linarith
    have hu4 : 4 ≤ u := by linarith
    have hlogx_le_2u : Real.log x ≤ 2 * u := by linarith
    have hsqrt_u_ge4 : 4 ≤ Real.sqrt u := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hu16
    have hsqrt_u_pos : 0 < Real.sqrt u := by linarith
    have hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u := by
      have h2 : Real.sqrt (Real.log x / 4) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
      exact h2
    have hsqrt_logx_le : Real.sqrt (Real.log x) ≤ 2 * Real.sqrt u := by
      have h1 : Real.sqrt (Real.log x) ≤ Real.sqrt (4 * u) := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_mul zero_le_four, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h1
    let r : ℝ := c₀ / Real.sqrt u
    let T : ℝ := Real.exp (c₀ * Real.sqrt u)
    let c : ℝ := 1 + 1 / u
    have hr_pos : 0 < r := by positivity
    have hr20 : r ≤ 1 / 20 := (div_le_self hc₀_pos.le (by linarith)).trans hc₀_20
    have hT2 : 2 ≤ T := by
      have hu_T : (Real.log 2 / c₀) ^ 2 ≤ u := by
        have h1 : 2 * ((Real.log 2 / c₀) ^ 2 + 1) ≤ u₀ := le_max_right _ _
        have hsq_nn : 0 ≤ (Real.log 2 / c₀) ^ 2 := sq_nonneg _
        linarith
      have hsq : Real.log 2 / c₀ ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (div_nonneg (Real.log_nonneg one_le_two) hc₀_pos.le)]
        exact Real.sqrt_le_sqrt hu_T
      have hlog2 : Real.log 2 ≤ c₀ * Real.sqrt u := by
        rwa [div_le_iff₀ hc₀_pos, mul_comm] at hsq
      calc
        (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
        _ ≤ Real.exp (c₀ * Real.sqrt u) := Real.exp_le_exp.mpr hlog2
    have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hlog_QT : Real.log ((Q : ℝ) * (T + 4)) + 2 ≤ (2 * A + c₀ + 1) * Real.sqrt u := by
      have hlogQ_u : Real.log (Q : ℝ) ≤ 2 * A * Real.sqrt u :=
        (hQ_le.trans (mul_le_mul_of_nonneg_left hsqrt_logx_le hA.le)).trans_eq (by ring)
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h3
      have hlogT4 : Real.log (T + 4) ≤ c₀ * Real.sqrt u + 2 := by
        calc
          Real.log (T + 4) ≤ Real.log (3 * T) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 3 + Real.log T := Real.log_mul (by norm_num) (by positivity)
          _ = c₀ * Real.sqrt u + Real.log 3 := by dsimp only [T]; rw [Real.log_exp]; ring
          _ ≤ c₀ * Real.sqrt u + 2 := by linarith
      rw [Real.log_mul hQ_pos.ne' (by positivity)]
      linarith
    have hzf_rect : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → χ.LFunction w ≠ 0 := by
      intro w hw_re hw_im
      refine hzf_Q q hq_le χ hχ hnot_ex w ?_
      have hlog_w : Real.log ((Q : ℝ) * (|w.im| + 3)) + 2 ≤ (2 * A + c₀ + 1) * Real.sqrt u := by
        have : Real.log ((Q : ℝ) * (|w.im| + 3)) ≤ Real.log ((Q : ℝ) * (T + 4)) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hQ_pos.le)
        linarith
      have hlog_w_pos : 0 < Real.log ((Q : ℝ) * (|w.im| + 3)) + 2 := by
        have h1Q : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
        linarith [Real.log_nonneg (by nlinarith [abs_nonneg w.im] : 1 ≤ (Q : ℝ) * (|w.im| + 3))]
      have h3r_le : 3 * r * ((2 * A + c₀ + 1) * Real.sqrt u) ≤ c_P := by
        have hr_mul : 3 * r * ((2 * A + c₀ + 1) * Real.sqrt u) =
            3 * c₀ * (2 * A + c₀ + 1) := by
          dsimp only [r]; field_simp
        have hc₀_le1 : c₀ ≤ 1 := by linarith
        have hstep : 3 * c₀ * (2 * A + c₀ + 1) ≤ 6 * (A + 1) * c₀ := by nlinarith
        linarith
      have hstep : 3 * r ≤ c_P / ((2 * A + c₀ + 1) * Real.sqrt u) :=
        (le_div_iff₀ (by positivity)).mpr h3r_le
      have hdiv_le : c_P / ((2 * A + c₀ + 1) * Real.sqrt u) ≤
          c_P / (Real.log ((Q : ℝ) * (|w.im| + 3)) + 2) :=
        div_le_div_of_nonneg_left hc_P_pos.le hlog_w_pos hlog_w
      linarith
    have hF_bd : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ c → |z.im| ≤ T → r ≤ ‖z - 1‖ →
        ‖-logDeriv χ.LFunction z‖ ≤ M_coef * u ^ 2 := by
      intro z hz_lo hz_hi hz_im _
      have hc2 : c ≤ 2 := by
        have : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        dsimp only [c]; linarith
      have hlog_qT : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ (2 * A + 2) * Real.sqrt u := by
        have h1 : Real.log ((q : ℝ) * (T + 4)) ≤ Real.log ((Q : ℝ) * (T + 4)) :=
          Real.log_le_log (by positivity)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le) (by positivity))
        have h2 : (2 * A + c₀ + 1) * Real.sqrt u ≤ (2 * A + 2) * Real.sqrt u :=
          mul_le_mul_of_nonneg_right (by linarith) hsqrt_u_pos.le
        linarith
      rw [norm_neg]
      refine (hrect q χ hχ r T hr_pos hr20 (by linarith) hzf_rect z hz_lo (hz_hi.trans hc2)
        hz_im).trans ?_
      exact log_div_r_mul_inv_r_le_page hC_r_pos (by positivity) hA hc₀_pos (by linarith) hu4
        hlog_qT
    have hH_diff : DifferentiableOn ℂ (fun s ↦ (-logDeriv χ.LFunction s) * ((y : ℂ) ^ s / s))
        (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := by
      intro z hz
      have hc1 : 1 - r ≤ c := by
        have : 0 < 1 / u := div_pos zero_lt_one (by linarith)
        dsimp only [c]; linarith
      have hre : 1 - r ≤ z.re ∧ z.re ≤ c := by simpa [Set.uIcc_of_le hc1] using hz.1
      have him : -T ≤ z.im ∧ z.im ≤ T := by
        simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hz.2
      have hne0 : χ.LFunction z ≠ 0 :=
        hzf_rect z (by linarith) ((abs_le.mpr him).trans (by linarith))
      have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
      have hd_ld : DifferentiableAt ℂ (fun w ↦ -logDeriv χ.LFunction w) z := by
        change DifferentiableAt ℂ (fun w ↦ -(deriv χ.LFunction w / χ.LFunction w)) z
        have hd_deriv := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt z).deriv
        exact (hd_deriv.differentiableAt.div
          (DirichletCharacter.differentiable_LFunction hχ z) hne0).neg
      have hd_pow : DifferentiableAt ℂ (fun w ↦ (y : ℂ) ^ w / w) z :=
        (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))).div
          differentiableAt_id hz0
      exact (hd_ld.mul hd_pow).differentiableWithinAt
    have hf_bd : ∀ n : ℕ, ‖(↗χ * ↗Λ) n‖ ≤ vonMangoldt n := fun n ↦ by
      simp only [Pi.mul_apply, norm_mul]
      rw [show ‖(↗Λ : ℕ → ℂ) n‖ = vonMangoldt n by
        simp [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one n)
    have hmain := perron_rect_shift_error hC_p_pos hperron hN3 (rfl : y = _) (rfl : u = _)
      (rfl : r = _) (rfl : T = _) (rfl : c = _) hc₀_pos hc₀_20 (by positivity) hu4 hT2 hf_bd
      (F := fun s ↦ -logDeriv χ.LFunction s) (R := 0)
      (fun t ↦ by
        have hre : 1 < ((c : ℂ) + t * I).re := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
        rw [χ.logDeriv_LFunction_eq_neg_LSeries hre, neg_neg])
      hH_diff (fun s _ _ ↦ by simp only [zero_mul, sub_zero]) hF_bd
    have hsum_eq : ∑ n ∈ Icc 1 N, (↗χ * ↗Λ) n = Chebyshev.psiTwist χ x := by
      rw [Chebyshev.psiTwist_def,
        show Icc 1 N = Ioc 0 N by ext n; simp [mem_Icc, mem_Ioc]; omega]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [Pi.mul_apply, mul_comm]
    rw [hsum_eq, sub_zero] at hmain
    have habs : u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u) ≤ K_abs := by
      simpa [u, Real.rpow_natCast] using hK_abs y hy3
    have hexp_split : Real.exp (-c₀ * Real.sqrt u) =
        Real.exp (-(c₀ / 2) * Real.sqrt u) * Real.exp (-(c₀ / 2) * Real.sqrt u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_x : Real.exp (-(c₀ / 2) * Real.sqrt u) ≤
        Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [hsqrt_rel])
    have hstep1 : ‖Chebyshev.psiTwist χ x‖ ≤
        (C_p + 20 * M_coef) * y * (u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u)) *
          Real.exp (-(c₀ / 2) * Real.sqrt u) := by
      rw [hexp_split] at hmain
      exact hmain.trans_eq (by ring)
    calc
      ‖Chebyshev.psiTwist χ x‖
        ≤ (C_p + 20 * M_coef) * y * (u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u)) *
            Real.exp (-(c₀ / 2) * Real.sqrt u) := hstep1
      _ ≤ (C_p + 20 * M_coef) * (2 * x) * K_abs *
            Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by gcongr
      _ = C_big * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          dsimp only [C_big]; ring
      _ ≤ max C_big C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_left _ _

/-- **Page's uniform exponential bound for twisted prime sums `∑ p ≤ x, χ(p) log p`.**
Same quantifier structure and exceptional character as `exists_page_psiTwist_exp_bound`. -/
theorem exists_page_primeSum_exp_bound (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (Q : ℕ), 1 ≤ Q →
      ∃ (q_ex : ℕ) (_ : NeZero q_ex) (ψ_ex : DirichletCharacter ℂ q_ex),
        ψ_ex.IsPrimitive ∧ ψ_ex ≠ 1 ∧ ψ_ex.IsQuadratic ∧ (3 ≤ Q → q_ex ≤ Q) ∧
        ∀ (x : ℝ), 3 ≤ x → Real.log (Q : ℝ) ≤ A * Real.sqrt (Real.log x) →
          ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            (¬ ∃ h : χ.conductor = q_ex, h ▸ χ.primitiveCharacter = ψ_ex) →
            ‖∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ) : ℂ) * χ p‖ ≤
              C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  obtain ⟨C₁, c₁, hC₁_pos, hc₁_pos, htwist⟩ := exists_page_psiTwist_exp_bound A hA
  let c : ℝ := min c₁ (1 / 4)
  have hc_pos : 0 < c := lt_min hc₁_pos (by norm_num)
  have hc_le : c ≤ 1 / 4 := min_le_right _ _
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := rpow_log_mul_exp_neg_sqrt_le (1 / 4) 2 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_diff : ℝ := K₂ / (2 * Real.log 2)
  refine ⟨C₁ + C_diff, c, by positivity, hc_pos, fun Q hQ ↦ ?_⟩
  obtain ⟨q_ex, hq_ex_nz, ψ_ex, hψ_prim, hψ_ne1, hψ_quad, hq_ex_le, hQ_twist⟩ := htwist Q hQ
  refine ⟨q_ex, hq_ex_nz, ψ_ex, hψ_prim, hψ_ne1, hψ_quad, hq_ex_le,
    fun x hx hQ_le q _ hq_le χ hχ hnot_ex ↦ ?_⟩
  have hfilter_eq : (Ioc 0 ⌊x⌋₊).filter Nat.Prime = Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.pos, hle⟩, hp⟩⟩
  have hsplit : Chebyshev.psiTwist χ x =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ) : ℂ) * χ p) +
        ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime), (vonMangoldt n : ℂ) * χ n := by
    rw [Chebyshev.psiTwist_def, ← Finset.sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊) Nat.Prime,
      hfilter_eq]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
  have hprime_eq : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ) : ℂ) * χ p =
      Chebyshev.psiTwist χ x -
        ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime), (vonMangoldt n : ℂ) * χ n := by
    linear_combination -hsplit
  have hdiff_le : ‖∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime), (vonMangoldt n : ℂ) * χ n‖ ≤
      Chebyshev.psi x - Chebyshev.theta x := by
    calc
      ‖∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime), (vonMangoldt n : ℂ) * χ n‖
        ≤ ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime), ‖(vonMangoldt n : ℂ) * χ n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime), vonMangoldt n :=
          Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
            exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one n)
      _ = Chebyshev.psi x - Chebyshev.theta x := (Chebyshev.psi_sub_theta_eq_sum_not_prime x).symm
  have hpsi_theta_bd : Chebyshev.psi x - Chebyshev.theta x ≤
      C_diff * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hlog1 : 1 ≤ Real.log x := by
      have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have hsq_le : Real.sqrt (Real.log x) ≤ Real.log x := by
      have : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hx_sqrt_eq : Real.sqrt x = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
      have h1 : x = Real.exp (Real.log x) := (Real.exp_log (by linarith)).symm
      conv_rhs => lhs; rw [h1]
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_le : Real.exp (-(1 / 2 : ℝ) * Real.log x) ≤
        Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) *
          Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (1 / 4 : ℝ) * Real.sqrt (Real.log x) ≤ (1 / 4 : ℝ) * Real.log x := by nlinarith
      have h2 : c * Real.sqrt (Real.log x) ≤ (1 / 4 : ℝ) * Real.log x := by
        calc
          c * Real.sqrt (Real.log x) ≤ (1 / 4 : ℝ) * Real.sqrt (Real.log x) := by
            gcongr
          _ ≤ (1 / 4 : ℝ) * Real.log x := h1
      linarith
    have hK₂_x : (Real.log x) ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) ≤ K₂ := by
      simpa [Real.rpow_natCast] using hK₂ x hx
    calc
      Chebyshev.psi x - Chebyshev.theta x
        ≤ Real.sqrt x * (Real.log x) ^ 2 / (2 * Real.log 2) :=
          Chebyshev.psi_sub_theta_le_sqrt_mul_log_sq_div (by linarith)
      _ = x * (Real.exp (-(1 / 2 : ℝ) * Real.log x) * (Real.log x) ^ 2) / (2 * Real.log 2) := by
          rw [hx_sqrt_eq]; ring
      _ ≤ x * ((Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) *
            Real.exp (-c * Real.sqrt (Real.log x))) * (Real.log x) ^ 2) / (2 * Real.log 2) := by
          gcongr
      _ = x * ((Real.log x) ^ 2 * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x))) /
            (2 * Real.log 2) * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
      _ ≤ x * K₂ / (2 * Real.log 2) * Real.exp (-c * Real.sqrt (Real.log x)) := by gcongr
      _ = C_diff * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
          dsimp only [C_diff]; ring
  have htw_bd : ‖Chebyshev.psiTwist χ x‖ ≤ C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hexp_c : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by
        have : c ≤ c₁ := min_le_left _ _
        nlinarith [Real.sqrt_nonneg (Real.log x)])
    exact (hQ_twist x hx hQ_le q hq_le χ hχ hnot_ex).trans
      (mul_le_mul_of_nonneg_left hexp_c (by positivity))
  calc
    ‖∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ) : ℂ) * χ p‖
      = ‖Chebyshev.psiTwist χ x -
          ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime), (vonMangoldt n : ℂ) * χ n‖ := by
        rw [hprime_eq]
    _ ≤ ‖Chebyshev.psiTwist χ x‖ +
          ‖∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime), (vonMangoldt n : ℂ) * χ n‖ :=
        norm_sub_le _ _
    _ ≤ C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          C_diff * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
        add_le_add htw_bd (hdiff_le.trans hpsi_theta_bd)
    _ = (C₁ + C_diff) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring

/-! ### Section 5: Non-Vacuity Witnesses and Sharpness Results -/

private lemma quadraticChar_modThree_eval_nat (k : ℕ) :
    ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) k =
      if k % 3 = 1 then (1 : ℂ) else if k % 3 = 2 then (-1 : ℂ) else 0 := by
  let χ₃ : DirichletCharacter ℂ 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
  have h2_nsq : ¬ IsSquare (2 : ZMod 3) := by decide
  have h2_val : χ₃ (2 : ZMod 3) = -1 := by
    dsimp only [χ₃]
    rw [MulChar.ringHomComp_apply, quadraticChar_neg_one_iff_not_isSquare.mpr h2_nsq]
    simp
  have h0_val : χ₃ (0 : ZMod 3) = 0 := χ₃.map_zero' (by decide)
  have h1_val : χ₃ (1 : ZMod 3) = 1 := map_one χ₃
  have hmod : (k : ZMod 3) = ((k % 3 : ℕ) : ZMod 3) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq k 3).symm
  change χ₃ (k : ZMod 3) = _
  rw [hmod]
  rcases Nat.mod_lt k (by decide : 0 < 3) with hlt
  interval_cases h : k % 3
  · simp [h0_val]
  · simp [h1_val]
  · simp [h2_val]

private lemma sum_Icc_quadraticChar_modThree (N : ℕ) :
    ∑ k ∈ Icc 1 N, ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) k =
      if N % 3 = 1 then (1 : ℂ) else 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, quadraticChar_modThree_eval_nat]
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h, Nat.add_mod]

/-- Positivity of `L(σ, χ₃)` for the primitive quadratic character modulo `3` at every real
`σ > 0`, establishing in particular that `χ₃.LFunction` has no positive real zeros. -/
theorem quadraticChar_modThree_pos_of_pos {σ : ℝ} (hσ : 0 < σ) :
    let χ₃ : DirichletCharacter ℂ 3 :=
      (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
    χ₃.LFunction (σ : ℂ) ≠ 0 ∧ 0 < (χ₃.LFunction (σ : ℂ)).re := by
  have h3pr : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨_, hne1, _⟩ := quadraticChar_modPrime_props (p := 3) (by decide)
  let χ₃ : DirichletCharacter ℂ 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
  let F : ℝ → ℂ := fun t ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, χ₃ k) * (t : ℂ) ^ (-((σ : ℂ) + 1))
  have hF_eq : Set.EqOn F
      (fun t : ℝ ↦ (((if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1)) : ℝ) : ℂ))
      (Set.Ioi 1) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    dsimp only [F]
    rw [sum_Icc_quadraticChar_modThree]
    have hpow : (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
        Complex.ofReal_cpow ht0.le]
    rw [hpow]
    split_ifs <;> simp
  have hint_r : IntegrableOn (fun t : ℝ ↦ t ^ (-(σ + 1))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hfloor_meas : Measurable (Nat.floor : ℝ → ℕ) :=
    Monotone.measurable fun _ _ h ↦ Nat.floor_mono h
  have hmeas_re : Measurable fun t : ℝ ↦
      (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1)) := by
    refine Measurable.mul ?_ (measurable_id.pow_const _)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_singleton 1).preimage
      ((measurable_of_countable (fun n : ℕ ↦ n % 3)).comp hfloor_meas)
  have hmeas : Measurable fun t : ℝ ↦
      (((if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp hmeas_re
  have hint_F : IntegrableOn F (Set.Ioi 1) := by
    refine hint_r.mono' ?_ ?_
    · exact hmeas.aestronglyMeasurable.restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hF_eq ht).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hF_eq ht, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have ht0 : 0 < t := zero_lt_one.trans ht
      have h1 : |if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      rw [abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) h1
  have hL_eq := χ₃.LFunction_eq_mul_integral hne1 (s := (σ : ℂ)) (by simpa using hσ)
  have hre_int : (∫ t in Set.Ioi (1 : ℝ), F t).re =
      ∫ t in Set.Ioi (1 : ℝ), (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1)) := by
    have hcomm := Complex.reCLM.integral_comp_comm hint_F
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [hF_eq ht, Complex.ofReal_re]
  have hL_re : (χ₃.LFunction (σ : ℂ)).re =
      σ * ∫ t in Set.Ioi (1 : ℝ), (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1)) := by
    rw [hL_eq, Complex.re_ofReal_mul, hre_int]
  have hint_sub : IntegrableOn
      (fun t : ℝ ↦ (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1))) (Set.Ioi 1) := by
    refine hint_r.mono' hmeas_re.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have ht0 : 0 < t := zero_lt_one.trans ht
    have h1 : |if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    rw [abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) h1
  have hIoc_sub : Set.Ioc (1 : ℝ) (3 / 2) ⊆ Set.Ioi 1 := fun _ ht ↦ ht.1
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      0 ≤ (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
    split_ifs
    · exact mul_nonneg zero_le_one (Real.rpow_nonneg ht0 _)
    · simp
  have hmono := setIntegral_mono_set hint_sub hnn (Eventually.of_forall fun _ hx ↦ hIoc_sub hx)
  have hlo : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (-(σ + 1)) ≤
      ∫ t in Set.Ioc (1 : ℝ) (3 / 2),
        (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1)) := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (3 / 2 : ℝ) ^ (-(σ + 1))) (Set.Ioc 1 (3 / 2)) :=
      integrableOn_const (by simp)
    have hsub_int : IntegrableOn
        (fun t : ℝ ↦ (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1)))
        (Set.Ioc 1 (3 / 2)) := hint_sub.mono_set hIoc_sub
    have hbound := setIntegral_mono_on hconst_int hsub_int measurableSet_Ioc fun t ht ↦ ?_
    · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)] at hbound
      linarith
    · have hfl : ⌊t⌋₊ = 1 := Nat.floor_eq_iff (by linarith [ht.1]) |>.mpr
        ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
      simp only [hfl, Nat.one_mod, ↓reduceIte, one_mul]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
  have hint_pos : 0 < ∫ t in Set.Ioi (1 : ℝ),
      (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1)) := by
    have hpos_c : 0 < (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (-(σ + 1)) := by positivity
    linarith
  have hre_pos : 0 < (χ₃.LFunction (σ : ℂ)).re := by
    rw [hL_re]
    exact mul_pos hσ hint_pos
  exact ⟨fun h0 ↦ hre_pos.ne' (by rw [h0, Complex.zero_re]), hre_pos⟩

/-- Non-vacuity witness at `q = 3`: the primitive quadratic character modulo `3` is primitive,
nonprincipal, quadratic, and satisfies `χ₃.LFunction 1 ≠ 0` and `0 < (χ₃.LFunction 1).re`. -/
theorem quadraticChar_modThree_witness :
    let χ₃ : DirichletCharacter ℂ 3 :=
      (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
    χ₃.IsPrimitive ∧ χ₃ ≠ 1 ∧ χ₃.IsQuadratic ∧ χ₃.LFunction 1 ≠ 0 ∧ 0 < (χ₃.LFunction 1).re := by
  have h3pr : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hprim, hne1, hquad⟩ := quadraticChar_modPrime_props (p := 3) (by decide)
  obtain ⟨hne0, hpos⟩ := quadraticChar_modThree_pos_of_pos (σ := 1) zero_lt_one
  exact ⟨hprim, hne1, hquad, by simpa using hne0, by simpa using hpos⟩

/-- Distinct primitive nonprincipal quadratic witnesses at levels `3` and `5`, showing that the
distinctness and non-exceptionality hypotheses of `exists_landau_real_zero_repulsion` and
`exists_page_zeroFree_region` are jointly inhabited. -/
theorem distinct_primitive_quadratic_witnesses :
    ∃ (χ₅ : DirichletCharacter ℂ 5),
      let χ₃ : DirichletCharacter ℂ 3 :=
        (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
      χ₃.IsPrimitive ∧ χ₃ ≠ 1 ∧ χ₃.IsQuadratic ∧
        χ₅.IsPrimitive ∧ χ₅ ≠ 1 ∧ χ₅.IsQuadratic ∧
        (¬ ∃ h : (3 : ℕ) = 5, h ▸ χ₃ = χ₅) ∧
        ∀ (q_ex : ℕ) [NeZero q_ex] (ψ_ex : DirichletCharacter ℂ q_ex),
          (¬ ∃ h : χ₃.conductor = q_ex, h ▸ χ₃.primitiveCharacter = ψ_ex) ∨
          (¬ ∃ h : χ₅.conductor = q_ex, h ▸ χ₅.primitiveCharacter = ψ_ex) := by
  have h3pr : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h5pr : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨hprim3, hne3, hquad3⟩ := quadraticChar_modPrime_props (p := 3) (by decide)
  obtain ⟨hprim5, hne5, hquad5⟩ := quadraticChar_modPrime_props (p := 5) (by decide)
  refine ⟨(quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ),
    hprim3, hne3, hquad3, hprim5, hne5, hquad5, fun ⟨h, _⟩ ↦ by omega,
    fun q_ex _ ψ_ex ↦ ?_⟩
  by_cases hq3 : q_ex = 3
  · right
    rintro ⟨hcond, _⟩
    rw [(isPrimitive_def _).mp hprim5, hq3] at hcond
    omega
  · left
    rintro ⟨hcond, _⟩
    rw [(isPrimitive_def _).mp hprim3] at hcond
    exact hq3 hcond.symm

/-- Level sharpness: every complex Dirichlet character of modulus `q < 3` is principal. -/
theorem eq_one_of_level_lt_three {q : ℕ} [NeZero q] (hq : q < 3)
    (χ : DirichletCharacter ℂ q) : χ = 1 := by
  by_contra hne
  exact absurd (three_le_level_of_ne_one_dirichlet_bounds hne) (not_le.mpr hq)

/-- Distinctness sharpness for Landau repulsion: without distinctness, taking `χ₁ = χ₂ = χ₃`
produces `χ₃.mul χ₃ = 1`, whose negative logarithmic derivative blows up to `+∞` as `σ → 1⁺`. -/
theorem landau_repulsion_distinctness_sharpness :
    let χ₃ : DirichletCharacter ℂ 3 :=
      (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
    χ₃.IsPrimitive ∧ χ₃ ≠ 1 ∧ χ₃.IsQuadratic ∧ χ₃.mul χ₃ = 1 ∧
      (∃ C : ℝ, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
        η⁻¹ - C ≤ (-logDeriv (χ₃.mul χ₃).LFunction ((1 + η : ℝ) : ℂ)).re) ∧
      Filter.Tendsto (fun σ : ℝ ↦ (-logDeriv (χ₃.mul χ₃).LFunction (σ : ℂ)).re)
        (𝓝[>] 1) Filter.atTop := by
  have h3pr : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hprim3, hne3, hquad3⟩ := quadraticChar_modPrime_props (p := 3) (by decide)
  let χ₃ : DirichletCharacter ℂ 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
  have hmul_one : χ₃.mul χ₃ = 1 :=
    (IsPrimitive.mul_eq_one_iff hprim3 hprim3 hquad3).mpr ⟨rfl, rfl⟩
  obtain ⟨Cζ, hCζ⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  have hlow : ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      η⁻¹ - (Cζ + Real.log 3) ≤ (-logDeriv (χ₃.mul χ₃).LFunction ((1 + η : ℝ) : ℂ)).re := by
    intro η hη
    have hη0 : 0 < η := hη.1
    have hη1 : η ≤ 1 := hη.2
    have hζ_bd := (Complex.abs_re_le_norm _).trans (hCζ η hη0 hη1)
    rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hζ_bd
    have hζ_low : η⁻¹ - Cζ ≤ (-logDeriv riemannZeta (1 + (η : ℂ))).re :=
      by linarith [neg_le_abs ((-logDeriv riemannZeta (1 + (η : ℂ))).re - η⁻¹)]
    have htriv := (Complex.abs_re_le_norm _).trans
      (norm_logDeriv_trivChar_sub_riemannZeta_le (q := 3) (s := ((1 + η : ℝ) : ℂ))
        (by simpa using hη0))
    rw [Complex.sub_re] at htriv
    have hcast : ((1 + η : ℝ) : ℂ) = 1 + (η : ℂ) := by push_cast; ring
    have hL_eq : (χ₃.mul χ₃).LFunction = (1 : DirichletCharacter ℂ 3).LFunction := by
      rw [hmul_one]
      congr 1
    change _ ≤ (-logDeriv (χ₃.mul χ₃).LFunction ((1 + η : ℝ) : ℂ)).re
    rw [hL_eq, Complex.neg_re]
    rw [hcast] at htriv
    have htriv1 : (logDeriv (1 : DirichletCharacter ℂ 3).LFunction (1 + (η : ℂ))).re -
        (logDeriv riemannZeta (1 + (η : ℂ))).re ≤ Real.log 3 :=
      (le_abs_self _).trans htriv
    rw [hcast]
    linarith [show (-logDeriv riemannZeta (1 + (η : ℂ))).re =
      -(logDeriv riemannZeta (1 + (η : ℂ))).re from rfl]
  have htend : Filter.Tendsto (fun σ : ℝ ↦ (-logDeriv (χ₃.mul χ₃).LFunction (σ : ℂ)).re)
      (𝓝[>] 1) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let M : ℝ := max B 0 + Cζ + Real.log 3 + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ max B 0 := le_max_right _ _
      have : 0 ≤ Cζ := le_trans (norm_nonneg _) (hCζ 1 zero_lt_one le_rfl)
      have : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
      linarith
    let eps : ℝ := min 1 (1 / M)
    have heps_pos : 0 < eps := lt_min zero_lt_one (div_pos zero_lt_one hM_pos)
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 1 + eps)) ?_
    intro σ hσ
    have hη_mem : σ - 1 ∈ Set.Ioc (0 : ℝ) 1 := by
      refine ⟨by linarith [hσ.1], ?_⟩
      have h1 : eps ≤ 1 := min_le_left _ _
      linarith [hσ.2]
    have hlow_σ := hlow (σ - 1) hη_mem
    have hinv_ge : M ≤ (σ - 1)⁻¹ := by
      have hepsM : eps ≤ 1 / M := min_le_right _ _
      have hsub : σ - 1 < 1 / M := by linarith [hσ.2]
      exact (le_inv_comm₀ hM_pos (by linarith [hσ.1])).mpr (by simpa [one_div] using hsub.le)
    have hcast : ((1 + (σ - 1) : ℝ) : ℂ) = (σ : ℂ) := by congr 1; ring
    rw [hcast] at hlow_σ
    have hB : B ≤ max B 0 := le_max_left _ _
    dsimp only [M] at hinv_ge
    change B ≤ _
    linarith
  exact ⟨hprim3, hne3, hquad3, hmul_one, ⟨Cζ + Real.log 3, hlow⟩, htend⟩

end DirichletCharacter


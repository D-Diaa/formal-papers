module

public import PaperLib.Analysis.Complex.BlochCarleson.JonesInterpolation
public import PaperLib.Analysis.Complex.BlochCarleson.KahaneMartingale
public import PaperLib.Analysis.Complex.BlochCarleson.MakarovCorrespondence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Kahane's $4$-adic $H^\infty(\mathbb{D})$-Interpolating Tree Counterexample

Constructs a holomorphic Bloch function `b : Complex.DiskBlochSpace` from Kahane's $4$-adic
martingale (`Complex.kahaneNode`) via Makarov's correspondence and builds a recursive $4$-adic
stopping-time tree of open-disc centers forming an $H^\infty(\mathbb{D})$-interpolating sequence
along which `‖b (z n) - b 0‖ ^ 2` exceeds `((j + 1 : ℕ) : ℝ) ^ 2 * (-Real.log (1 - ‖z n‖ ^ 2))` on
finite level sets of total Carleson weight at least `(1 / 4) ^ (j + 2)`.

## Main declarations

* `Complex.isBlochMartingale_kahaneNode`: Kahane's $4$-adic martingale `kahaneNode` is a real Bloch
  martingale (`Complex.IsBlochMartingale`).
* `Complex.exists_isHInftyInterpolatingSeq_bloch_kahaneGrowth`: existence of `b : DiskBlochSpace`,
  an $H^\infty(\mathbb{D})$-interpolating sequence `z : ℕ → ℂ` avoiding `0`, and level sets
  `levelFin : ℕ → Finset ℕ` with super-Gaussian Bloch variance growth.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Bloch Martingale Realization of Kahane's $4$-adic Martingale -/

section KahaneBlochRealization

/-- Kahane's $4$-adic martingale `Complex.kahaneNode` is a real Bloch martingale
(`Complex.IsBlochMartingale`) with circular adjacent-jump bound `2`. -/
theorem isBlochMartingale_kahaneNode : IsBlochMartingale kahaneNode := by
  refine ⟨fun n k _ ↦ ?_, 2, by norm_num, fun n k hk ↦ abs_kahaneNode_mod_sub_le hk⟩
  rw [kahaneNode_martingale n k, smul_eq_mul]; ring

private lemma exists_bloch_re_eq_kahaneNode :
    ∃ b : DiskBlochSpace,
      (b 0).re = 0 ∧ ∀ n : ℕ, ∀ k < 2 ^ n, (blochDyadicAvg b n k).re = kahaneNode n k := by
  obtain ⟨b, hb⟩ := (isBlochMartingale_iff_exists_blochDyadicAvg_re kahaneNode).mp
    isBlochMartingale_kahaneNode
  refine ⟨b, ?_, hb⟩
  have h0 := hb 0 0 (by norm_num)
  rwa [blochDyadicAvg_zero, kahaneNode_zero] at h0

end KahaneBlochRealization

/-! ### 2. $4$-adic Carleson Box Centers and Pairwise Weak Separation -/

section QuadCenters

private noncomputable def quadIco (p : ℕ × ℕ) : Set ℝ :=
  Ico ((p.2 : ℝ) / (4 : ℝ) ^ p.1) (((p.2 + 1 : ℕ) : ℝ) / (4 : ℝ) ^ p.1)

private noncomputable def quadRadius (m : ℕ) : ℝ :=
  1 - (3 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ m

private noncomputable def quadTurn (m k : ℕ) : ℝ :=
  ((k : ℝ) + 1 / 2) / (4 : ℝ) ^ m

private noncomputable def quadCenter (m k : ℕ) : ℂ :=
  (quadRadius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (quadTurn m k : ℂ))

private lemma volume_quadIco (p : ℕ × ℕ) :
    volume (quadIco p) = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ p.1) := by
  rw [quadIco, Real.volume_Ico]; congr 1; push_cast; rw [inv_pow]; ring

private lemma quadTurn_mem_quadIco (p : ℕ × ℕ) : quadTurn p.1 p.2 ∈ quadIco p := by
  have h4 : (0 : ℝ) < (4 : ℝ) ^ p.1 := by positivity
  refine ⟨div_le_div_of_nonneg_right (by linarith) h4.le, (div_lt_div_iff_of_pos_right h4).mpr ?_⟩
  push_cast; linarith

private lemma quadRadius_bounds {m : ℕ} (hm : 1 ≤ m) :
    3 / 4 ≤ quadRadius m ∧ quadRadius m < 1 := by
  have hpow_pos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ m := by positivity
  have hpow_le : (4 : ℝ)⁻¹ ^ m ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hm).trans_eq (by norm_num)
  exact ⟨by dsimp [quadRadius]; linarith, by dsimp [quadRadius]; linarith⟩

private lemma norm_quadCenter {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ‖quadCenter m k‖ = quadRadius m := by
  obtain ⟨hr_lo, _⟩ := quadRadius_bounds hm
  rw [quadCenter, norm_mul, Complex.norm_of_nonneg (by linarith),
    show 2 * (Real.pi : ℂ) * Complex.I * (quadTurn m k : ℂ) =
      ((2 * Real.pi * quadTurn m k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma quadCenter_mem_ball_and_ne_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    quadCenter m k ∈ ball (0 : ℂ) 1 ∧ quadCenter m k ≠ 0 := by
  obtain ⟨hr_lo, hr_hi⟩ := quadRadius_bounds hm
  have hn := norm_quadCenter hm k
  exact ⟨mem_ball_zero_iff.mpr (hn.trans_lt hr_hi),
    norm_ne_zero_iff.mp (by linarith)⟩

private lemma argProj_quadCenter {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    argProj (quadCenter m k) = Complex.exp (2 * Real.pi * Complex.I * (quadTurn m k : ℂ)) := by
  obtain ⟨_, hne⟩ := quadCenter_mem_ball_and_ne_zero hm k
  obtain ⟨hr_lo, _⟩ := quadRadius_bounds hm
  have hr_ne : (quadRadius m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [argProj_of_ne_zero hne, norm_quadCenter hm k, quadCenter, mul_div_cancel_left₀ _ hr_ne]

private lemma one_sub_quadCenter_norm_sq_bounds {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (4 : ℝ)⁻¹ ^ m ≤ 1 - ‖quadCenter m k‖ ^ 2 ∧
      1 - ‖quadCenter m k‖ ^ 2 ≤ (3 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ m := by
  rw [norm_quadCenter hm k]
  obtain ⟨hr_lo, hr_hi⟩ := quadRadius_bounds hm
  have h1r : 1 - quadRadius m = (3 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ m := by dsimp [quadRadius]; ring
  have hfac : 1 - quadRadius m ^ 2 = (1 - quadRadius m) * (1 + quadRadius m) := by ring
  rw [hfac]
  refine ⟨?_, ?_⟩
  · have h1 : (7 / 4 : ℝ) ≤ 1 + quadRadius m := by linarith
    nlinarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ m by positivity]
  · have h2 : 1 + quadRadius m ≤ 2 := by linarith
    nlinarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ m by positivity]

private lemma neg_log_one_sub_quadCenter_norm_sq_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    -Real.log (1 - ‖quadCenter m k‖ ^ 2) ≤ 2 * (m : ℝ) := by
  have hlo := (one_sub_quadCenter_norm_sq_bounds hm k).1
  have hlog := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow, Real.log_inv] at hlog
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    linarith
  nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]

private lemma norm_blochDyadicAvg_sub_quadCenter_le (b : DiskBlochSpace) {m k : ℕ}
    (hm : 1 ≤ m) (hk : k < 4 ^ m) :
    ‖blochDyadicAvg b (2 * m) k - b (quadCenter m k)‖ ≤ 45 * b.seminorm := by
  have hpow2 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  have hpow2r : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
  have hinv2 : (2 : ℝ)⁻¹ ^ (2 * m) = (4 : ℝ)⁻¹ ^ m := by rw [pow_mul]; norm_num
  obtain ⟨hr_lo, _⟩ := quadRadius_bounds hm
  have h1r : 1 - quadRadius m = (3 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ m := by dsimp [quadRadius]; ring
  have hlo : (2 : ℝ)⁻¹ ^ (2 * m + 1) ≤ 1 - quadRadius m := by
    rw [pow_succ, hinv2, h1r]; linarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ m by positivity]
  have hhi : 1 - quadRadius m ≤ (2 : ℝ)⁻¹ ^ (2 * m) := by
    rw [hinv2, h1r]; linarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ m by positivity]
  have hturn : |quadTurn m k - (k : ℝ) / (2 : ℝ) ^ (2 * m)| ≤ 2 * (2 : ℝ)⁻¹ ^ (2 * m) := by
    rw [hpow2r, hinv2, quadTurn, show ((k : ℝ) + 1 / 2) / (4 : ℝ) ^ m - (k : ℝ) / (4 : ℝ) ^ m =
      (1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ m by rw [inv_pow]; ring, abs_of_nonneg (by positivity)]
    linarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ m by positivity]
  simpa [quadCenter] using
    norm_blochDyadicAvg_sub_le b (hpow2 ▸ hk) (by linarith) hlo hhi hturn

private lemma one_sub_sq_mul_le_eight_ninths {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁_ub : d₁ ≤ 1 / 4)
    (hd₂ : 0 < d₂) (hd₂_le : d₂ ≤ d₁ / 4) :
    (1 - (1 - d₁) ^ 2) * (1 - (1 - d₂) ^ 2) ≤
      (8 / 9 : ℝ) * (1 - (1 - d₁) * (1 - d₂)) ^ 2 := by
  have h1 : 1 - (1 - d₁) ^ 2 ≤ 2 * d₁ := by nlinarith [sq_nonneg d₁]
  have h2 : 1 - (1 - d₂) ^ 2 ≤ 2 * d₂ := by nlinarith [sq_nonneg d₂]
  have h2_nn : 0 ≤ 1 - (1 - d₂) ^ 2 := by nlinarith
  have hnum4 : (1 - (1 - d₁) ^ 2) * (1 - (1 - d₂) ^ 2) ≤ 4 * d₁ * d₂ :=
    (mul_le_mul h1 h2 h2_nn (by positivity)).trans_eq (by ring)
  have hden_d : d₁ + (3 / 4 : ℝ) * d₂ ≤ 1 - (1 - d₁) * (1 - d₂) := by
    have : 0 ≤ d₂ * (1 / 4 - d₁) := mul_nonneg hd₂.le (by linarith)
    linarith
  have hcmp : 4 * d₁ * d₂ ≤ (8 / 9 : ℝ) * (d₁ + (3 / 4 : ℝ) * d₂) ^ 2 := by
    have hprod : 0 ≤ d₂ * (d₁ - 4 * d₂) := mul_nonneg hd₂.le (by linarith)
    have hid : (8 / 9 : ℝ) * (d₁ + (3 / 4 : ℝ) * d₂) ^ 2 - 4 * d₁ * d₂ =
        (73 / 18 : ℝ) * d₂ ^ 2 + (40 / 9 : ℝ) * (d₂ * (d₁ - 4 * d₂)) +
          (8 / 9 : ℝ) * (d₁ - 4 * d₂) ^ 2 := by ring
    linarith [sq_nonneg d₂, sq_nonneg (d₁ - 4 * d₂)]
  have hsq2 : (d₁ + (3 / 4 : ℝ) * d₂) ^ 2 ≤ (1 - (1 - d₁) * (1 - d₂)) ^ 2 :=
    sq_le_sq₀ (by positivity) (by linarith) |>.mpr hden_d
  linarith

private lemma pseudoHyperbolicExpr_quadCenter_diff_level {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁)
    (hlt : m₁ < m₂) (k₁ k₂ : ℕ) :
    1 / 3 ≤ TauCeti.pseudoHyperbolicExpr (quadCenter m₁ k₁) (quadCenter m₂ k₂) := by
  have hm₂ : 1 ≤ m₂ := by omega
  set z₁ := quadCenter m₁ k₁; set z₂ := quadCenter m₂ k₂
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp (quadCenter_mem_ball_and_ne_zero hm₁ k₁).1
  have hz₂_lt : ‖z₂‖ < 1 := mem_ball_zero_iff.mp (quadCenter_mem_ball_and_ne_zero hm₂ k₂).1
  set d₁ : ℝ := (3 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ m₁
  set d₂ : ℝ := (3 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ m₂
  have hd₁_pos : 0 < d₁ := by positivity
  have hd₂_pos : 0 < d₂ := by positivity
  have hd₁_ub : d₁ ≤ 1 / 4 := by
    have hp : (4 : ℝ)⁻¹ ^ m₁ ≤ (4 : ℝ)⁻¹ ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hm₁
    dsimp [d₁]; linarith
  have hd₂_le : d₂ ≤ d₁ / 4 := by
    dsimp [d₁, d₂]
    have hp : (4 : ℝ)⁻¹ ^ m₂ ≤ (4 : ℝ)⁻¹ ^ (m₁ + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    rw [pow_succ'] at hp; linarith
  have hr₁ : ‖z₁‖ = 1 - d₁ := norm_quadCenter hm₁ k₁
  have hr₂ : ‖z₂‖ = 1 - d₂ := norm_quadCenter hm₂ k₂
  have hden_ge : 1 - ‖z₁‖ * ‖z₂‖ ≤ ‖1 - starRingEnd ℂ z₂ * z₁‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ z₂ * z₁)
    rwa [norm_one, norm_mul, norm_conj, mul_comm ‖z₂‖ ‖z₁‖] at h
  have h1rr_pos : 0 < 1 - ‖z₁‖ * ‖z₂‖ := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
  have hsq_den := sq_le_sq₀ h1rr_pos.le (norm_nonneg _) |>.mpr hden_ge
  have h1rho := TauCeti.one_sub_pseudoHyperbolicExpr_sq hz₁_lt hz₂_lt
  have hnum_nn : 0 ≤ (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  have hdiv_le : (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) / ‖1 - starRingEnd ℂ z₂ * z₁‖ ^ 2 ≤ 8 / 9 := by
    refine (div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos h1rr_pos) hsq_den).trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos h1rr_pos), hr₁, hr₂]
    exact one_sub_sq_mul_le_eight_ninths hd₁_pos hd₁_ub hd₂_pos hd₂_le
  have hrho_sq : (1 / 3 : ℝ) ^ 2 ≤ TauCeti.pseudoHyperbolicExpr z₁ z₂ ^ 2 := by linarith
  exact le_of_sq_le_sq hrho_sq (TauCeti.pseudoHyperbolicExpr_nonneg _ _)

private lemma pseudoHyperbolicExpr_quadCenter_same_level {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hlt : k₁ < k₂) (hk₂ : k₂ < 4 ^ m) :
    1 / 3 ≤ TauCeti.pseudoHyperbolicExpr (quadCenter m k₁) (quadCenter m k₂) := by
  set z₁ := quadCenter m k₁; set z₂ := quadCenter m k₂
  set r := quadRadius m
  obtain ⟨hr_lo, hr_hi⟩ := quadRadius_bounds hm
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp (quadCenter_mem_ball_and_ne_zero hm k₁).1
  have hz₂_lt : ‖z₂‖ < 1 := mem_ball_zero_iff.mp (quadCenter_mem_ball_and_ne_zero hm k₂).1
  set Δ : ℝ := quadTurn m k₂ - quadTurn m k₁
  have hΔ_eq : Δ = ((k₂ : ℝ) - (k₁ : ℝ)) * (4 : ℝ)⁻¹ ^ m := by
    dsimp [Δ, quadTurn]; rw [inv_pow]; ring
  have hk_diff_lo : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
    have hcast : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    linarith
  have hk_diff_hi : (k₂ : ℝ) - (k₁ : ℝ) ≤ (4 : ℝ) ^ m - 1 := by
    have hk₂_le : (k₂ : ℝ) + 1 ≤ (4 : ℝ) ^ m := by exact_mod_cast hk₂
    linarith [Nat.cast_nonneg (α := ℝ) k₁]
  have hΔ_lo : (4 : ℝ)⁻¹ ^ m ≤ Δ := by
    rw [hΔ_eq]; nlinarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ m by positivity]
  have h1Δ_lo : (4 : ℝ)⁻¹ ^ m ≤ 1 - Δ := by
    rw [hΔ_eq]
    have h1 : ((4 : ℝ) ^ m - 1) * (4 : ℝ)⁻¹ ^ m = 1 - (4 : ℝ)⁻¹ ^ m := by
      rw [sub_mul, one_mul, ← mul_pow]; norm_num
    nlinarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ m by positivity]
  set δ : ℝ := min Δ (1 - Δ)
  have hδ_lo : (4 : ℝ)⁻¹ ^ m ≤ δ := le_min hΔ_lo h1Δ_lo
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ_half : δ ≤ 1 / 2 := by
    rcases le_total Δ (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hsin_eq : Real.sin (Real.pi * Δ) = Real.sin (Real.pi * δ) := by
    dsimp [δ]; rcases le_total Δ (1 - Δ) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, show Real.pi * (1 - Δ) = Real.pi - Real.pi * Δ by ring, Real.sin_pi_sub]
  have hsin_ge : 2 * (4 : ℝ)⁻¹ ^ m ≤ Real.sin (Real.pi * Δ) := by
    rw [hsin_eq]
    have hmul := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * δ)
      (by nlinarith [Real.pi_pos] : Real.pi * δ ≤ Real.pi / 2)
    have h2δ : 2 / Real.pi * (Real.pi * δ) = 2 * δ := by field_simp [Real.pi_ne_zero]
    linarith
  have hconj_prod : starRingEnd ℂ z₁ * z₂ =
      ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * Δ : ℝ) : ℂ) * Complex.I) := by
    dsimp [z₁, z₂, quadCenter]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hexp_arg : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (quadTurn m k₁ : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (quadTurn m k₁ : ℂ)) := by
      simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [hexp_arg]
    calc (r : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (quadTurn m k₁ : ℂ))) *
          ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (quadTurn m k₂ : ℂ)))
        = ((r ^ 2 : ℝ) : ℂ) *
            (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (quadTurn m k₁ : ℂ))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (quadTurn m k₂ : ℂ))) := by
          push_cast; ring
      _ = ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * Δ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; dsimp [Δ]; push_cast; ring
  have hden_sq : ‖1 - starRingEnd ℂ z₁ * z₂‖ ^ 2 =
      (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin (Real.pi * Δ) ^ 2 := by
    rw [hconj_prod, ← Complex.normSq_eq_norm_sq, Complex.exp_ofReal_mul_I,
      show (1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) *
          ((Real.cos (2 * Real.pi * Δ) : ℂ) + (Real.sin (2 * Real.pi * Δ) : ℂ) * Complex.I) =
        ((1 - r ^ 2 * Real.cos (2 * Real.pi * Δ) : ℝ) : ℂ) +
          ((-r ^ 2 * Real.sin (2 * Real.pi * Δ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]
    have hc2 : Real.cos (2 * Real.pi * Δ) = 1 - 2 * Real.sin (Real.pi * Δ) ^ 2 := by
      rw [show 2 * Real.pi * Δ = 2 * (Real.pi * Δ) by ring, Real.cos_two_mul', Real.cos_sq']
      ring
    linear_combination (r ^ 4) * Real.cos_sq_add_sin_sq (2 * Real.pi * Δ) + (-2 * r ^ 2) * hc2
  have h1r2_ub : (1 - r ^ 2) ^ 2 ≤ (9 / 4 : ℝ) * ((4 : ℝ)⁻¹ ^ m) ^ 2 := by
    have h1 : 1 - r ^ 2 ≤ (3 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ m := by
      simpa [norm_quadCenter hm k₁] using (one_sub_quadCenter_norm_sq_bounds hm k₁).2
    have hnn : 0 ≤ 1 - r ^ 2 := by nlinarith
    exact (sq_le_sq₀ hnn (by positivity) |>.mpr h1).trans_eq (by ring)
  have hsin_term : 9 * ((4 : ℝ)⁻¹ ^ m) ^ 2 ≤ 4 * r ^ 2 * Real.sin (Real.pi * Δ) ^ 2 := by
    have hr2 : (9 / 16 : ℝ) ≤ r ^ 2 := by nlinarith
    have hs2 : 4 * ((4 : ℝ)⁻¹ ^ m) ^ 2 ≤ Real.sin (Real.pi * Δ) ^ 2 :=
      (sq_le_sq₀ (by positivity) (le_trans (by positivity) hsin_ge) |>.mpr hsin_ge).trans_eq'
        (by ring)
    nlinarith
  have h1rho := TauCeti.one_sub_pseudoHyperbolicExpr_sq hz₂_lt hz₁_lt
  rw [TauCeti.pseudoHyperbolicExpr_comm, norm_quadCenter hm k₁, norm_quadCenter hm k₂] at h1rho
  have hpow_pos : (0 : ℝ) < ((4 : ℝ)⁻¹ ^ m) ^ 2 := by positivity
  have hden_pos : 0 < ‖1 - starRingEnd ℂ z₁ * z₂‖ ^ 2 := by linarith [sq_nonneg (1 - r ^ 2)]
  have hdiv_le : (1 - r ^ 2) * (1 - r ^ 2) / ‖1 - starRingEnd ℂ z₁ * z₂‖ ^ 2 ≤ 1 / 5 := by
    rw [div_le_iff₀ hden_pos, hden_sq]; linarith
  have hrho_sq : (1 / 3 : ℝ) ^ 2 ≤ TauCeti.pseudoHyperbolicExpr z₁ z₂ ^ 2 := by linarith
  exact le_of_sq_le_sq hrho_sq (TauCeti.pseudoHyperbolicExpr_nonneg _ _)

private lemma pseudoHyperbolicExpr_quadCenter_ge {p q : ℕ × ℕ} (hp : 1 ≤ p.1 ∧ p.2 < 4 ^ p.1)
    (hq : 1 ≤ q.1 ∧ q.2 < 4 ^ q.1) (hne : p ≠ q) :
    1 / 3 ≤ TauCeti.pseudoHyperbolicExpr (quadCenter p.1 p.2) (quadCenter q.1 q.2) := by
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact pseudoHyperbolicExpr_quadCenter_diff_level hp.1 hlt p.2 q.2
  · have hk_ne : p.2 ≠ q.2 := fun hk ↦ hne (Prod.ext heq hk)
    rcases lt_or_gt_of_ne hk_ne with hk_lt | hk_gt
    · rw [heq]; exact pseudoHyperbolicExpr_quadCenter_same_level hq.1 hk_lt hq.2
    · rw [heq, TauCeti.pseudoHyperbolicExpr_comm]
      exact pseudoHyperbolicExpr_quadCenter_same_level hq.1 hk_gt (heq ▸ hp.2)
  · rw [TauCeti.pseudoHyperbolicExpr_comm]
    exact pseudoHyperbolicExpr_quadCenter_diff_level hq.1 hgt q.2 p.2

end QuadCenters

/-! ### 3. Trimmed Stopping-Time Tree and Carleson Measure Bound -/

section KahaneTree

private lemma exists_subset_sum_mem_Icc {α : Type*} (F₀ : Finset α) (w : α → ℝ)
    {L : ℝ} (hL : 0 < L) (hw : ∀ x ∈ F₀, 0 ≤ w x ∧ w x ≤ (1 / 4 : ℝ) * L)
    (hsum_ge : (1 / 4 : ℝ) * L ≤ ∑ x ∈ F₀, w x) :
    ∃ F ⊆ F₀, (1 / 4 : ℝ) * L ≤ ∑ x ∈ F, w x ∧ ∑ x ∈ F, w x ≤ (1 / 2 : ℝ) * L := by
  classical
  suffices haux : (∑ x ∈ F₀, w x < (1 / 4 : ℝ) * L) ∨
      ∃ F ⊆ F₀, (1 / 4 : ℝ) * L ≤ ∑ x ∈ F, w x ∧ ∑ x ∈ F, w x ≤ (1 / 2 : ℝ) * L by
    rcases haux with hlt | hex
    · linarith
    · exact hex
  clear hsum_ge
  induction F₀ using Finset.induction_on with
  | empty => exact Or.inl (by rw [Finset.sum_empty]; positivity)
  | @insert a s ha ih =>
    rcases ih (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) with hlt_s | ⟨F, hFs, h1, h2⟩
    · rw [Finset.sum_insert ha]
      have hwa := hw a (Finset.mem_insert_self a s)
      rcases lt_or_ge (w a + ∑ x ∈ s, w x) ((1 / 4 : ℝ) * L) with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr ⟨insert a s, Finset.Subset.rfl, by rwa [Finset.sum_insert ha],
          by rw [Finset.sum_insert ha]; linarith⟩
    · exact Or.inr ⟨F, hFs.trans (Finset.subset_insert a s), h1, h2⟩

private def ValidQuad (u : ℕ × ℕ) : Prop := 1 ≤ u.1 ∧ u.2 < 4 ^ u.1

private lemma exists_trimmed_children (b : DiskBlochSpace) (j : ℕ) {u : ℕ × ℕ} (hu : ValidQuad u) :
    ∃ F : Finset (ℕ × ℕ),
      (∀ p ∈ F, u.1 + 1 ≤ p.1 ∧ p.2 < 4 ^ p.1 ∧ quadIco p ⊆ quadIco u) ∧
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (quadIco p) (quadIco q)) ∧
      (∀ p ∈ F, ((j + 1 : ℕ) : ℝ) * Real.sqrt (2 * p.1 : ℝ) + 45 * b.seminorm ≤
        |kahaneNode (2 * p.1) p.2|) ∧
      (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ u.1 ≤ ∑ p ∈ F, (4 : ℝ)⁻¹ ^ p.1 ∧
      ∑ p ∈ F, (4 : ℝ)⁻¹ ^ p.1 ≤ (1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ u.1 := by
  classical
  obtain ⟨F₀, hsub₀, hdisj₀, hgro₀, hmass₀⟩ := exists_disjoint_quadSubintervals_kahaneNode_ge
    hu.1 hu.2 (B := ((j + 1 : ℕ) : ℝ)) (C₀ := 45 * b.seminorm) (M_min := u.1 + 1)
    (by positivity) (mul_nonneg (by norm_num) b.seminorm_nonneg) le_rfl
  obtain ⟨F, hF_sub, hlo, hhi⟩ := exists_subset_sum_mem_Icc F₀ (fun p ↦ (4 : ℝ)⁻¹ ^ p.1)
    (L := (4 : ℝ)⁻¹ ^ u.1) (by positivity)
    (fun p hp ↦ ⟨by positivity, by
      have hp1 := (hsub₀ p hp).1
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hp1).trans_eq
        (by rw [pow_succ']; ring)⟩)
    (by linarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ u.1 by positivity])
  exact ⟨F, fun p hp ↦ hsub₀ p (hF_sub hp),
    fun p hp q hq hne ↦ hdisj₀ p (hF_sub hp) q (hF_sub hq) hne,
    fun p hp ↦ hgro₀ p (hF_sub hp), hlo, hhi⟩

private noncomputable def childrenOf (b : DiskBlochSpace) (j : ℕ) (u : ℕ × ℕ) :
    Finset (ℕ × ℕ) := by
  classical
  exact if hu : ValidQuad u then Classical.choose (exists_trimmed_children b j hu) else ∅

private lemma childrenOf_spec (b : DiskBlochSpace) (j : ℕ) {u : ℕ × ℕ} (hu : ValidQuad u) :
    (∀ p ∈ childrenOf b j u, u.1 + 1 ≤ p.1 ∧ p.2 < 4 ^ p.1 ∧ quadIco p ⊆ quadIco u) ∧
      (∀ p ∈ childrenOf b j u, ∀ q ∈ childrenOf b j u, p ≠ q →
        Disjoint (quadIco p) (quadIco q)) ∧
      (∀ p ∈ childrenOf b j u, ((j + 1 : ℕ) : ℝ) * Real.sqrt (2 * p.1 : ℝ) + 45 * b.seminorm ≤
        |kahaneNode (2 * p.1) p.2|) ∧
      (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ u.1 ≤ ∑ p ∈ childrenOf b j u, (4 : ℝ)⁻¹ ^ p.1 ∧
      ∑ p ∈ childrenOf b j u, (4 : ℝ)⁻¹ ^ p.1 ≤ (1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ u.1 := by
  classical
  have hd : childrenOf b j u = Classical.choose (exists_trimmed_children b j hu) := by
    simp [childrenOf, hu]
  rw [hd]
  exact Classical.choose_spec (exists_trimmed_children b j hu)

private noncomputable def subtreeAt (b : DiskBlochSpace) : ℕ → ℕ → (ℕ × ℕ) → Finset (ℕ × ℕ)
  | _, 0, u => {u}
  | j, r + 1, u => (childrenOf b j u).biUnion (subtreeAt b (j + 1) r)

private lemma subtreeAt_zero (b : DiskBlochSpace) (j : ℕ) (u : ℕ × ℕ) :
    subtreeAt b j 0 u = {u} := rfl

private lemma subtreeAt_succ (b : DiskBlochSpace) (j r : ℕ) (u : ℕ × ℕ) :
    subtreeAt b j (r + 1) u = (childrenOf b j u).biUnion (subtreeAt b (j + 1) r) := rfl

private noncomputable def truncSubtree (b : DiskBlochSpace) : ℕ → ℕ → (ℕ × ℕ) → Finset (ℕ × ℕ)
  | _, 0, u => {u}
  | j, d + 1, u => insert u ((childrenOf b j u).biUnion (truncSubtree b (j + 1) d))

private lemma truncSubtree_zero (b : DiskBlochSpace) (j : ℕ) (u : ℕ × ℕ) :
    truncSubtree b j 0 u = {u} := rfl

private lemma truncSubtree_succ (b : DiskBlochSpace) (j d : ℕ) (u : ℕ × ℕ) :
    truncSubtree b j (d + 1) u =
      insert u ((childrenOf b j u).biUnion (truncSubtree b (j + 1) d)) := rfl

private lemma subtreeAt_props (b : DiskBlochSpace) (j r : ℕ) {u : ℕ × ℕ} (hu : ValidQuad u) :
    (subtreeAt b j r u).Nonempty ∧
      ∀ p ∈ subtreeAt b j r u, u.1 + r ≤ p.1 ∧ ValidQuad p ∧ quadIco p ⊆ quadIco u := by
  induction r generalizing j u with
  | zero =>
    refine ⟨⟨u, Finset.mem_singleton_self u⟩, fun p hp ↦ ?_⟩
    rw [subtreeAt_zero, Finset.mem_singleton] at hp; subst hp
    exact ⟨by omega, hu, Subset.rfl⟩
  | succ r ih =>
    obtain ⟨hch, _, _, hlo, _⟩ := childrenOf_spec b j hu
    have hch_ne : (childrenOf b j u).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hlo
      linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ u.1 by positivity]
    obtain ⟨v₀, hv₀⟩ := hch_ne
    have hv₀_val : ValidQuad v₀ := ⟨by have := (hch v₀ hv₀).1; omega, (hch v₀ hv₀).2.1⟩
    obtain ⟨⟨p₀, hp₀⟩, _⟩ := ih (j + 1) hv₀_val
    refine ⟨⟨p₀, by rw [subtreeAt_succ]; exact Finset.mem_biUnion.mpr ⟨v₀, hv₀, hp₀⟩⟩,
      fun p hp ↦ ?_⟩
    rw [subtreeAt_succ] at hp
    obtain ⟨v, hv, hpv⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hv1, hv2, hv_sub⟩ := hch v hv
    have hv_val : ValidQuad v := ⟨by omega, hv2⟩
    obtain ⟨_, hpr⟩ := ih (j + 1) hv_val
    obtain ⟨hp1, hp_val, hp_sub⟩ := hpr p hpv
    exact ⟨by omega, hp_val, hp_sub.trans hv_sub⟩

private lemma subtreeAt_growth (b : DiskBlochSpace) (r j : ℕ) {u : ℕ × ℕ}
    (hu : ValidQuad u) :
    ∀ p ∈ subtreeAt b j (r + 1) u,
      ((j + r + 1 : ℕ) : ℝ) * Real.sqrt (2 * p.1 : ℝ) + 45 * b.seminorm ≤
        |kahaneNode (2 * p.1) p.2| := by
  induction r generalizing j u with
  | zero =>
    intro p hp
    rw [subtreeAt_succ] at hp
    obtain ⟨v, hv, hpv⟩ := Finset.mem_biUnion.mp hp
    rw [subtreeAt_zero, Finset.mem_singleton] at hpv
    subst hpv
    simpa using (childrenOf_spec b j hu).2.2.1 p hv
  | succ r ih =>
    intro p hp
    rw [subtreeAt_succ] at hp
    obtain ⟨v, hv, hpv⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hv1, hv2, _⟩ := (childrenOf_spec b j hu).1 v hv
    have hv_val : ValidQuad v := ⟨by omega, hv2⟩
    simpa [show j + 1 + r + 1 = j + (r + 1) + 1 by omega] using ih (j + 1) hv_val p hpv

private lemma sum_subtreeAt_ge (b : DiskBlochSpace) (j r : ℕ) {u : ℕ × ℕ} (hu : ValidQuad u) :
    (1 / 4 : ℝ) ^ r * (4 : ℝ)⁻¹ ^ u.1 ≤ ∑ p ∈ subtreeAt b j r u, (4 : ℝ)⁻¹ ^ p.1 := by
  induction r generalizing j u with
  | zero => simp [subtreeAt_zero]
  | succ r ih =>
    obtain ⟨hch, hdisj, _, hlo, _⟩ := childrenOf_spec b j hu
    have hdisj_sub : ∀ v₁ ∈ childrenOf b j u, ∀ v₂ ∈ childrenOf b j u, v₁ ≠ v₂ →
        Disjoint (subtreeAt b (j + 1) r v₁) (subtreeAt b (j + 1) r v₂) :=
      fun v₁ hv₁ v₂ hv₂ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        have hv₁_val : ValidQuad v₁ := ⟨by have := (hch v₁ hv₁).1; omega, (hch v₁ hv₁).2.1⟩
        have hv₂_val : ValidQuad v₂ := ⟨by have := (hch v₂ hv₂).1; omega, (hch v₂ hv₂).2.1⟩
        have hsub₁ := ((subtreeAt_props b (j + 1) r hv₁_val).2 p hp₁).2.2
        have hsub₂ := ((subtreeAt_props b (j + 1) r hv₂_val).2 p hp₂).2.2
        exact Set.disjoint_left.mp (hdisj v₁ hv₁ v₂ hv₂ hne)
          (hsub₁ (quadTurn_mem_quadIco p)) (hsub₂ (quadTurn_mem_quadIco p))
    rw [subtreeAt_succ, Finset.sum_biUnion hdisj_sub]
    calc (1 / 4 : ℝ) ^ (r + 1) * (4 : ℝ)⁻¹ ^ u.1
        = (1 / 4 : ℝ) ^ r * ((1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ u.1) := by rw [pow_succ']; ring
      _ ≤ (1 / 4 : ℝ) ^ r * ∑ v ∈ childrenOf b j u, (4 : ℝ)⁻¹ ^ v.1 :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = ∑ v ∈ childrenOf b j u, (1 / 4 : ℝ) ^ r * (4 : ℝ)⁻¹ ^ v.1 := Finset.mul_sum _ _ _
      _ ≤ ∑ v ∈ childrenOf b j u, ∑ p ∈ subtreeAt b (j + 1) r v, (4 : ℝ)⁻¹ ^ p.1 :=
          Finset.sum_le_sum fun v hv ↦ ih (j + 1) ⟨by have := (hch v hv).1; omega, (hch v hv).2.1⟩

private lemma subtreeAt_subset_truncSubtree (b : DiskBlochSpace) (r j d : ℕ) (u : ℕ × ℕ)
    (hrd : r ≤ d) :
    subtreeAt b j r u ⊆ truncSubtree b j d u := by
  induction r generalizing j d u with
  | zero =>
    cases d with
    | zero => exact Finset.Subset.rfl
    | succ d =>
      intro p hp
      rw [subtreeAt_zero, Finset.mem_singleton] at hp; subst hp
      rw [truncSubtree_succ]; exact Finset.mem_insert_self p _
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      intro p hp
      rw [subtreeAt_succ] at hp
      obtain ⟨v, hv, hpv⟩ := Finset.mem_biUnion.mp hp
      rw [truncSubtree_succ]
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨v, hv, ih (j + 1) d v (by omega) hpv⟩)

private lemma truncSubtree_props (b : DiskBlochSpace) (j d : ℕ) {u : ℕ × ℕ} (hu : ValidQuad u) :
    ∀ p ∈ truncSubtree b j d u, ValidQuad p ∧ quadIco p ⊆ quadIco u := by
  induction d generalizing j u with
  | zero =>
    intro p hp; rw [truncSubtree_zero, Finset.mem_singleton] at hp; subst hp
    exact ⟨hu, Subset.rfl⟩
  | succ d ih =>
    intro p hp
    rw [truncSubtree_succ] at hp
    rcases Finset.mem_insert.mp hp with rfl | hbi
    · exact ⟨hu, Subset.rfl⟩
    · obtain ⟨v, hv, hpv⟩ := Finset.mem_biUnion.mp hbi
      obtain ⟨hv1, hv2, hv_sub⟩ := (childrenOf_spec b j hu).1 v hv
      obtain ⟨hp_val, hp_sub⟩ := ih (j + 1) ⟨by omega, hv2⟩ p hpv
      exact ⟨hp_val, hp_sub.trans hv_sub⟩

private lemma sum_biUnion_real_le (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ → Finset (ℕ × ℕ))
    (f : ℕ × ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

private lemma sum_biUnion_ennreal_le (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ → Finset (ℕ × ℕ))
    (f : ℕ × ℕ → ℝ≥0∞) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x :=
      (le_add_of_nonneg_right (b := ∑ x ∈ t a ∩ s.biUnion t, f x) bot_le).trans_eq
        Finset.sum_union_inter
    exact hunion.trans (add_le_add_right ih _)

private lemma sum_truncSubtree_le (b : DiskBlochSpace) (j d : ℕ) {u : ℕ × ℕ} (hu : ValidQuad u) :
    ∑ p ∈ truncSubtree b j d u, (4 : ℝ)⁻¹ ^ p.1 ≤ 2 * (4 : ℝ)⁻¹ ^ u.1 := by
  induction d generalizing j u with
  | zero =>
    rw [truncSubtree_zero, Finset.sum_singleton]
    linarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ u.1 by positivity]
  | succ d ih =>
    obtain ⟨hch, _, _, _, hhi⟩ := childrenOf_spec b j hu
    rw [truncSubtree_succ]
    set S_ch := (childrenOf b j u).biUnion (truncSubtree b (j + 1) d)
    have hins : ∑ p ∈ insert u S_ch, (4 : ℝ)⁻¹ ^ p.1 ≤
        (4 : ℝ)⁻¹ ^ u.1 + ∑ p ∈ S_ch, (4 : ℝ)⁻¹ ^ p.1 := by
      by_cases huS : u ∈ S_ch
      · rw [Finset.insert_eq_of_mem huS]; linarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ u.1 by positivity]
      · rw [Finset.sum_insert huS]
    have hbi : ∑ p ∈ S_ch, (4 : ℝ)⁻¹ ^ p.1 ≤ (4 : ℝ)⁻¹ ^ u.1 := by
      calc ∑ p ∈ S_ch, (4 : ℝ)⁻¹ ^ p.1
          ≤ ∑ v ∈ childrenOf b j u, ∑ p ∈ truncSubtree b (j + 1) d v, (4 : ℝ)⁻¹ ^ p.1 :=
            sum_biUnion_real_le _ _ _ fun _ ↦ by positivity
        _ ≤ ∑ v ∈ childrenOf b j u, 2 * (4 : ℝ)⁻¹ ^ v.1 :=
            Finset.sum_le_sum fun v hv ↦ ih (j + 1) ⟨by have := (hch v hv).1; omega, (hch v hv).2.1⟩
        _ = 2 * ∑ v ∈ childrenOf b j u, (4 : ℝ)⁻¹ ^ v.1 := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ((1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ u.1) := mul_le_mul_of_nonneg_left hhi zero_le_two
        _ = (4 : ℝ)⁻¹ ^ u.1 := by ring
    linarith

private lemma sum_truncSubtree_subset_le (b : DiskBlochSpace) (j d : ℕ) {u : ℕ × ℕ}
    (hu : ValidQuad u) {J : Set ℝ} (hJ : MeasurableSet J)
    [DecidablePred (fun p ↦ quadIco p ⊆ J)] :
    ∑ p ∈ (truncSubtree b j d u).filter (fun p ↦ quadIco p ⊆ J),
      ENNReal.ofReal ((4 : ℝ)⁻¹ ^ p.1) ≤ 2 * volume (quadIco u ∩ J) := by
  induction d generalizing j u with
  | zero =>
    by_cases hsub : quadIco u ⊆ J
    · rw [truncSubtree_zero, Finset.filter_singleton,
        ite_eq_left_iff.mpr fun h ↦ (h hsub).elim, Finset.sum_singleton,
        inter_eq_self_of_subset_left hsub, volume_quadIco,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ u.1 by positivity])
    · rw [truncSubtree_zero, Finset.filter_singleton,
        ite_eq_right_iff.mpr fun h ↦ (hsub h).elim, Finset.sum_empty]
      exact bot_le
  | succ d ih =>
    by_cases hsub : quadIco u ⊆ J
    · refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
        inter_eq_self_of_subset_left hsub, volume_quadIco,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (sum_truncSubtree_le b j (d + 1) hu)
    · obtain ⟨hch, hdisj, _, _, _⟩ := childrenOf_spec b j hu
      have hflt : (truncSubtree b j (d + 1) u).filter (fun p ↦ quadIco p ⊆ J) =
          (childrenOf b j u).biUnion
            (fun v ↦ (truncSubtree b (j + 1) d v).filter (fun p ↦ quadIco p ⊆ J)) := by
        rw [truncSubtree_succ, Finset.filter_insert,
          ite_eq_right_iff.mpr fun h ↦ (hsub h).elim, Finset.filter_biUnion]
      rw [hflt]
      have hdisj_int : (childrenOf b j u : Set (ℕ × ℕ)).PairwiseDisjoint
          (fun v ↦ quadIco v ∩ J) := fun v₁ hv₁ v₂ hv₂ hne ↦
        (hdisj v₁ hv₁ v₂ hv₂ hne).mono inter_subset_left inter_subset_left
      have hvol_sum : ∑ v ∈ childrenOf b j u, volume (quadIco v ∩ J) ≤
          volume (quadIco u ∩ J) := by
        rw [← measure_biUnion_finset hdisj_int fun _ _ ↦ measurableSet_Ico.inter hJ]
        refine measure_mono fun x hx ↦ ?_
        obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
        exact ⟨(hch v hv).2.2 hxv.1, hxv.2⟩
      calc ∑ p ∈ (childrenOf b j u).biUnion
              (fun v ↦ (truncSubtree b (j + 1) d v).filter (fun p ↦ quadIco p ⊆ J)),
            ENNReal.ofReal ((4 : ℝ)⁻¹ ^ p.1)
          ≤ ∑ v ∈ childrenOf b j u,
              ∑ p ∈ (truncSubtree b (j + 1) d v).filter (fun p ↦ quadIco p ⊆ J),
                ENNReal.ofReal ((4 : ℝ)⁻¹ ^ p.1) := sum_biUnion_ennreal_le _ _ _
        _ ≤ ∑ v ∈ childrenOf b j u, 2 * volume (quadIco v ∩ J) :=
            Finset.sum_le_sum fun v hv ↦ ih (j + 1) ⟨by have := (hch v hv).1; omega, (hch v hv).2.1⟩
        _ = 2 * ∑ v ∈ childrenOf b j u, volume (quadIco v ∩ J) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * volume (quadIco u ∩ J) := mul_le_mul_right hvol_sum 2

private lemma exp_two_pi_I_mul_eq_exists_int {t₁ t₂ : ℝ}
    (h : Complex.exp (2 * Real.pi * Complex.I * (t₁ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (t₂ : ℂ))) :
    ∃ m : ℤ, t₁ = t₂ + m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hval := congrArg (fun w : ℂ ↦ (w / (2 * Real.pi * Complex.I)).re) hm
  rw [mul_div_cancel_left₀ _ h2piI, Complex.ofReal_re,
    show 2 * (Real.pi : ℂ) * Complex.I * (t₂ : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) =
      (2 * Real.pi * Complex.I) * ((t₂ : ℂ) + m) by ring,
    mul_div_cancel_left₀ _ h2piI, add_re, Complex.ofReal_re, Complex.intCast_re] at hval
  exact ⟨m, hval⟩

private lemma sum_truncSubtree_carlesonSquare_le (b : DiskBlochSpace) (d : ℕ) (a : ℝ) {len : ℝ}
    (hlen0 : 0 < len)
    [DecidablePred (fun p : ℕ × ℕ ↦ quadCenter p.1 p.2 ∈ carlesonSquare a len)] :
    ∑ p ∈ (truncSubtree b 0 d (1, 1)).filter (fun p ↦ quadCenter p.1 p.2 ∈ carlesonSquare a len),
      ENNReal.ofReal (1 - ‖quadCenter p.1 p.2‖ ^ 2) ≤ ENNReal.ofReal (9 * len) := by
  have hroot : ValidQuad (1, 1) := ⟨le_rfl, by norm_num⟩
  set S := (truncSubtree b 0 d (1, 1)).filter fun p ↦ quadCenter p.1 p.2 ∈ carlesonSquare a len
  have hpt_ub : ∀ p ∈ truncSubtree b 0 d (1, 1),
      ENNReal.ofReal (1 - ‖quadCenter p.1 p.2‖ ^ 2) ≤
        ENNReal.ofReal (3 / 2) * ENNReal.ofReal ((4 : ℝ)⁻¹ ^ p.1) := fun p hp ↦ by
    have hp_val := (truncSubtree_props b 0 d hroot p hp).1
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (one_sub_quadCenter_norm_sq_bounds hp_val.1 p.2).2
  by_cases hbig : 1 / 8 ≤ len
  · calc ∑ p ∈ S, ENNReal.ofReal (1 - ‖quadCenter p.1 p.2‖ ^ 2)
        ≤ ∑ p ∈ truncSubtree b 0 d (1, 1), ENNReal.ofReal (1 - ‖quadCenter p.1 p.2‖ ^ 2) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ p ∈ truncSubtree b 0 d (1, 1),
            ENNReal.ofReal (3 / 2) * ENNReal.ofReal ((4 : ℝ)⁻¹ ^ p.1) :=
          Finset.sum_le_sum hpt_ub
      _ = ENNReal.ofReal ((3 / 2 : ℝ) * ∑ p ∈ truncSubtree b 0 d (1, 1), (4 : ℝ)⁻¹ ^ p.1) := by
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
            ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal (9 * len) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have htot := sum_truncSubtree_le b 0 d hroot
          norm_num at htot
          linarith
  · push Not at hbig
    rcases S.eq_empty_or_nonempty with hem | ⟨p₀, hp₀⟩
    · rw [hem, Finset.sum_empty]; exact bot_le
    · have hp₀_tr := (Finset.mem_filter.mp hp₀).1
      have hp₀_cs := (Finset.mem_filter.mp hp₀).2
      obtain ⟨hp₀_val, hp₀_sub⟩ := truncSubtree_props b 0 d hroot p₀ hp₀_tr
      obtain ⟨_, ⟨t₀, ⟨ht₀1, ht₀2⟩, ht₀_eq⟩, _⟩ := hp₀_cs
      rw [argProj_quadCenter hp₀_val.1 p₀.2] at ht₀_eq
      obtain ⟨m₀, hm₀⟩ := exp_two_pi_I_mul_eq_exists_int ht₀_eq
      set J : Set ℝ := Ico (a + (m₀ : ℝ) - len) (a + (m₀ : ℝ) + 2 * len)
      classical
      have h11 : quadIco (1, 1) = Ico (1 / 4 : ℝ) (1 / 2) := by
        dsimp [quadIco]; norm_num
      have hS_sub : S ⊆ (truncSubtree b 0 d (1, 1)).filter (fun p ↦ quadIco p ⊆ J) := by
        intro p hp
        have hp_tr := (Finset.mem_filter.mp hp).1
        have hp_cs := (Finset.mem_filter.mp hp).2
        obtain ⟨hp_val, hp_sub⟩ := truncSubtree_props b 0 d hroot p hp_tr
        obtain ⟨_, ⟨t, ⟨ht1, ht2⟩, ht_eq⟩, hrad⟩ := hp_cs
        rw [argProj_quadCenter hp_val.1 p.2] at ht_eq
        obtain ⟨m, hm⟩ := exp_two_pi_I_mul_eq_exists_int ht_eq
        have hθ₀ : quadTurn p₀.1 p₀.2 ∈ Ico (1 / 4 : ℝ) (1 / 2) :=
          h11 ▸ hp₀_sub (quadTurn_mem_quadIco p₀)
        have hθ : quadTurn p.1 p.2 ∈ Ico (1 / 4 : ℝ) (1 / 2) :=
          h11 ▸ hp_sub (quadTurn_mem_quadIco p)
        have hm_eq : m = m₀ := by
          have hlo_m : -1 < (m : ℝ) - (m₀ : ℝ) := by linarith [hθ.1, hθ₀.2]
          have hhi_m : (m : ℝ) - (m₀ : ℝ) < 1 := by linarith [hθ.2, hθ₀.1]
          have hlo_z : (-1 : ℤ) < m - m₀ := by exact_mod_cast hlo_m
          have hhi_z : m - m₀ < (1 : ℤ) := by exact_mod_cast hhi_m
          omega
        subst hm_eq
        have hlen_p : (4 : ℝ)⁻¹ ^ p.1 ≤ (4 / 3 : ℝ) * len := by
          rw [norm_quadCenter hp_val.1 p.2] at hrad
          have : 1 - quadRadius p.1 = (3 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ p.1 := by dsimp [quadRadius]; ring
          linarith
        refine Finset.mem_filter.mpr ⟨hp_tr, fun x hx ↦ ?_⟩
        obtain ⟨hx1, hx2⟩ := hx
        have hx_lo : quadTurn p.1 p.2 - (1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ p.1 ≤ x := by
          have : (p.2 : ℝ) / (4 : ℝ) ^ p.1 =
              quadTurn p.1 p.2 - (1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ p.1 := by
            dsimp [quadTurn]; rw [inv_pow]; ring
          linarith
        have hx_hi : x < quadTurn p.1 p.2 + (1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ p.1 := by
          have : ((p.2 + 1 : ℕ) : ℝ) / (4 : ℝ) ^ p.1 =
              quadTurn p.1 p.2 + (1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ p.1 := by
            dsimp [quadTurn]; push_cast; rw [inv_pow]; ring
          linarith
        exact ⟨by linarith, by linarith⟩
      have hvol_J : volume (quadIco (1, 1) ∩ J) ≤ ENNReal.ofReal (3 * len) :=
        (measure_mono inter_subset_right).trans_eq <| by
          rw [Real.volume_Ico]; congr 1; ring
      calc ∑ p ∈ S, ENNReal.ofReal (1 - ‖quadCenter p.1 p.2‖ ^ 2)
          ≤ ∑ p ∈ S, ENNReal.ofReal (3 / 2) * ENNReal.ofReal ((4 : ℝ)⁻¹ ^ p.1) :=
            Finset.sum_le_sum fun p hp ↦ hpt_ub p (Finset.mem_filter.mp hp).1
        _ ≤ ∑ p ∈ (truncSubtree b 0 d (1, 1)).filter (fun p ↦ quadIco p ⊆ J),
              ENNReal.ofReal (3 / 2) * ENNReal.ofReal ((4 : ℝ)⁻¹ ^ p.1) :=
            Finset.sum_le_sum_of_subset hS_sub
        _ = ENNReal.ofReal (3 / 2) *
              ∑ p ∈ (truncSubtree b 0 d (1, 1)).filter (fun p ↦ quadIco p ⊆ J),
                ENNReal.ofReal ((4 : ℝ)⁻¹ ^ p.1) := (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal (3 / 2) * (2 * volume (quadIco (1, 1) ∩ J)) :=
            mul_le_mul_right (sum_truncSubtree_subset_le b 0 d hroot measurableSet_Ico) _
        _ ≤ ENNReal.ofReal (3 / 2) * (2 * ENNReal.ofReal (3 * len)) :=
            mul_le_mul_right (mul_le_mul_right hvol_J 2) _
        _ = ENNReal.ofReal (9 * len) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring

/-- Existence of a holomorphic Bloch function `b : DiskBlochSpace`, an
$H^\infty(\mathbb{D})$-interpolating sequence `z : ℕ → ℂ` avoiding `0`, and finite level sets
`levelFin : ℕ → Finset ℕ` achieving arbitrarily large quadratic Bloch-to-hyperbolic-log ratio on
Carleson weight at least `(1 / 4) ^ (j + 2)`. -/
theorem exists_isHInftyInterpolatingSeq_bloch_kahaneGrowth :
    ∃ (b : DiskBlochSpace) (z : ℕ → ℂ) (levelFin : ℕ → Finset ℕ),
      IsHInftyInterpolatingSeq z ∧
      (∀ n : ℕ, z n ≠ 0) ∧
      (∀ j : ℕ,
        (1 / 4 : ℝ) ^ (j + 2) ≤ ∑ n ∈ levelFin j, (1 - ‖z n‖ ^ 2) ∧
        ∀ n ∈ levelFin j,
          ((j + 1 : ℕ) : ℝ) ^ 2 * (-Real.log (1 - ‖z n‖ ^ 2)) ≤ ‖b (z n) - b 0‖ ^ 2) := by
  classical
  obtain ⟨b, hb0_re, hb_re⟩ := exists_bloch_re_eq_kahaneNode
  have hroot : ValidQuad (1, 1) := ⟨le_rfl, by norm_num⟩
  let treeSet : Set (ℕ × ℕ) := ⋃ r : ℕ, (subtreeAt b 0 r (1, 1) : Set (ℕ × ℕ))
  have htree_valid : ∀ p ∈ treeSet, ValidQuad p := fun p hp ↦ by
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hp
    exact ((subtreeAt_props b 0 r hroot).2 p hr).2.1
  have htree_inf : treeSet.Infinite := by
    refine Set.infinite_of_not_bddAbove (s := Prod.fst '' treeSet) ?_ |> fun hinf ↦
      hinf.of_image Prod.fst
    rw [not_bddAbove_iff]
    intro M
    obtain ⟨⟨p, hp⟩, hpr⟩ := subtreeAt_props b 0 (M + 1) hroot
    refine ⟨p.1, ⟨p, Set.mem_iUnion.mpr ⟨M + 1, hp⟩, rfl⟩, ?_⟩
    have := (hpr p hp).1; omega
  let sNat : Set ℕ := Nat.pairEquiv '' treeSet
  have hsNat_inf : sNat.Infinite := htree_inf.image Nat.pairEquiv.injective.injOn
  let _ : Infinite sNat := hsNat_inf.to_subtype
  let enumTree : ℕ ≃ treeSet :=
    (Nat.Subtype.orderIsoOfNat sNat).toEquiv.trans
      (Equiv.Set.image Nat.pairEquiv treeSet Nat.pairEquiv.injective).symm
  let z : ℕ → ℂ := fun n ↦ quadCenter (enumTree n).1.1 (enumTree n).1.2
  have hz_valid : ∀ n : ℕ, ValidQuad (enumTree n).1 := fun n ↦ htree_valid _ (enumTree n).2
  have hz_ball_ne : ∀ n : ℕ, z n ∈ ball (0 : ℂ) 1 ∧ z n ≠ 0 := fun n ↦
    quadCenter_mem_ball_and_ne_zero (hz_valid n).1 (enumTree n).1.2
  have hsep : IsWeaklySeparatedSeq z :=
    ⟨fun n ↦ (hz_ball_ne n).1, 1 / 3, by norm_num, fun m n hmn ↦
      pseudoHyperbolicExpr_quadCenter_ge (hz_valid m) (hz_valid n)
        (fun heq ↦ hmn (enumTree.injective (Subtype.ext heq)))⟩
  have hcarl : IsCarlesonSeq z := by
    refine ⟨32 * 9, isCarlesonSeqWith_of_carlesonSquare_bound (by norm_num)
      (fun n ↦ (hz_ball_ne n).1) fun a len hlen0 _ ↦ ?_⟩
    rw [carlesonCountingMeasure_apply z measurableSet_carlesonSquare, _root_.tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let lvlOf : treeSet → ℕ := fun x ↦ Classical.choose (Set.mem_iUnion.mp x.2)
    let D : ℕ := s.sup fun n ↦ lvlOf (enumTree n)
    have hmem_D : ∀ n ∈ s, (enumTree n).1 ∈ truncSubtree b 0 D (1, 1) := fun n hn ↦ by
      have hmem_r : (enumTree n).1 ∈ subtreeAt b 0 (lvlOf (enumTree n)) (1, 1) :=
        Classical.choose_spec (Set.mem_iUnion.mp (enumTree n).2)
      exact subtreeAt_subset_truncSubtree b (lvlOf (enumTree n)) 0 D (1, 1)
        (Finset.le_sup (f := fun k ↦ lvlOf (enumTree k)) hn) hmem_r
    let sPair : Finset (ℕ × ℕ) :=
      (s.filter (fun n ↦ z n ∈ carlesonSquare a len)).image (fun n ↦ (enumTree n).1)
    have hsPair_sub : sPair ⊆
        (truncSubtree b 0 D (1, 1)).filter (fun p ↦ quadCenter p.1 p.2 ∈ carlesonSquare a len) := by
      intro p hp
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hns, hncs⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hmem_D n hns, hncs⟩
    have hinj_pair : ∀ m ∈ s.filter (fun n ↦ z n ∈ carlesonSquare a len),
        ∀ n ∈ s.filter (fun n ↦ z n ∈ carlesonSquare a len),
          (enumTree m).1 = (enumTree n).1 → m = n :=
      fun m _ n _ h ↦ enumTree.injective (Subtype.ext h)
    calc ∑ n ∈ s, (carlesonSquare a len).indicator (fun w ↦ ENNReal.ofReal (1 - ‖w‖ ^ 2)) (z n)
        = ∑ n ∈ s.filter (fun n ↦ z n ∈ carlesonSquare a len),
            ENNReal.ofReal (1 - ‖z n‖ ^ 2) := by
          rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ z n ∈ carlesonSquare a len)]
          have hz0 : ∑ n ∈ s.filter (fun n ↦ z n ∉ carlesonSquare a len),
              (carlesonSquare a len).indicator (fun w ↦ ENNReal.ofReal (1 - ‖w‖ ^ 2)) (z n) = 0 :=
            Finset.sum_eq_zero fun n hn ↦ indicator_of_notMem (Finset.mem_filter.mp hn).2 _
          rw [hz0, add_zero]
          exact Finset.sum_congr rfl fun n hn ↦ indicator_of_mem (Finset.mem_filter.mp hn).2 _
      _ = ∑ p ∈ sPair, ENNReal.ofReal (1 - ‖quadCenter p.1 p.2‖ ^ 2) :=
          (Finset.sum_image
            (f := fun p : ℕ × ℕ ↦ ENNReal.ofReal (1 - ‖quadCenter p.1 p.2‖ ^ 2)) hinj_pair).symm
      _ ≤ ∑ p ∈ (truncSubtree b 0 D (1, 1)).filter
              (fun p ↦ quadCenter p.1 p.2 ∈ carlesonSquare a len),
            ENNReal.ofReal (1 - ‖quadCenter p.1 p.2‖ ^ 2) :=
          Finset.sum_le_sum_of_subset hsPair_sub
      _ ≤ ENNReal.ofReal (9 * len) := sum_truncSubtree_carlesonSquare_le b D a hlen0
  let levelFin : ℕ → Finset ℕ := fun j ↦
    (subtreeAt b 0 (j + 1) (1, 1)).attach.image
      fun p ↦ enumTree.symm ⟨p.1, Set.mem_iUnion.mpr ⟨j + 1, p.2⟩⟩
  refine ⟨b, z, levelFin, isHInftyInterpolatingSeq_of_weaklySeparated_of_carleson hsep hcarl,
    fun n ↦ (hz_ball_ne n).2, fun j ↦ ⟨?_, ?_⟩⟩
  · have hinj_lvl : Function.Injective
        (fun p : {p // p ∈ subtreeAt b 0 (j + 1) (1, 1)} ↦
          enumTree.symm ⟨p.1, Set.mem_iUnion.mpr ⟨j + 1, p.2⟩⟩) := fun p₁ p₂ h ↦ by
      have h1 := enumTree.symm.injective h
      exact Subtype.ext (Subtype.mk.inj h1)
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj_lvl h]
    have hsum_eq : ∑ p ∈ (subtreeAt b 0 (j + 1) (1, 1)).attach,
          (1 - ‖z (enumTree.symm ⟨p.1, Set.mem_iUnion.mpr ⟨j + 1, p.2⟩⟩)‖ ^ 2) =
        ∑ p ∈ subtreeAt b 0 (j + 1) (1, 1), (1 - ‖quadCenter p.1 p.2‖ ^ 2) := by
      rw [← Finset.sum_attach (subtreeAt b 0 (j + 1) (1, 1))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [z]
    rw [hsum_eq]
    calc (1 / 4 : ℝ) ^ (j + 2)
        = (1 / 4 : ℝ) ^ (j + 1) * (4 : ℝ)⁻¹ ^ (1 : ℕ) := by rw [pow_succ]; norm_num
      _ ≤ ∑ p ∈ subtreeAt b 0 (j + 1) (1, 1), (4 : ℝ)⁻¹ ^ p.1 :=
          sum_subtreeAt_ge b 0 (j + 1) hroot
      _ ≤ ∑ p ∈ subtreeAt b 0 (j + 1) (1, 1), (1 - ‖quadCenter p.1 p.2‖ ^ 2) :=
          Finset.sum_le_sum fun p hp ↦ (one_sub_quadCenter_norm_sq_bounds
            ((subtreeAt_props b 0 (j + 1) hroot).2 p hp).2.1.1 p.2).1
  · intro n hn
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hn
    have hzn : z (enumTree.symm ⟨p, Set.mem_iUnion.mpr ⟨j + 1, hp⟩⟩) = quadCenter p.1 p.2 := by
      simp [z]
    rw [hzn]
    have hp_val : ValidQuad p := ((subtreeAt_props b 0 (j + 1) hroot).2 p hp).2.1
    have hpow2 : 2 ^ (2 * p.1) = 4 ^ p.1 := by rw [pow_mul]; norm_num
    have hgro := subtreeAt_growth b j 0 hroot p hp
    rw [zero_add, ← hb_re (2 * p.1) p.2 (hpow2 ▸ hp_val.2)] at hgro
    have hdiff := norm_blochDyadicAvg_sub_quadCenter_le b hp_val.1 hp_val.2
    have hre_diff : |(blochDyadicAvg b (2 * p.1) p.2).re - (b (quadCenter p.1 p.2)).re| ≤
        45 * b.seminorm :=
      (Complex.abs_re_le_norm (blochDyadicAvg b (2 * p.1) p.2 - b (quadCenter p.1 p.2))).trans
        hdiff
    have hre_ge : ((j + 1 : ℕ) : ℝ) * Real.sqrt (2 * p.1 : ℝ) ≤ |(b (quadCenter p.1 p.2)).re| := by
      have htri := abs_sub_abs_le_abs_sub (blochDyadicAvg b (2 * p.1) p.2).re
        (b (quadCenter p.1 p.2)).re
      linarith
    have hnorm_ge : ((j + 1 : ℕ) : ℝ) * Real.sqrt (2 * p.1 : ℝ) ≤
        ‖b (quadCenter p.1 p.2) - b 0‖ := by
      refine hre_ge.trans ?_
      have hre0 : (b (quadCenter p.1 p.2) - b 0).re = (b (quadCenter p.1 p.2)).re := by
        simp [hb0_re]
      rw [← hre0]
      exact Complex.abs_re_le_norm _
    have hsq_ge : ((j + 1 : ℕ) : ℝ) ^ 2 * (2 * p.1 : ℝ) ≤ ‖b (quadCenter p.1 p.2) - b 0‖ ^ 2 := by
      have h := sq_le_sq₀ (by positivity) (norm_nonneg _) |>.mpr hnorm_ge
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h
    exact (mul_le_mul_of_nonneg_left (neg_log_one_sub_quadCenter_norm_sq_le hp_val.1 p.2)
      (by positivity)).trans hsq_ge

end KahaneTree

end Complex

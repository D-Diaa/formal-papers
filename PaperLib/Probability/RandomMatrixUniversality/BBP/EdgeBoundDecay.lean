module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeGreenDerivative
public import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedEnsemble

/-!
# Explicit Asymptotic Decay of the Edge Green Function Comparison Bound

This module verifies that the explicit finite-`n` Stein--cumulant comparison bound
`edgeGreenComparisonBound` vanishes as `n → ∞` at the canonical edge scales
`η = n ^ (-2/3 - 5/120)`, `Ψ = n ^ (-34/120)`, `τ = n ^ (-50/120)`, and
`pBad = 2 * n ^ (-12)`.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

private lemma tendsto_natCast_rpow_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp tendsto_natCast_atTop_atTop |>.congr fun n ↦ by
    rw [Function.comp_apply, neg_neg]

private lemma tendsto_const_mul_rpow_neg (C : ℝ) {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ α) atTop (nhds 0) := by
  simpa only [mul_zero] using (tendsto_natCast_rpow_neg hα).const_mul C

private lemma rpow_le_of_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab

private lemma rpow_mul_rpow {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b) :=
  (Real.rpow_add (Nat.cast_pos.mpr hn) a b).symm

private lemma rpow_pow_nat {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (k : ℕ) :
    ((n : ℝ) ^ a) ^ k = (n : ℝ) ^ ((k : ℝ) * a) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast ((n : ℝ) ^ a) k, ← Real.rpow_mul hn0.le, mul_comm]

private lemma rpow_div_rpow_pow {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (k : ℕ) :
    (n : ℝ) ^ a / ((n : ℝ) ^ b) ^ k = (n : ℝ) ^ (a - (k : ℝ) * b) := by
  rw [rpow_pow_nat hn, ← Real.rpow_sub (Nat.cast_pos.mpr hn)]

private lemma sqrt_mul_rpow {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) (a : ℝ) :
    Real.sqrt (C * (n : ℝ) ^ a) = Real.sqrt C * (n : ℝ) ^ (a / 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow ((n : ℝ) ^ a), ← Real.rpow_mul hn0.le,
    show a * (1 / 2) = a / 2 by ring]

private lemma mul_rpow_le {n : ℕ} (hn : 1 ≤ n) {c a b d : ℝ} (hc : 0 ≤ c) (habd : a + b ≤ d) :
    c * (n : ℝ) ^ a * (n : ℝ) ^ b ≤ c * (n : ℝ) ^ d := by
  rw [mul_assoc, rpow_mul_rpow hn]
  exact mul_le_mul_of_nonneg_left (rpow_le_of_le hn habd) hc

private lemma norm_ofReal_add_mul_I_le {E η : ℝ} (hE : 0 ≤ E) (hη : 0 ≤ η) :
    ‖(E : ℂ) + (η : ℂ) * I‖ ≤ E + η := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hE, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hη, Complex.norm_I, mul_one]


private lemma tail3_bound_at_edge {n : ℕ} (hn1 : 1 ≤ n) {μt : ℕ → ℝ} (hμt : ∀ k ≥ 1, 0 ≤ μt k)
    {CF W M : ℝ} (hCF : 1 ≤ CF) (hW : 1 ≤ W) (hM_nn : 0 ≤ M)
    (hM_le : M ≤ W * (n : ℝ) ^ ((85 : ℝ) / 120)) :
    let τ : ℝ := (n : ℝ) ^ (-(50 : ℝ) / 120)
    let pBad : ℝ := 2 * (n : ℝ) ^ (-(12 : ℝ))
    let Mglob3 : ℝ := 1000 * CF * M ^ 3
    let Cg3 : ℝ := 1000 * CF * W ^ 3
    Mglob3 / (2 * τ ^ 180) * (μt (3 + 180) * (n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2)) +
      (n : ℝ)⁻¹ * (Mglob3 / τ ^ 180 * (μt (1 + 180) * (n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2))) +
      (pBad + μt (3 + 180) * (n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2) / τ ^ (3 + 180)) *
        (Mglob3 / 2 * (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
          (n : ℝ)⁻¹ * Mglob3 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) ≤
      (Cg3 / 2 * μt 183 + Cg3 * μt 181 +
        (2 + μt 183) * (Cg3 / 2 * μt 3 + Cg3 * μt 1)) * (n : ℝ) ^ (-(10 : ℝ)) := by
  intro τ pBad Mglob3 Cg3
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hμ1 := hμt 1 (by omega); have hμ3 := hμt 3 (by omega)
  have hμ181 := hμt 181 (by omega); have hμ183 := hμt 183 (by omega)
  have hinv_n : (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one (n : ℝ)).symm
  have hMg3_le : Mglob3 ≤ Cg3 * (n : ℝ) ^ ((255 : ℝ) / 120) := by
    have hpow : M ^ 3 ≤ W ^ 3 * (n : ℝ) ^ ((255 : ℝ) / 120) := by
      calc M ^ 3 ≤ (W * (n : ℝ) ^ ((85 : ℝ) / 120)) ^ 3 := pow_le_pow_left₀ hM_nn hM_le 3
        _ = W ^ 3 * ((n : ℝ) ^ ((85 : ℝ) / 120)) ^ 3 := by ring
        _ = W ^ 3 * (n : ℝ) ^ ((255 : ℝ) / 120) := by rw [rpow_pow_nat hn1]; congr 2; norm_num
    dsimp only [Mglob3, Cg3]; nlinarith
  have hdiv183 : (n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2) / τ ^ 180 = (n : ℝ) ^ (-(33 : ℝ) / 2) := by
    dsimp only [τ]; rw [rpow_div_rpow_pow hn1]; congr 1; norm_num
  have hdiv181 : (n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2) / τ ^ 180 = (n : ℝ) ^ (-(31 : ℝ) / 2) := by
    dsimp only [τ]; rw [rpow_div_rpow_pow hn1]; congr 1; norm_num
  have hp183 : (n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2) / τ ^ (3 + 180) ≤ (n : ℝ) ^ (-(12 : ℝ)) := by
    dsimp only [τ]; rw [rpow_div_rpow_pow hn1]; exact rpow_le_of_le hn1 (by norm_num)
  have ht1 : Mglob3 / (2 * τ ^ 180) * (μt (3 + 180) * (n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2)) ≤
      Cg3 / 2 * μt 183 * (n : ℝ) ^ (-(10 : ℝ)) := by
    have hrew : Mglob3 / (2 * τ ^ 180) * (μt (3 + 180) * (n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2)) =
        Mglob3 / 2 * μt 183 * ((n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2) / τ ^ 180) := by ring
    rw [hrew, hdiv183]
    calc Mglob3 / 2 * μt 183 * (n : ℝ) ^ (-(33 : ℝ) / 2)
        ≤ Cg3 / 2 * μt 183 * (n : ℝ) ^ ((255 : ℝ) / 120) * (n : ℝ) ^ (-(33 : ℝ) / 2) := by
          have := mul_le_mul_of_nonneg_right hMg3_le (by positivity :
            0 ≤ μt 183 / 2 * (n : ℝ) ^ (-(33 : ℝ) / 2))
          linarith
      _ ≤ Cg3 / 2 * μt 183 * (n : ℝ) ^ (-(10 : ℝ)) :=
          mul_rpow_le hn1 (by positivity) (by norm_num)
  have ht2 : (n : ℝ)⁻¹ * (Mglob3 / τ ^ 180 *
      (μt (1 + 180) * (n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2))) ≤
      Cg3 * μt 181 * (n : ℝ) ^ (-(10 : ℝ)) := by
    have hrew : (n : ℝ)⁻¹ * (Mglob3 / τ ^ 180 *
        (μt (1 + 180) * (n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2))) =
        Mglob3 * μt 181 * ((n : ℝ)⁻¹ * ((n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2) / τ ^ 180)) := by ring
    rw [hrew, hdiv181, hinv_n, rpow_mul_rpow hn1]
    calc Mglob3 * μt 181 * (n : ℝ) ^ (-(1 : ℝ) + -(31 : ℝ) / 2)
        ≤ Cg3 * μt 181 * (n : ℝ) ^ ((255 : ℝ) / 120) *
            (n : ℝ) ^ (-(1 : ℝ) + -(31 : ℝ) / 2) := by
          have := mul_le_mul_of_nonneg_right hMg3_le (by positivity :
            0 ≤ μt 181 * (n : ℝ) ^ (-(1 : ℝ) + -(31 : ℝ) / 2))
          linarith
      _ ≤ Cg3 * μt 181 * (n : ℝ) ^ (-(10 : ℝ)) := mul_rpow_le hn1 (by positivity) (by norm_num)
  have ht3 : (pBad + μt (3 + 180) * (n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2) / τ ^ (3 + 180)) *
      (Mglob3 / 2 * (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
        (n : ℝ)⁻¹ * Mglob3 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) ≤
      (2 + μt 183) * (Cg3 / 2 * μt 3 + Cg3 * μt 1) * (n : ℝ) ^ (-(10 : ℝ)) := by
    have ha : pBad + μt (3 + 180) * (n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2) / τ ^ (3 + 180) ≤
        (2 + μt 183) * (n : ℝ) ^ (-(12 : ℝ)) := by
      rw [mul_div_assoc]; dsimp only [pBad]; linarith [mul_le_mul_of_nonneg_left hp183 hμ183]
    have h12 : (n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 2) = (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [hinv_n, rpow_mul_rpow hn1]; congr 1; norm_num
    have hrew : Mglob3 / 2 * (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
        (n : ℝ)⁻¹ * Mglob3 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) =
        Mglob3 * (μt 3 / 2 + μt 1) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      linear_combination Mglob3 * μt 1 * h12
    have hb : Mglob3 / 2 * (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
        (n : ℝ)⁻¹ * Mglob3 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) ≤
        (Cg3 / 2 * μt 3 + Cg3 * μt 1) * (n : ℝ) ^ ((75 : ℝ) / 120) := by
      rw [hrew]
      calc Mglob3 * (μt 3 / 2 + μt 1) * (n : ℝ) ^ (-(3 : ℝ) / 2)
          ≤ (Cg3 / 2 * μt 3 + Cg3 * μt 1) * (n : ℝ) ^ ((255 : ℝ) / 120) *
              (n : ℝ) ^ (-(3 : ℝ) / 2) := by
            have := mul_le_mul_of_nonneg_right hMg3_le (by positivity :
              0 ≤ (μt 3 / 2 + μt 1) * (n : ℝ) ^ (-(3 : ℝ) / 2))
            linarith
        _ ≤ _ := mul_rpow_le hn1 (by positivity) (by norm_num)
    have hnn_b : 0 ≤ Mglob3 / 2 * (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
        (n : ℝ)⁻¹ * Mglob3 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) := by positivity
    calc _ ≤ ((2 + μt 183) * (n : ℝ) ^ (-(12 : ℝ))) *
          ((Cg3 / 2 * μt 3 + Cg3 * μt 1) * (n : ℝ) ^ ((75 : ℝ) / 120)) :=
          mul_le_mul ha hb hnn_b (by positivity)
      _ = (2 + μt 183) * (Cg3 / 2 * μt 3 + Cg3 * μt 1) * (n : ℝ) ^ (-(12 : ℝ)) *
          (n : ℝ) ^ ((75 : ℝ) / 120) := by ring
      _ ≤ _ := mul_rpow_le hn1 (by positivity) (by norm_num)
  linarith

private def edgeCancelConst (γMax C₀ CF W : ℝ) (μ : ℕ → ℝ) : ℝ :=
  let μt : ℕ → ℝ := trigInterpMomentBound μ gaussianMomentBound
  let Cg3 : ℝ := 1000 * CF * W ^ 3
  let Ct3 : ℝ := Cg3 / 2 * μt 183 + Cg3 * μt 181 +
    (2 + μt 183) * (Cg3 / 2 * μt 3 + Cg3 * μt 1)
  (1 + Real.sqrt γMax) * (
    4 * γMax * (1600 * CF * C₀ ^ 2 * (μt 3 / 2 + μt 1) + Ct3) +
    4 * (8000 * CF * C₀ ^ 3 * (μt 3 / 2 + μt 1) + Ct3) +
    γMax * (10 * CF + 24 * CF * (W + C₀) * W) +
    (20 * CF * C₀ + 24 * CF * (W + C₀) * W))

private def edgeCoordConst (γMax C₀ CF W : ℝ) (μ : ℕ → ℝ) : ℝ :=
  let μt : ℕ → ℝ := trigInterpMomentBound μ gaussianMomentBound
  let Cg5 : ℝ := (10 : ℝ) ^ 6 * CF * W ^ 5
  let Cbc : ℝ := edgeCancelConst γMax C₀ CF W μ
  let Mloc5 : ℝ := 32 * (10 : ℝ) ^ 6 * CF * C₀ ^ 5
  μ 3 * (1760 * CF * C₀ ^ 2 + 2 * (110 * CF * W ^ 4 + 8 * CF * C₀ ^ 2 * W) + 8 * C₀ ^ 2 * Cbc) +
    (μ 4 + 3) * (32000 * CF * C₀ ^ 3 + 4000 * CF * W ^ 4) +
    (Mloc5 * μt 5 + Cg5 * μt 185 + μ 3 * (Mloc5 * μt 2 + Cg5 * μt 182) +
      (μ 4 + 3) * (Mloc5 * μt 1 + Cg5 * μt 181)) +
    (2 + μt 185) * (Cg5 * μt 5 + μ 3 * (Cg5 * μt 2) + (μ 4 + 3) * (Cg5 * μt 1))

private lemma tail5_bound_at_edge {n : ℕ} (hn1 : 1 ≤ n) {μ : ℕ → ℝ}
    (hμ : ∀ k ≥ 1, 0 < μ k) {C₀ CF W M : ℝ} (hC₀ : 1 ≤ C₀) (hCF : 1 ≤ CF) (hW : 1 ≤ W)
    (hM_nn : 0 ≤ M) (hM_le : M ≤ W * (n : ℝ) ^ ((85 : ℝ) / 120)) :
    let τ : ℝ := (n : ℝ) ^ (-(50 : ℝ) / 120)
    let pBad : ℝ := 2 * (n : ℝ) ^ (-(12 : ℝ))
    let μt : ℕ → ℝ := trigInterpMomentBound μ gaussianMomentBound
    let Cg5 : ℝ := (10 : ℝ) ^ 6 * CF * W ^ 5
    let Mloc5 : ℝ := 32 * (10 : ℝ) ^ 6 * CF * C₀ ^ 5
    let Mglob5 : ℝ := (10 : ℝ) ^ 6 * CF * M ^ 5
    (Mloc5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
      Mglob5 / τ ^ 180 * (μt (5 + 180) * (n : ℝ) ^ (-((5 + 180 : ℕ) : ℝ) / 2)) +
      (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) *
        (Mloc5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2)) +
          Mglob5 / τ ^ 180 * (μt (2 + 180) * (n : ℝ) ^ (-((2 + 180 : ℕ) : ℝ) / 2))) +
      ((μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ))) *
        (Mloc5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) +
          Mglob5 / τ ^ 180 * (μt (1 + 180) * (n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2)))) +
    (pBad + μt (5 + 180) * (n : ℝ) ^ (-((5 + 180 : ℕ) : ℝ) / 2) / τ ^ (5 + 180)) *
      (Mglob5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
        (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) * (Mglob5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2))) +
        ((μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ))) * (Mglob5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)))) ≤
      ((Mloc5 * μt 5 + Cg5 * μt 185 + μ 3 * (Mloc5 * μt 2 + Cg5 * μt 182) +
        (μ 4 + 3) * (Mloc5 * μt 1 + Cg5 * μt 181)) +
      (2 + μt 185) * (Cg5 * μt 5 + μ 3 * (Cg5 * μt 2) + (μ 4 + 3) * (Cg5 * μt 1))) *
        (n : ℝ) ^ (-(248 : ℝ) / 120) := by
  intro τ pBad μt Cg5 Mloc5 Mglob5
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hμt : ∀ k ≥ 1, 0 ≤ μt k := fun k hk ↦ by
    dsimp only [μt]; rw [trigInterpMomentBound_def]
    have h1 := hμ k hk; have h2 := gaussianMomentBound_pos k; positivity
  have hμ1 := hμt 1 (by omega); have hμ2 := hμt 2 (by omega)
  have hμ5 := hμt 5 (by omega); have hμ181 := hμt 181 (by omega)
  have hμ182 := hμt 182 (by omega); have hμ185 := hμt 185 (by omega)
  have hμ3o := (hμ 3 (by omega)).le; have hμ4o := (hμ 4 (by omega)).le
  have hMg5_le : Mglob5 ≤ Cg5 * (n : ℝ) ^ ((425 : ℝ) / 120) := by
    have hpow : M ^ 5 ≤ W ^ 5 * (n : ℝ) ^ ((425 : ℝ) / 120) := by
      calc M ^ 5 ≤ (W * (n : ℝ) ^ ((85 : ℝ) / 120)) ^ 5 := pow_le_pow_left₀ hM_nn hM_le 5
        _ = W ^ 5 * ((n : ℝ) ^ ((85 : ℝ) / 120)) ^ 5 := by ring
        _ = W ^ 5 * (n : ℝ) ^ ((425 : ℝ) / 120) := by rw [rpow_pow_nat hn1]; congr 2; norm_num
    have h1 := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (10 : ℝ) ^ 6 * CF)
    dsimp only [Mglob5, Cg5]; linarith
  have h32 : (n : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(2 : ℝ) / 2) = (n : ℝ) ^ (-(5 : ℝ) / 2) := by
    rw [rpow_mul_rpow hn1]; congr 1; norm_num
  have h41 : (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / 2) = (n : ℝ) ^ (-(5 : ℝ) / 2) := by
    rw [rpow_mul_rpow hn1]; congr 1; norm_num
  have hdiv185 : (n : ℝ) ^ (-((5 + 180 : ℕ) : ℝ) / 2) / τ ^ 180 = (n : ℝ) ^ (-(35 : ℝ) / 2) := by
    dsimp only [τ]; rw [rpow_div_rpow_pow hn1]; congr 1; norm_num
  have hdiv182 : (n : ℝ) ^ (-((2 + 180 : ℕ) : ℝ) / 2) / τ ^ 180 = (n : ℝ) ^ (-(16 : ℝ)) := by
    dsimp only [τ]; rw [rpow_div_rpow_pow hn1]; congr 1; norm_num
  have hdiv181 : (n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2) / τ ^ 180 = (n : ℝ) ^ (-(31 : ℝ) / 2) := by
    dsimp only [τ]; rw [rpow_div_rpow_pow hn1]; congr 1; norm_num
  have hblock3 :
      (Mloc5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
        Mglob5 / τ ^ 180 * (μt (5 + 180) * (n : ℝ) ^ (-((5 + 180 : ℕ) : ℝ) / 2)) +
        (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) *
          (Mloc5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2)) +
            Mglob5 / τ ^ 180 * (μt (2 + 180) * (n : ℝ) ^ (-((2 + 180 : ℕ) : ℝ) / 2))) +
        ((μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ))) *
          (Mloc5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) +
            Mglob5 / τ ^ 180 * (μt (1 + 180) * (n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2)))) ≤
      (Mloc5 * μt 5 + Cg5 * μt 185 + μ 3 * (Mloc5 * μt 2 + Cg5 * μt 182) +
        (μ 4 + 3) * (Mloc5 * μt 1 + Cg5 * μt 181)) * (n : ℝ) ^ (-(248 : ℝ) / 120) := by
    have ht5 : Mglob5 / τ ^ 180 * (μt (5 + 180) * (n : ℝ) ^ (-((5 + 180 : ℕ) : ℝ) / 2)) ≤
        Cg5 * μt 185 * (n : ℝ) ^ (-(248 : ℝ) / 120) := by
      have hrew : Mglob5 / τ ^ 180 * (μt (5 + 180) * (n : ℝ) ^ (-((5 + 180 : ℕ) : ℝ) / 2)) =
          Mglob5 * μt 185 * ((n : ℝ) ^ (-((5 + 180 : ℕ) : ℝ) / 2) / τ ^ 180) := by ring
      rw [hrew, hdiv185]
      have h1 := mul_le_mul_of_nonneg_right hMg5_le (by positivity :
        0 ≤ μt 185 * (n : ℝ) ^ (-(35 : ℝ) / 2))
      exact (by linarith : _ ≤ Cg5 * μt 185 * (n : ℝ) ^ ((425 : ℝ) / 120) *
        (n : ℝ) ^ (-(35 : ℝ) / 2)).trans (mul_rpow_le hn1 (by positivity) (by norm_num))
    have ht2 : (n : ℝ) ^ (-(3 : ℝ) / 2) *
        (Mglob5 / τ ^ 180 * (μt (2 + 180) * (n : ℝ) ^ (-((2 + 180 : ℕ) : ℝ) / 2))) ≤
        Cg5 * μt 182 * (n : ℝ) ^ (-(248 : ℝ) / 120) := by
      have hrew : (n : ℝ) ^ (-(3 : ℝ) / 2) *
          (Mglob5 / τ ^ 180 * (μt (2 + 180) * (n : ℝ) ^ (-((2 + 180 : ℕ) : ℝ) / 2))) =
          Mglob5 * μt 182 * ((n : ℝ) ^ (-(3 : ℝ) / 2) *
            ((n : ℝ) ^ (-((2 + 180 : ℕ) : ℝ) / 2) / τ ^ 180)) := by ring
      rw [hrew, hdiv182, rpow_mul_rpow hn1]
      have h1 := mul_le_mul_of_nonneg_right hMg5_le (by positivity :
        0 ≤ μt 182 * (n : ℝ) ^ (-(3 : ℝ) / 2 + -(16 : ℝ)))
      exact (by linarith : _ ≤ Cg5 * μt 182 * (n : ℝ) ^ ((425 : ℝ) / 120) *
        (n : ℝ) ^ (-(3 : ℝ) / 2 + -(16 : ℝ))).trans (mul_rpow_le hn1 (by positivity) (by norm_num))
    have ht1 : (n : ℝ) ^ (-(2 : ℝ)) *
        (Mglob5 / τ ^ 180 * (μt (1 + 180) * (n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2))) ≤
        Cg5 * μt 181 * (n : ℝ) ^ (-(248 : ℝ) / 120) := by
      have hrew : (n : ℝ) ^ (-(2 : ℝ)) *
          (Mglob5 / τ ^ 180 * (μt (1 + 180) * (n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2))) =
          Mglob5 * μt 181 * ((n : ℝ) ^ (-(2 : ℝ)) *
            ((n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2) / τ ^ 180)) := by ring
      rw [hrew, hdiv181, rpow_mul_rpow hn1]
      have h1 := mul_le_mul_of_nonneg_right hMg5_le (by positivity :
        0 ≤ μt 181 * (n : ℝ) ^ (-(2 : ℝ) + -(31 : ℝ) / 2))
      exact (by linarith : _ ≤ Cg5 * μt 181 * (n : ℝ) ^ ((425 : ℝ) / 120) *
        (n : ℝ) ^ (-(2 : ℝ) + -(31 : ℝ) / 2)).trans (mul_rpow_le hn1 (by positivity) (by norm_num))
    have hloc : Mloc5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
        μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) * (Mloc5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2))) +
        (μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ)) * (Mloc5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) ≤
        (Mloc5 * μt 5 + μ 3 * (Mloc5 * μt 2) + (μ 4 + 3) * (Mloc5 * μt 1)) *
          (n : ℝ) ^ (-(248 : ℝ) / 120) := by
      have hrew : Mloc5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
          μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) * (Mloc5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2))) +
          (μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ)) * (Mloc5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) =
          (Mloc5 * μt 5 + μ 3 * (Mloc5 * μt 2) + (μ 4 + 3) * (Mloc5 * μt 1)) *
            (n : ℝ) ^ (-(5 : ℝ) / 2) := by
        linear_combination μ 3 * Mloc5 * μt 2 * h32 + (μ 4 + 3) * Mloc5 * μt 1 * h41
      rw [hrew]; exact mul_le_mul_of_nonneg_left (rpow_le_of_le hn1 (by norm_num)) (by positivity)
    have h2' := mul_le_mul_of_nonneg_left ht2 hμ3o
    have h1' := mul_le_mul_of_nonneg_left ht1 (by linarith : 0 ≤ μ 4 + 3)
    linarith
  have hblock4 :
      (pBad + μt (5 + 180) * (n : ℝ) ^ (-((5 + 180 : ℕ) : ℝ) / 2) / τ ^ (5 + 180)) *
        (Mglob5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
          (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) * (Mglob5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2))) +
          ((μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ))) * (Mglob5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)))) ≤
      (2 + μt 185) * (Cg5 * μt 5 + μ 3 * (Cg5 * μt 2) + (μ 4 + 3) * (Cg5 * μt 1)) *
        (n : ℝ) ^ (-(248 : ℝ) / 120) := by
    have hp185 : (n : ℝ) ^ (-((5 + 180 : ℕ) : ℝ) / 2) / τ ^ (5 + 180) ≤ (n : ℝ) ^ (-(12 : ℝ)) := by
      dsimp only [τ]; rw [rpow_div_rpow_pow hn1]; exact rpow_le_of_le hn1 (by norm_num)
    have ha : pBad + μt (5 + 180) * (n : ℝ) ^ (-((5 + 180 : ℕ) : ℝ) / 2) / τ ^ (5 + 180) ≤
        (2 + μt 185) * (n : ℝ) ^ (-(12 : ℝ)) := by
      rw [mul_div_assoc]; dsimp only [pBad]; linarith [mul_le_mul_of_nonneg_left hp185 hμ185]
    have hrew : Mglob5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
        (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) * (Mglob5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2))) +
        ((μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ))) * (Mglob5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) =
        Mglob5 * (μt 5 + μ 3 * μt 2 + (μ 4 + 3) * μt 1) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
      linear_combination μ 3 * Mglob5 * μt 2 * h32 + (μ 4 + 3) * Mglob5 * μt 1 * h41
    have hb : Mglob5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
        (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) * (Mglob5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2))) +
        ((μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ))) * (Mglob5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) ≤
        (Cg5 * μt 5 + μ 3 * (Cg5 * μt 2) + (μ 4 + 3) * (Cg5 * μt 1)) *
          (n : ℝ) ^ ((125 : ℝ) / 120) := by
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_right hMg5_le (by positivity :
        0 ≤ (μt 5 + μ 3 * μt 2 + (μ 4 + 3) * μt 1) * (n : ℝ) ^ (-(5 : ℝ) / 2))
      exact (by linarith : _ ≤ (Cg5 * μt 5 + μ 3 * (Cg5 * μt 2) + (μ 4 + 3) * (Cg5 * μt 1)) *
        (n : ℝ) ^ ((425 : ℝ) / 120) * (n : ℝ) ^ (-(5 : ℝ) / 2)).trans
        (mul_rpow_le hn1 (by positivity) (by norm_num))
    have hmul := mul_le_mul ha hb (by positivity) (by positivity)
    exact (by linarith : _ ≤ (2 + μt 185) * (Cg5 * μt 5 + μ 3 * (Cg5 * μt 2) +
      (μ 4 + 3) * (Cg5 * μt 1)) * (n : ℝ) ^ (-(12 : ℝ)) * (n : ℝ) ^ ((125 : ℝ) / 120)).trans
      (mul_rpow_le hn1 (by positivity) (by norm_num))
  linarith

private lemma bcancel_bound_at_edge {p n : ℕ} (hn1 : 1 ≤ n) {γMax : ℝ} (hγMax : 0 < γMax)
    (hp_le : (p : ℝ) ≤ γMax * n) {μ : ℕ → ℝ} (hμ : ∀ k ≥ 1, 0 < μ k)
    {C₀ CF W M : ℝ} (hC₀ : 1 ≤ C₀) (hCF : 1 ≤ CF) (hW : 1 ≤ W)
    (hM_nn : 0 ≤ M) (hM_le : M ≤ W * (n : ℝ) ^ ((85 : ℝ) / 120)) :
    let γn : ℝ := (p : ℝ) / n
    let Ψ : ℝ := (n : ℝ) ^ (-(34 : ℝ) / 120)
    let τ : ℝ := (n : ℝ) ^ (-(50 : ℝ) / 120)
    let pBad : ℝ := 2 * (n : ℝ) ^ (-(12 : ℝ))
    let μt : ℕ → ℝ := trigInterpMomentBound μ gaussianMomentBound
    let Mglob3 : ℝ := 1000 * CF * M ^ 3
    let tail3 : ℝ :=
      Mglob3 / (2 * τ ^ 180) * (μt (3 + 180) * (n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2)) +
      (n : ℝ)⁻¹ * (Mglob3 / τ ^ 180 * (μt (1 + 180) * (n : ℝ) ^ (-((1 + 180 : ℕ) : ℝ) / 2))) +
      (pBad + μt (3 + 180) * (n : ℝ) ^ (-((3 + 180 : ℕ) : ℝ) / 2) / τ ^ (3 + 180)) *
        (Mglob3 / 2 * (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
          (n : ℝ)⁻¹ * Mglob3 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)))
    (1 + Real.sqrt γn) * (
      4 * (p : ℝ) * (1600 * CF * C₀ ^ 2 * Ψ *
          (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
            (n : ℝ)⁻¹ * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) + tail3) +
      4 * (8000 * CF * C₀ ^ 3 *
          (μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
            (n : ℝ)⁻¹ * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) + tail3) +
      γn * (10 * CF * Ψ ^ 2 + pBad * (12 * CF * (M + C₀) * M)) +
      (n : ℝ)⁻¹ * (20 * CF * C₀ * Ψ + pBad * (12 * CF * (M + C₀) * M))) ≤
    edgeCancelConst γMax C₀ CF W μ * (n : ℝ) ^ (-(68 : ℝ) / 120) := by
  intro γn Ψ τ pBad μt Mglob3 tail3
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hγn_le : γn ≤ γMax := (div_le_iff₀ hn0).mpr hp_le
  have hμt : ∀ k ≥ 1, 0 ≤ μt k := fun k hk ↦ by
    dsimp only [μt]; rw [trigInterpMomentBound_def]
    have h1 := hμ k hk; have h2 := gaussianMomentBound_pos k; positivity
  have hμ1 := hμt 1 (by omega); have hμ3 := hμt 3 (by omega)
  have hμ181 := hμt 181 (by omega); have hμ183 := hμt 183 (by omega)
  have hΨ_pos : 0 < Ψ := Real.rpow_pos_of_pos hn0 _
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hn0 _
  have hpBad_nn : 0 ≤ pBad := by dsimp only [pBad]; positivity
  have hinv_n : (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one (n : ℝ)).symm
  have hΨ_sq : Ψ ^ 2 = (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    dsimp only [Ψ]; rw [sq, rpow_mul_rpow hn1]; congr 1; norm_num
  have h85_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((85 : ℝ) / 120) :=
    (Real.rpow_zero (n : ℝ)).symm.trans_le (rpow_le_of_le hn1 (by norm_num))
  set Cg3 : ℝ := 1000 * CF * W ^ 3
  set Ct3 : ℝ := Cg3 / 2 * μt 183 + Cg3 * μt 181 + (2 + μt 183) * (Cg3 / 2 * μt 3 + Cg3 * μt 1)
  have htail3_nn : 0 ≤ tail3 := by dsimp only [tail3, Mglob3]; positivity
  have htail3' : tail3 ≤ Ct3 * (n : ℝ) ^ (-(10 : ℝ)) :=
    tail3_bound_at_edge hn1 hμt hCF hW hM_nn hM_le
  have hμ31 : μt 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
      (n : ℝ)⁻¹ * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) =
      (μt 3 / 2 + μt 1) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
    have h1 : (n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 2) = (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [hinv_n, rpow_mul_rpow hn1]; congr 1; norm_num
    linear_combination μt 1 * h1
  have hpBad_M2 : pBad * (12 * CF * (M + C₀) * M) ≤
      24 * CF * (W + C₀) * W * (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    have hMC : (M + C₀) * M ≤ (W + C₀) * W * (n : ℝ) ^ ((170 : ℝ) / 120) := by
      have hMC1 : M + C₀ ≤ (W + C₀) * (n : ℝ) ^ ((85 : ℝ) / 120) :=
        (add_le_add hM_le (le_mul_of_one_le_right (by linarith) h85_ge1)).trans_eq
          (add_mul W C₀ _).symm
      calc (M + C₀) * M
          ≤ ((W + C₀) * (n : ℝ) ^ ((85 : ℝ) / 120)) * (W * (n : ℝ) ^ ((85 : ℝ) / 120)) :=
            mul_le_mul hMC1 hM_le hM_nn (by positivity)
        _ = (W + C₀) * W * (n : ℝ) ^ ((85 : ℝ) / 120) * (n : ℝ) ^ ((85 : ℝ) / 120) := by ring
        _ ≤ _ := mul_rpow_le hn1 (by positivity) (by norm_num)
    calc pBad * (12 * CF * (M + C₀) * M)
        ≤ 24 * CF * (W + C₀) * W * (n : ℝ) ^ (-(12 : ℝ)) * (n : ℝ) ^ ((170 : ℝ) / 120) := by
          have := mul_le_mul_of_nonneg_left hMC (by positivity :
            0 ≤ 2 * (n : ℝ) ^ (-(12 : ℝ)) * (12 * CF))
          dsimp only [pBad]; linarith
      _ ≤ _ := mul_rpow_le hn1 (by positivity) (by norm_num)
  have hA : (p : ℝ) * (Ψ * (n : ℝ) ^ (-(3 : ℝ) / 2)) ≤ γMax * (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    have h1 : (p : ℝ) * (Ψ * (n : ℝ) ^ (-(3 : ℝ) / 2)) ≤
        γMax * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(34 : ℝ) / 120 + -(3 : ℝ) / 2) := by
      dsimp only [Ψ]; rw [Real.rpow_one, ← rpow_mul_rpow hn1]
      have := mul_le_mul_of_nonneg_right hp_le (by positivity :
        0 ≤ (n : ℝ) ^ (-(34 : ℝ) / 120) * (n : ℝ) ^ (-(3 : ℝ) / 2))
      linarith
    exact h1.trans (mul_rpow_le hn1 hγMax.le (by norm_num))
  have hB : (p : ℝ) * tail3 ≤ γMax * Ct3 * (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    have h1 : (p : ℝ) * tail3 ≤ γMax * Ct3 * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(10 : ℝ)) := by
      rw [Real.rpow_one]
      have := mul_le_mul hp_le htail3' htail3_nn (by positivity); linarith
    exact h1.trans (mul_rpow_le hn1 (by positivity) (by norm_num))
  have hb1 : 4 * (p : ℝ) * (1600 * CF * C₀ ^ 2 * Ψ *
      ((μt 3 / 2 + μt 1) * (n : ℝ) ^ (-(3 : ℝ) / 2)) + tail3) ≤
      4 * γMax * (1600 * CF * C₀ ^ 2 * (μt 3 / 2 + μt 1) + Ct3) *
        (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    have := mul_le_mul_of_nonneg_left hA (by positivity :
      0 ≤ 4 * (1600 * CF * C₀ ^ 2 * (μt 3 / 2 + μt 1)))
    linarith
  have hb2 : 4 * (8000 * CF * C₀ ^ 3 * ((μt 3 / 2 + μt 1) * (n : ℝ) ^ (-(3 : ℝ) / 2)) + tail3) ≤
      4 * (8000 * CF * C₀ ^ 3 * (μt 3 / 2 + μt 1) + Ct3) * (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    have h1 := rpow_le_of_le hn1 (show -(3 : ℝ) / 2 ≤ -(68 : ℝ) / 120 by norm_num)
    have h2 := htail3'.trans (mul_le_mul_of_nonneg_left
      (rpow_le_of_le hn1 (show -(10 : ℝ) ≤ -(68 : ℝ) / 120 by norm_num)) (by positivity))
    have := mul_le_mul_of_nonneg_left h1 (by positivity :
      0 ≤ 4 * (8000 * CF * C₀ ^ 3 * (μt 3 / 2 + μt 1)))
    linarith
  have hb3 : γn * (10 * CF * Ψ ^ 2 + pBad * (12 * CF * (M + C₀) * M)) ≤
      γMax * (10 * CF + 24 * CF * (W + C₀) * W) * (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    rw [hΨ_sq]
    have h1 := mul_le_mul hγn_le (by linarith : 10 * CF * (n : ℝ) ^ (-(68 : ℝ) / 120) +
        pBad * (12 * CF * (M + C₀) * M) ≤
        (10 * CF + 24 * CF * (W + C₀) * W) * (n : ℝ) ^ (-(68 : ℝ) / 120))
      (by positivity) hγMax.le
    linarith
  have hb4 : (n : ℝ)⁻¹ * (20 * CF * C₀ * Ψ + pBad * (12 * CF * (M + C₀) * M)) ≤
      (20 * CF * C₀ + 24 * CF * (W + C₀) * W) * (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    have h1 : (n : ℝ)⁻¹ * Ψ ≤ (n : ℝ) ^ (-(68 : ℝ) / 120) := by
      dsimp only [Ψ]; rw [hinv_n, rpow_mul_rpow hn1]; exact rpow_le_of_le hn1 (by norm_num)
    have h2 :=
      (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hn_ge1)).trans hpBad_M2
    rw [mul_add]; linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 20 * CF * C₀)]
  rw [edgeCancelConst, hμ31]
  have hsqrt : 1 + Real.sqrt γn ≤ 1 + Real.sqrt γMax := by linarith [Real.sqrt_le_sqrt hγn_le]
  have hsum_le :
      4 * (p : ℝ) * (1600 * CF * C₀ ^ 2 * Ψ *
          ((μt 3 / 2 + μt 1) * (n : ℝ) ^ (-(3 : ℝ) / 2)) + tail3) +
        4 * (8000 * CF * C₀ ^ 3 * ((μt 3 / 2 + μt 1) * (n : ℝ) ^ (-(3 : ℝ) / 2)) + tail3) +
        γn * (10 * CF * Ψ ^ 2 + pBad * (12 * CF * (M + C₀) * M)) +
        (n : ℝ)⁻¹ * (20 * CF * C₀ * Ψ + pBad * (12 * CF * (M + C₀) * M)) ≤
      (4 * γMax * (1600 * CF * C₀ ^ 2 * (μt 3 / 2 + μt 1) + Ct3) +
        4 * (8000 * CF * C₀ ^ 3 * (μt 3 / 2 + μt 1) + Ct3) +
        γMax * (10 * CF + 24 * CF * (W + C₀) * W) +
        (20 * CF * C₀ + 24 * CF * (W + C₀) * W)) * (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    linarith
  exact (mul_le_mul hsqrt hsum_le (by positivity) (by positivity)).trans_eq (by ring)

private lemma edgeGreenCoordBound_le_rpow {p n : ℕ} (hn1 : 1 ≤ n) {γMax : ℝ} (hγMax : 0 < γMax)
    (hp_le : (p : ℝ) ≤ γMax * n) {μ : ℕ → ℝ} (hμ : ∀ k ≥ 1, 0 < μ k)
    {C₀ CF W E₁ E₂ : ℝ} (hC₀ : 1 ≤ C₀) (hCF : 1 ≤ CF) (hW : 1 ≤ W)
    (hE1_nn : 0 ≤ E₁) (hE1_hi : E₁ + 1 ≤ W) (hE2_nn : 0 ≤ E₂) (hE2_hi : E₂ + 1 ≤ W) :
    let η : ℝ := (n : ℝ) ^ (-(2 : ℝ) / 3 - (5 : ℝ) / 120)
    let Ψ : ℝ := (n : ℝ) ^ (-(34 : ℝ) / 120)
    let τ : ℝ := (n : ℝ) ^ (-(50 : ℝ) / 120)
    let pBad : ℝ := 2 * (n : ℝ) ^ (-(12 : ℝ))
    0 ≤ edgeGreenCoordBound p n 180 μ E₁ E₂ η C₀ Ψ τ CF pBad ∧
    edgeGreenCoordBound p n 180 μ E₁ E₂ η C₀ Ψ τ CF pBad ≤
      edgeCoordConst γMax C₀ CF W μ * (n : ℝ) ^ (-(248 : ℝ) / 120) := by
  intro η Ψ τ pBad
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set μt : ℕ → ℝ := trigInterpMomentBound μ gaussianMomentBound
  have hμt : ∀ k ≥ 1, 0 ≤ μt k := fun k hk ↦ by
    dsimp only [μt]; rw [trigInterpMomentBound_def]
    have h1 := hμ k hk; have h2 := gaussianMomentBound_pos k; positivity
  have hμ1 := hμt 1 (by omega); have hμ2 := hμt 2 (by omega)
  have hμ3 := hμt 3 (by omega); have hμ5 := hμt 5 (by omega)
  have hμ181 := hμt 181 (by omega); have hμ182 := hμt 182 (by omega)
  have hμ183 := hμt 183 (by omega); have hμ185 := hμt 185 (by omega)
  have hμ3o := (hμ 3 (by omega)).le; have hμ4o := (hμ 4 (by omega)).le
  have hCbc_nn : 0 ≤ edgeCancelConst γMax C₀ CF W μ := by
    rw [edgeCancelConst]
    have h1 : 0 ≤ μt 1 := hμ1; have h3 : 0 ≤ μt 3 := hμ3
    have h181 : 0 ≤ μt 181 := hμ181; have h183 : 0 ≤ μt 183 := hμ183
    positivity
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hn0 _
  have hη_le1 : η ≤ 1 :=
    (rpow_le_of_le hn1 (by norm_num : -(2 : ℝ) / 3 - 5 / 120 ≤ 0)).trans_eq (Real.rpow_zero _)
  have hΨ_pos : 0 < Ψ := Real.rpow_pos_of_pos hn0 _
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hn0 _
  have hpBad_nn : 0 ≤ pBad := by dsimp only [pBad]; positivity
  set w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
  set w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
  set M : ℝ := max 1 (max 1 (max ‖w₁‖ ‖w₂‖) / η)
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hcoord_nn : 0 ≤ edgeGreenCoordBound p n 180 μ E₁ E₂ η C₀ Ψ τ CF pBad := by
    rw [edgeGreenCoordBound_def]; dsimp only
    have hm1 : 0 ≤ trigInterpMomentBound μ gaussianMomentBound (1 + 180) := hμ181
    have hm2 : 0 ≤ trigInterpMomentBound μ gaussianMomentBound (2 + 180) := hμ182
    have hm3 : 0 ≤ trigInterpMomentBound μ gaussianMomentBound (3 + 180) := hμ183
    have hm5 : 0 ≤ trigInterpMomentBound μ gaussianMomentBound (5 + 180) := hμ185
    have h1 : 0 ≤ trigInterpMomentBound μ gaussianMomentBound 1 := hμ1
    have h2 : 0 ≤ trigInterpMomentBound μ gaussianMomentBound 2 := hμ2
    have h3 : 0 ≤ trigInterpMomentBound μ gaussianMomentBound 3 := hμ3
    have h5 : 0 ≤ trigInterpMomentBound μ gaussianMomentBound 5 := hμ5
    positivity
  refine ⟨hcoord_nn, ?_⟩
  have h85_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((85 : ℝ) / 120) :=
    (Real.rpow_zero (n : ℝ)).symm.trans_le (rpow_le_of_le hn1 (by norm_num))
  have hM_le : M ≤ W * (n : ℝ) ^ ((85 : ℝ) / 120) := by
    have hw_max : max 1 (max ‖w₁‖ ‖w₂‖) ≤ W := max_le hW (max_le
      ((norm_ofReal_add_mul_I_le hE1_nn hη_pos.le).trans (by linarith))
      ((norm_ofReal_add_mul_I_le hE2_nn hη_pos.le).trans (by linarith)))
    have hη_inv : η⁻¹ = (n : ℝ) ^ ((85 : ℝ) / 120) := by
      dsimp only [η]; rw [← Real.rpow_neg hn0.le]; congr 1; ring
    refine max_le (one_le_mul_of_one_le_of_one_le hW h85_ge1) ?_
    rw [div_eq_mul_inv, hη_inv]; exact mul_le_mul_of_nonneg_right hw_max (by positivity)
  have hM4_le : M ^ 4 ≤ W ^ 4 * (n : ℝ) ^ ((340 : ℝ) / 120) := by
    calc M ^ 4 ≤ (W * (n : ℝ) ^ ((85 : ℝ) / 120)) ^ 4 := pow_le_pow_left₀ hM_nn hM_le 4
      _ = W ^ 4 * ((n : ℝ) ^ ((85 : ℝ) / 120)) ^ 4 := by ring
      _ = W ^ 4 * (n : ℝ) ^ ((340 : ℝ) / 120) := by rw [rpow_pow_nat hn1]; congr 2; norm_num
  have hM_le_340 : M ≤ W * (n : ℝ) ^ ((340 : ℝ) / 120) :=
    hM_le.trans (mul_le_mul_of_nonneg_left (rpow_le_of_le hn1 (by norm_num)) (by positivity))
  have hΨ_sq : Ψ ^ 2 = (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    dsimp only [Ψ]; rw [sq, rpow_mul_rpow hn1]; congr 1; norm_num
  have hBcancel_le := bcancel_bound_at_edge hn1 hγMax hp_le hμ hC₀ hCF hW hM_nn hM_le
  dsimp only at hBcancel_le
  have hpM : pBad * (110 * CF * M ^ 4 + 8 * CF * C₀ ^ 2 * M) ≤
      2 * (110 * CF * W ^ 4 + 8 * CF * C₀ ^ 2 * W) * (n : ℝ) ^ (-(68 : ℝ) / 120) := by
    have h1 : 110 * CF * M ^ 4 + 8 * CF * C₀ ^ 2 * M ≤
        (110 * CF * W ^ 4 + 8 * CF * C₀ ^ 2 * W) * (n : ℝ) ^ ((340 : ℝ) / 120) := by
      linarith [mul_le_mul_of_nonneg_left hM4_le (by positivity : 0 ≤ 110 * CF),
        mul_le_mul_of_nonneg_left hM_le_340 (by positivity : 0 ≤ 8 * CF * C₀ ^ 2)]
    have h2 := mul_le_mul_of_nonneg_left h1 hpBad_nn
    calc pBad * (110 * CF * M ^ 4 + 8 * CF * C₀ ^ 2 * M)
        ≤ 2 * (110 * CF * W ^ 4 + 8 * CF * C₀ ^ 2 * W) * (n : ℝ) ^ (-(12 : ℝ)) *
            (n : ℝ) ^ ((340 : ℝ) / 120) := by dsimp only [pBad] at h2 ⊢; linarith
      _ ≤ _ := mul_rpow_le hn1 (by positivity) (by norm_num)
  have h8bc := mul_le_mul_of_nonneg_left hBcancel_le (by positivity : 0 ≤ 8 * C₀ ^ 2)
  have hin := (add_le_add (add_le_add
      (le_of_eq (congrArg (1760 * CF * C₀ ^ 2 * ·) hΨ_sq)) hpM) h8bc).trans_eq (by ring :
      1760 * CF * C₀ ^ 2 * (n : ℝ) ^ (-(68 : ℝ) / 120) +
          2 * (110 * CF * W ^ 4 + 8 * CF * C₀ ^ 2 * W) * (n : ℝ) ^ (-(68 : ℝ) / 120) +
          8 * C₀ ^ 2 * (edgeCancelConst γMax C₀ CF W μ * (n : ℝ) ^ (-(68 : ℝ) / 120)) =
        (1760 * CF * C₀ ^ 2 + 2 * (110 * CF * W ^ 4 + 8 * CF * C₀ ^ 2 * W) +
          8 * C₀ ^ 2 * edgeCancelConst γMax C₀ CF W μ) * (n : ℝ) ^ (-(68 : ℝ) / 120))
  have hmul1 := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2))
  have hc1_nn : 0 ≤ μ 3 * (1760 * CF * C₀ ^ 2 + 2 * (110 * CF * W ^ 4 + 8 * CF * C₀ ^ 2 * W) +
      8 * C₀ ^ 2 * edgeCancelConst γMax C₀ CF W μ) := by positivity
  have hblock1 := (hmul1.trans_eq (by ring :
      μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) *
          ((1760 * CF * C₀ ^ 2 + 2 * (110 * CF * W ^ 4 + 8 * CF * C₀ ^ 2 * W) +
            8 * C₀ ^ 2 * edgeCancelConst γMax C₀ CF W μ) * (n : ℝ) ^ (-(68 : ℝ) / 120)) =
        μ 3 * (1760 * CF * C₀ ^ 2 + 2 * (110 * CF * W ^ 4 + 8 * CF * C₀ ^ 2 * W) +
            8 * C₀ ^ 2 * edgeCancelConst γMax C₀ CF W μ) *
          (n : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(68 : ℝ) / 120))).trans
    (mul_rpow_le hn1 hc1_nn (show -(3 : ℝ) / 2 + -(68 : ℝ) / 120 ≤ -(248 : ℝ) / 120 by norm_num))
  have hblock2 : ((μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ))) *
      (32000 * CF * C₀ ^ 3 * Ψ + pBad * (2000 * CF * M ^ 4)) ≤
      (μ 4 + 3) * (32000 * CF * C₀ ^ 3 + 4000 * CF * W ^ 4) * (n : ℝ) ^ (-(248 : ℝ) / 120) := by
    have hpM4 : pBad * (2000 * CF * M ^ 4) ≤
        4000 * CF * W ^ 4 * (n : ℝ) ^ (-(34 : ℝ) / 120) := by
      have h1 := mul_le_mul_of_nonneg_left hM4_le (by positivity : 0 ≤ pBad * (2000 * CF))
      calc pBad * (2000 * CF * M ^ 4)
          ≤ 4000 * CF * W ^ 4 * (n : ℝ) ^ (-(12 : ℝ)) * (n : ℝ) ^ ((340 : ℝ) / 120) := by
            dsimp only [pBad] at h1 ⊢; linarith
        _ ≤ _ := mul_rpow_le hn1 (by positivity) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left (by dsimp only [Ψ]; linarith :
        32000 * CF * C₀ ^ 3 * Ψ + pBad * (2000 * CF * M ^ 4) ≤
        (32000 * CF * C₀ ^ 3 + 4000 * CF * W ^ 4) * (n : ℝ) ^ (-(34 : ℝ) / 120))
      (by positivity : 0 ≤ (μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ)))
    calc _ ≤ (μ 4 + 3) * (32000 * CF * C₀ ^ 3 + 4000 * CF * W ^ 4) * (n : ℝ) ^ (-(2 : ℝ)) *
          (n : ℝ) ^ (-(34 : ℝ) / 120) := hmul.trans_eq (by ring)
      _ ≤ _ := mul_rpow_le hn1 (by positivity) (by norm_num)
  have htail5 := tail5_bound_at_edge hn1 hμ hC₀ hCF hW hM_nn hM_le
  rw [edgeGreenCoordBound_def, edgeCoordConst]
  dsimp only at htail5 ⊢
  rw [add_assoc _ _ ((pBad + _) * _)]
  exact (add_le_add (add_le_add hblock1 hblock2) htail5).trans_eq (by ring)


/-- At the canonical Green-function comparison scales `η = n ^ (-2/3 - 5/120)`,
`Ψ = n ^ (-34/120)`, `τ = n ^ (-50/120)`, `pBad = 2 * n ^ (-12)` with `K = 180`, the total
comparison error `edgeGreenComparisonBound` converges to `0` as `n → ∞`. -/
theorem tendsto_edgeGreenComparisonBound_zero {pDim : ℕ → ℕ} {γMin γMax : ℝ}
    (hγMin : 0 < γMin)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    {μ : ℕ → ℝ} (hμ : ∀ k ≥ 1, 0 < μ k) {C₀ CF : ℝ} (hC₀ : 1 ≤ C₀) (hCF : 1 ≤ CF)
    {E₁ E₂ : ℕ → ℝ}
    (hE_bd : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) ≤ E₁ n ∧ E₁ n ≤ marchenkoPasturUpperEdge γMax + 1 ∧
      (0 : ℝ) ≤ E₂ n ∧ E₂ n ≤ marchenkoPasturUpperEdge γMax + 1) :
    let η : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 - (5 : ℝ) / 120)
    let Ψ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(34 : ℝ) / 120)
    let τ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(50 : ℝ) / 120)
    let pBad : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) ^ (-(12 : ℝ))
    Tendsto (fun n : ℕ ↦
        edgeGreenComparisonBound (pDim n) n 180 μ (E₁ n) (E₂ n) (η n) C₀ (Ψ n) (τ n) CF (pBad n))
      atTop (nhds 0) := by
  intro η Ψ τ pBad
  have hγMax : 0 < γMax := hγMin.trans_le ((hγ_bounds 1 le_rfl).1.trans (hγ_bounds 1 le_rfl).2)
  set W : ℝ := marchenkoPasturUpperEdge γMax + 2
  have hW : 1 ≤ W := by dsimp only [W]; linarith [one_le_marchenkoPasturUpperEdge γMax]
  set Ccb : ℝ := edgeCoordConst γMax C₀ CF W μ
  refine squeeze_zero' ?_ ?_ (tendsto_const_mul_rpow_neg (4 * γMax * Ccb)
    (show -(8 : ℝ) / 120 < 0 by norm_num))
  · filter_upwards [eventually_ge_atTop 1, hE_bd] with n hn1 ⟨h1, h2, h3, h4⟩
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hp_le : (pDim n : ℝ) ≤ γMax * n := (div_le_iff₀ hn0).mp (hγ_bounds n hn1).2
    have hcb := (edgeGreenCoordBound_le_rpow hn1 hγMax hp_le hμ hC₀ hCF hW
      h1 (by dsimp only [W]; linarith) h3 (by dsimp only [W]; linarith)).1
    rw [edgeGreenComparisonBound_def]; positivity
  · filter_upwards [eventually_ge_atTop 1, hE_bd] with n hn1 ⟨h1, h2, h3, h4⟩
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hp_le : (pDim n : ℝ) ≤ γMax * n := (div_le_iff₀ hn0).mp (hγ_bounds n hn1).2
    obtain ⟨hcb_nn, hcb_le⟩ := edgeGreenCoordBound_le_rpow hn1 hγMax hp_le hμ hC₀ hCF hW
      h1 (by dsimp only [W]; linarith) h3 (by dsimp only [W]; linarith)
    rw [edgeGreenComparisonBound_def]
    calc 4 * (pDim n : ℝ) * (n : ℝ) *
          edgeGreenCoordBound (pDim n) n 180 μ (E₁ n) (E₂ n) (η n) C₀ (Ψ n) (τ n) CF (pBad n)
        ≤ (4 * (γMax * (n : ℝ)) * (n : ℝ)) * (Ccb * (n : ℝ) ^ (-(248 : ℝ) / 120)) :=
          mul_le_mul (by gcongr) hcb_le hcb_nn (by positivity)
      _ = 4 * γMax * Ccb * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) *
            (n : ℝ) ^ (-(248 : ℝ) / 120)) := by rw [Real.rpow_one]; ring
      _ = 4 * γMax * Ccb * (n : ℝ) ^ (-(8 : ℝ) / 120) := by
            rw [rpow_mul_rpow hn1, rpow_mul_rpow hn1]; congr 2; norm_num


end ProbabilityTheory

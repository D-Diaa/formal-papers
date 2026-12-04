module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Probability.RandomMatrix.ProductMarchenkoPastur.Density

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import PaperLib.Probability.RandomMatrix.CrossCovarianceSpectrum.AlgebraicLaw

/-!
# Cross-Covariance Stieltjes Cubic Discriminant, Vieta Critical Roots, and Bulk Edges

For positive aspect ratios `pX > 0` and `pY > 0`, the discriminant `D(pX, pY, z)` of the
cross-covariance Stieltjes cubic factors as `z² Q(pX, pY, z)`, where the reduced cubic `Q` has
roots `z₀(pX, pY) ≤ 0 ≤ λ_-(pX, pY) < λ_+(pX, pY)` parametrized via Vieta's trigonometric roots
`s₁ ≤ s₀ < 0 < s₂` of `s³ - (pX + pY + pX pY) s - 2 pX pY = 0` under the rational map
`Φ(s) = (s + 1)(s + pX)(s + pY) / (pX pY s²)`. All results are proved under standard Lean axioms.

## Main declarations

- `crossCovCubicDisc`, `crossCovDiscCubic`, `crossCovCubicDisc_eq_sq_mul_discCubic`: Stieltjes
  cubic discriminant and `z²` factorization.
- `crossCovVietaS0`, `crossCovVietaS1`, `crossCovVietaS2`, `crossCovEdgeAtS`,
  `hasDerivAt_crossCovEdgeAtS`, `crossCovVieta_ordering`, `crossCovVieta_cubics`: Vieta critical
  roots and rational critical-value map.
- `crossCovSqSpuriousEdge`, `crossCovSqLowerEdge`, `crossCovSqUpperEdge`, `crossCovLowerEdge`,
  `crossCovUpperEdge`, `crossCovEdges_ordering`, `crossCovLowerEdge_sq`, `crossCovUpperEdge_sq`,
  `crossCovDiscCubic_eq_prod`, `crossCovSqLowerEdge_eq_zero_iff`, `crossCovBulkEdges_symm`,
  `crossCovSqEdges_diag`: exact bulk endpoints, cubic factorization, lower-edge vanishing
  characterization, symmetry, and equal-aspect closed forms.
-/

public section

open Set
open scoped Real

namespace PaperLib.ProbabilityTheory


section DiscriminantAndEdges

/-- Discriminant `D = b² c² - 4 a c³ - 4 b³ d - 27 a² d² + 18 a b c d` of the cross-covariance
Stieltjes cubic with `a = z² pX pY`, `b = z (pY(1-pX) + pX(1-pY))`, `c = (1-pX)(1-pY) - z pX pY`,
and `d = pX pY`. -/
def crossCovCubicDisc (pX pY z : ℝ) : ℝ :=
  let a := z ^ 2 * pX * pY
  let b := z * (pY * (1 - pX) + pX * (1 - pY))
  let c := (1 - pX) * (1 - pY) - z * pX * pY
  let d := pX * pY
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- Definitional formula for `crossCovCubicDisc`. -/
theorem crossCovCubicDisc_def (pX pY z : ℝ) :
    crossCovCubicDisc pX pY z =
      let a := z ^ 2 * pX * pY
      let b := z * (pY * (1 - pX) + pX * (1 - pY))
      let c := (1 - pX) * (1 - pY) - z * pX * pY
      let d := pX * pY
      b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d :=
  (rfl)

/-- Cubic factor `Q(pX, pY, z)` satisfying `crossCovCubicDisc pX pY z = z² * Q(pX, pY, z)`. -/
def crossCovDiscCubic (pX pY z : ℝ) : ℝ :=
  let P := pX * pY
  let B := pY * (1 - pX) + pX * (1 - pY)
  let C0 := (1 - pX) * (1 - pY)
  4 * P ^ 4 * z ^ 3 +
    (B ^ 2 * P ^ 2 - 12 * P ^ 3 * C0 - 27 * P ^ 4 - 18 * P ^ 3 * B) * z ^ 2 +
    (-2 * B ^ 2 * C0 * P + 12 * P ^ 2 * C0 ^ 2 - 4 * B ^ 3 * P + 18 * P ^ 2 * B * C0) * z +
    (pX - pY) ^ 2 * (1 - pX) ^ 2 * (1 - pY) ^ 2

/-- Definitional formula for `crossCovDiscCubic`. -/
theorem crossCovDiscCubic_def (pX pY z : ℝ) :
    crossCovDiscCubic pX pY z =
      let P := pX * pY
      let B := pY * (1 - pX) + pX * (1 - pY)
      let C0 := (1 - pX) * (1 - pY)
      4 * P ^ 4 * z ^ 3 +
        (B ^ 2 * P ^ 2 - 12 * P ^ 3 * C0 - 27 * P ^ 4 - 18 * P ^ 3 * B) * z ^ 2 +
        (-2 * B ^ 2 * C0 * P + 12 * P ^ 2 * C0 ^ 2 - 4 * B ^ 3 * P + 18 * P ^ 2 * B * C0) * z +
        (pX - pY) ^ 2 * (1 - pX) ^ 2 * (1 - pY) ^ 2 := (rfl)

/-- Exact `z²` factorization `crossCovCubicDisc pX pY z = z² * crossCovDiscCubic pX pY z`. -/
theorem crossCovCubicDisc_eq_sq_mul_discCubic (pX pY z : ℝ) :
    crossCovCubicDisc pX pY z = z ^ 2 * crossCovDiscCubic pX pY z := by
  rw [crossCovCubicDisc_def, crossCovDiscCubic_def]; ring

private lemma am_gm_three_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    27 * (x * y) ^ 2 ≤ (x + y + x * y) ^ 3 := by
  let a := x ^ ((1 : ℝ) / 3)
  let b := y ^ ((1 : ℝ) / 3)
  let c := (x * y) ^ ((1 : ℝ) / 3)
  have ha3 : a ^ 3 = x := by
    rw [show a = x ^ ((1 : ℝ) / 3) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hb3 : b ^ 3 = y := by
    rw [show b = y ^ ((1 : ℝ) / 3) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  have hc3 : c ^ 3 = x * y := by
    rw [show c = (x * y) ^ ((1 : ℝ) / 3) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (mul_pos hx hy).le]
    norm_num
  have h1 : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have hc0 : 0 ≤ c := by positivity
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
      show 2 * (a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c)) =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) by ring]
  have habc : a * b * c = (x * y) ^ ((2 : ℝ) / 3) := by
    dsimp only [a, b, c]
    rw [← Real.mul_rpow hx.le hy.le, ← Real.rpow_add (mul_pos hx hy)]
    norm_num
  have h3 : (3 * (a * b * c)) ^ 3 = 27 * (x * y) ^ 2 := by
    rw [habc, mul_pow, ← Real.rpow_natCast ((x * y) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul (mul_pos hx hy).le]
    norm_num
  rw [← h3, ← hc3, ← ha3, ← hb3]
  exact pow_le_pow_left₀ (by positivity) h1 3

private noncomputable def vietaTheta (pX pY : ℝ) : ℝ :=
  let B := pX + pY + pX * pY
  let A := 2 * pX * pY
  Real.arccos (3 * Real.sqrt 3 * A / (2 * B * Real.sqrt B))

/-- Middle-branch Vieta root `s₀` of `s³ - (pX + pY + pX pY) s - 2 pX pY = 0` (`s₁ ≤ s₀ < 0`). -/
noncomputable def crossCovVietaS0 (pX pY : ℝ) : ℝ :=
  2 * Real.sqrt ((pX + pY + pX * pY) / 3) * Real.cos ((vietaTheta pX pY - 2 * Real.pi) / 3)

/-- Most-negative Vieta root `s₁` of `s³ - (pX + pY + pX pY) s - 2 pX pY = 0`
(`s₁ ≤ s₀ < 0`). -/
noncomputable def crossCovVietaS1 (pX pY : ℝ) : ℝ :=
  2 * Real.sqrt ((pX + pY + pX * pY) / 3) * Real.cos ((vietaTheta pX pY + 2 * Real.pi) / 3)

/-- Unique positive Vieta root `s₂` of `s³ - (pX + pY + pX pY) s - 2 pX pY = 0` (`0 < s₂`). -/
noncomputable def crossCovVietaS2 (pX pY : ℝ) : ℝ :=
  2 * Real.sqrt ((pX + pY + pX * pY) / 3) * Real.cos (vietaTheta pX pY / 3)

/-- Rational critical-value map `s ↦ (s + 1)(s + pX)(s + pY) / (pX * pY * s²)` from `s = 1 / t`
to `z`. -/
noncomputable def crossCovEdgeAtS (pX pY s : ℝ) : ℝ :=
  (s + 1) * (s + pX) * (s + pY) / (pX * pY * s ^ 2)

/-- Definitional formula for `crossCovEdgeAtS`. -/
theorem crossCovEdgeAtS_def (pX pY s : ℝ) :
    crossCovEdgeAtS pX pY s = (s + 1) * (s + pX) * (s + pY) / (pX * pY * s ^ 2) := (rfl)

/-- Spurious nonpositive root `z₀ ≤ 0` of `crossCovDiscCubic pX pY`. -/
noncomputable def crossCovSqSpuriousEdge (pX pY : ℝ) : ℝ :=
  crossCovEdgeAtS pX pY (crossCovVietaS0 pX pY)

/-- Exact squared-domain lower bulk edge `λ_-(pX, pY) ≥ 0`. -/
noncomputable def crossCovSqLowerEdge (pX pY : ℝ) : ℝ :=
  crossCovEdgeAtS pX pY (crossCovVietaS1 pX pY)

/-- Exact squared-domain upper bulk edge `λ_+(pX, pY) > λ_-(pX, pY)`. -/
noncomputable def crossCovSqUpperEdge (pX pY : ℝ) : ℝ :=
  crossCovEdgeAtS pX pY (crossCovVietaS2 pX pY)

/-- Exact singular-value lower bulk edge `γ_-(pX, pY) = √λ_-(pX, pY)`. -/
noncomputable def crossCovLowerEdge (pX pY : ℝ) : ℝ :=
  Real.sqrt (crossCovSqLowerEdge pX pY)

/-- Exact singular-value upper bulk edge `γ_+(pX, pY) = √λ_+(pX, pY)`. -/
noncomputable def crossCovUpperEdge (pX pY : ℝ) : ℝ :=
  Real.sqrt (crossCovSqUpperEdge pX pY)

/-- Definitional formula for `crossCovSqSpuriousEdge`. -/
theorem crossCovSqSpuriousEdge_def (pX pY : ℝ) :
    crossCovSqSpuriousEdge pX pY = crossCovEdgeAtS pX pY (crossCovVietaS0 pX pY) := (rfl)

/-- Definitional formula for `crossCovSqLowerEdge`. -/
theorem crossCovSqLowerEdge_def (pX pY : ℝ) :
    crossCovSqLowerEdge pX pY = crossCovEdgeAtS pX pY (crossCovVietaS1 pX pY) := (rfl)

/-- Definitional formula for `crossCovSqUpperEdge`. -/
theorem crossCovSqUpperEdge_def (pX pY : ℝ) :
    crossCovSqUpperEdge pX pY = crossCovEdgeAtS pX pY (crossCovVietaS2 pX pY) := (rfl)

/-- Definitional formula for `crossCovLowerEdge`. -/
theorem crossCovLowerEdge_def (pX pY : ℝ) :
    crossCovLowerEdge pX pY = Real.sqrt (crossCovSqLowerEdge pX pY) := (rfl)

/-- Definitional formula for `crossCovUpperEdge`. -/
theorem crossCovUpperEdge_def (pX pY : ℝ) :
    crossCovUpperEdge pX pY = Real.sqrt (crossCovSqUpperEdge pX pY) := (rfl)

private lemma vietaCosArg_bounds {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    let B := pX + pY + pX * pY
    let A := 2 * pX * pY
    0 < 3 * Real.sqrt 3 * A / (2 * B * Real.sqrt B) ∧
      3 * Real.sqrt 3 * A / (2 * B * Real.sqrt B) ≤ 1 := by
  dsimp only
  set B := pX + pY + pX * pY; set A := 2 * pX * pY
  have hB : 0 < B := by positivity
  have hA : 0 < A := by positivity
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hBs : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  have hL : (3 * Real.sqrt 3 * A) ^ 2 = 27 * A ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hR : (2 * B * Real.sqrt B) ^ 2 = 4 * B ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hB.le]; ring
  have hsq : (3 * Real.sqrt 3 * A) ^ 2 ≤ (2 * B * Real.sqrt B) ^ 2 := by
    rw [hL, hR]
    have hgm := am_gm_three_pos hpX hpY
    change 27 * (pX * pY) ^ 2 ≤ B ^ 3 at hgm
    have hA_sq : A ^ 2 = 4 * (pX * pY) ^ 2 := by dsimp [A]; ring
    linarith
  nlinarith [show 0 < 3 * Real.sqrt 3 * A by positivity, show 0 < 2 * B * Real.sqrt B by positivity]

private lemma vietaTheta_mem_Ico {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    vietaTheta pX pY ∈ Ico 0 (Real.pi / 2) := by
  obtain ⟨hpos, _⟩ := vietaCosArg_bounds hpX hpY
  exact ⟨Real.arccos_nonneg _, Real.arccos_lt_pi_div_two.mpr hpos⟩

private lemma crossCovVieta_roots_spec {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    let s₀ := crossCovVietaS0 pX pY
    let s₁ := crossCovVietaS1 pX pY
    let s₂ := crossCovVietaS2 pX pY
    let B := pX + pY + pX * pY
    let A := 2 * pX * pY
    s₁ ≤ s₀ ∧ s₀ < 0 ∧ 0 < s₂ ∧
      s₁ ^ 3 - B * s₁ - A = 0 ∧ s₀ ^ 3 - B * s₀ - A = 0 ∧ s₂ ^ 3 - B * s₂ - A = 0 ∧
      s₁ + s₀ + s₂ = 0 ∧ s₁ * s₀ + s₀ * s₂ + s₂ * s₁ = -B ∧ s₁ * s₀ * s₂ = A := by
  dsimp only
  set B := pX + pY + pX * pY; set A := 2 * pX * pY
  set θ := vietaTheta pX pY
  set r := 2 * Real.sqrt (B / 3)
  have hB : 0 < B := by positivity
  have hr : 0 < r := by positivity
  have hθ := vietaTheta_mem_Ico hpX hpY
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ < Real.pi / 2 := hθ.2
  obtain ⟨hpos_c, hle_c⟩ := vietaCosArg_bounds hpX hpY
  have hcos_θ : Real.cos θ = 3 * Real.sqrt 3 * A / (2 * B * Real.sqrt B) :=
    Real.cos_arccos (by linarith) hle_c
  have hroot_cos (φ : ℝ) (hφ : Real.cos (3 * φ) = Real.cos θ) :
      (r * Real.cos φ) ^ 3 - B * (r * Real.cos φ) - A = 0 := by
    have hr3 : r ^ 3 = 8 * B * Real.sqrt B / (3 * Real.sqrt 3) := by
      have hsq : Real.sqrt (B / 3) ^ 2 = B / 3 := Real.sq_sqrt (by positivity)
      have hmul : Real.sqrt (B / 3) * Real.sqrt 3 = Real.sqrt B := by
        rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (by norm_num)]
      dsimp only [r]
      calc (2 * Real.sqrt (B / 3)) ^ 3 = 8 * Real.sqrt (B / 3) ^ 2 * Real.sqrt (B / 3) := by ring
        _ = 8 * (B / 3) * Real.sqrt (B / 3) := by rw [hsq]
        _ = 8 * B * (Real.sqrt (B / 3) * Real.sqrt 3) / (3 * Real.sqrt 3) := by
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        _ = 8 * B * Real.sqrt B / (3 * Real.sqrt 3) := by rw [hmul]
    have hcos3 := Real.cos_three_mul φ
    rw [hφ, hcos_θ] at hcos3
    have h4c : 4 * Real.cos φ ^ 3 - 3 * Real.cos φ =
        3 * Real.sqrt 3 * A / (2 * B * Real.sqrt B) := hcos3.symm
    have hB_sqrt_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    have h3_sqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    calc (r * Real.cos φ) ^ 3 - B * (r * Real.cos φ) - A
        = r ^ 3 * Real.cos φ ^ 3 - B * r * Real.cos φ - A := by ring
      _ = (8 * B * Real.sqrt B / (3 * Real.sqrt 3)) * Real.cos φ ^ 3 -
            (2 * Real.sqrt (B / 3) * B) * Real.cos φ - A := by dsimp only [r]; rw [hr3]; ring
      _ = (2 * B * Real.sqrt B / (3 * Real.sqrt 3)) * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) -
            A := by
          have hrel : 2 * Real.sqrt (B / 3) * B = 2 * B * Real.sqrt B / Real.sqrt 3 := by
            rw [Real.sqrt_div hB.le]; ring
          rw [hrel]; ring
      _ = 0 := by rw [h4c]; field_simp [hB.ne', hB_sqrt_ne, h3_sqrt_ne]; ring
  have hr0 : (crossCovVietaS0 pX pY) ^ 3 - B * crossCovVietaS0 pX pY - A = 0 :=
    hroot_cos ((θ - 2 * Real.pi) / 3) (by
      rw [show 3 * ((θ - 2 * Real.pi) / 3) = θ - 2 * Real.pi by ring, Real.cos_sub_two_pi])
  have hr1 : (crossCovVietaS1 pX pY) ^ 3 - B * crossCovVietaS1 pX pY - A = 0 :=
    hroot_cos ((θ + 2 * Real.pi) / 3) (by
      rw [show 3 * ((θ + 2 * Real.pi) / 3) = θ + 2 * Real.pi by ring, Real.cos_add_two_pi])
  have hr2 : (crossCovVietaS2 pX pY) ^ 3 - B * crossCovVietaS2 pX pY - A = 0 :=
    hroot_cos (θ / 3) (by rw [show 3 * (θ / 3) = θ by ring])
  have hs2_pos : 0 < crossCovVietaS2 pX pY := by
    refine mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> linarith [hθ0, hθ1, Real.pi_pos]
  have hs0_neg : crossCovVietaS0 pX pY < 0 := by
    refine mul_neg_of_pos_of_neg hr ?_
    rw [← Real.cos_neg, show -((θ - 2 * Real.pi) / 3) = (2 * Real.pi - θ) / 3 by ring]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ1]) (by linarith [hθ0, Real.pi_pos])
  have hs1_le_s0 : crossCovVietaS1 pX pY ≤ crossCovVietaS0 pX pY := by
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    rw [show (θ - 2 * Real.pi) / 3 = -((2 * Real.pi - θ) / 3) by ring, Real.cos_neg]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [hθ0, Real.pi_pos], by linarith [hθ1, Real.pi_pos]⟩
      ⟨by linarith [hθ0, Real.pi_pos], by linarith [hθ1, Real.pi_pos]⟩
      (by linarith [hθ0])
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  -- Compute Vieta elementary symmetric polynomials directly from cosine identities:
  have hsum_cos : Real.cos ((θ + 2 * Real.pi) / 3) + Real.cos ((θ - 2 * Real.pi) / 3) +
      Real.cos (θ / 3) = 0 := by
    rw [show (θ + 2 * Real.pi) / 3 = θ / 3 + 2 * Real.pi / 3 by ring,
      show (θ - 2 * Real.pi) / 3 = θ / 3 - 2 * Real.pi / 3 by ring,
      Real.cos_add, Real.cos_sub, hcos23]
    ring
  have hsum : crossCovVietaS1 pX pY + crossCovVietaS0 pX pY + crossCovVietaS2 pX pY = 0 := by
    dsimp only [crossCovVietaS1, crossCovVietaS0, crossCovVietaS2]
    linear_combination r * hsum_cos
  -- Use `Real.cos` product identities directly (valid even when `s1 = s0`):
  have hpair_cos : Real.cos ((θ + 2 * Real.pi) / 3) * Real.cos ((θ - 2 * Real.pi) / 3) +
      Real.cos ((θ - 2 * Real.pi) / 3) * Real.cos (θ / 3) +
      Real.cos (θ / 3) * Real.cos ((θ + 2 * Real.pi) / 3) = -3 / 4 := by
    rw [show (θ + 2 * Real.pi) / 3 = θ / 3 + 2 * Real.pi / 3 by ring,
      show (θ - 2 * Real.pi) / 3 = θ / 3 - 2 * Real.pi / 3 by ring,
      Real.cos_add, Real.cos_sub, hcos23, hsin23]
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsc := Real.sin_sq_add_cos_sq (θ / 3)
    linear_combination -3 / 4 * hsc - 1 / 4 * Real.sin (θ / 3) ^ 2 * h3sq
  have hpair : crossCovVietaS1 pX pY * crossCovVietaS0 pX pY +
      crossCovVietaS0 pX pY * crossCovVietaS2 pX pY +
      crossCovVietaS2 pX pY * crossCovVietaS1 pX pY = -B := by
    have hr2 : r ^ 2 = 4 * B / 3 := by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    dsimp only [crossCovVietaS1, crossCovVietaS0, crossCovVietaS2]
    linear_combination r ^ 2 * hpair_cos - 3 / 4 * hr2
  have hprod : crossCovVietaS1 pX pY * crossCovVietaS0 pX pY * crossCovVietaS2 pX pY = A := by
    have hcube_sum :
        crossCovVietaS1 pX pY ^ 3 + crossCovVietaS0 pX pY ^ 3 + crossCovVietaS2 pX pY ^ 3 = 3 * A :=
      by linear_combination hr1 + hr0 + hr2 + B * hsum
    linear_combination (hcube_sum - hsum * (crossCovVietaS1 pX pY ^ 2 + crossCovVietaS0 pX pY ^ 2 +
      crossCovVietaS2 pX pY ^ 2 - (crossCovVietaS1 pX pY * crossCovVietaS0 pX pY +
        crossCovVietaS0 pX pY * crossCovVietaS2 pX pY +
        crossCovVietaS2 pX pY * crossCovVietaS1 pX pY))) / 3
  exact ⟨hs1_le_s0, hs0_neg, hs2_pos, hr1, hr0, hr2, hsum, hpair, hprod⟩

private lemma crossCovVietaS1_S0_interval {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    let α₁ := min 1 (min pX pY)
    let α₃ := max 1 (max pX pY)
    let α₂ := 1 + pX + pY - α₁ - α₃
    α₁ ≤ α₂ ∧ α₂ ≤ α₃ ∧ 0 < α₁ ∧
      crossCovVietaS1 pX pY ∈ Icc (-α₃) (-α₂) ∧
      crossCovVietaS0 pX pY ∈ Icc (-α₂) (-α₁) ∧
      (crossCovVietaS1 pX pY = -α₃ ∨ crossCovVietaS1 pX pY = -α₂ ↔ α₂ = α₃) := by
  dsimp only
  set α₁ := min 1 (min pX pY); set α₃ := max 1 (max pX pY); set α₂ := 1 + pX + pY - α₁ - α₃
  have hα₁_pos : 0 < α₁ := lt_min zero_lt_one (lt_min hpX hpY)
  have hord : α₁ ≤ α₂ ∧ α₂ ≤ α₃ ∧
      α₁ + α₂ + α₃ = 1 + pX + pY ∧
      α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = pX + pY + pX * pY ∧
      α₁ * α₂ * α₃ = pX * pY := by
    have hsort : (α₁ = 1 ∧ α₂ = pX ∧ α₃ = pY) ∨ (α₁ = 1 ∧ α₂ = pY ∧ α₃ = pX) ∨
        (α₁ = pX ∧ α₂ = 1 ∧ α₃ = pY) ∨ (α₁ = pX ∧ α₂ = pY ∧ α₃ = 1) ∨
        (α₁ = pY ∧ α₂ = 1 ∧ α₃ = pX) ∨ (α₁ = pY ∧ α₂ = pX ∧ α₃ = 1) := by
      rcases le_total 1 pX with h1X | hX1 <;> rcases le_total pX pY with hXY | hYX <;>
        rcases le_total 1 pY with h1Y | hY1
      · left; exact ⟨by simp [α₁, min_eq_left hXY, min_eq_left h1X],
          by simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_left h1X,
            max_eq_right h1Y]; ring,
          by simp [α₃, max_eq_right hXY, max_eq_right h1Y]⟩
      · have hX_eq : pX = 1 := le_antisymm (hXY.trans hY1) h1X
        have hY_eq : pY = 1 := le_antisymm hY1 (h1X.trans hXY)
        subst hX_eq hY_eq; left; simp [α₁, α₂, α₃]
      · right; left; exact ⟨by simp [α₁, min_eq_right hYX, min_eq_left h1Y],
          by simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_left h1Y,
            max_eq_right h1X]; ring,
          by simp [α₃, max_eq_left hYX, max_eq_right h1X]⟩
      · right; right; right; right; left
        exact ⟨by simp [α₁, min_eq_right hYX, min_eq_right hY1],
          by simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_right hY1,
            max_eq_right h1X],
          by simp [α₃, max_eq_left hYX, max_eq_right h1X]⟩
      · right; right; left
        exact ⟨by simp [α₁, min_eq_left hXY, min_eq_right hX1],
          by simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_right hX1,
            max_eq_right h1Y]; ring,
          by simp [α₃, max_eq_right hXY, max_eq_right h1Y]⟩
      · right; right; right; left
        exact ⟨by simp [α₁, min_eq_left hXY, min_eq_right hX1],
          by simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_right hX1,
            max_eq_left hY1]; ring,
          by simp [α₃, max_eq_right hXY, max_eq_left hY1]⟩
      · have hX_eq : pX = 1 := le_antisymm hX1 (h1Y.trans hYX)
        have hY_eq : pY = 1 := le_antisymm (hYX.trans hX1) h1Y
        subst hX_eq hY_eq; left; simp [α₁, α₂, α₃]
      · right; right; right; right; right
        exact ⟨by simp [α₁, min_eq_right hYX, min_eq_right hY1],
          by simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_right hY1,
            max_eq_left hX1],
          by simp [α₃, max_eq_left hYX, max_eq_left hX1]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases le_total 1 pX with h1X | hX1 <;> rcases le_total pX pY with hXY | hYX <;>
        rcases le_total 1 pY with h1Y | hY1
      · simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_left h1X, max_eq_right h1Y]
        linarith
      · have hX_eq : pX = 1 := le_antisymm (hXY.trans hY1) h1X
        have hY_eq : pY = 1 := le_antisymm hY1 (h1X.trans hXY)
        subst hX_eq hY_eq; simp [α₁, α₂, α₃]
      · simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_left h1Y, max_eq_right h1X]
        linarith
      · simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_right hY1, max_eq_right h1X]
        linarith
      · simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_right hX1, max_eq_right h1Y]
        linarith
      · simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_right hX1, max_eq_left hY1]
        linarith
      · have hX_eq : pX = 1 := le_antisymm hX1 (h1Y.trans hYX)
        have hY_eq : pY = 1 := le_antisymm (hYX.trans hX1) h1Y
        subst hX_eq hY_eq; simp [α₁, α₂, α₃]
      · simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_right hY1, max_eq_left hX1]
        linarith
    · rcases le_total 1 pX with h1X | hX1 <;> rcases le_total pX pY with hXY | hYX <;>
        rcases le_total 1 pY with h1Y | hY1
      · simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_left h1X, max_eq_right h1Y]
        linarith
      · have hX_eq : pX = 1 := le_antisymm (hXY.trans hY1) h1X
        have hY_eq : pY = 1 := le_antisymm hY1 (h1X.trans hXY)
        subst hX_eq hY_eq; simp [α₁, α₂, α₃]
      · simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_left h1Y, max_eq_right h1X]
        linarith
      · simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_right hY1, max_eq_right h1X]
        linarith
      · simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_right hX1, max_eq_right h1Y]
        linarith
      · simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_right hX1, max_eq_left hY1]
        linarith
      · have hX_eq : pX = 1 := le_antisymm hX1 (h1Y.trans hYX)
        have hY_eq : pY = 1 := le_antisymm (hYX.trans hX1) h1Y
        subst hX_eq hY_eq; simp [α₁, α₂, α₃]
      · simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_right hY1, max_eq_left hX1]
        linarith
    · rcases hsort with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> ring
    · rcases hsort with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> ring
    · rcases hsort with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> ring
  rcases hord with ⟨h12, h23, hsum_α, hpair_α, hprod_α⟩
  obtain ⟨hs1_le_s0, hs0_neg, hs2_pos, hr1, hr0, hr2, hsum_s, hpair_s, hprod_s⟩ :=
    crossCovVieta_roots_spec hpX hpY
  set s₀ := crossCovVietaS0 pX pY; set s₁ := crossCovVietaS1 pX pY; set s₂ := crossCovVietaS2 pX pY
  set B := pX + pY + pX * pY; set A := 2 * pX * pY
  have hfac (s : ℝ) : s ^ 3 - B * s - A = (s - s₁) * (s - s₀) * (s - s₂) := by
    dsimp only [B, A]; linear_combination s ^ 2 * hsum_s - s * hpair_s + hprod_s
  have hP_pos {s : ℝ} (hs1 : s₁ < s) (hs0 : s < s₀) : 0 < s ^ 3 - B * s - A := by
    rw [hfac]
    have h1 : 0 < s - s₁ := sub_pos.mpr hs1
    have h2 : 0 < s₀ - s := sub_pos.mpr hs0
    have h3 : 0 < s₂ - s := sub_pos.mpr (hs0.trans (hs0_neg.trans hs2_pos))
    nlinarith [mul_pos h1 (mul_pos h2 h3)]
  have hP_neg {s : ℝ} (hs0 : s₀ < s) (hs2 : s < s₂) : s ^ 3 - B * s - A < 0 := by
    rw [hfac]
    have h1 : 0 < s - s₁ := sub_pos.mpr (hs1_le_s0.trans_lt hs0)
    have h2 : 0 < s - s₀ := sub_pos.mpr hs0
    have h3 : 0 < s₂ - s := sub_pos.mpr hs2
    nlinarith [mul_pos h1 (mul_pos h2 h3)]
  have hP3 : (-α₃) ^ 3 - B * (-α₃) - A = -α₃ * (α₃ - α₁) * (α₃ - α₂) := by
    dsimp only [B, A]; linear_combination -α₃ * hpair_α + 2 * hprod_α
  have hP2 : (-α₂) ^ 3 - B * (-α₂) - A = α₂ * (α₂ - α₁) * (α₃ - α₂) := by
    dsimp only [B, A]; linear_combination -α₂ * hpair_α + 2 * hprod_α
  have hP1 : (-α₁) ^ 3 - B * (-α₁) - A = -α₁ * (α₂ - α₁) * (α₃ - α₁) := by
    dsimp only [B, A]; linear_combination -α₁ * hpair_α + 2 * hprod_α
  have hP3_le : (-α₃) ^ 3 - B * (-α₃) - A ≤ 0 := by
    rw [hP3]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by linarith))
        (sub_nonneg.mpr (h12.trans h23)))
      (sub_nonneg.mpr h23)
  have hP2_ge : 0 ≤ (-α₂) ^ 3 - B * (-α₂) - A := by
    rw [hP2]; exact mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr h12)) (sub_nonneg.mpr h23)
  have hP1_le : (-α₁) ^ 3 - B * (-α₁) - A ≤ 0 := by
    rw [hP1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα₁_pos.le) (sub_nonneg.mpr h12))
      (sub_nonneg.mpr (h12.trans h23))
  have hs1_le_neg2 : s₁ ≤ -α₂ := by
    by_contra hgt; replace hgt : -α₂ < s₁ := lt_of_not_ge hgt
    have hlt0 : -α₂ < s₀ := hgt.trans_le hs1_le_s0
    have hlt2 : -α₂ < s₂ := hlt0.trans (hs0_neg.trans hs2_pos)
    have hneg : (-α₂) ^ 3 - B * (-α₂) - A < 0 := by
      rw [hfac]
      exact mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (sub_neg.mpr hgt) (sub_neg.mpr hlt0)) (sub_neg.mpr hlt2)
    linarith only [hneg, hP2_ge]
  have hneg2_le_s0 : -α₂ ≤ s₀ := by
    by_contra hgt; replace hgt : s₀ < -α₂ := lt_of_not_ge hgt
    have hlt2 : -α₂ < s₂ := by linarith only [hα₁_pos, h12, hs2_pos]
    linarith only [hP_neg hgt hlt2, hP2_ge]
  have hneg3_le_s1 : -α₃ ≤ s₁ := by
    by_contra hgt; replace hgt : s₁ < -α₃ := lt_of_not_ge hgt
    have hlt0 : -α₃ < s₀ := by
      rcases lt_or_eq_of_le ((neg_le_neg h23).trans hneg2_le_s0) with hlt | heq
      · exact hlt
      · exfalso
        have hα₃_pos : 0 < α₃ := hα₁_pos.trans_le (h12.trans h23)
        have ha23 : α₂ = α₃ := by linarith only [hneg2_le_s0, h23, heq]
        have hs12_sum : s₁ + s₂ = α₃ := by linear_combination hsum_s + heq
        have hs12_prod_mul : α₃ * (s₁ * s₂) = α₃ * (-2 * α₁ * α₃) := by
          have hA_eq : A = 2 * α₁ * α₃ ^ 2 := by
            dsimp only [A]; rw [mul_assoc, ← hprod_α, ha23]; ring
          calc α₃ * (s₁ * s₂) = (-s₀) * (s₁ * s₂) := by rw [← heq]; ring
            _ = -(s₁ * s₀ * s₂) := by ring
            _ = -A := by rw [hprod_s]
            _ = α₃ * (-2 * α₁ * α₃) := by rw [hA_eq]; ring
        have hs12_prod : s₁ * s₂ = -2 * α₁ * α₃ := mul_left_cancel₀ hα₃_pos.ne' hs12_prod_mul
        have hfac_nonneg : 0 ≤ (s₁ + α₃) * (s₂ + α₃) := by
          have hid : (s₁ + α₃) * (s₂ + α₃) = 2 * α₃ * (α₃ - α₁) := by
            linear_combination hs12_prod + α₃ * hs12_sum
          rw [hid]
          have : 0 ≤ α₃ - α₁ := sub_nonneg.mpr (h12.trans h23)
          positivity
        have hs2a3_pos : 0 < s₂ + α₃ := by linarith only [hs2_pos, hα₃_pos]
        have hs1a3_nonneg : 0 ≤ s₁ + α₃ := nonneg_of_mul_nonneg_left hfac_nonneg hs2a3_pos
        linarith only [hs1a3_nonneg, hgt]
    linarith only [hP_pos hgt hlt0, hP3_le]
  have hs0_le_neg1 : s₀ ≤ -α₁ := by
    by_contra hgt; replace hgt : -α₁ < s₀ := lt_of_not_ge hgt
    rcases lt_or_eq_of_le (show s₁ ≤ -α₁ by linarith only [hs1_le_neg2, h12]) with hlt1 | heq1
    · linarith only [hP_pos hlt1 hgt, hP1_le]
    · have heq2 : s₁ = -α₂ := by linarith only [hs1_le_neg2, h12, heq1]
      have ha12_eq : α₁ = α₂ := neg_inj.mp (heq1.symm.trans heq2)
      have hB' : B = α₁ ^ 2 + 2 * α₁ * α₃ := by
        rw [← hpair_α, ← ha12_eq]; ring
      have hs2_eq : s₂ = α₁ - s₀ := by
        linear_combination hsum_s - heq1
      have hpair_prod : s₀ * s₂ = -2 * α₁ * α₃ := by
        have hp' : (-α₁) * s₀ + s₀ * s₂ + s₂ * (-α₁) = -(α₁ ^ 2 + 2 * α₁ * α₃) := by
          linear_combination hpair_s - (s₀ + s₂) * heq1 - hB'
        linear_combination hp' + α₁ * hs2_eq
      have hprod_lt : -2 * α₁ ^ 2 < s₀ * s₂ := by
        have h1 : 0 < -s₀ := neg_pos.mpr hs0_neg
        have h2 : -s₀ < α₁ := by linarith only [hgt]
        have h3 : 0 < s₂ := hs2_pos
        have h4 : s₂ < 2 * α₁ := by linarith only [hs2_eq, hgt]
        have hm : (-s₀) * s₂ < α₁ * (2 * α₁) := mul_lt_mul'' h2 h4 h1.le h3.le
        linarith only [hm]
      have hprod_le : s₀ * s₂ ≤ -2 * α₁ ^ 2 := by
        have ha13 : α₁ ≤ α₃ := ha12_eq ▸ h23
        have hm : 2 * α₁ * α₁ ≤ 2 * α₁ * α₃ :=
          mul_le_mul_of_nonneg_left ha13 (by positivity)
        linarith only [hpair_prod, hm]
      linarith only [hprod_lt, hprod_le]
  refine ⟨h12, h23, hα₁_pos, ⟨hneg3_le_s1, hs1_le_neg2⟩, ⟨hneg2_le_s0, hs0_le_neg1⟩, ⟨?_, ?_⟩⟩
  · rintro (heq3 | heq2)
    · by_contra hne; have hlt23 : α₂ < α₃ := lt_of_le_of_ne h23 hne
      have hneg3 : (-α₃) ^ 3 - B * (-α₃) - A < 0 := by
        rw [hP3]
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (neg_neg_of_pos (by linarith only [hα₁_pos, h12, hlt23]))
            (sub_pos.mpr (h12.trans_lt hlt23)))
          (sub_pos.mpr hlt23)
      rw [← heq3] at hneg3; linarith only [hneg3, hr1]
    · by_contra hne; have hlt23 : α₂ < α₃ := lt_of_le_of_ne h23 hne
      rcases lt_or_eq_of_le h12 with hlt12 | ha12
      · have hpos2 : 0 < (-α₂) ^ 3 - B * (-α₂) - A := by
          rw [hP2]
          exact mul_pos (mul_pos (by linarith only [hα₁_pos, hlt12]) (sub_pos.mpr hlt12))
            (sub_pos.mpr hlt23)
        rw [← heq2] at hpos2; linarith only [hpos2, hr1]
      · have hs1_eq : s₁ = -α₁ := by linarith only [heq2, ha12]
        have hs0_eq : s₀ = -α₁ := le_antisymm hs0_le_neg1 (hs1_eq ▸ hs1_le_s0)
        have hB_eq : B = α₁ ^ 2 + 2 * α₁ * α₃ := by
          rw [← hpair_α, ← ha12]; ring
        have hs2_eq : s₂ = 2 * α₁ := by
          linear_combination hsum_s - hs1_eq - hs0_eq
        have hpair_eq : (-α₁) * (-α₁) + (-α₁) * s₂ + s₂ * (-α₁) = -B := by
          linear_combination hpair_s - (s₀ + s₂) * hs1_eq - (-α₁ + s₂) * hs0_eq
        have hzero : 2 * α₁ * (α₃ - α₁) = 0 := by
          calc 2 * α₁ * (α₃ - α₁)
              = (α₁ ^ 2 + 2 * α₁ * α₃) - 3 * α₁ ^ 2 := by ring
            _ = B + ((-α₁) * (-α₁) + (-α₁) * (2 * α₁) + (2 * α₁) * (-α₁)) := by
                rw [hB_eq]; ring
            _ = B + ((-α₁) * (-α₁) + (-α₁) * s₂ + s₂ * (-α₁)) := by rw [hs2_eq]
            _ = 0 := by linear_combination hpair_eq
        have hpos : 0 < 2 * α₁ * (α₃ - α₁) :=
          mul_pos (by positivity) (sub_pos.mpr (by linarith only [ha12, hlt23]))
        linarith only [hzero, hpos]
  · intro heq; right; linarith only [hneg3_le_s1, hs1_le_neg2, heq]

/-- Derivative of `crossCovEdgeAtS pX pY` at `s ≠ 0`. -/
theorem hasDerivAt_crossCovEdgeAtS {pX pY s : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) (hs : s ≠ 0) :
    HasDerivAt (crossCovEdgeAtS pX pY)
      ((s ^ 3 - (pX + pY + pX * pY) * s - 2 * pX * pY) / (pX * pY * s ^ 3)) s := by
  have hP : pX * pY ≠ 0 := (mul_pos hpX hpY).ne'
  have hden : pX * pY * s ^ 2 ≠ 0 := mul_ne_zero hP (pow_ne_zero 2 hs)
  have hd := ((((hasDerivAt_id s).add_const 1).mul ((hasDerivAt_id s).add_const pX)).mul
    ((hasDerivAt_id s).add_const pY)).div ((hasDerivAt_pow 2 s).const_mul (pX * pY)) hden
  convert hd using 1
  · ext x; simp [crossCovEdgeAtS_def]
  · simp only [id_eq, Nat.cast_ofNat, Pi.mul_apply]; field_simp [hP, hs]; ring

/-- Order of the Vieta critical points: `s₁ ≤ s₀ < 0 < s₂`. -/
theorem crossCovVieta_ordering {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    crossCovVietaS1 pX pY ≤ crossCovVietaS0 pX pY ∧
      crossCovVietaS0 pX pY < 0 ∧ 0 < crossCovVietaS2 pX pY := by
  obtain ⟨h1, h2, h3, _⟩ := crossCovVieta_roots_spec hpX hpY; exact ⟨h1, h2, h3⟩

/-- `s₀`, `s₁`, and `s₂` are roots of `s³ - (pX + pY + pX pY) s - 2 pX pY = 0`. -/
theorem crossCovVieta_cubics {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    let B := pX + pY + pX * pY
    let A := 2 * pX * pY
    crossCovVietaS1 pX pY ^ 3 - B * crossCovVietaS1 pX pY - A = 0 ∧
      crossCovVietaS0 pX pY ^ 3 - B * crossCovVietaS0 pX pY - A = 0 ∧
      crossCovVietaS2 pX pY ^ 3 - B * crossCovVietaS2 pX pY - A = 0 := by
  obtain ⟨_, _, _, h1, h2, h3, _⟩ := crossCovVieta_roots_spec hpX hpY; exact ⟨h1, h2, h3⟩

private lemma prod_three_eq_sorted (pX pY s : ℝ) :
    let α₁ := min 1 (min pX pY)
    let α₃ := max 1 (max pX pY)
    let α₂ := 1 + pX + pY - α₁ - α₃
    (s + 1) * (s + pX) * (s + pY) = (s + α₁) * (s + α₂) * (s + α₃) := by
  dsimp only
  set α₁ := min 1 (min pX pY); set α₃ := max 1 (max pX pY); set α₂ := 1 + pX + pY - α₁ - α₃
  have hsort : (α₁ = 1 ∧ α₂ = pX ∧ α₃ = pY) ∨ (α₁ = 1 ∧ α₂ = pY ∧ α₃ = pX) ∨
      (α₁ = pX ∧ α₂ = 1 ∧ α₃ = pY) ∨ (α₁ = pX ∧ α₂ = pY ∧ α₃ = 1) ∨
      (α₁ = pY ∧ α₂ = 1 ∧ α₃ = pX) ∨ (α₁ = pY ∧ α₂ = pX ∧ α₃ = 1) := by
    rcases le_total 1 pX with h1X | hX1 <;> rcases le_total pX pY with hXY | hYX <;>
      rcases le_total 1 pY with h1Y | hY1
    · left; exact ⟨by simp [α₁, min_eq_left hXY, min_eq_left h1X],
        by simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_left h1X,
          max_eq_right h1Y]; ring,
        by simp [α₃, max_eq_right hXY, max_eq_right h1Y]⟩
    · have hX_eq : pX = 1 := le_antisymm (hXY.trans hY1) h1X
      have hY_eq : pY = 1 := le_antisymm hY1 (h1X.trans hXY)
      subst hX_eq hY_eq; left; simp [α₁, α₂, α₃]
    · right; left; exact ⟨by simp [α₁, min_eq_right hYX, min_eq_left h1Y],
        by simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_left h1Y,
          max_eq_right h1X]; ring,
        by simp [α₃, max_eq_left hYX, max_eq_right h1X]⟩
    · right; right; right; right; left
      exact ⟨by simp [α₁, min_eq_right hYX, min_eq_right hY1],
        by simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_right hY1,
          max_eq_right h1X],
        by simp [α₃, max_eq_left hYX, max_eq_right h1X]⟩
    · right; right; left
      exact ⟨by simp [α₁, min_eq_left hXY, min_eq_right hX1],
        by simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_right hX1,
          max_eq_right h1Y]; ring,
        by simp [α₃, max_eq_right hXY, max_eq_right h1Y]⟩
    · right; right; right; left
      exact ⟨by simp [α₁, min_eq_left hXY, min_eq_right hX1],
        by simp [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_right hX1,
          max_eq_left hY1]; ring,
        by simp [α₃, max_eq_right hXY, max_eq_left hY1]⟩
    · have hX_eq : pX = 1 := le_antisymm hX1 (h1Y.trans hYX)
      have hY_eq : pY = 1 := le_antisymm (hYX.trans hX1) h1Y
      subst hX_eq hY_eq; left; simp [α₁, α₂, α₃]
    · right; right; right; right; right
      exact ⟨by simp [α₁, min_eq_right hYX, min_eq_right hY1],
        by simp [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_right hY1,
          max_eq_left hX1],
        by simp [α₃, max_eq_left hYX, max_eq_left hX1]⟩
  rcases hsort with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> ring

/-- Ordering of bulk edges: `z₀(pX, pY) ≤ 0 ≤ λ_-(pX, pY) < λ_+(pX, pY)` and
`0 ≤ γ_-(pX, pY) < γ_+(pX, pY)`. -/
theorem crossCovEdges_ordering {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    crossCovSqSpuriousEdge pX pY ≤ 0 ∧
      0 ≤ crossCovSqLowerEdge pX pY ∧
      crossCovSqLowerEdge pX pY < crossCovSqUpperEdge pX pY ∧
      0 ≤ crossCovLowerEdge pX pY ∧
      crossCovLowerEdge pX pY < crossCovUpperEdge pX pY := by
  obtain ⟨h12, h23, hα1, hs1_mem, hs0_mem, _⟩ := crossCovVietaS1_S0_interval hpX hpY
  obtain ⟨hs1_s0, hs0_neg, hs2_pos, hr1, _, _, _⟩ := crossCovVieta_roots_spec hpX hpY
  set α₁ := min 1 (min pX pY); set α₃ := max 1 (max pX pY); set α₂ := 1 + pX + pY - α₁ - α₃
  set s₀ := crossCovVietaS0 pX pY; set s₁ := crossCovVietaS1 pX pY; set s₂ := crossCovVietaS2 pX pY
  have hP : 0 < pX * pY := mul_pos hpX hpY
  have hs1_neg : s₁ < 0 := hs1_s0.trans_lt hs0_neg
  have hz0_le : crossCovSqSpuriousEdge pX pY ≤ 0 := by
    rw [crossCovSqSpuriousEdge_def, crossCovEdgeAtS_def, prod_three_eq_sorted]
    have h1 : s₀ + α₁ ≤ 0 := by linarith [hs0_mem.2]
    have h2 : 0 ≤ s₀ + α₂ := by linarith [hs0_mem.1]
    have h3 : 0 ≤ s₀ + α₃ := by linarith [hs0_mem.1, h23]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg h2 h3]) (by positivity)
  have hlam_lo_ge : 0 ≤ crossCovSqLowerEdge pX pY := by
    rw [crossCovSqLowerEdge_def, crossCovEdgeAtS_def, prod_three_eq_sorted]
    have h1 : s₁ + α₁ ≤ 0 := by linarith [hs1_mem.2, h12]
    have h2 : s₁ + α₂ ≤ 0 := by linarith [hs1_mem.2]
    have h3 : 0 ≤ s₁ + α₃ := by linarith [hs1_mem.1]
    have h12_nn : 0 ≤ (s₁ + α₁) * (s₁ + α₂) := mul_nonneg_of_nonpos_of_nonpos h1 h2
    exact div_nonneg (mul_nonneg h12_nn h3) (by positivity)
  have hlam_lt : crossCovSqLowerEdge pX pY < crossCovSqUpperEdge pX pY := by
    let L : ℝ → ℝ := fun s ↦
      (s + 1) * (s + pX) * (s + pY) - crossCovSqLowerEdge pX pY * pX * pY * s ^ 2
    have hAt : crossCovSqLowerEdge pX pY * pX * pY * s₁ ^ 2 =
        (s₁ + 1) * (s₁ + pX) * (s₁ + pY) := by
      rw [crossCovSqLowerEdge_def, crossCovEdgeAtS_def]
      change (s₁ + 1) * (s₁ + pX) * (s₁ + pY) / (pX * pY * s₁ ^ 2) * pX * pY * s₁ ^ 2 = _
      field_simp [hP.ne', hs1_neg.ne]
    have hL_s1 : L s₁ = 0 := sub_eq_zero.mpr hAt.symm
    have hL'_s1 : 3 * s₁ ^ 2 + 2 * (1 + pX + pY - crossCovSqLowerEdge pX pY * pX * pY) * s₁ +
        (pX + pY + pX * pY) = 0 := by
      have hmul : s₁ * (3 * s₁ ^ 2 + 2 * (1 + pX + pY - crossCovSqLowerEdge pX pY * pX * pY) * s₁ +
          (pX + pY + pX * pY)) =
          (s₁ ^ 3 - (pX + pY + pX * pY) * s₁ - 2 * pX * pY) +
            2 * ((s₁ + 1) * (s₁ + pX) * (s₁ + pY) -
              crossCovSqLowerEdge pX pY * pX * pY * s₁ ^ 2) := by ring
      rw [hr1, hAt] at hmul; simp at hmul
      exact hmul.resolve_left hs1_neg.ne
    let sTilde : ℝ := -(1 + pX + pY - crossCovSqLowerEdge pX pY * pX * pY) - 2 * s₁
    have hL_fac (s : ℝ) : L s = (s - s₁) ^ 2 * (s - sTilde) := by
      dsimp only [L, sTilde]
      linear_combination hL_s1 + (s - s₁) * hL'_s1
    have hsTilde_neg : sTilde < 0 := by
      have h0 := hL_fac 0
      dsimp only [L] at h0; simp at h0
      have hs1_sq : 0 < s₁ ^ 2 := sq_pos_of_ne_zero hs1_neg.ne
      nlinarith
    have hL_s2 : 0 < L s₂ := by
      rw [hL_fac]; exact mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
    rw [crossCovSqUpperEdge_def, crossCovEdgeAtS_def]
    rw [lt_div_iff₀ (by positivity)]
    dsimp only [L] at hL_s2; linarith
  refine ⟨hz0_le, hlam_lo_ge, hlam_lt, Real.sqrt_nonneg _,
    Real.sqrt_lt_sqrt hlam_lo_ge hlam_lt⟩

@[simp] theorem crossCovLowerEdge_sq {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    crossCovLowerEdge pX pY ^ 2 = crossCovSqLowerEdge pX pY :=
  Real.sq_sqrt (crossCovEdges_ordering hpX hpY).2.1

@[simp] theorem crossCovUpperEdge_sq {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    crossCovUpperEdge pX pY ^ 2 = crossCovSqUpperEdge pX pY :=
  Real.sq_sqrt
    ((crossCovEdges_ordering hpX hpY).2.1.trans (crossCovEdges_ordering hpX hpY).2.2.1.le)

/-- Exact factored form of the reduced discriminant cubic
`Q(pX, pY, z) = 4 (pX pY)⁴ (z - z₀)(z - λ_-)(z - λ_+)`. -/
theorem crossCovDiscCubic_eq_prod {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) (z : ℝ) :
    crossCovDiscCubic pX pY z =
      4 * (pX * pY) ^ 4 * (z - crossCovSqSpuriousEdge pX pY) *
        (z - crossCovSqLowerEdge pX pY) * (z - crossCovSqUpperEdge pX pY) := by
  obtain ⟨hs1_s0, hs0_neg, hs2_pos, hr1, hr0, hr2, hsum, hpair, hprod⟩ :=
    crossCovVieta_roots_spec hpX hpY
  set s₀ := crossCovVietaS0 pX pY; set s₁ := crossCovVietaS1 pX pY; set s₂ := crossCovVietaS2 pX pY
  have hP : pX * pY ≠ 0 := (mul_pos hpX hpY).ne'
  have hs0 : s₀ ≠ 0 := hs0_neg.ne; have hs1 : s₁ ≠ 0 := (hs1_s0.trans_lt hs0_neg).ne
  have hs2 : s₂ ≠ 0 := hs2_pos.ne'
  set A0 := 1 + pX + pY; set B0 := 2 * (pX + pY + pX * pY); set C0 := 3 * pX * pY
  set N : ℝ → ℝ := fun s ↦ A0 * s ^ 2 + B0 * s + C0
  have h1 : (s₀ + 1) * (s₀ + pX) * (s₀ + pY) = N s₀ := by
    dsimp [N, A0, B0, C0]; linear_combination hr0
  have h2 : (s₁ + 1) * (s₁ + pX) * (s₁ + pY) = N s₁ := by
    dsimp [N, A0, B0, C0]; linear_combination hr1
  have h3 : (s₂ + 1) * (s₂ + pX) * (s₂ + pY) = N s₂ := by
    dsimp [N, A0, B0, C0]; linear_combination hr2
  set e1 := s₁ + s₀ + s₂; set e2 := s₁ * s₀ + s₀ * s₂ + s₂ * s₁; set e3 := s₁ * s₀ * s₂
  have hE_prod2 : s₀ ^ 2 * s₁ ^ 2 * s₂ ^ 2 = e3 ^ 2 := by dsimp [e3]; ring
  have hE_sum : N s₀ * s₁ ^ 2 * s₂ ^ 2 + N s₁ * s₀ ^ 2 * s₂ ^ 2 + N s₂ * s₀ ^ 2 * s₁ ^ 2 =
      3 * A0 * e3 ^ 2 + B0 * e3 * e2 + C0 * (e2 ^ 2 - 2 * e1 * e3) := by
    dsimp only [N, e1, e2, e3]; ring
  have hE_pair : N s₀ * N s₁ * s₂ ^ 2 + N s₁ * N s₂ * s₀ ^ 2 + N s₂ * N s₀ * s₁ ^ 2 =
      3 * A0 ^ 2 * e3 ^ 2 + A0 * B0 * (2 * e3 * e2) +
        2 * A0 * C0 * (e2 ^ 2 - 2 * e1 * e3) + B0 ^ 2 * e3 * e1 +
        B0 * C0 * (e1 * e2 - 3 * e3) + C0 ^ 2 * (e1 ^ 2 - 2 * e2) := by
    dsimp only [N, e1, e2, e3]; ring
  have hE_prod_raw : N s₀ * N s₁ * N s₂ =
      A0 ^ 3 * (s₀ ^ 2 * s₁ ^ 2 * s₂ ^ 2) +
        A0 ^ 2 * B0 * (s₀ ^ 2 * s₁ ^ 2 * s₂ + s₀ ^ 2 * s₁ * s₂ ^ 2 + s₀ * s₁ ^ 2 * s₂ ^ 2) +
        A0 ^ 2 * C0 * (s₀ ^ 2 * s₁ ^ 2 + s₁ ^ 2 * s₂ ^ 2 + s₂ ^ 2 * s₀ ^ 2) +
        A0 * B0 ^ 2 * (s₀ ^ 2 * s₁ * s₂ + s₀ * s₁ ^ 2 * s₂ + s₀ * s₁ * s₂ ^ 2) +
        A0 * B0 * C0 *
          (s₀ ^ 2 * s₁ + s₀ * s₁ ^ 2 + s₁ ^ 2 * s₂ + s₁ * s₂ ^ 2 + s₂ ^ 2 * s₀ + s₂ * s₀ ^ 2) +
        A0 * C0 ^ 2 * (s₀ ^ 2 + s₁ ^ 2 + s₂ ^ 2) + B0 ^ 3 * (s₀ * s₁ * s₂) +
        B0 ^ 2 * C0 * (s₀ * s₁ + s₁ * s₂ + s₂ * s₀) + B0 * C0 ^ 2 * (s₀ + s₁ + s₂) + C0 ^ 3 := by
    dsimp only [N]; ring
  have hE_prod : N s₀ * N s₁ * N s₂ =
      A0 ^ 3 * e3 ^ 2 + A0 ^ 2 * B0 * e3 * e2 + A0 ^ 2 * C0 * (e2 ^ 2 - 2 * e1 * e3) +
        A0 * B0 ^ 2 * e3 * e1 + A0 * B0 * C0 * (e1 * e2 - 3 * e3) +
        A0 * C0 ^ 2 * (e1 ^ 2 - 2 * e2) + B0 ^ 3 * e3 + B0 ^ 2 * C0 * e2 +
        B0 * C0 ^ 2 * e1 + C0 ^ 3 := by
    rw [hE_prod_raw]; dsimp only [e1, e2, e3]; ring
  have he1 : e1 = 0 := hsum
  have he2 : e2 = -(pX + pY + pX * pY) := hpair
  have he3 : e3 = 2 * pX * pY := hprod
  rw [he3] at hE_prod2
  rw [he1, he2, he3] at hE_sum hE_pair hE_prod
  have hE_prod2' (X : ℝ) : X * s₀ ^ 2 * s₁ ^ 2 * s₂ ^ 2 = X * (2 * pX * pY) ^ 2 := by
    linear_combination X * hE_prod2
  change crossCovDiscCubic pX pY z =
    4 * (pX * pY) ^ 4 * (z - crossCovEdgeAtS pX pY s₀) *
      (z - crossCovEdgeAtS pX pY s₁) * (z - crossCovEdgeAtS pX pY s₂)
  rw [crossCovDiscCubic_def, crossCovEdgeAtS_def, crossCovEdgeAtS_def, crossCovEdgeAtS_def,
    h1, h2, h3]
  have hRHS_expand :
      4 * pX * pY * (pX * pY * z * s₀ ^ 2 - N s₀) * (pX * pY * z * s₁ ^ 2 - N s₁) *
        (pX * pY * z * s₂ ^ 2 - N s₂) =
      4 * (pX * pY) ^ 4 * z ^ 3 * (s₀ ^ 2 * s₁ ^ 2 * s₂ ^ 2) -
        4 * (pX * pY) ^ 3 * z ^ 2 *
          (N s₀ * s₁ ^ 2 * s₂ ^ 2 + N s₁ * s₀ ^ 2 * s₂ ^ 2 + N s₂ * s₀ ^ 2 * s₁ ^ 2) +
        4 * (pX * pY) ^ 2 * z *
          (N s₀ * N s₁ * s₂ ^ 2 + N s₁ * N s₂ * s₀ ^ 2 + N s₂ * N s₀ * s₁ ^ 2) -
        4 * (pX * pY) * (N s₀ * N s₁ * N s₂) := by ring
  field_simp [hP, hs0, hs1, hs2]
  rw [hE_prod2', hRHS_expand, hE_prod2, hE_sum, hE_pair, hE_prod]
  dsimp only [A0, B0, C0]
  ring

/-- Exact characterization of when the lower bulk edge vanishes: `λ_-(pX, pY) = 0` iff either
`(pX = 1 ∧ pY ≤ 1)`, `(pY = 1 ∧ pX ≤ 1)`, or `(pX = pY ∧ 1 ≤ pX)`. -/
theorem crossCovSqLowerEdge_eq_zero_iff {pX pY : ℝ} (hpX : 0 < pX) (hpY : 0 < pY) :
    crossCovSqLowerEdge pX pY = 0 ↔
      (pX = 1 ∧ pY ≤ 1) ∨ (pY = 1 ∧ pX ≤ 1) ∨ (pX = pY ∧ 1 ≤ pX) := by
  obtain ⟨h12, h23, ha1_pos, hs1_mem, hs0_mem, hdeg⟩ := crossCovVietaS1_S0_interval hpX hpY
  obtain ⟨hs1_s0, hs0_neg, _, _, _, _, hsum, _, hprod⟩ := crossCovVieta_roots_spec hpX hpY
  set α₁ := min 1 (min pX pY); set α₃ := max 1 (max pX pY); set α₂ := 1 + pX + pY - α₁ - α₃
  set s₁ := crossCovVietaS1 pX pY
  have hs1_neg : s₁ < 0 := hs1_s0.trans_lt hs0_neg
  have hP : 0 < pX * pY := mul_pos hpX hpY
  have hlam0 : crossCovSqLowerEdge pX pY = 0 ↔ α₂ = α₃ := by
    rw [crossCovSqLowerEdge_def, crossCovEdgeAtS_def, div_eq_zero_iff, prod_three_eq_sorted]
    have hden_ne : pX * pY * s₁ ^ 2 ≠ 0 := mul_ne_zero hP.ne' (pow_ne_zero 2 hs1_neg.ne)
    rw [or_iff_left hden_ne, mul_eq_zero, mul_eq_zero, ← hdeg]
    refine ⟨fun h ↦ ?_, fun h ↦
      h.elim (fun h3 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (Or.inr (by linarith)))⟩
    have hs1_le : crossCovVietaS1 pX pY ≤ -α₂ := hs1_mem.2
    rcases h with (h1 | h2) | h3
    · have ha12 : α₁ = α₂ := by linarith [hs1_le, h12, h1]
      have hs0_eq : crossCovVietaS0 pX pY = -α₁ := by
        linarith [hs0_mem.1, hs0_mem.2, ha12]
      have hs2_eq : crossCovVietaS2 pX pY = 2 * α₁ := by
        linarith [hsum, h1, hs0_eq]
      have hprod_α : α₁ * α₂ * α₃ = pX * pY := by
        have hp0 := prod_three_eq_sorted pX pY 0; linarith
      have h1' : crossCovVietaS1 pX pY = -α₁ := by linarith
      have h3 : (-α₁) * (-α₁) * (2 * α₁) = 2 * pX * pY := by
        calc (-α₁) * (-α₁) * (2 * α₁)
            = s₁ * crossCovVietaS0 pX pY * crossCovVietaS2 pX pY := by
                dsimp [s₁]; rw [h1', hs0_eq, hs2_eq]
          _ = 2 * pX * pY := hprod
      have hdiff0 : (α₃ - α₁) * α₁ ^ 2 = 0 := by
        linear_combination hprod_α - h3 / 2 + α₁ * α₃ * ha12
      have ha13 : α₁ = α₃ :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right (sq_pos_of_pos ha1_pos).ne')).symm
      exact Or.inr (by linarith [h1, ha12, ha13])
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  rw [hlam0]
  rcases le_total 1 pX with h1X | hX1 <;> rcases le_total pX pY with hXY | hYX <;>
    rcases le_total 1 pY with h1Y | hY1
  · simp only [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_left h1X, max_eq_right h1Y]
    constructor
    · intro h; right; right; exact ⟨by linarith, h1X⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;> linarith
  · have hX_eq : pX = 1 := le_antisymm (hXY.trans hY1) h1X
    have hY_eq : pY = 1 := le_antisymm hY1 (h1X.trans hXY)
    subst hX_eq hY_eq; simp [α₁, α₂, α₃]
  · simp only [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_left h1Y, max_eq_right h1X]
    constructor
    · intro h; right; right; exact ⟨by linarith, h1X⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;> linarith
  · simp only [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_right hY1, max_eq_right h1X]
    constructor
    · intro h; left; exact ⟨by linarith, hY1⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;> linarith
  · simp only [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_right hX1, max_eq_right h1Y]
    constructor
    · intro h; right; left; exact ⟨by linarith, hX1⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;> linarith
  · simp only [α₁, α₂, α₃, min_eq_left hXY, max_eq_right hXY, min_eq_right hX1, max_eq_left hY1]
    constructor
    · intro h; right; left; exact ⟨by linarith, hX1⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;> linarith
  · have hX_eq : pX = 1 := le_antisymm hX1 (h1Y.trans hYX)
    have hY_eq : pY = 1 := le_antisymm (hYX.trans hX1) h1Y
    subst hX_eq hY_eq; simp [α₁, α₂, α₃]
  · simp only [α₁, α₂, α₃, min_eq_right hYX, max_eq_left hYX, min_eq_right hY1, max_eq_left hX1]
    constructor
    · intro h; left; exact ⟨by linarith, hY1⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;> linarith

/-- Symmetry of the bulk edges under `(pX, pY) ↦ (pY, pX)`. -/
theorem crossCovBulkEdges_symm (pX pY : ℝ) :
    crossCovSqLowerEdge pX pY = crossCovSqLowerEdge pY pX ∧
      crossCovSqUpperEdge pX pY = crossCovSqUpperEdge pY pX ∧
      crossCovLowerEdge pX pY = crossCovLowerEdge pY pX ∧
      crossCovUpperEdge pX pY = crossCovUpperEdge pY pX := by
  have hB : pX + pY + pX * pY = pY + pX + pY * pX := by ring
  have hA : 2 * pX * pY = 2 * pY * pX := by ring
  have hth : vietaTheta pX pY = vietaTheta pY pX := by dsimp [vietaTheta]; rw [hB, hA]
  have hs1 : crossCovVietaS1 pX pY = crossCovVietaS1 pY pX := by
    dsimp [crossCovVietaS1]; rw [hB, hth]
  have hs2 : crossCovVietaS2 pX pY = crossCovVietaS2 pY pX := by
    dsimp [crossCovVietaS2]; rw [hB, hth]
  have hPhi (s : ℝ) : crossCovEdgeAtS pX pY s = crossCovEdgeAtS pY pX s := by
    dsimp [crossCovEdgeAtS]; ring
  have hlo : crossCovSqLowerEdge pX pY = crossCovSqLowerEdge pY pX := by
    rw [crossCovSqLowerEdge_def, crossCovSqLowerEdge_def, hs1, hPhi]
  have hhi : crossCovSqUpperEdge pX pY = crossCovSqUpperEdge pY pX := by
    rw [crossCovSqUpperEdge_def, crossCovSqUpperEdge_def, hs2, hPhi]
  exact ⟨hlo, hhi, by rw [crossCovLowerEdge_def, crossCovLowerEdge_def, hlo],
    by rw [crossCovUpperEdge_def, crossCovUpperEdge_def, hhi]⟩

private lemma diag_vieta_roots {p : ℝ} (hp : 0 < p) :
    let d := Real.sqrt (p * (p + 8))
    crossCovVietaS2 p p = (p + d) / 2 ∧
      crossCovVietaS1 p p = if p < 1 then (p - d) / 2 else -p := by
  dsimp only
  obtain ⟨hs1_s0, _, hs2_pos, hr1, hr0, hr2, hsum, _, _⟩ := crossCovVieta_roots_spec hp hp
  set s₀ := crossCovVietaS0 p p; set s₁ := crossCovVietaS1 p p; set s₂ := crossCovVietaS2 p p
  set d := Real.sqrt (p * (p + 8))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = p * (p + 8) := Real.sq_sqrt (by positivity)
  set rPlus := (p + d) / 2; set rMinus := (p - d) / 2
  have hrPlus_pos : 0 < rPlus := by positivity
  have hrMinus_neg : rMinus < 0 := by
    dsimp [rMinus]; nlinarith [show p < d by nlinarith]
  have hrPlus_quad : rPlus ^ 2 - p * rPlus - 2 * p = 0 := by
    dsimp [rPlus]; linear_combination hd_sq / 4
  have hroot_cases (s : ℝ) (hs : s ^ 3 - (p + p + p * p) * s - 2 * p * p = 0) :
      s = -p ∨ s = rPlus ∨ s = rMinus := by
    have hfac : s ^ 3 - (p + p + p * p) * s - 2 * p * p =
        (s + p) * (s ^ 2 - p * s - 2 * p) := by ring
    rw [hfac, mul_eq_zero] at hs
    rcases hs with h1 | h2
    · exact Or.inl (eq_neg_of_add_eq_zero_left h1)
    · have hsq : (s - rPlus) * (s - rMinus) = 0 := by
        dsimp [rPlus, rMinus]; linear_combination h2 - hd_sq / 4
      rcases mul_eq_zero.mp hsq with ha | hb
      · exact Or.inr (Or.inl (sub_eq_zero.mp ha))
      · exact Or.inr (Or.inr (sub_eq_zero.mp hb))
  have hs2_eq : s₂ = rPlus := by
    rcases hroot_cases s₂ hr2 with h1 | h2 | h3 <;> linarith [hs2_pos]
  have h10_ne : s₁ ≠ rPlus ∧ s₀ ≠ rPlus := ⟨by linarith, by linarith⟩
  have hc1 : s₁ = -p ∨ s₁ = rMinus :=
    (hroot_cases s₁ hr1).elim Or.inl (fun h ↦ Or.inr (h.resolve_left h10_ne.1))
  have hc0 : s₀ = -p ∨ s₀ = rMinus :=
    (hroot_cases s₀ hr0).elim Or.inl (fun h ↦ Or.inr (h.resolve_left h10_ne.2))
  refine ⟨hs2_eq, ?_⟩
  split_ifs with hp1
  · rcases hc1 with h1 | h1
    · exfalso
      rcases hc0 with h0 | h0
      · have hrp : rPlus = 2 * p := by
          have hs' := hsum; rw [h1, h0, hs2_eq] at hs'; linarith
        nlinarith [hrPlus_quad, hp]
      · have hd_le : d ≤ 3 * p := by
          have hs' := hs1_s0; rw [h1, h0] at hs'; dsimp [rMinus] at hs'; linarith
        nlinarith [hd_sq, hd_pos, hp]
    · exact h1
  · push Not at hp1
    rcases hc1 with h1 | h1
    · exact h1
    · rcases hc0 with h0 | h0
      · have hd_ge : 3 * p ≤ d := by
          have hs' := hs1_s0; rw [h1, h0] at hs'; dsimp [rMinus] at hs'; linarith
        have hp_eq : p = 1 := by nlinarith [hd_sq, hd_ge, hp]
        subst hp_eq
        have hd_val : d = 3 := by nlinarith [hd_sq, hd_pos]
        rw [h1]; dsimp [rMinus]; rw [hd_val]; norm_num
      · have hd3 : d = 3 * p := by
          have hs' := hsum; rw [h1, h0, hs2_eq] at hs'; dsimp [rPlus, rMinus] at hs'; linarith
        have hp_eq : p = 1 := by nlinarith [hd_sq, sq_nonneg (p - 1), hp]
        subst hp_eq
        have hd_val : d = 3 := by nlinarith [hd_sq, hd_pos]
        rw [h1]; dsimp [rMinus]; rw [hd_val]; norm_num

private lemma diag_eval_quad_edge {p r : ℝ} (hp : 0 < p) (hr_ne : r ≠ 0)
    (hrq : r ^ 2 - p * r - 2 * p = 0) :
    crossCovEdgeAtS p p r =
      ((8 + 20 * p - p ^ 2) + 2 * (r - p / 2) * (p + 8)) / (8 * p ^ 2) := by
  have hr2 : r ^ 2 = p * r + 2 * p := by linear_combination hrq
  have hr3 : r ^ 3 = (p ^ 2 + 2 * p) * r + 2 * p ^ 2 := by
    calc r ^ 3 = r * r ^ 2 := by ring
      _ = r * (p * r + 2 * p) := by rw [hr2]
      _ = p * r ^ 2 + 2 * p * r := by ring
      _ = p * (p * r + 2 * p) + 2 * p * r := by rw [hr2]
      _ = (p ^ 2 + 2 * p) * r + 2 * p ^ 2 := by ring
  rw [crossCovEdgeAtS_def]; field_simp [hp.ne', hr_ne]
  calc (r + 1) * (r + p) ^ 2 * 8
      = 8 * r ^ 3 + (16 * p + 8) * r ^ 2 + (8 * p ^ 2 + 16 * p) * r + 8 * p ^ 2 := by ring
    _ = 8 * ((p ^ 2 + 2 * p) * r + 2 * p ^ 2) + (16 * p + 8) * (p * r + 2 * p) +
          (8 * p ^ 2 + 16 * p) * r + 8 * p ^ 2 := by rw [hr3, hr2]
    _ = p * ((2 * p + 16) * (p * r + 2 * p) +
          (4 * p + 32 + 8 + 12 * p - 2 * p ^ 2) * r + (16 + 24 * p - 4 * p ^ 2)) := by ring
    _ = p * ((2 * p + 16) * r ^ 2 +
          (4 * p + 32 + 8 + 12 * p - 2 * p ^ 2) * r + (16 + 24 * p - 4 * p ^ 2)) := by rw [hr2]
    _ = (p * r + 2 * p) * (8 + p * 20 - p ^ 2 + (r * 2 - p) * (p + 8)) := by
          have h1 : (p * r + 2 * p) * (8 + p * 20 - p ^ 2 + (r * 2 - p) * (p + 8)) =
              p * ((2 * p + 16) * r ^ 2 +
                (4 * p + 32 + 8 + 12 * p - 2 * p ^ 2) * r + (16 + 24 * p - 4 * p ^ 2)) := by
            simp only [hr2]; ring_nf; simp only [hr2]; ring
          rw [h1]
    _ = r ^ 2 * (8 + p * 20 - p ^ 2 + (r * 2 - p) * (p + 8)) := by rw [← hr2]

/-- Equal-aspect closed forms on the diagonal `pX = pY = p > 0`:
`λ_+(p, p) = ((8 + 20p - p²) + √(p(8 + p)³)) / (8p²) = productMPSqUpperEdge p (1 / p)` and
`λ_-(p, p) = max 0 (((8 + 20p - p²) - √(p(8 + p)³)) / (8p²))`. -/
theorem crossCovSqEdges_diag {p : ℝ} (hp : 0 < p) :
    crossCovSqUpperEdge p p = ((8 + 20 * p - p ^ 2) + Real.sqrt (p * (8 + p) ^ 3)) / (8 * p ^ 2) ∧
      crossCovSqUpperEdge p p = productMPSqUpperEdge p (1 / p) ∧
      crossCovSqLowerEdge p p =
        (if p < 1 then ((8 + 20 * p - p ^ 2) - Real.sqrt (p * (8 + p) ^ 3)) / (8 * p ^ 2) else 0) ∧
      crossCovLowerEdge p p = productMPLowerEdge p (1 / p) ∧
      crossCovUpperEdge p p = productMPUpperEdge p (1 / p) := by
  obtain ⟨hs2_eq, hs1_eq⟩ := diag_vieta_roots hp
  set d := Real.sqrt (p * (p + 8))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = p * (p + 8) := Real.sq_sqrt (by positivity)
  set rPlus := (p + d) / 2; set rMinus := (p - d) / 2
  have hrPlus_pos : 0 < rPlus := by positivity
  have hrMinus_neg : rMinus < 0 := by
    dsimp [rMinus]; nlinarith [show p < d by nlinarith]
  have hrPlus_quad : rPlus ^ 2 - p * rPlus - 2 * p = 0 := by
    dsimp [rPlus]; linear_combination hd_sq / 4
  have hrMinus_quad : rMinus ^ 2 - p * rMinus - 2 * p = 0 := by
    dsimp [rMinus]; linear_combination hd_sq / 4
  have hsqrt_rel : d * (p + 8) = Real.sqrt (p * (8 + p) ^ 3) := by
    have h1 : Real.sqrt (p * (8 + p) ^ 3) = Real.sqrt ((p * (p + 8)) * (p + 8) ^ 2) := by
      congr 1; ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hhi_eq : crossCovSqUpperEdge p p =
      ((8 + 20 * p - p ^ 2) + Real.sqrt (p * (8 + p) ^ 3)) / (8 * p ^ 2) := by
    rw [crossCovSqUpperEdge_def, hs2_eq, diag_eval_quad_edge hp hrPlus_pos.ne' hrPlus_quad]
    dsimp [rPlus]; rw [← hsqrt_rel]; ring
  have hsqrt_comm : Real.sqrt (p * (p + 8) ^ 3) = Real.sqrt (p * (8 + p) ^ 3) := by
    congr 1; ring
  have hhi_mp : crossCovSqUpperEdge p p = productMPSqUpperEdge p (1 / p) := by
    rw [hhi_eq, productMPSqUpperEdge_def, hsqrt_comm]; field_simp [hp.ne']
  have hlo_eq : crossCovSqLowerEdge p p =
      if p < 1 then ((8 + 20 * p - p ^ 2) - Real.sqrt (p * (8 + p) ^ 3)) / (8 * p ^ 2) else 0 := by
    rw [crossCovSqLowerEdge_def, hs1_eq]
    split_ifs with hp1
    · rw [diag_eval_quad_edge hp hrMinus_neg.ne hrMinus_quad]
      dsimp [rMinus]; rw [← hsqrt_rel]; ring
    · rw [crossCovEdgeAtS_def]; simp
  have hp_inv : 0 < 1 / p := one_div_pos.mpr hp
  have hord_pp := crossCovEdges_ordering hp hp
  have hup_sv : crossCovUpperEdge p p = productMPUpperEdge p (1 / p) := by
    have h2 : 0 ≤ productMPUpperEdge p (1 / p) :=
      (productMPUpperEdge_pos hp.le hp_inv).le
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) h2).mp ?_
    rw [Real.sq_sqrt (hord_pp.2.1.trans hord_pp.2.2.1.le), hhi_mp, productMPUpperEdge_sq hp.le]
  have hlo_sv : crossCovLowerEdge p p = productMPLowerEdge p (1 / p) := by
    have h1 := hord_pp.2.1
    have h2 : 0 ≤ productMPLowerEdge p (1 / p) :=
      productMPLowerEdge_nonneg p hp_inv.le
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) h2).mp ?_
    rw [Real.sq_sqrt h1, productMPLowerEdge_sq hp.le, hlo_eq]
    split_ifs with hp1
    · rw [max_eq_right]
      · rw [productMPSqLowerEdge_def, hsqrt_comm]; field_simp [hp.ne']
      · have hpos_lo :
            0 ≤ ((8 + 20 * p - p ^ 2) - Real.sqrt (p * (8 + p) ^ 3)) / (8 * p ^ 2) := by
          have h1' := h1; rw [hlo_eq] at h1'; simp only [hp1, ↓reduceIte] at h1'; exact h1'
        calc 0 ≤ ((8 + 20 * p - p ^ 2) - Real.sqrt (p * (8 + p) ^ 3)) / (8 * p ^ 2) := hpos_lo
          _ = productMPSqLowerEdge p (1 / p) := by
                rw [productMPSqLowerEdge_def, hsqrt_comm]; field_simp [hp.ne']
    · rw [Eq.comm, max_eq_left]
      rw [productMPSqLowerEdge_def, hsqrt_comm]
      have hnonpos : ((8 + 20 * p - p ^ 2) - Real.sqrt (p * (8 + p) ^ 3)) / (8 * p ^ 2) ≤ 0 := by
        rw [div_nonpos_iff]; right
        refine ⟨?_, by positivity⟩
        have hp1_ge : 0 ≤ p - 1 := sub_nonneg.mpr (not_lt.mp hp1)
        have hsq_le : (8 + 20 * p - p ^ 2) ^ 2 ≤ p * (8 + p) ^ 3 := by
          have hdiff : p * (8 + p) ^ 3 - (8 + 20 * p - p ^ 2) ^ 2 = 64 * (p - 1) ^ 3 := by ring
          linarith [show 0 ≤ 64 * (p - 1) ^ 3 by positivity]
        have hrt_ge : 8 + 20 * p - p ^ 2 ≤ Real.sqrt (p * (8 + p) ^ 3) := by
          calc 8 + 20 * p - p ^ 2 ≤ |8 + 20 * p - p ^ 2| := le_abs_self _
            _ = Real.sqrt ((8 + 20 * p - p ^ 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (p * (8 + p) ^ 3) := Real.sqrt_le_sqrt hsq_le
        linarith
      calc ((8 + 20 * p - p ^ 2) - Real.sqrt (p * (8 + p) ^ 3)) / 8 * (1 / p) ^ 2
          = ((8 + 20 * p - p ^ 2) - Real.sqrt (p * (8 + p) ^ 3)) / (8 * p ^ 2) := by
              field_simp [hp.ne']
        _ ≤ 0 := hnonpos
  exact ⟨hhi_eq, hhi_mp, hlo_eq, hlo_sv, hup_sv⟩

end DiscriminantAndEdges

/-! ### Part 4: Concrete parameter witnesses across sampling regimes -/

section Witnesses

open scoped ENNReal

/-- Concrete evaluation at `(pX, pY) = (1, 1)`: zero lower edge, `λ_+(1, 1) = 27 / 4`, and zero
origin atoms. -/
private theorem crossCov_one_one_witness :
    crossCovSqLowerEdge 1 1 = 0 ∧ crossCovSqUpperEdge 1 1 = 27 / 4 ∧
      crossCovSqLaw 1 1 {0} = 0 ∧ crossCovGramLaw 1 1 {0} = 0 := by
  obtain ⟨hhi, _, hlo, _, _⟩ := crossCovSqEdges_diag zero_lt_one
  refine ⟨by simp [hlo], ?_, by simp [crossCovSqLaw_singleton_zero],
    by simp [crossCovGramLaw_singleton_zero]⟩
  rw [hhi, show (1 : ℝ) * (8 + 1) ^ 3 = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete evaluation at `(pX, pY) = (1 / 2, 1 / 2)`: positive lower edge `(71 - 17√17) / 8`,
zero `crossCovSqLaw` atom, and `1 / 2` Gram origin atom. -/
private theorem crossCov_half_half_witness :
    crossCovSqLowerEdge (1 / 2) (1 / 2) = (71 - 17 * Real.sqrt 17) / 8 ∧
      crossCovSqUpperEdge (1 / 2) (1 / 2) = (71 + 17 * Real.sqrt 17) / 8 ∧
      crossCovSqLaw (1 / 2) (1 / 2) {0} = 0 ∧
      crossCovGramLaw (1 / 2) (1 / 2) {0} = ENNReal.ofReal (1 / 2) := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hhi, _, hlo, _, _⟩ := crossCovSqEdges_diag hp
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (8 + 1 / 2) ^ 3) = 17 * Real.sqrt 17 / 4 := by
    rw [show (1 / 2 : ℝ) * (8 + 1 / 2) ^ 3 = 17 * (17 / 4) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  refine ⟨?_, ?_, by rw [crossCovSqLaw_singleton_zero hp hp]; norm_num,
    by rw [crossCovGramLaw_singleton_zero hp hp]; norm_num⟩
  · rw [hlo]; simp only [show (1 / 2 : ℝ) < 1 by norm_num, ↓reduceIte]; rw [hsq]; ring
  · rw [hhi, hsq]; ring

/-- Concrete evaluation in the mixed asymmetric regime `(pX, pY) = (2, 1 / 2)`: strictly positive
lower edge, `1 / 2` squared origin atom, and zero Gram origin atom. -/
private theorem crossCov_two_half_witness :
    0 < crossCovSqLowerEdge 2 (1 / 2) ∧
      crossCovSqLaw 2 (1 / 2) {0} = ENNReal.ofReal (1 / 2) ∧
      crossCovGramLaw 2 (1 / 2) {0} = 0 := by
  have hpX : (0 : ℝ) < 2 := by norm_num
  have hpY : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨lt_of_le_of_ne (crossCovEdges_ordering hpX hpY).2.1 (fun h ↦ by
      rw [eq_comm, crossCovSqLowerEdge_eq_zero_iff hpX hpY] at h; norm_num at h),
    by rw [crossCovSqLaw_singleton_zero hpX hpY]; norm_num,
    by rw [crossCovGramLaw_singleton_zero hpX hpY]; norm_num⟩

end Witnesses

end PaperLib.ProbabilityTheory

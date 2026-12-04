module

public import PaperLib.Analysis.SpecialFunctions.FoxH.Product
public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Málaga ($\mathcal{M}$) Atmospheric Optical Turbulence Distribution

This module formalizes the Málaga ($\mathcal{M}$) probability distribution for atmospheric optical
scintillation with pointing errors (Jurado-Navas et al., 2011; Ansari, Yilmaz, and Alouini, 2013),
including heterodyne ($s = 1$) and intensity modulation / direct detection ($s = 2$) electrical
signal-to-noise ratio (SNR) regimes, detection-order reduction of
$G^{3,0}_{1,3}(\cdot \gamma^{1/s})$ to $G^{3s,0}_{s,3s}(\cdot \gamma)$, Mellin convolution
representation, and positivity and continuity properties.

## Main declarations

* `ProbabilityTheory.malagaCoherentPower`, `ProbabilityTheory.malagaCoherentPower_pos`:
  total coherent optical power $\zeta_t$ and its strict positivity for $h_0 > 0$ and
  $\varrho \in [0, 1]$.
* `ProbabilityTheory.malagaElectricalSNR`, `ProbabilityTheory.malagaElectricalSNR_one`,
  `ProbabilityTheory.malagaElectricalSNR_two`, `ProbabilityTheory.malagaElectricalSNR_pos`:
  average electrical SNR $\mu_s$ for detection modes $s \in \{1, 2\}$.
* `ProbabilityTheory.malagaCoeffZ1`, `ProbabilityTheory.malagaCoeffZ2`,
  `ProbabilityTheory.malagaCoeffZ3`, `ProbabilityTheory.malagaCoeffZ4`,
  `ProbabilityTheory.malagaCoeffJ`, `ProbabilityTheory.malagaCoeffH`,
  `ProbabilityTheory.malagaCoeffW`: Málaga PDF and CDF normalization weights.
* `ProbabilityTheory.malagaSeqL1`, `ProbabilityTheory.malagaSeqL2`:
  Gauss--Legendre $s$-fold parameter sequences for $G^{3s,0}_{s,3s}$.
* `ProbabilityTheory.malagaPDFReal`, `ProbabilityTheory.malagaPDF`,
  `ProbabilityTheory.malagaMeasure`, `ProbabilityTheory.malagaCDFMeijerG`:
  real and $\mathbb{R}_{\ge 0\infty}$-valued densities, probability measure on $\mathbb{R}$, and
  Meijer-$G$ CDF.
* `ProbabilityTheory.malagaCoeffZ1_mul_coeffH`, `ProbabilityTheory.meijerG_one_three_rpow_inv_eq`,
  `ProbabilityTheory.malagaPDFReal_eq_meijerG_s`: algebraic simplification and reduction from
  $G^{3,0}_{1,3}$ to $G^{3s,0}_{s,3s}$ for $s \in \{1, 2\}$.
* `ProbabilityTheory.malagaPDFReal_pos`, `ProbabilityTheory.malagaPDFReal_nonneg`,
  `ProbabilityTheory.continuousOn_meijerG_one_three`: strict positivity, global nonnegativity,
  and continuity of the underlying $G^{3,0}_{1,3}$ kernel on $(0, \infty)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Coherent Power, Electrical SNR, and Normalization Coefficients -/

/-- Total average optical power $\zeta_t$ of the coherent line-of-sight and coupled scattering
components in the Málaga ($\mathcal{M}$) turbulence model. -/
def malagaCoherentPower (h₀ ϱ θx θy : ℝ) : ℝ :=
  let ζ := 2 * h₀ * (1 - ϱ)
  ζ + 2 * h₀ * ϱ + √(2 * h₀ * ϱ * ζ) * Real.cos (θx - θy)

/-- Unfolding lemma for `ProbabilityTheory.malagaCoherentPower`. -/
theorem malagaCoherentPower_def (h₀ ϱ θx θy : ℝ) :
    malagaCoherentPower h₀ ϱ θx θy =
      let ζ := 2 * h₀ * (1 - ϱ)
      ζ + 2 * h₀ * ϱ + √(2 * h₀ * ϱ * ζ) * Real.cos (θx - θy) :=
  rfl

/-- Strict positivity of `ProbabilityTheory.malagaCoherentPower` for $h_0 > 0$ and
$\varrho \in [0, 1]$. -/
theorem malagaCoherentPower_pos {h₀ ϱ θx θy : ℝ} (hh₀ : 0 < h₀) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) :
    0 < malagaCoherentPower h₀ ϱ θx θy := by
  rw [malagaCoherentPower_def]; dsimp only
  set ζ : ℝ := 2 * h₀ * (1 - ϱ)
  set η : ℝ := 2 * h₀ * ϱ
  have hζ : 0 ≤ ζ := mul_nonneg (mul_nonneg two_pos.le hh₀.le) (sub_nonneg.mpr hϱ1)
  have hη : 0 ≤ η := mul_nonneg (mul_nonneg two_pos.le hh₀.le) hϱ0
  have hsum : ζ + η = 2 * h₀ := by dsimp [ζ, η]; ring
  have hprod : 2 * h₀ * ϱ * ζ = η * ζ := rfl
  have hamgm : 2 * √(η * ζ) ≤ η + ζ := by
    have hsq := two_mul_le_add_sq (√η) (√ζ)
    rw [mul_assoc, ← Real.sqrt_mul hη, Real.sq_sqrt hη, Real.sq_sqrt hζ] at hsq
    exact hsq
  have hcos : -√(η * ζ) ≤ √(η * ζ) * Real.cos (θx - θy) := by
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (θx - θy)) (Real.sqrt_nonneg (η * ζ))
    linarith
  rw [hprod]; linarith

/-- Average electrical SNR $\mu_s$ under heterodyne detection ($s = 1$) and intensity modulation /
direct detection ($s = 2$), returning `0` outside $s \in \{1, 2\}$. -/
def malagaElectricalSNR (a ε r ζt φ : ℝ) (b s : ℕ) : ℝ :=
  if s = 1 then φ
  else if s = 2 then
    (a * ε ^ 2 * (ε ^ 2 + 1) ^ (-2 : ℝ) * (ε ^ 2 + 2) * (r + ζt)) /
      ((a + 1) * (2 * r * (r + 2 * ζt) + ζt ^ 2 * (1 + 1 / (b : ℝ)))) * φ
  else 0

/-- Unfolding lemma for `ProbabilityTheory.malagaElectricalSNR`. -/
theorem malagaElectricalSNR_def (a ε r ζt φ : ℝ) (b s : ℕ) :
    malagaElectricalSNR a ε r ζt φ b s =
      if s = 1 then φ
      else if s = 2 then
        (a * ε ^ 2 * (ε ^ 2 + 1) ^ (-2 : ℝ) * (ε ^ 2 + 2) * (r + ζt)) /
          ((a + 1) * (2 * r * (r + 2 * ζt) + ζt ^ 2 * (1 + 1 / (b : ℝ)))) * φ
      else 0 :=
  rfl

/-- Heterodyne specialization ($s = 1$) of `ProbabilityTheory.malagaElectricalSNR`. -/
@[simp]
theorem malagaElectricalSNR_one (a ε r ζt φ : ℝ) (b : ℕ) :
    malagaElectricalSNR a ε r ζt φ b 1 = φ := by
  simp [malagaElectricalSNR]

/-- Direct-detection specialization ($s = 2$) of `ProbabilityTheory.malagaElectricalSNR`. -/
@[simp]
theorem malagaElectricalSNR_two (a ε r ζt φ : ℝ) (b : ℕ) :
    malagaElectricalSNR a ε r ζt φ b 2 =
      (a * ε ^ 2 * (ε ^ 2 + 1) ^ (-2 : ℝ) * (ε ^ 2 + 2) * (r + ζt)) /
        ((a + 1) * (2 * r * (r + 2 * ζt) + ζt ^ 2 * (1 + 1 / (b : ℝ)))) * φ := by
  simp [malagaElectricalSNR]

/-- Strict positivity of `ProbabilityTheory.malagaElectricalSNR` for positive parameters and
$s \in \{1, 2\}$. -/
theorem malagaElectricalSNR_pos {a ε r ζt φ : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hφ : 0 < φ)
    (hb : 1 ≤ b) (hs : s = 1 ∨ s = 2) :
    0 < malagaElectricalSNR a ε r ζt φ b s := by
  rcases hs with rfl | rfl
  · simp [hφ]
  · rw [malagaElectricalSNR_two]
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    have hp1 : 0 < (ε ^ 2 + 1) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    positivity

/-- Leading normalization coefficient $Z_1(a, \varepsilon, r, \zeta_t, b, s)$ of the Málaga PDF. -/
def malagaCoeffZ1 (a ε r ζt : ℝ) (b s : ℕ) : ℝ :=
  (ε ^ 2 * a ^ (a / 2)) / ((s : ℝ) * r ^ (1 + a / 2) * Real.Gamma a) *
    (r * (b : ℝ) / (r * (b : ℝ) + ζt)) ^ ((b : ℝ) + a / 2)

/-- Unfolding lemma for `ProbabilityTheory.malagaCoeffZ1`. -/
theorem malagaCoeffZ1_def (a ε r ζt : ℝ) (b s : ℕ) :
    malagaCoeffZ1 a ε r ζt b s =
      (ε ^ 2 * a ^ (a / 2)) / ((s : ℝ) * r ^ (1 + a / 2) * Real.Gamma a) *
        (r * (b : ℝ) / (r * (b : ℝ) + ζt)) ^ ((b : ℝ) + a / 2) :=
  rfl

/-- Strict positivity of `ProbabilityTheory.malagaCoeffZ1`. -/
theorem malagaCoeffZ1_pos {a ε r ζt : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hb : 1 ≤ b) (hs : 1 ≤ s) :
    0 < malagaCoeffZ1 a ε r ζt b s := by
  rw [malagaCoeffZ1_def]
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < (ε ^ 2 * a ^ (a / 2)) / ((s : ℝ) * r ^ (1 + a / 2) * Real.Gamma a) :=
    div_pos (mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos ha _))
      (mul_pos (mul_pos hs_pos (Real.rpow_pos_of_pos hr _)) (Real.Gamma_pos_of_pos ha))
  exact mul_pos h1 (Real.rpow_pos_of_pos (div_pos (mul_pos hr hb_pos) (by positivity)) _)

/-- Scale argument coefficient $Z_2(a, \varepsilon, r, \zeta_t, b)$ of the Málaga PDF. -/
def malagaCoeffZ2 (a ε r ζt : ℝ) (b : ℕ) : ℝ :=
  (ε ^ 2 * a * (b : ℝ) * (r + ζt)) / ((ε ^ 2 + 1) * (r * (b : ℝ) + ζt))

/-- Unfolding lemma for `ProbabilityTheory.malagaCoeffZ2`. -/
theorem malagaCoeffZ2_def (a ε r ζt : ℝ) (b : ℕ) :
    malagaCoeffZ2 a ε r ζt b =
      (ε ^ 2 * a * (b : ℝ) * (r + ζt)) / ((ε ^ 2 + 1) * (r * (b : ℝ) + ζt)) :=
  rfl

/-- Strict positivity of `ProbabilityTheory.malagaCoeffZ2`. -/
theorem malagaCoeffZ2_pos {a ε r ζt : ℝ} {b : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hb : 1 ≤ b) :
    0 < malagaCoeffZ2 a ε r ζt b := by
  rw [malagaCoeffZ2_def]
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  positivity

/-- Transformed leading coefficient $Z_3(a, \varepsilon, r, \zeta_t, b, s)$ in the $G^{3s,0}_{s,3s}$
representation. -/
def malagaCoeffZ3 (a ε r ζt : ℝ) (b s : ℕ) : ℝ :=
  (s : ℝ) ^ (a - 1) / (2 * Real.pi) ^ (s - 1) * malagaCoeffZ1 a ε r ζt b s

/-- Unfolding lemma for `ProbabilityTheory.malagaCoeffZ3`. -/
theorem malagaCoeffZ3_def (a ε r ζt : ℝ) (b s : ℕ) :
    malagaCoeffZ3 a ε r ζt b s =
      (s : ℝ) ^ (a - 1) / (2 * Real.pi) ^ (s - 1) * malagaCoeffZ1 a ε r ζt b s :=
  rfl

/-- Strict positivity of `ProbabilityTheory.malagaCoeffZ3`. -/
theorem malagaCoeffZ3_pos {a ε r ζt : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hb : 1 ≤ b) (hs : 1 ≤ s) :
    0 < malagaCoeffZ3 a ε r ζt b s := by
  rw [malagaCoeffZ3_def]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hs_pos _) (pow_pos (by positivity) _))
    (malagaCoeffZ1_pos ha hε hr hζ hb hs)

/-- Transformed scale coefficient $Z_4(a, \varepsilon, r, \zeta_t, b, s) = Z_2^s / s^{2s}$. -/
def malagaCoeffZ4 (a ε r ζt : ℝ) (b s : ℕ) : ℝ :=
  (malagaCoeffZ2 a ε r ζt b) ^ s / (s : ℝ) ^ (2 * s)

/-- Unfolding lemma for `ProbabilityTheory.malagaCoeffZ4`. -/
theorem malagaCoeffZ4_def (a ε r ζt : ℝ) (b s : ℕ) :
    malagaCoeffZ4 a ε r ζt b s = (malagaCoeffZ2 a ε r ζt b) ^ s / (s : ℝ) ^ (2 * s) :=
  rfl

/-- Strict positivity of `ProbabilityTheory.malagaCoeffZ4`. -/
theorem malagaCoeffZ4_pos {a ε r ζt : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hb : 1 ≤ b) (hs : 1 ≤ s) :
    0 < malagaCoeffZ4 a ε r ζt b s := by
  rw [malagaCoeffZ4_def]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  exact div_pos (pow_pos (malagaCoeffZ2_pos ha hε hr hζ hb) s) (pow_pos hs_pos _)

/-- Binomial series weight $J_q(a, r, \zeta_t, b)$ of the Málaga irradiance mixture, returning `0`
when $q = 0$. -/
def malagaCoeffJ (a r ζt : ℝ) (b q : ℕ) : ℝ :=
  if q = 0 then 0
  else
    (Nat.choose (b - 1) (q - 1) : ℝ) *
      (r * (b : ℝ) + ζt) ^ (1 - (q : ℝ) / 2) / ((q - 1).factorial : ℝ) *
      (ζt / r) ^ (q - 1) * (a / (b : ℝ)) ^ ((q : ℝ) / 2)

/-- Unfolding lemma for `ProbabilityTheory.malagaCoeffJ`. -/
theorem malagaCoeffJ_def (a r ζt : ℝ) (b q : ℕ) :
    malagaCoeffJ a r ζt b q =
      if q = 0 then 0
      else
        (Nat.choose (b - 1) (q - 1) : ℝ) *
          (r * (b : ℝ) + ζt) ^ (1 - (q : ℝ) / 2) / ((q - 1).factorial : ℝ) *
          (ζt / r) ^ (q - 1) * (a / (b : ℝ)) ^ ((q : ℝ) / 2) :=
  rfl

/-- Rescaled mixture weight $H_q(a, r, \zeta_t, b) = J_q ((r b + \zeta_t) / (a b))^{(a + q)/2}$. -/
def malagaCoeffH (a r ζt : ℝ) (b q : ℕ) : ℝ :=
  malagaCoeffJ a r ζt b q * ((r * (b : ℝ) + ζt) / (a * (b : ℝ))) ^ ((a + (q : ℝ)) / 2)

/-- Unfolding lemma for `ProbabilityTheory.malagaCoeffH`. -/
theorem malagaCoeffH_def (a r ζt : ℝ) (b q : ℕ) :
    malagaCoeffH a r ζt b q =
      malagaCoeffJ a r ζt b q * ((r * (b : ℝ) + ζt) / (a * (b : ℝ))) ^ ((a + (q : ℝ)) / 2) :=
  rfl

/-- Transformed mixture weight $W_q(a, r, \zeta_t, b, s) = s^q H_q$ in the $G^{3s,0}_{s,3s}$
representation. -/
def malagaCoeffW (a r ζt : ℝ) (b q s : ℕ) : ℝ :=
  (s : ℝ) ^ q * malagaCoeffH a r ζt b q

/-- Unfolding lemma for `ProbabilityTheory.malagaCoeffW`. -/
theorem malagaCoeffW_def (a r ζt : ℝ) (b q s : ℕ) :
    malagaCoeffW a r ζt b q s = (s : ℝ) ^ q * malagaCoeffH a r ζt b q :=
  rfl

/-- Upper parameter vector $L_1(\varepsilon, s) \in \mathbb{R}^s$ of $G^{3s,0}_{s,3s}$. -/
def malagaSeqL1 (ε : ℝ) (s : ℕ) (j : Fin s) : ℝ :=
  (ε ^ 2 + (j.1 + 1 : ℝ)) / (s : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.malagaSeqL1`. -/
theorem malagaSeqL1_def (ε : ℝ) (s : ℕ) (j : Fin s) :
    malagaSeqL1 ε s j = (ε ^ 2 + (j.1 + 1 : ℝ)) / (s : ℝ) :=
  rfl

/-- Lower parameter vector $L_2(\varepsilon, a, q, s) \in \mathbb{R}^{3s}$ of $G^{3s,0}_{s,3s}$. -/
def malagaSeqL2 (ε a : ℝ) (q s : ℕ) (k : Fin (3 * s)) : ℝ :=
  if k.1 < s then (ε ^ 2 + (k.1 : ℝ)) / (s : ℝ)
  else if k.1 < 2 * s then (a + ((k.1 - s : ℕ) : ℝ)) / (s : ℝ)
  else ((q : ℝ) + ((k.1 - 2 * s : ℕ) : ℝ)) / (s : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.malagaSeqL2`. -/
theorem malagaSeqL2_def (ε a : ℝ) (q s : ℕ) (k : Fin (3 * s)) :
    malagaSeqL2 ε a q s k =
      if k.1 < s then (ε ^ 2 + (k.1 : ℝ)) / (s : ℝ)
      else if k.1 < 2 * s then (a + ((k.1 - s : ℕ) : ℝ)) / (s : ℝ)
      else ((q : ℝ) + ((k.1 - 2 * s : ℕ) : ℝ)) / (s : ℝ) :=
  rfl

/-! ### 2. PDF, Probability Measure, and Meijer-$G$ CDF -/

/-- Real-valued probability density function of the Málaga ($\mathcal{M}$) SNR distribution on
$(0, \infty)$, extended by `0` for $\gamma \le 0$ or outside the valid parameter domain. -/
def malagaPDFReal (a ε r ζt U : ℝ) (b s : ℕ) (γ : ℝ) : ℝ :=
  if 0 < a ∧ 0 < ε ∧ 0 < r ∧ 0 < ζt ∧ 0 < U ∧ 1 ≤ b ∧ (s = 1 ∨ s = 2) ∧ 0 < γ then
    (1 / γ) * malagaCoeffZ1 a ε r ζt b s *
      ∑ q ∈ Finset.Icc 1 b, malagaCoeffH a r ζt b q *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ)))
  else 0

/-- Unfolding lemma for `ProbabilityTheory.malagaPDFReal`. -/
theorem malagaPDFReal_def (a ε r ζt U : ℝ) (b s : ℕ) (γ : ℝ) :
    malagaPDFReal a ε r ζt U b s γ =
      if 0 < a ∧ 0 < ε ∧ 0 < r ∧ 0 < ζt ∧ 0 < U ∧ 1 ≤ b ∧ (s = 1 ∨ s = 2) ∧ 0 < γ then
        (1 / γ) * malagaCoeffZ1 a ε r ζt b s *
          ∑ q ∈ Finset.Icc 1 b, malagaCoeffH a r ζt b q *
            Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
              (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
                ((1 : ℝ) / (s : ℝ)))
      else 0 :=
  rfl

/-- Vanishing of `ProbabilityTheory.malagaPDFReal` on $\gamma \le 0$. -/
theorem malagaPDFReal_of_nonpos {a ε r ζt U γ : ℝ} {b s : ℕ} (hγ : γ ≤ 0) :
    malagaPDFReal a ε r ζt U b s γ = 0 := by
  rw [malagaPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.2.2.2.2 (not_lt.mpr hγ)]

/-- $\mathbb{R}_{\ge 0\infty}$-valued Lebesgue density of the Málaga ($\mathcal{M}$)
distribution. -/
def malagaPDF (a ε r ζt U : ℝ) (b s : ℕ) (γ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (malagaPDFReal a ε r ζt U b s γ)

/-- Identification of `ProbabilityTheory.malagaPDF` with `ENNReal.ofReal ∘ malagaPDFReal`. -/
@[simp]
theorem malagaPDF_eq_ofReal (a ε r ζt U : ℝ) (b s : ℕ) (γ : ℝ) :
    malagaPDF a ε r ζt U b s γ = ENNReal.ofReal (malagaPDFReal a ε r ζt U b s γ) :=
  rfl

/-- The Málaga ($\mathcal{M}$) probability measure on $\mathbb{R}$. -/
def malagaMeasure (a ε r ζt U : ℝ) (b s : ℕ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity (malagaPDF a ε r ζt U b s)

/-- Unfolding lemma for `ProbabilityTheory.malagaMeasure`. -/
theorem malagaMeasure_def (a ε r ζt U : ℝ) (b s : ℕ) :
    malagaMeasure a ε r ζt U b s = (volume : Measure ℝ).withDensity (malagaPDF a ε r ζt U b s) :=
  rfl

/-- Closed-form Meijer-$G$ cumulative distribution function of the Málaga ($\mathcal{M}$)
distribution on $(0, \infty)$ for $s \in \{1, 2\}$, extended by `0` otherwise. -/
def malagaCDFMeijerG (a ε r ζt U : ℝ) (b s : ℕ) (γ : ℝ) : ℝ :=
  if 0 < a ∧ 0 < ε ∧ 0 < r ∧ 0 < ζt ∧ 0 < U ∧ 1 ≤ b ∧ (s = 1 ∨ s = 2) ∧ 0 < γ then
    malagaCoeffZ3 a ε r ζt b s *
      ∑ q ∈ Finset.Icc 1 b, malagaCoeffW a r ζt b q s *
        Real.meijerG (3 * s) 1
          (Fin.cons (1 : ℝ) (malagaSeqL1 ε s))
          (Fin.snoc (malagaSeqL2 ε a q s) (0 : ℝ))
          (malagaCoeffZ4 a ε r ζt b s * (γ / malagaElectricalSNR a ε r ζt U b s))
  else 0

/-- Unfolding lemma for `ProbabilityTheory.malagaCDFMeijerG`. -/
theorem malagaCDFMeijerG_def (a ε r ζt U : ℝ) (b s : ℕ) (γ : ℝ) :
    malagaCDFMeijerG a ε r ζt U b s γ =
      if 0 < a ∧ 0 < ε ∧ 0 < r ∧ 0 < ζt ∧ 0 < U ∧ 1 ≤ b ∧ (s = 1 ∨ s = 2) ∧ 0 < γ then
        malagaCoeffZ3 a ε r ζt b s *
          ∑ q ∈ Finset.Icc 1 b, malagaCoeffW a r ζt b q s *
            Real.meijerG (3 * s) 1
              (Fin.cons (1 : ℝ) (malagaSeqL1 ε s))
              (Fin.snoc (malagaSeqL2 ε a q s) (0 : ℝ))
              (malagaCoeffZ4 a ε r ζt b s * (γ / malagaElectricalSNR a ε r ζt U b s))
      else 0 :=
  rfl

/-! ### 3. Algebraic Simplification and Detection-Order Reduction (`s ∈ {1, 2}`) -/

/-- Exact cancellation of non-binomial powers in the product $Z_1 H_q$ for $q \ge 1$. -/
theorem malagaCoeffZ1_mul_coeffH {a ε r ζt : ℝ} {b q s : ℕ}
    (ha : 0 < a) (hr : 0 < r) (hζ : 0 < ζt) (hb : 1 ≤ b) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    malagaCoeffZ1 a ε r ζt b s * malagaCoeffH a r ζt b q =
      (ε ^ 2 / ((s : ℝ) * Real.Gamma a)) *
        ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
          (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1))) := by
  by_cases hqb : q ≤ b
  · have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hrb_pos : 0 < r * (b : ℝ) := mul_pos hr hb_pos
    have hrbz_pos : 0 < r * (b : ℝ) + ζt := by positivity
    have hab_pos : 0 < a * (b : ℝ) := mul_pos ha hb_pos
    rw [malagaCoeffZ1_def, malagaCoeffH_def, malagaCoeffJ_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      Real.div_rpow hrb_pos.le hrbz_pos.le, Real.div_rpow ha.le hb_pos.le,
      Real.div_rpow hrbz_pos.le hab_pos.le, Real.mul_rpow ha.le hb_pos.le,
      div_pow, Real.rpow_add hrb_pos (b : ℝ) (a / 2), Real.rpow_add hrbz_pos (b : ℝ) (a / 2),
      Real.rpow_add hr 1 (a / 2), Real.rpow_one, Real.rpow_natCast, Real.rpow_natCast,
      Real.mul_rpow hr.le hb_pos.le]
    have h_rbz : (r * (b : ℝ) + ζt) ^ (1 - (q : ℝ) / 2) *
        (r * (b : ℝ) + ζt) ^ ((a + (q : ℝ)) / 2) =
        (r * (b : ℝ) + ζt) * (r * (b : ℝ) + ζt) ^ (a / 2) := by
      rw [← Real.rpow_add hrbz_pos, show 1 - (q : ℝ) / 2 + (a + (q : ℝ)) / 2 = 1 + a / 2 by ring,
        Real.rpow_add hrbz_pos, Real.rpow_one]
    have h_a : a ^ (a / 2) * a ^ ((q : ℝ) / 2) = a ^ ((a + (q : ℝ)) / 2) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    have h_bq : (b : ℝ) ^ q = (b : ℝ) ^ ((q : ℝ) / 2) * (b : ℝ) ^ ((q : ℝ) / 2) := by
      rw [← Real.rpow_add hb_pos, add_halves, Real.rpow_natCast]
    have h_baq : (b : ℝ) ^ ((a + (q : ℝ)) / 2) = (b : ℝ) ^ (a / 2) * (b : ℝ) ^ ((q : ℝ) / 2) := by
      rw [← Real.rpow_add hb_pos]; congr 1; ring
    have h_rb : (r * (b : ℝ)) ^ b = (r * (b : ℝ)) ^ (b - q) * (r ^ q * (b : ℝ) ^ q) := by
      rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hqb]
    have h_rq : r ^ q = r * r ^ (q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ']
    have h_rbzb : (r * (b : ℝ) + ζt) ^ b = (r * (b : ℝ) + ζt) * (r * (b : ℝ) + ζt) ^ (b - 1) := by
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hb]
      rw [pow_succ']
    have h_sep :
        ε ^ 2 * a ^ (a / 2) / ((s : ℝ) * (r * r ^ (a / 2)) * Real.Gamma a) *
          ((r * (b : ℝ)) ^ b * (r ^ (a / 2) * (b : ℝ) ^ (a / 2)) /
            ((r * (b : ℝ) + ζt) ^ b * (r * (b : ℝ) + ζt) ^ (a / 2))) *
          ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ) + ζt) ^ (1 - (q : ℝ) / 2) /
            ((q - 1).factorial : ℝ) * (ζt ^ (q - 1) / r ^ (q - 1)) *
            (a ^ ((q : ℝ) / 2) / (b : ℝ) ^ ((q : ℝ) / 2)) *
            ((r * (b : ℝ) + ζt) ^ ((a + (q : ℝ)) / 2) /
              (a ^ ((a + (q : ℝ)) / 2) * (b : ℝ) ^ ((a + (q : ℝ)) / 2)))) =
        (ε ^ 2 * (a ^ (a / 2) * a ^ ((q : ℝ) / 2))) /
          ((s : ℝ) * r * r ^ (a / 2) * Real.Gamma a) *
          ((r * (b : ℝ)) ^ b * (r ^ (a / 2) * (b : ℝ) ^ (a / 2)) /
            ((r * (b : ℝ) + ζt) ^ b * (r * (b : ℝ) + ζt) ^ (a / 2))) *
          ((Nat.choose (b - 1) (q - 1) : ℝ) *
            ((r * (b : ℝ) + ζt) ^ (1 - (q : ℝ) / 2) * (r * (b : ℝ) + ζt) ^ ((a + (q : ℝ)) / 2)) *
            ζt ^ (q - 1) /
            (((q - 1).factorial : ℝ) * r ^ (q - 1) * (b : ℝ) ^ ((q : ℝ) / 2) *
              a ^ ((a + (q : ℝ)) / 2) * (b : ℝ) ^ ((a + (q : ℝ)) / 2))) := by
      ring
    rw [h_sep, h_rbz, h_a, h_baq, h_rb, h_bq, h_rq, h_rbzb]
    have hne1 : a ^ ((a + (q : ℝ)) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hne2 : (b : ℝ) ^ (a / 2) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
    have hne3 : (b : ℝ) ^ ((q : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
    have hne4 : r ≠ 0 := hr.ne'
    have hne5 : r ^ (a / 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hne6 : r ^ (q - 1) ≠ 0 := (pow_pos hr _).ne'
    have hne7 : r * (b : ℝ) + ζt ≠ 0 := hrbz_pos.ne'
    have hne8 : (r * (b : ℝ) + ζt) ^ (a / 2) ≠ 0 := (Real.rpow_pos_of_pos hrbz_pos _).ne'
    have hne9 : (r * (b : ℝ) + ζt) ^ (b - 1) ≠ 0 := (pow_pos hrbz_pos _).ne'
    have hne10 : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hne11 : ((q - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne12 : (s : ℝ) ≠ 0 := hs_pos.ne'
    field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9, hne10, hne11, hne12]
  · have hlt : b - 1 < q - 1 := by omega
    rw [malagaCoeffH_def, malagaCoeffJ_def]
    split_ifs <;> simp [Nat.choose_eq_zero_of_lt hlt]

private lemma complex_gamma_prod_dup (w : ℂ) :
    Complex.Gamma w =
      ((2 : ℂ) ^ (w - 1) / (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) *
        Complex.Gamma (w / 2) * Complex.Gamma ((w + 1) / 2) := by
  have hdup := Complex.Gamma_mul_Gamma_add_half (w / 2)
  have h2z : 2 * (w / 2) = w := mul_div_cancel₀ w two_ne_zero
  have hhalf : w / 2 + 1 / 2 = (w + 1) / 2 := by ring
  rw [h2z, hhalf] at hdup
  have hpi_eq : (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (√Real.pi : ℂ) := by
    rw [← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hpi : (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [hpi_eq]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2pow : (2 : ℂ) ^ (1 - w) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hinv : ((2 : ℂ) ^ (1 - w))⁻¹ = (2 : ℂ) ^ (w - 1) := by
    rw [← Complex.cpow_neg]; congr 1; ring
  calc
    Complex.Gamma w
      = ((2 : ℂ) ^ (1 - w) * (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ))⁻¹ *
          (Complex.Gamma (w / 2) * Complex.Gamma ((w + 1) / 2)) := by
          rw [hdup, hpi_eq]; field_simp [h2pow,
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']
    _ = ((2 : ℂ) ^ (w - 1) / (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) *
          Complex.Gamma (w / 2) * Complex.Gamma ((w + 1) / 2) := by
          rw [mul_inv, hinv, div_eq_mul_inv]; ring

private lemma meijerGKernel_one_three_two_mul (ε a : ℝ) (q : ℕ) (v : ℂ) :
    Complex.meijerGKernel 3 0 (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ))
        (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) (2 * v) =
      ((2 : ℂ) ^ ((a + (q : ℝ) - 2 : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) *
        ((16 : ℂ) ^ v * Complex.meijerGKernel 6 0 (fun j ↦ ((malagaSeqL1 ε 2 j : ℝ) : ℂ))
          (fun k ↦ ((malagaSeqL2 ε a q 2 k : ℝ) : ℂ)) v) := by
  rw [Complex.meijerGKernel_def, Complex.meijerGKernel_def, Fin.prod_univ_three,
    Fin.prod_univ_one, Fin.prod_univ_six, Fin.prod_univ_two]
  have hf3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have hf4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have hf5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hf3, hf4, hf5,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Nat.not_lt_zero, ↓reduceIte,
    Complex.ofReal_natCast, malagaSeqL1, malagaSeqL2]
  norm_num only [Nat.reduceLT, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, add_zero, ↓reduceIte]
  have h1 : (((ε ^ 2 : ℝ) : ℂ) + 2 * v) / 2 = (((ε ^ 2 / 2 : ℝ) : ℂ) + v) := by push_cast; ring
  have h2 : (((ε ^ 2 : ℝ) : ℂ) + 2 * v + 1) / 2 = ((((ε ^ 2 + 1) / 2 : ℝ) : ℂ) + v) := by
    push_cast; ring
  have h3 : ((a : ℂ) + 2 * v) / 2 = (((a / 2 : ℝ) : ℂ) + v) := by push_cast; ring
  have h4 : ((a : ℂ) + 2 * v + 1) / 2 = ((((a + 1) / 2 : ℝ) : ℂ) + v) := by push_cast; ring
  have h5 : ((q : ℂ) + 2 * v) / 2 = ((((q : ℝ) / 2 : ℝ) : ℂ) + v) := by push_cast; ring
  have h6 : ((q : ℂ) + 2 * v + 1) / 2 = (((((q : ℝ) + 1) / 2 : ℝ) : ℂ) + v) := by
    push_cast; ring
  have h7 : (((ε ^ 2 + 1 : ℝ) : ℂ) + 2 * v) / 2 = ((((ε ^ 2 + 1) / 2 : ℝ) : ℂ) + v) := by
    push_cast; ring
  have h8 : (((ε ^ 2 + 1 : ℝ) : ℂ) + 2 * v + 1) / 2 = ((((ε ^ 2 + 2) / 2 : ℝ) : ℂ) + v) := by
    push_cast; ring
  rw [complex_gamma_prod_dup (((ε ^ 2 : ℝ) : ℂ) + 2 * v),
    complex_gamma_prod_dup ((a : ℂ) + 2 * v),
    complex_gamma_prod_dup ((q : ℂ) + 2 * v),
    complex_gamma_prod_dup (((ε ^ 2 + 1 : ℝ) : ℂ) + 2 * v),
    h1, h2, h3, h4, h5, h6, h7, h8]
  have hpi_sq : (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]; norm_num
  have h2_16 : (16 : ℂ) ^ v = (2 : ℂ) ^ (4 * v) := by
    rw [show (16 : ℂ) = (((2 : ℝ) ^ (4 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.cpow_mul_ofReal_nonneg (by norm_num)]
    push_cast; rfl
  have h2_comb :
      (2 : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) + 2 * v - 1) *
        ((2 : ℂ) ^ ((a : ℂ) + 2 * v - 1) * (2 : ℂ) ^ ((q : ℂ) + 2 * v - 1)) *
        ((2 : ℂ) ^ (((ε ^ 2 + 1 : ℝ) : ℂ) + 2 * v - 1))⁻¹ =
      (2 : ℂ) ^ ((a + (q : ℝ) - 3 : ℝ) : ℂ) * (16 : ℂ) ^ v := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ (by norm_num),
      ← Complex.cpow_add _ _ (by norm_num), ← Complex.cpow_add _ _ (by norm_num), h2_16,
      ← Complex.cpow_add _ _ (by norm_num)]
    congr 1; push_cast; ring
  have h2_shift : (2 : ℂ) ^ ((a + (q : ℝ) - 2 : ℝ) : ℂ) =
      2 * (2 : ℂ) ^ ((a + (q : ℝ) - 3 : ℝ) : ℂ) := by
    rw [show ((a + (q : ℝ) - 2 : ℝ) : ℂ) = 1 + ((a + (q : ℝ) - 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have hpi_ne : (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cpow Real.pi_pos.le]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2_ne : (2 : ℂ) ^ (((ε ^ 2 + 1 : ℝ) : ℂ) + 2 * v - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsplit :
      (2 : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) + 2 * v - 1) / (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
        Complex.Gamma (((ε ^ 2 / 2 : ℝ) : ℂ) + v) *
        Complex.Gamma ((((ε ^ 2 + 1) / 2 : ℝ) : ℂ) + v) *
        ((2 : ℂ) ^ ((a : ℂ) + 2 * v - 1) / (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
          Complex.Gamma (((a / 2 : ℝ) : ℂ) + v) *
          Complex.Gamma ((((a + 1) / 2 : ℝ) : ℂ) + v)) *
        ((2 : ℂ) ^ ((q : ℂ) + 2 * v - 1) / (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
          Complex.Gamma ((((q : ℝ) / 2 : ℝ) : ℂ) + v) *
          Complex.Gamma (((((q : ℝ) + 1) / 2 : ℝ) : ℂ) + v)) *
        (((2 : ℂ) ^ (((ε ^ 2 + 1 : ℝ) : ℂ) + 2 * v - 1) / (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
          Complex.Gamma ((((ε ^ 2 + 1) / 2 : ℝ) : ℂ) + v) *
          Complex.Gamma ((((ε ^ 2 + 2) / 2 : ℝ) : ℂ) + v))⁻¹) =
      (((2 : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) + 2 * v - 1) *
          ((2 : ℂ) ^ ((a : ℂ) + 2 * v - 1) * (2 : ℂ) ^ ((q : ℂ) + 2 * v - 1)) *
          ((2 : ℂ) ^ (((ε ^ 2 + 1 : ℝ) : ℂ) + 2 * v - 1))⁻¹) /
        ((Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ))) *
        (Complex.Gamma (((ε ^ 2 / 2 : ℝ) : ℂ) + v) *
          Complex.Gamma ((((ε ^ 2 + 1) / 2 : ℝ) : ℂ) + v) *
          Complex.Gamma (((a / 2 : ℝ) : ℂ) + v) *
          Complex.Gamma ((((a + 1) / 2 : ℝ) : ℂ) + v) *
          Complex.Gamma ((((q : ℝ) / 2 : ℝ) : ℂ) + v) *
          Complex.Gamma (((((q : ℝ) + 1) / 2 : ℝ) : ℂ) + v) *
          ((Complex.Gamma ((((ε ^ 2 + 1) / 2 : ℝ) : ℂ) + v))⁻¹ *
            (Complex.Gamma ((((ε ^ 2 + 2) / 2 : ℝ) : ℂ) + v))⁻¹)) := by
    simp only [mul_inv, inv_div]
    field_simp [hpi_ne, h2_ne]
  rw [hsplit, h2_comb, hpi_sq, h2_shift]
  push_cast
  field_simp [hpi0]

/-- Detection-order reduction of
$G^{3,0}_{1,3}(c x^{1/s} \mid \varepsilon^2 + 1; \varepsilon^2, a, q)$ to
$G^{3s,0}_{s,3s}((c / s^2)^s x \mid L_1; L_2)$ for $s \in \{1, 2\}$. -/
theorem meijerG_one_three_rpow_inv_eq {ε a c x : ℝ} {q s : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hq : 1 ≤ q) (hs : s = 1 ∨ s = 2)
    (hc : 0 < c) (hx : 0 < x) :
    Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] (c * x ^ ((1 : ℝ) / (s : ℝ))) =
      (s : ℝ) ^ (a + (q : ℝ) - 1) / (2 * Real.pi) ^ (s - 1) *
        Real.meijerG (3 * s) 0 (malagaSeqL1 ε s) (malagaSeqL2 ε a q s)
          (c ^ s / (s : ℝ) ^ (2 * s) * x) := by
  rcases hs with rfl | rfl
  · have hL1 : malagaSeqL1 ε 1 = ![ε ^ 2 + 1] := by
      ext j; fin_cases j; simp [malagaSeqL1]
    have hL2 : malagaSeqL2 ε a q 1 = ![ε ^ 2, a, (q : ℝ)] := by
      ext k; fin_cases k <;> simp [malagaSeqL2]
    norm_num [hL1, hL2]
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hstrip1 : Hypergeometric.IsFoxHOpenStrip 3 0
        (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ)) (fun _ ↦ 1)
        (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) (fun _ ↦ 1) 0 2 := by
      refine Real.isFoxHOpenStrip_unit_of_meijerG (by norm_num) (by decide) (by decide)
        (by decide) (fun k _ ↦ ?_) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
        (fun k hk ↦ absurd k.2 (by omega)) (fun j _ ↦ ?_)
      · fin_cases k <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
            Function.comp_apply, Fin.succ_zero_eq_one, add_zero]; positivity)
      · fin_cases j
        simp only [Fin.zero_eta, Matrix.cons_val_zero, add_zero]
        positivity
    have hstrip2 : Hypergeometric.IsFoxHOpenStrip 6 0
        (fun j ↦ ((malagaSeqL1 ε 2 j : ℝ) : ℂ)) (fun _ ↦ 1)
        (fun k ↦ ((malagaSeqL2 ε a q 2 k : ℝ) : ℂ)) (fun _ ↦ 1) 0 1 := by
      refine Real.isFoxHOpenStrip_unit_of_meijerG (by norm_num) (by decide) (by decide)
        (by decide) (fun k _ ↦ ?_) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
        (fun k hk ↦ absurd k.2 (by omega)) (fun j _ ↦ ?_)
      · fin_cases k <;>
          (dsimp only [malagaSeqL2]; norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two,
            Fin.val_ofNat, Nat.reduceMod, Nat.reduceLT, Nat.reduceSub, Nat.cast_zero, Nat.cast_one,
            add_zero, ↓reduceIte]; positivity)
      · fin_cases j <;>
          (dsimp only [malagaSeqL1]; norm_num only [Fin.val_zero, Fin.val_one, Nat.cast_zero,
            Nat.cast_one, add_zero]; positivity)
    have hz1 : 0 < c * x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) := by positivity
    have hz2 : 0 < c ^ (2 : ℕ) / ((2 : ℕ) : ℝ) ^ (2 * 2) * x := by positivity
    have heq1 := Real.meijerG_eq_foxHReal_of_isFoxHOpenStrip hz1 hstrip1
      (by norm_num : (1 : ℝ) ∈ Ioo 0 2)
    have heq2 := Real.meijerG_eq_foxHReal_of_isFoxHOpenStrip hz2 hstrip2
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    have hk1 : Hypergeometric.foxHKernel 3 0
        (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ)) (fun _ ↦ 1)
        (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) (fun _ ↦ 1) =
        Complex.meijerGKernel 3 0
          (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ)) (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) :=
      funext fun u ↦ (Complex.meijerGKernel_eq_foxHKernel 3 0 _ _ u).symm
    have hk2 : Hypergeometric.foxHKernel 6 0
        (fun j ↦ ((malagaSeqL1 ε 2 j : ℝ) : ℂ)) (fun _ ↦ 1)
        (fun k ↦ ((malagaSeqL2 ε a q 2 k : ℝ) : ℂ)) (fun _ ↦ 1) =
        Complex.meijerGKernel 6 0
          (fun j ↦ ((malagaSeqL1 ε 2 j : ℝ) : ℂ)) (fun k ↦ ((malagaSeqL2 ε a q 2 k : ℝ) : ℂ)) :=
      funext fun u ↦ (Complex.meijerGKernel_eq_foxHKernel 6 0 _ _ u).symm
    rw [Hypergeometric.foxHReal_eq_mellinInv, hk1] at heq1
    rw [Hypergeometric.foxHReal_eq_mellinInv, hk2] at heq2
    have hscale : ∫ t : ℝ,
        ((c * x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I)) •
          Complex.meijerGKernel 3 0 (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ))
            (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) ((1 : ℂ) + (t : ℂ) * Complex.I) =
        2 * ∫ τ : ℝ,
          ((c * x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) : ℂ) ^
            (-((1 : ℂ) + ((2 * τ : ℝ) : ℂ) * Complex.I)) •
            Complex.meijerGKernel 3 0 (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ))
              (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ))
              ((1 : ℂ) + ((2 * τ : ℝ) : ℂ) * Complex.I) := by
      have hmul := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ))
        (fun t : ℝ ↦ ((c * x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) : ℂ) ^
            (-((1 : ℂ) + (t : ℂ) * Complex.I)) •
          Complex.meijerGKernel 3 0 (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ))
            (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) ((1 : ℂ) + (t : ℂ) * Complex.I))
        (2 : ℝ) (hR := by norm_num)
      rw [Module.finrank_self, pow_one, Complex.real_smul] at hmul
      simp only [Complex.ofReal_inv, Complex.ofReal_ofNat] at hmul
      simp_rw [smul_eq_mul] at hmul ⊢
      rw [hmul]
      ring
    have hpoint : ∀ τ : ℝ,
        ((c * x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) : ℂ) ^
            (-((1 : ℂ) + ((2 * τ : ℝ) : ℂ) * Complex.I)) •
          Complex.meijerGKernel 3 0 (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ))
            (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ))
            ((1 : ℂ) + ((2 * τ : ℝ) : ℂ) * Complex.I) =
        ((2 : ℂ) ^ ((a + (q : ℝ) - 2 : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) *
          (((c ^ (2 : ℕ) / ((2 : ℕ) : ℝ) ^ (2 * 2) * x : ℝ) : ℂ) ^
              (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) •
            Complex.meijerGKernel 6 0 (fun j ↦ ((malagaSeqL1 ε 2 j : ℝ) : ℂ))
              (fun k ↦ ((malagaSeqL2 ε a q 2 k : ℝ) : ℂ))
              (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) := by
      intro τ
      set v : ℂ := ((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I
      have h2v : (1 : ℂ) + ((2 * τ : ℝ) : ℂ) * Complex.I = 2 * v := by dsimp [v]; push_cast; ring
      rw [h2v, meijerGKernel_one_three_two_mul ε a q v, smul_eq_mul, smul_eq_mul]
      have harg : (c * x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) ^ (2 : ℝ) = c ^ 2 * x := by
        rw [Real.mul_rpow hc.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]; norm_num
      have hbase1 : ((c * x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) : ℂ) ^ (-(2 * v)) =
          ((c ^ 2 * x : ℝ) : ℂ) ^ (-v) := by
        rw [show -(2 * v) = ((2 : ℝ) : ℂ) * (-v) by push_cast; ring,
          Complex.cpow_mul_ofReal_nonneg hz1.le, harg]
      have hbase2 : ((c ^ (2 : ℕ) / ((2 : ℕ) : ℝ) ^ (2 * 2) * x : ℝ) : ℂ) ^ (-v) =
          ((c ^ 2 * x : ℝ) : ℂ) ^ (-v) * (16 : ℂ) ^ v := by
        have h16_eq : (c ^ (2 : ℕ) / ((2 : ℕ) : ℝ) ^ (2 * 2) * x) = (c ^ 2 * x) * (16 : ℝ)⁻¹ := by
          norm_num; ring
        have harg16 : ((16 : ℝ) : ℂ).arg ≠ Real.pi := by
          rw [Complex.arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_ne_zero.symm
        rw [h16_eq, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (by positivity) (by norm_num),
          Complex.ofReal_inv, Complex.inv_cpow _ _ harg16]
        conv_lhs => rhs; rw [Complex.cpow_neg, inv_inv]
        norm_num
      rw [hbase1, hbase2]
      ring
    have hc_eq : (Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (c * x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) : ℂ) =
        ((((2 : ℕ) : ℝ) ^ (a + (q : ℝ) - 1) / (2 * Real.pi) ^ (2 - 1) *
          Real.meijerG (3 * 2) 0 (malagaSeqL1 ε 2) (malagaSeqL2 ε a q 2)
            (c ^ (2 : ℕ) / ((2 : ℕ) : ℝ) ^ (2 * 2) * x) : ℝ) : ℂ) := by
      rw [heq1, mellinInv, Complex.ofReal_one, hscale]
      simp_rw [hpoint]
      have heq2' : (Real.meijerG (3 * 2) 0 (malagaSeqL1 ε 2) (malagaSeqL2 ε a q 2)
            (c ^ (2 : ℕ) / ((2 : ℕ) : ℝ) ^ (2 * 2) * x) : ℂ) =
          mellinInv (1 / 2)
            (Complex.meijerGKernel 6 0 (fun j ↦ ((malagaSeqL1 ε 2 j : ℝ) : ℂ))
              (fun k ↦ ((malagaSeqL2 ε a q 2 k : ℝ) : ℂ)))
            (c ^ (2 : ℕ) / ((2 : ℕ) : ℝ) ^ (2 * 2) * x) := heq2
      rw [integral_const_mul, Complex.real_smul]
      conv_rhs =>
        rw [Complex.ofReal_mul, heq2', mellinInv, Complex.real_smul, Complex.ofReal_div,
          Complex.ofReal_cpow (by norm_num), Complex.ofReal_pow]
      set I : ℂ := ∫ τ : ℝ,
        ((c ^ (2 : ℕ) / ((2 : ℕ) : ℝ) ^ (2 * 2) * x : ℝ) : ℂ) ^
          (-(((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) •
        Complex.meijerGKernel 6 0 (fun j ↦ ((malagaSeqL1 ε 2 j : ℝ) : ℂ))
          (fun k ↦ ((malagaSeqL2 ε a q 2 k : ℝ) : ℂ))
          (((1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I)
      norm_num
      have h2pow : (2 : ℂ) ^ ((a : ℂ) + (q : ℂ) - 1) =
          (2 : ℂ) * (2 : ℂ) ^ ((a : ℂ) + (q : ℂ) - 2) := by
        have : (a : ℂ) + (q : ℂ) - 1 = 1 + ((a : ℂ) + (q : ℂ) - 2) := by ring
        rw [this, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
      rw [h2pow]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]
    exact Complex.ofReal_injective hc_eq

/-- Transformed $G^{3s,0}_{s,3s}$ representation of `ProbabilityTheory.malagaPDFReal` for
$s \in \{1, 2\}$. -/
theorem malagaPDFReal_eq_meijerG_s {a ε r ζt U γ : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hU : 0 < U)
    (hb : 1 ≤ b) (hs : s = 1 ∨ s = 2) (hγ : 0 < γ) :
    malagaPDFReal a ε r ζt U b s γ =
      (1 / γ) * malagaCoeffZ3 a ε r ζt b s *
        ∑ q ∈ Finset.Icc 1 b, malagaCoeffW a r ζt b q s *
          Real.meijerG (3 * s) 0 (malagaSeqL1 ε s) (malagaSeqL2 ε a q s)
            (malagaCoeffZ4 a ε r ζt b s * (γ / malagaElectricalSNR a ε r ζt U b s)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by rcases hs with rfl | rfl <;> omega)
  have hZ2 : 0 < malagaCoeffZ2 a ε r ζt b := malagaCoeffZ2_pos ha hε hr hζ hb
  have hSNR : 0 < malagaElectricalSNR a ε r ζt U b s :=
    malagaElectricalSNR_pos ha hε hr hζ hU hb hs
  rw [malagaPDFReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hε, hr, hζ, hU, hb, hs, hγ⟩ h),
    malagaCoeffZ3_def]
  have hsum : ∑ q ∈ Finset.Icc 1 b, malagaCoeffH a r ζt b q *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ))) =
      ((s : ℝ) ^ (a - 1) / (2 * Real.pi) ^ (s - 1)) *
        ∑ q ∈ Finset.Icc 1 b, malagaCoeffW a r ζt b q s *
          Real.meijerG (3 * s) 0 (malagaSeqL1 ε s) (malagaSeqL2 ε a q s)
            (malagaCoeffZ4 a ε r ζt b s * (γ / malagaElectricalSNR a ε r ζt U b s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [meijerG_one_three_rpow_inv_eq hε ha (Finset.mem_Icc.mp hq).1 hs hZ2 (div_pos hγ hSNR),
      malagaCoeffW_def, malagaCoeffZ4_def]
    have hpow : (s : ℝ) ^ (a + (q : ℝ) - 1) = (s : ℝ) ^ (a - 1) * (s : ℝ) ^ q := by
      rw [← Real.rpow_natCast (s : ℝ) q, ← Real.rpow_add hs_pos]; congr 1; ring
    rw [hpow]; ring
  rw [hsum]; ring

/-! ### 4. Mellin Convolution Representation, Positivity, and Normalization -/

private def malagaKernelConv (ε a : ℝ) (q : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in Ioo (0 : ℝ) 1, ∫ t₂ in Ioi (0 : ℝ),
    t₁ ^ (ε ^ 2 - 1) * t₂ ^ (a - 1) * Real.exp (-t₂) *
      (y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-y / (t₁ * t₂))

private lemma rpow_nat_mul_exp_neg_le {w : ℝ} (hw : 0 ≤ w) (q : ℕ) :
    w ^ (q : ℝ) * Real.exp (-w) ≤ (q.factorial : ℝ) := by
  rw [Real.rpow_natCast]
  have hle : w ^ q / (q.factorial : ℝ) ≤ Real.exp w :=
    (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hw i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self q))).trans
      (Real.sum_le_exp_of_nonneg hw (q + 1))
  have hfac : (0 : ℝ) < q.factorial := Nat.cast_pos.mpr (Nat.factorial_pos q)
  rw [div_le_iff₀ hfac] at hle
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos w)]
  linarith

private lemma integrableOn_malagaKernelConv_inner {ε a y t₁ : ℝ} {q : ℕ}
    (ha : 0 < a) (hy : 0 < y) (ht₁ : 0 < t₁) :
    IntegrableOn (fun t₂ : ℝ ↦ t₁ ^ (ε ^ 2 - 1) * t₂ ^ (a - 1) * Real.exp (-t₂) *
      (y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-y / (t₁ * t₂))) (Ioi 0) := by
  refine ((Real.GammaIntegral_convergent ha).const_mul
    (t₁ ^ (ε ^ 2 - 1) * (q.factorial : ℝ))).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t₂ ht₂
  have ht₂_pos : 0 < t₂ := ht₂
  rw [Real.norm_of_nonneg (by positivity)]
  have hbd := rpow_nat_mul_exp_neg_le (by positivity : 0 ≤ y / (t₁ * t₂)) q
  rw [show -y / (t₁ * t₂) = -(y / (t₁ * t₂)) by ring]
  calc
    t₁ ^ (ε ^ 2 - 1) * t₂ ^ (a - 1) * Real.exp (-t₂) *
        (y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-(y / (t₁ * t₂)))
      = (t₁ ^ (ε ^ 2 - 1) * (Real.exp (-t₂) * t₂ ^ (a - 1))) *
          ((y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-(y / (t₁ * t₂)))) := by ring
    _ ≤ (t₁ ^ (ε ^ 2 - 1) * (Real.exp (-t₂) * t₂ ^ (a - 1))) * (q.factorial : ℝ) := by
          gcongr
    _ = (t₁ ^ (ε ^ 2 - 1) * (q.factorial : ℝ)) * (Real.exp (-t₂) * t₂ ^ (a - 1)) := by
          ring

private lemma integrableOn_rpow_Ioo_zero_one {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Ioo 0 1) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

private lemma integrableOn_malagaKernelConv_outer {ε a y : ℝ} {q : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hy : 0 < y) :
    IntegrableOn (fun t₁ : ℝ ↦ ∫ t₂ in Ioi (0 : ℝ),
      t₁ ^ (ε ^ 2 - 1) * t₂ ^ (a - 1) * Real.exp (-t₂) *
        (y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-y / (t₁ * t₂))) (Ioo 0 1) := by
  have hmeas_prod : Measurable fun p : ℝ × ℝ ↦
      p.1 ^ (ε ^ 2 - 1) * p.2 ^ (a - 1) * Real.exp (-p.2) *
        (y / (p.1 * p.2)) ^ (q : ℝ) * Real.exp (-y / (p.1 * p.2)) := by fun_prop
  refine ((integrableOn_rpow_Ioo_zero_one (sq_pos_of_pos hε)).const_mul
    ((q.factorial : ℝ) * Real.Gamma a)).mono'
    hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t₁ ht₁
  have ht₁_pos : 0 < t₁ := ht₁.1
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun t₂ ht₂ ↦ by
    have : 0 < t₂ := ht₂; positivity)]
  have hle_int : ∫ t₂ in Ioi (0 : ℝ),
        t₁ ^ (ε ^ 2 - 1) * t₂ ^ (a - 1) * Real.exp (-t₂) *
          (y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-y / (t₁ * t₂)) ≤
      ∫ t₂ in Ioi (0 : ℝ),
        (t₁ ^ (ε ^ 2 - 1) * (q.factorial : ℝ)) * (Real.exp (-t₂) * t₂ ^ (a - 1)) := by
    refine setIntegral_mono_on (integrableOn_malagaKernelConv_inner ha hy ht₁_pos)
      ((Real.GammaIntegral_convergent ha).const_mul _) measurableSet_Ioi fun t₂ ht₂ ↦ ?_
    have : 0 < t₂ := ht₂
    have hbd := rpow_nat_mul_exp_neg_le (by positivity : 0 ≤ y / (t₁ * t₂)) q
    rw [show -y / (t₁ * t₂) = -(y / (t₁ * t₂)) by ring]
    calc
      t₁ ^ (ε ^ 2 - 1) * t₂ ^ (a - 1) * Real.exp (-t₂) *
          (y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-(y / (t₁ * t₂)))
        = (t₁ ^ (ε ^ 2 - 1) * (Real.exp (-t₂) * t₂ ^ (a - 1))) *
            ((y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-(y / (t₁ * t₂)))) := by ring
      _ ≤ (t₁ ^ (ε ^ 2 - 1) * (Real.exp (-t₂) * t₂ ^ (a - 1))) * (q.factorial : ℝ) := by
            gcongr
      _ = (t₁ ^ (ε ^ 2 - 1) * (q.factorial : ℝ)) * (Real.exp (-t₂) * t₂ ^ (a - 1)) := by
            ring
  rw [integral_const_mul, ← Real.Gamma_eq_integral ha] at hle_int
  linarith

private lemma malagaKernelConv_pos {ε a y : ℝ} {q : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hy : 0 < y) :
    0 < malagaKernelConv ε a q y := by
  have hinner_pos : ∀ t₁ ∈ Ioo (0 : ℝ) 1, 0 < ∫ t₂ in Ioi (0 : ℝ),
      t₁ ^ (ε ^ 2 - 1) * t₂ ^ (a - 1) * Real.exp (-t₂) *
        (y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-y / (t₁ * t₂)) := by
    intro t₁ ht₁
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (integrableOn_malagaKernelConv_inner ha hy ht₁.1)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t₂ ht₂ using by
        have := ht₁.1; have : 0 < t₂ := ht₂; positivity
    · rw [show Function.support (fun t₂ : ℝ ↦ t₁ ^ (ε ^ 2 - 1) * t₂ ^ (a - 1) * Real.exp (-t₂) *
            (y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-y / (t₁ * t₂))) ∩ Ioi 0 = Ioi 0 from
            Set.ext fun t₂ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨by
              have h1 : 0 < t₁ ^ (ε ^ 2 - 1) := Real.rpow_pos_of_pos ht₁.1 _
              have h2 : 0 < t₂ ^ (a - 1) := Real.rpow_pos_of_pos h _
              have h3 : 0 < (y / (t₁ * t₂)) ^ (q : ℝ) :=
                Real.rpow_pos_of_pos (div_pos hy (mul_pos ht₁.1 h)) _
              exact (mul_pos (mul_pos (mul_pos (mul_pos h1 h2) (Real.exp_pos _)) h3)
                (Real.exp_pos _)).ne', h⟩⟩, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_malagaKernelConv_outer hε ha hy)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t₁ ht₁ using (hinner_pos t₁ ht₁).le
  · rw [show Function.support (fun t₁ : ℝ ↦ ∫ t₂ in Ioi (0 : ℝ),
            t₁ ^ (ε ^ 2 - 1) * t₂ ^ (a - 1) * Real.exp (-t₂) *
              (y / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-y / (t₁ * t₂))) ∩ Ioo 0 1 =
          Ioo 0 1 from
          Set.ext fun t₁ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hinner_pos t₁ h).ne', h⟩⟩, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)

private lemma continuousAt_malagaKernelConv {ε a y : ℝ} {q : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hy : 0 < y) :
    ContinuousAt (malagaKernelConv ε a q) y := by
  let μ : Measure (ℝ × ℝ) :=
    ((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioi 0))
  let F : ℝ → ℝ × ℝ → ℝ := fun z p ↦
    p.1 ^ (ε ^ 2 - 1) * p.2 ^ (a - 1) * Real.exp (-p.2) *
      (z / (p.1 * p.2)) ^ (q : ℝ) * Real.exp (-z / (p.1 * p.2))
  let B : ℝ × ℝ → ℝ := fun p ↦
    (p.1 ^ (ε ^ 2 - 1) * (q.factorial : ℝ)) * (Real.exp (-p.2) * p.2 ^ (a - 1))
  have hB_int : Integrable B μ :=
    ((integrableOn_rpow_Ioo_zero_one (sq_pos_of_pos hε)).mul_prod
      ((Real.GammaIntegral_convergent ha).const_mul (q.factorial : ℝ))).congr
      (Eventually.of_forall fun p ↦ by dsimp [B]; ring)
  have hF_bd_of_pos : ∀ {z : ℝ}, 0 < z → ∀ᵐ p ∂μ, ‖F z p‖ ≤ B p := by
    intro z hz
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp1 hp2
    have ht₁_pos : 0 < p.1 := hp1.1
    have ht₂_pos : 0 < p.2 := hp2
    rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
    have hbd := rpow_nat_mul_exp_neg_le (by positivity : 0 ≤ z / (p.1 * p.2)) q
    dsimp [F, B]
    rw [show -z / (p.1 * p.2) = -(z / (p.1 * p.2)) by ring]
    calc
      p.1 ^ (ε ^ 2 - 1) * p.2 ^ (a - 1) * Real.exp (-p.2) *
          (z / (p.1 * p.2)) ^ (q : ℝ) * Real.exp (-(z / (p.1 * p.2)))
        = (p.1 ^ (ε ^ 2 - 1) * (Real.exp (-p.2) * p.2 ^ (a - 1))) *
            ((z / (p.1 * p.2)) ^ (q : ℝ) * Real.exp (-(z / (p.1 * p.2)))) := by ring
      _ ≤ (p.1 ^ (ε ^ 2 - 1) * (Real.exp (-p.2) * p.2 ^ (a - 1))) * (q.factorial : ℝ) := by
            gcongr
      _ = (p.1 ^ (ε ^ 2 - 1) * (q.factorial : ℝ)) * (Real.exp (-p.2) * p.2 ^ (a - 1)) := by
            ring
  have hF_lim : ∀ᵐ p ∂μ, ContinuousAt (fun z ↦ F z p) y := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp1 hp2
    have ht₁_pos : 0 < p.1 := hp1.1
    have ht₂_pos : 0 < p.2 := hp2
    have hF_rew : (fun z ↦ F z p) = fun z ↦
        p.1 ^ (ε ^ 2 - 1) * p.2 ^ (a - 1) * Real.exp (-p.2) *
          (z / (p.1 * p.2)) ^ q * Real.exp (-z / (p.1 * p.2)) := by
      ext z; dsimp [F]; rw [Real.rpow_natCast]
    rw [hF_rew]; fun_prop
  have hcont_prod := MeasureTheory.continuousAt_of_dominated
    (Eventually.of_forall fun z ↦ (by fun_prop : Measurable (F z)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun _ hz ↦ hF_bd_of_pos hz) hB_int hF_lim
  refine hcont_prod.congr (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) fun z hz ↦ ?_)
  rw [malagaKernelConv, MeasureTheory.integral_prod (F z)
    (hB_int.mono' (by fun_prop : Measurable (F z)).aestronglyMeasurable (hF_bd_of_pos hz))]

private lemma mellin_rpow_exp_neg_div {c : ℝ} {q : ℕ} {u : ℂ}
    (hc : 0 < c) (hu : 0 < (q : ℝ) + u.re) :
    HasMellin (fun x : ℝ ↦ (((x / c) ^ (q : ℝ) * Real.exp (-x / c) : ℝ) : ℂ)) u
      ((c : ℂ) ^ u * Complex.Gamma ((q : ℂ) + u)) := by
  have hbij : BijOn (fun v : ℝ ↦ c * v) (Ioi 0) (Ioi 0) :=
    ⟨fun v hv ↦ mul_pos hc hv, fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h,
      fun x hx ↦ ⟨x / c, div_pos hx hc, mul_div_cancel₀ x hc.ne'⟩⟩
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ c * t) c (Ioi 0) v :=
    fun v _ ↦ ((hasDerivAt_id v).const_mul c |>.congr_deriv (mul_one c)).hasDerivWithinAt
  have hgam_re : 0 < ((q : ℂ) + u).re := by simpa using hu
  have hgam_int : IntegrableOn (fun v : ℝ ↦ ((Real.exp (-v) : ℝ) : ℂ) *
      (v : ℂ) ^ ((q : ℂ) + u - 1)) (Ioi 0) := by
    refine (Real.GammaIntegral_convergent hgam_re).mono' (by
      have hm1 : Measurable fun v : ℝ ↦ Real.exp (-v) := by fun_prop
      have hm2 : Measurable fun v : ℝ ↦ (v : ℂ) ^ ((q : ℂ) + u - 1) := by
        simp_rw [Complex.cpow_def]
        exact Measurable.ite (Complex.continuous_ofReal.measurable (measurableSet_singleton 0))
          measurable_const
          (Complex.continuous_exp.measurable.comp
            ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul
              measurable_const))
      exact (Complex.continuous_ofReal.measurable.comp hm1 |>.mul hm2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hv]
    simp
  have hcongr : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) •
        (((x / c) ^ (q : ℝ) * Real.exp (-x / c) : ℝ) : ℂ))
      (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) *
        (((x / c) ^ (q : ℝ) * Real.exp (-x / c) : ℝ) : ℂ)) (Ioi 0) :=
    fun _ _ ↦ smul_eq_mul _ _
  have hpt : EqOn (fun v : ℝ ↦ |c| • (((c * v : ℝ) : ℂ) ^ (u - 1) *
        ((((c * v) / c) ^ (q : ℝ) * Real.exp (-(c * v) / c) : ℝ) : ℂ)))
      (fun v : ℝ ↦ ((c : ℂ) ^ u) * (((Real.exp (-v) : ℝ) : ℂ) *
        (v : ℂ) ^ ((q : ℂ) + u - 1))) (Ioi 0) := by
    intro v hv
    have hv0 : 0 < v := hv
    dsimp only
    rw [Complex.real_smul, abs_of_pos hc, mul_div_cancel_left₀ v hc.ne',
      show -(c * v) / c = -v by field_simp [hc.ne'],
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hv0.le,
      Complex.ofReal_mul, Complex.ofReal_cpow hv0.le, Complex.ofReal_natCast]
    have hcu : ((c : ℂ) * (c : ℂ) ^ (u - 1)) = (c : ℂ) ^ u := by
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      calc
        (c : ℂ) * (c : ℂ) ^ (u - 1) = (c : ℂ) ^ (1 : ℂ) * (c : ℂ) ^ (u - 1) := by
          rw [Complex.cpow_one]
        _ = (c : ℂ) ^ ((1 : ℂ) + (u - 1)) := (Complex.cpow_add _ _ hc0).symm
        _ = (c : ℂ) ^ u := by congr 1; ring
    have hvu : (v : ℂ) ^ (u - 1) * (v : ℂ) ^ (q : ℂ) = (v : ℂ) ^ ((q : ℂ) + u - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv0.ne')]; congr 1; ring
    calc
      (c : ℂ) * ((c : ℂ) ^ (u - 1) * (v : ℂ) ^ (u - 1) *
          ((v : ℂ) ^ (q : ℂ) * ((Real.exp (-v) : ℝ) : ℂ)))
        = ((c : ℂ) * (c : ℂ) ^ (u - 1)) *
            (((Real.exp (-v) : ℝ) : ℂ) * ((v : ℂ) ^ (u - 1) * (v : ℂ) ^ (q : ℂ))) := by ring
      _ = (c : ℂ) ^ u * (((Real.exp (-v) : ℝ) : ℂ) * (v : ℂ) ^ ((q : ℂ) + u - 1)) := by
            rw [hcu, hvu]
  have hmap_int : IntegrableOn (fun v : ℝ ↦ |c| • (((c * v : ℝ) : ℂ) ^ (u - 1) *
        ((((c * v) / c) ^ (q : ℝ) * Real.exp (-(c * v) / c) : ℝ) : ℂ))) (Ioi 0) :=
    IntegrableOn.congr_fun (hgam_int.const_mul ((c : ℂ) ^ u)) hpt.symm measurableSet_Ioi
  have hpull_img := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv
    hbij.injOn (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) *
      (((x / c) ^ (q : ℝ) * Real.exp (-x / c) : ℝ) : ℂ))).mpr hmap_int
  rw [hbij.image_eq] at hpull_img
  have hpull := IntegrableOn.congr_fun hpull_img hcongr.symm measurableSet_Ioi
  have hval := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hbij.injOn
    (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) *
      (((x / c) ^ (q : ℝ) * Real.exp (-x / c) : ℝ) : ℂ))
  rw [hbij.image_eq] at hval
  refine ⟨hpull, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr, hval,
    setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    Complex.Gamma_eq_integral hgam_re]
  rfl

private lemma integral_rpow_mul_div_exp_neg {c σ : ℝ} {q : ℕ}
    (hc : 0 < c) (hσ : 0 < (q : ℝ) + σ) :
    ∫ x in Ioi (0 : ℝ), x ^ (σ - 1) * ((x / c) ^ (q : ℝ) * Real.exp (-x / c)) =
      c ^ σ * Real.Gamma ((q : ℝ) + σ) := by
  have hm_all := mellin_rpow_exp_neg_div hc (u := (σ : ℂ)) (by simpa using hσ)
  have hre := congrArg Complex.re hm_all.2
  rw [mellin] at hre
  rw [← RCLike.re_to_complex, ← integral_re hm_all.1] at hre
  have hl : (∫ x in Ioi (0 : ℝ), RCLike.re ((x : ℂ) ^ ((σ : ℂ) - 1) •
        (((x / c) ^ (q : ℝ) * Real.exp (-x / c) : ℝ) : ℂ))) =
      ∫ x in Ioi (0 : ℝ), x ^ (σ - 1) * ((x / c) ^ (q : ℝ) * Real.exp (-x / c)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    rw [RCLike.re_to_complex, smul_eq_mul,
      show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hr : (((c : ℂ) ^ (σ : ℂ) * Complex.Gamma ((q : ℂ) + (σ : ℂ)))).re =
      c ^ σ * Real.Gamma ((q : ℝ) + σ) := by
    rw [← Complex.ofReal_cpow hc.le, show ((q : ℂ) + (σ : ℂ)) = (((q : ℝ) + σ : ℝ) : ℂ) by
      push_cast; rfl, Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith

private lemma meijerG_one_three_eq_malagaKernelConv {ε a y : ℝ} {q : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hq : 1 ≤ q) (hy : 0 < y) :
    Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] y = malagaKernelConv ε a q y := by
  have _ : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsep : Real.MeijerGSeparated 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] :=
    Real.meijerGSeparated_iff.mpr
      ⟨le_rfl, Nat.zero_le _, fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  set σ : ℝ := Real.meijerGAbscissa 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
  have hvalid := Real.meijerGValidAbscissa_iff.mp (Real.meijerGValidAbscissa_meijerGAbscissa hsep)
  have hσ_ε : 0 < ε ^ 2 + σ := by
    have := hvalid.2.2.1 0 (by decide); simp at this; linarith
  have hσ_a : 0 < a + σ := by
    have := hvalid.2.2.1 1 (by decide); simp at this; linarith
  have hσ_q : 0 < (q : ℝ) + σ := by
    have := hvalid.2.2.1 2 (by decide); simp at this; linarith
  set δ : ℝ := min (min (ε ^ 2 + σ) (a + σ)) ((q : ℝ) + σ)
  have hδ : 0 < δ := lt_min (lt_min hσ_ε hσ_a) hσ_q
  have hstrip : Hypergeometric.IsFoxHOpenStrip 3 0
      (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ)) (fun _ ↦ 1)
      (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) (fun _ ↦ 1) (σ - δ / 2) (σ + 1) := by
    refine Real.isFoxHOpenStrip_unit_of_meijerG (by linarith) (by decide) (by decide) (by decide)
      (fun k _ ↦ ?_) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
      (fun k hk ↦ absurd k.2 (by omega)) (fun j _ ↦ ?_)
    · fin_cases k
      · have : δ ≤ ε ^ 2 + σ := (min_le_left _ _).trans (min_le_left _ _)
        change 0 ≤ ε ^ 2 + (σ - δ / 2); linarith
      · have : δ ≤ a + σ := (min_le_left _ _).trans (min_le_right _ _)
        change 0 ≤ a + (σ - δ / 2); linarith
      · have : δ ≤ (q : ℝ) + σ := min_le_right _ _
        change 0 ≤ (q : ℝ) + (σ - δ / 2); linarith
    · fin_cases j
      have : δ ≤ ε ^ 2 + σ := (min_le_left _ _).trans (min_le_left _ _)
      change 0 ≤ (ε ^ 2 + 1) + (σ - δ / 2); linarith
  have hvert : Complex.VerticalIntegrable
      (Complex.meijerGKernel 3 0 (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ))
        (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ))) σ := by
    obtain ⟨_, hm, hn, hA, hB, hconv, _, _, _, _⟩ :=
      (Hypergeometric.isFoxHOpenStrip_iff 3 0
        (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ)) (fun _ ↦ 1)
        (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) (fun _ ↦ 1) (σ - δ / 2) (σ + 1)).mp hstrip
    have hfs : Hypergeometric.IsFoxHStrip 3 0
        (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ)) (fun _ ↦ 1)
        (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) (fun _ ↦ 1) σ :=
      Hypergeometric.isFoxHStrip_of_foxHConvergenceCoeff_pos 3 0 _ _ _ _ σ hm hn hA hB hconv
        (fun k _ ↦ by
          fin_cases k
          · change 0 < ((ε ^ 2 : ℝ) : ℂ).re + 1 * σ
            rw [Complex.ofReal_re, one_mul]; exact hσ_ε
          · change 0 < (a : ℂ).re + 1 * σ
            rw [Complex.ofReal_re, one_mul]; exact hσ_a
          · change 0 < ((q : ℝ) : ℂ).re + 1 * σ
            rw [Complex.ofReal_re, one_mul]; exact hσ_q)
        (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
        (fun k _ _ _ ↦ absurd k.2 (by omega))
        (fun j _ k ↦ by
          fin_cases j
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          change ((ε ^ 2 + 1 : ℝ) : ℂ).re + 1 * σ ≠ -(k : ℝ)
          rw [Complex.ofReal_re, one_mul]; linarith)
    have hk : Hypergeometric.foxHKernel 3 0
        (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ)) (fun _ ↦ 1)
        (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) (fun _ ↦ 1) =
        Complex.meijerGKernel 3 0
          (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ)) (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) :=
      funext fun u ↦ (Complex.meijerGKernel_eq_foxHKernel 3 0 _ _ u).symm
    rw [← hk]
    exact hfs.2.2.2.2.2.2
  have hmellin_any : ∀ t : ℝ, HasMellin (fun x : ℝ ↦ (malagaKernelConv ε a q x : ℂ))
      ((σ : ℂ) + (t : ℂ) * Complex.I)
      (Complex.meijerGKernel 3 0 (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ))
        (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro t
    set u : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hu_re : u.re = σ := by simp [u]
    let μ₁₂ : Measure (ℝ × ℝ) :=
      ((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioi 0))
    let μx : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
    let Φ : (ℝ × ℝ) × ℝ → ℂ := fun q' ↦
      ((q'.1.1 ^ (ε ^ 2 - 1) * q'.1.2 ^ (a - 1) * Real.exp (-q'.1.2) : ℝ) : ℂ) *
        ((q'.2 : ℂ) ^ (u - 1) *
          (((q'.2 / (q'.1.1 * q'.1.2)) ^ (q : ℝ) *
            Real.exp (-q'.2 / (q'.1.1 * q'.1.2)) : ℝ) : ℂ))
    have hΦ_int : Integrable Φ (μ₁₂.prod μx) := by
      have hmeas : Measurable Φ := by
        dsimp [Φ]
        refine Measurable.mul (Complex.continuous_ofReal.measurable.comp (by fun_prop)) ?_
        refine Measurable.mul ?_ (Complex.continuous_ofReal.measurable.comp (by fun_prop))
        simp_rw [Complex.cpow_def]
        exact Measurable.ite ((Complex.continuous_ofReal.measurable.comp measurable_snd)
          (measurableSet_singleton 0)) measurable_const
          (Complex.continuous_exp.measurable.comp
            ((Complex.measurable_log.comp
              (Complex.continuous_ofReal.measurable.comp measurable_snd)).mul measurable_const))
      rw [MeasureTheory.integrable_prod_iff hmeas.aestronglyMeasurable]
      have hdom_p : Integrable (fun p : ℝ × ℝ ↦
          (p.1 ^ (ε ^ 2 + σ - 1) * (Real.exp (-p.2) * p.2 ^ (a + σ - 1))) *
            Real.Gamma ((q : ℝ) + σ)) μ₁₂ :=
        ((integrableOn_rpow_Ioo_zero_one hσ_ε).mul_prod
          ((Real.GammaIntegral_convergent hσ_a).const_mul (Real.Gamma ((q : ℝ) + σ)))).congr
          (Eventually.of_forall fun p ↦ by ring)
      refine ⟨?_, ?_⟩
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with
          p hp1 hp2
        have hm1 := (mellin_rpow_exp_neg_div (c := p.1 * p.2) (q := q) (u := u)
          (mul_pos hp1.1 hp2) (by simpa [hu_re] using hσ_q)).1.const_mul
          ((p.1 ^ (ε ^ 2 - 1) * p.2 ^ (a - 1) * Real.exp (-p.2) : ℝ) : ℂ)
        refine hm1.congr (Eventually.of_forall fun x ↦ ?_)
        dsimp [Φ]
      · refine hdom_p.congr ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with
          p hp1 hp2
        have ht₁_pos : 0 < p.1 := hp1.1
        have ht₂_pos : 0 < p.2 := hp2
        have hpref_nonneg : 0 ≤ p.1 ^ (ε ^ 2 - 1) * p.2 ^ (a - 1) * Real.exp (-p.2) := by positivity
        have hcongr_x : EqOn (fun x : ℝ ↦ ‖Φ (p, x)‖)
            (fun x : ℝ ↦ (p.1 ^ (ε ^ 2 - 1) * p.2 ^ (a - 1) * Real.exp (-p.2)) *
              (x ^ (σ - 1) * ((x / (p.1 * p.2)) ^ (q : ℝ) *
                Real.exp (-x / (p.1 * p.2))))) (Ioi 0) := by
          intro x hx
          have hx0 : 0 < x := hx
          dsimp [Φ]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpref_nonneg,
            Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, hu_re, Complex.one_re,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr_x, integral_const_mul,
          integral_rpow_mul_div_exp_neg (mul_pos ht₁_pos ht₂_pos) hσ_q,
          Real.mul_rpow ht₁_pos.le ht₂_pos.le]
        have hp1 : p.1 ^ (ε ^ 2 - 1) * p.1 ^ σ = p.1 ^ (ε ^ 2 + σ - 1) := by
          rw [← Real.rpow_add ht₁_pos]; congr 1; ring
        have hp2 : p.2 ^ (a - 1) * p.2 ^ σ = p.2 ^ (a + σ - 1) := by
          rw [← Real.rpow_add ht₂_pos]; congr 1; ring
        rw [← hp1, ← hp2]; ring
    have hleft_x : ∀ x : ℝ, 0 < x → ∫ p : ℝ × ℝ, Φ (p, x) ∂μ₁₂ =
        (x : ℂ) ^ (u - 1) • (malagaKernelConv ε a q x : ℂ) := by
      intro x hx
      have hint_p : Integrable (fun p : ℝ × ℝ ↦
          p.1 ^ (ε ^ 2 - 1) * p.2 ^ (a - 1) * Real.exp (-p.2) *
            (x / (p.1 * p.2)) ^ (q : ℝ) * Real.exp (-x / (p.1 * p.2))) μ₁₂ := by
        rw [MeasureTheory.integrable_prod_iff (by fun_prop : Measurable _).aestronglyMeasurable]
        refine ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t₁ ht₁
          exact integrableOn_malagaKernelConv_inner ha hx ht₁.1
        · have houter := integrableOn_malagaKernelConv_outer (q := q) hε ha hx
          have hcongr_out : EqOn
              (fun t₁ : ℝ ↦ ∫ t₂ in Ioi (0 : ℝ),
                t₁ ^ (ε ^ 2 - 1) * t₂ ^ (a - 1) * Real.exp (-t₂) *
                  (x / (t₁ * t₂)) ^ (q : ℝ) * Real.exp (-x / (t₁ * t₂)))
              (fun t₁ : ℝ ↦ ∫ y in Ioi (0 : ℝ),
                ‖t₁ ^ (ε ^ 2 - 1) * y ^ (a - 1) * Real.exp (-y) *
                  (x / (t₁ * y)) ^ (q : ℝ) * Real.exp (-x / (t₁ * y))‖) (Ioo 0 1) := by
            intro t₁ ht₁
            refine setIntegral_congr_fun measurableSet_Ioi fun t₂ (ht₂ : 0 < t₂) ↦ ?_
            have := ht₁.1
            exact (Real.norm_of_nonneg (by positivity)).symm
          exact IntegrableOn.congr_fun houter hcongr_out measurableSet_Ioo
      have hrew : (fun p : ℝ × ℝ ↦ Φ (p, x)) = fun p : ℝ × ℝ ↦
          (x : ℂ) ^ (u - 1) * ((p.1 ^ (ε ^ 2 - 1) * p.2 ^ (a - 1) * Real.exp (-p.2) *
            (x / (p.1 * p.2)) ^ (q : ℝ) * Real.exp (-x / (p.1 * p.2)) : ℝ) : ℂ) := by
        ext p; dsimp [Φ]; push_cast; ring
      rw [hrew, integral_const_mul, smul_eq_mul]
      congr 1
      exact integral_complex_ofReal.trans
        (congrArg Complex.ofReal (MeasureTheory.integral_prod _ hint_p))
    refine ⟨IntegrableOn.congr_fun hΦ_int.integral_prod_right
      (fun x (hx : 0 < x) ↦ hleft_x x hx) measurableSet_Ioi, ?_⟩
    rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hleft_x,
      ← MeasureTheory.integral_integral_swap hΦ_int]
    have hinner_p : ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 1 → p.2 ∈ Ioi 0 →
        ∫ x : ℝ, Φ (p, x) ∂μx =
          ((p.1 : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) + u - 1) *
            ((Real.exp (-p.2) : ℝ) : ℂ) * (p.2 : ℂ) ^ ((a : ℂ) + u - 1)) *
            Complex.Gamma ((q : ℂ) + u) := by
      intro p hp1 hp2
      have hp1_pos : 0 < p.1 := hp1.1
      have hp2_pos : 0 < p.2 := hp2
      have hm_in := (mellin_rpow_exp_neg_div (c := p.1 * p.2) (q := q) (u := u)
        (mul_pos hp1_pos hp2_pos) (by simpa [hu_re] using hσ_q)).2
      rw [mellin] at hm_in
      have hrew : (fun x : ℝ ↦ Φ (p, x)) = fun x : ℝ ↦
          ((p.1 ^ (ε ^ 2 - 1) * p.2 ^ (a - 1) * Real.exp (-p.2) : ℝ) : ℂ) *
            ((x : ℂ) ^ (u - 1) • (((x / (p.1 * p.2)) ^ (q : ℝ) *
              Real.exp (-x / (p.1 * p.2)) : ℝ) : ℂ)) :=
        funext fun x ↦ by dsimp [Φ]
      rw [hrew, integral_const_mul, hm_in, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_cpow hp1_pos.le, Complex.ofReal_cpow hp2_pos.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hp1_pos.le hp2_pos.le]
      have hp1_c : (p.1 : ℂ) ^ (((ε ^ 2 - 1 : ℝ) : ℂ)) * (p.1 : ℂ) ^ u =
          (p.1 : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) + u - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hp1_pos.ne')]
        congr 1; push_cast; ring
      have hp2_c : (p.2 : ℂ) ^ (((a - 1 : ℝ) : ℂ)) * (p.2 : ℂ) ^ u =
          (p.2 : ℂ) ^ ((a : ℂ) + u - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hp2_pos.ne')]
        congr 1; push_cast; ring
      calc
        (p.1 : ℂ) ^ (((ε ^ 2 - 1 : ℝ) : ℂ)) * (p.2 : ℂ) ^ (((a - 1 : ℝ) : ℂ)) *
            ((Real.exp (-p.2) : ℝ) : ℂ) * ((p.1 : ℂ) ^ u * (p.2 : ℂ) ^ u * Complex.Gamma ((q : ℂ) +
              u))
          = (((p.1 : ℂ) ^ (((ε ^ 2 - 1 : ℝ) : ℂ)) * (p.1 : ℂ) ^ u) *
              ((Real.exp (-p.2) : ℝ) : ℂ) *
              ((p.2 : ℂ) ^ (((a - 1 : ℝ) : ℂ)) * (p.2 : ℂ) ^ u)) * Complex.Gamma ((q : ℂ) + u) := by
              ring
        _ = ((p.1 : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) + u - 1) * ((Real.exp (-p.2) : ℝ) : ℂ) *
              (p.2 : ℂ) ^ ((a : ℂ) + u - 1)) * Complex.Gamma ((q : ℂ) + u) := by
              rw [hp1_c, hp2_c]
    have hprod_eq : ∫ p : ℝ × ℝ, (∫ x : ℝ, Φ (p, x) ∂μx) ∂μ₁₂ =
        (∫ t₁ in Ioo (0 : ℝ) 1, (t₁ : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) + u - 1)) *
          (∫ t₂ in Ioi (0 : ℝ), ((Real.exp (-t₂) : ℝ) : ℂ) * (t₂ : ℂ) ^ ((a : ℂ) + u - 1)) *
          Complex.Gamma ((q : ℂ) + u) := by
      have hint_t1 : IntegrableOn (fun t₁ : ℝ ↦ (t₁ : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) +
        u - 1)) (Ioo 0 1) := by
        refine (integrableOn_rpow_Ioo_zero_one hσ_ε).mono' ?_ ?_
        · simp_rw [Complex.cpow_def]
          exact (Measurable.ite (Complex.continuous_ofReal.measurable (measurableSet_singleton 0))
            measurable_const (Complex.continuous_exp.measurable.comp
              ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul
                measurable_const))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t₁ ht₁
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht₁.1]
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re, hu_re]
          exact le_rfl
      have hint_t2 : IntegrableOn (fun t₂ : ℝ ↦
          ((Real.exp (-t₂) : ℝ) : ℂ) * (t₂ : ℂ) ^ ((a : ℂ) + u - 1)) (Ioi 0) := by
        refine (Real.GammaIntegral_convergent hσ_a).mono' ?_ ?_
        · simp_rw [Complex.cpow_def]
          exact ((Complex.continuous_ofReal.measurable.comp (by fun_prop)).mul
            (Measurable.ite (Complex.continuous_ofReal.measurable (measurableSet_singleton 0))
              measurable_const (Complex.continuous_exp.measurable.comp
                ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul
                  measurable_const)))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t₂ ht₂
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_cpow_eq_rpow_re_of_pos ht₂]; simp [hu_re]
      have hcongr_p : ∀ᵐ p ∂μ₁₂, ∫ x : ℝ, Φ (p, x) ∂μx =
          ((p.1 : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) + u - 1) *
            ((Real.exp (-p.2) : ℝ) : ℂ) * (p.2 : ℂ) ^ ((a : ℂ) + u - 1)) *
            Complex.Gamma ((q : ℂ) + u) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with
          p hp1 hp2
        exact hinner_p p hp1 hp2
      rw [integral_congr_ae hcongr_p, integral_mul_const]
      simp_rw [mul_assoc]
      rw [MeasureTheory.integral_prod_mul (f := fun t₁ : ℝ ↦ (t₁ : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) + u - 1))
        (g := fun t₂ : ℝ ↦ ((Real.exp (-t₂) : ℝ) : ℂ) * (t₂ : ℂ) ^ ((a : ℂ) + u - 1))]
      ring
    have h_t1_val : (∫ t₁ in Ioo (0 : ℝ) 1, (t₁ : ℂ) ^ (((ε ^ 2 : ℝ) : ℂ) + u - 1)) =
        Complex.Gamma (((ε ^ 2 : ℝ) : ℂ) + u) / Complex.Gamma (((ε ^ 2 + 1 : ℝ) : ℂ) + u) := by
      set w : ℂ := ((ε ^ 2 : ℝ) : ℂ) + u
      have hw_re : 0 < w.re := by
        dsimp only [w]; rw [Complex.add_re, Complex.ofReal_re, hu_re]; exact hσ_ε
      have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (f := fun t : ℝ ↦ (t : ℂ) ^ w / w)
        (f' := fun t : ℝ ↦ (t : ℂ) ^ (w - 1))
        ((continuous_iff_continuousAt.mpr fun t ↦
          Complex.continuousAt_ofReal_cpow_const t w (Or.inl hw_re)).continuousOn.div_const w)
        (fun t ht ↦ by
          have hslit : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht.1
          have hd := ((hasDerivAt_id (t : ℂ)).cpow_const (c := w) hslit).comp_ofReal.div_const w
          convert hd using 1
          · rfl
          · dsimp; field_simp [hw_ne])
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          ((IntegrableOn.congr_set_ae (integrableOn_rpow_Ioo_zero_one hσ_ε)
            Ioo_ae_eq_Ioc.symm).mono'
            (by
              simp_rw [Complex.cpow_def]
              exact (Measurable.ite
                (Complex.continuous_ofReal.measurable (measurableSet_singleton 0))
                measurable_const (Complex.continuous_exp.measurable.comp
                  ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul
                    measurable_const))).aestronglyMeasurable)
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
              dsimp only [w]
              rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re, hu_re])))
      rw [hftc, Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
        Complex.zero_cpow hw_ne, zero_div, sub_zero, one_div,
        show ((ε ^ 2 + 1 : ℝ) : ℂ) + u = w + 1 by dsimp [w]; push_cast; ring,
        Complex.Gamma_add_one w hw_ne, div_mul_cancel_right₀
          (Complex.Gamma_ne_zero_of_re_pos hw_re)]
    have h_t2_val : (∫ t₂ in Ioi (0 : ℝ), ((Real.exp (-t₂) : ℝ) : ℂ) * (t₂ : ℂ) ^ ((a : ℂ) +
      u - 1)) =
        Complex.Gamma ((a : ℂ) + u) := by
      have ha_re : 0 < ((a : ℂ) + u).re := by simp [hu_re, hσ_a]
      exact (Complex.Gamma_eq_integral ha_re).symm
    rw [hprod_eq, h_t1_val, h_t2_val, Complex.meijerGKernel_def, Fin.prod_univ_three,
      Fin.prod_univ_one]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Nat.zero_lt_succ, Nat.lt_succ_self, Nat.not_lt_zero, Nat.reduceLT,
      ↓reduceIte, Complex.ofReal_natCast]
    have hgam_eq : Complex.Gamma (((ε ^ 2 + 1 : ℝ) : ℂ) + u) =
        Complex.Gamma (1 + ((ε ^ 2 : ℝ) : ℂ) + u) := by congr 1; push_cast; ring
    have ha_eq : (a : ℂ) + u = u + (a : ℂ) := add_comm _ _
    have hq_eq : (q : ℂ) + u = u + (q : ℂ) := add_comm _ _
    rw [hgam_eq, ha_eq, hq_eq]
    ring
  exact Real.meijerG_eq_of_mellin hy hsep (continuousAt_malagaKernelConv hε ha hy)
    (by simpa using (hmellin_any 0).1) (fun t ↦ (hmellin_any t).2) hvert

private lemma meijerG_one_three_pos {ε a y : ℝ} {q : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hq : 1 ≤ q) (hy : 0 < y) :
    0 < Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] y := by
  rw [meijerG_one_three_eq_malagaKernelConv hε ha hq hy]
  exact malagaKernelConv_pos hε ha hy

/-- Strict positivity of `ProbabilityTheory.malagaPDFReal` on the valid parameter domain. -/
theorem malagaPDFReal_pos {a ε r ζt U γ : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hU : 0 < U)
    (hb : 1 ≤ b) (hs : s = 1 ∨ s = 2) (hγ : 0 < γ) :
    0 < malagaPDFReal a ε r ζt U b s γ := by
  have hs_pos : 1 ≤ s := by rcases hs with rfl | rfl <;> omega
  have hZ2 := malagaCoeffZ2_pos ha hε hr hζ hb
  have hSNR := malagaElectricalSNR_pos ha hε hr hζ hU hb hs
  rw [malagaPDFReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hε, hr, hζ, hU, hb, hs, hγ⟩ h)]
  refine mul_pos (mul_pos (one_div_pos.mpr hγ) (malagaCoeffZ1_pos ha hε hr hζ hb hs_pos))
    (Finset.sum_pos (fun q hq ↦ ?_) (Finset.nonempty_Icc.mpr hb))
  rcases Finset.mem_Icc.mp hq with ⟨hq1, hqb⟩
  have hZ1_pos := malagaCoeffZ1_pos ha hε hr hζ hb hs_pos
  have hprod := malagaCoeffZ1_mul_coeffH (ε := ε) ha hr hζ hb hs_pos hq1
  have hH_pos : 0 < malagaCoeffH a r ζt b q := by
    refine pos_of_mul_pos_right ?_ hZ1_pos.le
    rw [hprod]
    have hbin : 0 < (Nat.choose (b - 1) (q - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hqb 1))
    have hs_r : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
    have hb_r : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hfac : (0 : ℝ) < (q - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  exact mul_pos hH_pos (meijerG_one_three_pos hε ha hq1 (by positivity))

/-- Global nonnegativity of `ProbabilityTheory.malagaPDFReal`. -/
theorem malagaPDFReal_nonneg (a ε r ζt U : ℝ) (b s : ℕ) (γ : ℝ) :
    0 ≤ malagaPDFReal a ε r ζt U b s γ := by
  by_cases h : 0 < a ∧ 0 < ε ∧ 0 < r ∧ 0 < ζt ∧ 0 < U ∧ 1 ≤ b ∧ (s = 1 ∨ s = 2) ∧ 0 < γ
  · rcases h with ⟨ha, hε, hr, hζ, hU, hb, hs, hγ⟩
    exact (malagaPDFReal_pos ha hε hr hζ hU hb hs hγ).le
  · rw [malagaPDFReal_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]

/-- Continuity of $y \mapsto G^{3,0}_{1,3}(y \mid \varepsilon^2 + 1; \varepsilon^2, a, q)$ on
$(0, \infty)$ for $\varepsilon > 0$, $a > 0$, and $q \ge 1$. -/
theorem continuousOn_meijerG_one_three {ε a : ℝ} {q : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hq : 1 ≤ q) :
    ContinuousOn (Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]) (Ioi 0) := by
  exact fun _y hy ↦ ((continuousAt_malagaKernelConv hε ha hy).congr
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) fun _z hz ↦
      (meijerG_one_three_eq_malagaKernelConv hε ha hq hz).symm)).continuousWithinAt

end ProbabilityTheory

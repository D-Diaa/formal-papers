module

public import PaperLib.Analysis.Fourier.StripBasis.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Product Rules and Wiener-Algebra Convolution on a Horizontally Periodic Strip

This module establishes the trigonometric product-to-sum identities for vertical strip frequencies,
the exact algebraic multiplication rules for the vertical Dirichlet and Neumann eigenmodes and
their tensor-product strip modes, and the Wiener-algebra $\ell^1$ modal convolution inequalities
for absolutely summable Dirichlet and Neumann strip series.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `StripFourier.neg_sin_mul_sin_vertFreq`, `StripFourier.sin_mul_cos_vertFreq`,
  `StripFourier.neg_cos_mul_sin_vertFreq`, `StripFourier.cos_mul_cos_vertFreq`, and their
  integer-indexed counterparts `StripFourier.neg_sin_mul_sin_intVertFreq`,
  `StripFourier.sin_mul_cos_intVertFreq`, `StripFourier.neg_cos_mul_sin_intVertFreq`,
  `StripFourier.cos_mul_cos_intVertFreq`: product-to-sum identities for vertical strip
  frequencies.
* `StripFourier.bcSignPlus`, `StripFourier.bcSignDiff`, `StripFourier.bbSignPlus`,
  `StripFourier.bbSignDiff`, `StripFourier.ccSignPlus`, `StripFourier.ccSignDiff`: exact sign
  coefficients ($\pm 1$) in the vertical mode product expansions.
* `StripFourier.dirichletMode_mul_neumannMode`, `StripFourier.dirichletMode_mul_dirichletMode`,
  `StripFourier.neumannMode_mul_neumannMode`: closed-form vertical mode multiplication rules.
* `StripFourier.stripDirichletMode_mul_stripNeumannMode`,
  `StripFourier.stripDirichletMode_mul_stripDirichletMode`,
  `StripFourier.stripNeumannMode_mul_stripNeumannMode`: tensor-product strip mode multiplication
  rules.
* `StripFourier.dirichletSeries`, `StripFourier.neumannSeries`,
  `StripFourier.dirichletCoeff_dirichletSeries`, `StripFourier.neumannCoeff_neumannSeries`:
  evaluation and coefficient recovery for modal series.
* `StripFourier.summable_norm_dirichletCoeff_mul`, `StripFourier.tsum_norm_dirichletCoeff_mul_le`,
  `StripFourier.dirichletSeries_mul_neumannSeries`,
  `StripFourier.summable_norm_neumannCoeff_dirichlet_mul`,
  `StripFourier.tsum_norm_neumannCoeff_dirichlet_mul_le`,
  `StripFourier.dirichletSeries_mul_dirichletSeries`,
  `StripFourier.summable_norm_neumannCoeff_neumann_mul`,
  `StripFourier.tsum_norm_neumannCoeff_neumann_mul_le`,
  `StripFourier.neumannSeries_mul_neumannSeries`: pointwise closure and $\ell^1$ Wiener-algebra
  convolution bounds for products of strip series.
* `StripFourier.neumannRawCoeff_stripDirichletMode_sq_zero_one`,
  `StripFourier.neumannCoeff_stripDirichletMode_sq_zero_one`: sharpness witness showing why the
  $q = 0$ normalization weight $1/2$ is required for constant $1$ in the $\ell^1$ product bound.
-/

open MeasureTheory Complex
open scoped BigOperators ENNReal NNReal

public section

namespace StripFourier

/-! ### Section 1: Product-to-Sum Trigonometric Identities -/

/-- Product-to-sum identity for $-\sin(\frac{\pi}{2} m_1 z) \sin(\frac{\pi}{2} m_2 z)$ with
integer mode indices. -/
theorem neg_sin_mul_sin_intVertFreq (m₁ m₂ : ℤ) (z : ℝ) :
    -Real.sin (Real.pi / 2 * (m₁ : ℝ) * z) * Real.sin (Real.pi / 2 * (m₂ : ℝ) * z) =
      (Real.cos (Real.pi / 2 * ((m₁ + m₂ : ℤ) : ℝ) * z) -
        Real.cos (Real.pi / 2 * ((m₁ - m₂ : ℤ) : ℝ) * z)) / 2 := by
  have h1 : Real.pi / 2 * ((m₁ + m₂ : ℤ) : ℝ) * z =
      Real.pi / 2 * (m₁ : ℝ) * z + Real.pi / 2 * (m₂ : ℝ) * z := by push_cast; ring
  have h2 : Real.pi / 2 * ((m₁ - m₂ : ℤ) : ℝ) * z =
      Real.pi / 2 * (m₁ : ℝ) * z - Real.pi / 2 * (m₂ : ℝ) * z := by push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]; ring

/-- Product-to-sum identity for $\sin(\frac{\pi}{2} m_1 z) \cos(\frac{\pi}{2} m_2 z)$ with
integer mode indices. -/
theorem sin_mul_cos_intVertFreq (m₁ m₂ : ℤ) (z : ℝ) :
    Real.sin (Real.pi / 2 * (m₁ : ℝ) * z) * Real.cos (Real.pi / 2 * (m₂ : ℝ) * z) =
      (Real.sin (Real.pi / 2 * ((m₁ + m₂ : ℤ) : ℝ) * z) +
        Real.sin (Real.pi / 2 * ((m₁ - m₂ : ℤ) : ℝ) * z)) / 2 := by
  have h1 : Real.pi / 2 * ((m₁ + m₂ : ℤ) : ℝ) * z =
      Real.pi / 2 * (m₁ : ℝ) * z + Real.pi / 2 * (m₂ : ℝ) * z := by push_cast; ring
  have h2 : Real.pi / 2 * ((m₁ - m₂ : ℤ) : ℝ) * z =
      Real.pi / 2 * (m₁ : ℝ) * z - Real.pi / 2 * (m₂ : ℝ) * z := by push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

/-- Product-to-sum identity for $-\cos(\frac{\pi}{2} m_1 z) \sin(\frac{\pi}{2} m_2 z)$ with
integer mode indices. -/
theorem neg_cos_mul_sin_intVertFreq (m₁ m₂ : ℤ) (z : ℝ) :
    -Real.cos (Real.pi / 2 * (m₁ : ℝ) * z) * Real.sin (Real.pi / 2 * (m₂ : ℝ) * z) =
      (Real.sin (Real.pi / 2 * ((m₁ - m₂ : ℤ) : ℝ) * z) -
        Real.sin (Real.pi / 2 * ((m₁ + m₂ : ℤ) : ℝ) * z)) / 2 := by
  have h1 : Real.pi / 2 * ((m₁ + m₂ : ℤ) : ℝ) * z =
      Real.pi / 2 * (m₁ : ℝ) * z + Real.pi / 2 * (m₂ : ℝ) * z := by push_cast; ring
  have h2 : Real.pi / 2 * ((m₁ - m₂ : ℤ) : ℝ) * z =
      Real.pi / 2 * (m₁ : ℝ) * z - Real.pi / 2 * (m₂ : ℝ) * z := by push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

/-- Product-to-sum identity for $\cos(\frac{\pi}{2} m_1 z) \cos(\frac{\pi}{2} m_2 z)$ with
integer mode indices. -/
theorem cos_mul_cos_intVertFreq (m₁ m₂ : ℤ) (z : ℝ) :
    Real.cos (Real.pi / 2 * (m₁ : ℝ) * z) * Real.cos (Real.pi / 2 * (m₂ : ℝ) * z) =
      (Real.cos (Real.pi / 2 * ((m₁ + m₂ : ℤ) : ℝ) * z) +
        Real.cos (Real.pi / 2 * ((m₁ - m₂ : ℤ) : ℝ) * z)) / 2 := by
  have h1 : Real.pi / 2 * ((m₁ + m₂ : ℤ) : ℝ) * z =
      Real.pi / 2 * (m₁ : ℝ) * z + Real.pi / 2 * (m₂ : ℝ) * z := by push_cast; ring
  have h2 : Real.pi / 2 * ((m₁ - m₂ : ℤ) : ℝ) * z =
      Real.pi / 2 * (m₁ : ℝ) * z - Real.pi / 2 * (m₂ : ℝ) * z := by push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]; ring

/-- Product-to-sum identity for $-\sin(\omega_{q_1} z) \sin(\omega_{q_2} z)$. -/
theorem neg_sin_mul_sin_vertFreq (q₁ q₂ : ℕ) (z : ℝ) :
    -Real.sin (vertFreq q₁ * z) * Real.sin (vertFreq q₂ * z) =
      (Real.cos (vertFreq (q₁ + q₂) * z) -
        Real.cos (Real.pi / 2 * ((q₁ : ℝ) - q₂) * z)) / 2 := by
  simpa [vertFreq_def] using neg_sin_mul_sin_intVertFreq (q₁ : ℤ) (q₂ : ℤ) z

/-- Product-to-sum identity for $\sin(\omega_{q_1} z) \cos(\omega_{q_2} z)$. -/
theorem sin_mul_cos_vertFreq (q₁ q₂ : ℕ) (z : ℝ) :
    Real.sin (vertFreq q₁ * z) * Real.cos (vertFreq q₂ * z) =
      (Real.sin (vertFreq (q₁ + q₂) * z) +
        Real.sin (Real.pi / 2 * ((q₁ : ℝ) - q₂) * z)) / 2 := by
  simpa [vertFreq_def] using sin_mul_cos_intVertFreq (q₁ : ℤ) (q₂ : ℤ) z

/-- Product-to-sum identity for $-\cos(\omega_{q_1} z) \sin(\omega_{q_2} z)$. -/
theorem neg_cos_mul_sin_vertFreq (q₁ q₂ : ℕ) (z : ℝ) :
    -Real.cos (vertFreq q₁ * z) * Real.sin (vertFreq q₂ * z) =
      (Real.sin (Real.pi / 2 * ((q₁ : ℝ) - q₂) * z) -
        Real.sin (vertFreq (q₁ + q₂) * z)) / 2 := by
  simpa [vertFreq_def] using neg_cos_mul_sin_intVertFreq (q₁ : ℤ) (q₂ : ℤ) z

/-- Product-to-sum identity for $\cos(\omega_{q_1} z) \cos(\omega_{q_2} z)$. -/
theorem cos_mul_cos_vertFreq (q₁ q₂ : ℕ) (z : ℝ) :
    Real.cos (vertFreq q₁ * z) * Real.cos (vertFreq q₂ * z) =
      (Real.cos (vertFreq (q₁ + q₂) * z) +
        Real.cos (Real.pi / 2 * ((q₁ : ℝ) - q₂) * z)) / 2 := by
  simpa [vertFreq_def] using cos_mul_cos_intVertFreq (q₁ : ℤ) (q₂ : ℤ) z

/-! ### Section 2: Exact Vertical Mode Multiplication Rules -/

/-- Sign coefficient for the sum mode $p + q$ in $\phi_p^D(z) \phi_q^N(z)$. -/
def bcSignPlus (p q : ℕ) : ℝ :=
  if Even p ∨ Even q then 1 else -1

theorem bcSignPlus_def (p q : ℕ) :
    bcSignPlus p q = if Even p ∨ Even q then 1 else -1 := by
  rfl

@[simp]
theorem abs_bcSignPlus (p q : ℕ) : |bcSignPlus p q| = 1 := by
  rw [bcSignPlus_def]; split_ifs <;> norm_num

theorem abs_bcSignPlus_le_one (p q : ℕ) : |bcSignPlus p q| ≤ 1 := by
  rw [abs_bcSignPlus]

/-- Sign coefficient for the difference mode $|p - q|$ in $\phi_p^D(z) \phi_q^N(z)$. -/
def bcSignDiff (p q : ℕ) : ℝ :=
  if Even p then
    if Even q then (if q ≤ p then 1 else -1) else -1
  else
    if Even q then 1 else (if q ≤ p then 1 else -1)

theorem bcSignDiff_def (p q : ℕ) :
    bcSignDiff p q =
      if Even p then
        if Even q then (if q ≤ p then 1 else -1) else -1
      else
        if Even q then 1 else (if q ≤ p then 1 else -1) := by
  rfl

@[simp]
theorem abs_bcSignDiff (p q : ℕ) : |bcSignDiff p q| = 1 := by
  rw [bcSignDiff_def]; split_ifs <;> norm_num

theorem abs_bcSignDiff_le_one (p q : ℕ) : |bcSignDiff p q| ≤ 1 := by
  rw [abs_bcSignDiff]

/-- Sign coefficient for the sum mode $p + q$ in $\phi_p^D(z) \phi_q^D(z)$. -/
def bbSignPlus (p q : ℕ) : ℝ :=
  if Even p ∨ Even q then -1 else 1

theorem bbSignPlus_def (p q : ℕ) :
    bbSignPlus p q = if Even p ∨ Even q then -1 else 1 := by
  rfl

@[simp]
theorem abs_bbSignPlus (p q : ℕ) : |bbSignPlus p q| = 1 := by
  rw [bbSignPlus_def]; split_ifs <;> norm_num

theorem abs_bbSignPlus_le_one (p q : ℕ) : |bbSignPlus p q| ≤ 1 := by
  rw [abs_bbSignPlus]

/-- Sign coefficient for the difference mode $|p - q|$ in $\phi_p^D(z) \phi_q^D(z)$. -/
def bbSignDiff (p q : ℕ) : ℝ :=
  if Even p then
    if Even q then 1 else (if p ≤ q then 1 else -1)
  else
    if Even q then (if q ≤ p then 1 else -1) else 1

theorem bbSignDiff_def (p q : ℕ) :
    bbSignDiff p q =
      if Even p then
        if Even q then 1 else (if p ≤ q then 1 else -1)
      else
        if Even q then (if q ≤ p then 1 else -1) else 1 := by
  rfl

@[simp]
theorem abs_bbSignDiff (p q : ℕ) : |bbSignDiff p q| = 1 := by
  rw [bbSignDiff_def]; split_ifs <;> norm_num

theorem abs_bbSignDiff_le_one (p q : ℕ) : |bbSignDiff p q| ≤ 1 := by
  rw [abs_bbSignDiff]

/-- Sign coefficient for the sum mode $p + q$ in $\phi_p^N(z) \phi_q^N(z)$. -/
def ccSignPlus (p q : ℕ) : ℝ :=
  if Even p ∨ Even q then 1 else -1

theorem ccSignPlus_def (p q : ℕ) :
    ccSignPlus p q = if Even p ∨ Even q then 1 else -1 := by
  rfl

@[simp]
theorem abs_ccSignPlus (p q : ℕ) : |ccSignPlus p q| = 1 := by
  rw [ccSignPlus_def]; split_ifs <;> norm_num

theorem abs_ccSignPlus_le_one (p q : ℕ) : |ccSignPlus p q| ≤ 1 := by
  rw [abs_ccSignPlus]

/-- Sign coefficient for the difference mode $|p - q|$ in $\phi_p^N(z) \phi_q^N(z)$. -/
def ccSignDiff (p q : ℕ) : ℝ :=
  if Even p then
    if Even q then 1 else (if p ≤ q then 1 else -1)
  else
    if Even q then (if q ≤ p then 1 else -1) else 1

theorem ccSignDiff_def (p q : ℕ) :
    ccSignDiff p q =
      if Even p then
        if Even q then 1 else (if p ≤ q then 1 else -1)
      else
        if Even q then (if q ≤ p then 1 else -1) else 1 := by
  rfl

@[simp]
theorem abs_ccSignDiff (p q : ℕ) : |ccSignDiff p q| = 1 := by
  rw [ccSignDiff_def]; split_ifs <;> norm_num

theorem abs_ccSignDiff_le_one (p q : ℕ) : |ccSignDiff p q| ≤ 1 := by
  rw [abs_ccSignDiff]

private lemma even_natAbs_sub_iff (p q : ℕ) :
    Even (Int.natAbs ((p : ℤ) - q)) ↔ (Even p ↔ Even q) := by
  by_cases h : q ≤ p
  · have hnat : Int.natAbs ((p : ℤ) - q) = p - q := by omega
    rw [hnat, Nat.even_sub h]
  · have hqp : p ≤ q := by omega
    have hnat : Int.natAbs ((p : ℤ) - q) = q - p := by omega
    rw [hnat, Nat.even_sub hqp]
    tauto

private lemma natAbs_sub_cast_of_le {p q : ℕ} (h : q ≤ p) :
    (Int.natAbs ((p : ℤ) - q) : ℝ) = (p : ℝ) - q := by
  have hnat : Int.natAbs ((p : ℤ) - q) = p - q := by omega
  rw [hnat, Nat.cast_sub h]

private lemma natAbs_sub_cast_of_not_le {p q : ℕ} (h : ¬(q ≤ p)) :
    (Int.natAbs ((p : ℤ) - q) : ℝ) = (q : ℝ) - p := by
  have hnat : Int.natAbs ((p : ℤ) - q) = q - p := by omega
  rw [hnat, Nat.cast_sub (by omega)]

private lemma cos_vertFreq_sub (p q : ℕ) (z : ℝ) :
    Real.cos (Real.pi / 2 * ((p : ℝ) - q) * z) =
      Real.cos (vertFreq (Int.natAbs ((p : ℤ) - q)) * z) := by
  rw [vertFreq_def]
  by_cases h : q ≤ p
  · rw [natAbs_sub_cast_of_le h]
  · rw [natAbs_sub_cast_of_not_le h]
    have heq : Real.pi / 2 * ((q : ℝ) - p) * z = -(Real.pi / 2 * ((p : ℝ) - q) * z) := by ring
    rw [heq, Real.cos_neg]

private lemma sin_vertFreq_sub (p q : ℕ) (z : ℝ) :
    Real.sin (Real.pi / 2 * ((p : ℝ) - q) * z) =
      (if q ≤ p then (1 : ℝ) else -1) *
        Real.sin (vertFreq (Int.natAbs ((p : ℤ) - q)) * z) := by
  rw [vertFreq_def]
  by_cases h : q ≤ p
  · simp only [h, ↓reduceIte, one_mul, natAbs_sub_cast_of_le h]
  · simp only [h, ↓reduceIte, natAbs_sub_cast_of_not_le h]
    have heq : Real.pi / 2 * ((q : ℝ) - p) * z = -(Real.pi / 2 * ((p : ℝ) - q) * z) := by ring
    rw [heq, Real.sin_neg]; ring

/-- Closed-form product rule for a vertical Dirichlet mode times a vertical Neumann mode. -/
theorem dirichletMode_mul_neumannMode (p q : ℕ) (z : ℝ) :
    dirichletMode p z * neumannMode q z =
      (bcSignPlus p q / 2) * dirichletMode (p + q) z +
        (bcSignDiff p q / 2) * dirichletMode (Int.natAbs ((p : ℤ) - q)) z := by
  by_cases hp : Even p <;> by_cases hq : Even q
  · have hs : Even (p + q) := hp.add hq
    have hd : Even (Int.natAbs ((p : ℤ) - q)) := (even_natAbs_sub_iff p q).mpr (by tauto)
    rw [dirichletMode_even hp, neumannMode_even hq, dirichletMode_even hs, dirichletMode_even hd,
      bcSignPlus_def, bcSignDiff_def, sin_mul_cos_vertFreq, sin_vertFreq_sub]
    simp only [hp, hq, or_self, ↓reduceIte]; ring
  · have hqo : Odd q := Nat.not_even_iff_odd.mp hq
    have hs : Odd (p + q) := hp.add_odd hqo
    have hd : Odd (Int.natAbs ((p : ℤ) - q)) := by
      rw [← Nat.not_even_iff_odd, even_natAbs_sub_iff]; tauto
    rw [dirichletMode_even hp, neumannMode_odd hqo, dirichletMode_odd hs, dirichletMode_odd hd,
      bcSignPlus_def, bcSignDiff_def]
    have hmul : Real.sin (vertFreq p * z) * -Real.sin (vertFreq q * z) =
        -Real.sin (vertFreq p * z) * Real.sin (vertFreq q * z) := by ring
    rw [hmul, neg_sin_mul_sin_vertFreq, cos_vertFreq_sub]
    simp only [hp, hq, true_or, ↓reduceIte]; ring
  · have hpo : Odd p := Nat.not_even_iff_odd.mp hp
    have hs : Odd (p + q) := hpo.add_even hq
    have hd : Odd (Int.natAbs ((p : ℤ) - q)) := by
      rw [← Nat.not_even_iff_odd, even_natAbs_sub_iff]; tauto
    rw [dirichletMode_odd hpo, neumannMode_even hq, dirichletMode_odd hs, dirichletMode_odd hd,
      bcSignPlus_def, bcSignDiff_def, cos_mul_cos_vertFreq, cos_vertFreq_sub]
    simp only [hp, hq, or_true, ↓reduceIte]; ring
  · have hpo : Odd p := Nat.not_even_iff_odd.mp hp
    have hqo : Odd q := Nat.not_even_iff_odd.mp hq
    have hs : Even (p + q) := hpo.add_odd hqo
    have hd : Even (Int.natAbs ((p : ℤ) - q)) := (even_natAbs_sub_iff p q).mpr (by tauto)
    rw [dirichletMode_odd hpo, neumannMode_odd hqo, dirichletMode_even hs, dirichletMode_even hd,
      bcSignPlus_def, bcSignDiff_def]
    have hmul : Real.cos (vertFreq p * z) * -Real.sin (vertFreq q * z) =
        -Real.cos (vertFreq p * z) * Real.sin (vertFreq q * z) := by ring
    rw [hmul, neg_cos_mul_sin_vertFreq, sin_vertFreq_sub]
    simp only [hp, hq, or_self, ↓reduceIte]; ring

/-- Closed-form product rule for two vertical Dirichlet modes. -/
theorem dirichletMode_mul_dirichletMode (p q : ℕ) (z : ℝ) :
    dirichletMode p z * dirichletMode q z =
      (bbSignPlus p q / 2) * neumannMode (p + q) z +
        (bbSignDiff p q / 2) * neumannMode (Int.natAbs ((p : ℤ) - q)) z := by
  by_cases hp : Even p <;> by_cases hq : Even q
  · have hs : Even (p + q) := hp.add hq
    have hd : Even (Int.natAbs ((p : ℤ) - q)) := (even_natAbs_sub_iff p q).mpr (by tauto)
    rw [dirichletMode_even hp, dirichletMode_even hq, neumannMode_even hs, neumannMode_even hd,
      bbSignPlus_def, bbSignDiff_def]
    have hmul : Real.sin (vertFreq p * z) * Real.sin (vertFreq q * z) =
        -(-Real.sin (vertFreq p * z) * Real.sin (vertFreq q * z)) := by ring
    rw [hmul, neg_sin_mul_sin_vertFreq, cos_vertFreq_sub]
    simp only [hp, hq, or_self, ↓reduceIte]; ring
  · have hqo : Odd q := Nat.not_even_iff_odd.mp hq
    have hne : p ≠ q := fun h ↦ hq (h ▸ hp)
    have hs : Odd (p + q) := hp.add_odd hqo
    have hd : Odd (Int.natAbs ((p : ℤ) - q)) := by
      rw [← Nat.not_even_iff_odd, even_natAbs_sub_iff]; tauto
    rw [dirichletMode_even hp, dirichletMode_odd hqo, neumannMode_odd hs, neumannMode_odd hd,
      bbSignPlus_def, bbSignDiff_def, sin_mul_cos_vertFreq, sin_vertFreq_sub]
    simp only [hp, hq, true_or, ↓reduceIte]
    by_cases hle : p ≤ q
    · have hnot : ¬(q ≤ p) := by omega
      simp only [hle, hnot, ↓reduceIte]; ring
    · have hqp : q ≤ p := by omega
      simp only [hle, hqp, ↓reduceIte]; ring
  · have hpo : Odd p := Nat.not_even_iff_odd.mp hp
    have hs : Odd (p + q) := hpo.add_even hq
    have hd : Odd (Int.natAbs ((p : ℤ) - q)) := by
      rw [← Nat.not_even_iff_odd, even_natAbs_sub_iff]; tauto
    rw [dirichletMode_odd hpo, dirichletMode_even hq, neumannMode_odd hs, neumannMode_odd hd,
      bbSignPlus_def, bbSignDiff_def]
    have hmul : Real.cos (vertFreq p * z) * Real.sin (vertFreq q * z) =
        -(-Real.cos (vertFreq p * z) * Real.sin (vertFreq q * z)) := by ring
    rw [hmul, neg_cos_mul_sin_vertFreq, sin_vertFreq_sub]
    simp only [hp, hq, or_true, ↓reduceIte]
    by_cases hqp : q ≤ p <;> simp only [hqp, ↓reduceIte] <;> ring
  · have hpo : Odd p := Nat.not_even_iff_odd.mp hp
    have hqo : Odd q := Nat.not_even_iff_odd.mp hq
    have hs : Even (p + q) := hpo.add_odd hqo
    have hd : Even (Int.natAbs ((p : ℤ) - q)) := (even_natAbs_sub_iff p q).mpr (by tauto)
    rw [dirichletMode_odd hpo, dirichletMode_odd hqo, neumannMode_even hs, neumannMode_even hd,
      bbSignPlus_def, bbSignDiff_def, cos_mul_cos_vertFreq, cos_vertFreq_sub]
    simp only [hp, hq, or_self, ↓reduceIte]; ring

/-- Closed-form product rule for two vertical Neumann modes. -/
theorem neumannMode_mul_neumannMode (p q : ℕ) (z : ℝ) :
    neumannMode p z * neumannMode q z =
      (ccSignPlus p q / 2) * neumannMode (p + q) z +
        (ccSignDiff p q / 2) * neumannMode (Int.natAbs ((p : ℤ) - q)) z := by
  by_cases hp : Even p <;> by_cases hq : Even q
  · have hs : Even (p + q) := hp.add hq
    have hd : Even (Int.natAbs ((p : ℤ) - q)) := (even_natAbs_sub_iff p q).mpr (by tauto)
    rw [neumannMode_even hp, neumannMode_even hq, neumannMode_even hs, neumannMode_even hd,
      ccSignPlus_def, ccSignDiff_def, cos_mul_cos_vertFreq, cos_vertFreq_sub]
    simp only [hp, hq, or_self, ↓reduceIte]; ring
  · have hqo : Odd q := Nat.not_even_iff_odd.mp hq
    have hne : p ≠ q := fun h ↦ hq (h ▸ hp)
    have hs : Odd (p + q) := hp.add_odd hqo
    have hd : Odd (Int.natAbs ((p : ℤ) - q)) := by
      rw [← Nat.not_even_iff_odd, even_natAbs_sub_iff]; tauto
    rw [neumannMode_even hp, neumannMode_odd hqo, neumannMode_odd hs, neumannMode_odd hd,
      ccSignPlus_def, ccSignDiff_def]
    have hmul : Real.cos (vertFreq p * z) * -Real.sin (vertFreq q * z) =
        -Real.cos (vertFreq p * z) * Real.sin (vertFreq q * z) := by ring
    rw [hmul, neg_cos_mul_sin_vertFreq, sin_vertFreq_sub]
    simp only [hp, hq, true_or, ↓reduceIte]
    by_cases hle : p ≤ q
    · have hnot : ¬(q ≤ p) := by omega
      simp only [hle, hnot, ↓reduceIte]; ring
    · have hqp : q ≤ p := by omega
      simp only [hle, hqp, ↓reduceIte]; ring
  · have hpo : Odd p := Nat.not_even_iff_odd.mp hp
    have hs : Odd (p + q) := hpo.add_even hq
    have hd : Odd (Int.natAbs ((p : ℤ) - q)) := by
      rw [← Nat.not_even_iff_odd, even_natAbs_sub_iff]; tauto
    rw [neumannMode_odd hpo, neumannMode_even hq, neumannMode_odd hs, neumannMode_odd hd,
      ccSignPlus_def, ccSignDiff_def]
    have hmul : -Real.sin (vertFreq p * z) * Real.cos (vertFreq q * z) =
        -(Real.sin (vertFreq p * z) * Real.cos (vertFreq q * z)) := by ring
    rw [hmul, sin_mul_cos_vertFreq, sin_vertFreq_sub]
    simp only [hp, hq, or_true, ↓reduceIte]
    by_cases hqp : q ≤ p <;> simp only [hqp, ↓reduceIte] <;> ring
  · have hpo : Odd p := Nat.not_even_iff_odd.mp hp
    have hqo : Odd q := Nat.not_even_iff_odd.mp hq
    have hs : Even (p + q) := hpo.add_odd hqo
    have hd : Even (Int.natAbs ((p : ℤ) - q)) := (even_natAbs_sub_iff p q).mpr (by tauto)
    rw [neumannMode_odd hpo, neumannMode_odd hqo, neumannMode_even hs, neumannMode_even hd,
      ccSignPlus_def, ccSignDiff_def]
    have hmul : -Real.sin (vertFreq p * z) * -Real.sin (vertFreq q * z) =
        -(-Real.sin (vertFreq p * z) * Real.sin (vertFreq q * z)) := by ring
    rw [hmul, neg_sin_mul_sin_vertFreq, cos_vertFreq_sub]
    simp only [hp, hq, or_self, ↓reduceIte]; ring

/-! ### Section 3: Tensor-Product Strip Mode Multiplication Rules -/

/-- Closed-form product rule for a strip Dirichlet mode times a strip Neumann mode. -/
theorem stripDirichletMode_mul_stripNeumannMode {k : ℕ} (n₁ n₂ : Fin k → ℤ) (p q : ℕ)
    (x : StripDomain k) :
    stripDirichletMode n₁ p x * stripNeumannMode n₂ q x =
      ((bcSignPlus p q / 2 : ℝ) : ℂ) * stripDirichletMode (n₁ + n₂) (p + q) x +
        ((bcSignDiff p q / 2 : ℝ) : ℂ) *
          stripDirichletMode (n₁ + n₂) (Int.natAbs ((p : ℤ) - q)) x := by
  simp only [stripDirichletMode_def, stripNeumannMode_def, UnitAddTorus.mFourier_add]
  have hv : ((dirichletMode p x.2 : ℂ) * (neumannMode q x.2 : ℂ)) =
      ((bcSignPlus p q / 2 : ℝ) : ℂ) * (dirichletMode (p + q) x.2 : ℂ) +
        ((bcSignDiff p q / 2 : ℝ) : ℂ) *
          (dirichletMode (Int.natAbs ((p : ℤ) - q)) x.2 : ℂ) := by
    exact_mod_cast dirichletMode_mul_neumannMode p q x.2
  linear_combination (UnitAddTorus.mFourier n₁ x.1 * UnitAddTorus.mFourier n₂ x.1) * hv

/-- Closed-form product rule for two strip Dirichlet modes. -/
theorem stripDirichletMode_mul_stripDirichletMode {k : ℕ} (n₁ n₂ : Fin k → ℤ) (p q : ℕ)
    (x : StripDomain k) :
    stripDirichletMode n₁ p x * stripDirichletMode n₂ q x =
      ((bbSignPlus p q / 2 : ℝ) : ℂ) * stripNeumannMode (n₁ + n₂) (p + q) x +
        ((bbSignDiff p q / 2 : ℝ) : ℂ) *
          stripNeumannMode (n₁ + n₂) (Int.natAbs ((p : ℤ) - q)) x := by
  simp only [stripDirichletMode_def, stripNeumannMode_def, UnitAddTorus.mFourier_add]
  have hv : ((dirichletMode p x.2 : ℂ) * (dirichletMode q x.2 : ℂ)) =
      ((bbSignPlus p q / 2 : ℝ) : ℂ) * (neumannMode (p + q) x.2 : ℂ) +
        ((bbSignDiff p q / 2 : ℝ) : ℂ) *
          (neumannMode (Int.natAbs ((p : ℤ) - q)) x.2 : ℂ) := by
    exact_mod_cast dirichletMode_mul_dirichletMode p q x.2
  linear_combination (UnitAddTorus.mFourier n₁ x.1 * UnitAddTorus.mFourier n₂ x.1) * hv

/-- Closed-form product rule for two strip Neumann modes. -/
theorem stripNeumannMode_mul_stripNeumannMode {k : ℕ} (n₁ n₂ : Fin k → ℤ) (p q : ℕ)
    (x : StripDomain k) :
    stripNeumannMode n₁ p x * stripNeumannMode n₂ q x =
      ((ccSignPlus p q / 2 : ℝ) : ℂ) * stripNeumannMode (n₁ + n₂) (p + q) x +
        ((ccSignDiff p q / 2 : ℝ) : ℂ) *
          stripNeumannMode (n₁ + n₂) (Int.natAbs ((p : ℤ) - q)) x := by
  simp only [stripNeumannMode_def, UnitAddTorus.mFourier_add]
  have hv : ((neumannMode p x.2 : ℂ) * (neumannMode q x.2 : ℂ)) =
      ((ccSignPlus p q / 2 : ℝ) : ℂ) * (neumannMode (p + q) x.2 : ℂ) +
        ((ccSignDiff p q / 2 : ℝ) : ℂ) *
          (neumannMode (Int.natAbs ((p : ℤ) - q)) x.2 : ℂ) := by
    exact_mod_cast neumannMode_mul_neumannMode p q x.2
  linear_combination (UnitAddTorus.mFourier n₁ x.1 * UnitAddTorus.mFourier n₂ x.1) * hv

/-! ### Section 4: Modal Series and Wiener-Algebra $\ell^1$ Convolution Bounds -/

/-- Evaluation of a Dirichlet modal series $\sum_{\eta} a(\eta) E_{\eta}^D(x)$ on the strip. -/
noncomputable def dirichletSeries {k : ℕ} (a : DirichletMode k → ℂ) (x : StripDomain k) : ℂ :=
  ∑' η : DirichletMode k, a η * stripDirichletMode η.1 η.2.1 x

theorem dirichletSeries_def {k : ℕ} (a : DirichletMode k → ℂ) (x : StripDomain k) :
    dirichletSeries a x = ∑' η : DirichletMode k, a η * stripDirichletMode η.1 η.2.1 x := by
  rfl

/-- Evaluation of a Neumann modal series $\sum_{\mu} b(\mu) E_{\mu}^N(x)$ on the strip. -/
noncomputable def neumannSeries {k : ℕ} (b : NeumannMode k → ℂ) (x : StripDomain k) : ℂ :=
  ∑' μ : NeumannMode k, b μ * stripNeumannMode μ.1 μ.2 x

theorem neumannSeries_def {k : ℕ} (b : NeumannMode k → ℂ) (x : StripDomain k) :
    neumannSeries b x = ∑' μ : NeumannMode k, b μ * stripNeumannMode μ.1 μ.2 x := by
  rfl

/-- Term-by-term recovery of Dirichlet modal coefficients from `dirichletSeries`. -/
theorem dirichletCoeff_dirichletSeries {k : ℕ} {a : DirichletMode k → ℂ}
    (ha : Summable (fun η : DirichletMode k ↦ ‖a η‖)) (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) :
    dirichletCoeff (dirichletSeries a) n q = a (n, ⟨q, hq⟩) :=
  dirichletCoeff_tsum_dirichlet ha n hq

/-- Term-by-term recovery of normalized Neumann modal coefficients from `neumannSeries`. -/
theorem neumannCoeff_neumannSeries {k : ℕ} {b : NeumannMode k → ℂ}
    (hb : Summable (fun μ : NeumannMode k ↦ ‖b μ‖)) (n : Fin k → ℤ) (q : ℕ) :
    neumannCoeff (neumannSeries b) n q = b (n, q) :=
  neumannCoeff_tsum_neumann hb n q

private lemma integrable_const_mul_mode {k : ℕ} (c : ℂ) {f : StripDomain k → ℂ}
    (hf_cont : Continuous f) (hf_le : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x ↦ c * f x) (stripMeasure k) := by
  refine Integrable.of_bound (continuous_const.mul hf_cont).aestronglyMeasurable ‖c‖
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  calc ‖c‖ * ‖f x‖ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left (hf_le x) (norm_nonneg _)
    _ = ‖c‖ := mul_one _

private lemma summable_norm_mul_unit {α : Type*} {a : α → ℂ}
    (ha : Summable (fun i : α ↦ ‖a i‖)) {u : α → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) :
    Summable (fun i : α ↦ ‖a i * u i‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ha
  rw [norm_mul]
  calc ‖a i‖ * ‖u i‖ ≤ ‖a i‖ * 1 := mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
    _ = ‖a i‖ := mul_one _

private lemma summable_of_tsum_enorm_ne_top {ι : Type*} {f : ι → ℂ}
    (h : (∑' i : ι, ‖f i‖ₑ) ≠ ⊤) : Summable f := by
  have hnn : Summable (fun i : ι ↦ ‖f i‖₊) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [← eNorm_eq_nnNorm] using h)
  exact Summable.of_norm (by simpa only [coe_nnNorm] using NNReal.summable_coe.mpr hnn)

private lemma stripIntegral_double_tsum_mul_star {k : ℕ} {α β : Type*}
    [Countable α] [Countable β]
    {a : α → ℂ} (ha : Summable (fun i : α ↦ ‖a i‖))
    {b : β → ℂ} (hb : Summable (fun j : β ↦ ‖b j‖))
    {φ : α → StripDomain k → ℂ} (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_le : ∀ i x, ‖φ i x‖ ≤ 1)
    {χ : β → StripDomain k → ℂ} (hχ_cont : ∀ j, Continuous (χ j))
    (hχ_le : ∀ j x, ‖χ j x‖ ≤ 1)
    {ψ : StripDomain k → ℂ} (hψ_cont : Continuous ψ) (hψ_le : ∀ x, ‖ψ x‖ ≤ 1) :
    stripIntegral (fun x ↦
        (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x) * star (ψ x)) =
      ∑' p : α × β, a p.1 * b p.2 *
        stripIntegral (fun x ↦ φ p.1 x * χ p.2 x * star (ψ x)) := by
  have hprod_sum : Summable (fun p : α × β ↦ ‖a p.1 * b p.2‖) := by
    simp_rw [norm_mul]
    exact ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hmul_eq : (fun x : StripDomain k ↦
      (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x) * star (ψ x)) =
      fun x ↦ ∑' p : α × β, a p.1 * b p.2 * (φ p.1 x * χ p.2 x * star (ψ x)) := by
    ext x
    have hsum1 := summable_norm_mul_unit ha (fun i ↦ hφ_le i x)
    have hsum2 := summable_norm_mul_unit hb (fun j ↦ hχ_le j x)
    have hprod_pt : Summable (fun p : α × β ↦ (a p.1 * φ p.1 x) * (b p.2 * χ p.2 x)) := by
      refine Summable.of_norm ?_
      have heq : (fun p : α × β ↦ ‖(a p.1 * φ p.1 x) * (b p.2 * χ p.2 x)‖) =
          fun p ↦ ‖a p.1 * φ p.1 x‖ * ‖b p.2 * χ p.2 x‖ := funext fun _ ↦ norm_mul _ _
      rw [heq]
      exact hsum1.mul_of_nonneg hsum2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    rw [tsum_mul_tsum_of_summable_norm hsum1 hsum2, ← hprod_pt.tsum_mul_right (star (ψ x))]
    exact tsum_congr fun p ↦ by ring
  rw [stripIntegral_def, hmul_eq]
  have hmeas : ∀ p : α × β,
      AEStronglyMeasurable (fun x ↦ a p.1 * b p.2 * (φ p.1 x * χ p.2 x * star (ψ x)))
        (stripMeasure k) := fun p ↦
    (continuous_const.mul
      (((hφ_cont p.1).mul (hχ_cont p.2)).mul (continuous_star.comp hψ_cont))).aestronglyMeasurable
  have hbound : ∀ (p : α × β) (x : StripDomain k),
      ‖a p.1 * b p.2 * (φ p.1 x * χ p.2 x * star (ψ x))‖ ≤ ‖a p.1 * b p.2‖ := fun p x ↦ by
    have h1 := hφ_le p.1 x; have h2 := hχ_le p.2 x; have h3 := hψ_le x
    calc ‖a p.1 * b p.2 * (φ p.1 x * χ p.2 x * star (ψ x))‖
      _ = ‖a p.1 * b p.2‖ * (‖φ p.1 x‖ * ‖χ p.2 x‖ * ‖ψ x‖) := by
          simp only [norm_mul, norm_star]
      _ ≤ ‖a p.1 * b p.2‖ * (1 * 1 * 1) := by gcongr
      _ = ‖a p.1 * b p.2‖ := by ring
  have hlint : (∑' p : α × β,
      ∫⁻ x, ‖a p.1 * b p.2 * (φ p.1 x * χ p.2 x * star (ψ x))‖ₑ ∂(stripMeasure k)) ≠ ⊤ := by
    have hle : ∀ p : α × β,
        ∫⁻ x, ‖a p.1 * b p.2 * (φ p.1 x * χ p.2 x * star (ψ x))‖ₑ ∂(stripMeasure k) ≤
          ‖a p.1 * b p.2‖ₑ * 2 := fun p ↦ by
      calc ∫⁻ x, ‖a p.1 * b p.2 * (φ p.1 x * χ p.2 x * star (ψ x))‖ₑ ∂(stripMeasure k)
        _ ≤ ∫⁻ _x, ‖a p.1 * b p.2‖ₑ ∂(stripMeasure k) := by
            refine lintegral_mono fun x ↦ ?_
            simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hbound p x)
        _ = ‖a p.1 * b p.2‖ₑ * stripMeasure k Set.univ := lintegral_const _
        _ = ‖a p.1 * b p.2‖ₑ * 2 := by rw [stripMeasure_univ]
    have hsum_le : (∑' p : α × β,
        ∫⁻ x, ‖a p.1 * b p.2 * (φ p.1 x * χ p.2 x * star (ψ x))‖ₑ ∂(stripMeasure k)) ≤
        (∑' p : α × β, ‖a p.1 * b p.2‖ₑ) * 2 := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle
    have hfin : (∑' p : α × β, ‖a p.1 * b p.2‖ₑ) ≠ ⊤ :=
      ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hprod_sum)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin (by simp)) hsum_le
  rw [MeasureTheory.integral_tsum hmeas hlint]
  refine tsum_congr fun p ↦ ?_
  have hre : (fun x ↦ a p.1 * b p.2 * (φ p.1 x * χ p.2 x * star (ψ x))) =
      fun x ↦ (a p.1 * b p.2) • (φ p.1 x * χ p.2 x * star (ψ x)) := by
    ext x; simp [smul_eq_mul]
  rw [hre, MeasureTheory.integral_smul, smul_eq_mul, ← stripIntegral_def]

private lemma tsum_prod_enorm_eq {α β : Type*} (a : α → ℂ) (b : β → ℂ) :
    (∑' p : α × β, ‖a p.1‖ₑ * ‖b p.2‖ₑ) = (∑' i : α, ‖a i‖ₑ) * (∑' j : β, ‖b j‖ₑ) := by
  rw [tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

private lemma wiener_product_bundle {k : ℕ} {α β γ : Type*} [Countable α] [Countable β]
    {a : α → ℂ} (ha : Summable (fun i : α ↦ ‖a i‖))
    {b : β → ℂ} (hb : Summable (fun j : β ↦ ‖b j‖))
    {φ : α → StripDomain k → ℂ} (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_le : ∀ i x, ‖φ i x‖ ≤ 1)
    {χ : β → StripDomain k → ℂ} (hχ_cont : ∀ j, Continuous (χ j))
    (hχ_le : ∀ j x, ‖χ j x‖ ≤ 1)
    {ψ : γ → StripDomain k → ℂ} (hψ_cont : ∀ ζ, Continuous (ψ ζ))
    (hψ_le : ∀ ζ x, ‖ψ ζ x‖ ≤ 1)
    (w : γ → ℂ) (coeff : (StripDomain k → ℂ) → γ → ℂ)
    (hcoeff_def : ∀ f ζ, coeff f ζ = w ζ * stripIntegral (fun x ↦ f x * star (ψ ζ x)))
    {T : α × β → γ → ℂ} {K : α × β → γ → ℝ≥0∞}
    (hTK : ∀ (p : α × β) (ζ : γ), ‖T p ζ‖ₑ ≤ K p ζ)
    (hK_sum : ∀ p : α × β, (∑' ζ : γ, K p ζ) ≤ 1)
    (hcoeff_pair : ∀ (p : α × β) (ζ : γ), coeff (fun x ↦ φ p.1 x * χ p.2 x) ζ = T p ζ)
    (hdecomp : ∀ (p : α × β) (x : StripDomain k),
      φ p.1 x * χ p.2 x = ∑' ζ : γ, T p ζ * ψ ζ x) :
    (Summable (fun ζ : γ ↦
        ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖) ∧
      (∑' ζ : γ,
        ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖) ≤
        (∑' i : α, ‖a i‖) * (∑' j : β, ‖b j‖)) ∧
    ∀ x : StripDomain k,
      (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x) =
        ∑' ζ : γ, coeff (fun y ↦ (∑' i : α, a i * φ i y) * (∑' j : β, b j * χ j y)) ζ *
          ψ ζ x := by
  have ha_nn : Summable (fun i : α ↦ ‖a i‖₊) := NNReal.summable_coe.mp ha
  have hb_nn : Summable (fun j : β ↦ ‖b j‖₊) := NNReal.summable_coe.mp hb
  have hfin_a : (∑' i : α, ‖a i‖ₑ) ≠ ⊤ := ENNReal.tsum_coe_ne_top_iff_summable.mpr ha_nn
  have hfin_b : (∑' j : β, ‖b j‖ₑ) ≠ ⊤ := ENNReal.tsum_coe_ne_top_iff_summable.mpr hb_nn
  have hc : ∀ ζ : γ,
      coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ =
        ∑' p : α × β, a p.1 * b p.2 * T p ζ := fun ζ ↦ by
    rw [hcoeff_def, stripIntegral_double_tsum_mul_star ha hb hφ_cont hφ_le hχ_cont hχ_le
      (hψ_cont ζ) (hψ_le ζ)]
    have hsum_raw : Summable (fun p : α × β ↦
        a p.1 * b p.2 * stripIntegral (fun x ↦ φ p.1 x * χ p.2 x * star (ψ ζ x))) := by
      refine Summable.of_norm_bounded
        ((ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left 2)
        fun p ↦ ?_
      rw [norm_mul, norm_mul, stripIntegral_def]
      have hbi : ‖∫ x, φ p.1 x * χ p.2 x * star (ψ ζ x) ∂(stripMeasure k)‖ ≤ 2 := by
        calc ‖∫ x, φ p.1 x * χ p.2 x * star (ψ ζ x) ∂(stripMeasure k)‖
          _ ≤ ∫ x, ‖φ p.1 x * χ p.2 x * star (ψ ζ x)‖ ∂(stripMeasure k) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _x, (1 : ℝ) ∂(stripMeasure k) := by
              refine MeasureTheory.integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const 1)
                (Filter.Eventually.of_forall fun x ↦ ?_)
              dsimp only
              rw [norm_mul, norm_mul, norm_star]
              have h1 := hφ_le p.1 x; have h2 := hχ_le p.2 x; have h3 := hψ_le ζ x
              calc ‖φ p.1 x‖ * ‖χ p.2 x‖ * ‖ψ ζ x‖ ≤ 1 * 1 * 1 := by gcongr
                _ = 1 := by ring
          _ = 2 := by
              rw [MeasureTheory.integral_const, smul_eq_mul, mul_one,
                Measure.real, stripMeasure_univ]
              norm_num
      calc ‖a p.1‖ * ‖b p.2‖ * ‖∫ x, φ p.1 x * χ p.2 x * star (ψ ζ x) ∂(stripMeasure k)‖
        _ ≤ ‖a p.1‖ * ‖b p.2‖ * 2 :=
            mul_le_mul_of_nonneg_left hbi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = 2 * (‖a p.1‖ * ‖b p.2‖) := by ring
    rw [← hsum_raw.tsum_mul_left (w ζ)]
    refine tsum_congr fun p ↦ ?_
    rw [← hcoeff_pair p ζ, hcoeff_def]
    ring
  have hl1 : Summable (fun ζ : γ ↦
        ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖) ∧
      (∑' ζ : γ,
        ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖) ≤
        (∑' i : α, ‖a i‖) * (∑' j : β, ‖b j‖) := by
    have hbound_en : (∑' ζ : γ,
        ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖ₑ) ≤
        (∑' i : α, ‖a i‖ₑ) * (∑' j : β, ‖b j‖ₑ) := by
      have hstep : ∀ ζ : γ,
          ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖ₑ ≤
            ∑' p : α × β, ‖a p.1‖ₑ * ‖b p.2‖ₑ * K p ζ := fun ζ ↦ by
        rw [hc ζ]
        calc ‖∑' p : α × β, a p.1 * b p.2 * T p ζ‖ₑ
          _ ≤ ∑' p : α × β, ‖a p.1 * b p.2 * T p ζ‖ₑ := eNorm_tsum_le_tsum_eNorm
          _ ≤ ∑' p : α × β, ‖a p.1‖ₑ * ‖b p.2‖ₑ * K p ζ := by
              refine tsum_le_tsum fun p ↦ ?_
              rw [eNorm_mul, eNorm_mul]
              gcongr; exact hTK p ζ
      calc (∑' ζ : γ,
            ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖ₑ)
        _ ≤ ∑' ζ : γ, ∑' p : α × β, ‖a p.1‖ₑ * ‖b p.2‖ₑ * K p ζ := tsum_le_tsum hstep
        _ = ∑' p : α × β, ∑' ζ : γ, ‖a p.1‖ₑ * ‖b p.2‖ₑ * K p ζ := tsum_comm
        _ = ∑' p : α × β, (‖a p.1‖ₑ * ‖b p.2‖ₑ) * (∑' ζ : γ, K p ζ) :=
            tsum_congr fun p ↦ ENNReal.tsum_mul_left
        _ ≤ ∑' p : α × β, (‖a p.1‖ₑ * ‖b p.2‖ₑ) * 1 :=
            tsum_le_tsum fun p ↦ by gcongr; exact hK_sum p
        _ = (∑' i : α, ‖a i‖ₑ) * (∑' j : β, ‖b j‖ₑ) := by
            simp_rw [mul_one]; exact tsum_prod_enorm_eq a b
    have hfin_c : (∑' ζ : γ,
        ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖ₑ) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin_a hfin_b) hbound_en
    have hc_nn : Summable (fun ζ : γ ↦
        ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖₊) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hfin_c
    refine ⟨NNReal.summable_coe.mpr hc_nn, ?_⟩
    have hreal : ((∑' ζ : γ,
        ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖₊ : ℝ≥0) : ℝ≥0∞) ≤
        ((∑' i : α, ‖a i‖₊ : ℝ≥0) : ℝ≥0∞) * ((∑' j : β, ‖b j‖₊ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_tsum hc_nn, ENNReal.coe_tsum ha_nn, ENNReal.coe_tsum hb_nn]
      simpa only [← eNorm_eq_nnNorm] using hbound_en
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe] at hreal
    have hcast : ((∑' ζ : γ,
        ‖coeff (fun x ↦ (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) ζ‖₊ : ℝ≥0) : ℝ) ≤
        (((∑' i : α, ‖a i‖₊) * (∑' j : β, ‖b j‖₊) : ℝ≥0) : ℝ) := by exact_mod_cast hreal
    simpa only [NNReal.coe_mul, NNReal.coe_tsum, coe_nnNorm] using hcast
  refine ⟨hl1, fun x ↦ ?_⟩
  have hsum1 := summable_norm_mul_unit ha (fun i ↦ hφ_le i x)
  have hsum2 := summable_norm_mul_unit hb (fun j ↦ hχ_le j x)
  have hψ_en : ∀ ζ : γ, ‖ψ ζ x‖ₑ ≤ 1 := fun ζ ↦ by
    simpa only [← ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hψ_le ζ x)
  have hsum_dbl : Summable (Function.uncurry
      (fun (p : α × β) (ζ : γ) ↦ a p.1 * b p.2 * T p ζ * ψ ζ x)) := by
    refine summable_of_tsum_enorm_ne_top ?_
    have hle : (∑' q : (α × β) × γ,
        ‖Function.uncurry (fun (p : α × β) (ζ : γ) ↦ a p.1 * b p.2 * T p ζ * ψ ζ x) q‖ₑ) ≤
        (∑' i : α, ‖a i‖ₑ) * (∑' j : β, ‖b j‖ₑ) := by
      rw [tsum_prod']
      calc (∑' p : α × β, ∑' ζ : γ, ‖a p.1 * b p.2 * T p ζ * ψ ζ x‖ₑ)
        _ ≤ ∑' p : α × β, ∑' ζ : γ, ‖a p.1‖ₑ * ‖b p.2‖ₑ * K p ζ := by
            refine tsum_le_tsum fun p ↦ tsum_le_tsum fun ζ ↦ ?_
            rw [eNorm_mul, eNorm_mul, eNorm_mul]
            calc ‖a p.1‖ₑ * ‖b p.2‖ₑ * ‖T p ζ‖ₑ * ‖ψ ζ x‖ₑ
              _ ≤ ‖a p.1‖ₑ * ‖b p.2‖ₑ * K p ζ * 1 := by
                  gcongr
                  · exact hTK p ζ
                  · exact hψ_en ζ
              _ = ‖a p.1‖ₑ * ‖b p.2‖ₑ * K p ζ := mul_one _
        _ = ∑' p : α × β, (‖a p.1‖ₑ * ‖b p.2‖ₑ) * (∑' ζ : γ, K p ζ) :=
            tsum_congr fun p ↦ ENNReal.tsum_mul_left
        _ ≤ ∑' p : α × β, (‖a p.1‖ₑ * ‖b p.2‖ₑ) * 1 :=
            tsum_le_tsum fun p ↦ by gcongr; exact hK_sum p
        _ = (∑' i : α, ‖a i‖ₑ) * (∑' j : β, ‖b j‖ₑ) := by
            simp_rw [mul_one]; exact tsum_prod_enorm_eq a b
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin_a hfin_b) hle
  have hsum_row : ∀ p : α × β, Summable (fun ζ : γ ↦ T p ζ * ψ ζ x) := fun p ↦ by
    refine summable_of_tsum_enorm_ne_top ?_
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (tsum_le_tsum fun ζ ↦ ?_) (hK_sum p))
    rw [eNorm_mul]
    calc ‖T p ζ‖ₑ * ‖ψ ζ x‖ₑ ≤ K p ζ * 1 := by
          gcongr
          · exact hTK p ζ
          · exact hψ_en ζ
      _ = K p ζ := mul_one _
  have hsum_col : ∀ ζ : γ, Summable (fun p : α × β ↦ a p.1 * b p.2 * T p ζ) := fun ζ ↦ by
    refine summable_of_tsum_enorm_ne_top ?_
    have hle : (∑' p : α × β, ‖a p.1 * b p.2 * T p ζ‖ₑ) ≤
        (∑' i : α, ‖a i‖ₑ) * (∑' j : β, ‖b j‖ₑ) := by
      calc (∑' p : α × β, ‖a p.1 * b p.2 * T p ζ‖ₑ)
        _ ≤ ∑' p : α × β, ‖a p.1‖ₑ * ‖b p.2‖ₑ * 1 := by
            refine tsum_le_tsum fun p ↦ ?_
            rw [eNorm_mul, eNorm_mul]
            gcongr
            exact le_trans (hTK p ζ) (le_trans (le_tsum (K p) ζ) (hK_sum p))
        _ = (∑' i : α, ‖a i‖ₑ) * (∑' j : β, ‖b j‖ₑ) := by
            simp_rw [mul_one]; exact tsum_prod_enorm_eq a b
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin_a hfin_b) hle
  rw [tsum_mul_tsum_of_summable_norm hsum1 hsum2]
  have h1 : (∑' p : α × β, (a p.1 * φ p.1 x) * (b p.2 * χ p.2 x)) =
      ∑' p : α × β, ∑' ζ : γ, a p.1 * b p.2 * T p ζ * ψ ζ x := by
    refine tsum_congr fun p ↦ ?_
    have hmul : (a p.1 * φ p.1 x) * (b p.2 * χ p.2 x) = a p.1 * b p.2 * (φ p.1 x * χ p.2 x) := by
      ring
    rw [hmul, hdecomp p x, ← (hsum_row p).tsum_mul_left (a p.1 * b p.2)]
    exact tsum_congr fun ζ ↦ by ring
  rw [h1, ← hsum_dbl.tsum_comm]
  refine tsum_congr fun ζ ↦ ?_
  rw [(hsum_col ζ).tsum_mul_right (ψ ζ x), hc ζ]

private lemma dirichletCoeff_stripDirichletMode_all {k : ℕ} (m n : Fin k → ℤ) (r : ℕ)
    {q : ℕ} (hq : 0 < q) :
    dirichletCoeff (stripDirichletMode m r) n q = if m = n ∧ r = q then 1 else 0 := by
  by_cases hr : r = 0
  · subst hr
    have hzero : stripDirichletMode m 0 = (0 : StripDomain k → ℂ) := by
      ext x; simp [stripDirichletMode_def, dirichletMode_zero]
    rw [hzero, dirichletCoeff_zero]
    have hne : (0 : ℕ) ≠ q := hq.ne
    simp [hne]
  · exact dirichletCoeff_stripDirichletMode m n (Nat.pos_of_ne_zero hr) hq

private lemma enorm_div_two_of_abs_one (s : ℝ) (hs : |s| = 1) :
    ‖((s / 2 : ℝ) : ℂ)‖ₑ = (2 : ℝ≥0∞)⁻¹ := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_div, hs, abs_two,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, one_div]

private lemma tsum_ite_half_add_half {γ : Type*} (P Q : γ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hP : ∀ x y, P x → P y → x = y) (hQ : ∀ x y, Q x → Q y → x = y) :
    (∑' ζ : γ, ((if P ζ then (2 : ℝ≥0∞)⁻¹ else 0) + (if Q ζ then (2 : ℝ≥0∞)⁻¹ else 0))) ≤ 1 := by
  classical
  rw [tsum_add]
  have hle : ∀ (R : γ → Prop) [DecidablePred R], (∀ x y, R x → R y → x = y) →
      (∑' ζ : γ, if R ζ then (2 : ℝ≥0∞)⁻¹ else 0) ≤ (2 : ℝ≥0∞)⁻¹ := fun R _ hR ↦ by
    by_cases hex : ∃ ζ₀, R ζ₀
    · rcases hex with ⟨ζ₀, hζ₀⟩
      have heq : (fun ζ : γ ↦ if R ζ then (2 : ℝ≥0∞)⁻¹ else 0) =
          fun ζ ↦ if ζ = ζ₀ then (2 : ℝ≥0∞)⁻¹ else 0 := by
        ext ζ
        by_cases h : ζ = ζ₀
        · subst h; simp [hζ₀]
        · have hnr : ¬R ζ := fun hr ↦ h (hR ζ ζ₀ hr hζ₀)
          simp [h, hnr]
      rw [heq, tsum_ite_eq]
    · push Not at hex; simp [hex]
  calc (∑' ζ : γ, if P ζ then (2 : ℝ≥0∞)⁻¹ else 0) +
        (∑' ζ : γ, if Q ζ then (2 : ℝ≥0∞)⁻¹ else 0)
    _ ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := add_le_add (hle P hP) (hle Q hQ)
    _ = 1 := ENNReal.inv_two_add_inv_two

private lemma tsum_ite_subsingleton_eq {γ : Type*} (P : γ → Prop) [DecidablePred P]
    (f : γ → ℂ) (ζ₀ : γ) (hiff : ∀ ζ, P ζ ↔ ζ = ζ₀) :
    (∑' ζ : γ, (if P ζ then (1 : ℂ) else 0) * f ζ) = f ζ₀ ∧
      Summable (fun ζ : γ ↦ (if P ζ then (1 : ℂ) else 0) * f ζ) := by
  classical
  have heq : (fun ζ : γ ↦ (if P ζ then (1 : ℂ) else 0) * f ζ) =
      fun ζ ↦ if ζ = ζ₀ then f ζ₀ else 0 := by
    ext ζ
    by_cases h : ζ = ζ₀
    · subst h; simp [(hiff ζ).mpr rfl]
    · have hnp : ¬P ζ := fun hp ↦ h ((hiff ζ).mp hp)
      simp [h, hnp]
  rw [heq]
  exact ⟨tsum_ite_eq ζ₀ _, (hasSum_ite_eq ζ₀ (f ζ₀)).summable⟩

private lemma dirichlet_neumann_bundle {k : ℕ}
    {a : DirichletMode k → ℂ} (ha : Summable (fun η : DirichletMode k ↦ ‖a η‖))
    {b : NeumannMode k → ℂ} (hb : Summable (fun μ : NeumannMode k ↦ ‖b μ‖)) :
    (Summable (fun η : DirichletMode k ↦
        ‖dirichletCoeff (fun x ↦ dirichletSeries a x * neumannSeries b x) η.1 η.2.1‖) ∧
      (∑' η : DirichletMode k,
        ‖dirichletCoeff (fun x ↦ dirichletSeries a x * neumannSeries b x) η.1 η.2.1‖) ≤
        (∑' η : DirichletMode k, ‖a η‖) * (∑' μ : NeumannMode k, ‖b μ‖)) ∧
    ∀ x : StripDomain k,
      dirichletSeries a x * neumannSeries b x =
        dirichletSeries (fun η ↦
          dirichletCoeff (fun y ↦ dirichletSeries a y * neumannSeries b y) η.1 η.2.1) x := by
  classical
  let T : DirichletMode k × NeumannMode k → DirichletMode k → ℂ := fun p ζ ↦
    ((bcSignPlus p.1.2.1 p.2.2 / 2 : ℝ) : ℂ) *
        (if p.1.1 + p.2.1 = ζ.1 ∧ p.1.2.1 + p.2.2 = ζ.2.1 then 1 else 0) +
      ((bcSignDiff p.1.2.1 p.2.2 / 2 : ℝ) : ℂ) *
        (if p.1.1 + p.2.1 = ζ.1 ∧ Int.natAbs ((p.1.2.1 : ℤ) - p.2.2) = ζ.2.1 then 1 else 0)
  let K : DirichletMode k × NeumannMode k → DirichletMode k → ℝ≥0∞ := fun p ζ ↦
    (if p.1.1 + p.2.1 = ζ.1 ∧ p.1.2.1 + p.2.2 = ζ.2.1 then (2 : ℝ≥0∞)⁻¹ else 0) +
      (if p.1.1 + p.2.1 = ζ.1 ∧ Int.natAbs ((p.1.2.1 : ℤ) - p.2.2) = ζ.2.1
        then (2 : ℝ≥0∞)⁻¹ else 0)
  have hbundle := wiener_product_bundle ha hb
    (fun η ↦ continuous_stripDirichletMode η.1 η.2.1)
    (fun η x ↦ norm_stripDirichletMode_le_one η.1 η.2.1 x)
    (fun μ ↦ continuous_stripNeumannMode μ.1 μ.2)
    (fun μ x ↦ norm_stripNeumannMode_le_one μ.1 μ.2 x)
    (fun ζ ↦ continuous_stripDirichletMode ζ.1 ζ.2.1)
    (fun ζ x ↦ norm_stripDirichletMode_le_one ζ.1 ζ.2.1 x)
    (fun _ ↦ 1) (fun f ζ ↦ dirichletCoeff f ζ.1 ζ.2.1)
    (fun f ζ ↦ by rw [dirichletCoeff_def, one_mul])
    (T := T) (K := K)
    (fun p ζ ↦ by
      refine le_trans (eNorm_add_le _ _) (add_le_add ?_ ?_)
      · rw [eNorm_mul, enorm_div_two_of_abs_one _ (abs_bcSignPlus _ _)]; split_ifs <;> simp
      · rw [eNorm_mul, enorm_div_two_of_abs_one _ (abs_bcSignDiff _ _)]; split_ifs <;> simp)
    (fun p ↦ tsum_ite_half_add_half
      (fun ζ : DirichletMode k ↦ p.1.1 + p.2.1 = ζ.1 ∧ p.1.2.1 + p.2.2 = ζ.2.1)
      (fun ζ : DirichletMode k ↦
        p.1.1 + p.2.1 = ζ.1 ∧ Int.natAbs ((p.1.2.1 : ℤ) - p.2.2) = ζ.2.1)
      (by rintro ⟨n₁, ⟨q₁, hq₁⟩⟩ ⟨n₂, ⟨q₂, hq₂⟩⟩ ⟨hn₁, hq₁'⟩ ⟨hn₂, hq₂'⟩
          exact Prod.ext (hn₁.symm.trans hn₂) (Subtype.ext (hq₁'.symm.trans hq₂')))
      (by rintro ⟨n₁, ⟨q₁, hq₁⟩⟩ ⟨n₂, ⟨q₂, hq₂⟩⟩ ⟨hn₁, hq₁'⟩ ⟨hn₂, hq₂'⟩
          exact Prod.ext (hn₁.symm.trans hn₂) (Subtype.ext (hq₁'.symm.trans hq₂'))))
    (fun p ζ ↦ by
      have hfun : (fun x : StripDomain k ↦
          stripDirichletMode p.1.1 p.1.2.1 x * stripNeumannMode p.2.1 p.2.2 x) =
          fun x ↦
            ((bcSignPlus p.1.2.1 p.2.2 / 2 : ℝ) : ℂ) *
              stripDirichletMode (p.1.1 + p.2.1) (p.1.2.1 + p.2.2) x +
            ((bcSignDiff p.1.2.1 p.2.2 / 2 : ℝ) : ℂ) *
              stripDirichletMode (p.1.1 + p.2.1) (Int.natAbs ((p.1.2.1 : ℤ) - p.2.2)) x :=
        funext fun x ↦ stripDirichletMode_mul_stripNeumannMode p.1.1 p.2.1 p.1.2.1 p.2.2 x
      rw [hfun,
        dirichletCoeff_add
          (integrable_const_mul_mode _ (continuous_stripDirichletMode _ _)
            (norm_stripDirichletMode_le_one _ _))
          (integrable_const_mul_mode _ (continuous_stripDirichletMode _ _)
            (norm_stripDirichletMode_le_one _ _)),
        dirichletCoeff_smul, dirichletCoeff_smul,
        dirichletCoeff_stripDirichletMode_all _ _ _ ζ.2.2,
        dirichletCoeff_stripDirichletMode_all _ _ _ ζ.2.2])
    (fun p y ↦ by
      rw [stripDirichletMode_mul_stripNeumannMode]
      have hsplit : (fun ζ : DirichletMode k ↦ T p ζ * stripDirichletMode ζ.1 ζ.2.1 y) =
          fun ζ ↦
            ((bcSignPlus p.1.2.1 p.2.2 / 2 : ℝ) : ℂ) *
              ((if p.1.1 + p.2.1 = ζ.1 ∧ p.1.2.1 + p.2.2 = ζ.2.1 then (1 : ℂ) else 0) *
                stripDirichletMode ζ.1 ζ.2.1 y) +
            ((bcSignDiff p.1.2.1 p.2.2 / 2 : ℝ) : ℂ) *
              ((if p.1.1 + p.2.1 = ζ.1 ∧ Int.natAbs ((p.1.2.1 : ℤ) - p.2.2) = ζ.2.1
                then (1 : ℂ) else 0) * stripDirichletMode ζ.1 ζ.2.1 y) :=
        funext fun ζ ↦ by dsimp only [T]; ring
      rw [hsplit]
      let ζ₁ : DirichletMode k := (p.1.1 + p.2.1, ⟨p.1.2.1 + p.2.2, Nat.add_pos_left p.1.2.2 _⟩)
      have h1 := tsum_ite_subsingleton_eq
        (fun ζ : DirichletMode k ↦ p.1.1 + p.2.1 = ζ.1 ∧ p.1.2.1 + p.2.2 = ζ.2.1)
        (fun ζ ↦ stripDirichletMode ζ.1 ζ.2.1 y) ζ₁ (fun ζ ↦ by
          constructor
          · rintro ⟨h1, h2⟩; rcases ζ with ⟨n', ⟨q', hq'⟩⟩
            simp only at h1 h2; subst h1; subst h2; rfl
          · intro h; subst h; exact ⟨rfl, rfl⟩)
      by_cases hdiff : 0 < Int.natAbs ((p.1.2.1 : ℤ) - p.2.2)
      · let ζ₂ : DirichletMode k :=
          (p.1.1 + p.2.1, ⟨Int.natAbs ((p.1.2.1 : ℤ) - p.2.2), hdiff⟩)
        have h2 := tsum_ite_subsingleton_eq
          (fun ζ : DirichletMode k ↦
            p.1.1 + p.2.1 = ζ.1 ∧ Int.natAbs ((p.1.2.1 : ℤ) - p.2.2) = ζ.2.1)
          (fun ζ ↦ stripDirichletMode ζ.1 ζ.2.1 y) ζ₂ (fun ζ ↦ by
            constructor
            · rintro ⟨h1, h2⟩; rcases ζ with ⟨n', ⟨q', hq'⟩⟩
              simp only at h1 h2; subst h1; subst h2; rfl
            · intro h; subst h; exact ⟨rfl, rfl⟩)
        rw [(h1.2.mul_left _).tsum_add (h2.2.mul_left _), h1.2.tsum_mul_left, h2.2.tsum_mul_left,
          h1.1, h2.1]
      · have hzero : Int.natAbs ((p.1.2.1 : ℤ) - p.2.2) = 0 := Nat.eq_zero_of_not_pos hdiff
        have h2 : (fun ζ : DirichletMode k ↦
            ((bcSignDiff p.1.2.1 p.2.2 / 2 : ℝ) : ℂ) *
              ((if p.1.1 + p.2.1 = ζ.1 ∧ Int.natAbs ((p.1.2.1 : ℤ) - p.2.2) = ζ.2.1
                then (1 : ℂ) else 0) * stripDirichletMode ζ.1 ζ.2.1 y)) = fun _ ↦ 0 := by
          ext ζ
          have hne : Int.natAbs ((p.1.2.1 : ℤ) - p.2.2) ≠ ζ.2.1 := by rw [hzero]; exact ζ.2.2.ne
          simp [hne]
        rw [(h1.2.mul_left _).tsum_add (by rw [h2]; exact summable_zero),
          h1.2.tsum_mul_left, h1.1, h2, tsum_zero, add_zero, hzero]
        dsimp only [ζ₁]
        simp [stripDirichletMode_def, dirichletMode_zero])
  simpa only [dirichletSeries_def, neumannSeries_def] using hbundle

/-- The Dirichlet modal coefficients of the product of an absolutely summable Dirichlet series and
an absolutely summable Neumann series are absolutely summable. -/
theorem summable_norm_dirichletCoeff_mul {k : ℕ}
    {a : DirichletMode k → ℂ} (ha : Summable (fun η : DirichletMode k ↦ ‖a η‖))
    {b : NeumannMode k → ℂ} (hb : Summable (fun μ : NeumannMode k ↦ ‖b μ‖)) :
    Summable (fun η : DirichletMode k ↦
      ‖dirichletCoeff (fun x ↦ dirichletSeries a x * neumannSeries b x) η.1 η.2.1‖) :=
  (dirichlet_neumann_bundle ha hb).1.1

/-- Wiener-algebra $\ell^1$ convolution inequality for the product of a Dirichlet series and a
Neumann series. -/
theorem tsum_norm_dirichletCoeff_mul_le {k : ℕ}
    {a : DirichletMode k → ℂ} (ha : Summable (fun η : DirichletMode k ↦ ‖a η‖))
    {b : NeumannMode k → ℂ} (hb : Summable (fun μ : NeumannMode k ↦ ‖b μ‖)) :
    (∑' η : DirichletMode k,
        ‖dirichletCoeff (fun x ↦ dirichletSeries a x * neumannSeries b x) η.1 η.2.1‖) ≤
      (∑' η : DirichletMode k, ‖a η‖) * (∑' μ : NeumannMode k, ‖b μ‖) :=
  (dirichlet_neumann_bundle ha hb).1.2

/-- Pointwise Dirichlet series representation of the product of an absolutely summable Dirichlet
series and an absolutely summable Neumann series. -/
theorem dirichletSeries_mul_neumannSeries {k : ℕ}
    {a : DirichletMode k → ℂ} (ha : Summable (fun η : DirichletMode k ↦ ‖a η‖))
    {b : NeumannMode k → ℂ} (hb : Summable (fun μ : NeumannMode k ↦ ‖b μ‖))
    (x : StripDomain k) :
    dirichletSeries a x * neumannSeries b x =
      dirichletSeries (fun η ↦
        dirichletCoeff (fun y ↦ dirichletSeries a y * neumannSeries b y) η.1 η.2.1) x :=
  (dirichlet_neumann_bundle ha hb).2 x

private lemma neumann_product_bundle {k : ℕ} {α β : Type*} [Countable α] [Countable β]
    {a : α → ℂ} (ha : Summable (fun i : α ↦ ‖a i‖))
    {b : β → ℂ} (hb : Summable (fun j : β ↦ ‖b j‖))
    {φ : α → StripDomain k → ℂ} (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_le : ∀ i x, ‖φ i x‖ ≤ 1)
    {χ : β → StripDomain k → ℂ} (hχ_cont : ∀ j, Continuous (χ j))
    (hχ_le : ∀ j x, ‖χ j x‖ ≤ 1)
    (n₁ : α → Fin k → ℤ) (n₂ : β → Fin k → ℤ) (p₁ : α → ℕ) (p₂ : β → ℕ)
    (sPlus sDiff : ℕ → ℕ → ℝ)
    (hsPlus : ∀ p q, |sPlus p q| = 1) (hsDiff : ∀ p q, |sDiff p q| = 1)
    (hmul : ∀ (i : α) (j : β) (x : StripDomain k),
      φ i x * χ j x =
        ((sPlus (p₁ i) (p₂ j) / 2 : ℝ) : ℂ) *
            stripNeumannMode (n₁ i + n₂ j) (p₁ i + p₂ j) x +
          ((sDiff (p₁ i) (p₂ j) / 2 : ℝ) : ℂ) *
            stripNeumannMode (n₁ i + n₂ j) (Int.natAbs ((p₁ i : ℤ) - p₂ j)) x) :
    (Summable (fun μ : NeumannMode k ↦
        ‖neumannCoeff (fun x ↦
          (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) μ.1 μ.2‖) ∧
      (∑' μ : NeumannMode k,
        ‖neumannCoeff (fun x ↦
          (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x)) μ.1 μ.2‖) ≤
        (∑' i : α, ‖a i‖) * (∑' j : β, ‖b j‖)) ∧
    ∀ x : StripDomain k,
      (∑' i : α, a i * φ i x) * (∑' j : β, b j * χ j x) =
        neumannSeries (fun μ ↦
          neumannCoeff (fun y ↦
            (∑' i : α, a i * φ i y) * (∑' j : β, b j * χ j y)) μ.1 μ.2) x := by
  classical
  let T : α × β → NeumannMode k → ℂ := fun p μ ↦
    ((sPlus (p₁ p.1) (p₂ p.2) / 2 : ℝ) : ℂ) *
        (if n₁ p.1 + n₂ p.2 = μ.1 ∧ p₁ p.1 + p₂ p.2 = μ.2 then 1 else 0) +
      ((sDiff (p₁ p.1) (p₂ p.2) / 2 : ℝ) : ℂ) *
        (if n₁ p.1 + n₂ p.2 = μ.1 ∧ Int.natAbs ((p₁ p.1 : ℤ) - p₂ p.2) = μ.2 then 1 else 0)
  let K : α × β → NeumannMode k → ℝ≥0∞ := fun p μ ↦
    (if n₁ p.1 + n₂ p.2 = μ.1 ∧ p₁ p.1 + p₂ p.2 = μ.2 then (2 : ℝ≥0∞)⁻¹ else 0) +
      (if n₁ p.1 + n₂ p.2 = μ.1 ∧ Int.natAbs ((p₁ p.1 : ℤ) - p₂ p.2) = μ.2
        then (2 : ℝ≥0∞)⁻¹ else 0)
  have hbundle := wiener_product_bundle ha hb hφ_cont hφ_le hχ_cont hχ_le
    (fun μ : NeumannMode k ↦ continuous_stripNeumannMode μ.1 μ.2)
    (fun μ x ↦ norm_stripNeumannMode_le_one μ.1 μ.2 x)
    (fun μ : NeumannMode k ↦ (neumannWeight μ.2 : ℂ)⁻¹)
    (fun f μ ↦ neumannCoeff f μ.1 μ.2)
    (fun f μ ↦ by rw [neumannCoeff_def, neumannRawCoeff_def])
    (T := T) (K := K)
    (fun p μ ↦ by
      refine le_trans (eNorm_add_le _ _) (add_le_add ?_ ?_)
      · rw [eNorm_mul, enorm_div_two_of_abs_one _ (hsPlus _ _)]; split_ifs <;> simp
      · rw [eNorm_mul, enorm_div_two_of_abs_one _ (hsDiff _ _)]; split_ifs <;> simp)
    (fun p ↦ tsum_ite_half_add_half
      (fun μ : NeumannMode k ↦ n₁ p.1 + n₂ p.2 = μ.1 ∧ p₁ p.1 + p₂ p.2 = μ.2)
      (fun μ : NeumannMode k ↦
        n₁ p.1 + n₂ p.2 = μ.1 ∧ Int.natAbs ((p₁ p.1 : ℤ) - p₂ p.2) = μ.2)
      (by rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ ⟨hm₁, hr₁⟩ ⟨hm₂, hr₂⟩
          exact Prod.ext (hm₁.symm.trans hm₂) (hr₁.symm.trans hr₂))
      (by rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ ⟨hm₁, hr₁⟩ ⟨hm₂, hr₂⟩
          exact Prod.ext (hm₁.symm.trans hm₂) (hr₁.symm.trans hr₂)))
    (fun p μ ↦ by
      have hfun : (fun x : StripDomain k ↦ φ p.1 x * χ p.2 x) =
          fun x ↦
            ((sPlus (p₁ p.1) (p₂ p.2) / 2 : ℝ) : ℂ) *
              stripNeumannMode (n₁ p.1 + n₂ p.2) (p₁ p.1 + p₂ p.2) x +
            ((sDiff (p₁ p.1) (p₂ p.2) / 2 : ℝ) : ℂ) *
              stripNeumannMode (n₁ p.1 + n₂ p.2) (Int.natAbs ((p₁ p.1 : ℤ) - p₂ p.2)) x :=
        funext fun x ↦ hmul p.1 p.2 x
      rw [hfun,
        neumannCoeff_add
          (integrable_const_mul_mode _ (continuous_stripNeumannMode _ _)
            (norm_stripNeumannMode_le_one _ _))
          (integrable_const_mul_mode _ (continuous_stripNeumannMode _ _)
            (norm_stripNeumannMode_le_one _ _)),
        neumannCoeff_smul, neumannCoeff_smul,
        neumannCoeff_stripNeumannMode, neumannCoeff_stripNeumannMode])
    (fun p y ↦ by
      rw [hmul p.1 p.2 y]
      have hsplit : (fun μ : NeumannMode k ↦ T p μ * stripNeumannMode μ.1 μ.2 y) =
          fun μ ↦
            ((sPlus (p₁ p.1) (p₂ p.2) / 2 : ℝ) : ℂ) *
              ((if n₁ p.1 + n₂ p.2 = μ.1 ∧ p₁ p.1 + p₂ p.2 = μ.2 then (1 : ℂ) else 0) *
                stripNeumannMode μ.1 μ.2 y) +
            ((sDiff (p₁ p.1) (p₂ p.2) / 2 : ℝ) : ℂ) *
              ((if n₁ p.1 + n₂ p.2 = μ.1 ∧ Int.natAbs ((p₁ p.1 : ℤ) - p₂ p.2) = μ.2
                then (1 : ℂ) else 0) * stripNeumannMode μ.1 μ.2 y) :=
        funext fun μ ↦ by dsimp only [T]; ring
      rw [hsplit]
      let μ₁ : NeumannMode k := (n₁ p.1 + n₂ p.2, p₁ p.1 + p₂ p.2)
      let μ₂ : NeumannMode k := (n₁ p.1 + n₂ p.2, Int.natAbs ((p₁ p.1 : ℤ) - p₂ p.2))
      have h1 := tsum_ite_subsingleton_eq
        (fun μ : NeumannMode k ↦ n₁ p.1 + n₂ p.2 = μ.1 ∧ p₁ p.1 + p₂ p.2 = μ.2)
        (fun μ ↦ stripNeumannMode μ.1 μ.2 y) μ₁ (fun μ ↦ by
          constructor
          · rintro ⟨h1, h2⟩; exact Prod.ext h1.symm h2.symm
          · intro h; subst h; exact ⟨rfl, rfl⟩)
      have h2 := tsum_ite_subsingleton_eq
        (fun μ : NeumannMode k ↦
          n₁ p.1 + n₂ p.2 = μ.1 ∧ Int.natAbs ((p₁ p.1 : ℤ) - p₂ p.2) = μ.2)
        (fun μ ↦ stripNeumannMode μ.1 μ.2 y) μ₂ (fun μ ↦ by
          constructor
          · rintro ⟨h1, h2⟩; exact Prod.ext h1.symm h2.symm
          · intro h; subst h; exact ⟨rfl, rfl⟩)
      rw [(h1.2.mul_left _).tsum_add (h2.2.mul_left _), h1.2.tsum_mul_left, h2.2.tsum_mul_left,
        h1.1, h2.1])
  simpa only [neumannSeries_def] using hbundle

private lemma dirichlet_dirichlet_bundle {k : ℕ}
    {a a' : DirichletMode k → ℂ}
    (ha : Summable (fun η : DirichletMode k ↦ ‖a η‖))
    (ha' : Summable (fun η : DirichletMode k ↦ ‖a' η‖)) :
    (Summable (fun μ : NeumannMode k ↦
        ‖neumannCoeff (fun x ↦ dirichletSeries a x * dirichletSeries a' x) μ.1 μ.2‖) ∧
      (∑' μ : NeumannMode k,
        ‖neumannCoeff (fun x ↦ dirichletSeries a x * dirichletSeries a' x) μ.1 μ.2‖) ≤
        (∑' η : DirichletMode k, ‖a η‖) * (∑' η : DirichletMode k, ‖a' η‖)) ∧
    ∀ x : StripDomain k,
      dirichletSeries a x * dirichletSeries a' x =
        neumannSeries (fun μ ↦
          neumannCoeff (fun y ↦ dirichletSeries a y * dirichletSeries a' y) μ.1 μ.2) x :=
  neumann_product_bundle ha ha'
    (fun η ↦ continuous_stripDirichletMode η.1 η.2.1)
    (fun η x ↦ norm_stripDirichletMode_le_one η.1 η.2.1 x)
    (fun η ↦ continuous_stripDirichletMode η.1 η.2.1)
    (fun η x ↦ norm_stripDirichletMode_le_one η.1 η.2.1 x)
    (fun η ↦ η.1) (fun η ↦ η.1) (fun η ↦ η.2.1) (fun η ↦ η.2.1)
    bbSignPlus bbSignDiff abs_bbSignPlus abs_bbSignDiff
    (fun η₁ η₂ x ↦ stripDirichletMode_mul_stripDirichletMode η₁.1 η₂.1 η₁.2.1 η₂.2.1 x)

/-- The normalized Neumann modal coefficients of the product of two absolutely summable Dirichlet
series are absolutely summable. -/
theorem summable_norm_neumannCoeff_dirichlet_mul {k : ℕ}
    {a a' : DirichletMode k → ℂ}
    (ha : Summable (fun η : DirichletMode k ↦ ‖a η‖))
    (ha' : Summable (fun η : DirichletMode k ↦ ‖a' η‖)) :
    Summable (fun μ : NeumannMode k ↦
      ‖neumannCoeff (fun x ↦ dirichletSeries a x * dirichletSeries a' x) μ.1 μ.2‖) :=
  (dirichlet_dirichlet_bundle ha ha').1.1

/-- Wiener-algebra $\ell^1$ convolution inequality for the product of two Dirichlet series. -/
theorem tsum_norm_neumannCoeff_dirichlet_mul_le {k : ℕ}
    {a a' : DirichletMode k → ℂ}
    (ha : Summable (fun η : DirichletMode k ↦ ‖a η‖))
    (ha' : Summable (fun η : DirichletMode k ↦ ‖a' η‖)) :
    (∑' μ : NeumannMode k,
        ‖neumannCoeff (fun x ↦ dirichletSeries a x * dirichletSeries a' x) μ.1 μ.2‖) ≤
      (∑' η : DirichletMode k, ‖a η‖) * (∑' η : DirichletMode k, ‖a' η‖) :=
  (dirichlet_dirichlet_bundle ha ha').1.2

/-- Pointwise Neumann series representation of the product of two absolutely summable Dirichlet
series. -/
theorem dirichletSeries_mul_dirichletSeries {k : ℕ}
    {a a' : DirichletMode k → ℂ}
    (ha : Summable (fun η : DirichletMode k ↦ ‖a η‖))
    (ha' : Summable (fun η : DirichletMode k ↦ ‖a' η‖))
    (x : StripDomain k) :
    dirichletSeries a x * dirichletSeries a' x =
      neumannSeries (fun μ ↦
        neumannCoeff (fun y ↦ dirichletSeries a y * dirichletSeries a' y) μ.1 μ.2) x :=
  (dirichlet_dirichlet_bundle ha ha').2 x

private lemma neumann_neumann_bundle {k : ℕ}
    {b b' : NeumannMode k → ℂ}
    (hb : Summable (fun μ : NeumannMode k ↦ ‖b μ‖))
    (hb' : Summable (fun μ : NeumannMode k ↦ ‖b' μ‖)) :
    (Summable (fun μ : NeumannMode k ↦
        ‖neumannCoeff (fun x ↦ neumannSeries b x * neumannSeries b' x) μ.1 μ.2‖) ∧
      (∑' μ : NeumannMode k,
        ‖neumannCoeff (fun x ↦ neumannSeries b x * neumannSeries b' x) μ.1 μ.2‖) ≤
        (∑' μ : NeumannMode k, ‖b μ‖) * (∑' μ : NeumannMode k, ‖b' μ‖)) ∧
    ∀ x : StripDomain k,
      neumannSeries b x * neumannSeries b' x =
        neumannSeries (fun μ ↦
          neumannCoeff (fun y ↦ neumannSeries b y * neumannSeries b' y) μ.1 μ.2) x :=
  neumann_product_bundle hb hb'
    (fun μ ↦ continuous_stripNeumannMode μ.1 μ.2)
    (fun μ x ↦ norm_stripNeumannMode_le_one μ.1 μ.2 x)
    (fun μ ↦ continuous_stripNeumannMode μ.1 μ.2)
    (fun μ x ↦ norm_stripNeumannMode_le_one μ.1 μ.2 x)
    (fun μ ↦ μ.1) (fun μ ↦ μ.1) (fun μ ↦ μ.2) (fun μ ↦ μ.2)
    ccSignPlus ccSignDiff abs_ccSignPlus abs_ccSignDiff
    (fun μ₁ μ₂ x ↦ stripNeumannMode_mul_stripNeumannMode μ₁.1 μ₂.1 μ₁.2 μ₂.2 x)

/-- The normalized Neumann modal coefficients of the product of two absolutely summable Neumann
series are absolutely summable. -/
theorem summable_norm_neumannCoeff_neumann_mul {k : ℕ}
    {b b' : NeumannMode k → ℂ}
    (hb : Summable (fun μ : NeumannMode k ↦ ‖b μ‖))
    (hb' : Summable (fun μ : NeumannMode k ↦ ‖b' μ‖)) :
    Summable (fun μ : NeumannMode k ↦
      ‖neumannCoeff (fun x ↦ neumannSeries b x * neumannSeries b' x) μ.1 μ.2‖) :=
  (neumann_neumann_bundle hb hb').1.1

/-- Wiener-algebra $\ell^1$ convolution inequality for the product of two Neumann series. -/
theorem tsum_norm_neumannCoeff_neumann_mul_le {k : ℕ}
    {b b' : NeumannMode k → ℂ}
    (hb : Summable (fun μ : NeumannMode k ↦ ‖b μ‖))
    (hb' : Summable (fun μ : NeumannMode k ↦ ‖b' μ‖)) :
    (∑' μ : NeumannMode k,
        ‖neumannCoeff (fun x ↦ neumannSeries b x * neumannSeries b' x) μ.1 μ.2‖) ≤
      (∑' μ : NeumannMode k, ‖b μ‖) * (∑' μ : NeumannMode k, ‖b' μ‖) :=
  (neumann_neumann_bundle hb hb').1.2

/-- Pointwise Neumann series representation of the product of two absolutely summable Neumann
series. -/
theorem neumannSeries_mul_neumannSeries {k : ℕ}
    {b b' : NeumannMode k → ℂ}
    (hb : Summable (fun μ : NeumannMode k ↦ ‖b μ‖))
    (hb' : Summable (fun μ : NeumannMode k ↦ ‖b' μ‖))
    (x : StripDomain k) :
    neumannSeries b x * neumannSeries b' x =
      neumannSeries (fun μ ↦
        neumannCoeff (fun y ↦ neumannSeries b y * neumannSeries b' y) μ.1 μ.2) x :=
  (neumann_neumann_bundle hb hb').2 x

/-! ### Section 5: Sharpness of the $q = 0$ Neumann Normalization Weight -/

private lemma stripDirichletMode_zero_one_sq (k : ℕ) :
    (fun x : StripDomain k ↦ stripDirichletMode 0 1 x * stripDirichletMode 0 1 x) =
      fun x ↦ ((2 : ℂ)⁻¹) * stripNeumannMode 0 2 x + ((2 : ℂ)⁻¹) * stripNeumannMode 0 0 x := by
  ext x
  rw [stripDirichletMode_mul_stripDirichletMode]
  have h1 : bbSignPlus 1 1 = 1 := by rw [bbSignPlus_def]; simp [Nat.not_even_one]
  have h2 : bbSignDiff 1 1 = 1 := by rw [bbSignDiff_def]; simp [Nat.not_even_one]
  rw [h1, h2]
  norm_num

/-- Sharpness witness for unnormalized Neumann projections: for $f(x) = E_{0,1}^D(x)$, the raw
Neumann projections of $f^2$ at $q = 0$ and $q = 2$ have $\ell^1$ sum $3/2 > 1$. -/
theorem neumannRawCoeff_stripDirichletMode_sq_zero_one (k : ℕ) :
    ‖neumannRawCoeff (fun x : StripDomain k ↦
        stripDirichletMode 0 1 x * stripDirichletMode 0 1 x) 0 0‖ +
      ‖neumannRawCoeff (fun x : StripDomain k ↦
        stripDirichletMode 0 1 x * stripDirichletMode 0 1 x) 0 2‖ = 3 / 2 := by
  rw [stripDirichletMode_zero_one_sq]
  have hint2 := integrable_const_mul_mode (2 : ℂ)⁻¹ (continuous_stripNeumannMode (k := k) 0 2)
    (norm_stripNeumannMode_le_one 0 2)
  have hint0 := integrable_const_mul_mode (2 : ℂ)⁻¹ (continuous_stripNeumannMode (k := k) 0 0)
    (norm_stripNeumannMode_le_one 0 0)
  rw [neumannRawCoeff_add hint2 hint0, neumannRawCoeff_add hint2 hint0,
    neumannRawCoeff_smul, neumannRawCoeff_smul, neumannRawCoeff_smul, neumannRawCoeff_smul,
    neumannRawCoeff_stripNeumannMode, neumannRawCoeff_stripNeumannMode,
    neumannRawCoeff_stripNeumannMode, neumannRawCoeff_stripNeumannMode,
    neumannWeight_zero, neumannWeight_of_pos (by norm_num : 0 < 2)]
  norm_num

/-- With the normalized Neumann coefficients (including the $q = 0$ factor $1/2$), the same
product $f^2$ with $f(x) = E_{0,1}^D(x)$ attains equality in the Wiener-algebra $\ell^1$ bound
with norm sum $1$. -/
theorem neumannCoeff_stripDirichletMode_sq_zero_one (k : ℕ) :
    ‖neumannCoeff (fun x : StripDomain k ↦
        stripDirichletMode 0 1 x * stripDirichletMode 0 1 x) 0 0‖ +
      ‖neumannCoeff (fun x : StripDomain k ↦
        stripDirichletMode 0 1 x * stripDirichletMode 0 1 x) 0 2‖ = 1 := by
  rw [stripDirichletMode_zero_one_sq]
  have hint2 := integrable_const_mul_mode (2 : ℂ)⁻¹ (continuous_stripNeumannMode (k := k) 0 2)
    (norm_stripNeumannMode_le_one 0 2)
  have hint0 := integrable_const_mul_mode (2 : ℂ)⁻¹ (continuous_stripNeumannMode (k := k) 0 0)
    (norm_stripNeumannMode_le_one 0 0)
  rw [neumannCoeff_add hint2 hint0, neumannCoeff_add hint2 hint0,
    neumannCoeff_smul, neumannCoeff_smul, neumannCoeff_smul, neumannCoeff_smul,
    neumannCoeff_stripNeumannMode, neumannCoeff_stripNeumannMode,
    neumannCoeff_stripNeumannMode, neumannCoeff_stripNeumannMode]
  norm_num

end StripFourier

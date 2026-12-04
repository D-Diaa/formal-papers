module

public import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz

import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

/-!
# Sim–Thomas Functional Bounds for the Normalized Carathéodory Class

This module establishes the sharp upper and lower bounds due to Sim and Thomas for the quadratic
Taylor-coefficient functional `‖K * c₁ ^ 2 + (L : ℂ) * c₂‖ - J * ‖c₁‖` over the normalized
Carathéodory class $\mathcal{P}$ (`Complex.IsNormalizedCaratheodory`), where `J ≥ 0`, `K : ℂ`,
`L : ℝ`, and `cₙ = Complex.taylorCoeffZero p n = p⁽ⁿ⁾(0) / n!`. Both inequalities are shown to
be sharp by explicit Carathéodory extremal witnesses `Complex.caratheodoryExtremalOne` and
`Complex.caratheodoryExtremalTwo`.

## Main declarations

- `Complex.simThomasUpperBound`, `Complex.simThomasUpperBound_def`,
  `Complex.simThomasUpperBound_of_ge`, `Complex.simThomasUpperBound_of_lt`: piecewise upper bound
  for `‖K * c₁ ^ 2 + (L : ℂ) * c₂‖ - J * ‖c₁‖` on $\mathcal{P}$ and its branch API.
- `Complex.simThomasLowerNegBound`, `Complex.simThomasLowerNegBound_def`,
  `Complex.simThomasLowerNegBound_of_ge`, `Complex.simThomasLowerNegBound_of_lt_of_le`,
  `Complex.simThomasLowerNegBound_of_lt_of_lt`: three-branch upper bound for
  `-(‖K * c₁ ^ 2 + (L : ℂ) * c₂‖ - J * ‖c₁‖)` on $\mathcal{P}$ and its branch API.
- `Complex.IsNormalizedCaratheodory.norm_quad_sub_norm_le`,
  `Complex.IsNormalizedCaratheodory.neg_norm_quad_sub_norm_le`: sharp upper and negated-lower
  Carathéodory bounds for `‖K * c₁ ^ 2 + (L : ℂ) * c₂‖ - J * ‖c₁‖`.
- `Complex.exists_isNormalizedCaratheodory_norm_quad_sub_norm_eq`,
  `Complex.exists_isNormalizedCaratheodory_neg_norm_quad_sub_norm_eq`: attainment of both sharp
  bounds in `Complex.IsNormalizedCaratheodory`.
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Piecewise Sim–Thomas upper and negated-lower bound functionals -/

section Bounds

/-- Sharp upper bound for `‖K * c₁ ^ 2 + (L : ℂ) * c₂‖ - J * ‖c₁‖` over the normalized
Carathéodory class $\mathcal{P}$ with parameters `J : ℝ` (`J ≥ 0`), `K : ℂ`, and `L : ℝ`. -/
noncomputable def simThomasUpperBound (J : ℝ) (K : ℂ) (L : ℝ) : ℝ :=
  if |L| + J ≤ ‖2 * K + (L : ℂ)‖ then ‖4 * K + 2 * (L : ℂ)‖ - 2 * J else 2 * |L|

/-- Definitional unfolding of `Complex.simThomasUpperBound`. -/
theorem simThomasUpperBound_def (J : ℝ) (K : ℂ) (L : ℝ) :
    simThomasUpperBound J K L =
      if |L| + J ≤ ‖2 * K + (L : ℂ)‖ then ‖4 * K + 2 * (L : ℂ)‖ - 2 * J else 2 * |L| := by
  rfl

/-- Evaluation of `Complex.simThomasUpperBound` in the boundary regime
`|L| + J ≤ ‖2 * K + (L : ℂ)‖`. -/
theorem simThomasUpperBound_of_ge {J : ℝ} {K : ℂ} {L : ℝ}
    (h : |L| + J ≤ ‖2 * K + (L : ℂ)‖) :
    simThomasUpperBound J K L = ‖4 * K + 2 * (L : ℂ)‖ - 2 * J := by
  simp only [simThomasUpperBound_def, h, ↓reduceIte]

/-- Evaluation of `Complex.simThomasUpperBound` in the interior regime
`‖2 * K + (L : ℂ)‖ < |L| + J`. -/
theorem simThomasUpperBound_of_lt {J : ℝ} {K : ℂ} {L : ℝ}
    (h : ‖2 * K + (L : ℂ)‖ < |L| + J) :
    simThomasUpperBound J K L = 2 * |L| := by
  have hn : ¬ |L| + J ≤ ‖2 * K + (L : ℂ)‖ := not_le_of_gt h
  simp only [simThomasUpperBound_def, hn, ↓reduceIte]

/-- Sharp upper bound for `-(‖K * c₁ ^ 2 + (L : ℂ) * c₂‖ - J * ‖c₁‖)` over the normalized
Carathéodory class $\mathcal{P}$ with parameters `J : ℝ` (`J ≥ 0`), `K : ℂ`, and `L : ℝ`. -/
noncomputable def simThomasLowerNegBound (J : ℝ) (K : ℂ) (L : ℝ) : ℝ :=
  let M := ‖4 * K + 2 * (L : ℂ)‖
  if M + 2 * |L| ≤ J then 2 * J - M
  else if J ^ 2 ≤ 2 * |L| * (M + 2 * |L|) then
    2 * J * Real.sqrt (2 * |L| / (M + 2 * |L|))
  else 2 * |L| + J ^ 2 / (M + 2 * |L|)

/-- Definitional unfolding of `Complex.simThomasLowerNegBound`. -/
theorem simThomasLowerNegBound_def (J : ℝ) (K : ℂ) (L : ℝ) :
    simThomasLowerNegBound J K L =
      let M := ‖4 * K + 2 * (L : ℂ)‖
      if M + 2 * |L| ≤ J then 2 * J - M
      else if J ^ 2 ≤ 2 * |L| * (M + 2 * |L|) then
        2 * J * Real.sqrt (2 * |L| / (M + 2 * |L|))
      else 2 * |L| + J ^ 2 / (M + 2 * |L|) := by
  rfl

/-- Evaluation of `Complex.simThomasLowerNegBound` in the boundary regime
`‖4 * K + 2 * (L : ℂ)‖ + 2 * |L| ≤ J`. -/
theorem simThomasLowerNegBound_of_ge {J : ℝ} {K : ℂ} {L : ℝ}
    (h : ‖4 * K + 2 * (L : ℂ)‖ + 2 * |L| ≤ J) :
    simThomasLowerNegBound J K L = 2 * J - ‖4 * K + 2 * (L : ℂ)‖ := by
  simp only [simThomasLowerNegBound_def, h, ↓reduceIte]

/-- Evaluation of `Complex.simThomasLowerNegBound` in the square-root regime
`J < ‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|` and
`J ^ 2 ≤ 2 * |L| * (‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|)`. -/
theorem simThomasLowerNegBound_of_lt_of_le {J : ℝ} {K : ℂ} {L : ℝ}
    (h₁ : J < ‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|)
    (h₂ : J ^ 2 ≤ 2 * |L| * (‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|)) :
    simThomasLowerNegBound J K L =
      2 * J * Real.sqrt (2 * |L| / (‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|)) := by
  have hn : ¬ ‖4 * K + 2 * (L : ℂ)‖ + 2 * |L| ≤ J := not_le_of_gt h₁
  simp only [simThomasLowerNegBound_def, hn, h₂, ↓reduceIte]

/-- Evaluation of `Complex.simThomasLowerNegBound` in the quadratic interior regime
`J < ‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|` and
`2 * |L| * (‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|) < J ^ 2`. -/
theorem simThomasLowerNegBound_of_lt_of_lt {J : ℝ} {K : ℂ} {L : ℝ}
    (h₁ : J < ‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|)
    (h₂ : 2 * |L| * (‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|) < J ^ 2) :
    simThomasLowerNegBound J K L =
      2 * |L| + J ^ 2 / (‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|) := by
  have hn₁ : ¬ ‖4 * K + 2 * (L : ℂ)‖ + 2 * |L| ≤ J := not_le_of_gt h₁
  have hn₂ : ¬ J ^ 2 ≤ 2 * |L| * (‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|) := not_le_of_gt h₂
  simp only [simThomasLowerNegBound_def, hn₁, hn₂, ↓reduceIte]

end Bounds

/-! ### Reduction to rotated nonnegative first coefficient and sharp bounds -/

section SimThomasInequalities

private lemma taylorCoeffZero_two (f : ℂ → ℂ) :
    taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]
  norm_num [Nat.factorial]

private lemma norm_four_mul_add_two_mul_eq (K : ℂ) (L : ℝ) :
    ‖4 * K + 2 * (L : ℂ)‖ = 2 * ‖2 * K + (L : ℂ)‖ := by
  have h : 4 * K + 2 * (L : ℂ) = (2 : ℂ) * (2 * K + (L : ℂ)) := by ring
  rw [h, norm_mul, Complex.norm_ofNat]

private lemma exists_real_coeff_repr {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    (K : ℂ) (L : ℝ) :
    ∃ (r : ℝ) (t₂ : ℂ), 0 ≤ r ∧ r ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧
      ‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ =
        ‖(4 * K + 2 * (L : ℂ)) * (r : ℂ) ^ 2 +
          2 * (L : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂‖ ∧
      ‖taylorCoeffZero p 1‖ = 2 * r := by
  obtain ⟨u, hu_norm, hp₁, hp₁_one⟩ := hp.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm
  let p₁ : ℂ → ℂ := fun z ↦ p (u * z)
  obtain ⟨t₁, t₂, ht₁, ht₂, hd1, hd2⟩ := hp₁.exists_coeff_one_two_repr
  let r : ℝ := ‖taylorCoeffZero p 1‖ / 2
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) (by norm_num)
  have ht₁_eq : t₁ = (r : ℂ) := by
    have h1 : deriv p₁ 0 = (‖taylorCoeffZero p 1‖ : ℂ) := by
      rw [← taylorCoeffZero_one p₁, hp₁_one]
    have h2 : (‖taylorCoeffZero p 1‖ : ℂ) = 2 * (r : ℂ) := by
      dsimp only [r]
      push_cast
      ring
    linear_combination (h1.symm.trans hd1).symm / 2 + h2 / 2
  have hr1 : r ≤ 1 := by
    rw [ht₁_eq, Complex.norm_real, Real.norm_of_nonneg hr0] at ht₁
    exact ht₁
  have h1 : taylorCoeffZero p₁ 1 = u * taylorCoeffZero p 1 := by
    simpa [p₁] using hp.taylorCoeffZero_comp_mul hu_norm.le 1
  have h2 : taylorCoeffZero p₁ 2 = u ^ 2 * taylorCoeffZero p 2 :=
    hp.taylorCoeffZero_comp_mul hu_norm.le 2
  have hnorm_eq :
      ‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ =
        ‖K * taylorCoeffZero p₁ 1 ^ 2 + (L : ℂ) * taylorCoeffZero p₁ 2‖ := by
    have hmul :
        K * taylorCoeffZero p₁ 1 ^ 2 + (L : ℂ) * taylorCoeffZero p₁ 2 =
          u ^ 2 * (K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2) := by
      rw [h1, h2]
      ring
    rw [hmul, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
  have hc1 : taylorCoeffZero p₁ 1 = 2 * (r : ℂ) := by
    rw [taylorCoeffZero_one, hd1, ht₁_eq]
  have hc2 : taylorCoeffZero p₁ 2 = 2 * (r : ℂ) ^ 2 + 2 * ((1 - r ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [taylorCoeffZero_two, hd2, ht₁_eq, Complex.norm_real, Real.norm_of_nonneg hr0]
  have halg :
      K * taylorCoeffZero p₁ 1 ^ 2 + (L : ℂ) * taylorCoeffZero p₁ 2 =
        (4 * K + 2 * (L : ℂ)) * (r : ℂ) ^ 2 +
          2 * (L : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [hc1, hc2]
    ring
  refine ⟨r, t₂, hr0, hr1, ht₂, ?_, ?_⟩
  · rw [hnorm_eq, halg]
  · dsimp only [r]
    ring

/-- **Sharp upper Sim–Thomas bound on $\mathcal{P}$.** For every normalized Carathéodory function
`p`, `J ≥ 0`, `K : ℂ`, and `L : ℝ`, the Taylor coefficients `c₁ = taylorCoeffZero p 1` and
`c₂ = taylorCoeffZero p 2` satisfy
`‖K * c₁ ^ 2 + (L : ℂ) * c₂‖ - J * ‖c₁‖ ≤ simThomasUpperBound J K L`. -/
theorem IsNormalizedCaratheodory.norm_quad_sub_norm_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {J : ℝ} (hJ : 0 ≤ J) (K : ℂ) (L : ℝ) :
    ‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ -
      J * ‖taylorCoeffZero p 1‖ ≤ simThomasUpperBound J K L := by
  obtain ⟨r, t₂, hr0, hr1, ht₂, hnorm, hc1⟩ := exists_real_coeff_repr hp K L
  let M : ℝ := ‖4 * K + 2 * (L : ℂ)‖
  have h1r_nonneg : 0 ≤ 1 - r ^ 2 := by nlinarith
  have htri :
      ‖(4 * K + 2 * (L : ℂ)) * (r : ℂ) ^ 2 +
          2 * (L : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂‖ ≤
        M * r ^ 2 + 2 * |L| * (1 - r ^ 2) := by
    have hadd := norm_add_le ((4 * K + 2 * (L : ℂ)) * (r : ℂ) ^ 2)
      (2 * (L : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂)
    have hterm1 : ‖(4 * K + 2 * (L : ℂ)) * (r : ℂ) ^ 2‖ = M * r ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    have hterm2 : ‖2 * (L : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂‖ ≤ 2 * |L| * (1 - r ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg h1r_nonneg]
      calc 2 * |L| * (1 - r ^ 2) * ‖t₂‖
          ≤ 2 * |L| * (1 - r ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left ht₂ (mul_nonneg (by positivity) h1r_nonneg)
        _ = 2 * |L| * (1 - r ^ 2) := mul_one _
    linarith
  have hbound :
      ‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ -
          J * ‖taylorCoeffZero p 1‖ ≤
        M * r ^ 2 + 2 * |L| * (1 - r ^ 2) - 2 * J * r := by
    rw [hnorm, hc1]
    linarith
  refine hbound.trans ?_
  by_cases hcond : |L| + J ≤ ‖2 * K + (L : ℂ)‖
  · rw [simThomasUpperBound_of_ge hcond]
    have hM_ge : 2 * |L| + 2 * J ≤ M := by
      dsimp only [M]
      rw [norm_four_mul_add_two_mul_eq]
      linarith
    have hr_sq : r ^ 2 ≤ r := by nlinarith
    nlinarith [abs_nonneg L]
  · have hlt : ‖2 * K + (L : ℂ)‖ < |L| + J := lt_of_not_ge hcond
    rw [simThomasUpperBound_of_lt hlt]
    have hM_lt : M < 2 * |L| + 2 * J := by
      dsimp only [M]
      rw [norm_four_mul_add_two_mul_eq]
      linarith
    by_cases hML : M ≤ 2 * |L|
    · nlinarith
    · have hML' : 2 * |L| < M := lt_of_not_ge hML
      have hr_sq : r ^ 2 ≤ r := by nlinarith
      have hsub : (M - 2 * |L|) * r ^ 2 ≤ (M - 2 * |L|) * r :=
        mul_le_mul_of_nonneg_left hr_sq (sub_nonneg.mpr hML'.le)
      nlinarith

/-- **Sharp negated-lower Sim–Thomas bound on $\mathcal{P}$.** For every normalized Carathéodory
function `p`, `J ≥ 0`, `K : ℂ`, and `L : ℝ`, the Taylor coefficients `c₁ = taylorCoeffZero p 1` and
`c₂ = taylorCoeffZero p 2` satisfy
`-(‖K * c₁ ^ 2 + (L : ℂ) * c₂‖ - J * ‖c₁‖) ≤ simThomasLowerNegBound J K L`. -/
theorem IsNormalizedCaratheodory.neg_norm_quad_sub_norm_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {J : ℝ} (hJ : 0 ≤ J) (K : ℂ) (L : ℝ) :
    -(‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ -
      J * ‖taylorCoeffZero p 1‖) ≤ simThomasLowerNegBound J K L := by
  obtain ⟨r, t₂, hr0, hr1, ht₂, hnorm, hc1⟩ := exists_real_coeff_repr hp K L
  let W : ℂ := 4 * K + 2 * (L : ℂ)
  let M : ℝ := ‖W‖
  let A : ℝ := 2 * |L|
  let S : ℝ := M + A
  have h1r_nonneg : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hA_nonneg : 0 ≤ A := by positivity
  have hM_nonneg : 0 ≤ M := norm_nonneg W
  have hS_nonneg : 0 ≤ S := add_nonneg hM_nonneg hA_nonneg
  let u : ℂ := W * (r : ℂ) ^ 2
  let v : ℂ := 2 * (L : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * t₂
  have huv_eq :
      -(‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ -
          J * ‖taylorCoeffZero p 1‖) = 2 * J * r - ‖u + v‖ := by
    rw [hnorm, hc1]
    dsimp only [u, v, W]
    ring
  have hboundA : 2 * J * r - ‖u + v‖ ≤ 2 * J * r := by
    linarith [norm_nonneg (u + v)]
  have hboundB : 2 * J * r - ‖u + v‖ ≤ A + 2 * J * r - S * r ^ 2 := by
    have htri : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by
      calc ‖u‖ = ‖(u + v) + (-v)‖ := by ring_nf
        _ ≤ ‖u + v‖ + ‖-v‖ := norm_add_le (u + v) (-v)
        _ = ‖u + v‖ + ‖v‖ := by rw [norm_neg]
    have hu_norm : ‖u‖ = M * r ^ 2 := by
      dsimp only [u, M]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    have hv_norm : ‖v‖ ≤ A * (1 - r ^ 2) := by
      dsimp only [v, A]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg h1r_nonneg]
      calc 2 * |L| * (1 - r ^ 2) * ‖t₂‖
          ≤ 2 * |L| * (1 - r ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left ht₂ (mul_nonneg (by positivity) h1r_nonneg)
        _ = 2 * |L| * (1 - r ^ 2) := mul_one _
    dsimp only [S]
    linarith
  rw [huv_eq]
  by_cases h1 : S ≤ J
  · rw [simThomasLowerNegBound_of_ge h1]
    have hrem : 0 ≤ (1 - r) * (2 * (J - S) + S * (1 - r)) :=
      mul_nonneg (sub_nonneg.mpr hr1)
        (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))
          (mul_nonneg hS_nonneg (sub_nonneg.mpr hr1)))
    have hdiff : (2 * J - M) - (A + 2 * J * r - S * r ^ 2) =
        (1 - r) * (2 * (J - S) + S * (1 - r)) := by
      dsimp only [S]
      ring
    linarith
  · have h1lt : J < S := lt_of_not_ge h1
    have hS_pos : 0 < S := hJ.trans_lt h1lt
    by_cases h2 : J ^ 2 ≤ A * S
    · rw [simThomasLowerNegBound_of_lt_of_le h1lt h2]
      let r₀ : ℝ := Real.sqrt (A / S)
      have hr₀_nonneg : 0 ≤ r₀ := Real.sqrt_nonneg _
      have hr₀_sq : r₀ ^ 2 = A / S := Real.sq_sqrt (div_nonneg hA_nonneg hS_pos.le)
      have hSr₀_sq : (S * r₀) ^ 2 = A * S := by
        calc (S * r₀) ^ 2 = S ^ 2 * r₀ ^ 2 := by ring
          _ = S ^ 2 * (A / S) := by rw [hr₀_sq]
          _ = A * S := by field_simp [hS_pos.ne']
      have hJ_le : J ≤ S * r₀ := by
        have hsq : J ^ 2 ≤ (S * r₀) ^ 2 := by linarith
        exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hS_pos.le hr₀_nonneg)).2
      by_cases hr : r ≤ r₀
      · refine hboundA.trans ?_
        exact mul_le_mul_of_nonneg_left hr (by linarith)
      · have hr_gt : r₀ < r := lt_of_not_ge hr
        have hA_eq : A = S * r₀ ^ 2 := by
          rw [hr₀_sq]
          field_simp [hS_pos.ne']
        have hfac2 : 0 ≤ S * (r + r₀) - 2 * J := by nlinarith
        have hrem : 0 ≤ (r - r₀) * (S * (r + r₀) - 2 * J) :=
          mul_nonneg (sub_nonneg.mpr hr_gt.le) hfac2
        have hdiff : 2 * J * r₀ - (A + 2 * J * r - S * r ^ 2) =
            (r - r₀) * (S * (r + r₀) - 2 * J) := by
          rw [hA_eq]
          ring
        linarith
    · have h2lt : A * S < J ^ 2 := lt_of_not_ge h2
      rw [simThomasLowerNegBound_of_lt_of_lt h1lt h2lt]
      by_cases hr : S * r ^ 2 ≤ A
      · refine hboundA.trans ?_
        have hmul : 2 * J * r * S ≤ (A + J ^ 2 / S) * S := by
          have hsq : 0 ≤ S * (A - S * r ^ 2) + (S * r - J) ^ 2 :=
            add_nonneg (mul_nonneg hS_pos.le (sub_nonneg.mpr hr)) (sq_nonneg _)
          field_simp [hS_pos.ne']
          linarith
        exact le_of_mul_le_mul_right hmul hS_pos
      · refine hboundB.trans ?_
        have hmul : (A + 2 * J * r - S * r ^ 2) * S ≤ (A + J ^ 2 / S) * S := by
          have hsq : 0 ≤ (S * r - J) ^ 2 := sq_nonneg _
          field_simp [hS_pos.ne']
          linarith
        exact le_of_mul_le_mul_right hmul hS_pos

end SimThomasInequalities

/-! ### Sharpness and extremal attainment in $\mathcal{P}$ -/

section Attainment

private lemma exists_caratheodoryExtremalOne_neg_quad_eq (J : ℝ) (K : ℂ) (L : ℝ) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ -
        J * ‖taylorCoeffZero p 1‖ = ‖4 * K + 2 * (L : ℂ)‖ - 2 * J := by
  refine ⟨caratheodoryExtremalOne 1, isNormalizedCaratheodory_caratheodoryExtremalOne_one, ?_⟩
  rw [taylorCoeffZero_caratheodoryExtremalOne_one, taylorCoeffZero_caratheodoryExtremalOne_two]
  have hnorm2 : ‖(2 * (1 : ℂ) : ℂ)‖ = 2 := by norm_num
  have halg : K * (2 * (1 : ℂ)) ^ 2 + (L : ℂ) * (2 * (1 : ℂ) ^ 2) = 4 * K + 2 * (L : ℂ) := by
    ring
  rw [hnorm2, halg]
  ring

private lemma exists_caratheodoryExtremalTwo_neg_quad_eq {K : ℂ} {L : ℝ} {J r : ℝ}
    (hM : 0 < ‖4 * K + 2 * (L : ℂ)‖) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hnonneg : 0 ≤ (‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|) * r ^ 2 - 2 * |L|) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      -(‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ -
        J * ‖taylorCoeffZero p 1‖) =
        2 * |L| + 2 * J * r - (‖4 * K + 2 * (L : ℂ)‖ + 2 * |L|) * r ^ 2 := by
  let W : ℂ := 4 * K + 2 * (L : ℂ)
  let M : ℝ := ‖W‖
  let t₂ : ℂ := if L = 0 then 1 else -(((L / |L| : ℝ) : ℂ)) * (W / (M : ℂ))
  have ht₂_norm : ‖t₂‖ = 1 := by
    by_cases hL : L = 0
    · simp [t₂, hL]
    · simp only [t₂, hL, ↓reduceIte, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        norm_div, abs_abs, div_self (abs_ne_zero.mpr hL), one_mul]
      rw [abs_of_nonneg hM.le, show ‖W‖ = M from rfl, div_self hM.ne']
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  let p : ℂ → ℂ := caratheodoryExtremalTwo (r : ℂ) t₂
  refine ⟨p, isNormalizedCaratheodory_caratheodoryExtremalTwo hr_norm ht₂_norm.le, ?_⟩
  have hc1 : taylorCoeffZero p 1 = 2 * (r : ℂ) := taylorCoeffZero_caratheodoryExtremalTwo_one _ _
  have hc2 : taylorCoeffZero p 2 = 2 * (r : ℂ) ^ 2 + 2 * ((1 - r ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [taylorCoeffZero_caratheodoryExtremalTwo_two, Complex.norm_real, Real.norm_of_nonneg hr0]
  have hnorm1 : ‖taylorCoeffZero p 1‖ = 2 * r := by
    rw [hc1, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr0]
  have hcomb :
      K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2 =
        ((((M + 2 * |L|) * r ^ 2 - 2 * |L|) / M : ℝ) : ℂ) * W := by
    rw [hc1, hc2]
    have hM_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM.ne'
    by_cases hL : L = 0
    · simp only [t₂, hL, ↓reduceIte, ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero,
        sub_zero]
      have hW : W = 4 * K := by simp [W, hL]
      calc K * (2 * (r : ℂ)) ^ 2 = W * (r : ℂ) ^ 2 := by rw [hW]; ring
        _ = ((M * r ^ 2 / M : ℝ) : ℂ) * W := by
          push_cast
          field_simp [hM_ne]
    · have hLt₂ : (L : ℂ) * t₂ = -((|L| : ℝ) : ℂ) * (W / (M : ℂ)) := by
        simp only [t₂, hL, ↓reduceIte]
        have hL_real : L * (L / |L|) = |L| := by
          have hsq : L ^ 2 = |L| ^ 2 := (sq_abs L).symm
          field_simp [abs_ne_zero.mpr hL]
          exact hsq
        have hL_c : (L : ℂ) * ((L / |L| : ℝ) : ℂ) = ((|L| : ℝ) : ℂ) := by
          exact_mod_cast hL_real
        calc (L : ℂ) * (-((L / |L| : ℝ) : ℂ) * (W / (M : ℂ)))
            = -((L : ℂ) * ((L / |L| : ℝ) : ℂ)) * (W / (M : ℂ)) := by ring
          _ = -((|L| : ℝ) : ℂ) * (W / (M : ℂ)) := by rw [hL_c]
      calc K * (2 * (r : ℂ)) ^ 2 + (L : ℂ) * (2 * (r : ℂ) ^ 2 + 2 * ((1 - r ^ 2 : ℝ) : ℂ) * t₂)
          = W * (r : ℂ) ^ 2 + 2 * ((1 - r ^ 2 : ℝ) : ℂ) * ((L : ℂ) * t₂) := by
            dsimp only [W]; ring
        _ = W * (r : ℂ) ^ 2 + 2 * ((1 - r ^ 2 : ℝ) : ℂ) * (-((|L| : ℝ) : ℂ) * (W / (M : ℂ))) := by
            rw [hLt₂]
        _ = ((((M + 2 * |L|) * r ^ 2 - 2 * |L|) / M : ℝ) : ℂ) * W := by
            push_cast
            field_simp [hM_ne]
            ring
  have hnorm2 :
      ‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ =
        (M + 2 * |L|) * r ^ 2 - 2 * |L| := by
    rw [hcomb, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hnonneg hM.le)]
    change ((M + 2 * |L|) * r ^ 2 - 2 * |L|) / M * M = (M + 2 * |L|) * r ^ 2 - 2 * |L|
    exact div_mul_cancel₀ _ hM.ne'
  rw [hnorm2, hnorm1]
  dsimp only [M, W]
  ring

/-- **Attainment of the sharp upper Sim–Thomas bound on $\mathcal{P}$.** For every `J ≥ 0`,
`K : ℂ`, and `L : ℝ`, there exists `p ∈ Complex.IsNormalizedCaratheodory` attaining equality in
`Complex.IsNormalizedCaratheodory.norm_quad_sub_norm_le`. -/
theorem exists_isNormalizedCaratheodory_norm_quad_sub_norm_eq {J : ℝ} (hJ : 0 ≤ J)
    (K : ℂ) (L : ℝ) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ -
        J * ‖taylorCoeffZero p 1‖ = simThomasUpperBound J K L := by
  by_cases hcond : |L| + J ≤ ‖2 * K + (L : ℂ)‖
  · obtain ⟨p, hp, heq⟩ := exists_caratheodoryExtremalOne_neg_quad_eq J K L
    refine ⟨p, hp, le_antisymm (hp.norm_quad_sub_norm_le hJ K L) ?_⟩
    rw [simThomasUpperBound_of_ge hcond, heq]
  · refine ⟨caratheodoryExtremalTwo 0 1, isNormalizedCaratheodory_caratheodoryExtremalTwo_zero_one,
      le_antisymm
        (isNormalizedCaratheodory_caratheodoryExtremalTwo_zero_one.norm_quad_sub_norm_le hJ K L)
        ?_⟩
    rw [simThomasUpperBound_of_lt (lt_of_not_ge hcond),
      taylorCoeffZero_caratheodoryExtremalTwo_one, taylorCoeffZero_caratheodoryExtremalTwo_two]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero,
      sub_zero, ofReal_one, mul_one, zero_add]
    rw [show (L : ℂ) * 2 = ((2 * L : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_two]

/-- **Attainment of the sharp negated-lower Sim–Thomas bound on $\mathcal{P}$.** For every
`J ≥ 0`, `K : ℂ`, and `L : ℝ`, there exists `p ∈ Complex.IsNormalizedCaratheodory` attaining
equality in `Complex.IsNormalizedCaratheodory.neg_norm_quad_sub_norm_le`. -/
theorem exists_isNormalizedCaratheodory_neg_norm_quad_sub_norm_eq {J : ℝ} (hJ : 0 ≤ J)
    (K : ℂ) (L : ℝ) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      -(‖K * taylorCoeffZero p 1 ^ 2 + (L : ℂ) * taylorCoeffZero p 2‖ -
        J * ‖taylorCoeffZero p 1‖) = simThomasLowerNegBound J K L := by
  let M : ℝ := ‖4 * K + 2 * (L : ℂ)‖
  let S : ℝ := M + 2 * |L|
  by_cases h1 : S ≤ J
  · rw [simThomasLowerNegBound_of_ge h1]
    obtain ⟨p, hp, heq⟩ := exists_caratheodoryExtremalOne_neg_quad_eq J K L
    refine ⟨p, hp, ?_⟩
    linarith
  · have h1lt : J < S := lt_of_not_ge h1
    have hS_pos : 0 < S := hJ.trans_lt h1lt
    by_cases hM : M = 0
    · have hL_pos : 0 < 2 * |L| := by
        dsimp only [S] at h1lt
        linarith
      have h2 : J ^ 2 ≤ 2 * |L| * S := by
        have hS_eq : S = 2 * |L| := by dsimp only [S]; rw [hM, zero_add]
        rw [hS_eq] at h1lt ⊢
        nlinarith
      rw [simThomasLowerNegBound_of_lt_of_le h1lt h2]
      have hratio : 2 * |L| / S = 1 := by
        dsimp only [S]
        rw [hM, zero_add, div_self hL_pos.ne']
      rw [hratio, Real.sqrt_one, mul_one]
      obtain ⟨p, hp, heq⟩ := exists_caratheodoryExtremalOne_neg_quad_eq J K L
      refine ⟨p, hp, ?_⟩
      linarith [show M = ‖4 * K + 2 * (L : ℂ)‖ from rfl]
    · have hM_pos : 0 < M := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hM)
      by_cases h2 : J ^ 2 ≤ 2 * |L| * S
      · rw [simThomasLowerNegBound_of_lt_of_le h1lt h2]
        let r : ℝ := Real.sqrt (2 * |L| / S)
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        have hr_sq : r ^ 2 = 2 * |L| / S := Real.sq_sqrt (div_nonneg (by positivity) hS_pos.le)
        have hr1 : r < 1 := by
          rw [show r = Real.sqrt (2 * |L| / S) from rfl, Real.sqrt_lt' one_pos, one_pow,
            div_lt_one hS_pos]
          dsimp only [S]
          linarith
        have hnonneg : 0 ≤ S * r ^ 2 - 2 * |L| := by
          rw [hr_sq, mul_div_cancel₀ _ hS_pos.ne', sub_self]
        obtain ⟨p, hp, heq⟩ := exists_caratheodoryExtremalTwo_neg_quad_eq (J := J) hM_pos hr0 hr1
          hnonneg
        refine ⟨p, hp, ?_⟩
        rw [heq]
        change 2 * |L| + 2 * J * r - S * r ^ 2 = 2 * J * r
        rw [hr_sq, mul_div_cancel₀ _ hS_pos.ne']
        ring
      · have h2lt : 2 * |L| * S < J ^ 2 := lt_of_not_ge h2
        rw [simThomasLowerNegBound_of_lt_of_lt h1lt h2lt]
        let r : ℝ := J / S
        have hr0 : 0 ≤ r := div_nonneg hJ hS_pos.le
        have hr1 : r < 1 := (div_lt_one hS_pos).mpr h1lt
        have hnonneg : 0 ≤ S * r ^ 2 - 2 * |L| := by
          have hsub : S * r ^ 2 - 2 * |L| = (J ^ 2 - 2 * |L| * S) / S := by
            dsimp only [r]
            field_simp [hS_pos.ne']
          rw [hsub]
          exact div_nonneg (sub_nonneg.mpr h2lt.le) hS_pos.le
        obtain ⟨p, hp, heq⟩ := exists_caratheodoryExtremalTwo_neg_quad_eq (J := J) hM_pos hr0 hr1
          hnonneg
        refine ⟨p, hp, ?_⟩
        rw [heq]
        change 2 * |L| + 2 * J * (J / S) - S * (J / S) ^ 2 = 2 * |L| + J ^ 2 / S
        field_simp [hS_pos.ne']
        ring

end Attainment

end Complex

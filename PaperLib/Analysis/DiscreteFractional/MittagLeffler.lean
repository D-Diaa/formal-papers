module

public import PaperLib.Analysis.DiscreteFractional.RiemannLiouville

/-!
# Discrete Nabla Mittag-Leffler Kernels and Atangana--Baleanu / Caputo--Fabrizio Operators

This module develops discrete nabla Mittag-Leffler kernels and nonsingular-kernel discrete
fractional operators on unit-stepped real rays:

1. **Discrete nabla Mittag-Leffler functions (`Real.discreteNablaML`,
   `Real.discreteNablaMLOne`)**: defined by the power series
   `∑' k : ℕ, lam ^ k * risingPow t (α * k + β - 1) / Gamma (α * k + β)`, with `lam = 0`, `t = 0`,
   `t = 1`, and `α = 0` specializations, termwise summability on `(n + 1)` for `0 ≤ α`, `0 < β`,
   and `|lam| < 1`, and the AB parameter radius bound `|-(α / (1 - α))| < 1` on `[0, 1 / 2)`.
2. **Fractional sum parameter-shift identity (`DiscreteFractional.nablaFracSum_discreteNablaML`)**:
   applying `nablaFracSum x₀ ν` along `discreteRay (x₀ + 1)` shifts the second parameter from `β`
   to `β + ν`.
3. **Discrete nabla Atangana--Baleanu and Caputo--Fabrizio operators**: definitions, `_def` lemmas,
   congruence, linearity, boundary vanishing, and Riemann--Liouville/Caputo bridges for
   `DiscreteFractional.nablaABSum`, `DiscreteFractional.nablaABRDiff`,
   `DiscreteFractional.nablaABCDiff`, `DiscreteFractional.nablaCFSum`,
   `DiscreteFractional.nablaCFRDiff`, and `DiscreteFractional.nablaCFCDiff`.
4. **Witnesses and sharpness checks**: closed-form evaluations at `α = 0, lam = 1 / 2`, divergence
   at `|lam| = 1` and at the AB threshold `α = 1 / 2`, and off-ray failure of the parameter-shift
   identity.

## Main declarations

* `Real.discreteNablaML`, `Real.discreteNablaMLOne`, `Real.discreteNablaML_def`,
  `Real.discreteNablaMLOne_def`: two- and one-parameter discrete nabla Mittag-Leffler functions.
* `Real.summable_discreteNablaML_term`, `Real.discreteNablaML_zero_lam`,
  `Real.discreteNablaMLOne_zero_lam`, `Real.discreteNablaML_at_zero`,
  `Real.discreteNablaML_at_one`, `Real.discreteNablaML_at_one_eq_inv`,
  `Real.discreteNablaMLOne_at_one`, `Real.discreteNablaMLOne_zero_alpha_natCast`,
  `Real.abs_div_one_sub_lt_one_of_mem_Ico`: summability, specializations, and AB parameter bound.
* `DiscreteFractional.nablaFracSum_discreteNablaML`,
  `DiscreteFractional.nablaFracSum_discreteNablaMLOne`: fractional sum parameter-shift law.
* `DiscreteFractional.nablaABSum`, `DiscreteFractional.nablaABRDiff`,
  `DiscreteFractional.nablaABCDiff`, `DiscreteFractional.nablaCFSum`,
  `DiscreteFractional.nablaCFRDiff`, `DiscreteFractional.nablaCFCDiff`, with `_def`, `_congr`,
  linearity, boundary, and Riemann--Liouville/Caputo relation theorems.
* `Real.discreteNablaMLOne_zero_alpha_half_witness`,
  `Real.not_summable_discreteNablaML_at_one_unit`, `Real.not_summable_discreteNablaMLOne_at_half`,
  `DiscreteFractional.nablaABSum_const_one_witness`,
  `DiscreteFractional.nablaFracSum_discreteNablaML_off_ray_ne`: positive evaluation and sharpness
  witnesses.
-/

@[expose] public section

namespace Real

section DiscreteMittagLeffler

/-- Two-parameter discrete nabla Mittag-Leffler function
`E_{\overline{\alpha, \beta}}(\lambda, t) =
  ∑' k : ℕ, \lambda ^ k * t^{\overline{\alpha k + \beta - 1}} / Γ(\alpha k + \beta)`. -/
noncomputable def discreteNablaML (α β lam t : ℝ) : ℝ :=
  ∑' k : ℕ, lam ^ k * risingPow t (α * k + β - 1) / Gamma (α * k + β)

/-- One-parameter discrete nabla Mittag-Leffler function `E_{\overline{\alpha}}(\lambda, t) =
E_{\overline{\alpha, 1}}(\lambda, t)`. -/
noncomputable def discreteNablaMLOne (α lam t : ℝ) : ℝ :=
  discreteNablaML α 1 lam t

/-- Unfolding identity for `Real.discreteNablaML`. -/
theorem discreteNablaML_def (α β lam t : ℝ) :
    discreteNablaML α β lam t =
      ∑' k : ℕ, lam ^ k * risingPow t (α * k + β - 1) / Gamma (α * k + β) :=
  rfl

/-- Unfolding identity for `Real.discreteNablaMLOne`. -/
theorem discreteNablaMLOne_def (α lam t : ℝ) :
    discreteNablaMLOne α lam t = discreteNablaML α 1 lam t :=
  rfl

private lemma ascPochhammer_nonneg_of_pos (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ (ascPochhammer ℝ n).eval γ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

private lemma ascPochhammer_le_pow_of_pos (n : ℕ) {γ M : ℝ} (hγ : 0 < γ) (hM : γ + n ≤ M) :
    (ascPochhammer ℝ n).eval γ ≤ M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, pow_succ]
    have hle : γ + n ≤ M := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    exact mul_le_mul (ih hle) hle (by positivity) (pow_nonneg (by linarith) n)

private lemma multichoose_le_of_pos (n : ℕ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (k : ℕ) :
    0 ≤ Ring.multichoose (α * k + β) n ∧
      Ring.multichoose (α * k + β) n ≤ (α + β + n) ^ n / (n.factorial : ℝ) * ((k : ℝ) + 1) ^ n := by
  have hγ : 0 < α * (k : ℝ) + β := by positivity
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α * (k : ℝ) + β) n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hnonneg : 0 ≤ Ring.multichoose (α * (k : ℝ) + β) n := by
    have := ascPochhammer_nonneg_of_pos n hγ
    rw [← hm] at this
    exact nonneg_of_mul_nonneg_right this hfac
  refine ⟨hnonneg, ?_⟩
  have hbd : α * (k : ℝ) + β + (n : ℝ) ≤ (α + β + n) * ((k : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hpow := ascPochhammer_le_pow_of_pos n hγ hbd
  rw [← hm, mul_pow] at hpow
  rw [div_mul_eq_mul_div, le_div_iff₀ hfac, mul_comm]
  exact hpow

/-- Termwise summability of the discrete nabla Mittag-Leffler series at `t = n + 1` whenever
`0 ≤ α`, `0 < β`, and `|lam| < 1`. -/
theorem summable_discreteNablaML_term {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hlam : |lam| < 1) (n : ℕ) :
    Summable (fun k : ℕ ↦
      lam ^ k * risingPow ((n : ℝ) + 1) (α * k + β - 1) / Gamma (α * k + β)) := by
  let C : ℝ := (α + β + n) ^ n / (n.factorial : ℝ) * (2 : ℝ) ^ n
  have hpow_maj : Summable (fun k : ℕ ↦ C * ((k : ℝ) ^ n * |lam| ^ k + |lam| ^ k)) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ n * |lam| ^ k) := by
      have h := summable_norm_pow_mul_geometric_of_norm_lt_one n (r := |lam|) (by simpa using hlam)
      refine h.congr fun k ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
    have h2 : Summable (fun k : ℕ ↦ |lam| ^ k) :=
      summable_geometric_of_lt_one (abs_nonneg lam) hlam
    exact (h1.add h2).mul_left C
  refine Summable.of_norm_bounded hpow_maj fun k ↦ ?_
  have hγpos : 0 < α * (k : ℝ) + β := by positivity
  have hΓne : Gamma (α * (k : ℝ) + β) ≠ 0 := (Gamma_pos_of_pos hγpos).ne'
  rw [mul_div_assoc, risingPow_natCast_sub_one_div_Gamma hΓne n]
  obtain ⟨hnn, hle⟩ := multichoose_le_of_pos n hα hβ k
  have hk1 : ((k : ℝ) + 1) ^ n ≤ (2 : ℝ) ^ n * ((k : ℝ) ^ n + 1) := by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_pow]
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h0 : (1 : ℝ) ≤ (0 : ℝ) ^ n + 1 := le_add_of_nonneg_left (pow_nonneg le_rfl n)
      nlinarith
    | succ m =>
      have hm : (m + 1 : ℝ) + 1 ≤ 2 * (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      calc (((m + 1 : ℕ) : ℝ) + 1) ^ n
          ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ n := by
            push_cast
            exact pow_le_pow_left₀ (by positivity) hm n
        _ = (2 : ℝ) ^ n * ((m + 1 : ℕ) : ℝ) ^ n := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ n * (((m + 1 : ℕ) : ℝ) ^ n + 1) := by gcongr; linarith
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
  calc |lam| ^ k * Ring.multichoose (α * (k : ℝ) + β) n
      ≤ |lam| ^ k * ((α + β + n) ^ n / (n.factorial : ℝ) * ((k : ℝ) + 1) ^ n) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ |lam| ^ k * ((α + β + n) ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ n * ((k : ℝ) ^ n + 1))) := by
        gcongr
    _ = C * ((k : ℝ) ^ n * |lam| ^ k + |lam| ^ k) := by
        dsimp only [C]
        ring

/-- Evaluating `discreteNablaML` at `lam = 0`. -/
@[simp, grind =]
theorem discreteNablaML_zero_lam (α β t : ℝ) :
    discreteNablaML α β 0 t = risingPow t (β - 1) / Gamma β := by
  rw [discreteNablaML_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- Evaluating `discreteNablaMLOne` at `lam = 0`. -/
@[simp, grind =]
theorem discreteNablaMLOne_zero_lam (α t : ℝ) :
    discreteNablaMLOne α 0 t = risingPow t 0 / Gamma 1 := by
  simp [discreteNablaMLOne_def]

/-- Evaluating `discreteNablaML` at `t = 0` yields `0` under Mathlib's totalized `Gamma 0 = 0`. -/
@[simp, grind =]
theorem discreteNablaML_at_zero (α β lam : ℝ) :
    discreteNablaML α β lam 0 = 0 := by
  rw [discreteNablaML_def]
  simp [risingPow_zero_eq_zero]

/-- Evaluating `discreteNablaML` at `t = 1` reduces to the geometric series `∑' k : ℕ, lam ^ k`
whenever `0 ≤ α` and `0 < β`. -/
theorem discreteNablaML_at_one {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    discreteNablaML α β lam 1 = ∑' k : ℕ, lam ^ k := by
  rw [discreteNablaML_def]
  refine tsum_congr fun k ↦ ?_
  have hγpos : 0 < α * (k : ℝ) + β := by positivity
  have hΓne : Gamma (α * (k : ℝ) + β) ≠ 0 := (Gamma_pos_of_pos hγpos).ne'
  rw [mul_div_assoc, risingPow_def, Gamma_one, div_one, add_sub_cancel, div_self hΓne, mul_one]

/-- Closed-form geometric evaluation of `discreteNablaML` at `t = 1` when `0 ≤ α`, `0 < β`, and
`|lam| < 1`. -/
theorem discreteNablaML_at_one_eq_inv {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hlam : |lam| < 1) :
    discreteNablaML α β lam 1 = (1 - lam)⁻¹ := by
  rw [discreteNablaML_at_one hα hβ, tsum_geometric_of_abs_lt_one hlam]

/-- Closed-form geometric evaluation of `discreteNablaMLOne` at `t = 1` when `0 ≤ α` and
`|lam| < 1`. -/
theorem discreteNablaMLOne_at_one {α lam : ℝ} (hα : 0 ≤ α) (hlam : |lam| < 1) :
    discreteNablaMLOne α lam 1 = (1 - lam)⁻¹ :=
  discreteNablaML_at_one_eq_inv hα zero_lt_one hlam

/-- Evaluating `discreteNablaMLOne` at order `α = 0` and positive integer shift `n + 1` yields
`(1 - lam)⁻¹` whenever `|lam| < 1`. -/
theorem discreteNablaMLOne_zero_alpha_natCast {lam : ℝ} (hlam : |lam| < 1) (n : ℕ) :
    discreteNablaMLOne 0 lam ((n : ℝ) + 1) = (1 - lam)⁻¹ := by
  rw [discreteNablaMLOne_def, discreteNablaML_def]
  have hcongr :
      (∑' k : ℕ, lam ^ k * risingPow ((n : ℝ) + 1) (0 * k + 1 - 1) / Gamma (0 * k + 1)) =
        ∑' k : ℕ, lam ^ k := by
    refine tsum_congr fun k ↦ ?_
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [zero_mul, zero_add, sub_self, Gamma_one, div_one,
      risingPow_zero _ (Gamma_pos_of_pos hn).ne', mul_one]
  rw [hcongr, tsum_geometric_of_abs_lt_one hlam]

/-- Parameter radius bound for the discrete Atangana--Baleanu kernel: `|-(α / (1 - α))| < 1`
for `α ∈ [0, 1 / 2)`. -/
theorem abs_div_one_sub_lt_one_of_mem_Ico {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1 / 2) :
    |-(α / (1 - α))| < 1 := by
  have hpos : 0 < 1 - α := by linarith
  rw [abs_neg, abs_of_nonneg (div_nonneg h0 hpos.le), div_lt_one hpos]
  linarith

/-- Positive evaluation witness for `discreteNablaMLOne` at `α = 0`, `lam = 1 / 2`, `t = 2`:
`discreteNablaMLOne 0 (1 / 2) 2 = 2`. -/
theorem discreteNablaMLOne_zero_alpha_half_witness :
    discreteNablaMLOne 0 (1 / 2) 2 = 2 := by
  have h := discreteNablaMLOne_zero_alpha_natCast (lam := (1 / 2 : ℝ)) (by norm_num) 1
  norm_num at h
  exact h

/-- Divergence witness at `|lam| = 1`: at `lam = 1` and `t = 1` (`n = 0`), the discrete nabla
Mittag-Leffler series fails to be summable for every `0 ≤ α` and `0 < β`. -/
theorem not_summable_discreteNablaML_at_one_unit {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    ¬ Summable (fun k : ℕ ↦
      (1 : ℝ) ^ k * risingPow ((0 : ℕ) + 1 : ℝ) (α * k + β - 1) / Gamma (α * k + β)) := by
  intro hs
  have hconst :
      (fun k : ℕ ↦
        (1 : ℝ) ^ k * risingPow ((0 : ℕ) + 1 : ℝ) (α * k + β - 1) / Gamma (α * k + β)) =
        fun _ : ℕ ↦ (1 : ℝ) := by
    ext k
    have hγpos : 0 < α * (k : ℝ) + β := by positivity
    have hΓne : Gamma (α * (k : ℝ) + β) ≠ 0 := (Gamma_pos_of_pos hγpos).ne'
    rw [one_pow, one_mul, Nat.cast_zero, zero_add, risingPow_def, Gamma_one, div_one,
      add_sub_cancel, div_self hΓne]
  rw [hconst] at hs
  have h0 := hs.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- Sharpness witness for `abs_div_one_sub_lt_one_of_mem_Ico`: at the endpoint `α = 1 / 2`,
`-(α / (1 - α)) = -1` has absolute value `1`, and the discrete nabla Mittag-Leffler series at
`t = 1` diverges. -/
theorem not_summable_discreteNablaMLOne_at_half :
    |-( (1 / 2 : ℝ) / (1 - 1 / 2) )| = 1 ∧
      ¬ Summable (fun k : ℕ ↦
        (-( (1 / 2 : ℝ) / (1 - 1 / 2) )) ^ k *
          risingPow ((0 : ℕ) + 1 : ℝ) ((1 / 2 : ℝ) * k + 1 - 1) /
            Gamma ((1 / 2 : ℝ) * k + 1)) := by
  refine ⟨by norm_num, ?_⟩
  intro hs
  have hneg : -( (1 / 2 : ℝ) / (1 - 1 / 2) ) = -1 := by norm_num
  have hterm :
      (fun k : ℕ ↦
        (-( (1 / 2 : ℝ) / (1 - 1 / 2) )) ^ k *
          risingPow ((0 : ℕ) + 1 : ℝ) ((1 / 2 : ℝ) * k + 1 - 1) /
            Gamma ((1 / 2 : ℝ) * k + 1)) =
        fun k : ℕ ↦ (-1 : ℝ) ^ k := by
    ext k
    have hγpos : 0 < (1 / 2 : ℝ) * (k : ℝ) + 1 := by positivity
    have hΓne : Gamma ((1 / 2 : ℝ) * (k : ℝ) + 1) ≠ 0 := (Gamma_pos_of_pos hγpos).ne'
    rw [hneg, mul_div_assoc, Nat.cast_zero, zero_add, risingPow_def, Gamma_one, div_one,
      add_sub_cancel, div_self hΓne, mul_one]
  rw [hterm] at hs
  have hnorm : (fun k : ℕ ↦ ‖(-1 : ℝ) ^ k‖) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext k
    simp
  have hs' := hs.norm
  rw [hnorm] at hs'
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs'.tendsto_atTop_zero)

end DiscreteMittagLeffler

end Real

namespace DiscreteFractional

section ParameterShift

/-- **Parameter-shift identity for `discreteNablaML`**: for `0 < ν`, `0 ≤ α`, `0 < β`,
`|lam| < 1`, and `x ∈ discreteRay (x₀ + 1)`, applying `nablaFracSum x₀ ν` to
`s ↦ Real.discreteNablaML α β lam (s - x₀)` yields `Real.discreteNablaML α (β + ν) lam (x - x₀)`.
-/
theorem nablaFracSum_discreteNablaML {x₀ ν α β lam x : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hβ : 0 < β) (hlam : |lam| < 1) (hx : x ∈ discreteRay (x₀ + 1)) :
    nablaFracSum x₀ ν (fun s ↦ Real.discreteNablaML α β lam (s - x₀)) x =
      Real.discreteNablaML α (β + ν) lam (x - x₀) := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  let term : ℕ → ℝ → ℝ := fun k s ↦
    lam ^ k * Real.risingPow (s - x₀) (α * k + β - 1) / Real.Gamma (α * k + β)
  have hsum_j : ∀ j ∈ Finset.range (n + 1),
      Summable (fun k : ℕ ↦
        (Real.Gamma ν)⁻¹ *
          (Real.risingPow ((x₀ + 1) + (n : ℝ) - (((x₀ + 1) + (j : ℝ)) - 1)) (ν - 1) *
            term k ((x₀ + 1) + (j : ℝ)))) := by
    intro j _
    have hs : Summable (fun k : ℕ ↦ term k ((x₀ + 1) + (j : ℝ))) := by
      simpa only [term, show (x₀ + 1) + (j : ℝ) - x₀ = (j : ℝ) + 1 by ring] using
        Real.summable_discreteNablaML_term hα hβ hlam j
    exact (hs.mul_left _).mul_left _
  rw [nablaFracSum_def, hn, raySum_add_natCast, Finset.mul_sum]
  have hrewrite :
      ∑ j ∈ Finset.range (n + 1),
          (Real.Gamma ν)⁻¹ *
            (Real.risingPow ((x₀ + 1) + (n : ℝ) - (((x₀ + 1) + (j : ℝ)) - 1)) (ν - 1) *
              Real.discreteNablaML α β lam ((x₀ + 1) + (j : ℝ) - x₀)) =
        ∑ j ∈ Finset.range (n + 1), ∑' k : ℕ,
          (Real.Gamma ν)⁻¹ *
            (Real.risingPow ((x₀ + 1) + (n : ℝ) - (((x₀ + 1) + (j : ℝ)) - 1)) (ν - 1) *
              term k ((x₀ + 1) + (j : ℝ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.discreteNablaML_def, ← tsum_mul_left, ← tsum_mul_left]
  rw [hrewrite, ← Summable.tsum_finsetSum hsum_j, Real.discreteNablaML_def]
  refine tsum_congr fun k ↦ ?_
  have hback :
      ∑ j ∈ Finset.range (n + 1),
          (Real.Gamma ν)⁻¹ *
            (Real.risingPow ((x₀ + 1) + (n : ℝ) - (((x₀ + 1) + (j : ℝ)) - 1)) (ν - 1) *
              term k ((x₀ + 1) + (j : ℝ))) =
        nablaFracSum x₀ ν (term k) x := by
    rw [nablaFracSum_def, hn, raySum_add_natCast, Finset.mul_sum]
  rw [hback]
  have hterm_eq :
      term k = fun s ↦
        lam ^ k * (Real.risingPow (s - x₀) (α * k + β - 1) / Real.Gamma ((α * k + β - 1) + 1)) := by
    ext s
    dsimp only [term]
    rw [sub_add_cancel, mul_div_assoc]
  rw [hterm_eq, nablaFracSum_smul]
  have hμ : -1 < α * (k : ℝ) + β - 1 := by
    have : 0 ≤ α * (k : ℝ) := mul_nonneg hα (Nat.cast_nonneg k)
    linarith
  have hmem : x ∈ discreteRay (x₀ + 1) := by
    rw [hn]
    exact add_natCast_mem_discreteRay (x₀ + 1) n
  rw [nablaFracSum_risingPow_div_Gamma hν hμ hmem]
  have h1 : ν + (α * (k : ℝ) + β - 1) = α * (k : ℝ) + (β + ν) - 1 := by ring
  have h2 : (α * (k : ℝ) + β - 1) + 1 + ν = α * (k : ℝ) + (β + ν) := by ring
  rw [h1, h2, mul_div_assoc, ← hn]

/-- Parameter-shift specialization for `Real.discreteNablaMLOne`. -/
theorem nablaFracSum_discreteNablaMLOne {x₀ ν α lam x : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hlam : |lam| < 1) (hx : x ∈ discreteRay (x₀ + 1)) :
    nablaFracSum x₀ ν (fun s ↦ Real.discreteNablaMLOne α lam (s - x₀)) x =
      Real.discreteNablaML α (1 + ν) lam (x - x₀) :=
  nablaFracSum_discreteNablaML hν hα zero_lt_one hlam hx

end ParameterShift

section ABCFOperators

/-- Discrete nabla Atangana--Baleanu fractional sum of order `α` starting at `x₀` with normalizing
weight function `B`. -/
noncomputable def nablaABSum (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - α) / B α * y x + α / B α * nablaFracSum x₀ α y x

/-- Discrete nabla Atangana--Baleanu Riemann--Liouville fractional difference of order `α` starting
at `x₀` with normalizing weight function `B`. -/
noncomputable def nablaABRDiff (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  B α / (1 - α) * backwardDiff (1 : ℝ)
    (fun z ↦ raySum (x₀ + 1) z
      (fun s ↦ y s * Real.discreteNablaMLOne α (-(α / (1 - α))) (z - (s - 1)))) x

/-- Discrete nabla Atangana--Baleanu Caputo fractional difference of order `α` starting at `x₀`
with normalizing weight function `B`. -/
noncomputable def nablaABCDiff (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  B α / (1 - α) * raySum (x₀ + 1) x
    (fun s ↦ backwardDiff (1 : ℝ) y s *
      Real.discreteNablaMLOne α (-(α / (1 - α))) (x - (s - 1)))

/-- Discrete nabla Caputo--Fabrizio fractional sum of order `α` starting at `x₀` with normalizing
weight function `B`. -/
noncomputable def nablaCFSum (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - α) / B α * y x + α / B α * raySum (x₀ + 1) x y

/-- Discrete nabla Caputo--Fabrizio Riemann--Liouville fractional difference of order `α` starting
at `x₀` with normalizing weight function `B`. -/
noncomputable def nablaCFRDiff (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  B α / (1 - α) * backwardDiff (1 : ℝ)
    (fun z ↦ raySum (x₀ + 1) z (fun s ↦ y s * (1 - α) ^ (z - (s - 1)))) x

/-- Discrete nabla Caputo--Fabrizio Caputo fractional difference of order `α` starting at `x₀` with
normalizing weight function `B`. -/
noncomputable def nablaCFCDiff (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  B α / (1 - α) * raySum (x₀ + 1) x
    (fun s ↦ backwardDiff (1 : ℝ) y s * (1 - α) ^ (x - (s - 1)))

/-- Unfolding identity for `DiscreteFractional.nablaABSum`. -/
theorem nablaABSum_def (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaABSum B x₀ α y x = (1 - α) / B α * y x + α / B α * nablaFracSum x₀ α y x :=
  rfl

/-- Unfolding identity for `DiscreteFractional.nablaABRDiff`. -/
theorem nablaABRDiff_def (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaABRDiff B x₀ α y x =
      B α / (1 - α) * backwardDiff (1 : ℝ)
        (fun z ↦ raySum (x₀ + 1) z
          (fun s ↦ y s * Real.discreteNablaMLOne α (-(α / (1 - α))) (z - (s - 1)))) x :=
  rfl

/-- Unfolding identity for `DiscreteFractional.nablaABCDiff`. -/
theorem nablaABCDiff_def (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaABCDiff B x₀ α y x =
      B α / (1 - α) * raySum (x₀ + 1) x
        (fun s ↦ backwardDiff (1 : ℝ) y s *
          Real.discreteNablaMLOne α (-(α / (1 - α))) (x - (s - 1))) :=
  rfl

/-- Unfolding identity for `DiscreteFractional.nablaCFSum`. -/
theorem nablaCFSum_def (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCFSum B x₀ α y x = (1 - α) / B α * y x + α / B α * raySum (x₀ + 1) x y :=
  rfl

/-- Unfolding identity for `DiscreteFractional.nablaCFRDiff`. -/
theorem nablaCFRDiff_def (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCFRDiff B x₀ α y x =
      B α / (1 - α) * backwardDiff (1 : ℝ)
        (fun z ↦ raySum (x₀ + 1) z (fun s ↦ y s * (1 - α) ^ (z - (s - 1)))) x :=
  rfl

/-- Unfolding identity for `DiscreteFractional.nablaCFCDiff`. -/
theorem nablaCFCDiff_def (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCFCDiff B x₀ α y x =
      B α / (1 - α) * raySum (x₀ + 1) x
        (fun s ↦ backwardDiff (1 : ℝ) y s * (1 - α) ^ (x - (s - 1))) :=
  rfl

/-- Congruence for `nablaABSum`. -/
theorem nablaABSum_congr {B : ℝ → ℝ} {x₀ α x : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hx : y₁ x = y₂ x) (h : ∀ s ∈ discreteRay (x₀ + 1), s ≤ x → y₁ s = y₂ s) :
    nablaABSum B x₀ α y₁ x = nablaABSum B x₀ α y₂ x := by
  rw [nablaABSum_def, nablaABSum_def, hx, nablaFracSum_congr h]

/-- Congruence for `nablaABRDiff`. -/
theorem nablaABRDiff_congr {B : ℝ → ℝ} {x₀ α x : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h : ∀ s ∈ discreteRay (x₀ + 1), s ≤ x → y₁ s = y₂ s) :
    nablaABRDiff B x₀ α y₁ x = nablaABRDiff B x₀ α y₂ x := by
  rw [nablaABRDiff_def, nablaABRDiff_def, backwardDiff_apply, backwardDiff_apply]
  congr 2
  · exact raySum_congr fun s hs hle ↦ by rw [h s hs hle]
  · exact raySum_congr fun s hs hle ↦ by rw [h s hs (by linarith)]

/-- Congruence for `nablaABCDiff`. -/
theorem nablaABCDiff_congr {B : ℝ → ℝ} {x₀ α x : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h : ∀ s ∈ discreteRay x₀, s ≤ x → y₁ s = y₂ s) :
    nablaABCDiff B x₀ α y₁ x = nablaABCDiff B x₀ α y₂ x := by
  rw [nablaABCDiff_def, nablaABCDiff_def]
  congr 1
  refine raySum_congr fun s hs hle ↦ ?_
  rw [backwardDiff_apply, backwardDiff_apply,
    h s (discreteRay_add_one_subset x₀ hs) hle,
    h (s - 1) (sub_one_mem_discreteRay_of_mem_succ hs) (by linarith)]

/-- Congruence for `nablaCFSum`. -/
theorem nablaCFSum_congr {B : ℝ → ℝ} {x₀ α x : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hx : y₁ x = y₂ x) (h : ∀ s ∈ discreteRay (x₀ + 1), s ≤ x → y₁ s = y₂ s) :
    nablaCFSum B x₀ α y₁ x = nablaCFSum B x₀ α y₂ x := by
  rw [nablaCFSum_def, nablaCFSum_def, hx, raySum_congr h]

/-- Congruence for `nablaCFRDiff`. -/
theorem nablaCFRDiff_congr {B : ℝ → ℝ} {x₀ α x : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h : ∀ s ∈ discreteRay (x₀ + 1), s ≤ x → y₁ s = y₂ s) :
    nablaCFRDiff B x₀ α y₁ x = nablaCFRDiff B x₀ α y₂ x := by
  rw [nablaCFRDiff_def, nablaCFRDiff_def, backwardDiff_apply, backwardDiff_apply]
  congr 2
  · exact raySum_congr fun s hs hle ↦ by rw [h s hs hle]
  · exact raySum_congr fun s hs hle ↦ by rw [h s hs (by linarith)]

/-- Congruence for `nablaCFCDiff`. -/
theorem nablaCFCDiff_congr {B : ℝ → ℝ} {x₀ α x : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h : ∀ s ∈ discreteRay x₀, s ≤ x → y₁ s = y₂ s) :
    nablaCFCDiff B x₀ α y₁ x = nablaCFCDiff B x₀ α y₂ x := by
  rw [nablaCFCDiff_def, nablaCFCDiff_def]
  congr 1
  refine raySum_congr fun s hs hle ↦ ?_
  rw [backwardDiff_apply, backwardDiff_apply,
    h s (discreteRay_add_one_subset x₀ hs) hle,
    h (s - 1) (sub_one_mem_discreteRay_of_mem_succ hs) (by linarith)]

/-- `nablaABSum` vanishes on the zero function. -/
@[simp]
theorem nablaABSum_zero (B : ℝ → ℝ) (x₀ α x : ℝ) :
    nablaABSum B x₀ α (fun _ ↦ 0) x = 0 := by
  simp [nablaABSum_def]

/-- Additivity of `nablaABSum`. -/
theorem nablaABSum_add (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaABSum B x₀ α (fun s ↦ y₁ s + y₂ s) x =
      nablaABSum B x₀ α y₁ x + nablaABSum B x₀ α y₂ x := by
  simp only [nablaABSum_def, nablaFracSum_add]
  ring

/-- Subtractivity of `nablaABSum`. -/
theorem nablaABSum_sub (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaABSum B x₀ α (fun s ↦ y₁ s - y₂ s) x =
      nablaABSum B x₀ α y₁ x - nablaABSum B x₀ α y₂ x := by
  simp only [nablaABSum_def, nablaFracSum_sub]
  ring

/-- Negation commutes with `nablaABSum`. -/
theorem nablaABSum_neg (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaABSum B x₀ α (fun s ↦ -y s) x = -nablaABSum B x₀ α y x := by
  simpa using nablaABSum_sub B x₀ α (fun _ ↦ 0) y x

/-- Scalar homogeneity of `nablaABSum`. -/
theorem nablaABSum_smul (B : ℝ → ℝ) (x₀ α c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaABSum B x₀ α (fun s ↦ c * y s) x = c * nablaABSum B x₀ α y x := by
  simp only [nablaABSum_def, nablaFracSum_smul]
  ring

private lemma backwardDiff_raySum_kernel_add (x₀ : ℝ) (K : ℝ → ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    backwardDiff (1 : ℝ)
        (fun z ↦ raySum (x₀ + 1) z (fun s ↦ (y₁ s + y₂ s) * K (z - (s - 1)))) x =
      backwardDiff (1 : ℝ) (fun z ↦ raySum (x₀ + 1) z (fun s ↦ y₁ s * K (z - (s - 1)))) x +
        backwardDiff (1 : ℝ) (fun z ↦ raySum (x₀ + 1) z (fun s ↦ y₂ s * K (z - (s - 1)))) x := by
  simp only [backwardDiff_apply]
  have h : ∀ z, raySum (x₀ + 1) z (fun s ↦ (y₁ s + y₂ s) * K (z - (s - 1))) =
      raySum (x₀ + 1) z (fun s ↦ y₁ s * K (z - (s - 1))) +
        raySum (x₀ + 1) z (fun s ↦ y₂ s * K (z - (s - 1))) := by
    intro z
    rw [← raySum_add]
    exact raySum_congr fun s _ _ ↦ add_mul _ _ _
  rw [h x, h (x - 1)]
  ring

private lemma backwardDiff_raySum_kernel_sub (x₀ : ℝ) (K : ℝ → ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    backwardDiff (1 : ℝ)
        (fun z ↦ raySum (x₀ + 1) z (fun s ↦ (y₁ s - y₂ s) * K (z - (s - 1)))) x =
      backwardDiff (1 : ℝ) (fun z ↦ raySum (x₀ + 1) z (fun s ↦ y₁ s * K (z - (s - 1)))) x -
        backwardDiff (1 : ℝ) (fun z ↦ raySum (x₀ + 1) z (fun s ↦ y₂ s * K (z - (s - 1)))) x := by
  simp only [backwardDiff_apply]
  have h : ∀ z, raySum (x₀ + 1) z (fun s ↦ (y₁ s - y₂ s) * K (z - (s - 1))) =
      raySum (x₀ + 1) z (fun s ↦ y₁ s * K (z - (s - 1))) -
        raySum (x₀ + 1) z (fun s ↦ y₂ s * K (z - (s - 1))) := by
    intro z
    rw [← raySum_sub]
    exact raySum_congr fun s _ _ ↦ sub_mul _ _ _
  rw [h x, h (x - 1)]
  ring

private lemma backwardDiff_raySum_kernel_smul (x₀ c : ℝ) (K : ℝ → ℝ) (y : ℝ → ℝ) (x : ℝ) :
    backwardDiff (1 : ℝ)
        (fun z ↦ raySum (x₀ + 1) z (fun s ↦ (c * y s) * K (z - (s - 1)))) x =
      c * backwardDiff (1 : ℝ) (fun z ↦ raySum (x₀ + 1) z (fun s ↦ y s * K (z - (s - 1)))) x := by
  simp only [backwardDiff_apply]
  have h : ∀ z, raySum (x₀ + 1) z (fun s ↦ (c * y s) * K (z - (s - 1))) =
      c * raySum (x₀ + 1) z (fun s ↦ y s * K (z - (s - 1))) := by
    intro z
    rw [← raySum_const_mul]
    exact raySum_congr fun s _ _ ↦ mul_assoc _ _ _
  rw [h x, h (x - 1)]
  ring

private lemma raySum_backwardDiff_kernel_add (x₀ : ℝ) (K : ℝ → ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) (fun s ↦ y₁ s + y₂ s) s * K (x - (s - 1))) =
      raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) y₁ s * K (x - (s - 1))) +
        raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) y₂ s * K (x - (s - 1))) := by
  rw [← raySum_add]
  refine raySum_congr fun s _ _ ↦ ?_
  simp only [backwardDiff_apply]
  ring

private lemma raySum_backwardDiff_kernel_sub (x₀ : ℝ) (K : ℝ → ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) (fun s ↦ y₁ s - y₂ s) s * K (x - (s - 1))) =
      raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) y₁ s * K (x - (s - 1))) -
        raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) y₂ s * K (x - (s - 1))) := by
  rw [← raySum_sub]
  refine raySum_congr fun s _ _ ↦ ?_
  simp only [backwardDiff_apply]
  ring

private lemma raySum_backwardDiff_kernel_smul (x₀ c : ℝ) (K : ℝ → ℝ) (y : ℝ → ℝ) (x : ℝ) :
    raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) (fun s ↦ c * y s) s * K (x - (s - 1))) =
      c * raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) y s * K (x - (s - 1))) := by
  rw [← raySum_const_mul]
  refine raySum_congr fun s _ _ ↦ ?_
  simp only [backwardDiff_apply]
  ring

/-- `nablaABRDiff` vanishes on the zero function. -/
@[simp]
theorem nablaABRDiff_zero (B : ℝ → ℝ) (x₀ α x : ℝ) :
    nablaABRDiff B x₀ α (fun _ ↦ 0) x = 0 := by
  simp [nablaABRDiff_def]

/-- Additivity of `nablaABRDiff`. -/
theorem nablaABRDiff_add (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaABRDiff B x₀ α (fun s ↦ y₁ s + y₂ s) x =
      nablaABRDiff B x₀ α y₁ x + nablaABRDiff B x₀ α y₂ x := by
  rw [nablaABRDiff_def, nablaABRDiff_def, nablaABRDiff_def,
    backwardDiff_raySum_kernel_add, mul_add]

/-- Subtractivity of `nablaABRDiff`. -/
theorem nablaABRDiff_sub (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaABRDiff B x₀ α (fun s ↦ y₁ s - y₂ s) x =
      nablaABRDiff B x₀ α y₁ x - nablaABRDiff B x₀ α y₂ x := by
  rw [nablaABRDiff_def, nablaABRDiff_def, nablaABRDiff_def,
    backwardDiff_raySum_kernel_sub, mul_sub]

/-- Negation commutes with `nablaABRDiff`. -/
theorem nablaABRDiff_neg (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaABRDiff B x₀ α (fun s ↦ -y s) x = -nablaABRDiff B x₀ α y x := by
  simpa using nablaABRDiff_sub B x₀ α (fun _ ↦ 0) y x

/-- Scalar homogeneity of `nablaABRDiff`. -/
theorem nablaABRDiff_smul (B : ℝ → ℝ) (x₀ α c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaABRDiff B x₀ α (fun s ↦ c * y s) x = c * nablaABRDiff B x₀ α y x := by
  rw [nablaABRDiff_def, nablaABRDiff_def, backwardDiff_raySum_kernel_smul, mul_left_comm]

/-- `nablaABCDiff` vanishes on the zero function. -/
@[simp]
theorem nablaABCDiff_zero (B : ℝ → ℝ) (x₀ α x : ℝ) :
    nablaABCDiff B x₀ α (fun _ ↦ 0) x = 0 := by
  simp [nablaABCDiff_def, backwardDiff_apply]

/-- Additivity of `nablaABCDiff`. -/
theorem nablaABCDiff_add (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaABCDiff B x₀ α (fun s ↦ y₁ s + y₂ s) x =
      nablaABCDiff B x₀ α y₁ x + nablaABCDiff B x₀ α y₂ x := by
  rw [nablaABCDiff_def, nablaABCDiff_def, nablaABCDiff_def,
    raySum_backwardDiff_kernel_add, mul_add]

/-- Subtractivity of `nablaABCDiff`. -/
theorem nablaABCDiff_sub (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaABCDiff B x₀ α (fun s ↦ y₁ s - y₂ s) x =
      nablaABCDiff B x₀ α y₁ x - nablaABCDiff B x₀ α y₂ x := by
  rw [nablaABCDiff_def, nablaABCDiff_def, nablaABCDiff_def,
    raySum_backwardDiff_kernel_sub, mul_sub]

/-- Negation commutes with `nablaABCDiff`. -/
theorem nablaABCDiff_neg (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaABCDiff B x₀ α (fun s ↦ -y s) x = -nablaABCDiff B x₀ α y x := by
  simpa using nablaABCDiff_sub B x₀ α (fun _ ↦ 0) y x

/-- Scalar homogeneity of `nablaABCDiff`. -/
theorem nablaABCDiff_smul (B : ℝ → ℝ) (x₀ α c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaABCDiff B x₀ α (fun s ↦ c * y s) x = c * nablaABCDiff B x₀ α y x := by
  rw [nablaABCDiff_def, nablaABCDiff_def, raySum_backwardDiff_kernel_smul, mul_left_comm]

/-- `nablaCFSum` vanishes on the zero function. -/
@[simp]
theorem nablaCFSum_zero (B : ℝ → ℝ) (x₀ α x : ℝ) :
    nablaCFSum B x₀ α (fun _ ↦ 0) x = 0 := by
  simp [nablaCFSum_def]

/-- Additivity of `nablaCFSum`. -/
theorem nablaCFSum_add (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaCFSum B x₀ α (fun s ↦ y₁ s + y₂ s) x =
      nablaCFSum B x₀ α y₁ x + nablaCFSum B x₀ α y₂ x := by
  simp only [nablaCFSum_def, raySum_add]
  ring

/-- Subtractivity of `nablaCFSum`. -/
theorem nablaCFSum_sub (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaCFSum B x₀ α (fun s ↦ y₁ s - y₂ s) x =
      nablaCFSum B x₀ α y₁ x - nablaCFSum B x₀ α y₂ x := by
  simp only [nablaCFSum_def, raySum_sub]
  ring

/-- Negation commutes with `nablaCFSum`. -/
theorem nablaCFSum_neg (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCFSum B x₀ α (fun s ↦ -y s) x = -nablaCFSum B x₀ α y x := by
  simpa using nablaCFSum_sub B x₀ α (fun _ ↦ 0) y x

/-- Scalar homogeneity of `nablaCFSum`. -/
theorem nablaCFSum_smul (B : ℝ → ℝ) (x₀ α c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCFSum B x₀ α (fun s ↦ c * y s) x = c * nablaCFSum B x₀ α y x := by
  simp only [nablaCFSum_def, raySum_const_mul]
  ring

/-- `nablaCFRDiff` vanishes on the zero function. -/
@[simp]
theorem nablaCFRDiff_zero (B : ℝ → ℝ) (x₀ α x : ℝ) :
    nablaCFRDiff B x₀ α (fun _ ↦ 0) x = 0 := by
  simp [nablaCFRDiff_def]

/-- Additivity of `nablaCFRDiff`. -/
theorem nablaCFRDiff_add (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaCFRDiff B x₀ α (fun s ↦ y₁ s + y₂ s) x =
      nablaCFRDiff B x₀ α y₁ x + nablaCFRDiff B x₀ α y₂ x := by
  rw [nablaCFRDiff_def, nablaCFRDiff_def, nablaCFRDiff_def,
    backwardDiff_raySum_kernel_add, mul_add]

/-- Subtractivity of `nablaCFRDiff`. -/
theorem nablaCFRDiff_sub (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaCFRDiff B x₀ α (fun s ↦ y₁ s - y₂ s) x =
      nablaCFRDiff B x₀ α y₁ x - nablaCFRDiff B x₀ α y₂ x := by
  rw [nablaCFRDiff_def, nablaCFRDiff_def, nablaCFRDiff_def,
    backwardDiff_raySum_kernel_sub, mul_sub]

/-- Negation commutes with `nablaCFRDiff`. -/
theorem nablaCFRDiff_neg (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCFRDiff B x₀ α (fun s ↦ -y s) x = -nablaCFRDiff B x₀ α y x := by
  simpa using nablaCFRDiff_sub B x₀ α (fun _ ↦ 0) y x

/-- Scalar homogeneity of `nablaCFRDiff`. -/
theorem nablaCFRDiff_smul (B : ℝ → ℝ) (x₀ α c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCFRDiff B x₀ α (fun s ↦ c * y s) x = c * nablaCFRDiff B x₀ α y x := by
  rw [nablaCFRDiff_def, nablaCFRDiff_def, backwardDiff_raySum_kernel_smul, mul_left_comm]

/-- `nablaCFCDiff` vanishes on the zero function. -/
@[simp]
theorem nablaCFCDiff_zero (B : ℝ → ℝ) (x₀ α x : ℝ) :
    nablaCFCDiff B x₀ α (fun _ ↦ 0) x = 0 := by
  simp [nablaCFCDiff_def, backwardDiff_apply]

/-- Additivity of `nablaCFCDiff`. -/
theorem nablaCFCDiff_add (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaCFCDiff B x₀ α (fun s ↦ y₁ s + y₂ s) x =
      nablaCFCDiff B x₀ α y₁ x + nablaCFCDiff B x₀ α y₂ x := by
  rw [nablaCFCDiff_def, nablaCFCDiff_def, nablaCFCDiff_def,
    raySum_backwardDiff_kernel_add, mul_add]

/-- Subtractivity of `nablaCFCDiff`. -/
theorem nablaCFCDiff_sub (B : ℝ → ℝ) (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaCFCDiff B x₀ α (fun s ↦ y₁ s - y₂ s) x =
      nablaCFCDiff B x₀ α y₁ x - nablaCFCDiff B x₀ α y₂ x := by
  rw [nablaCFCDiff_def, nablaCFCDiff_def, nablaCFCDiff_def,
    raySum_backwardDiff_kernel_sub, mul_sub]

/-- Negation commutes with `nablaCFCDiff`. -/
theorem nablaCFCDiff_neg (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCFCDiff B x₀ α (fun s ↦ -y s) x = -nablaCFCDiff B x₀ α y x := by
  simpa using nablaCFCDiff_sub B x₀ α (fun _ ↦ 0) y x

/-- Scalar homogeneity of `nablaCFCDiff`. -/
theorem nablaCFCDiff_smul (B : ℝ → ℝ) (x₀ α c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCFCDiff B x₀ α (fun s ↦ c * y s) x = c * nablaCFCDiff B x₀ α y x := by
  rw [nablaCFCDiff_def, nablaCFCDiff_def, raySum_backwardDiff_kernel_smul, mul_left_comm]

/-- Boundary vanishing of `nablaABSum` at `x ≤ x₀`. -/
theorem nablaABSum_of_le (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ≤ x₀) :
    nablaABSum B x₀ α y x = (1 - α) / B α * y x := by
  rw [nablaABSum_def, nablaFracSum_of_le x₀ α y hx, mul_zero, add_zero]

/-- Boundary vanishing of `nablaCFSum` at `x ≤ x₀`. -/
theorem nablaCFSum_of_le (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ≤ x₀) :
    nablaCFSum B x₀ α y x = (1 - α) / B α * y x := by
  rw [nablaCFSum_def, raySum_of_lt (by linarith), mul_zero, add_zero]

/-- Boundary vanishing of `nablaABRDiff` at `x ≤ x₀`. -/
theorem nablaABRDiff_of_le (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ≤ x₀) :
    nablaABRDiff B x₀ α y x = 0 := by
  rw [nablaABRDiff_def, backwardDiff_apply, raySum_of_lt (by linarith), raySum_of_lt (by linarith),
    sub_zero, mul_zero]

/-- Boundary vanishing of `nablaABCDiff` at `x ≤ x₀`. -/
theorem nablaABCDiff_of_le (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ≤ x₀) :
    nablaABCDiff B x₀ α y x = 0 := by
  rw [nablaABCDiff_def, raySum_of_lt (by linarith), mul_zero]

/-- Boundary vanishing of `nablaCFRDiff` at `x ≤ x₀`. -/
theorem nablaCFRDiff_of_le (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ≤ x₀) :
    nablaCFRDiff B x₀ α y x = 0 := by
  rw [nablaCFRDiff_def, backwardDiff_apply, raySum_of_lt (by linarith), raySum_of_lt (by linarith),
    sub_zero, mul_zero]

/-- Boundary vanishing of `nablaCFCDiff` at `x ≤ x₀`. -/
theorem nablaCFCDiff_of_le (B : ℝ → ℝ) (x₀ α : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ≤ x₀) :
    nablaCFCDiff B x₀ α y x = 0 := by
  rw [nablaCFCDiff_def, raySum_of_lt (by linarith), mul_zero]

private lemma backwardDiff_raySum_kernel_sub_eq_raySum_backwardDiff {x₀ x : ℝ}
    (hx : x ∈ discreteRay (x₀ + 1)) (y K : ℝ → ℝ) :
    backwardDiff (1 : ℝ)
        (fun z ↦ raySum (x₀ + 1) z (fun s ↦ y s * K (z - (s - 1)))) x =
      raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) y s * K (x - (s - 1))) +
        y x₀ * K (x - x₀) := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [backwardDiff_apply]
  have hrhs :
      raySum (x₀ + 1) x (fun s ↦ backwardDiff (1 : ℝ) y s * K (x - (s - 1))) =
        raySum (x₀ + 1) x (fun s ↦ y s * K (x - (s - 1))) -
          raySum (x₀ + 1) x (fun s ↦ y (s - 1) * K (x - (s - 1))) := by
    rw [← raySum_sub]
    refine raySum_congr fun s _ _ ↦ ?_
    rw [backwardDiff_apply, sub_mul]
  have hshift :
      raySum (x₀ + 1) x (fun s ↦ y (s - 1) * K (x - (s - 1))) =
        y x₀ * K (x - x₀) +
          raySum (x₀ + 1) (x - 1) (fun s ↦ y s * K (x - 1 - (s - 1))) := by
    rw [hn, raySum_add_natCast]
    cases n with
    | zero =>
      rw [Finset.sum_range_one, Nat.cast_zero, add_zero, add_sub_cancel_right,
        raySum_of_lt (by linarith), add_zero]
    | succ m =>
      rw [Finset.sum_range_succ', Nat.cast_zero, add_zero, add_sub_cancel_right]
      have hx1 : (x₀ + 1) + ((m + 1 : ℕ) : ℝ) - 1 = (x₀ + 1) + (m : ℝ) := by
        push_cast
        ring
      rw [hx1, raySum_add_natCast, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg1 : (x₀ + 1) + ((j + 1 : ℕ) : ℝ) - 1 = (x₀ + 1) + (j : ℝ) := by
        push_cast
        ring
      have harg2 : (x₀ + 1) + ((m + 1 : ℕ) : ℝ) - ((x₀ + 1) + (j : ℝ)) =
          ((x₀ + 1) + (m : ℝ)) - (((x₀ + 1) + (j : ℝ)) - 1) := by
        push_cast
        ring
      rw [harg1, harg2]
  rw [hrhs, hshift]
  ring

/-- Bridge between Riemann--Liouville and Caputo discrete nabla Atangana--Baleanu differences on
`discreteRay (x₀ + 1)`. -/
theorem nablaABRDiff_eq_nablaABCDiff_add (B : ℝ → ℝ) {x₀ α x : ℝ}
    (hx : x ∈ discreteRay (x₀ + 1)) (y : ℝ → ℝ) :
    nablaABRDiff B x₀ α y x =
      nablaABCDiff B x₀ α y x +
        B α / (1 - α) * (y x₀ * Real.discreteNablaMLOne α (-(α / (1 - α))) (x - x₀)) := by
  rw [nablaABRDiff_def, nablaABCDiff_def,
    backwardDiff_raySum_kernel_sub_eq_raySum_backwardDiff hx y, mul_add]

/-- Bridge between Riemann--Liouville and Caputo discrete nabla Caputo--Fabrizio differences on
`discreteRay (x₀ + 1)`. -/
theorem nablaCFRDiff_eq_nablaCFCDiff_add (B : ℝ → ℝ) {x₀ α x : ℝ}
    (hx : x ∈ discreteRay (x₀ + 1)) (y : ℝ → ℝ) :
    nablaCFRDiff B x₀ α y x =
      nablaCFCDiff B x₀ α y x + B α / (1 - α) * (y x₀ * (1 - α) ^ (x - x₀)) := by
  rw [nablaCFRDiff_def, nablaCFCDiff_def,
    backwardDiff_raySum_kernel_sub_eq_raySum_backwardDiff hx y (fun t ↦ (1 - α) ^ t), mul_add]

/-- Order-`0` evaluation of `nablaABSum`: `nablaABSum B x₀ 0 y x = y x / B 0`. -/
theorem nablaABSum_zero_alpha (B : ℝ → ℝ) (x₀ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaABSum B x₀ 0 y x = y x / B 0 := by
  rw [nablaABSum_def, sub_zero, zero_div, zero_mul, add_zero, one_div, inv_mul_eq_div]

/-- Order-`0` evaluation of `nablaCFSum`: `nablaCFSum B x₀ 0 y x = y x / B 0`. -/
theorem nablaCFSum_zero_alpha (B : ℝ → ℝ) (x₀ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCFSum B x₀ 0 y x = y x / B 0 := by
  rw [nablaCFSum_def, sub_zero, zero_div, zero_mul, add_zero, one_div, inv_mul_eq_div]

/-- First-step evaluation of `nablaABRDiff` at `x₀ + 1` for `0 ≤ α < 1 / 2`. -/
theorem nablaABRDiff_at_succ (B : ℝ → ℝ) (x₀ : ℝ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1 / 2)
    (y : ℝ → ℝ) :
    nablaABRDiff B x₀ α y (x₀ + 1) = B α * y (x₀ + 1) := by
  have hne : 1 - α ≠ 0 := by linarith
  have hml : Real.discreteNablaMLOne α (-(α / (1 - α))) 1 = 1 - α := by
    rw [Real.discreteNablaMLOne_at_one h0 (Real.abs_div_one_sub_lt_one_of_mem_Ico h0 h1)]
    field_simp [hne]
    ring
  rw [nablaABRDiff_def, backwardDiff_apply, add_sub_cancel_right, raySum_self,
    raySum_of_lt (lt_add_one x₀), sub_zero, show x₀ + 1 - (x₀ + 1 - 1) = 1 by ring, hml]
  field_simp [hne]

/-- First-step evaluation of `nablaCFRDiff` at `x₀ + 1` for `α < 1`. -/
theorem nablaCFRDiff_at_succ (B : ℝ → ℝ) (x₀ : ℝ) {α : ℝ} (h1 : α < 1) (y : ℝ → ℝ) :
    nablaCFRDiff B x₀ α y (x₀ + 1) = B α * y (x₀ + 1) := by
  have hne : 1 - α ≠ 0 := by linarith
  rw [nablaCFRDiff_def, backwardDiff_apply, add_sub_cancel_right, raySum_self,
    raySum_of_lt (lt_add_one x₀), sub_zero, show x₀ + 1 - (x₀ + 1 - 1) = 1 by ring, Real.rpow_one]
  field_simp [hne]

/-- Order-`0` evaluation of `nablaABRDiff` on `discreteRay (x₀ + 1)`:
`nablaABRDiff B x₀ 0 y x = B 0 * y x`. -/
theorem nablaABRDiff_zero_alpha (B : ℝ → ℝ) {x₀ x : ℝ} (hx : x ∈ discreteRay (x₀ + 1))
    (y : ℝ → ℝ) :
    nablaABRDiff B x₀ 0 y x = B 0 * y x := by
  have hml : ∀ z s : ℝ, z ∈ discreteRay (x₀ + 1) → s ∈ discreteRay (x₀ + 1) → s ≤ z →
      Real.discreteNablaMLOne 0 (-(0 / (1 - 0))) (z - (s - 1)) = 1 := by
    intro z s hz hs hsz
    obtain ⟨m, rfl⟩ := eq_add_natCast_of_mem_discreteRay hz
    obtain ⟨k, rfl⟩ := eq_add_natCast_of_mem_discreteRay hs
    have hkm : k ≤ m := by exact_mod_cast (by linarith : (k : ℝ) ≤ m)
    have harg : (x₀ + 1) + (m : ℝ) - (((x₀ + 1) + (k : ℝ)) - 1) = ((m - k : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hkm]
      ring
    rw [zero_div, neg_zero, harg, Real.discreteNablaMLOne_zero_alpha_natCast (by norm_num)]
    norm_num
  have hx1 : raySum (x₀ + 1) x
      (fun s ↦ y s * Real.discreteNablaMLOne 0 (-(0 / (1 - 0))) (x - (s - 1))) =
      raySum (x₀ + 1) x y := by
    refine raySum_congr fun s hs hle ↦ ?_
    rw [hml x s hx hs hle, mul_one]
  have hx0 : raySum (x₀ + 1) (x - 1)
      (fun s ↦ y s * Real.discreteNablaMLOne 0 (-(0 / (1 - 0))) (x - 1 - (s - 1))) =
      raySum (x₀ + 1) (x - 1) y := by
    obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
    cases n with
    | zero =>
      have hlt : x - 1 < x₀ + 1 := by
        rw [hn, Nat.cast_zero, add_zero]
        linarith
      rw [raySum_of_lt hlt, raySum_of_lt hlt]
    | succ m =>
      have hx_pred : x - 1 ∈ discreteRay (x₀ + 1) := by
        refine ⟨m, ?_⟩
        rw [hn]
        push_cast
        ring
      refine raySum_congr fun s hs hle ↦ ?_
      rw [hml (x - 1) s hx_pred hs hle, mul_one]
  have hbd := backwardDiff_raySum_eq_self hx y
  rw [backwardDiff_apply] at hbd
  rw [nablaABRDiff_def, backwardDiff_apply, hx1, hx0, hbd, sub_zero, div_one]

/-- Order-`0` evaluation of `nablaABCDiff` on `discreteRay x₀`:
`nablaABCDiff B x₀ 0 y x = B 0 * (y x - y x₀)`. -/
theorem nablaABCDiff_zero_alpha (B : ℝ → ℝ) {x₀ x : ℝ} (hx : x ∈ discreteRay x₀)
    (y : ℝ → ℝ) :
    nablaABCDiff B x₀ 0 y x = B 0 * (y x - y x₀) := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  cases n with
  | zero =>
    rw [hn, Nat.cast_zero, add_zero, nablaABCDiff_of_le B x₀ 0 y le_rfl, sub_self, mul_zero]
  | succ m =>
    have hcongr : raySum (x₀ + 1) x
        (fun s ↦ backwardDiff (1 : ℝ) y s *
          Real.discreteNablaMLOne 0 (-(0 / (1 - 0))) (x - (s - 1))) =
        raySum (x₀ + 1) x (backwardDiff (1 : ℝ) y) := by
      refine raySum_congr fun s hs hle ↦ ?_
      obtain ⟨k, rfl⟩ := eq_add_natCast_of_mem_discreteRay hs
      have hkm : k ≤ m := by
        have hle' : (k : ℝ) ≤ m := by
          rw [hn] at hle
          push_cast at hle
          linarith
        exact_mod_cast hle'
      have harg : x - (((x₀ + 1) + (k : ℝ)) - 1) = ((m - k : ℕ) : ℝ) + 1 := by
        rw [hn, Nat.cast_sub hkm]
        push_cast
        ring
      rw [zero_div, neg_zero, harg, Real.discreteNablaMLOne_zero_alpha_natCast (by norm_num)]
      norm_num
    rw [nablaABCDiff_def, hcongr, raySum_backwardDiff_eq_sub hx y, sub_zero, div_one]

/-- Geometric evaluation of the discrete nabla Caputo--Fabrizio kernel convolution against `1` for
`0 < α < 1` and `x ∈ discreteRay (x₀ + 1)`. -/
theorem raySum_one_sub_rpow_eq {x₀ α x : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hx : x ∈ discreteRay (x₀ + 1)) :
    raySum (x₀ + 1) x (fun s ↦ (1 - α) ^ (x - (s - 1))) =
      ((1 - α) - (1 - α) ^ (x - x₀ + 1)) / α := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  have hpos : 0 < 1 - α := sub_pos.mpr h1
  have hne : (1 - α) - 1 ≠ 0 := by linarith
  rw [hn, raySum_add_natCast]
  have hcongr :
      ∑ k ∈ Finset.range (n + 1),
          (1 - α) ^ ((x₀ + 1) + (n : ℝ) - (((x₀ + 1) + (k : ℝ)) - 1)) =
        ∑ k ∈ Finset.range (n + 1), (1 - α) ^ (n - k + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : (x₀ + 1) + (n : ℝ) - (((x₀ + 1) + (k : ℝ)) - 1) = ((n - k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hk_le, Nat.cast_one]
      ring
    rw [hexp, Real.rpow_natCast]
  have hrev :
      ∑ k ∈ Finset.range (n + 1), (1 - α) ^ (n - k + 1) =
        (1 - α) * ∑ k ∈ Finset.range (n + 1), (1 - α) ^ k := by
    have hrefl := Finset.sum_range_reflect (fun k ↦ (1 - α) ^ (k + 1)) (n + 1)
    have hmatch :
        ∑ k ∈ Finset.range (n + 1), (1 - α) ^ (n + 1 - 1 - k + 1) =
          ∑ k ∈ Finset.range (n + 1), (1 - α) ^ (n - k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : n + 1 - 1 - k = n - k := by omega
      rw [hsub]
    rw [hmatch] at hrefl
    rw [hrefl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
  rw [hcongr, hrev, geom_sum_eq (by linarith : 1 - α ≠ 1)]
  have hexp_x : ((x₀ + 1) + (n : ℝ) - x₀ + 1) = ((n + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp_x, Real.rpow_natCast]
  have hdiv : ((1 - α) ^ (n + 1) - 1) / ((1 - α) - 1) = (1 - (1 - α) ^ (n + 1)) / α := by
    field_simp [h0.ne', hne]
    ring
  rw [hdiv, pow_succ' _ (n + 1)]
  field_simp [h0.ne']

end ABCFOperators

section Witnesses

/-- Positive evaluation witness for `nablaABSum`: for unit normalization `B ≡ 1`, basepoint `0`,
order `1 / 2`, and constant signal `1`, `nablaABSum (fun _ ↦ 1) 0 (1 / 2) (fun _ ↦ 1) 1 = 1`. -/
theorem nablaABSum_const_one_witness :
    nablaABSum (fun _ ↦ 1) 0 (1 / 2) (fun _ ↦ 1) 1 = 1 := by
  rw [nablaABSum_def, nablaFracSum_const_one_witness.1]
  norm_num

/-- Off-ray negative witness for `nablaFracSum_discreteNablaML`: at `x = 1 / 2 ∉ discreteRay 1`,
`nablaFracSum 0 1 (fun s ↦ Real.discreteNablaML 0 1 (1 / 2) (s - 0)) (1 / 2) = 0 ≠ 1 =
Real.discreteNablaML 0 (1 + 1) (1 / 2) (1 / 2 - 0)`. -/
theorem nablaFracSum_discreteNablaML_off_ray_ne :
    (1 / 2 : ℝ) ∉ discreteRay (0 + 1 : ℝ) ∧
      nablaFracSum 0 1 (fun s ↦ Real.discreteNablaML 0 1 (1 / 2) (s - 0)) (1 / 2) ≠
        Real.discreteNablaML 0 (1 + 1) (1 / 2) (1 / 2 - 0) := by
  constructor
  · rintro ⟨n, hn⟩
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · have hlhs :
        nablaFracSum 0 1 (fun s ↦ Real.discreteNablaML 0 1 (1 / 2) (s - 0)) (1 / 2) = 0 := by
      rw [nablaFracSum_def, raySum_of_lt (by norm_num), mul_zero]
    have hterm :
        (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k *
          Real.risingPow (1 / 2 - 0) (0 * k + (1 + 1) - 1) / Real.Gamma (0 * k + (1 + 1))) =
          fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k
      have hG12 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have hG2 : Real.Gamma (2 : ℝ) = 1 := by simp
      rw [sub_zero, zero_mul, zero_add, show (1 : ℝ) + 1 = 2 by norm_num, hG2, div_one,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.risingPow_one _ hG12, mul_comm]
    have hrhs : Real.discreteNablaML 0 (1 + 1) (1 / 2) (1 / 2 - 0) = 1 := by
      rw [Real.discreteNablaML_def, hterm, tsum_mul_left,
        tsum_geometric_of_abs_lt_one (by norm_num)]
      norm_num
    rw [hlhs, hrhs]
    norm_num

end Witnesses

end DiscreteFractional

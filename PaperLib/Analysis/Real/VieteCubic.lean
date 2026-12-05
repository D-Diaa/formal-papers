module

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Viète's Trigonometric Formula for Three-Real-Root Cubics

In the three-real-root regime (`p < 0` and `0 ≤ Δ = -(4 * p ^ 3 + 27 * q ^ 2)`), known classically
as the *casus irreducibilis* when `0 < Δ`, solving `x ^ 3 + p * x + q = 0` by radicals over `ℝ`
requires passing through complex cube roots. **Viète's trigonometric formula** expresses all three
real roots directly over `ℝ` via `Real.arccos` and `Real.cos` using the triple-angle identity
`cos (3 * φ) = 4 * cos φ ^ 3 - 3 * cos φ`.

This module develops Viète's trigonometric root family `Real.vieteRoot p q k` for depressed cubics
`Real.depressedCubic p q` together with the shifted root family `Real.vieteShiftRoot a₀ a₂ k` for
the monic quadratic-term cubic `Real.monicQuadCubic a₀ a₂ x = x ^ 3 + a₀ * x ^ 2 + a₂` governing
steady-state shallow-water depth selection across supercritical (`(0, -2 * a₀ / 3)`), subcritical
(`(-2 * a₀ / 3, ∞)`), and critical (`-2 * a₀ / 3`) flow regimes.

## Main declarations

* `Real.vieteAngle`, `Real.vieteRoot`, `Real.vieteRoot_add_three`, `Real.vieteRoot_mod_three`,
  `Real.vieteRoot_zero_add_one_add_two`, `Real.vieteRoot_mul_sum`: Viète angle, trigonometric root
  family, periodicity, and symmetric trace/quadratic identities.
* `Real.one_sub_vieteCosArg_sq`, `Real.vieteCosArg_mem_Icc_iff`, `Real.cos_vieteAngle`,
  `Real.vieteAngle_mem_Ioo_iff`: cosine-argument bounds and discriminant equivalences.
* `Real.depressedCubic_vieteRoot`, `Real.vieteRoot_mul_prod`,
  `Real.depressedCubic_eq_prod_vieteRoot`, `Real.depressedCubic_eq_zero_iff_vieteRoot`: root
  verification, triple product, linear factorization, and root characterization.
* `Real.vieteRoot_bounds`, `Real.vieteRoot_one_lt_two`, `Real.vieteRoot_two_lt_zero`,
  `Real.vieteRoot_of_discriminant_eq_zero_of_pos`, `Real.vieteRoot_of_discriminant_eq_zero_of_neg`:
  localization, strict ordering in `0 < Δ`, and double-root collapse at `Δ = 0`.
* `Real.monicQuadCubic`, `Real.vieteShiftAngle`, `Real.vieteShiftRoot`,
  `Real.monicQuadCubic_sub_div_three`, `Real.depressedCubicDiscriminant_monicQuadCubic`,
  `Real.monicQuadCubic_eq_sq_mul_add`, `Real.strictAntiOn_monicQuadCubic_Icc`,
  `Real.strictMonoOn_monicQuadCubic_Ici`: quadratic-term cubic, shift, discriminant, monotonicity.
* `Real.vieteShiftAngle_eq_vieteAngle`, `Real.vieteShiftRoot_eq_sub`,
  `Real.monicQuadCubic_vieteShiftRoot`, `Real.existsUnique_monicQuadCubic_eq_zero_Ioo`,
  `Real.existsUnique_monicQuadCubic_eq_zero_Ioi`,
  `Real.monicQuadCubic_eq_zero_iff_of_nonneg_of_critical`,
  `Real.exists_nonneg_monicQuadCubic_eq_zero_iff`: shifted root selection, uniqueness, and collapse.
* `Real.vieteRoot_neg_three_zero`, `Real.depressedCubic_neg_three_one_vieteRoots`,
  `Real.vieteShiftRoot_neg_three_two`, `Real.vieteShiftRoot_neg_three_four`,
  `Real.monicQuadCubic_neg_three_five_no_nonneg_root`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace Real

/-! ### Universal three-phase cosine identities -/

section CosinePhaseHelpers

private lemma cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring

private lemma cos_four_pi_div_three : cos (4 * π / 3) = -1 / 2 := by
  rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]; ring

private lemma cos_add_two_pi_div_three (α : ℝ) :
    cos (α + 2 * π / 3) = -1 / 2 * cos α - √3 / 2 * sin α := by
  rw [cos_add, cos_two_pi_div_three, show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub,
    sin_pi_div_three]; ring

private lemma cos_add_four_pi_div_three (α : ℝ) :
    cos (α + 4 * π / 3) = -1 / 2 * cos α + √3 / 2 * sin α := by
  rw [cos_add, cos_four_pi_div_three, show 4 * π / 3 = π / 3 + π by ring, sin_add_pi,
    sin_pi_div_three]; ring

private lemma cos_phase_sum (α : ℝ) :
    cos α + cos (α + 2 * π / 3) + cos (α + 4 * π / 3) = 0 := by
  rw [cos_add_two_pi_div_three, cos_add_four_pi_div_three]; ring

private lemma cos_phase_mul_sum (α : ℝ) :
    cos α * cos (α + 2 * π / 3) + cos (α + 2 * π / 3) * cos (α + 4 * π / 3) +
      cos (α + 4 * π / 3) * cos α = -3 / 4 := by
  rw [cos_add_two_pi_div_three, cos_add_four_pi_div_three]
  linear_combination -(sin α ^ 2 / 4) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) -
    (3 / 4) * sin_sq_add_cos_sq α

private lemma cos_phase_prod (α : ℝ) :
    cos α * cos (α + 2 * π / 3) * cos (α + 4 * π / 3) = cos (3 * α) / 4 := by
  rw [cos_add_two_pi_div_three, cos_add_four_pi_div_three, cos_three_mul]
  linear_combination -(cos α * sin α ^ 2 / 4) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) -
    (3 * cos α / 4) * sin_sq_add_cos_sq α

private lemma cos_add_four_pi_div_three_eq (θ : ℝ) :
    cos ((θ + 2 * π * 2) / 3) = cos ((2 * π - θ) / 3) := by
  rw [show (θ + 2 * π * 2) / 3 = 2 * π - (2 * π - θ) / 3 by ring, cos_two_pi_sub]

private lemma cos_viete_bounds_of_pos_of_le_pi {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) :
    cos ((θ + 2 * π * (1 : ℕ)) / 3) < -1 / 2 ∧ -1 / 2 < cos ((θ + 2 * π * (2 : ℕ)) / 3) ∧
      cos ((θ + 2 * π * (0 : ℕ)) / 3) < 1 :=
  ⟨by rw [Nat.cast_one, mul_one, ← cos_two_pi_div_three]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith),
   by rw [Nat.cast_ofNat, cos_add_four_pi_div_three_eq, ← cos_two_pi_div_three]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith),
   by rw [Nat.cast_zero, mul_zero, add_zero, ← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)⟩

private lemma cos_viete_bounds_of_nonneg_of_lt_pi {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    -1 < cos ((θ + 2 * π * (1 : ℕ)) / 3) ∧ cos ((θ + 2 * π * (2 : ℕ)) / 3) < 1 / 2 ∧
      1 / 2 < cos ((θ + 2 * π * (0 : ℕ)) / 3) :=
  ⟨by rw [Nat.cast_one, mul_one, ← cos_pi]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl (by linarith),
   by rw [Nat.cast_ofNat, cos_add_four_pi_div_three_eq, ← cos_pi_div_three]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith),
   by rw [Nat.cast_zero, mul_zero, add_zero, ← cos_pi_div_three]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)⟩

private lemma cos_pi_div_two_viete :
    cos ((π / 2 + 2 * π * (0 : ℕ)) / 3) = √3 / 2 ∧
      cos ((π / 2 + 2 * π * (1 : ℕ)) / 3) = -√3 / 2 ∧
      cos ((π / 2 + 2 * π * (2 : ℕ)) / 3) = 0 :=
  ⟨by rw [show (π / 2 + 2 * π * (0 : ℕ)) / 3 = π / 6 by push_cast; ring, cos_pi_div_six],
   by rw [show (π / 2 + 2 * π * (1 : ℕ)) / 3 = π - π / 6 by push_cast; ring, cos_pi_sub,
        cos_pi_div_six]; ring,
   by rw [Nat.cast_ofNat, cos_add_four_pi_div_three_eq, show (2 * π - π / 2) / 3 = π / 2 by ring,
        cos_pi_div_two]⟩
end CosinePhaseHelpers

/-! ### Viète's trigonometric formula for depressed cubics -/

section VieteDepressed

/-- **Viète angle** `arccos ((3 * q) / (2 * p) * √(-3 / p))` for `x ^ 3 + p * x + q = 0`. -/
noncomputable def vieteAngle (p q : ℝ) : ℝ := arccos ((3 * q) / (2 * p) * √(-3 / p))

/-- Definitional expansion of `Real.vieteAngle`. -/
theorem vieteAngle_def (p q : ℝ) : vieteAngle p q = arccos ((3 * q) / (2 * p) * √(-3 / p)) := rfl

/-- Evaluation `vieteAngle p 0 = π / 2` at `q = 0` for every `p : ℝ`. -/
@[simp, grind =] theorem vieteAngle_zero_right (p : ℝ) : vieteAngle p 0 = π / 2 := by
  simp [vieteAngle_def]

/-- Reflection identity `vieteAngle p (-q) = π - vieteAngle p q` under `q ↦ -q`. -/
theorem vieteAngle_neg_q (p q : ℝ) : vieteAngle p (-q) = π - vieteAngle p q := by
  rw [vieteAngle_def, vieteAngle_def,
    show (3 * -q) / (2 * p) * √(-3 / p) = -((3 * q) / (2 * p) * √(-3 / p)) by ring, arccos_neg]

/-- **Viète's trigonometric root expression**
`2 * √(-p / 3) * cos ((vieteAngle p q + 2 * π * k) / 3)` for `x ^ 3 + p * x + q = 0` (`k ∈ ℕ`). -/
noncomputable def vieteRoot (p q : ℝ) (k : ℕ) : ℝ :=
  2 * √(-p / 3) * cos ((vieteAngle p q + 2 * π * (k : ℝ)) / 3)

/-- Definitional expansion of `Real.vieteRoot`. -/
theorem vieteRoot_def (p q : ℝ) (k : ℕ) :
    vieteRoot p q k = 2 * √(-p / 3) * cos ((vieteAngle p q + 2 * π * (k : ℝ)) / 3) := rfl

/-- Periodicity `vieteRoot p q (k + 3) = vieteRoot p q k` in the branch index `k`. -/
@[simp, grind =] theorem vieteRoot_add_three (p q : ℝ) (k : ℕ) :
    vieteRoot p q (k + 3) = vieteRoot p q k := by
  rw [vieteRoot_def, vieteRoot_def, Nat.cast_add, Nat.cast_ofNat,
    show (vieteAngle p q + 2 * π * ((k : ℝ) + 3)) / 3 =
      (vieteAngle p q + 2 * π * (k : ℝ)) / 3 + 2 * π by ring, cos_add_two_pi]

/-- Reduction `vieteRoot p q (k % 3) = vieteRoot p q k` of the branch index modulo `3`. -/
@[simp, grind =] theorem vieteRoot_mod_three (p q : ℝ) (k : ℕ) :
    vieteRoot p q (k % 3) = vieteRoot p q k := by
  rw [vieteRoot_def, vieteRoot_def]
  have hdiv : (k : ℝ) = (k % 3 : ℕ) + 3 * (k / 3 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 3).symm
  rw [hdiv, show (vieteAngle p q + 2 * π * ((k % 3 : ℕ) + 3 * (k / 3 : ℕ))) / 3 =
    (vieteAngle p q + 2 * π * (k % 3 : ℕ)) / 3 + (k / 3 : ℕ) * (2 * π) by ring,
    cos_add_nat_mul_two_pi]

/-- Vanishing sum of the three Viète branches `k = 0, 1, 2`. -/
theorem vieteRoot_zero_add_one_add_two (p q : ℝ) :
    vieteRoot p q 0 + vieteRoot p q 1 + vieteRoot p q 2 = 0 := by
  simp only [vieteRoot_def, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  set α := vieteAngle p q / 3
  rw [show (vieteAngle p q + 2 * π * 0) / 3 = α by ring,
    show (vieteAngle p q + 2 * π * 1) / 3 = α + 2 * π / 3 by ring,
    show (vieteAngle p q + 2 * π * 2) / 3 = α + 4 * π / 3 by ring]
  linear_combination 2 * √(-p / 3) * cos_phase_sum α

/-- Elementary symmetric pairwise product sum of the three Viète branches for `p ≤ 0`. -/
theorem vieteRoot_mul_sum {p : ℝ} (hp : p ≤ 0) (q : ℝ) :
    vieteRoot p q 0 * vieteRoot p q 1 + vieteRoot p q 1 * vieteRoot p q 2 +
      vieteRoot p q 2 * vieteRoot p q 0 = p := by
  simp only [vieteRoot_def, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  set α := vieteAngle p q / 3
  rw [show (vieteAngle p q + 2 * π * 0) / 3 = α by ring,
    show (vieteAngle p q + 2 * π * 1) / 3 = α + 2 * π / 3 by ring,
    show (vieteAngle p q + 2 * π * 2) / 3 = α + 4 * π / 3 by ring]
  linear_combination 4 * √(-p / 3) ^ 2 * cos_phase_mul_sum α -
    3 * sq_sqrt (by linarith : 0 ≤ -p / 3)

/-- Exact identity relating one minus the squared Viète cosine argument to
`depressedCubicDiscriminant p q` for `p < 0`. -/
theorem one_sub_vieteCosArg_sq {p : ℝ} (hp : p < 0) (q : ℝ) :
    1 - ((3 * q) / (2 * p) * √(-3 / p)) ^ 2 = depressedCubicDiscriminant p q / (-4 * p ^ 3) := by
  rw [mul_pow, sq_sqrt (div_nonneg_of_nonpos (by norm_num) hp.le), depressedCubicDiscriminant_def]
  field_simp [hp.ne]; ring

/-- For `p < 0`, `(3 * q) / (2 * p) * √(-3 / p)` lies in `[-1, 1]` iff
`0 ≤ depressedCubicDiscriminant p q`. -/
theorem vieteCosArg_mem_Icc_iff {p : ℝ} (hp : p < 0) (q : ℝ) :
    (3 * q) / (2 * p) * √(-3 / p) ∈ Set.Icc (-1) 1 ↔ 0 ≤ depressedCubicDiscriminant p q := by
  have hden : 0 < -4 * p ^ 3 := by linarith [Odd.pow_neg (by decide : Odd 3) hp]
  have hid := one_sub_vieteCosArg_sq hp q
  rw [Set.mem_Icc]; refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun hΔ ↦ ?_⟩
  · have hmul := mul_nonneg (show 0 ≤ depressedCubicDiscriminant p q / (-4 * p ^ 3) by nlinarith)
      hden.le
    rwa [div_mul_cancel₀ _ hden.ne'] at hmul
  · exact ⟨by nlinarith [div_nonneg hΔ hden.le], by nlinarith [div_nonneg hΔ hden.le]⟩

/-- When `p < 0` and `0 ≤ depressedCubicDiscriminant p q`, the Viète cosine argument lies in
`[-1, 1]`. -/
theorem vieteCosArg_mem_Icc {p q : ℝ} (hp : p < 0) (hΔ : 0 ≤ depressedCubicDiscriminant p q) :
    (3 * q) / (2 * p) * √(-3 / p) ∈ Set.Icc (-1) 1 :=
  (vieteCosArg_mem_Icc_iff hp q).mpr hΔ

/-- When `p < 0` and `0 ≤ depressedCubicDiscriminant p q`, `cos (vieteAngle p q)` recovers the
Viète cosine argument. -/
theorem cos_vieteAngle {p q : ℝ} (hp : p < 0) (hΔ : 0 ≤ depressedCubicDiscriminant p q) :
    cos (vieteAngle p q) = (3 * q) / (2 * p) * √(-3 / p) :=
  cos_arccos (vieteCosArg_mem_Icc hp hΔ).1 (vieteCosArg_mem_Icc hp hΔ).2

/-- `Real.vieteAngle p q` always lies in `[0, π]`. -/
theorem vieteAngle_mem_Icc (p q : ℝ) : vieteAngle p q ∈ Set.Icc 0 π :=
  ⟨arccos_nonneg _, arccos_le_pi _⟩

/-- For `p < 0`, `(3 * q) / (2 * p) * √(-3 / p)` lies in `(-1, 1)` iff
`0 < depressedCubicDiscriminant p q`. -/
theorem vieteCosArg_mem_Ioo_iff {p : ℝ} (hp : p < 0) (q : ℝ) :
    (3 * q) / (2 * p) * √(-3 / p) ∈ Set.Ioo (-1) 1 ↔ 0 < depressedCubicDiscriminant p q := by
  have hden : 0 < -4 * p ^ 3 := by linarith [Odd.pow_neg (by decide : Odd 3) hp]
  have hid := one_sub_vieteCosArg_sq hp q
  rw [Set.mem_Ioo]; refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun hΔ ↦ ?_⟩
  · have hmul := mul_pos (show 0 < depressedCubicDiscriminant p q / (-4 * p ^ 3) by nlinarith) hden
    rwa [div_mul_cancel₀ _ hden.ne'] at hmul
  · exact ⟨by nlinarith [div_pos hΔ hden], by nlinarith [div_pos hΔ hden]⟩

/-- For `p < 0`, `vieteAngle p q ∈ (0, π)` iff `0 < depressedCubicDiscriminant p q`. -/
theorem vieteAngle_mem_Ioo_iff {p : ℝ} (hp : p < 0) (q : ℝ) :
    vieteAngle p q ∈ Set.Ioo 0 π ↔ 0 < depressedCubicDiscriminant p q := by
  rw [Set.mem_Ioo, vieteAngle_def, arccos_pos, arccos_lt_pi, and_comm, ← Set.mem_Ioo,
    vieteCosArg_mem_Ioo_iff hp]

private lemma sqrt_neg_div_three_mul_sqrt_neg_three_div {p : ℝ} (hp : p < 0) :
    √(-p / 3) * √(-3 / p) = 1 := by
  rw [← sqrt_mul (by linarith), show -p / 3 * (-3 / p) = 1 by field_simp [hp.ne], sqrt_one]

/-- **Viète's trigonometric cubic theorem**: when `p < 0` and `0 ≤ depressedCubicDiscriminant p q`,
`vieteRoot p q k` is a real root of `x ^ 3 + p * x + q = 0` for every `k : ℕ`. -/
theorem depressedCubic_vieteRoot {p q : ℝ} (hp : p < 0)
    (hΔ : 0 ≤ depressedCubicDiscriminant p q) (k : ℕ) :
    depressedCubic p q (vieteRoot p q k) = 0 := by
  rw [depressedCubic_def, vieteRoot_def]
  set φ := (vieteAngle p q + 2 * π * (k : ℝ)) / 3
  have hcos3 : cos (3 * φ) = (3 * q) / (2 * p) * √(-3 / p) := by
    rw [show 3 * φ = vieteAngle p q + (k : ℝ) * (2 * π) by dsimp [φ]; ring,
      cos_add_nat_mul_two_pi, cos_vieteAngle hp hΔ]
  have hcube : (2 * √(-p / 3) * cos φ) ^ 3 + p * (2 * √(-p / 3) * cos φ) =
      -(2 * p / 3) * √(-p / 3) * cos (3 * φ) := by
    rw [cos_three_mul]
    linear_combination 8 * √(-p / 3) * cos φ ^ 3 * sq_sqrt (by linarith : 0 ≤ -p / 3)
  rw [hcube, hcos3, show -(2 * p / 3) * √(-p / 3) * ((3 * q) / (2 * p) * √(-3 / p)) + q =
      -(q * (2 * p) / (2 * p)) * (√(-p / 3) * √(-3 / p)) + q by ring,
    mul_div_cancel_right₀ q (by linarith), sqrt_neg_div_three_mul_sqrt_neg_three_div hp]; ring

/-- Triple product identity `vieteRoot p q 0 * vieteRoot p q 1 * vieteRoot p q 2 = -q` when
`p < 0` and `0 ≤ depressedCubicDiscriminant p q`. -/
theorem vieteRoot_mul_prod {p q : ℝ} (hp : p < 0) (hΔ : 0 ≤ depressedCubicDiscriminant p q) :
    vieteRoot p q 0 * vieteRoot p q 1 * vieteRoot p q 2 = -q := by
  simp only [vieteRoot_def, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  set α := vieteAngle p q / 3
  rw [show (vieteAngle p q + 2 * π * 0) / 3 = α by ring,
    show (vieteAngle p q + 2 * π * 1) / 3 = α + 2 * π / 3 by ring,
    show (vieteAngle p q + 2 * π * 2) / 3 = α + 4 * π / 3 by ring,
    show 2 * √(-p / 3) * cos α * (2 * √(-p / 3) * cos (α + 2 * π / 3)) *
        (2 * √(-p / 3) * cos (α + 4 * π / 3)) =
      8 * √(-p / 3) ^ 2 * √(-p / 3) * (cos α * cos (α + 2 * π / 3) * cos (α + 4 * π / 3)) by ring,
    sq_sqrt (by linarith), cos_phase_prod α, show 3 * α = vieteAngle p q by dsimp [α]; ring,
    cos_vieteAngle hp hΔ, show 8 * (-p / 3) * √(-p / 3) * (((3 * q) / (2 * p) * √(-3 / p)) / 4) =
      -(q * (2 * p) / (2 * p)) * (√(-p / 3) * √(-3 / p)) by ring,
    mul_div_cancel_right₀ q (by linarith), sqrt_neg_div_three_mul_sqrt_neg_three_div hp]; ring

/-- Complete linear factorization of `Real.depressedCubic p q` into its three Viète factors when
`p < 0` and `0 ≤ depressedCubicDiscriminant p q`. -/
theorem depressedCubic_eq_prod_vieteRoot {p q : ℝ} (hp : p < 0)
    (hΔ : 0 ≤ depressedCubicDiscriminant p q) (x : ℝ) :
    depressedCubic p q x =
      (x - vieteRoot p q 0) * (x - vieteRoot p q 1) * (x - vieteRoot p q 2) := by
  rw [depressedCubic_def]
  linear_combination x ^ 2 * vieteRoot_zero_add_one_add_two p q -
    x * vieteRoot_mul_sum hp.le q + vieteRoot_mul_prod hp hΔ

/-- When `p < 0` and `0 ≤ depressedCubicDiscriminant p q`, `depressedCubic p q x = 0` iff
`x` equals `vieteRoot p q 0`, `vieteRoot p q 1`, or `vieteRoot p q 2`. -/
theorem depressedCubic_eq_zero_iff_vieteRoot {p q : ℝ} (hp : p < 0)
    (hΔ : 0 ≤ depressedCubicDiscriminant p q) (x : ℝ) :
    depressedCubic p q x = 0 ↔
      x = vieteRoot p q 0 ∨ x = vieteRoot p q 1 ∨ x = vieteRoot p q 2 := by
  rw [depressedCubic_eq_prod_vieteRoot hp hΔ x, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero, sub_eq_zero, or_assoc]

/-- Localization of the three Viète branches inside `[-2 * √(-p / 3), 2 * √(-p / 3)]`. -/
theorem vieteRoot_bounds (p q : ℝ) :
    -2 * √(-p / 3) ≤ vieteRoot p q 1 ∧ vieteRoot p q 1 ≤ -√(-p / 3) ∧
      -√(-p / 3) ≤ vieteRoot p q 2 ∧ vieteRoot p q 2 ≤ √(-p / 3) ∧
      √(-p / 3) ≤ vieteRoot p q 0 ∧ vieteRoot p q 0 ≤ 2 * √(-p / 3) := by
  have hr : 0 ≤ √(-p / 3) := sqrt_nonneg _
  obtain ⟨hθ0, hθπ⟩ := vieteAngle_mem_Icc p q
  have hc0_lo : 1 / 2 ≤ cos ((vieteAngle p q + 2 * π * (0 : ℕ)) / 3) := by
    rw [Nat.cast_zero, mul_zero, add_zero, ← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hc1_hi : cos ((vieteAngle p q + 2 * π * (1 : ℕ)) / 3) ≤ -1 / 2 := by
    rw [Nat.cast_one, mul_one, ← cos_two_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) (by linarith)
  have hc2_lo : -1 / 2 ≤ cos ((vieteAngle p q + 2 * π * (2 : ℕ)) / 3) := by
    rw [Nat.cast_ofNat, cos_add_four_pi_div_three_eq, ← cos_two_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hc2_hi : cos ((vieteAngle p q + 2 * π * (2 : ℕ)) / 3) ≤ 1 / 2 := by
    rw [Nat.cast_ofNat, cos_add_four_pi_div_three_eq, ← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) (by linarith)
  have hc0_hi := (cos_mem_Icc ((vieteAngle p q + 2 * π * (0 : ℕ)) / 3)).2
  have hc1_lo := (cos_mem_Icc ((vieteAngle p q + 2 * π * (1 : ℕ)) / 3)).1
  simp only [vieteRoot_def]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- When `p < 0` and `0 < Δ`, `vieteRoot p q 1 ∈ (-2 * √(-p / 3), -√(-p / 3))`. -/
theorem vieteRoot_one_mem_Ioo {p q : ℝ} (hp : p < 0) (hΔ : 0 < depressedCubicDiscriminant p q) :
    vieteRoot p q 1 ∈ Set.Ioo (-2 * √(-p / 3)) (-√(-p / 3)) := by
  have hr : 0 < √(-p / 3) := sqrt_pos_of_pos (by linarith)
  obtain ⟨hθ0, hθπ⟩ := (vieteAngle_mem_Ioo_iff hp q).mpr hΔ
  have hc1 := (cos_viete_bounds_of_nonneg_of_lt_pi hθ0.le hθπ).1
  have hc2 := (cos_viete_bounds_of_pos_of_le_pi hθ0 hθπ.le).1
  rw [Set.mem_Ioo, vieteRoot_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- When `p < 0` and `0 < Δ`, `vieteRoot p q 2 ∈ (-√(-p / 3), √(-p / 3))`. -/
theorem vieteRoot_two_mem_Ioo {p q : ℝ} (hp : p < 0) (hΔ : 0 < depressedCubicDiscriminant p q) :
    vieteRoot p q 2 ∈ Set.Ioo (-√(-p / 3)) (√(-p / 3)) := by
  have hr : 0 < √(-p / 3) := sqrt_pos_of_pos (by linarith)
  obtain ⟨hθ0, hθπ⟩ := (vieteAngle_mem_Ioo_iff hp q).mpr hΔ
  have hc1 := (cos_viete_bounds_of_pos_of_le_pi hθ0 hθπ.le).2.1
  have hc2 := (cos_viete_bounds_of_nonneg_of_lt_pi hθ0.le hθπ).2.1
  rw [Set.mem_Ioo, vieteRoot_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- When `p < 0` and `0 < Δ`, `vieteRoot p q 0 ∈ (√(-p / 3), 2 * √(-p / 3))`. -/
theorem vieteRoot_zero_mem_Ioo {p q : ℝ} (hp : p < 0) (hΔ : 0 < depressedCubicDiscriminant p q) :
    vieteRoot p q 0 ∈ Set.Ioo (√(-p / 3)) (2 * √(-p / 3)) := by
  have hr : 0 < √(-p / 3) := sqrt_pos_of_pos (by linarith)
  obtain ⟨hθ0, hθπ⟩ := (vieteAngle_mem_Ioo_iff hp q).mpr hΔ
  have hc1 := (cos_viete_bounds_of_nonneg_of_lt_pi hθ0.le hθπ).2.2
  have hc2 := (cos_viete_bounds_of_pos_of_le_pi hθ0 hθπ.le).2.2
  rw [Set.mem_Ioo, vieteRoot_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- Strict ordering `vieteRoot p q 1 < vieteRoot p q 2` when `p < 0` and `0 < Δ`. -/
theorem vieteRoot_one_lt_two {p q : ℝ} (hp : p < 0) (hΔ : 0 < depressedCubicDiscriminant p q) :
    vieteRoot p q 1 < vieteRoot p q 2 :=
  (vieteRoot_one_mem_Ioo hp hΔ).2.trans (vieteRoot_two_mem_Ioo hp hΔ).1

/-- Strict ordering `vieteRoot p q 2 < vieteRoot p q 0` when `p < 0` and `0 < Δ`. -/
theorem vieteRoot_two_lt_zero {p q : ℝ} (hp : p < 0) (hΔ : 0 < depressedCubicDiscriminant p q) :
    vieteRoot p q 2 < vieteRoot p q 0 :=
  (vieteRoot_two_mem_Ioo hp hΔ).2.trans (vieteRoot_zero_mem_Ioo hp hΔ).1

/-- Strict ordering `vieteRoot p q 1 < vieteRoot p q 0` when `p < 0` and `0 < Δ`. -/
theorem vieteRoot_one_lt_zero {p q : ℝ} (hp : p < 0) (hΔ : 0 < depressedCubicDiscriminant p q) :
    vieteRoot p q 1 < vieteRoot p q 0 :=
  (vieteRoot_one_lt_two hp hΔ).trans (vieteRoot_two_lt_zero hp hΔ)

private lemma neg_of_discriminant_eq_zero_of_ne_zero {p q : ℝ}
    (hΔ : depressedCubicDiscriminant p q = 0) (hq : q ≠ 0) : p < 0 := by
  rw [depressedCubicDiscriminant_def] at hΔ
  have hp3 : p ^ 3 < 0 := by linarith [sq_pos_of_ne_zero hq]
  by_contra hge; push Not at hge; linarith [pow_nonneg hge 3]

/-- At the double-root boundary `depressedCubicDiscriminant p q = 0` with `0 < q`,
`vieteAngle p q = π`. -/
theorem vieteAngle_eq_pi_of_discriminant_eq_zero {p q : ℝ}
    (hΔ : depressedCubicDiscriminant p q = 0) (hq : 0 < q) :
    vieteAngle p q = π := by
  have hp : p < 0 := neg_of_discriminant_eq_zero_of_ne_zero hΔ hq.ne'
  have hid := one_sub_vieteCosArg_sq hp q
  rw [hΔ, zero_div] at hid
  have hneg : (3 * q) / (2 * p) * √(-3 / p) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (by linarith) (by linarith))
      (sqrt_pos_of_pos (div_pos_of_neg_of_neg (by norm_num) hp))
  rw [vieteAngle_def, show (3 * q) / (2 * p) * √(-3 / p) = -1 by nlinarith, arccos_neg_one]

/-- Double-root collapse at `depressedCubicDiscriminant p q = 0` with `0 < q`: `vieteRoot p q 0`
and `vieteRoot p q 2` coincide at `√(-p / 3)`, while `vieteRoot p q 1 = -2 * √(-p / 3)` agrees
with `Real.cardanoRoot p q`. -/
theorem vieteRoot_of_discriminant_eq_zero_of_pos {p q : ℝ}
    (hΔ : depressedCubicDiscriminant p q = 0) (hq : 0 < q) :
    vieteRoot p q 0 = √(-p / 3) ∧ vieteRoot p q 2 = √(-p / 3) ∧
      vieteRoot p q 1 = -2 * √(-p / 3) ∧ cardanoRoot p q = vieteRoot p q 1 := by
  have hp : p < 0 := neg_of_discriminant_eq_zero_of_ne_zero hΔ hq.ne'
  have hθ := vieteAngle_eq_pi_of_discriminant_eq_zero hΔ hq
  have hr0 : vieteRoot p q 0 = √(-p / 3) := by
    rw [vieteRoot_def, hθ, Nat.cast_zero, mul_zero, add_zero, cos_pi_div_three]; ring
  have hr2 : vieteRoot p q 2 = √(-p / 3) := by
    rw [vieteRoot_def, hθ, Nat.cast_ofNat, cos_add_four_pi_div_three_eq,
      show (2 * π - π) / 3 = π / 3 by ring, cos_pi_div_three]; ring
  have hr1 : vieteRoot p q 1 = -2 * √(-p / 3) := by
    rw [vieteRoot_def, hθ, show (π + 2 * π * (1 : ℕ)) / 3 = π by push_cast; ring, cos_pi]; ring
  have hcard : cardanoRoot p q = -2 * √(-p / 3) := by
    have hR : depressedCubicRadicand p q = 0 := by
      rw [depressedCubicRadicand_eq_neg_discriminant_div, hΔ]; ring
    have hsq : √(-p / 3) ^ 2 = -p / 3 := sq_sqrt (by linarith)
    have hq_cube : -q / 2 = (-√(-p / 3)) ^ 3 := by
      rw [depressedCubicDiscriminant_def] at hΔ
      have hq_sq : (q / 2) ^ 2 = (√(-p / 3) ^ 3) ^ 2 := by
        calc (q / 2) ^ 2 = (-p / 3) ^ 3 := by linarith
          _ = (√(-p / 3) ^ 2) ^ 3 := by rw [hsq]
          _ = (√(-p / 3) ^ 3) ^ 2 := by ring
      have hr3 : 0 ≤ √(-p / 3) ^ 3 := pow_nonneg (sqrt_nonneg _) 3
      linarith [show q / 2 = √(-p / 3) ^ 3 by nlinarith,
        show (-√(-p / 3)) ^ 3 = -(√(-p / 3) ^ 3) by ring]
    rw [cardanoRoot_def, hR, sqrt_zero, add_zero, sub_zero, hq_cube, signedCbrt_cube]; ring
  exact ⟨hr0, hr2, hr1, hcard.trans hr1.symm⟩

/-- At `depressedCubicDiscriminant p q = 0` with `q < 0`, `vieteAngle p q = 0`. -/
theorem vieteAngle_eq_zero_of_discriminant_eq_zero {p q : ℝ}
    (hΔ : depressedCubicDiscriminant p q = 0) (hq : q < 0) :
    vieteAngle p q = 0 := by
  have hΔ' : depressedCubicDiscriminant p (-q) = 0 := by
    rw [depressedCubicDiscriminant_def] at hΔ ⊢; linarith [neg_sq q]
  linarith [vieteAngle_eq_pi_of_discriminant_eq_zero hΔ' (neg_pos.mpr hq), vieteAngle_neg_q p q]

/-- Double-root collapse at `depressedCubicDiscriminant p q = 0` with `q < 0`: `vieteRoot p q 1`
and `vieteRoot p q 2` coincide at `-√(-p / 3)`, while `vieteRoot p q 0 = 2 * √(-p / 3)` agrees
with `Real.cardanoRoot p q`. -/
theorem vieteRoot_of_discriminant_eq_zero_of_neg {p q : ℝ}
    (hΔ : depressedCubicDiscriminant p q = 0) (hq : q < 0) :
    vieteRoot p q 0 = 2 * √(-p / 3) ∧ vieteRoot p q 1 = -√(-p / 3) ∧
      vieteRoot p q 2 = -√(-p / 3) ∧ cardanoRoot p q = vieteRoot p q 0 := by
  have hθ := vieteAngle_eq_zero_of_discriminant_eq_zero hΔ hq
  have hr0 : vieteRoot p q 0 = 2 * √(-p / 3) := by
    rw [vieteRoot_def, hθ, Nat.cast_zero, mul_zero, add_zero, zero_div, cos_zero]; ring
  have hr1 : vieteRoot p q 1 = -√(-p / 3) := by
    rw [vieteRoot_def, hθ, show (0 + 2 * π * (1 : ℕ)) / 3 = 2 * π / 3 by push_cast; ring,
      cos_two_pi_div_three]; ring
  have hr2 : vieteRoot p q 2 = -√(-p / 3) := by
    rw [vieteRoot_def, hθ, show (0 + 2 * π * (2 : ℕ)) / 3 = 4 * π / 3 by push_cast; ring,
      cos_four_pi_div_three]; ring
  have hΔ' : depressedCubicDiscriminant p (-q) = 0 := by
    rw [depressedCubicDiscriminant_def] at hΔ ⊢; linarith [neg_sq q]
  obtain ⟨_, _, hv1, hcard'⟩ := vieteRoot_of_discriminant_eq_zero_of_pos hΔ' (neg_pos.mpr hq)
  exact ⟨hr0, hr1, hr2, by linarith [cardanoRoot_neg_q p q]⟩

end VieteDepressed

/-! ### Quadratic-term cubics and shifted Viète root selection -/

section MonicQuadCubic

/-- Evaluation of the monic quadratic-term cubic polynomial `x ↦ x ^ 3 + a₀ * x ^ 2 + a₂`. -/
def monicQuadCubic (a₀ a₂ x : ℝ) : ℝ := x ^ 3 + a₀ * x ^ 2 + a₂

/-- Definitional expansion of `Real.monicQuadCubic`. -/
theorem monicQuadCubic_def (a₀ a₂ x : ℝ) : monicQuadCubic a₀ a₂ x = x ^ 3 + a₀ * x ^ 2 + a₂ := rfl

/-- Evaluation `monicQuadCubic a₀ a₂ 0 = a₂` at `x = 0`. -/
@[simp, grind =] theorem monicQuadCubic_zero (a₀ a₂ : ℝ) : monicQuadCubic a₀ a₂ 0 = a₂ := by
  simp [monicQuadCubic_def]

/-- At `x = -a₀`, `monicQuadCubic a₀ a₂ (-a₀) = a₂`. -/
theorem monicQuadCubic_neg_first (a₀ a₂ : ℝ) : monicQuadCubic a₀ a₂ (-a₀) = a₂ := by
  rw [monicQuadCubic_def]; ring

/-- Evaluation of `Real.monicQuadCubic` at the critical point `-2 * a₀ / 3`. -/
theorem monicQuadCubic_critical (a₀ a₂ : ℝ) :
    monicQuadCubic a₀ a₂ (-2 * a₀ / 3) = (4 * a₀ ^ 3 + 27 * a₂) / 27 := by
  rw [monicQuadCubic_def]; ring

/-- Critical-point decomposition
`x ^ 3 + a₀ * x ^ 2 + a₂ = (x + 2 * a₀ / 3) ^ 2 * (x - a₀ / 3) + (4 * a₀ ^ 3 + 27 * a₂) / 27`. -/
theorem monicQuadCubic_eq_sq_mul_add (a₀ a₂ x : ℝ) :
    monicQuadCubic a₀ a₂ x =
      (x + 2 * a₀ / 3) ^ 2 * (x - a₀ / 3) + (4 * a₀ ^ 3 + 27 * a₂) / 27 := by
  rw [monicQuadCubic_def]; ring

/-- Tschirnhaus shift `x = y - a₀ / 3` reducing `monicQuadCubic a₀ a₂` to `Real.depressedCubic`. -/
theorem monicQuadCubic_sub_div_three (a₀ a₂ y : ℝ) :
    monicQuadCubic a₀ a₂ (y - a₀ / 3) =
      depressedCubic (-(a₀ ^ 2) / 3) (2 * a₀ ^ 3 / 27 + a₂) y := by
  rw [monicQuadCubic_def, depressedCubic_def]; ring

/-- Representation of `monicQuadCubic a₀ a₂ x` via `Real.depressedCubic` at `x + a₀ / 3`. -/
theorem monicQuadCubic_eq_depressedCubic (a₀ a₂ x : ℝ) :
    monicQuadCubic a₀ a₂ x =
      depressedCubic (-(a₀ ^ 2) / 3) (2 * a₀ ^ 3 / 27 + a₂) (x + a₀ / 3) := by
  rw [← monicQuadCubic_sub_div_three]; congr 1; ring

/-- Exact discriminant identity `-a₂ * (4 * a₀ ^ 3 + 27 * a₂)` for the depressed cubic associated
to `monicQuadCubic a₀ a₂`. -/
theorem depressedCubicDiscriminant_monicQuadCubic (a₀ a₂ : ℝ) :
    depressedCubicDiscriminant (-(a₀ ^ 2) / 3) (2 * a₀ ^ 3 / 27 + a₂) =
      -a₂ * (4 * a₀ ^ 3 + 27 * a₂) := by
  rw [depressedCubicDiscriminant_def]; ring

/-- For `a₀ ≤ 0`, `monicQuadCubic a₀ a₂` is strictly increasing on `(-∞, 0]`. -/
theorem strictMonoOn_monicQuadCubic_Iic {a₀ : ℝ} (ha₀ : a₀ ≤ 0) (a₂ : ℝ) :
    StrictMonoOn (monicQuadCubic a₀ a₂) (Set.Iic 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Iic] at hx hy; rw [monicQuadCubic_def, monicQuadCubic_def]
  have hdiff : y ^ 3 + a₀ * y ^ 2 + a₂ - (x ^ 3 + a₀ * x ^ 2 + a₂) =
      (y - x) * ((x + y / 2) ^ 2 + 3 / 4 * y ^ 2 + a₀ * (x + y)) := by ring
  have hpos1 : 0 ≤ a₀ * (x + y) := mul_nonneg_of_nonpos_of_nonpos ha₀ (by linarith)
  have hpos2 : 0 < (x + y / 2) ^ 2 + 3 / 4 * y ^ 2 := by
    rcases hy.eq_or_lt with rfl | hy_neg
    · simpa using sq_pos_of_ne_zero (show x ≠ 0 by linarith)
    · nlinarith [sq_pos_of_ne_zero hy_neg.ne, sq_nonneg (x + y / 2)]
  linarith [mul_pos (show 0 < y - x by linarith) (add_pos_of_pos_of_nonneg hpos2 hpos1)]

/-- `monicQuadCubic a₀ a₂` is strictly decreasing on `[0, -2 * a₀ / 3]`. -/
theorem strictAntiOn_monicQuadCubic_Icc (a₀ a₂ : ℝ) :
    StrictAntiOn (monicQuadCubic a₀ a₂) (Set.Icc 0 (-2 * a₀ / 3)) := by
  intro x hx y hy hxy
  rw [Set.mem_Icc] at hx hy; rw [monicQuadCubic_def, monicQuadCubic_def]
  have hdiff : y ^ 3 + a₀ * y ^ 2 + a₂ - (x ^ 3 + a₀ * x ^ 2 + a₂) =
      (y - x) * (x * (3 * x + 2 * a₀) / 2 + y * (3 * y + 2 * a₀) / 2 - (y - x) ^ 2 / 2) := by ring
  have hx_term : x * (3 * x + 2 * a₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.1 (by linarith)
  have hy_term : y * (3 * y + 2 * a₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.1 (by linarith)
  have hsq : 0 < (y - x) ^ 2 := sq_pos_of_ne_zero (by linarith)
  linarith [mul_neg_of_pos_of_neg (show 0 < y - x by linarith)
    (show x * (3 * x + 2 * a₀) / 2 + y * (3 * y + 2 * a₀) / 2 - (y - x) ^ 2 / 2 < 0 by linarith)]

/-- For `a₀ ≤ 0`, `monicQuadCubic a₀ a₂` is strictly increasing on `[-2 * a₀ / 3, ∞)`. -/
theorem strictMonoOn_monicQuadCubic_Ici {a₀ : ℝ} (ha₀ : a₀ ≤ 0) (a₂ : ℝ) :
    StrictMonoOn (monicQuadCubic a₀ a₂) (Set.Ici (-2 * a₀ / 3)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [monicQuadCubic_eq_sq_mul_add a₀ a₂ x, monicQuadCubic_eq_sq_mul_add a₀ a₂ y]
  set u := x + 2 * a₀ / 3; set v := y + 2 * a₀ / 3
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u, v]; linarith
  have hv : 0 < v := hu.trans_lt huv
  have hdiff : v ^ 2 * (y - a₀ / 3) - u ^ 2 * (x - a₀ / 3) =
      (v - u) * (v ^ 2 + u * v + u ^ 2 - a₀ * (v + u)) := by dsimp [u, v]; ring
  linarith [mul_pos (show 0 < v - u by linarith)
    (show 0 < v ^ 2 + u * v + u ^ 2 - a₀ * (v + u) by nlinarith)]

/-- **Shifted Viète angle** `arccos (1 + 27 * a₂ / (2 * a₀ ^ 3))` for `x ^ 3 + a₀ * x ^ 2 + a₂ = 0`.
-/
noncomputable def vieteShiftAngle (a₀ a₂ : ℝ) : ℝ := arccos (1 + 27 * a₂ / (2 * a₀ ^ 3))

/-- Definitional expansion of `Real.vieteShiftAngle`. -/
theorem vieteShiftAngle_def (a₀ a₂ : ℝ) :
    vieteShiftAngle a₀ a₂ = arccos (1 + 27 * a₂ / (2 * a₀ ^ 3)) := rfl

/-- **Shifted Viète root expression**
`-(a₀ / 3) * (2 * cos ((vieteShiftAngle a₀ a₂ + 2 * π * k) / 3) + 1)` (`k ∈ ℕ`). -/
noncomputable def vieteShiftRoot (a₀ a₂ : ℝ) (k : ℕ) : ℝ :=
  -(a₀ / 3) * (2 * cos ((vieteShiftAngle a₀ a₂ + 2 * π * (k : ℝ)) / 3) + 1)

/-- Definitional expansion of `Real.vieteShiftRoot`. -/
theorem vieteShiftRoot_def (a₀ a₂ : ℝ) (k : ℕ) :
    vieteShiftRoot a₀ a₂ k =
      -(a₀ / 3) * (2 * cos ((vieteShiftAngle a₀ a₂ + 2 * π * (k : ℝ)) / 3) + 1) := rfl

/-- Periodicity `vieteShiftRoot a₀ a₂ (k + 3) = vieteShiftRoot a₀ a₂ k` in `k`. -/
@[simp, grind =] theorem vieteShiftRoot_add_three (a₀ a₂ : ℝ) (k : ℕ) :
    vieteShiftRoot a₀ a₂ (k + 3) = vieteShiftRoot a₀ a₂ k := by
  rw [vieteShiftRoot_def, vieteShiftRoot_def, Nat.cast_add, Nat.cast_ofNat,
    show (vieteShiftAngle a₀ a₂ + 2 * π * ((k : ℝ) + 3)) / 3 =
      (vieteShiftAngle a₀ a₂ + 2 * π * (k : ℝ)) / 3 + 2 * π by ring, cos_add_two_pi]

/-- Sum of the three shifted Viète branches equals `-a₀`. -/
theorem vieteShiftRoot_zero_add_one_add_two (a₀ a₂ : ℝ) :
    vieteShiftRoot a₀ a₂ 0 + vieteShiftRoot a₀ a₂ 1 + vieteShiftRoot a₀ a₂ 2 = -a₀ := by
  simp only [vieteShiftRoot_def, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  set α := vieteShiftAngle a₀ a₂ / 3
  rw [show (vieteShiftAngle a₀ a₂ + 2 * π * 0) / 3 = α by ring,
    show (vieteShiftAngle a₀ a₂ + 2 * π * 1) / 3 = α + 2 * π / 3 by ring,
    show (vieteShiftAngle a₀ a₂ + 2 * π * 2) / 3 = α + 4 * π / 3 by ring]
  linear_combination -(2 * a₀ / 3) * cos_phase_sum α

/-- For `a₀ < 0`, `1 + 27 * a₂ / (2 * a₀ ^ 3)` lies in `[-1, 1]` iff `0 ≤ a₂` and
`4 * a₀ ^ 3 + 27 * a₂ ≤ 0`. -/
theorem vieteShiftCosArg_mem_Icc_iff {a₀ : ℝ} (ha₀ : a₀ < 0) (a₂ : ℝ) :
    1 + 27 * a₂ / (2 * a₀ ^ 3) ∈ Set.Icc (-1) 1 ↔ 0 ≤ a₂ ∧ 4 * a₀ ^ 3 + 27 * a₂ ≤ 0 := by
  have hden : 2 * a₀ ^ 3 < 0 := by linarith [Odd.pow_neg (by decide : Odd 3) ha₀]
  have heq : 1 + 27 * a₂ / (2 * a₀ ^ 3) + 1 = (4 * a₀ ^ 3 + 27 * a₂) / (2 * a₀ ^ 3) := by
    field_simp [ha₀.ne]; ring
  rw [Set.mem_Icc]; refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨ha₂, hΔ⟩ ↦ ?_⟩
  · have hmul1 := mul_nonneg_of_nonpos_of_nonpos (show 27 * a₂ / (2 * a₀ ^ 3) ≤ 0 by linarith)
      hden.le
    rw [div_mul_cancel₀ _ hden.ne] at hmul1
    have hmul2 := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (4 * a₀ ^ 3 + 27 * a₂) / (2 * a₀ ^ 3) by linarith) hden.le
    rw [div_mul_cancel₀ _ hden.ne] at hmul2
    exact ⟨by linarith, hmul2⟩
  · exact ⟨by linarith [div_nonneg_of_nonpos hΔ hden.le],
      by linarith [div_nonpos_of_nonneg_of_nonpos (show 0 ≤ 27 * a₂ by linarith) hden.le]⟩

/-- When `a₀ < 0`, `0 ≤ a₂`, and `4 * a₀ ^ 3 + 27 * a₂ ≤ 0`, `1 + 27 * a₂ / (2 * a₀ ^ 3)` belongs
to `[-1, 1]`. -/
theorem vieteShiftCosArg_mem_Icc {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 ≤ a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ ≤ 0) :
    1 + 27 * a₂ / (2 * a₀ ^ 3) ∈ Set.Icc (-1) 1 :=
  (vieteShiftCosArg_mem_Icc_iff ha₀ a₂).mpr ⟨ha₂, hΔ⟩

/-- When `a₀ < 0`, `0 ≤ a₂`, and `4 * a₀ ^ 3 + 27 * a₂ ≤ 0`, `cos (vieteShiftAngle a₀ a₂)`
recovers `1 + 27 * a₂ / (2 * a₀ ^ 3)`. -/
theorem cos_vieteShiftAngle {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 ≤ a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ ≤ 0) :
    cos (vieteShiftAngle a₀ a₂) = 1 + 27 * a₂ / (2 * a₀ ^ 3) :=
  cos_arccos (vieteShiftCosArg_mem_Icc ha₀ ha₂ hΔ).1 (vieteShiftCosArg_mem_Icc ha₀ ha₂ hΔ).2

/-- `Real.vieteShiftAngle a₀ a₂` always lies in `[0, π]`. -/
theorem vieteShiftAngle_mem_Icc (a₀ a₂ : ℝ) : vieteShiftAngle a₀ a₂ ∈ Set.Icc 0 π :=
  ⟨arccos_nonneg _, arccos_le_pi _⟩

private lemma vieteShiftAngle_pos_iff {a₀ : ℝ} (ha₀ : a₀ < 0) (a₂ : ℝ) :
    0 < vieteShiftAngle a₀ a₂ ↔ 0 < a₂ := by
  have hden : 2 * a₀ ^ 3 < 0 := by linarith [Odd.pow_neg (by decide : Odd 3) ha₀]
  rw [vieteShiftAngle_def, arccos_pos]
  refine ⟨fun h ↦ ?_, fun ha₂ ↦
    by linarith [div_neg_of_pos_of_neg (show 0 < 27 * a₂ by linarith) hden]⟩
  have hmul := mul_pos_of_neg_of_neg (show 27 * a₂ / (2 * a₀ ^ 3) < 0 by linarith) hden
  rw [div_mul_cancel₀ _ hden.ne] at hmul; linarith

private lemma vieteShiftAngle_lt_pi_iff {a₀ : ℝ} (ha₀ : a₀ < 0) (a₂ : ℝ) :
    vieteShiftAngle a₀ a₂ < π ↔ 4 * a₀ ^ 3 + 27 * a₂ < 0 := by
  have hden : 2 * a₀ ^ 3 < 0 := by linarith [Odd.pow_neg (by decide : Odd 3) ha₀]
  have heq : 1 + 27 * a₂ / (2 * a₀ ^ 3) + 1 = (4 * a₀ ^ 3 + 27 * a₂) / (2 * a₀ ^ 3) := by
    field_simp [ha₀.ne]; ring
  rw [vieteShiftAngle_def, arccos_lt_pi]
  refine ⟨fun h ↦ ?_, fun hΔ ↦ by linarith [div_pos_of_neg_of_neg hΔ hden]⟩
  have hmul := mul_neg_of_pos_of_neg
    (show 0 < (4 * a₀ ^ 3 + 27 * a₂) / (2 * a₀ ^ 3) by linarith) hden
  rwa [div_mul_cancel₀ _ hden.ne] at hmul

/-- For `a₀ < 0`, `vieteShiftAngle a₀ a₂ ∈ (0, π)` iff `0 < a₂` and `4 * a₀ ^ 3 + 27 * a₂ < 0`. -/
theorem vieteShiftAngle_mem_Ioo_iff {a₀ : ℝ} (ha₀ : a₀ < 0) (a₂ : ℝ) :
    vieteShiftAngle a₀ a₂ ∈ Set.Ioo 0 π ↔ 0 < a₂ ∧ 4 * a₀ ^ 3 + 27 * a₂ < 0 :=
  and_congr (vieteShiftAngle_pos_iff ha₀ a₂) (vieteShiftAngle_lt_pi_iff ha₀ a₂)

/-- Exact equality `vieteShiftAngle a₀ a₂ = vieteAngle (-(a₀ ^ 2) / 3) (2 * a₀ ^ 3 / 27 + a₂)`
whenever `a₀ < 0`. -/
theorem vieteShiftAngle_eq_vieteAngle {a₀ : ℝ} (ha₀ : a₀ < 0) (a₂ : ℝ) :
    vieteShiftAngle a₀ a₂ = vieteAngle (-(a₀ ^ 2) / 3) (2 * a₀ ^ 3 / 27 + a₂) := by
  rw [vieteShiftAngle_def, vieteAngle_def]; congr 1
  rw [show -3 / (-(a₀ ^ 2) / 3) = (-3 / a₀) ^ 2 by field_simp [ha₀.ne],
    sqrt_sq (div_nonneg_of_nonpos (by norm_num) ha₀.le)]; field_simp [ha₀.ne]; ring

/-- Exact shift relation expressing `vieteShiftRoot a₀ a₂ k` via `Real.vieteRoot` for `a₀ < 0`. -/
theorem vieteShiftRoot_eq_sub {a₀ : ℝ} (ha₀ : a₀ < 0) (a₂ : ℝ) (k : ℕ) :
    vieteShiftRoot a₀ a₂ k =
      vieteRoot (-(a₀ ^ 2) / 3) (2 * a₀ ^ 3 / 27 + a₂) k - a₀ / 3 := by
  rw [vieteShiftRoot_def, vieteRoot_def, vieteShiftAngle_eq_vieteAngle ha₀ a₂,
    show -(-(a₀ ^ 2) / 3) / 3 = (-a₀ / 3) ^ 2 by ring, sqrt_sq (by linarith)]; ring

/-- **Shifted Viète cubic theorem**: when `a₀ < 0`, `0 ≤ a₂`, and `4 * a₀ ^ 3 + 27 * a₂ ≤ 0`,
`vieteShiftRoot a₀ a₂ k` is a root of `x ^ 3 + a₀ * x ^ 2 + a₂ = 0` for every `k : ℕ`. -/
theorem monicQuadCubic_vieteShiftRoot {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 ≤ a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ ≤ 0) (k : ℕ) :
    monicQuadCubic a₀ a₂ (vieteShiftRoot a₀ a₂ k) = 0 := by
  have hp : -(a₀ ^ 2) / 3 < 0 := by linarith [sq_pos_of_ne_zero ha₀.ne]
  have hdisc : 0 ≤ depressedCubicDiscriminant (-(a₀ ^ 2) / 3) (2 * a₀ ^ 3 / 27 + a₂) := by
    rw [depressedCubicDiscriminant_monicQuadCubic]; nlinarith
  rw [vieteShiftRoot_eq_sub ha₀ a₂ k, monicQuadCubic_sub_div_three]
  exact depressedCubic_vieteRoot hp hdisc k

/-- Complete linear factorization of `monicQuadCubic a₀ a₂` into its three shifted Viète factors
when `a₀ < 0`, `0 ≤ a₂`, and `4 * a₀ ^ 3 + 27 * a₂ ≤ 0`. -/
theorem monicQuadCubic_eq_prod_vieteShiftRoot {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 ≤ a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ ≤ 0) (x : ℝ) :
    monicQuadCubic a₀ a₂ x =
      (x - vieteShiftRoot a₀ a₂ 0) * (x - vieteShiftRoot a₀ a₂ 1) *
        (x - vieteShiftRoot a₀ a₂ 2) := by
  have hp : -(a₀ ^ 2) / 3 < 0 := by linarith [sq_pos_of_ne_zero ha₀.ne]
  have hdisc : 0 ≤ depressedCubicDiscriminant (-(a₀ ^ 2) / 3) (2 * a₀ ^ 3 / 27 + a₂) := by
    rw [depressedCubicDiscriminant_monicQuadCubic]; nlinarith
  rw [monicQuadCubic_eq_depressedCubic, depressedCubic_eq_prod_vieteRoot hp hdisc]
  simp only [vieteShiftRoot_eq_sub ha₀ a₂]; ring

/-- When `a₀ < 0`, `0 ≤ a₂`, and `4 * a₀ ^ 3 + 27 * a₂ ≤ 0`, `monicQuadCubic a₀ a₂ x = 0` iff `x`
equals `vieteShiftRoot a₀ a₂ 0`, `vieteShiftRoot a₀ a₂ 1`, or `vieteShiftRoot a₀ a₂ 2`. -/
theorem monicQuadCubic_eq_zero_iff_vieteShiftRoot {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 ≤ a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ ≤ 0) (x : ℝ) :
    monicQuadCubic a₀ a₂ x = 0 ↔
      x = vieteShiftRoot a₀ a₂ 0 ∨ x = vieteShiftRoot a₀ a₂ 1 ∨ x = vieteShiftRoot a₀ a₂ 2 := by
  rw [monicQuadCubic_eq_prod_vieteShiftRoot ha₀ ha₂ hΔ x, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero, sub_eq_zero, or_assoc]

/-- Whenever `a₀ < 0` and `0 < a₂`, `vieteShiftRoot a₀ a₂ 1 < 0`. -/
theorem vieteShiftRoot_one_neg {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 < a₂) :
    vieteShiftRoot a₀ a₂ 1 < 0 := by
  have hc := (cos_viete_bounds_of_pos_of_le_pi ((vieteShiftAngle_pos_iff ha₀ a₂).mpr ha₂)
    (vieteShiftAngle_mem_Icc a₀ a₂).2).1
  rw [vieteShiftRoot_def]; nlinarith

/-- Whenever `a₀ < 0` and `0 < a₂`, `0 < vieteShiftRoot a₀ a₂ 2`. -/
theorem vieteShiftRoot_two_pos {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 < a₂) :
    0 < vieteShiftRoot a₀ a₂ 2 := by
  have hc := (cos_viete_bounds_of_pos_of_le_pi ((vieteShiftAngle_pos_iff ha₀ a₂).mpr ha₂)
    (vieteShiftAngle_mem_Icc a₀ a₂).2).2.1
  rw [vieteShiftRoot_def]; nlinarith

/-- Whenever `a₀ < 0` and `0 < a₂`, `vieteShiftRoot a₀ a₂ 0 < -a₀`. -/
theorem vieteShiftRoot_zero_lt_neg_first {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 < a₂) :
    vieteShiftRoot a₀ a₂ 0 < -a₀ := by
  have hc := (cos_viete_bounds_of_pos_of_le_pi ((vieteShiftAngle_pos_iff ha₀ a₂).mpr ha₂)
    (vieteShiftAngle_mem_Icc a₀ a₂).2).2.2
  rw [vieteShiftRoot_def]; nlinarith

/-- Whenever `a₀ < 0` and `4 * a₀ ^ 3 + 27 * a₂ < 0`, `a₀ / 3 < vieteShiftRoot a₀ a₂ 1`. -/
theorem div_three_lt_vieteShiftRoot_one {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) :
    a₀ / 3 < vieteShiftRoot a₀ a₂ 1 := by
  have hc := (cos_viete_bounds_of_nonneg_of_lt_pi (vieteShiftAngle_mem_Icc a₀ a₂).1
    ((vieteShiftAngle_lt_pi_iff ha₀ a₂).mpr hΔ)).1
  rw [vieteShiftRoot_def]; nlinarith

/-- Whenever `a₀ < 0` and `4 * a₀ ^ 3 + 27 * a₂ < 0`, `vieteShiftRoot a₀ a₂ 2 < -2 * a₀ / 3`. -/
theorem vieteShiftRoot_two_lt_critical {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) :
    vieteShiftRoot a₀ a₂ 2 < -2 * a₀ / 3 := by
  have hc := (cos_viete_bounds_of_nonneg_of_lt_pi (vieteShiftAngle_mem_Icc a₀ a₂).1
    ((vieteShiftAngle_lt_pi_iff ha₀ a₂).mpr hΔ)).2.1
  rw [vieteShiftRoot_def]; nlinarith

/-- Whenever `a₀ < 0` and `4 * a₀ ^ 3 + 27 * a₂ < 0`, `-2 * a₀ / 3 < vieteShiftRoot a₀ a₂ 0`. -/
theorem critical_lt_vieteShiftRoot_zero {a₀ a₂ : ℝ} (ha₀ : a₀ < 0)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) : -2 * a₀ / 3 < vieteShiftRoot a₀ a₂ 0 := by
  have hc := (cos_viete_bounds_of_nonneg_of_lt_pi (vieteShiftAngle_mem_Icc a₀ a₂).1
    ((vieteShiftAngle_lt_pi_iff ha₀ a₂).mpr hΔ)).2.2
  rw [vieteShiftRoot_def]; nlinarith

/-- In the strict regime (`a₀ < 0`, `0 < a₂`, `4 * a₀ ^ 3 + 27 * a₂ < 0`), `vieteShiftRoot a₀ a₂ 1`
lies strictly in `(a₀ / 3, 0)`. -/
theorem vieteShiftRoot_one_mem_Ioo {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 < a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) : vieteShiftRoot a₀ a₂ 1 ∈ Set.Ioo (a₀ / 3) 0 :=
  ⟨div_three_lt_vieteShiftRoot_one ha₀ hΔ, vieteShiftRoot_one_neg ha₀ ha₂⟩

/-- In the strict regime (`a₀ < 0`, `0 < a₂`, `4 * a₀ ^ 3 + 27 * a₂ < 0`), `vieteShiftRoot a₀ a₂ 2`
lies strictly in `(0, -2 * a₀ / 3)` (supercritical branch). -/
theorem vieteShiftRoot_two_mem_Ioo {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 < a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) : vieteShiftRoot a₀ a₂ 2 ∈ Set.Ioo 0 (-2 * a₀ / 3) :=
  ⟨vieteShiftRoot_two_pos ha₀ ha₂, vieteShiftRoot_two_lt_critical ha₀ hΔ⟩

/-- In the strict regime (`a₀ < 0`, `0 < a₂`, `4 * a₀ ^ 3 + 27 * a₂ < 0`), `vieteShiftRoot a₀ a₂ 0`
lies strictly in `(-2 * a₀ / 3, -a₀)` (subcritical branch). -/
theorem vieteShiftRoot_zero_mem_Ioo {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 < a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) : vieteShiftRoot a₀ a₂ 0 ∈ Set.Ioo (-2 * a₀ / 3) (-a₀) :=
  ⟨critical_lt_vieteShiftRoot_zero ha₀ hΔ, vieteShiftRoot_zero_lt_neg_first ha₀ ha₂⟩

/-- For `a₀ < 0`, `0 < a₂`, `4 * a₀ ^ 3 + 27 * a₂ < 0`, and `x ∈ [0, -2 * a₀ / 3]`,
`monicQuadCubic a₀ a₂ x = 0` iff `x = vieteShiftRoot a₀ a₂ 2`. -/
theorem monicQuadCubic_eq_zero_iff_of_mem_Icc {a₀ a₂ x : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 < a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) (hx : x ∈ Set.Icc 0 (-2 * a₀ / 3)) :
    monicQuadCubic a₀ a₂ x = 0 ↔ x = vieteShiftRoot a₀ a₂ 2 := by
  have h1 := vieteShiftRoot_one_neg ha₀ ha₂
  have h0 := critical_lt_vieteShiftRoot_zero ha₀ hΔ
  rw [Set.mem_Icc] at hx
  refine ⟨fun hroot ↦ ?_, fun h ↦ h ▸ monicQuadCubic_vieteShiftRoot ha₀ ha₂.le hΔ.le 2⟩
  rcases (monicQuadCubic_eq_zero_iff_vieteShiftRoot ha₀ ha₂.le hΔ.le x).mp hroot with
      rfl | rfl | rfl <;> first | rfl | linarith

/-- For `a₀ < 0`, `0 < a₂`, and `4 * a₀ ^ 3 + 27 * a₂ < 0`, `x ∈ (0, -2 * a₀ / 3)` is a root of
`monicQuadCubic a₀ a₂` iff `x = vieteShiftRoot a₀ a₂ 2`. -/
theorem monicQuadCubic_eq_zero_iff_eq_vieteShiftRoot_two {a₀ a₂ : ℝ} (ha₀ : a₀ < 0)
    (ha₂ : 0 < a₂) (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) (x : ℝ) :
    x ∈ Set.Ioo 0 (-2 * a₀ / 3) ∧ monicQuadCubic a₀ a₂ x = 0 ↔ x = vieteShiftRoot a₀ a₂ 2 :=
  ⟨fun ⟨hx, hroot⟩ ↦
    (monicQuadCubic_eq_zero_iff_of_mem_Icc ha₀ ha₂ hΔ (Set.Ioo_subset_Icc_self hx)).mp hroot,
    fun h ↦ h ▸ ⟨vieteShiftRoot_two_mem_Ioo ha₀ ha₂ hΔ,
      monicQuadCubic_vieteShiftRoot ha₀ ha₂.le hΔ.le 2⟩⟩

/-- Unique existence of the supercritical root `vieteShiftRoot a₀ a₂ 2` of `monicQuadCubic a₀ a₂`
in `(0, -2 * a₀ / 3)` when `a₀ < 0`, `0 < a₂`, and `4 * a₀ ^ 3 + 27 * a₂ < 0`. -/
theorem existsUnique_monicQuadCubic_eq_zero_Ioo {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 < a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 (-2 * a₀ / 3) ∧ monicQuadCubic a₀ a₂ x = 0 :=
  ⟨vieteShiftRoot a₀ a₂ 2,
    (monicQuadCubic_eq_zero_iff_eq_vieteShiftRoot_two ha₀ ha₂ hΔ _).mpr rfl,
    fun x hx ↦ (monicQuadCubic_eq_zero_iff_eq_vieteShiftRoot_two ha₀ ha₂ hΔ x).mp hx⟩

/-- For `a₀ < 0`, `0 < a₂`, `4 * a₀ ^ 3 + 27 * a₂ < 0`, and `x ∈ [-2 * a₀ / 3, ∞)`,
`monicQuadCubic a₀ a₂ x = 0` iff `x = vieteShiftRoot a₀ a₂ 0`. -/
theorem monicQuadCubic_eq_zero_iff_of_mem_Ici {a₀ a₂ x : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 < a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) (hx : x ∈ Set.Ici (-2 * a₀ / 3)) :
    monicQuadCubic a₀ a₂ x = 0 ↔ x = vieteShiftRoot a₀ a₂ 0 := by
  have h1 := vieteShiftRoot_one_neg ha₀ ha₂
  have h2 := vieteShiftRoot_two_lt_critical ha₀ hΔ
  rw [Set.mem_Ici] at hx
  refine ⟨fun hroot ↦ ?_, fun h ↦ h ▸ monicQuadCubic_vieteShiftRoot ha₀ ha₂.le hΔ.le 0⟩
  rcases (monicQuadCubic_eq_zero_iff_vieteShiftRoot ha₀ ha₂.le hΔ.le x).mp hroot with
      rfl | rfl | rfl <;> first | rfl | linarith

/-- For `a₀ < 0`, `0 < a₂`, and `4 * a₀ ^ 3 + 27 * a₂ < 0`, `x ∈ (-2 * a₀ / 3, ∞)` is a root of
`monicQuadCubic a₀ a₂` iff `x = vieteShiftRoot a₀ a₂ 0`. -/
theorem monicQuadCubic_eq_zero_iff_eq_vieteShiftRoot_zero {a₀ a₂ : ℝ} (ha₀ : a₀ < 0)
    (ha₂ : 0 < a₂) (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) (x : ℝ) :
    x ∈ Set.Ioi (-2 * a₀ / 3) ∧ monicQuadCubic a₀ a₂ x = 0 ↔ x = vieteShiftRoot a₀ a₂ 0 :=
  ⟨fun ⟨hx, hroot⟩ ↦
    (monicQuadCubic_eq_zero_iff_of_mem_Ici ha₀ ha₂ hΔ (Set.Ioi_subset_Ici_self hx)).mp hroot,
    fun h ↦ h ▸ ⟨critical_lt_vieteShiftRoot_zero ha₀ hΔ,
      monicQuadCubic_vieteShiftRoot ha₀ ha₂.le hΔ.le 0⟩⟩

/-- Unique existence of the subcritical root `vieteShiftRoot a₀ a₂ 0` of `monicQuadCubic a₀ a₂`
in `(-2 * a₀ / 3, ∞)` when `a₀ < 0`, `0 < a₂`, and `4 * a₀ ^ 3 + 27 * a₂ < 0`. -/
theorem existsUnique_monicQuadCubic_eq_zero_Ioi {a₀ a₂ : ℝ} (ha₀ : a₀ < 0) (ha₂ : 0 < a₂)
    (hΔ : 4 * a₀ ^ 3 + 27 * a₂ < 0) :
    ∃! x : ℝ, x ∈ Set.Ioi (-2 * a₀ / 3) ∧ monicQuadCubic a₀ a₂ x = 0 :=
  ⟨vieteShiftRoot a₀ a₂ 0,
    (monicQuadCubic_eq_zero_iff_eq_vieteShiftRoot_zero ha₀ ha₂ hΔ _).mpr rfl,
    fun x hx ↦ (monicQuadCubic_eq_zero_iff_eq_vieteShiftRoot_zero ha₀ ha₂ hΔ x).mp hx⟩

/-- At the critical boundary `4 * a₀ ^ 3 + 27 * a₂ = 0` (`a₀ < 0`), `vieteShiftAngle a₀ a₂ = π`. -/
theorem vieteShiftAngle_of_critical {a₀ a₂ : ℝ} (ha₀ : a₀ < 0)
    (hcrit : 4 * a₀ ^ 3 + 27 * a₂ = 0) : vieteShiftAngle a₀ a₂ = π := by
  have hval : 1 + 27 * a₂ / (2 * a₀ ^ 3) = -1 := by
    rw [show 27 * a₂ = -4 * a₀ ^ 3 by linarith]; field_simp [ha₀.ne]; ring
  rw [vieteShiftAngle_def, hval, arccos_neg_one]

/-- At `4 * a₀ ^ 3 + 27 * a₂ = 0` (`a₀ < 0`), `vieteShiftRoot a₀ a₂ 0 = -2 * a₀ / 3`. -/
theorem vieteShiftRoot_zero_of_critical {a₀ a₂ : ℝ} (ha₀ : a₀ < 0)
    (hcrit : 4 * a₀ ^ 3 + 27 * a₂ = 0) : vieteShiftRoot a₀ a₂ 0 = -2 * a₀ / 3 := by
  rw [vieteShiftRoot_def, vieteShiftAngle_of_critical ha₀ hcrit, Nat.cast_zero, mul_zero, add_zero,
    cos_pi_div_three]; ring

/-- At `4 * a₀ ^ 3 + 27 * a₂ = 0` (`a₀ < 0`), `vieteShiftRoot a₀ a₂ 2 = -2 * a₀ / 3`. -/
theorem vieteShiftRoot_two_of_critical {a₀ a₂ : ℝ} (ha₀ : a₀ < 0)
    (hcrit : 4 * a₀ ^ 3 + 27 * a₂ = 0) : vieteShiftRoot a₀ a₂ 2 = -2 * a₀ / 3 := by
  rw [vieteShiftRoot_def, vieteShiftAngle_of_critical ha₀ hcrit, Nat.cast_ofNat,
    cos_add_four_pi_div_three_eq, show (2 * π - π) / 3 = π / 3 by ring, cos_pi_div_three]; ring

/-- At `4 * a₀ ^ 3 + 27 * a₂ = 0` (`a₀ < 0`), `vieteShiftRoot a₀ a₂ 1 = a₀ / 3`. -/
theorem vieteShiftRoot_one_of_critical {a₀ a₂ : ℝ} (ha₀ : a₀ < 0)
    (hcrit : 4 * a₀ ^ 3 + 27 * a₂ = 0) : vieteShiftRoot a₀ a₂ 1 = a₀ / 3 := by
  rw [vieteShiftRoot_def, vieteShiftAngle_of_critical ha₀ hcrit,
    show (π + 2 * π * (1 : ℕ)) / 3 = π by push_cast; ring, cos_pi]; ring

/-- Whenever `4 * a₀ ^ 3 + 27 * a₂ = 0`, `signedCbrt (2 * a₂) = -2 * a₀ / 3`. -/
theorem signedCbrt_two_mul_of_critical {a₀ a₂ : ℝ} (hcrit : 4 * a₀ ^ 3 + 27 * a₂ = 0) :
    signedCbrt (2 * a₂) = -2 * a₀ / 3 := by
  rw [show 2 * a₂ = (-2 * a₀ / 3) ^ 3 by linarith, signedCbrt_cube]

/-- At the critical boundary `4 * a₀ ^ 3 + 27 * a₂ = 0` with `a₀ < 0`, any `x ≥ 0` satisfies
`monicQuadCubic a₀ a₂ x = 0` iff `x = -2 * a₀ / 3`. -/
theorem monicQuadCubic_eq_zero_iff_of_nonneg_of_critical {a₀ a₂ x : ℝ} (ha₀ : a₀ < 0)
    (hcrit : 4 * a₀ ^ 3 + 27 * a₂ = 0) (hx : 0 ≤ x) :
    monicQuadCubic a₀ a₂ x = 0 ↔ x = -2 * a₀ / 3 := by
  rw [monicQuadCubic_eq_sq_mul_add, hcrit, zero_div, add_zero, mul_eq_zero, sq_eq_zero_iff]
  exact ⟨fun h ↦ by rcases h with h | h <;> linarith, fun h ↦ Or.inl (by linarith)⟩

/-- Evaluation `vieteShiftAngle a₀ 0 = 0` at `a₂ = 0` for every `a₀ : ℝ`. -/
@[simp, grind =] theorem vieteShiftAngle_zero_right (a₀ : ℝ) : vieteShiftAngle a₀ 0 = 0 := by
  simp [vieteShiftAngle_def]

/-- Evaluation `vieteShiftRoot a₀ 0 0 = -a₀` at `a₂ = 0` for every `a₀ : ℝ`. -/
@[simp, grind =] theorem vieteShiftRoot_zero_right_zero (a₀ : ℝ) :
    vieteShiftRoot a₀ 0 0 = -a₀ := by
  rw [vieteShiftRoot_def, vieteShiftAngle_zero_right, Nat.cast_zero, mul_zero, add_zero, zero_div,
    cos_zero]; ring

/-- Evaluation `vieteShiftRoot a₀ 0 1 = 0` at `a₂ = 0` for every `a₀ : ℝ`. -/
@[simp, grind =] theorem vieteShiftRoot_zero_right_one (a₀ : ℝ) :
    vieteShiftRoot a₀ 0 1 = 0 := by
  rw [vieteShiftRoot_def, vieteShiftAngle_zero_right,
    show (0 + 2 * π * (1 : ℕ)) / 3 = 2 * π / 3 by push_cast; ring, cos_two_pi_div_three]; ring

/-- Evaluation `vieteShiftRoot a₀ 0 2 = 0` at `a₂ = 0` for every `a₀ : ℝ`. -/
@[simp, grind =] theorem vieteShiftRoot_zero_right_two (a₀ : ℝ) :
    vieteShiftRoot a₀ 0 2 = 0 := by
  rw [vieteShiftRoot_def, vieteShiftAngle_zero_right,
    show (0 + 2 * π * (2 : ℕ)) / 3 = 4 * π / 3 by push_cast; ring, cos_four_pi_div_three]; ring

/-- Beyond the critical threshold (`a₀ < 0` and `0 < 4 * a₀ ^ 3 + 27 * a₂`), `monicQuadCubic a₀ a₂`
is strictly positive on `[0, ∞)`. -/
theorem monicQuadCubic_pos_of_nonneg {a₀ a₂ x : ℝ} (ha₀ : a₀ < 0)
    (hΔ : 0 < 4 * a₀ ^ 3 + 27 * a₂) (hx : 0 ≤ x) : 0 < monicQuadCubic a₀ a₂ x := by
  rw [monicQuadCubic_eq_sq_mul_add]
  linarith [mul_nonneg (sq_nonneg (x + 2 * a₀ / 3)) (show 0 ≤ x - a₀ / 3 by linarith)]

/-- For `a₀ < 0`, `monicQuadCubic a₀ a₂` has a root in `[0, ∞)` iff `4 * a₀ ^ 3 + 27 * a₂ ≤ 0`. -/
theorem exists_nonneg_monicQuadCubic_eq_zero_iff {a₀ : ℝ} (ha₀ : a₀ < 0) (a₂ : ℝ) :
    (∃ x : ℝ, 0 ≤ x ∧ monicQuadCubic a₀ a₂ x = 0) ↔ 4 * a₀ ^ 3 + 27 * a₂ ≤ 0 := by
  refine ⟨fun ⟨x, hx, hroot⟩ ↦ ?_, fun hΔ ↦ ?_⟩
  · by_contra hgt; push Not at hgt; linarith [monicQuadCubic_pos_of_nonneg ha₀ hgt hx]
  · rcases le_or_gt 0 a₂ with ha₂ | ha₂
    · refine ⟨vieteShiftRoot a₀ a₂ 0, ?_, monicQuadCubic_vieteShiftRoot ha₀ ha₂ hΔ 0⟩
      rcases hΔ.eq_or_lt with hcrit | hlt
      · rw [vieteShiftRoot_zero_of_critical ha₀ hcrit]; linarith
      · linarith [critical_lt_vieteShiftRoot_zero ha₀ hlt]
    · set p := -(a₀ ^ 2) / 3; set q := 2 * a₀ ^ 3 / 27 + a₂
      have hdisc : depressedCubicDiscriminant p q ≤ 0 := by
        rw [depressedCubicDiscriminant_monicQuadCubic]; nlinarith
      set x := cardanoRoot p q - a₀ / 3
      have hroot : monicQuadCubic a₀ a₂ x = 0 := by
        rw [monicQuadCubic_sub_div_three]; exact depressedCubic_cardanoRoot hdisc
      have hx_pos : 0 < x := by
        by_contra hx_le; push Not at hx_le; rw [monicQuadCubic_def] at hroot
        have hx3 : x ^ 3 ≤ 0 := by
          rcases hx_le.eq_or_lt with hx0 | hneg
          · rw [hx0]; norm_num
          · exact (Odd.pow_neg (by decide : Odd 3) hneg).le
        linarith [mul_nonpos_of_nonpos_of_nonneg ha₀.le (sq_nonneg x)]
      exact ⟨x, hx_pos.le, hroot⟩

/-- For `a₀ < 0`, `monicQuadCubic a₀ a₂` has a root in `(0, ∞)` iff `4 * a₀ ^ 3 + 27 * a₂ ≤ 0`. -/
theorem exists_pos_monicQuadCubic_eq_zero_iff {a₀ : ℝ} (ha₀ : a₀ < 0) (a₂ : ℝ) :
    (∃ x : ℝ, 0 < x ∧ monicQuadCubic a₀ a₂ x = 0) ↔ 4 * a₀ ^ 3 + 27 * a₂ ≤ 0 := by
  refine ⟨fun ⟨x, hx, hroot⟩ ↦
    (exists_nonneg_monicQuadCubic_eq_zero_iff ha₀ a₂).mp ⟨x, hx.le, hroot⟩, fun hΔ ↦ ?_⟩
  rcases eq_or_ne a₂ 0 with rfl | ha₂_ne
  · exact ⟨-a₀, by linarith, monicQuadCubic_neg_first a₀ 0⟩
  · obtain ⟨x, hx, hroot⟩ := (exists_nonneg_monicQuadCubic_eq_zero_iff ha₀ a₂).mpr hΔ
    exact ⟨x, hx.lt_of_ne' (fun h0 ↦ ha₂_ne ((monicQuadCubic_zero a₀ a₂).symm.trans (h0 ▸ hroot))),
      hroot⟩

end MonicQuadCubic

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete depressed-cubic evaluation witness (`p = -3, q = 0`, `Δ = 108 > 0`):
`vieteAngle (-3) 0 = π / 2` and the three Viète roots evaluate to `-√3 < 0 < √3`. -/
theorem vieteRoot_neg_three_zero :
    depressedCubicDiscriminant (-3) 0 = 108 ∧ vieteAngle (-3) 0 = π / 2 ∧
      vieteRoot (-3) 0 1 = -√3 ∧ vieteRoot (-3) 0 2 = 0 ∧ vieteRoot (-3) 0 0 = √3 ∧
      vieteRoot (-3) 0 1 < vieteRoot (-3) 0 2 ∧ vieteRoot (-3) 0 2 < vieteRoot (-3) 0 0 := by
  have hΔ : depressedCubicDiscriminant (-3) 0 = 108 := by
    rw [depressedCubicDiscriminant_def]; norm_num
  have hsqrt : √(-(-3 : ℝ) / 3) = 1 := by norm_num
  obtain ⟨hc0, hc1, hc2⟩ := cos_pi_div_two_viete
  refine ⟨hΔ, vieteAngle_zero_right (-3), ?_, ?_, ?_,
    vieteRoot_one_lt_two (by norm_num) (by linarith),
    vieteRoot_two_lt_zero (by norm_num) (by linarith)⟩
  · rw [vieteRoot_def, vieteAngle_zero_right, hsqrt, hc1]; ring
  · rw [vieteRoot_def, vieteAngle_zero_right, hsqrt, hc2]; ring
  · rw [vieteRoot_def, vieteAngle_zero_right, hsqrt, hc0]; ring

/-- Asymmetric casus irreducibilis witness (`p = -3, q = 1`, `Δ = 81 > 0`): `x ^ 3 - 3 * x + 1`
has three strictly ordered real roots exhausting its real zero locus. -/
theorem depressedCubic_neg_three_one_vieteRoots :
    depressedCubicDiscriminant (-3) 1 = 81 ∧
      vieteRoot (-3) 1 1 < vieteRoot (-3) 1 2 ∧ vieteRoot (-3) 1 2 < vieteRoot (-3) 1 0 ∧
      ∀ x : ℝ, depressedCubic (-3) 1 x = 0 ↔
        x = vieteRoot (-3) 1 0 ∨ x = vieteRoot (-3) 1 1 ∨ x = vieteRoot (-3) 1 2 := by
  have hΔ : depressedCubicDiscriminant (-3) 1 = 81 := by
    rw [depressedCubicDiscriminant_def]; norm_num
  exact ⟨hΔ, vieteRoot_one_lt_two (by norm_num) (by linarith),
    vieteRoot_two_lt_zero (by norm_num) (by linarith),
    depressedCubic_eq_zero_iff_vieteRoot (by norm_num) (by linarith)⟩

/-- Positive shifted-cubic witness (`a₀ = -3, a₂ = 2`, `4 * a₀ ^ 3 + 27 * a₂ = -54 < 0`):
`vieteShiftRoot (-3) 2` evaluates to `1 - √3`, `1`, and `1 + √3`, strictly separated across
`r₁ < 0 < r₂ < 2 < r₀ < 3`. -/
theorem vieteShiftRoot_neg_three_two :
    4 * (-3 : ℝ) ^ 3 + 27 * 2 = -54 ∧ vieteShiftAngle (-3) 2 = π / 2 ∧
      vieteShiftRoot (-3) 2 1 = 1 - √3 ∧ vieteShiftRoot (-3) 2 2 = 1 ∧
      vieteShiftRoot (-3) 2 0 = 1 + √3 ∧ vieteShiftRoot (-3) 2 1 < 0 ∧
      0 < vieteShiftRoot (-3) 2 2 ∧ vieteShiftRoot (-3) 2 2 < 2 ∧
      2 < vieteShiftRoot (-3) 2 0 ∧ vieteShiftRoot (-3) 2 0 < 3 := by
  have hθ : vieteShiftAngle (-3) 2 = π / 2 := by
    rw [vieteShiftAngle_def, show 1 + 27 * (2 : ℝ) / (2 * (-3) ^ 3) = 0 by norm_num, arccos_zero]
  obtain ⟨hc0, hc1, hc2⟩ := cos_pi_div_two_viete
  refine ⟨by norm_num, hθ,
    by rw [vieteShiftRoot_def, hθ, hc1]; ring,
    by rw [vieteShiftRoot_def, hθ, hc2]; ring,
    by rw [vieteShiftRoot_def, hθ, hc0]; ring,
    vieteShiftRoot_one_neg (by norm_num) (by norm_num),
    vieteShiftRoot_two_pos (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · simpa using vieteShiftRoot_two_lt_critical (a₀ := -3) (a₂ := 2) (by norm_num) (by norm_num)
  · simpa using critical_lt_vieteShiftRoot_zero (a₀ := -3) (a₂ := 2) (by norm_num) (by norm_num)
  · simpa using vieteShiftRoot_zero_lt_neg_first (a₀ := -3) (a₂ := 2) (by norm_num) (by norm_num)

/-- Boundary double-root shifted-cubic witness (`a₀ = -3, a₂ = 4`, `4 * a₀ ^ 3 + 27 * a₂ = 0`):
both positive branches collapse to `2 = -2 * a₀ / 3`, the unique nonnegative root. -/
theorem vieteShiftRoot_neg_three_four :
    4 * (-3 : ℝ) ^ 3 + 27 * 4 = 0 ∧ vieteShiftAngle (-3) 4 = π ∧
      vieteShiftRoot (-3) 4 0 = 2 ∧ vieteShiftRoot (-3) 4 2 = 2 ∧
      vieteShiftRoot (-3) 4 1 = -1 ∧
      ∀ x : ℝ, 0 ≤ x → (monicQuadCubic (-3) 4 x = 0 ↔ x = 2) := by
  have hcrit : 4 * (-3 : ℝ) ^ 3 + 27 * 4 = 0 := by norm_num
  have ha₀ : (-3 : ℝ) < 0 := by norm_num
  refine ⟨hcrit, vieteShiftAngle_of_critical ha₀ hcrit, ?_, ?_, ?_, ?_⟩
  · simpa using vieteShiftRoot_zero_of_critical ha₀ hcrit
  · simpa using vieteShiftRoot_two_of_critical ha₀ hcrit
  · simpa using vieteShiftRoot_one_of_critical ha₀ hcrit
  · intro x hx
    simpa using monicQuadCubic_eq_zero_iff_of_nonneg_of_critical ha₀ hcrit hx

/-- Negative regime-failure witness (`a₀ = -3, a₂ = 5`, `4 * a₀ ^ 3 + 27 * a₂ = 27 > 0`): the
shifted cosine argument `-3 / 2` lies outside `[-1, 1]` (so no real `θ` satisfies
`cos θ = 1 + 27 * 5 / (2 * (-3) ^ 3)`), and `monicQuadCubic (-3) 5 x > 0` for all `x ≥ 0`. -/
theorem monicQuadCubic_neg_three_five_no_nonneg_root :
    4 * (-3 : ℝ) ^ 3 + 27 * 5 = 27 ∧
      1 + 27 * (5 : ℝ) / (2 * (-3) ^ 3) ∉ Set.Icc (-1) 1 ∧
      (¬ ∃ θ : ℝ, cos θ = 1 + 27 * (5 : ℝ) / (2 * (-3) ^ 3)) ∧
      ∀ x : ℝ, 0 ≤ x → 0 < monicQuadCubic (-3) 5 x := by
  refine ⟨by norm_num, by rw [Set.mem_Icc]; norm_num, ?_,
    fun x hx ↦ monicQuadCubic_pos_of_nonneg (by norm_num) (by norm_num) hx⟩
  rintro ⟨θ, hθ⟩
  linarith [(cos_mem_Icc θ).1, show 1 + 27 * (5 : ℝ) / (2 * (-3) ^ 3) = -3 / 2 by norm_num]

end Witnesses

end Real

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Algebraic and Trigonometric Positivity of `GL(2)` Satake Power Sums

This module develops the algebraic, spectral, and Euler-logarithmic positivity theory of `GL(2)`
Satake power sums without assuming Deligne's Ramanujan--Petersson temperedness bound, following:
- R. A. Rankin (1939), *Contributions to the theory of Ramanujan's function $\tau(n)$ and similar
  arithmetical functions II*, Proc. Cambridge Philos. Soc. **35**, 357--372, and
- H. Iwaniec (1997), *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics,
  Vol. 17, American Mathematical Society, Chapters 5 and 13.

## Main mathematical pillars

1. **Self-Rankin power sums and Landau's four-factor `1-2-1` weight (`satakeTrace`,
   `rankinSelfTrace`, `landauFourWeight`)**:
   For arbitrary complex Satake parameters `(α, β) ∈ ℂ × ℂ` and every exponent `m : ℕ`, the
   four-term Rankin--Selberg power trace factors as `|α^m + β^m|^2`, hence has zero imaginary
   part and nonnegative real part (`0 ≤ rankinSelfTrace α β m` in `ComplexOrder`). Combining with
   `ζ(s)` and `L(s ± it, f)` yields `landauFourWeight z = ‖1 + z‖ ^ 2 ≥ 0`.

2. **Squared-Rankin `1-2-2` strict positivity and sharp AM-GM pole-zero optimality
   (`strictRankinWeight`, `quadraticSatakeWeight`)**:
   Completing the square yields `strictRankinWeight z = 2 * ‖z + 1/2‖ ^ 2 + 1/2 ≥ 1/2 > 0` for all
   `z : ℂ`, with unique global minimum `1/2` at `z = -1/2`. For arbitrary real weights
   `(c₀, c₁, c₂)`, global nonnegativity `∀ z : ℂ, 0 ≤ c₀ + 2 * c₁ * z.re + c₂ * ‖z‖ ^ 2` holds if
   and only if `0 ≤ c₀ ∧ 0 ≤ c₂ ∧ c₁ ^ 2 ≤ c₀ * c₂`, forcing `2 * c₁ ≤ c₀ + c₂` with equality if
   and only if `c₀ = c₁ ∧ c₂ = c₁`. Omitting `c₀ > 0` (`c₀ = 0, c₁ = 1, c₂ = 2`) fails at
   `z = -1/4`, where the quadratic form evaluates to `-3/8 < 0`.

3. **Petersson-adjoint Satake pairs and Rankin's `2-4-1-2` factored identity without temperedness
   (`IsPeterssonAdjointPair`, `rankinFactoredWeight`)**:
   Whenever `‖u‖ = 1`, `α * β = u`, and `α + β = u * conj (α + β)` (realized unconditionally by
   both unit-circle tempered pairs and real complementary-series pairs such as `(2, 1/2)`),
   Newton's second-order recurrence propagates Petersson self-duality
   `satakeTrace α β m = u ^ m * conj (satakeTrace α β m)` to every `m : ℕ`. This yields Rankin's
   exact norm-square identity
   `‖(1 + (c * α)^m) * (1 + (c * β)^m)‖ ^ 2 = 2 + 4 * Re(c^m S_m) + ‖S_m‖ ^ 2 + 2 * Re(c^(2m) u^m)`
   for every unit-modulus twist `‖c‖ = 1`, without assuming `‖α‖ = 1` or `‖β‖ = 1`.

4. **Iwaniec's `1-2-2-2-1-1` six-factor weight and open unit disk Euler-logarithm bounds
   (`iwaniecSixWeight`)**:
   Cancellation of imaginary parts between `2 * ‖z‖ ^ 2` and `2 * Re(z ^ 2)` gives the universal
   identity `iwaniecSixWeight z = (1 + 2 * z.re) ^ 2 ≥ 0` on `ℂ`, together with convergent
   Euler-logarithm `HasSum` identities and multiplicative inverse-Euler bounds `≤ 1` on the open
   convergence disk `0 ≤ r < 1`.

## Blueprint anchors

- Subsection `\label{subsec:satake-positivity}`:
  - `\label{def:satake-traces}`: `satakeTrace`, `rankinSelfTrace`, `landauFourWeight`.
  - `\label{lem:satake-trace-basic}`: `satakeTrace_def`, `satakeTrace_zero`, `satakeTrace_one`,
    `satakeTrace_two`, `satakeTrace_comm`, `map_conj_satakeTrace`, `satakeTrace_mul_left`,
    `satakeTrace_add_two`.
  - `\label{thm:rankin-self-trace-positivity}`: `rankinSelfTrace_def`, `rankinSelfTrace_zero`,
    `rankinSelfTrace_comm`, `rankinSelfTrace_eq_mul_conj`, `rankinSelfTrace_eq_norm_sq`,
    `rankinSelfTrace_re`, `rankinSelfTrace_im`, `rankinSelfTrace_re_nonneg`,
    `rankinSelfTrace_nonneg`, `rankinSelfTrace_eq_zero_iff`.
  - `\label{thm:landau-four-weight}`: `landauFourWeight_def`, `landauFourWeight_zero`,
    `landauFourWeight_neg_one`, `landauFourWeight_conj`, `landauFourWeight_eq_norm_one_add_sq`,
    `landauFourWeight_nonneg`, `landauFourWeight_eq_zero_iff`, `one_add_add_conj_add_mul_conj`,
    `landauFourWeight_satake_eq`.
  - `\label{def:strict-and-quadratic-weights}`: `strictRankinWeight`, `quadraticSatakeWeight`.
  - `\label{thm:strict-rankin-weight}`: `strictRankinWeight_def`, `strictRankinWeight_zero`,
    `strictRankinWeight_neg_half`, `strictRankinWeight_eq_landauFourWeight_add_norm_sq`,
    `strictRankinWeight_eq_two_mul_norm_sq_add_half`, `half_le_strictRankinWeight`,
    `strictRankinWeight_pos`, `strictRankinWeight_eq_half_iff`, `strictRankinWeight_gt_half_iff`.
  - `\label{thm:quadratic-nonneg-iff}`: `quadraticSatakeWeight_def`,
    `quadraticSatakeWeight_one_one_one`, `quadraticSatakeWeight_one_one_two`,
    `forall_nonneg_quadratic_iff`, `forall_nonneg_quadraticSatakeWeight_iff`.
  - `\label{thm:amgm-pole-zero-optimality}`: `two_mul_abs_le_add_of_forall_nonneg`,
    `two_mul_le_add_of_forall_nonneg`, `two_mul_eq_add_iff_of_forall_nonneg`,
    `quadraticSatakeWeight_eq_scale_landauFourWeight_of_balance`.
  - `\label{prop:no-zeta-sharpness}`: `no_zeta_weight_at_neg_quarter`,
    `no_zeta_weight_neg_quarter_lt_zero`, `not_forall_nonneg_no_zeta_weight`,
    `exists_neg_quadratic_of_zero_const`.
  - `\label{def:petersson-adjoint-pair}`: `IsPeterssonAdjointPair`, `rankinFactoredWeight`.
  - `\label{prop:petersson-adjoint-producers}`: `isPeterssonAdjointPair_def`,
    `IsPeterssonAdjointPair.symm`, `IsPeterssonAdjointPair.conj`,
    `isPeterssonAdjointPair_exp_neg`, `isPeterssonAdjointPair_I_mul_exp`,
    `isPeterssonAdjointPair_two_inv`, `norm_two_ne_one_of_two_inv`,
    `isPeterssonAdjointPair_unit_tempered`, `isPeterssonAdjointPair_unit_complementary`.
  - `\label{thm:petersson-spectral-dichotomy}`:
    `IsPeterssonAdjointPair.tempered_or_complementary`.
  - `\label{thm:petersson-satake-self-duality}`:
    `IsPeterssonAdjointPair.satakeTrace_eq_pow_mul_conj`, `IsPeterssonAdjointPair.pow`,
    `nonunit_char_self_duality_fails_at_two`.
  - `\label{thm:rankin-2412-identity}`: `rankinFactoredWeight_def`,
    `IsPeterssonAdjointPair.norm_one_add_mul_sq`,
    `IsPeterssonAdjointPair.rankinFactoredWeight_eq_norm_sq`,
    `IsPeterssonAdjointPair.rankinFactoredWeight_nonneg`,
    `rankin_2412_nontempered_two_inv_eval`, `rankin_2412_pole_lt_zero_order`.
  - `\label{def:iwaniec-six-weight}`: `iwaniecSixWeight`.
  - `\label{thm:iwaniec-six-weight-positivity}`: `iwaniecSixWeight_def`, `iwaniecSixWeight_zero`,
    `iwaniecSixWeight_conj`, `two_mul_norm_sq_add_two_mul_sq_re`, `iwaniecSixWeight_eq_sq`,
    `iwaniecSixWeight_nonneg`, `iwaniecSixWeight_eq_zero_iff`,
    `one_add_two_z_conj_sq_eq_iwaniecSixWeight`, `satakeTrace_sq_eq_selfTensor`,
    `iwaniec_122211_pole_lt_zero_order`.
  - `\label{thm:euler-log-unit-disk}`: `iwaniecEulerLog`, `rankinEulerLog`,
    `sum_range_iwaniecSixWeight_div_nonneg`, `hasSum_re_pow_div_neg_log`,
    `hasSum_iwaniecSixWeight_scalar_unitDisk`, `iwaniec_eulerLog_scalar_unitDisk_nonneg`,
    `norm_iwaniec_invEuler_scalar_unitDisk_le_one`, `hasSum_iwaniecSixWeight_satake_disk`,
    `iwaniec_satake_eulerLog_nonneg_of_disk`, `iwaniec_satake_eulerLog_unitDisk_nonneg`,
    `IsPeterssonAdjointPair.hasSum_rankinFactoredWeight_disk`,
    `IsPeterssonAdjointPair.rankin_eulerLog_nonneg_of_disk`.
-/

@[expose] public section

open scoped ComplexOrder

namespace ModularSymbols.RankinEdge.Satake

/-! ### Private complex norm-square and conjugation helpers -/

private lemma complex_norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma mul_conj_eq_norm_sq_coe (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_conj_eq_one_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    u * starRingEnd ℂ u = 1 := by
  rw [mul_conj_eq_norm_sq_coe, hu, one_pow, Complex.ofReal_one]

private lemma add_conj_eq_two_mul_re_coe (z : ℂ) :
    z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
    ring
  · simp only [Complex.add_im, Complex.conj_im, add_neg_cancel, Complex.ofReal_im]

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro hsub
  have heq : (1 : ℂ) = w := sub_eq_zero.mp hsub
  rw [← heq, norm_one] at hw
  exact lt_irrefl (1 : ℝ) hw

private lemma norm_one_sub_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 0 < ‖1 - w‖ :=
  norm_pos_iff.mpr (one_sub_ne_zero_of_norm_lt_one hw)

private lemma exp_re_log_one_sub_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    Real.exp ((Complex.log (1 - w)).re) = ‖1 - w‖ := by
  rw [Complex.log_re]
  exact Real.exp_log (norm_one_sub_pos_of_norm_lt_one hw)

/-!
### 1. Satake Power Sums, Self-Rankin Traces, and Four-Factor Landau Positivity
-/

/-- The `m`-th `GL(2)` Satake power-sum trace `α ^ m + β ^ m` attached to local Satake parameters
`α, β : ℂ`. This is the `m`-th power coefficient of the logarithmic derivative of the
degree-two local Euler factor `(1 - α X)⁻¹ (1 - β X)⁻¹`. -/
def satakeTrace (α β : ℂ) (m : ℕ) : ℂ := α ^ m + β ^ m

/-- Definitional unfolding of `satakeTrace`. -/
theorem satakeTrace_def (α β : ℂ) (m : ℕ) : satakeTrace α β m = α ^ m + β ^ m := rfl

/-- At exponent `m = 0`, the `GL(2)` Satake power-sum trace equals the rank `2`. -/
@[simp] theorem satakeTrace_zero (α β : ℂ) : satakeTrace α β 0 = 2 := by
  simp only [satakeTrace, pow_zero]
  norm_num

/-- At exponent `m = 1`, `satakeTrace` recovers the normalized Hecke eigenvalue `α + β`. -/
@[simp] theorem satakeTrace_one (α β : ℂ) : satakeTrace α β 1 = α + β := by
  simp only [satakeTrace, pow_one]

/-- Newton's quadratic identity expressing `satakeTrace α β 2` in terms of `α + β` and `α * β`. -/
theorem satakeTrace_two (α β : ℂ) : satakeTrace α β 2 = (α + β) ^ 2 - 2 * (α * β) := by
  simp only [satakeTrace]
  ring

/-- Symmetry of `satakeTrace` under swapping the Satake roots `α` and `β`. -/
theorem satakeTrace_comm (α β : ℂ) (m : ℕ) : satakeTrace α β m = satakeTrace β α m := by
  simp only [satakeTrace, add_comm]

/-- Complex conjugation commutes with `satakeTrace`. -/
theorem map_conj_satakeTrace (α β : ℂ) (m : ℕ) :
    starRingEnd ℂ (satakeTrace α β m) = satakeTrace (starRingEnd ℂ α) (starRingEnd ℂ β) m := by
  simp only [satakeTrace, map_add, map_pow]

/-- Twisting both Satake roots by a scalar `c : ℂ` scales `satakeTrace` by `c ^ m`. -/
theorem satakeTrace_mul_left (c α β : ℂ) (m : ℕ) :
    satakeTrace (c * α) (c * β) m = c ^ m * satakeTrace α β m := by
  simp only [satakeTrace, mul_pow]
  ring

/-- Newton--Girard second-order linear recurrence for `GL(2)` Satake power sums: `S_{m+2} = (α +
β) S_{m+1} - (α β) S_m`. -/
theorem satakeTrace_add_two (α β : ℂ) (m : ℕ) : satakeTrace α β (m + 2) =
      (α + β) * satakeTrace α β (m + 1) - (α * β) * satakeTrace α β m := by
  simp only [satakeTrace, pow_add, pow_one]
  ring

/-- The `m`-th self-Rankin--Selberg power-sum trace `(α ā)^m + (α β̄)^m + (β ā)^m + (β β̄)^m`
attached to arbitrary complex parameters `α, β : ℂ`. -/
def rankinSelfTrace (α β : ℂ) (m : ℕ) : ℂ :=
  α ^ m * starRingEnd ℂ α ^ m + α ^ m * starRingEnd ℂ β ^ m +
    β ^ m * starRingEnd ℂ α ^ m + β ^ m * starRingEnd ℂ β ^ m

/-- Definitional unfolding of `rankinSelfTrace`. -/
theorem rankinSelfTrace_def (α β : ℂ) (m : ℕ) : rankinSelfTrace α β m =
      α ^ m * starRingEnd ℂ α ^ m + α ^ m * starRingEnd ℂ β ^ m +
        β ^ m * starRingEnd ℂ α ^ m + β ^ m * starRingEnd ℂ β ^ m :=
  rfl

/-- At exponent `m = 0`, the degree-four self-Rankin trace equals `4`. -/
@[simp] theorem rankinSelfTrace_zero (α β : ℂ) : rankinSelfTrace α β 0 = 4 := by
  simp only [rankinSelfTrace, pow_zero, mul_one]
  norm_num

/-- Symmetry of `rankinSelfTrace` under permuting `α` and `β`. -/
theorem rankinSelfTrace_comm (α β : ℂ) (m : ℕ) :
    rankinSelfTrace α β m = rankinSelfTrace β α m := by
  simp only [rankinSelfTrace]
  ring

/-- Exact Hermitian factorization of `rankinSelfTrace` as `satakeTrace * conj (satakeTrace)` for
arbitrary `(α, β) ∈ ℂ × ℂ` without any unit-circle or temperedness assumption. -/
theorem rankinSelfTrace_eq_mul_conj (α β : ℂ) (m : ℕ) :
    rankinSelfTrace α β m = satakeTrace α β m * starRingEnd ℂ (satakeTrace α β m) := by
  simp only [rankinSelfTrace, satakeTrace, map_add, map_pow]
  ring

/-- Universal norm-square identity for the `GL(2) × GL(2)` self-Rankin trace on arbitrary complex
pairs `(α, β) ∈ ℂ × ℂ`. -/
theorem rankinSelfTrace_eq_norm_sq (α β : ℂ) (m : ℕ) :
    rankinSelfTrace α β m = ((‖satakeTrace α β m‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankinSelfTrace_eq_mul_conj, mul_conj_eq_norm_sq_coe]

/-- The real part of `rankinSelfTrace α β m` equals `‖satakeTrace α β m‖ ^ 2`. -/
@[simp] theorem rankinSelfTrace_re (α β : ℂ) (m : ℕ) :
    (rankinSelfTrace α β m).re = ‖satakeTrace α β m‖ ^ 2 := by
  rw [rankinSelfTrace_eq_norm_sq, Complex.ofReal_re]

/-- The imaginary part of `rankinSelfTrace α β m` vanishes identically for all `α, β : ℂ`. -/
@[simp] theorem rankinSelfTrace_im (α β : ℂ) (m : ℕ) : (rankinSelfTrace α β m).im = 0 := by
  rw [rankinSelfTrace_eq_norm_sq, Complex.ofReal_im]

/-- Nonnegativity of the real part of `rankinSelfTrace α β m` for arbitrary `α, β : ℂ`. -/
theorem rankinSelfTrace_re_nonneg (α β : ℂ) (m : ℕ) : 0 ≤ (rankinSelfTrace α β m).re := by
  rw [rankinSelfTrace_re]
  exact sq_nonneg ‖satakeTrace α β m‖

/-- Nonnegativity of `rankinSelfTrace α β m` in the canonical `ComplexOrder` partial order on `ℂ`
for all `α, β : ℂ` and `m : ℕ`. -/
theorem rankinSelfTrace_nonneg (α β : ℂ) (m : ℕ) : 0 ≤ rankinSelfTrace α β m := by
  rw [Complex.nonneg_iff]
  exact ⟨rankinSelfTrace_re_nonneg α β m, (rankinSelfTrace_im α β m).symm⟩

/-- Vanishing criterion: `rankinSelfTrace α β m = 0` if and only if `satakeTrace α β m = 0`. -/
theorem rankinSelfTrace_eq_zero_iff (α β : ℂ) (m : ℕ) :
    rankinSelfTrace α β m = 0 ↔ satakeTrace α β m = 0 := by
  rw [rankinSelfTrace_eq_norm_sq, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero]

/-- Landau's four-factor `1-2-1` real weight `1 + 2 * Re(z) + ‖z‖ ^ 2`, governing the logarithmic
Dirichlet coefficients of `ζ(s) L(s + it, f) L(s - it, f̄) L(s, f × f̄)`. -/
noncomputable def landauFourWeight (z : ℂ) : ℝ := 1 + 2 * z.re + ‖z‖ ^ 2

/-- Definitional unfolding of `landauFourWeight`. -/
theorem landauFourWeight_def (z : ℂ) : landauFourWeight z = 1 + 2 * z.re + ‖z‖ ^ 2 := rfl

/-- At `z = 0`, `landauFourWeight` evaluates to `1`. -/
@[simp] theorem landauFourWeight_zero : landauFourWeight 0 = 1 := by
  simp only [landauFourWeight, Complex.zero_re, norm_zero]
  norm_num

/-- At `z = -1`, `landauFourWeight` vanishes, reflecting exact pole-zero cancellation at a simple
edge zero. -/
@[simp] theorem landauFourWeight_neg_one : landauFourWeight (-1) = 0 := by
  simp only [landauFourWeight, Complex.neg_re, Complex.one_re, norm_neg, norm_one]
  norm_num

/-- Invariance of `landauFourWeight` under complex conjugation. -/
theorem landauFourWeight_conj (z : ℂ) :
    landauFourWeight (starRingEnd ℂ z) = landauFourWeight z := by
  simp only [landauFourWeight, Complex.conj_re, Complex.norm_conj]

/-- Exact norm-square factorization `landauFourWeight z = ‖1 + z‖ ^ 2`. -/
theorem landauFourWeight_eq_norm_one_add_sq (z : ℂ) : landauFourWeight z = ‖1 + z‖ ^ 2 := by
  rw [landauFourWeight, complex_norm_sq_eq_re_sq_add_im_sq, complex_norm_sq_eq_re_sq_add_im_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring

/-- Global nonnegativity `0 ≤ landauFourWeight z` for all `z : ℂ`. -/
theorem landauFourWeight_nonneg (z : ℂ) : 0 ≤ landauFourWeight z := by
  rw [landauFourWeight_eq_norm_one_add_sq]
  exact sq_nonneg ‖1 + z‖

/-- Unique vanishing point of `landauFourWeight`: `landauFourWeight z = 0 ↔ z = -1`. -/
theorem landauFourWeight_eq_zero_iff (z : ℂ) : landauFourWeight z = 0 ↔ z = -1 := by
  rw [landauFourWeight_eq_norm_one_add_sq, sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_neg_eq]
  exact eq_comm

/-- Complex four-term identity `1 + z + z̄ + z z̄ = ‖1 + z‖ ^ 2` in `ℂ`. -/
theorem one_add_add_conj_add_mul_conj (z : ℂ) :
    1 + z + starRingEnd ℂ z + z * starRingEnd ℂ z = ((‖1 + z‖ ^ 2 : ℝ) : ℂ) := by
  calc
    1 + z + starRingEnd ℂ z + z * starRingEnd ℂ z
      = (1 + z) * starRingEnd ℂ (1 + z) := by
          simp only [map_add, map_one]
          ring
    _ = ((‖1 + z‖ ^ 2 : ℝ) : ℂ) := mul_conj_eq_norm_sq_coe (1 + z)

/-- Four-factor Landau trace identity on arbitrary Satake parameters `(α, β) ∈ ℂ × ℂ` and any
unit-modulus vertical shift parameter `c : ℂ` (`‖c‖ = 1`). -/
theorem landauFourWeight_satake_eq (c α β : ℂ) (hc : ‖c‖ = 1) (m : ℕ) :
    (1 : ℂ) + c ^ m * satakeTrace α β m +
        starRingEnd ℂ c ^ m * starRingEnd ℂ (satakeTrace α β m) + rankinSelfTrace α β m =
      ((landauFourWeight (c ^ m * satakeTrace α β m) : ℝ) : ℂ) := by
  have hnorm : ‖c ^ m * satakeTrace α β m‖ ^ 2 = ‖satakeTrace α β m‖ ^ 2 := by
    rw [norm_mul, norm_pow, hc, one_pow, one_mul]
  rw [landauFourWeight_eq_norm_one_add_sq, ← one_add_add_conj_add_mul_conj]
  rw [mul_conj_eq_norm_sq_coe, hnorm, ← rankinSelfTrace_eq_norm_sq]
  simp only [map_mul, map_pow]

/-!
### 2. Squared-Rankin Strict Positivity and Sharp AM-GM Pole-Zero Optimality
-/

/-- The strict squared-Rankin `1-2-2` weight `1 + 2 * Re(z) + 2 * ‖z‖ ^ 2`, corresponding to
doubling the multiplicity of `L(s, f × f̄)` relative to `ζ(s) L(s + it, f) L(s - it, f̄)`. -/
noncomputable def strictRankinWeight (z : ℂ) : ℝ := 1 + 2 * z.re + 2 * ‖z‖ ^ 2

/-- Definitional unfolding of `strictRankinWeight`. -/
theorem strictRankinWeight_def (z : ℂ) : strictRankinWeight z = 1 + 2 * z.re + 2 * ‖z‖ ^ 2 := rfl

/-- At `z = 0`, `strictRankinWeight` evaluates to `1`. -/
@[simp] theorem strictRankinWeight_zero : strictRankinWeight 0 = 1 := by
  simp only [strictRankinWeight, Complex.zero_re, norm_zero]
  norm_num

/-- At the critical point `z = -1 / 2`, `strictRankinWeight` achieves its minimum `1 / 2`. -/
@[simp] theorem strictRankinWeight_neg_half : strictRankinWeight (-1 / 2 : ℂ) = 1 / 2 := by
  rw [strictRankinWeight, complex_norm_sq_eq_re_sq_add_im_sq]
  norm_num

/-- Decomposition of `strictRankinWeight` as `landauFourWeight z + ‖z‖ ^ 2`. -/
theorem strictRankinWeight_eq_landauFourWeight_add_norm_sq (z : ℂ) :
    strictRankinWeight z = landauFourWeight z + ‖z‖ ^ 2 := by
  simp only [strictRankinWeight, landauFourWeight]
  ring

/-- Completing-the-square identity `strictRankinWeight z = 2 * ‖z + 1/2‖ ^ 2 + 1/2`. -/
theorem strictRankinWeight_eq_two_mul_norm_sq_add_half (z : ℂ) :
    strictRankinWeight z = 2 * ‖z + (1 / 2 : ℂ)‖ ^ 2 + 1 / 2 := by
  rw [strictRankinWeight, complex_norm_sq_eq_re_sq_add_im_sq, complex_norm_sq_eq_re_sq_add_im_sq]
  have hre : (z + (1 / 2 : ℂ)).re = z.re + 1 / 2 := by
    simp only [Complex.add_re]
    norm_num
  have him : (z + (1 / 2 : ℂ)).im = z.im := by
    simp only [Complex.add_im]
    norm_num
  rw [hre, him]
  ring

/-- Uniform strict lower bound `1 / 2 ≤ strictRankinWeight z` for every `z : ℂ`. -/
theorem half_le_strictRankinWeight (z : ℂ) : (1 / 2 : ℝ) ≤ strictRankinWeight z := by
  rw [strictRankinWeight_eq_two_mul_norm_sq_add_half]
  have hsq : 0 ≤ 2 * ‖z + (1 / 2 : ℂ)‖ ^ 2 := by positivity
  linarith

/-- Strict positivity `0 < strictRankinWeight z` across the entire complex plane. -/
theorem strictRankinWeight_pos (z : ℂ) : 0 < strictRankinWeight z :=
  lt_of_lt_of_le (by norm_num) (half_le_strictRankinWeight z)

/-- Unique global minimizer: `strictRankinWeight z = 1 / 2` if and only if `z = -1 / 2`. -/
theorem strictRankinWeight_eq_half_iff (z : ℂ) :
    strictRankinWeight z = 1 / 2 ↔ z = (-1 / 2 : ℂ) := by
  rw [strictRankinWeight_eq_two_mul_norm_sq_add_half]
  constructor
  · intro h
    have hsq : ‖z + (1 / 2 : ℂ)‖ ^ 2 = 0 := by linarith
    have hz0 : z + (1 / 2 : ℂ) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    calc
      z = (z + (1 / 2 : ℂ)) - (1 / 2 : ℂ) := by ring
      _ = 0 - (1 / 2 : ℂ) := by rw [hz0]
      _ = (-1 / 2 : ℂ) := by ring
  · rintro rfl
    have hzero : ((-1 / 2 : ℂ) + (1 / 2 : ℂ)) = 0 := by ring
    rw [hzero, norm_zero]
    norm_num

/-- Strict inequality `1 / 2 < strictRankinWeight z` holds whenever `z ≠ -1 / 2`. -/
theorem strictRankinWeight_gt_half_iff (z : ℂ) :
    (1 / 2 : ℝ) < strictRankinWeight z ↔ z ≠ (-1 / 2 : ℂ) := by
  constructor
  · intro hlt heq
    exact ne_of_gt hlt ((strictRankinWeight_eq_half_iff z).mpr heq)
  · intro hne
    exact lt_of_le_of_ne (half_le_strictRankinWeight z)
      (Ne.symm ((not_congr (strictRankinWeight_eq_half_iff z)).mpr hne))

/-- General three-parameter quadratic Satake weight `c₀ + 2 * c₁ * z.re + c₂ * ‖z‖ ^ 2` built from
`{1, Re(z), ‖z‖ ^ 2}` (`ζ(s)`, `L(s ± it, f)`, and `L(s, f × f̄)`). -/
noncomputable def quadraticSatakeWeight (c₀ c₁ c₂ : ℝ) (z : ℂ) : ℝ :=
  c₀ + 2 * c₁ * z.re + c₂ * ‖z‖ ^ 2

/-- Definitional unfolding of `quadraticSatakeWeight`. -/
theorem quadraticSatakeWeight_def (c₀ c₁ c₂ : ℝ) (z : ℂ) :
    quadraticSatakeWeight c₀ c₁ c₂ z = c₀ + 2 * c₁ * z.re + c₂ * ‖z‖ ^ 2 :=
  rfl

/-- Specialization `(1, 1, 1)` of `quadraticSatakeWeight` recovers `landauFourWeight`. -/
@[simp] theorem quadraticSatakeWeight_one_one_one (z : ℂ) :
    quadraticSatakeWeight 1 1 1 z = landauFourWeight z := by
  simp only [quadraticSatakeWeight, landauFourWeight, mul_one, one_mul]

/-- Specialization `(1, 1, 2)` of `quadraticSatakeWeight` recovers `strictRankinWeight`. -/
@[simp] theorem quadraticSatakeWeight_one_one_two (z : ℂ) :
    quadraticSatakeWeight 1 1 2 z = strictRankinWeight z := by
  simp only [quadraticSatakeWeight, strictRankinWeight, mul_one]

/-- **Sharp Discriminant Criterion for Quadratic Satake Weights**: for arbitrary real weights `c₀
c₁ c₂ : ℝ`, the quadratic form `c₀ + 2 * c₁ * z.re + c₂ * ‖z‖ ^ 2` is nonnegative for every `z
: ℂ` if and only if `0 ≤ c₀`, `0 ≤ c₂`, and `c₁ ^ 2 ≤ c₀ * c₂`. -/
theorem forall_nonneg_quadratic_iff (c₀ c₁ c₂ : ℝ) :
    (∀ z : ℂ, 0 ≤ c₀ + 2 * c₁ * z.re + c₂ * ‖z‖ ^ 2) ↔
      (0 ≤ c₀ ∧ 0 ≤ c₂ ∧ c₁ ^ 2 ≤ c₀ * c₂) := by
  constructor
  · intro h
    have hc₀ : 0 ≤ c₀ := by
      have h0 := h 0
      simp only [Complex.zero_re, norm_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h0
      exact h0
    have hc₂ : 0 ≤ c₂ := by
      by_contra hc₂_neg
      push Not at hc₂_neg
      let t : ℝ := max 1 ((c₀ + 1) / (-c₂))
      have ht_ge_one : 1 ≤ t := le_max_left 1 ((c₀ + 1) / (-c₂))
      have ht_ge_bound : (c₀ + 1) / (-c₂) ≤ t := le_max_right 1 ((c₀ + 1) / (-c₂))
      have ht_sq : t ≤ t ^ 2 := by nlinarith
      have hneg_pos : 0 < -c₂ := neg_pos.mpr hc₂_neg
      have hmul : c₀ + 1 ≤ t * -c₂ := (div_le_iff₀ hneg_pos).mp ht_ge_bound
      have himag := h ((t : ℂ) * Complex.I)
      rw [complex_norm_sq_eq_re_sq_add_im_sq] at himag
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_zero, Complex.mul_im, add_zero, zero_pow (by decide : 2 ≠ 0),
        zero_add] at himag
      nlinarith
    have hdisc : c₁ ^ 2 ≤ c₀ * c₂ := by
      rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
      · by_cases hc₁ : c₁ = 0
        · simp only [hc₁, mul_zero, zero_pow (by decide : 2 ≠ 0), le_refl]
        · let t : ℝ := -(c₀ + 1) / (2 * c₁)
          have hreal := h (t : ℂ)
          simp only [Complex.ofReal_re, zero_mul, add_zero] at hreal
          have h2c₁ : 2 * c₁ ≠ 0 := mul_ne_zero two_ne_zero hc₁
          have hcalc : 2 * c₁ * t = -(c₀ + 1) := by
            dsimp only [t]
            field_simp [h2c₁]
          linarith
      · let t : ℝ := -c₁ / c₂
        have hmin := h (t : ℂ)
        rw [complex_norm_sq_eq_re_sq_add_im_sq] at hmin
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_pow (by decide : 2 ≠ 0),
          add_zero] at hmin
        have hc₂_ne : c₂ ≠ 0 := ne_of_gt hc₂_pos
        have hscaled : 0 ≤ c₂ * (c₀ + 2 * c₁ * t + c₂ * t ^ 2) :=
          mul_nonneg (le_of_lt hc₂_pos) hmin
        have hident : c₂ * (c₀ + 2 * c₁ * t + c₂ * t ^ 2) = c₀ * c₂ - c₁ ^ 2 := by
          dsimp only [t]
          field_simp [hc₂_ne]
          ring
        linarith
    exact ⟨hc₀, hc₂, hdisc⟩
  · rintro ⟨hc₀, hc₂, hdisc⟩ z
    rw [complex_norm_sq_eq_re_sq_add_im_sq]
    rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
    · have hc₁_sq : c₁ ^ 2 ≤ 0 := by simpa only [mul_zero] using hdisc
      have hc₁ : c₁ = 0 := by nlinarith
      subst hc₁
      linarith
    · have hprod :
          0 ≤ c₂ * (c₀ + 2 * c₁ * z.re + c₂ * (z.re ^ 2 + z.im ^ 2)) := by
        have hdecomp :
            c₂ * (c₀ + 2 * c₁ * z.re + c₂ * (z.re ^ 2 + z.im ^ 2)) =
              (c₂ * z.re + c₁) ^ 2 + (c₂ * z.im) ^ 2 + (c₀ * c₂ - c₁ ^ 2) := by
          ring
        rw [hdecomp]
        have h1 : 0 ≤ (c₂ * z.re + c₁) ^ 2 := sq_nonneg (c₂ * z.re + c₁)
        have h2 : 0 ≤ (c₂ * z.im) ^ 2 := sq_nonneg (c₂ * z.im)
        linarith
      exact nonneg_of_mul_nonneg_right hprod hc₂_pos

/-- Formulation of `forall_nonneg_quadratic_iff` directly in terms of `quadraticSatakeWeight`. -/
theorem forall_nonneg_quadraticSatakeWeight_iff (c₀ c₁ c₂ : ℝ) :
    (∀ z : ℂ, 0 ≤ quadraticSatakeWeight c₀ c₁ c₂ z) ↔
      (0 ≤ c₀ ∧ 0 ≤ c₂ ∧ c₁ ^ 2 ≤ c₀ * c₂) :=
  forall_nonneg_quadratic_iff c₀ c₁ c₂

/-- **AM-GM Pole-Zero Barrier (Absolute Form)**: any globally nonnegative quadratic weight `c₀ + 2
* c₁ * z.re + c₂ * ‖z‖ ^ 2 ≥ 0` satisfies `2 * |c₁| ≤ c₀ + c₂`. -/
theorem two_mul_abs_le_add_of_forall_nonneg {c₀ c₁ c₂ : ℝ}
    (h : ∀ z : ℂ, 0 ≤ c₀ + 2 * c₁ * z.re + c₂ * ‖z‖ ^ 2) :
    2 * |c₁| ≤ c₀ + c₂ := by
  obtain ⟨hc₀, hc₂, hdisc⟩ := (forall_nonneg_quadratic_iff c₀ c₁ c₂).mp h
  have hsq_diff : 0 ≤ (c₀ - c₂) ^ 2 := sq_nonneg (c₀ - c₂)
  have habs_sq : (2 * |c₁|) ^ 2 ≤ (c₀ + c₂) ^ 2 := by
    have h4 : (2 * |c₁|) ^ 2 = 4 * c₁ ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    nlinarith
  have hsum_nonneg : 0 ≤ c₀ + c₂ := add_nonneg hc₀ hc₂
  nlinarith [abs_nonneg c₁]

/-- **AM-GM Pole-Zero Barrier**: for any globally nonnegative quadratic combination `c₀ + 2 * c₁ *
z.re + c₂ * ‖z‖ ^ 2 ≥ 0` on `ℂ`, the simple-zero weight `2 * c₁` never strictly exceeds the
total simple-pole weight `c₀ + c₂`. -/
theorem two_mul_le_add_of_forall_nonneg {c₀ c₁ c₂ : ℝ}
    (h : ∀ z : ℂ, 0 ≤ c₀ + 2 * c₁ * z.re + c₂ * ‖z‖ ^ 2) :
    2 * c₁ ≤ c₀ + c₂ :=
  le_trans (mul_le_mul_of_nonneg_left (le_abs_self c₁) (by norm_num))
    (two_mul_abs_le_add_of_forall_nonneg h)

/-- **Unique Pole-Zero Balance Theorem**: under global nonnegativity `∀ z : ℂ, 0 ≤ c₀ + 2 * c₁ *
z.re + c₂ * ‖z‖ ^ 2`, exact simple-zero balance `2 * c₁ = c₀ + c₂` holds if and only if `c₀ =
c₁ ∧ c₂ = c₁`. -/
theorem two_mul_eq_add_iff_of_forall_nonneg {c₀ c₁ c₂ : ℝ}
    (h : ∀ z : ℂ, 0 ≤ c₀ + 2 * c₁ * z.re + c₂ * ‖z‖ ^ 2) :
    2 * c₁ = c₀ + c₂ ↔ (c₀ = c₁ ∧ c₂ = c₁) := by
  obtain ⟨_, _, hdisc⟩ := (forall_nonneg_quadratic_iff c₀ c₁ c₂).mp h
  constructor
  · intro hbal
    have hdiff_le : (c₀ - c₂) ^ 2 ≤ 0 := by nlinarith
    have hdiff_ge : 0 ≤ (c₀ - c₂) ^ 2 := sq_nonneg (c₀ - c₂)
    have hdiff_zero : (c₀ - c₂) ^ 2 = 0 := le_antisymm hdiff_le hdiff_ge
    have heq02 : c₀ = c₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Every globally nonnegative quadratic Satake weight achieving exact pole-zero balance `2 * c₁ =
c₀ + c₂` is a nonnegative scalar multiple `c₁ * landauFourWeight z` of Landau's four-factor
weight `|1 + z| ^ 2`. -/
theorem quadraticSatakeWeight_eq_scale_landauFourWeight_of_balance {c₀ c₁ c₂ : ℝ}
    (h : ∀ z : ℂ, 0 ≤ quadraticSatakeWeight c₀ c₁ c₂ z)
    (hbal : 2 * c₁ = c₀ + c₂) (z : ℂ) :
    quadraticSatakeWeight c₀ c₁ c₂ z = c₁ * landauFourWeight z := by
  obtain ⟨rfl, rfl⟩ := (two_mul_eq_add_iff_of_forall_nonneg h).mp hbal
  simp only [quadraticSatakeWeight, landauFourWeight]
  ring

/-- **Sharpness Without `ζ(s)` (`c₀ = 0, c₁ = 1, c₂ = 2`)**: omitting the constant term `1` from
`strictRankinWeight` and evaluating at `z = -1 / 4` yields `-3 / 8`. -/
theorem no_zeta_weight_at_neg_quarter :
    2 * (-1 / 4 : ℂ).re + 2 * ‖(-1 / 4 : ℂ)‖ ^ 2 = -3 / 8 := by
  rw [complex_norm_sq_eq_re_sq_add_im_sq]
  norm_num

/-- Strict negativity `-3 / 8 < 0` at `z = -1 / 4` when the `ζ(s)` constant term `c₀` is dropped
from `strictRankinWeight`. -/
theorem no_zeta_weight_neg_quarter_lt_zero :
    2 * (-1 / 4 : ℂ).re + 2 * ‖(-1 / 4 : ℂ)‖ ^ 2 < 0 := by
  rw [no_zeta_weight_at_neg_quarter]
  norm_num

/-- The `ζ(s)`-free combination `2 * z.re + 2 * ‖z‖ ^ 2` is not globally nonnegative on `ℂ`. -/
theorem not_forall_nonneg_no_zeta_weight :
    ¬ ∀ z : ℂ, 0 ≤ 2 * z.re + 2 * ‖z‖ ^ 2 := by
  intro hall
  exact not_le_of_gt no_zeta_weight_neg_quarter_lt_zero (hall (-1 / 4 : ℂ))

/-- General `c₀ = 0` obstruction: for any `c₁, c₂ : ℝ` with `c₁ ≠ 0`, there exists `z : ℂ` where
`quadraticSatakeWeight 0 c₁ c₂ z < 0`. -/
theorem exists_neg_quadratic_of_zero_const {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) :
    ∃ z : ℂ, quadraticSatakeWeight 0 c₁ c₂ z < 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨_, _, hdisc⟩ := (forall_nonneg_quadraticSatakeWeight_iff 0 c₁ c₂).mp hnone
  have hc₁_zero : c₁ = 0 := by nlinarith
  exact hc₁ hc₁_zero

/-!
### 3. Petersson-Adjoint Satake Pairs and Rankin's `2-4-1-2` Factored Identity
-/

/-- A triple `(u, α, β) ∈ ℂ³` is a **Petersson-adjoint Satake pair** if the central-character
value `u` has unit modulus (`‖u‖ = 1`), the local Satake determinant equals `α * β = u`, and
the Hecke trace satisfies Petersson self-adjointness `α + β = u * conj (α + β)`. Critically,
this condition holds for both tempered Ramanujan pairs (`‖α‖ = ‖β‖ = 1`) and non-tempered
complementary pairs (`α = u * conj α`, `β = u * conj β`). -/
def IsPeterssonAdjointPair (u α β : ℂ) : Prop :=
  ‖u‖ = 1 ∧ α * β = u ∧ α + β = u * starRingEnd ℂ (α + β)

/-- Definitional characterization of `IsPeterssonAdjointPair`. -/
theorem isPeterssonAdjointPair_def (u α β : ℂ) : IsPeterssonAdjointPair u α β ↔
      ‖u‖ = 1 ∧ α * β = u ∧ α + β = u * starRingEnd ℂ (α + β) :=
  Iff.rfl

/-- Symmetry of `IsPeterssonAdjointPair` in `(α, β)`. -/
theorem IsPeterssonAdjointPair.symm {u α β : ℂ} (h : IsPeterssonAdjointPair u α β) :
    IsPeterssonAdjointPair u β α := by
  rcases h with ⟨hu, hprod, hsum⟩
  refine ⟨hu, ?_, ?_⟩
  · rw [mul_comm, hprod]
  · calc
      β + α = α + β := add_comm β α
      _ = u * starRingEnd ℂ (α + β) := hsum
      _ = u * starRingEnd ℂ (β + α) := by rw [add_comm α β]

/-- Stability of `IsPeterssonAdjointPair` under simultaneous complex conjugation of `(u, α, β)`. -/
theorem IsPeterssonAdjointPair.conj {u α β : ℂ} (h : IsPeterssonAdjointPair u α β) :
    IsPeterssonAdjointPair (starRingEnd ℂ u) (starRingEnd ℂ α) (starRingEnd ℂ β) := by
  rcases h with ⟨hu, hprod, hsum⟩
  refine ⟨by rw [Complex.norm_conj, hu], ?_, ?_⟩
  · rw [← map_mul, hprod]
  · have hu_conj : u * starRingEnd ℂ u = 1 := mul_conj_eq_one_of_norm_eq_one hu
    calc
      starRingEnd ℂ α + starRingEnd ℂ β
        = starRingEnd ℂ (α + β) := (map_add (starRingEnd ℂ) α β).symm
      _ = (starRingEnd ℂ u * u) * starRingEnd ℂ (α + β) := by
            rw [mul_comm (starRingEnd ℂ u) u, hu_conj, one_mul]
      _ = starRingEnd ℂ u * (u * starRingEnd ℂ (α + β)) := by ring
      _ = starRingEnd ℂ u * (α + β) := by rw [← hsum]
      _ = starRingEnd ℂ u * starRingEnd ℂ (starRingEnd ℂ α + starRingEnd ℂ β) := by
            simp only [map_add, Complex.conj_conj]

/-- General unit-character tempered producer: for any `ω : ℂ` with `‖ω‖ = 1` and any real angle `θ
: ℝ`, `(ω ^ 2, ω * exp (θ * I), ω * exp (-θ * I))` is a Petersson-adjoint Satake pair. -/
theorem isPeterssonAdjointPair_unit_tempered {ω : ℂ} (hω : ‖ω‖ = 1) (θ : ℝ) :
    IsPeterssonAdjointPair (ω ^ 2)
      (ω * Complex.exp (θ * Complex.I)) (ω * Complex.exp ((-θ : ℝ) * Complex.I)) := by
  have hω_conj : ω * starRingEnd ℂ ω = 1 := mul_conj_eq_one_of_norm_eq_one hω
  have hexp_mul : Complex.exp (θ * Complex.I) * Complex.exp ((-θ : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hzero : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero]
  have hexp_conj_pos :
      starRingEnd ℂ (Complex.exp (θ * Complex.I)) = Complex.exp ((-θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hexp_conj_neg :
      starRingEnd ℂ (Complex.exp ((-θ : ℝ) * Complex.I)) = Complex.exp (θ * Complex.I) := by
    rw [← hexp_conj_pos, Complex.conj_conj]
  refine ⟨by rw [norm_pow, hω, one_pow], ?_, ?_⟩
  · calc
      (ω * Complex.exp (θ * Complex.I)) * (ω * Complex.exp ((-θ : ℝ) * Complex.I))
        = ω ^ 2 * (Complex.exp (θ * Complex.I) * Complex.exp ((-θ : ℝ) * Complex.I)) := by ring
      _ = ω ^ 2 := by rw [hexp_mul, mul_one]
  · simp only [map_add, map_mul, hexp_conj_pos, hexp_conj_neg]
    calc
      ω * Complex.exp (θ * Complex.I) + ω * Complex.exp ((-θ : ℝ) * Complex.I)
        = ω * (ω * starRingEnd ℂ ω) *
            (Complex.exp ((-θ : ℝ) * Complex.I) + Complex.exp (θ * Complex.I)) := by
            rw [hω_conj, mul_one]
            ring
      _ = ω ^ 2 * (starRingEnd ℂ ω * Complex.exp ((-θ : ℝ) * Complex.I) +
            starRingEnd ℂ ω * Complex.exp (θ * Complex.I)) := by ring

/-- Concrete Producer 1 (Tempered Trivial Character): for every `θ : ℝ`, `(1, exp (θ * I), exp (-θ
* I))` is a Petersson-adjoint Satake pair. -/
theorem isPeterssonAdjointPair_exp_neg (θ : ℝ) : IsPeterssonAdjointPair 1
      (Complex.exp (θ * Complex.I)) (Complex.exp ((-θ : ℝ) * Complex.I)) := by
  simpa only [one_pow, one_mul] using isPeterssonAdjointPair_unit_tempered norm_one θ

/-- Concrete Producer 2 (Twisted Character `u = -1`): for every `θ : ℝ`, `(-1, I * exp (θ * I), I
* exp (-θ * I))` is a Petersson-adjoint Satake pair. -/
theorem isPeterssonAdjointPair_I_mul_exp (θ : ℝ) : IsPeterssonAdjointPair (-1)
      (Complex.I * Complex.exp (θ * Complex.I))
      (Complex.I * Complex.exp ((-θ : ℝ) * Complex.I)) := by
  simpa only [Complex.I_sq] using isPeterssonAdjointPair_unit_tempered Complex.norm_I θ

/-- General non-tempered complementary-series producer: for any `ω : ℂ` with `‖ω‖ = 1` and any
nonzero real parameter `r : ℝ` (`r ≠ 0`), `(ω ^ 2, ω * r, ω * r⁻¹)` is a Petersson-adjoint
Satake pair. -/
theorem isPeterssonAdjointPair_unit_complementary {ω : ℂ} (hω : ‖ω‖ = 1) {r : ℝ} (hr : r ≠ 0) :
    IsPeterssonAdjointPair (ω ^ 2) (ω * (r : ℂ)) (ω * ((r⁻¹ : ℝ) : ℂ)) := by
  have hω_conj : ω * starRingEnd ℂ ω = 1 := mul_conj_eq_one_of_norm_eq_one hω
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  refine ⟨by rw [norm_pow, hω, one_pow], ?_, ?_⟩
  · push_cast
    calc
      (ω * (r : ℂ)) * (ω * (r : ℂ)⁻¹) = ω ^ 2 * ((r : ℂ) * (r : ℂ)⁻¹) := by ring
      _ = ω ^ 2 := by rw [mul_inv_cancel₀ hrc, mul_one]
  · simp only [map_add, map_mul, Complex.conj_ofReal]
    calc
      ω * (r : ℂ) + ω * ((r⁻¹ : ℝ) : ℂ)
        = ω * (ω * starRingEnd ℂ ω) * ((r : ℂ) + ((r⁻¹ : ℝ) : ℂ)) := by
            rw [hω_conj, mul_one]
            ring
      _ = ω ^ 2 * (starRingEnd ℂ ω * (r : ℂ) + starRingEnd ℂ ω * ((r⁻¹ : ℝ) : ℂ)) := by ring

/-- Concrete Producer 3 (Non-Tempered Complementary Pair `(2, 1/2)`): `(1, 2, 1/2)` is a
Petersson-adjoint Satake pair violating Ramanujan--Petersson temperedness (`‖(2 : ℂ)‖ = 2 ≠
1`). -/
theorem isPeterssonAdjointPair_two_inv : IsPeterssonAdjointPair 1 (2 : ℂ) (1 / 2 : ℂ) := by
  have h := isPeterssonAdjointPair_unit_complementary (ω := 1) norm_one (r := 2) two_ne_zero
  convert h using 1
  · norm_num
  · norm_num
  · norm_num

/-- Explicit witness that the complementary Petersson-adjoint pair `(1, 2, 1/2)` is non-tempered. -/
theorem norm_two_ne_one_of_two_inv :
    IsPeterssonAdjointPair 1 (2 : ℂ) (1 / 2 : ℂ) ∧ ‖(2 : ℂ)‖ ≠ 1 := by
  refine ⟨isPeterssonAdjointPair_two_inv, ?_⟩
  norm_num

/-- **Spectral Dichotomy of Petersson-Adjoint Pairs**: every Petersson-adjoint pair `(u, α, β)`
lies either in the tempered Ramanujan locus (`‖α‖ = 1 ∧ ‖β‖ = 1`) or in the self-twist
complementary locus (`α = u * conj α ∧ β = u * conj β`). -/
theorem IsPeterssonAdjointPair.tempered_or_complementary {u α β : ℂ}
    (h : IsPeterssonAdjointPair u α β) :
    (‖α‖ = 1 ∧ ‖β‖ = 1) ∨ (α = u * starRingEnd ℂ α ∧ β = u * starRingEnd ℂ β) := by
  rcases h with ⟨hu, hprod, hsum⟩
  have hu_conj : u * starRingEnd ℂ u = 1 := mul_conj_eq_one_of_norm_eq_one hu
  have hsum_conj : starRingEnd ℂ α + starRingEnd ℂ β = starRingEnd ℂ u * (α + β) := by
    calc
      starRingEnd ℂ α + starRingEnd ℂ β
        = (starRingEnd ℂ u * u) * starRingEnd ℂ (α + β) := by
            rw [mul_comm (starRingEnd ℂ u) u, hu_conj, one_mul, map_add]
      _ = starRingEnd ℂ u * (u * starRingEnd ℂ (α + β)) := by ring
      _ = starRingEnd ℂ u * (α + β) := by rw [← hsum]
  have hprod_conj : starRingEnd ℂ α * starRingEnd ℂ β = starRingEnd ℂ u ^ 2 * (α * β) := by
    calc
      starRingEnd ℂ α * starRingEnd ℂ β
        = starRingEnd ℂ (α * β) := (map_mul (starRingEnd ℂ) α β).symm
      _ = starRingEnd ℂ u * 1 := by rw [hprod, mul_one]
      _ = starRingEnd ℂ u * (u * starRingEnd ℂ u) := by rw [hu_conj]
      _ = starRingEnd ℂ u ^ 2 * u := by ring
      _ = starRingEnd ℂ u ^ 2 * (α * β) := by rw [hprod]
  have hquad :
      (starRingEnd ℂ α - starRingEnd ℂ u * α) *
        (starRingEnd ℂ α - starRingEnd ℂ u * β) = 0 := by
    calc
      (starRingEnd ℂ α - starRingEnd ℂ u * α) * (starRingEnd ℂ α - starRingEnd ℂ u * β)
        = starRingEnd ℂ α ^ 2 - (starRingEnd ℂ u * (α + β)) * starRingEnd ℂ α +
            starRingEnd ℂ u ^ 2 * (α * β) := by ring
      _ = starRingEnd ℂ α ^ 2 - (starRingEnd ℂ α + starRingEnd ℂ β) * starRingEnd ℂ α +
            starRingEnd ℂ α * starRingEnd ℂ β := by rw [← hsum_conj, ← hprod_conj]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hquad with hcomp | htemp
  · right
    have hα_conj : starRingEnd ℂ α = starRingEnd ℂ u * α := sub_eq_zero.mp hcomp
    have hα : α = u * starRingEnd ℂ α := by
      calc
        α = (u * starRingEnd ℂ u) * α := by rw [hu_conj, one_mul]
        _ = u * (starRingEnd ℂ u * α) := by ring
        _ = u * starRingEnd ℂ α := by rw [← hα_conj]
    have hβ : β = u * starRingEnd ℂ β := by
      have hexpand : α + β = u * starRingEnd ℂ α + u * starRingEnd ℂ β := by
        simpa only [map_add, mul_add] using hsum
      calc
        β = (α + β) - α := by ring
        _ = (u * starRingEnd ℂ α + u * starRingEnd ℂ β) - u * starRingEnd ℂ α := by
              rw [hexpand, ← hα]
        _ = u * starRingEnd ℂ β := by ring
    exact ⟨hα, hβ⟩
  · left
    have hα_conj : starRingEnd ℂ α = starRingEnd ℂ u * β := sub_eq_zero.mp htemp
    have hα_sq_coe : ((‖α‖ ^ 2 : ℝ) : ℂ) = 1 := by
      calc
        ((‖α‖ ^ 2 : ℝ) : ℂ) = α * starRingEnd ℂ α := (mul_conj_eq_norm_sq_coe α).symm
        _ = α * (starRingEnd ℂ u * β) := by rw [hα_conj]
        _ = (α * β) * starRingEnd ℂ u := by ring
        _ = u * starRingEnd ℂ u := by rw [hprod]
        _ = 1 := hu_conj
    have hα_sq : ‖α‖ ^ 2 = 1 := Complex.ofReal_eq_one.mp hα_sq_coe
    have hα_norm : ‖α‖ = 1 := by
      nlinarith [norm_nonneg α]
    have hβ_norm : ‖β‖ = 1 := by
      have hmul_norm : ‖α‖ * ‖β‖ = 1 := by rw [← norm_mul, hprod, hu]
      rw [hα_norm, one_mul] at hmul_norm
      exact hmul_norm
    exact ⟨hα_norm, hβ_norm⟩

/-- **All-Power Petersson Self-Duality**: for every Petersson-adjoint pair `(u, α, β)` and every
`m : ℕ`, Newton's recurrence propagates self-duality `satakeTrace α β m = u ^ m * conj (S_m)`
without assuming temperedness. -/
theorem IsPeterssonAdjointPair.satakeTrace_eq_pow_mul_conj {u α β : ℂ}
    (h : IsPeterssonAdjointPair u α β) (m : ℕ) :
    satakeTrace α β m = u ^ m * starRingEnd ℂ (satakeTrace α β m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
      simp only [satakeTrace_zero, pow_zero, one_mul, map_ofNat]
  | one =>
      simp only [satakeTrace_one, pow_one]
      exact h.2.2
  | more k ih0 ih1 =>
      rcases h with ⟨hu, hprod, hsum⟩
      have hu_conj : u * starRingEnd ℂ u = 1 := mul_conj_eq_one_of_norm_eq_one hu
      have hconj_step :
          starRingEnd ℂ (satakeTrace α β (k + 2)) =
            starRingEnd ℂ (α + β) * starRingEnd ℂ (satakeTrace α β (k + 1)) -
              starRingEnd ℂ u * starRingEnd ℂ (satakeTrace α β k) := by
        rw [satakeTrace_add_two, hprod]
        simp only [map_sub, map_mul]
      calc
        satakeTrace α β (k + 2)
          = (α + β) * satakeTrace α β (k + 1) - α * β * satakeTrace α β k :=
              satakeTrace_add_two α β k
        _ = (u * starRingEnd ℂ (α + β)) * (u ^ (k + 1) * starRingEnd ℂ (satakeTrace α β (k + 1))) -
              u * (u ^ k * starRingEnd ℂ (satakeTrace α β k)) := by
              rw [← hsum, ← ih1, hprod, ← ih0]
        _ = (u * starRingEnd ℂ (α + β)) * (u ^ (k + 1) * starRingEnd ℂ (satakeTrace α β (k + 1))) -
              u * (u * starRingEnd ℂ u) * (u ^ k * starRingEnd ℂ (satakeTrace α β k)) := by
              rw [hu_conj, mul_one]
        _ = u ^ (k + 2) *
              (starRingEnd ℂ (α + β) * starRingEnd ℂ (satakeTrace α β (k + 1)) -
                starRingEnd ℂ u * starRingEnd ℂ (satakeTrace α β k)) := by
              simp only [pow_add, pow_one]
              ring
        _ = u ^ (k + 2) * starRingEnd ℂ (satakeTrace α β (k + 2)) := by
              rw [hconj_step]

/-- Closure of `IsPeterssonAdjointPair` under Adams symmetric-power base-change maps `(u, α, β) ↦
(u ^ k, α ^ k, β ^ k)` for every `k : ℕ`. -/
theorem IsPeterssonAdjointPair.pow {u α β : ℂ} (h : IsPeterssonAdjointPair u α β) (k : ℕ) :
    IsPeterssonAdjointPair (u ^ k) (α ^ k) (β ^ k) := by
  refine ⟨by rw [norm_pow, h.1, one_pow], ?_, ?_⟩
  · rw [← mul_pow, h.2.1]
  · exact h.satakeTrace_eq_pow_mul_conj k

/-- Necessity of the unit-modulus central-character hypothesis `‖u‖ = 1` in Newton's self-duality
induction: `(u, α, β) = (-4, 2, -2)` satisfies both `α * β = u` and `α + β = u * conj (α +
β)`, yet fails `satakeTrace α β 2 = u ^ 2 * conj (satakeTrace α β 2)`. -/
theorem nonunit_char_self_duality_fails_at_two :
    (2 : ℂ) * (-2 : ℂ) = (-4 : ℂ) ∧
      (2 : ℂ) + (-2 : ℂ) = (-4 : ℂ) * starRingEnd ℂ ((2 : ℂ) + (-2 : ℂ)) ∧
      satakeTrace (2 : ℂ) (-2 : ℂ) 2 ≠
        (-4 : ℂ) ^ 2 * starRingEnd ℂ (satakeTrace (2 : ℂ) (-2 : ℂ) 2) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [add_neg_cancel, map_zero, mul_zero]
  · simp only [satakeTrace, map_add, map_pow, map_neg, map_ofNat]
    norm_num

/-- Rankin's `2-4-1-2` real log-coefficient weight `2 + 4 * Re(c^m S_m(α, β)) + ‖S_m(α, β)‖ ^ 2 +
2 * Re(c^(2m) u^m)`. -/
noncomputable def rankinFactoredWeight (u α β c : ℂ) (m : ℕ) : ℝ :=
  2 + 4 * (c ^ m * satakeTrace α β m).re + ‖satakeTrace α β m‖ ^ 2 + 2 * (c ^ (2 * m) * u ^ m).re

/-- Definitional unfolding of `rankinFactoredWeight`. -/
theorem rankinFactoredWeight_def (u α β c : ℂ) (m : ℕ) : rankinFactoredWeight u α β c m =
      2 + 4 * (c ^ m * satakeTrace α β m).re + ‖satakeTrace α β m‖ ^ 2 +
        2 * (c ^ (2 * m) * u ^ m).re :=
  rfl

/-- **Rankin's 1939 Exact `2-4-1-2` Factored Identity (Without Temperedness)**: for ANY
Petersson-adjoint pair `(u, α, β)` (tempered or non-tempered), ANY `c : ℂ` with `‖c‖ = 1`, and
ANY `m : ℕ`, the factored Euler-trace square `‖(1 + (c * α)^m) * (1 + (c * β)^m)‖ ^ 2` expands
into `2 + 4 * Re(c^m S_m) + ‖S_m‖ ^ 2 + 2 * Re(c^(2m) u^m)`. -/
theorem IsPeterssonAdjointPair.norm_one_add_mul_sq {u α β c : ℂ}
    (h : IsPeterssonAdjointPair u α β) (hc : ‖c‖ = 1) (m : ℕ) :
    ‖(1 + (c * α) ^ m) * (1 + (c * β) ^ m)‖ ^ 2 =
      2 + 4 * (c ^ m * satakeTrace α β m).re + ‖satakeTrace α β m‖ ^ 2 +
        2 * (c ^ (2 * m) * u ^ m).re := by
  let B : ℂ := c ^ m * satakeTrace α β m
  let C : ℂ := c ^ (2 * m) * u ^ m
  have hc_conj : c * starRingEnd ℂ c = 1 := mul_conj_eq_one_of_norm_eq_one hc
  have hu_conj : u * starRingEnd ℂ u = 1 := mul_conj_eq_one_of_norm_eq_one h.1
  have hfactor : (1 + (c * α) ^ m) * (1 + (c * β) ^ m) = 1 + B + C := by
    dsimp only [B, C, satakeTrace]
    rw [← h.2.1]
    simp only [mul_pow, two_mul, pow_add]
    ring
  have hBB : B * starRingEnd ℂ B = ((‖satakeTrace α β m‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj_eq_norm_sq_coe]
    congr 1
    dsimp only [B]
    rw [norm_mul, norm_pow, hc, one_pow, one_mul]
  have hCC : C * starRingEnd ℂ C = 1 := by
    apply mul_conj_eq_one_of_norm_eq_one
    dsimp only [C]
    simp only [norm_mul, norm_pow, hc, h.1, one_pow, one_mul]
  have hBC : B * starRingEnd ℂ C = starRingEnd ℂ B := by
    dsimp only [B, C]
    calc
      c ^ m * satakeTrace α β m * starRingEnd ℂ (c ^ (2 * m) * u ^ m)
        = c ^ m * (u ^ m * starRingEnd ℂ (satakeTrace α β m)) *
            ((starRingEnd ℂ c ^ m * starRingEnd ℂ c ^ m) * starRingEnd ℂ u ^ m) := by
            rw [← h.satakeTrace_eq_pow_mul_conj m]
            simp only [map_mul, map_pow, two_mul, pow_add]
      _ = (c * starRingEnd ℂ c) ^ m * (u * starRingEnd ℂ u) ^ m *
            (starRingEnd ℂ c ^ m * starRingEnd ℂ (satakeTrace α β m)) := by ring
      _ = 1 ^ m * 1 ^ m *
            (starRingEnd ℂ c ^ m * starRingEnd ℂ (satakeTrace α β m)) := by
            rw [hc_conj, hu_conj]
      _ = starRingEnd ℂ (c ^ m * satakeTrace α β m) := by
            simp only [one_pow, one_mul, map_mul, map_pow]
  have hCB : starRingEnd ℂ B * C = B := by
    have hconj := congrArg (starRingEnd ℂ) hBC
    simpa only [map_mul, Complex.conj_conj, mul_comm] using hconj
  have hcomplex :
      ((‖(1 + (c * α) ^ m) * (1 + (c * β) ^ m)‖ ^ 2 : ℝ) : ℂ) =
        2 + 2 * (B + starRingEnd ℂ B) + ((‖satakeTrace α β m‖ ^ 2 : ℝ) : ℂ) +
          (C + starRingEnd ℂ C) := by
    rw [← mul_conj_eq_norm_sq_coe, hfactor]
    simp only [map_add, map_one]
    calc
      (1 + B + C) * (1 + starRingEnd ℂ B + starRingEnd ℂ C)
        = 1 + C * starRingEnd ℂ C + (B + starRingEnd ℂ B) + B * starRingEnd ℂ C +
            starRingEnd ℂ B * C + B * starRingEnd ℂ B + (C + starRingEnd ℂ C) := by ring
      _ = 1 + 1 + (B + starRingEnd ℂ B) + starRingEnd ℂ B + B +
            ((‖satakeTrace α β m‖ ^ 2 : ℝ) : ℂ) + (C + starRingEnd ℂ C) := by
            rw [hCC, hBC, hCB, hBB]
      _ = 2 + 2 * (B + starRingEnd ℂ B) + ((‖satakeTrace α β m‖ ^ 2 : ℝ) : ℂ) +
            (C + starRingEnd ℂ C) := by ring
  rw [add_conj_eq_two_mul_re_coe B, add_conj_eq_two_mul_re_coe C] at hcomplex
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero] at hre
  dsimp only [B, C] at hre
  linarith

/-- Formulation of `norm_one_add_mul_sq` directly via `rankinFactoredWeight`. -/
theorem IsPeterssonAdjointPair.rankinFactoredWeight_eq_norm_sq {u α β c : ℂ}
    (h : IsPeterssonAdjointPair u α β) (hc : ‖c‖ = 1) (m : ℕ) :
    rankinFactoredWeight u α β c m = ‖(1 + (c * α) ^ m) * (1 + (c * β) ^ m)‖ ^ 2 :=
  (h.norm_one_add_mul_sq hc m).symm

/-- Unconditional nonnegativity of Rankin's `2-4-1-2` expression for every Petersson-adjoint pair
`(u, α, β)` and every unit-modulus twist `c : ℂ` (`‖c‖ = 1`), without Deligne's bound. -/
theorem IsPeterssonAdjointPair.rankinFactoredWeight_nonneg {u α β c : ℂ}
    (h : IsPeterssonAdjointPair u α β) (hc : ‖c‖ = 1) (m : ℕ) :
    0 ≤ 2 + 4 * (c ^ m * satakeTrace α β m).re + ‖satakeTrace α β m‖ ^ 2 +
      2 * (c ^ (2 * m) * u ^ m).re := by
  rw [← h.norm_one_add_mul_sq hc m]
  exact sq_nonneg ‖(1 + (c * α) ^ m) * (1 + (c * β) ^ m)‖

/-- Concrete non-tempered evaluation of Rankin's `2-4-1-2` weight at `(u, α, β) = (1, 2, 1/2)`, `c
= -1`, `m = 1`: even though `satakeTrace 2 (1/2) 1 = 5/2 > 2` exceeds the Ramanujan bound `2`,
the `2-4-1-2` weight equals `1 / 4 > 0`. -/
theorem rankin_2412_nontempered_two_inv_eval :
    satakeTrace (2 : ℂ) (1 / 2 : ℂ) 1 = (5 / 2 : ℂ) ∧
      rankinFactoredWeight 1 (2 : ℂ) (1 / 2 : ℂ) (-1 : ℂ) 1 = 1 / 4 := by
  constructor
  · simp only [satakeTrace_one]
    norm_num
  · have hc : ‖(-1 : ℂ)‖ = 1 := by simp only [norm_neg, norm_one]
    rw [isPeterssonAdjointPair_two_inv.rankinFactoredWeight_eq_norm_sq hc 1]
    rw [complex_norm_sq_eq_re_sq_add_im_sq]
    norm_num

/-- Pole-zero surplus of Rankin's `2-4-1-2` product `ζ(s)^2 L(s+it,f)^2 L(s-it,f̄)^2 L(s,f×f̄)
L(s+2it,χ) L(s-2it,χ̄)`: for any edge zero multiplicity `1 ≤ r`, the zero order `4 * r`
strictly exceeds the pole order `2 + 1 = 3`. -/
theorem rankin_2412_pole_lt_zero_order {r : ℕ} (hr : 1 ≤ r) :
    2 + 1 < 4 * r := by
  omega

/-!
### 4. Iwaniec's `1-2-2-2-1-1` Identity and Open Unit Disk Euler-Logarithm Positivity
-/

/-- Iwaniec's six-factor `1-2-2-2-1-1` real weight `1 + 4 * z.re + 2 * ‖z‖ ^ 2 + 2 * (z ^ 2).re`
(Iwaniec 1997, *Topics in Classical Automorphic Forms*, §5.4), governing the six-factor
product `ζ(s) L(s + it, f)^2 L(s - it, f̄)^2 L(s, f × f̄)^2 L(s + 2it, f × f) L(s - 2it, f̄ ×
f̄)`. -/
noncomputable def iwaniecSixWeight (z : ℂ) : ℝ := 1 + 4 * z.re + 2 * ‖z‖ ^ 2 + 2 * (z ^ 2).re

/-- Definitional unfolding of `iwaniecSixWeight`. -/
theorem iwaniecSixWeight_def (z : ℂ) :
    iwaniecSixWeight z = 1 + 4 * z.re + 2 * ‖z‖ ^ 2 + 2 * (z ^ 2).re :=
  rfl

/-- At `z = 0`, `iwaniecSixWeight` evaluates to `1`. -/
@[simp] theorem iwaniecSixWeight_zero : iwaniecSixWeight 0 = 1 := by
  simp only [iwaniecSixWeight, Complex.zero_re, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  norm_num

/-- Conjugation symmetry of `iwaniecSixWeight`. -/
theorem iwaniecSixWeight_conj (z : ℂ) :
    iwaniecSixWeight (starRingEnd ℂ z) = iwaniecSixWeight z := by
  simp only [iwaniecSixWeight, Complex.conj_re, Complex.norm_conj, ← map_pow]

/-- Exact cancellation of the imaginary component `z.im ^ 2` between `2 * ‖z‖ ^ 2` and `2 * (z ^
2).re` for every `z : ℂ`. -/
theorem two_mul_norm_sq_add_two_mul_sq_re (z : ℂ) :
    2 * ‖z‖ ^ 2 + 2 * (z ^ 2).re = 4 * z.re ^ 2 := by
  rw [complex_norm_sq_eq_re_sq_add_im_sq, sq z, Complex.mul_re]
  ring

/-- **Iwaniec's Universal Square Identity**: `iwaniecSixWeight z = (1 + 2 * z.re) ^ 2` for every
complex number `z : ℂ`, with zero hypotheses on `z`. -/
theorem iwaniecSixWeight_eq_sq (z : ℂ) : iwaniecSixWeight z = (1 + 2 * z.re) ^ 2 := by
  calc
    iwaniecSixWeight z
      = 1 + 4 * z.re + (2 * ‖z‖ ^ 2 + 2 * (z ^ 2).re) := by
          simp only [iwaniecSixWeight]
          ring
    _ = 1 + 4 * z.re + 4 * z.re ^ 2 := by rw [two_mul_norm_sq_add_two_mul_sq_re]
    _ = (1 + 2 * z.re) ^ 2 := by ring

/-- Global nonnegativity `0 ≤ iwaniecSixWeight z` across all `z : ℂ`. -/
theorem iwaniecSixWeight_nonneg (z : ℂ) : 0 ≤ iwaniecSixWeight z := by
  rw [iwaniecSixWeight_eq_sq]
  exact sq_nonneg (1 + 2 * z.re)

/-- Vanishing locus of `iwaniecSixWeight`: `iwaniecSixWeight z = 0` iff `z.re = -1 / 2`. -/
theorem iwaniecSixWeight_eq_zero_iff (z : ℂ) : iwaniecSixWeight z = 0 ↔ z.re = -1 / 2 := by
  rw [iwaniecSixWeight_eq_sq, sq_eq_zero_iff]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Complex `1-2-2-2-1-1` six-term expansion `1 + 2z + 2z̄ + 2zz̄ + z^2 + z̄^2 = iwaniecSixWeight
z` arising from `(1 + z + z̄)^2` in `ℂ`. -/
theorem one_add_two_z_conj_sq_eq_iwaniecSixWeight (z : ℂ) :
    (1 : ℂ) + 2 * z + 2 * starRingEnd ℂ z + 2 * (z * starRingEnd ℂ z) +
        z ^ 2 + starRingEnd ℂ z ^ 2 =
      ((iwaniecSixWeight z : ℝ) : ℂ) := by
  rw [iwaniecSixWeight_eq_sq]
  calc
    (1 : ℂ) + 2 * z + 2 * starRingEnd ℂ z + 2 * (z * starRingEnd ℂ z) +
        z ^ 2 + starRingEnd ℂ z ^ 2
      = (1 + (z + starRingEnd ℂ z)) ^ 2 := by ring
    _ = (1 + ((2 * z.re : ℝ) : ℂ)) ^ 2 := by rw [add_conj_eq_two_mul_re_coe]
    _ = (((1 + 2 * z.re) ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring

/-- Self-tensor decomposition of the squared `GL(2)` Satake trace `(α^m + β^m)^2` into
`satakeTrace (α^2) (β^2) m + 2 * (α * β)^m` (the sum of the `Sym^2` trace and `χ^2` trace). -/
theorem satakeTrace_sq_eq_selfTensor (α β : ℂ) (m : ℕ) :
    satakeTrace α β m ^ 2 = satakeTrace (α ^ 2) (β ^ 2) m + 2 * (α * β) ^ m := by
  simp only [satakeTrace_def]
  rw [← pow_mul α 2 m, ← pow_mul β 2 m, mul_comm 2 m, pow_mul α m 2, pow_mul β m 2, mul_pow]
  ring

/-- Pole-zero surplus of Iwaniec's `1-2-2-2-1-1` product: for any edge zero multiplicity `1 ≤ r`,
the zero weight `4 * r` strictly exceeds the pole weight `1 + 2 = 3` from `ζ(s) L(s, f ×
f̄)^2`. -/
theorem iwaniec_122211_pole_lt_zero_order {r : ℕ} (hr : 1 ≤ r) :
    1 + 2 < 4 * r := by
  omega

/-- Finite partial-sum nonnegativity of the Euler-logarithm series weighted by `iwaniecSixWeight`
for every sequence `w : ℕ → ℂ`, every `0 ≤ r`, and every cutoff `N : ℕ`. -/
theorem sum_range_iwaniecSixWeight_div_nonneg (w : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    0 ≤ ∑ m ∈ Finset.range N, r ^ (m + 1) * iwaniecSixWeight (w m) / ((m : ℝ) + 1) := by
  refine Finset.sum_nonneg ?_
  intro m _
  exact div_nonneg
    (mul_nonneg (pow_nonneg hr (m + 1)) (iwaniecSixWeight_nonneg (w m)))
    (by positivity)

/-- Real-part Euler-logarithm Taylor series on the open complex unit disk `‖w‖ < 1`: `∑_{m ≥ 0}
Re(w^(m+1)) / (m + 1) = -Re(log(1 - w))`. -/
theorem hasSum_re_pow_div_neg_log {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun m : ℕ => (w ^ (m + 1)).re / ((m : ℝ) + 1)) (-(Complex.log (1 - w)).re) := by
  have hcomplex := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' hw)
  have hlim : Complex.reCLM (-Complex.log (1 - w)) = -(Complex.log (1 - w)).re := by
    simp only [map_neg, Complex.reCLM_apply]
  rw [hlim] at hcomplex
  refine hcomplex.congr_fun ?_
  intro m
  change (w ^ (m + 1)).re / ((m : ℝ) + 1) = (w ^ (m + 1) / ((m : ℂ) + 1)).re
  have hcast : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.div_ofReal_re]

private lemma nonneg_of_hasSum {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) (h0 : ∀ m : ℕ, 0 ≤ f m) :
    0 ≤ a :=
  hasSum_le h0 hasSum_zero hf

private lemma norm_ofReal_mul_lt_one {r : ℝ} (hr0 : 0 ≤ r) {w : ℂ} (hw : r * ‖w‖ < 1) :
    ‖(r : ℂ) * w‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
  exact hw

private lemma ofReal_mul_pow_re (r : ℝ) (w : ℂ) (k : ℕ) :
    (((r : ℂ) * w) ^ k).re = r ^ k * (w ^ k).re := by
  rw [mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma hasSum_re_pow_div_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m : ℕ => r ^ (m + 1) / ((m : ℝ) + 1)) (-(Complex.log (1 - (r : ℂ))).re) := by
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  refine (hasSum_re_pow_div_neg_log hr_norm).congr_fun ?_
  intro m
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma hasSum_scaled_re_pow_div {r : ℝ} (hr0 : 0 ≤ r) {w : ℂ} (hw : r * ‖w‖ < 1) :
    HasSum (fun m : ℕ => r ^ (m + 1) * (w ^ (m + 1)).re / ((m : ℝ) + 1))
      (-(Complex.log (1 - (r : ℂ) * w)).re) := by
  refine (hasSum_re_pow_div_neg_log (norm_ofReal_mul_lt_one hr0 hw)).congr_fun ?_
  intro m
  rw [ofReal_mul_pow_re]

private lemma hasSum_rankinSelfTrace_disk {r : ℝ} (hr0 : 0 ≤ r) {α β : ℂ}
    (hα2 : r * ‖α‖ ^ 2 < 1) (hβ2 : r * ‖β‖ ^ 2 < 1) :
    HasSum (fun m : ℕ => r ^ (m + 1) * ‖satakeTrace α β (m + 1)‖ ^ 2 / ((m : ℝ) + 1))
      (-(Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ α))).re -
        (Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ β))).re -
        (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ α))).re -
        (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ β))).re) := by
  have hab : r * (‖α‖ * ‖β‖) < 1 := by
    have hamgm : 2 * (‖α‖ * ‖β‖) ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by nlinarith [sq_nonneg (‖α‖ - ‖β‖)]
    nlinarith
  have hs1 := hasSum_scaled_re_pow_div hr0 (w := α * starRingEnd ℂ α)
    (by simpa only [norm_mul, Complex.norm_conj, ← sq] using hα2)
  have hs2 := hasSum_scaled_re_pow_div hr0 (w := α * starRingEnd ℂ β)
    (by simpa only [norm_mul, Complex.norm_conj] using hab)
  have hs3 := hasSum_scaled_re_pow_div hr0 (w := β * starRingEnd ℂ α)
    (by simpa only [norm_mul, Complex.norm_conj, mul_comm ‖β‖ ‖α‖] using hab)
  have hs4 := hasSum_scaled_re_pow_div hr0 (w := β * starRingEnd ℂ β)
    (by simpa only [norm_mul, Complex.norm_conj, ← sq] using hβ2)
  have hsum := ((hs1.add hs2).add hs3).add hs4
  have hlim :
      -(Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ α))).re +
          -(Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ β))).re +
          -(Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ α))).re +
          -(Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ β))).re =
        -(Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ α))).re -
          (Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ β))).re -
          (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ α))).re -
          (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ β))).re := by ring
  rw [hlim] at hsum
  refine hsum.congr_fun ?_
  intro m
  rw [← rankinSelfTrace_re, rankinSelfTrace_def]
  simp only [mul_pow, Complex.add_re]
  ring

/-- Convergent Euler-logarithm `HasSum` identity for `iwaniecSixWeight (z ^ (m + 1))` across the
open unit interval `0 ≤ r < 1` and closed unit disk `‖z‖ ≤ 1`. -/
theorem hasSum_iwaniecSixWeight_scalar_unitDisk {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun m : ℕ => r ^ (m + 1) * iwaniecSixWeight (z ^ (m + 1)) / ((m : ℝ) + 1))
      (-(Complex.log (1 - (r : ℂ))).re - 4 * (Complex.log (1 - (r : ℂ) * z)).re -
        2 * (Complex.log (1 - ((r * ‖z‖ ^ 2 : ℝ) : ℂ))).re -
        2 * (Complex.log (1 - (r : ℂ) * z ^ 2)).re) := by
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hrz2 : r * ‖z‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖z‖]
  have hs1 := hasSum_re_pow_div_one hr0 hr1
  have hs2 := (hasSum_scaled_re_pow_div hr0 (w := z) (by nlinarith [norm_nonneg z])).mul_left 4
  have hs3_raw := (hasSum_scaled_re_pow_div hr0 (w := ((‖z‖ ^ 2 : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖)]
    exact hrz2)).mul_left 2
  have hs3 :
      HasSum (fun m : ℕ => 2 * (r ^ (m + 1) * ((((‖z‖ ^ 2 : ℝ) : ℂ) ^ (m + 1)).re) / ((m : ℝ) + 1)))
        (2 * -(Complex.log (1 - ((r * ‖z‖ ^ 2 : ℝ) : ℂ))).re) := by
    have hcast : (r : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) = ((r * ‖z‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.ofReal_mul r (‖z‖ ^ 2)).symm
    simpa only [hcast] using hs3_raw
  have hs4 := (hasSum_scaled_re_pow_div hr0 (w := z ^ 2)
    (by simpa only [norm_pow] using hrz2)).mul_left 2
  have hsum := ((hs1.add hs2).add hs3).add hs4
  have hlim :
      -(Complex.log (1 - (r : ℂ))).re + 4 * -(Complex.log (1 - (r : ℂ) * z)).re +
          2 * -(Complex.log (1 - ((r * ‖z‖ ^ 2 : ℝ) : ℂ))).re +
          2 * -(Complex.log (1 - (r : ℂ) * z ^ 2)).re =
        -(Complex.log (1 - (r : ℂ))).re - 4 * (Complex.log (1 - (r : ℂ) * z)).re -
          2 * (Complex.log (1 - ((r * ‖z‖ ^ 2 : ℝ) : ℂ))).re -
          2 * (Complex.log (1 - (r : ℂ) * z ^ 2)).re := by ring
  rw [hlim] at hsum
  refine hsum.congr_fun ?_
  intro m
  have hnorm_m : ((((‖z‖ ^ 2 : ℝ) : ℂ) ^ (m + 1)).re) = ‖z ^ (m + 1)‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re, norm_pow, ← pow_mul, mul_comm 2 (m + 1), pow_mul]
  have hsq_m : ((z ^ 2) ^ (m + 1)).re = ((z ^ (m + 1)) ^ 2).re := by
    rw [← pow_mul, mul_comm 2 (m + 1), pow_mul]
  rw [hnorm_m, hsq_m, iwaniecSixWeight_def]
  ring

/-- **Scalar Open Unit Disk Euler-Logarithm Inequality**: for `0 ≤ r < 1` and `‖z‖ ≤ 1`, the
`1-2-2-2-1-1` negative real Euler-logarithm combination is nonnegative. -/
theorem iwaniec_eulerLog_scalar_unitDisk_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ -(Complex.log (1 - (r : ℂ))).re - 4 * (Complex.log (1 - (r : ℂ) * z)).re -
      2 * (Complex.log (1 - ((r * ‖z‖ ^ 2 : ℝ) : ℂ))).re -
      2 * (Complex.log (1 - (r : ℂ) * z ^ 2)).re := by
  refine nonneg_of_hasSum (hasSum_iwaniecSixWeight_scalar_unitDisk hr0 hr1 hz) ?_
  intro m
  exact div_nonneg
    (mul_nonneg (pow_nonneg hr0 (m + 1)) (iwaniecSixWeight_nonneg (z ^ (m + 1))))
    (by positivity)

/-- **Multiplicative Local Euler-Factor Bound on `0 ≤ r < 1`**: exponentiating the Euler-logarithm
inequality yields `(1 - r) * ‖1 - r * z‖ ^ 4 * (1 - r * ‖z‖ ^ 2) ^ 2 * ‖1 - r * z ^ 2‖ ^ 2 ≤
1`. -/
theorem norm_iwaniec_invEuler_scalar_unitDisk_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 - r) * ‖1 - (r : ℂ) * z‖ ^ 4 * (1 - r * ‖z‖ ^ 2) ^ 2 *
      ‖1 - (r : ℂ) * z ^ 2‖ ^ 2 ≤ 1 := by
  have hlog := iwaniec_eulerLog_scalar_unitDisk_nonneg hr0 hr1 hz
  have hexp_le : Real.exp
      ((Complex.log (1 - (r : ℂ))).re + 4 * (Complex.log (1 - (r : ℂ) * z)).re +
        2 * (Complex.log (1 - ((r * ‖z‖ ^ 2 : ℝ) : ℂ))).re +
        2 * (Complex.log (1 - (r : ℂ) * z ^ 2)).re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hz2_lt : r * ‖z‖ ^ 2 < 1 := by
    have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    nlinarith [sq_nonneg ‖z‖]
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  have hrz_norm : ‖(r : ℂ) * z‖ < 1 := norm_ofReal_mul_lt_one hr0 (by nlinarith [norm_nonneg z])
  have hrz_abs_norm : ‖((r * ‖z‖ ^ 2 : ℝ) : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr0 (sq_nonneg ‖z‖))]
      using hz2_lt
  have hrz2_norm : ‖(r : ℂ) * z ^ 2‖ < 1 :=
    norm_ofReal_mul_lt_one hr0 (by simpa only [norm_pow] using hz2_lt)
  have he1 : Real.exp ((Complex.log (1 - (r : ℂ))).re) = 1 - r := by
    rw [exp_re_log_one_sub_of_norm_lt_one hr_norm]
    have hcast : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have he2 : Real.exp (4 * (Complex.log (1 - (r : ℂ) * z)).re) = ‖1 - (r : ℂ) * z‖ ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      exp_re_log_one_sub_of_norm_lt_one hrz_norm]
  have he3 :
      Real.exp (2 * (Complex.log (1 - ((r * ‖z‖ ^ 2 : ℝ) : ℂ))).re) =
        (1 - r * ‖z‖ ^ 2) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      exp_re_log_one_sub_of_norm_lt_one hrz_abs_norm]
    have hcast : (1 : ℂ) - ((r * ‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - r * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have he4 : Real.exp (2 * (Complex.log (1 - (r : ℂ) * z ^ 2)).re) =
      ‖1 - (r : ℂ) * z ^ 2‖ ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      exp_re_log_one_sub_of_norm_lt_one hrz2_norm]
  rw [Real.exp_add, Real.exp_add, Real.exp_add, he1, he2, he3, he4] at hexp_le
  exact hexp_le

/-- The `GL(2)` Iwaniec `1-2-2-2-1-1` negative real Euler-logarithm combination attached to
parameters `(r, c, α, β)`. -/
noncomputable def iwaniecEulerLog (r : ℝ) (c α β : ℂ) : ℝ :=
  -(Complex.log (1 - (r : ℂ))).re - 4 * (Complex.log (1 - (r : ℂ) * (c * α))).re -
    4 * (Complex.log (1 - (r : ℂ) * (c * β))).re -
    2 * (Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ α))).re -
    2 * (Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ β))).re -
    2 * (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ α))).re -
    2 * (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ β))).re -
    2 * (Complex.log (1 - (r : ℂ) * (c ^ 2 * α ^ 2))).re -
    4 * (Complex.log (1 - (r : ℂ) * (c ^ 2 * (α * β)))).re -
    2 * (Complex.log (1 - (r : ℂ) * (c ^ 2 * β ^ 2))).re

/-- The `GL(2)` Rankin `2-4-1-2` negative real Euler-logarithm combination attached to parameters
`(r, u, c, α, β)`. -/
noncomputable def rankinEulerLog (r : ℝ) (u c α β : ℂ) : ℝ :=
  -2 * (Complex.log (1 - (r : ℂ))).re - 4 * (Complex.log (1 - (r : ℂ) * (c * α))).re -
    4 * (Complex.log (1 - (r : ℂ) * (c * β))).re -
    (Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ α))).re -
    (Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ β))).re -
    (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ α))).re -
    (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ β))).re -
    2 * (Complex.log (1 - (r : ℂ) * (c ^ 2 * u))).re

/-- **Full `GL(2)` Euler-Logarithm `HasSum` Identity for Iwaniec's `1-2-2-2-1-1` Weight** on the
rescaled open convergence disk (`0 ≤ r`, `r < 1`, `r * ‖α‖ < 1`, `r * ‖β‖ < 1`, `r * ‖α‖ ^ 2 <
1`, `r * ‖β‖ ^ 2 < 1`), encompassing both tempered and non-tempered Satake pairs `(α, β) ∈ ℂ ×
ℂ`. -/
theorem hasSum_iwaniecSixWeight_satake_disk {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {α β c : ℂ} (hc : ‖c‖ = 1)
    (hα1 : r * ‖α‖ < 1) (hβ1 : r * ‖β‖ < 1) (hα2 : r * ‖α‖ ^ 2 < 1) (hβ2 : r * ‖β‖ ^ 2 < 1) :
    HasSum
      (fun m : ℕ =>
        r ^ (m + 1) * iwaniecSixWeight (c ^ (m + 1) * satakeTrace α β (m + 1)) / ((m : ℝ) + 1))
      (iwaniecEulerLog r c α β) := by
  have hab : r * (‖α‖ * ‖β‖) < 1 := by
    have hamgm : 2 * (‖α‖ * ‖β‖) ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by nlinarith [sq_nonneg (‖α‖ - ‖β‖)]
    nlinarith
  have hs0 := hasSum_re_pow_div_one hr0 hr1
  have hs1 := (hasSum_scaled_re_pow_div hr0 (w := c * α)
    (by simpa only [norm_mul, hc, one_mul] using hα1)).mul_left 4
  have hs2 := (hasSum_scaled_re_pow_div hr0 (w := c * β)
    (by simpa only [norm_mul, hc, one_mul] using hβ1)).mul_left 4
  have hs_rs := (hasSum_rankinSelfTrace_disk hr0 hα2 hβ2).mul_left 2
  have hs7 := (hasSum_scaled_re_pow_div hr0 (w := c ^ 2 * α ^ 2)
    (by simpa only [norm_mul, norm_pow, hc, one_pow, one_mul] using hα2)).mul_left 2
  have hs8 := (hasSum_scaled_re_pow_div hr0 (w := c ^ 2 * (α * β))
    (by simpa only [norm_mul, norm_pow, hc, one_pow, one_mul] using hab)).mul_left 4
  have hs9 := (hasSum_scaled_re_pow_div hr0 (w := c ^ 2 * β ^ 2)
    (by simpa only [norm_mul, norm_pow, hc, one_pow, one_mul] using hβ2)).mul_left 2
  have hsum := (((((hs0.add hs1).add hs2).add hs_rs).add hs7).add hs8).add hs9
  have hlim :
      -(Complex.log (1 - (r : ℂ))).re + 4 * -(Complex.log (1 - (r : ℂ) * (c * α))).re +
          4 * -(Complex.log (1 - (r : ℂ) * (c * β))).re +
          2 * (-(Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ α))).re -
            (Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ β))).re -
            (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ α))).re -
            (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ β))).re) +
          2 * -(Complex.log (1 - (r : ℂ) * (c ^ 2 * α ^ 2))).re +
          4 * -(Complex.log (1 - (r : ℂ) * (c ^ 2 * (α * β)))).re +
          2 * -(Complex.log (1 - (r : ℂ) * (c ^ 2 * β ^ 2))).re =
        iwaniecEulerLog r c α β := by
    simp only [iwaniecEulerLog]
    ring
  rw [hlim] at hsum
  refine hsum.congr_fun ?_
  intro m
  have hc_m : ‖c ^ (m + 1) * satakeTrace α β (m + 1)‖ ^ 2 = ‖satakeTrace α β (m + 1)‖ ^ 2 := by
    rw [norm_mul, norm_pow, hc, one_pow, one_mul]
  have hsq_eq :
      (c ^ (m + 1) * satakeTrace α β (m + 1)) ^ 2 =
        (c ^ 2 * α ^ 2) ^ (m + 1) + 2 * (c ^ 2 * (α * β)) ^ (m + 1) +
          (c ^ 2 * β ^ 2) ^ (m + 1) := by
    rw [mul_pow, satakeTrace_sq_eq_selfTensor, satakeTrace_def]
    simp only [mul_pow]
    rw [← pow_mul c 2 (m + 1), mul_comm 2 (m + 1), pow_mul c (m + 1) 2]
    ring
  have hlin_eq :
      c ^ (m + 1) * satakeTrace α β (m + 1) = (c * α) ^ (m + 1) + (c * β) ^ (m + 1) := by
    simp only [satakeTrace_def, mul_pow]
    ring
  rw [iwaniecSixWeight_def, hc_m, hsq_eq, hlin_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  ring

/-- Nonnegativity of the `GL(2)` Iwaniec `1-2-2-2-1-1` Euler-logarithm sum across the open
convergence disk for arbitrary (tempered or non-tempered) Satake parameters `(α, β) ∈ ℂ × ℂ`. -/
theorem iwaniec_satake_eulerLog_nonneg_of_disk {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {α β c : ℂ} (hc : ‖c‖ = 1)
    (hα1 : r * ‖α‖ < 1) (hβ1 : r * ‖β‖ < 1) (hα2 : r * ‖α‖ ^ 2 < 1) (hβ2 : r * ‖β‖ ^ 2 < 1) :
    0 ≤ iwaniecEulerLog r c α β := by
  refine nonneg_of_hasSum (hasSum_iwaniecSixWeight_satake_disk hr0 hr1 hc hα1 hβ1 hα2 hβ2) ?_
  intro m
  exact div_nonneg
    (mul_nonneg (pow_nonneg hr0 (m + 1))
      (iwaniecSixWeight_nonneg (c ^ (m + 1) * satakeTrace α β (m + 1))))
    (by positivity)

/-- Specialization of `iwaniec_satake_eulerLog_nonneg_of_disk` to the full open unit disk `0 ≤ r <
1` whenever `‖α‖ ≤ 1` and `‖β‖ ≤ 1`. -/
theorem iwaniec_satake_eulerLog_unitDisk_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {α β c : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hc : ‖c‖ = 1) :
    0 ≤ iwaniecEulerLog r c α β := by
  have hα2_le : ‖α‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg α]
  have hβ2_le : ‖β‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg β]
  exact iwaniec_satake_eulerLog_nonneg_of_disk hr0 hr1 hc
    (by nlinarith [norm_nonneg α]) (by nlinarith [norm_nonneg β])
    (by nlinarith [sq_nonneg ‖α‖]) (by nlinarith [sq_nonneg ‖β‖])

/-- **Convergent `GL(2)` Euler-Logarithm `HasSum` Identity for Rankin's `2-4-1-2` Weight** across
the open convergence disk for any Petersson-adjoint pair `(u, α, β)` (tempered or
non-tempered). -/
theorem IsPeterssonAdjointPair.hasSum_rankinFactoredWeight_disk {u α β c : ℂ}
    (h : IsPeterssonAdjointPair u α β) (hc : ‖c‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hα1 : r * ‖α‖ < 1) (hβ1 : r * ‖β‖ < 1) (hα2 : r * ‖α‖ ^ 2 < 1) (hβ2 : r * ‖β‖ ^ 2 < 1) :
    HasSum
      (fun m : ℕ => r ^ (m + 1) * rankinFactoredWeight u α β c (m + 1) / ((m : ℝ) + 1))
      (rankinEulerLog r u c α β) := by
  have hs0 := (hasSum_re_pow_div_one hr0 hr1).mul_left 2
  have hs1 := (hasSum_scaled_re_pow_div hr0 (w := c * α)
    (by simpa only [norm_mul, hc, one_mul] using hα1)).mul_left 4
  have hs2 := (hasSum_scaled_re_pow_div hr0 (w := c * β)
    (by simpa only [norm_mul, hc, one_mul] using hβ1)).mul_left 4
  have hs_rs := hasSum_rankinSelfTrace_disk hr0 hα2 hβ2
  have hs7 := (hasSum_scaled_re_pow_div hr0 (w := c ^ 2 * u)
    (by simpa only [norm_mul, norm_pow, hc, h.1, one_pow, mul_one] using hr1)).mul_left 2
  have hsum := (((hs0.add hs1).add hs2).add hs_rs).add hs7
  have hlim :
      2 * -(Complex.log (1 - (r : ℂ))).re + 4 * -(Complex.log (1 - (r : ℂ) * (c * α))).re +
          4 * -(Complex.log (1 - (r : ℂ) * (c * β))).re +
          (-(Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ α))).re -
            (Complex.log (1 - (r : ℂ) * (α * starRingEnd ℂ β))).re -
            (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ α))).re -
            (Complex.log (1 - (r : ℂ) * (β * starRingEnd ℂ β))).re) +
          2 * -(Complex.log (1 - (r : ℂ) * (c ^ 2 * u))).re =
        rankinEulerLog r u c α β := by
    simp only [rankinEulerLog]
    ring
  rw [hlim] at hsum
  refine hsum.congr_fun ?_
  intro m
  have hlin_eq :
      c ^ (m + 1) * satakeTrace α β (m + 1) = (c * α) ^ (m + 1) + (c * β) ^ (m + 1) := by
    simp only [satakeTrace_def, mul_pow]
    ring
  have hc2u_eq : c ^ (2 * (m + 1)) * u ^ (m + 1) = (c ^ 2 * u) ^ (m + 1) := by
    rw [mul_pow, ← pow_mul]
  rw [rankinFactoredWeight_def, hlin_eq, hc2u_eq, Complex.add_re]
  ring

/-- Nonnegativity of Rankin's `2-4-1-2` Euler-logarithm combination across the open convergence
disk for any Petersson-adjoint pair `(u, α, β)` (tempered or non-tempered). -/
theorem IsPeterssonAdjointPair.rankin_eulerLog_nonneg_of_disk {u α β c : ℂ}
    (h : IsPeterssonAdjointPair u α β) (hc : ‖c‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hα1 : r * ‖α‖ < 1) (hβ1 : r * ‖β‖ < 1) (hα2 : r * ‖α‖ ^ 2 < 1) (hβ2 : r * ‖β‖ ^ 2 < 1) :
    0 ≤ rankinEulerLog r u c α β := by
  refine nonneg_of_hasSum (h.hasSum_rankinFactoredWeight_disk hc hr0 hr1 hα1 hβ1 hα2 hβ2) ?_
  intro m
  have hw : 0 ≤ rankinFactoredWeight u α β c (m + 1) := by
    rw [rankinFactoredWeight_def]
    exact h.rankinFactoredWeight_nonneg hc (m + 1)
  exact div_nonneg (mul_nonneg (pow_nonneg hr0 (m + 1)) hw) (by positivity)

end ModularSymbols.RankinEdge.Satake

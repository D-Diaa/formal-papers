module

public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import PaperLib.NumberTheory.ModularForms.SymmetricPower
public import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
public import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate

/-!
# Local Rankin–Selberg Factors, Ramanujan's Cauchy Identity, and Self-Convolution Positivity

This module develops the concrete multiset-symmetric local Rankin–Selberg theory, Ramanujan's
formal and complex-analytic Cauchy identities, and unconditional logarithmic and multiplicative
positivity for the self-convolution $L(s, f \times f_\rho)$ of any normalized holomorphic newform
`f : HeckeRing.GL2.Newform N k` (Rankin 1939, Selberg 1940, and Iwaniec 1997, §§13.1–13.3):

1. **Multiset-symmetric local Rankin–Selberg factors & power sums**: `rankinLocalPoly`,
   `rankinLocalInvSeries`, `rankinLocalPowerSum`, and `localSym1Coeff`, with symmetry in the two
   Satake multisets, degree-four pair formulas on `{α₁, β₁}` and `{α₂, β₂}`, power-sum
   multiplicativity, and self-conjugate nonnegativity.
2. **Ramanujan's formal & analytic Cauchy identities**: the exact `PowerSeries ℂ` identity
   `((1 - C α₁ * C α₂ * X) * (1 - C α₁ * C β₂ * X) * (1 - C β₁ * C α₂ * X) *
   (1 - C β₁ * C β₂ * X)) * PowerSeries.mk (fun r ↦ A r * B r) =
   1 - C (α₁ * β₁ * α₂ * β₂) * X ^ 2`, explicit prime-power expansion of `rankinLocalInvSeries`,
   and complex `tsum` evaluation whenever the four pairwise linear products have norm `< 1`.
3. **Unconditional newform self-convolution positivity (without Deligne bounds)**: conjugation of
   unitary Satake multisets, global definitions `rankinSelfLocalFactor`, `rankinSelfCoeff`, and
   `rankinSelfLogCoeff`, unconditional logarithmic nonnegativity `0 ≤ rankinSelfLogCoeff f n`,
   von Mangoldt derivative identity, Ramanujan's prime-power decomposition at good and bad primes,
   and global multiplicative nonnegativity `0 ≤ rankinSelfCoeff f n` with
   `‖f.symmPowerCoeff 1 n‖ ^ 2 ≤ (rankinSelfCoeff f n).re`.
4. **Concrete instantiation on Ramanujan's weight-12 discriminant**: bundling
   `discriminantNewform : HeckeRing.GL2.Newform 1 12` and computing exact rational values at
   `n = 1, 2, 3, 4, 6`, including strict Cauchy dominance and positive logarithmic weight at `4`.

## Main declarations

- `ModularSymbols.RankinEdge.Convolution.rankinLocalPoly`,
  `ModularSymbols.RankinEdge.Convolution.rankinLocalInvSeries`,
  `ModularSymbols.RankinEdge.Convolution.rankinLocalPowerSum`,
  `ModularSymbols.RankinEdge.Convolution.localSym1Coeff`,
  `ModularSymbols.RankinEdge.Convolution.rankinLocalPoly_pair`,
  `ModularSymbols.RankinEdge.Convolution.rankinLocalPowerSum_eq_mul_sum`,
  `ModularSymbols.RankinEdge.Convolution.rankinLocalPowerSum_self_conj_nonneg`.
- `ModularSymbols.RankinEdge.Convolution.ramanujan_cauchy_powerSeries`,
  `ModularSymbols.RankinEdge.Convolution.one_sub_X_sq_mul_rankinLocalInvSeries_pair`,
  `ModularSymbols.RankinEdge.Convolution.coeff_rankinLocalInvSeries_pair_eq_sum`,
  `ModularSymbols.RankinEdge.Convolution.ramanujan_cauchy_tsum_eval`.
- `ModularSymbols.RankinEdge.Convolution.unitarySatakeParameters_conj`,
  `ModularSymbols.RankinEdge.Convolution.rankinSelfLocalFactor`,
  `ModularSymbols.RankinEdge.Convolution.rankinSelfCoeff`,
  `ModularSymbols.RankinEdge.Convolution.rankinSelfLogCoeff`,
  `ModularSymbols.RankinEdge.Convolution.rankinSelfLogCoeff_nonneg`,
  `ModularSymbols.RankinEdge.Convolution.rankinSelfCoeff_nonneg`,
  `ModularSymbols.RankinEdge.Convolution.norm_symmPowerCoeff_sq_le_re_rankinSelfCoeff`.
- `ModularSymbols.RankinEdge.Convolution.discriminantNewform`,
  `ModularSymbols.RankinEdge.Convolution.rankinSelfCoeff_discriminantNewform_two`,
  `ModularSymbols.RankinEdge.Convolution.rankinSelfCoeff_discriminantNewform_four`,
  `ModularSymbols.RankinEdge.Convolution.re_rankinSelfLogCoeff_discriminantNewform_two_pos`.

## Blueprint anchors

- Subsection (`\label{subsec:ms-re-rankin-convolution}`):
  - `\label{def:ms-re-local-factors}`: `rankinLocalPoly`, `rankinLocalPoly_def`,
    `rankinLocalInvSeries`, `rankinLocalInvSeries_def`, `rankinLocalPowerSum`,
    `rankinLocalPowerSum_def`, `localSym1Coeff`, `localSym1Coeff_def`.
  - `\label{prop:ms-re-local-multiset-identities}`: `rankinLocalPoly_zero_left`,
    `rankinLocalPoly_zero_right`, `rankinLocalPoly_eval_zero`, `rankinLocalInvSeries_zero_left`,
    `rankinLocalInvSeries_zero_right`, `coeff_zero_rankinLocalInvSeries`,
    `rankinLocalPowerSum_zero_left`, `rankinLocalPowerSum_zero_right`,
    `rankinLocalPowerSum_zero_exp`, `rankinLocalPoly_comm`, `rankinLocalInvSeries_comm`,
    `rankinLocalPowerSum_comm`, `rankinLocalPoly_pair`, `rankinLocalInvSeries_pair`,
    `rankinLocalPowerSum_eq_mul_sum`, `rankinLocalPowerSum_pair`, `coeff_one_rankinLocalInvSeries`,
    `coeff_one_rankinLocalInvSeries_pair`, `localSym1Coeff_zero`, `localSym1Coeff_one`,
    `localSym1Coeff_add_two`, `localSym1Coeff_eq_coeff_symmPowerLocalInvSeries`,
    `rankinLocalPoly_map_conj`, `coeff_rankinLocalInvSeries_map_conj`,
    `rankinLocalPowerSum_self_conj`, `rankinLocalPowerSum_self_conj_nonneg`,
    `re_rankinLocalPowerSum_neg_of_opposite_pairs`.
  - `\label{thm:ms-re-ramanujan-cauchy-formal}`: `mul_rankinLocalInvSeries`,
    `ramanujan_cauchy_powerSeries`, `one_sub_X_sq_mul_rankinLocalInvSeries_pair`,
    `coeff_rankinLocalInvSeries_pair_eq_sum`, `coeff_two_rankinLocalInvSeries_ones`,
    `localSym1Coeff_sq_lt_coeff_two_rankinLocalInvSeries_ones`.
  - `\label{cor:ms-re-ramanujan-cauchy-eval}`: `rankinLocalPoly_pair_ne_zero`,
    `hasSum_coeff_rankinLocalInvSeries_pair`, `hasSum_ramanujan_cauchy_eval`,
    `ramanujan_cauchy_tsum_eval`, `ramanujan_cauchy_tsum_eval_of_norm_le_one`.
  - `\label{lem:ms-re-conj-satake}`: `dirichletLift_conj_apply`, `satakeParameters_conj`,
    `unitarySatakeParameters_conj`, `symmPowerCoeff_conj`.
  - `\label{def:ms-re-newform-self-coeffs}`: `rankinSelfLocalFactor`,
    `rankinSelfLocalFactor_def`, `rankinSelfCoeff`, `rankinSelfCoeff_def`, `rankinSelfLogCoeff`,
    `rankinSelfLogCoeff_def`.
  - `\label{thm:ms-re-unconditional-log-positivity}`: `rankinSelfLocalFactor_eval_zero`,
    `rankinSelfLocalFactor_conj`, `rankinSelfLogCoeff_zero`, `rankinSelfLogCoeff_one`,
    `rankinSelfLogCoeff_eq_zero_of_not_isPrimePow`, `rankinSelfLogCoeff_prime_pow`,
    `rankinSelfLogCoeff_of_eq_pair`, `rankinSelfLogCoeff_prime`,
    `rankinSelfLogCoeff_mul_log_eq_vonMangoldt`, `im_rankinSelfLogCoeff`,
    `re_rankinSelfLogCoeff_nonneg`, `rankinSelfLogCoeff_nonneg`, `rankinSelfLogCoeff_conj`.
  - `\label{thm:ms-re-unconditional-coeff-positivity}`: `rankinSelfCoeff_zero`,
    `rankinSelfCoeff_one`, `rankinSelfCoeff_mul`, `rankinSelfCoeff_prime_pow`,
    `rankinSelfCoeff_prime`, `one_sub_X_sq_mul_rankinLocalInvSeries_good_prime`,
    `rankinSelfCoeff_prime_pow_eq_sum`, `rankinSelfCoeff_prime_pow_of_coprime`,
    `rankinSelfCoeff_prime_pow_of_not_coprime`, `one_le_re_rankinSelfCoeff_prime_sq_of_coprime`,
    `im_rankinSelfCoeff`, `re_rankinSelfCoeff_nonneg`, `rankinSelfCoeff_nonneg`,
    `norm_symmPowerCoeff_sq_le_re_rankinSelfCoeff`,
    `ofReal_norm_symmPowerCoeff_sq_le_rankinSelfCoeff`, `rankinSelfCoeff_conj`.
  - `\label{def:ms-re-discriminant-newform}`: `discriminantNewform`, `discriminantNewform_def`.
  - `\label{prop:ms-re-discriminant-values}`: `discriminantNewform_χ`, `discriminantNewform_conj`,
    `qExpansion_coeff_discriminantNewform`, `symmPowerCoeff_one_discriminantNewform`,
    `rankinSelfCoeff_discriminantNewform_one`, `rankinSelfCoeff_discriminantNewform_two`,
    `re_rankinSelfCoeff_discriminantNewform_two_pos`, `rankinSelfCoeff_discriminantNewform_three`,
    `rankinSelfCoeff_discriminantNewform_four`,
    `norm_symmPowerCoeff_sq_lt_re_rankinSelfCoeff_discriminantNewform_four`,
    `rankinSelfCoeff_discriminantNewform_six`, `rankinSelfLogCoeff_discriminantNewform_two`,
    `re_rankinSelfLogCoeff_discriminantNewform_two_pos`,
    `symmPowerLogDerivCoeff_discriminantNewform_four`,
    `rankinSelfLogCoeff_discriminantNewform_four`, `rankinSelfLogCoeff_discriminantNewform_six`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Polynomial Topology UpperHalfPlane
open scoped ComplexOrder MatrixGroups

namespace ModularSymbols.RankinEdge.Convolution

/-! ### 1. Multiset-Symmetric Local Rankin–Selberg Factors and Power Sums -/

/-- Local Rankin–Selberg Euler polynomial `∏_{(α, β) ∈ s₁ ×ˢ s₂} (1 - α * β * x)`. -/
def rankinLocalPoly (s₁ s₂ : Multiset ℂ) (x : ℂ) : ℂ :=
  ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ 1 - pq.1 * pq.2 * x).prod

/-- Definitional expansion of `rankinLocalPoly`. -/
theorem rankinLocalPoly_def (s₁ s₂ : Multiset ℂ) (x : ℂ) :
    rankinLocalPoly s₁ s₂ x = ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ 1 - pq.1 * pq.2 * x).prod := rfl

/-- Local Rankin–Selberg formal inverse series `∏_{(α, β) ∈ s₁ ×ˢ s₂} ∑_{r ≥ 0} (α * β)^r X^r`. -/
def rankinLocalInvSeries (s₁ s₂ : Multiset ℂ) : PowerSeries ℂ :=
  ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ PowerSeries.mk fun r ↦ (pq.1 * pq.2) ^ r).prod

/-- Definitional expansion of `rankinLocalInvSeries`. -/
theorem rankinLocalInvSeries_def (s₁ s₂ : Multiset ℂ) :
    rankinLocalInvSeries s₁ s₂ =
      ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ PowerSeries.mk fun r ↦ (pq.1 * pq.2) ^ r).prod := rfl

/-- The `m`-th local Rankin–Selberg power sum `∑_{(α, β) ∈ s₁ ×ˢ s₂} (α * β) ^ m`. -/
def rankinLocalPowerSum (s₁ s₂ : Multiset ℂ) (m : ℕ) : ℂ :=
  ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ (pq.1 * pq.2) ^ m).sum

/-- Definitional expansion of `rankinLocalPowerSum`. -/
theorem rankinLocalPowerSum_def (s₁ s₂ : Multiset ℂ) (m : ℕ) :
    rankinLocalPowerSum s₁ s₂ m = ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ (pq.1 * pq.2) ^ m).sum := rfl

/-- Complete homogeneous symmetric polynomial `∑_{j = 0}^r α ^ j * β ^ (r - j)` (local `Sym¹`). -/
def localSym1Coeff (α β : ℂ) (r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j)

/-- Definitional expansion of `localSym1Coeff`. -/
theorem localSym1Coeff_def (α β : ℂ) (r : ℕ) :
    localSym1Coeff α β r = ∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j) := rfl

/-- When the first multiset is empty, `rankinLocalPoly` evaluates to `1`. -/
@[simp] theorem rankinLocalPoly_zero_left (s₂ : Multiset ℂ) (x : ℂ) :
    rankinLocalPoly 0 s₂ x = 1 := by simp [rankinLocalPoly_def]

/-- When the second multiset is empty, `rankinLocalPoly` evaluates to `1`. -/
@[simp] theorem rankinLocalPoly_zero_right (s₁ : Multiset ℂ) (x : ℂ) :
    rankinLocalPoly s₁ 0 x = 1 := by simp [rankinLocalPoly_def]

/-- At `x = 0`, `rankinLocalPoly s₁ s₂ 0` equals `1`. -/
@[simp] theorem rankinLocalPoly_eval_zero (s₁ s₂ : Multiset ℂ) :
    rankinLocalPoly s₁ s₂ 0 = 1 := by simp [rankinLocalPoly_def]

/-- When the first multiset is empty, `rankinLocalInvSeries` equals `1`. -/
@[simp] theorem rankinLocalInvSeries_zero_left (s₂ : Multiset ℂ) :
    rankinLocalInvSeries 0 s₂ = 1 := by simp [rankinLocalInvSeries_def]

/-- When the second multiset is empty, `rankinLocalInvSeries` equals `1`. -/
@[simp] theorem rankinLocalInvSeries_zero_right (s₁ : Multiset ℂ) :
    rankinLocalInvSeries s₁ 0 = 1 := by simp [rankinLocalInvSeries_def]

private lemma coeff_zero_prod_mk_pow (t : Multiset ℂ) :
    ((t.map fun z : ℂ ↦ PowerSeries.mk fun r ↦ z ^ r).prod).coeff 0 = 1 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons z t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih, PowerSeries.coeff_mk, pow_zero, one_mul]

/-- The constant coefficient of `rankinLocalInvSeries s₁ s₂` is `1`. -/
@[simp] theorem coeff_zero_rankinLocalInvSeries (s₁ s₂ : Multiset ℂ) :
    (rankinLocalInvSeries s₁ s₂).coeff 0 = 1 := by
  have hmap : ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ PowerSeries.mk fun r ↦ (pq.1 * pq.2) ^ r) =
      ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ pq.1 * pq.2).map
        fun z : ℂ ↦ PowerSeries.mk fun r ↦ z ^ r := by
    rw [Multiset.map_map]
    rfl
  rw [rankinLocalInvSeries_def, hmap, coeff_zero_prod_mk_pow]

/-- When the first multiset is empty, `rankinLocalPowerSum` vanishes. -/
@[simp] theorem rankinLocalPowerSum_zero_left (s₂ : Multiset ℂ) (m : ℕ) :
    rankinLocalPowerSum 0 s₂ m = 0 := by simp [rankinLocalPowerSum_def]

/-- When the second multiset is empty, `rankinLocalPowerSum` vanishes. -/
@[simp] theorem rankinLocalPowerSum_zero_right (s₁ : Multiset ℂ) (m : ℕ) :
    rankinLocalPowerSum s₁ 0 m = 0 := by simp [rankinLocalPowerSum_def]

/-- At `m = 0`, `rankinLocalPowerSum s₁ s₂ 0` equals `(s₁.card * s₂.card : ℂ)`. -/
theorem rankinLocalPowerSum_zero_exp (s₁ s₂ : Multiset ℂ) :
    rankinLocalPowerSum s₁ s₂ 0 = (s₁.card : ℂ) * (s₂.card : ℂ) := by simp [rankinLocalPowerSum_def]

/-- Symmetry of `rankinLocalPoly` in the two Satake multisets. -/
theorem rankinLocalPoly_comm (s₁ s₂ : Multiset ℂ) (x : ℂ) :
    rankinLocalPoly s₁ s₂ x = rankinLocalPoly s₂ s₁ x := by
  rw [rankinLocalPoly_def, rankinLocalPoly_def, ← Multiset.map_swap_product s₁ s₂, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun pq _ ↦ ?_
  dsimp [Function.comp_apply]
  ring

/-- Symmetry of `rankinLocalInvSeries` in the two Satake multisets. -/
theorem rankinLocalInvSeries_comm (s₁ s₂ : Multiset ℂ) :
    rankinLocalInvSeries s₁ s₂ = rankinLocalInvSeries s₂ s₁ := by
  rw [rankinLocalInvSeries_def, rankinLocalInvSeries_def, ← Multiset.map_swap_product s₁ s₂,
    Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun pq _ ↦ ?_
  ext r
  simp [Function.comp_apply, mul_comm]

/-- Symmetry of `rankinLocalPowerSum` in the two Satake multisets. -/
theorem rankinLocalPowerSum_comm (s₁ s₂ : Multiset ℂ) (m : ℕ) :
    rankinLocalPowerSum s₁ s₂ m = rankinLocalPowerSum s₂ s₁ m := by
  rw [rankinLocalPowerSum_def, rankinLocalPowerSum_def, ← Multiset.map_swap_product s₁ s₂,
    Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun pq _ ↦ ?_
  dsimp [Function.comp_apply]
  rw [mul_comm]

private lemma pair_product_pair (α₁ β₁ α₂ β₂ : ℂ) :
    ({α₁, β₁} : Multiset ℂ) ×ˢ ({α₂, β₂} : Multiset ℂ) =
      (β₁, α₂) ::ₘ (α₁, α₂) ::ₘ (α₁, β₂) ::ₘ {(β₁, β₂)} := by
  rw [Multiset.insert_eq_cons, Multiset.cons_product, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.product_cons, Multiset.product_singleton,
    Multiset.map_singleton]
  simp [Multiset.cons_add]

/-- Degree-four polynomial expansion of `rankinLocalPoly` on `{α₁, β₁}` and `{α₂, β₂}`. -/
theorem rankinLocalPoly_pair (α₁ β₁ α₂ β₂ x : ℂ) :
    rankinLocalPoly {α₁, β₁} {α₂, β₂} x =
      (1 - α₁ * α₂ * x) * (1 - α₁ * β₂ * x) * (1 - β₁ * α₂ * x) * (1 - β₁ * β₂ * x) := by
  rw [rankinLocalPoly_def, pair_product_pair]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  ring

/-- Four-factor expansion of `rankinLocalInvSeries` on `{α₁, β₁}` and `{α₂, β₂}`. -/
theorem rankinLocalInvSeries_pair (α₁ β₁ α₂ β₂ : ℂ) :
    rankinLocalInvSeries {α₁, β₁} {α₂, β₂} =
      (PowerSeries.mk fun r ↦ (α₁ * α₂) ^ r) * (PowerSeries.mk fun r ↦ (α₁ * β₂) ^ r) *
        (PowerSeries.mk fun r ↦ (β₁ * α₂) ^ r) * (PowerSeries.mk fun r ↦ (β₁ * β₂) ^ r) := by
  rw [rankinLocalInvSeries_def, pair_product_pair]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  ring

/-- `rankinLocalPowerSum s₁ s₂ m` factors as `(s₁.map (· ^ m)).sum * (s₂.map (· ^ m)).sum`. -/
theorem rankinLocalPowerSum_eq_mul_sum (s₁ s₂ : Multiset ℂ) (m : ℕ) :
    rankinLocalPowerSum s₁ s₂ m = (s₁.map (· ^ m)).sum * (s₂.map (· ^ m)).sum := by
  induction s₁ using Multiset.induction_on with
  | empty => simp [rankinLocalPowerSum_def]
  | cons a s₁ ih =>
    rw [rankinLocalPowerSum_def] at ih ⊢
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons,
      Multiset.sum_cons, add_mul, Multiset.map_map]
    congr 1
    have hmap : (s₂.map ((fun pq : ℂ × ℂ ↦ (pq.1 * pq.2) ^ m) ∘ Prod.mk a)) =
        (s₂.map (· ^ m)).map (a ^ m * ·) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun b _ ↦ ?_
      dsimp [Function.comp_apply]
      rw [mul_pow]
    rw [hmap, Multiset.sum_map_mul_left]
    simp

/-- Evaluation of `rankinLocalPowerSum` on two unordered pairs `{α₁, β₁}` and `{α₂, β₂}`. -/
theorem rankinLocalPowerSum_pair (α₁ β₁ α₂ β₂ : ℂ) (m : ℕ) :
    rankinLocalPowerSum {α₁, β₁} {α₂, β₂} m = (α₁ ^ m + β₁ ^ m) * (α₂ ^ m + β₂ ^ m) := by
  rw [rankinLocalPowerSum_eq_mul_sum]
  simp [Multiset.insert_eq_cons]

private lemma coeff_one_prod_mk_pow (t : Multiset ℂ) :
    ((t.map fun z : ℂ ↦ PowerSeries.mk fun r ↦ z ^ r).prod).coeff 1 = t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons z t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        (PowerSeries.mk fun r ↦ z ^ r).coeff i *
          ((t.map fun w : ℂ ↦ PowerSeries.mk fun r ↦ w ^ r).prod).coeff j),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_mk, pow_zero, pow_one, one_mul,
      ih, coeff_zero_prod_mk_pow, mul_one]
    ring

/-- The linear (`X ^ 1`) coefficient of `rankinLocalInvSeries s₁ s₂` equals `s₁.sum * s₂.sum`. -/
theorem coeff_one_rankinLocalInvSeries (s₁ s₂ : Multiset ℂ) :
    (rankinLocalInvSeries s₁ s₂).coeff 1 = s₁.sum * s₂.sum := by
  have hmap : ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ PowerSeries.mk fun r ↦ (pq.1 * pq.2) ^ r) =
      ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ pq.1 * pq.2).map
        fun z : ℂ ↦ PowerSeries.mk fun r ↦ z ^ r := by
    rw [Multiset.map_map]
    rfl
  have hsum : ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ pq.1 * pq.2).sum = s₁.sum * s₂.sum := by
    simpa [rankinLocalPowerSum_def] using rankinLocalPowerSum_eq_mul_sum s₁ s₂ 1
  rw [rankinLocalInvSeries_def, hmap, coeff_one_prod_mk_pow, hsum]

/-- Explicit formula for the `X ^ 1` coefficient of `rankinLocalInvSeries` on pairs. -/
theorem coeff_one_rankinLocalInvSeries_pair (α₁ β₁ α₂ β₂ : ℂ) :
    (rankinLocalInvSeries {α₁, β₁} {α₂, β₂}).coeff 1 = (α₁ + β₁) * (α₂ + β₂) := by
  rw [coeff_one_rankinLocalInvSeries]
  simp [Multiset.insert_eq_cons]

/-- At `r = 0`, `localSym1Coeff α β 0 = 1`. -/
@[simp] theorem localSym1Coeff_zero (α β : ℂ) : localSym1Coeff α β 0 = 1 := by
  simp [localSym1Coeff_def]

/-- At `r = 1`, `localSym1Coeff α β 1 = α + β`. -/
@[simp] theorem localSym1Coeff_one (α β : ℂ) : localSym1Coeff α β 1 = α + β := by
  rw [localSym1Coeff_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

/-- Three-term Hecke recurrence for `localSym1Coeff`. -/
theorem localSym1Coeff_add_two (α β : ℂ) (r : ℕ) :
    localSym1Coeff α β (r + 2) =
      (α + β) * localSym1Coeff α β (r + 1) - α * β * localSym1Coeff α β r := by
  simp only [localSym1Coeff_def]
  rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hsum1 : (∑ j ∈ Finset.range (r + 2), α * (α ^ j * β ^ (r + 1 - j))) =
      α ^ (r + 2) + ∑ j ∈ Finset.range (r + 1), α * β * (α ^ j * β ^ (r - j)) := by
    rw [Finset.sum_range_succ]
    have hsub : (∑ j ∈ Finset.range (r + 1), α * (α ^ j * β ^ (r + 1 - j))) =
        ∑ j ∈ Finset.range (r + 1), α * β * (α ^ j * β ^ (r - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show r + 1 - j = r - j + 1 by omega, pow_succ']
      ring
    rw [hsub, Nat.sub_self, pow_zero, mul_one, ← pow_succ', add_comm]
  have hsum2 : ∑ j ∈ Finset.range (r + 3), α ^ j * β ^ (r + 2 - j) =
      (∑ j ∈ Finset.range (r + 2), β * (α ^ j * β ^ (r + 1 - j))) + α ^ (r + 2) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    refine congrArg (· + α ^ (r + 2)) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj_le : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show r + 2 - j = r + 1 - j + 1 by omega, pow_succ']
    ring
  rw [show r + 2 + 1 = r + 3 from rfl, show r + 1 + 1 = r + 2 from rfl, hsum2, hsum1]
  ring

/-- `localSym1Coeff α β r` equals the `r`-th coefficient of `symmPowerLocalInvSeries 1 {α, β}`. -/
theorem localSym1Coeff_eq_coeff_symmPowerLocalInvSeries (α β : ℂ) (r : ℕ) :
    localSym1Coeff α β r = (HeckeRing.GL2.Newform.symmPowerLocalInvSeries 1 {α, β}).coeff r := by
  rw [HeckeRing.GL2.Newform.symmPowerLocalInvSeries_pair, Finset.prod_range_succ,
    Finset.prod_range_one, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (PowerSeries.mk fun e ↦ (α ^ (1 - 0) * β ^ 0) ^ e).coeff i *
        (PowerSeries.mk fun e ↦ (α ^ (1 - 1) * β ^ 1) ^ e).coeff j), localSym1Coeff_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [PowerSeries.coeff_mk]

private lemma map_prod_conj_product (s₁ s₂ : Multiset ℂ) :
    (s₁.map (starRingEnd ℂ)) ×ˢ (s₂.map (starRingEnd ℂ)) =
      (s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ (starRingEnd ℂ pq.1, starRingEnd ℂ pq.2) := by
  induction s₁ using Multiset.induction_on with
  | empty => simp
  | cons a s₁ ih =>
    rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product, Multiset.map_add, ih,
      Multiset.map_map, Multiset.map_map]
    rfl

/-- Conjugation equivariance of `rankinLocalPoly`. -/
theorem rankinLocalPoly_map_conj (s₁ s₂ : Multiset ℂ) (x : ℂ) :
    rankinLocalPoly (s₁.map (starRingEnd ℂ)) (s₂.map (starRingEnd ℂ)) (starRingEnd ℂ x) =
      starRingEnd ℂ (rankinLocalPoly s₁ s₂ x) := by
  rw [rankinLocalPoly_def, rankinLocalPoly_def, map_prod_conj_product, Multiset.map_map,
    map_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun pq _ ↦ by simp [Function.comp_apply]

/-- Conjugating both Satake multisets conjugates every coefficient of `rankinLocalInvSeries`. -/
theorem coeff_rankinLocalInvSeries_map_conj (s₁ s₂ : Multiset ℂ) (r : ℕ) :
    (rankinLocalInvSeries (s₁.map (starRingEnd ℂ)) (s₂.map (starRingEnd ℂ))).coeff r =
      starRingEnd ℂ ((rankinLocalInvSeries s₁ s₂).coeff r) := by
  have hser : rankinLocalInvSeries (s₁.map (starRingEnd ℂ)) (s₂.map (starRingEnd ℂ)) =
      PowerSeries.map (starRingEnd ℂ) (rankinLocalInvSeries s₁ s₂) := by
    rw [rankinLocalInvSeries_def, rankinLocalInvSeries_def, map_prod_conj_product,
      Multiset.map_map, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun pq _ ↦ ?_
    ext e
    simp [Function.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  rw [hser, PowerSeries.coeff_map]

/-- For any `s : Multiset ℂ` and `m : ℕ`, `rankinLocalPowerSum s (s.map conj) m` equals
`‖(s.map (· ^ m)).sum‖ ^ 2`. -/
theorem rankinLocalPowerSum_self_conj (s : Multiset ℂ) (m : ℕ) :
    rankinLocalPowerSum s (s.map (starRingEnd ℂ)) m = ((‖(s.map (· ^ m)).sum‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankinLocalPowerSum_eq_mul_sum]
  have hconj :
      ((s.map (starRingEnd ℂ)).map (· ^ m)).sum = starRingEnd ℂ ((s.map (· ^ m)).sum) := by
    rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun z _ ↦ by simp [Function.comp_apply]
  rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Unconditional nonnegativity of `rankinLocalPowerSum s (s.map conj) m` in `ComplexOrder`. -/
theorem rankinLocalPowerSum_self_conj_nonneg (s : Multiset ℂ) (m : ℕ) :
    0 ≤ rankinLocalPowerSum s (s.map (starRingEnd ℂ)) m := by
  rw [rankinLocalPowerSum_self_conj]
  positivity

/-- Sharpness witness for conjugate pairing: `(rankinLocalPowerSum {1, 1} {-1, -1} 1).re = -4`. -/
theorem re_rankinLocalPowerSum_neg_of_opposite_pairs :
    (rankinLocalPowerSum {1, 1} {-1, -1} 1).re = -4 := by
  rw [rankinLocalPowerSum_pair]
  norm_num

/-! ### 2. Ramanujan's Algebraic and Analytic Cauchy Identity -/

private lemma mul_mk_pow_eq_one (z : ℂ) :
    (1 - PowerSeries.C z * PowerSeries.X) * (PowerSeries.mk fun r ↦ z ^ r) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [PowerSeries.coeff_one]
  · have hX : (PowerSeries.X * PowerSeries.mk fun r ↦ z ^ r).coeff (n + 1) = z ^ n := by
      rw [mul_comm, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
    rw [hX, PowerSeries.coeff_mk, pow_succ', sub_self]
    simp [PowerSeries.coeff_one]

/-- Formal inverse identity in `PowerSeries ℂ` for `rankinLocalInvSeries`. -/
theorem mul_rankinLocalInvSeries (s₁ s₂ : Multiset ℂ) :
    ((s₁ ×ˢ s₂).map fun pq : ℂ × ℂ ↦ 1 - PowerSeries.C (pq.1 * pq.2) * PowerSeries.X).prod *
        rankinLocalInvSeries s₁ s₂ = 1 := by
  rw [rankinLocalInvSeries_def]
  suffices ∀ t : Multiset (ℂ × ℂ),
      (t.map fun pq : ℂ × ℂ ↦ 1 - PowerSeries.C (pq.1 * pq.2) * PowerSeries.X).prod *
        (t.map fun pq : ℂ × ℂ ↦ PowerSeries.mk fun r ↦ (pq.1 * pq.2) ^ r).prod = 1 from
    this (s₁ ×ˢ s₂)
  intro t
  induction t using Multiset.induction_on with
  | empty => simp
  | cons pq t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    calc
      ((1 - PowerSeries.C (pq.1 * pq.2) * PowerSeries.X) *
            (t.map fun uv : ℂ × ℂ ↦ 1 - PowerSeries.C (uv.1 * uv.2) * PowerSeries.X).prod) *
          ((PowerSeries.mk fun r ↦ (pq.1 * pq.2) ^ r) *
            (t.map fun uv : ℂ × ℂ ↦ PowerSeries.mk fun r ↦ (uv.1 * uv.2) ^ r).prod)
        = ((1 - PowerSeries.C (pq.1 * pq.2) * PowerSeries.X) *
            (PowerSeries.mk fun r ↦ (pq.1 * pq.2) ^ r)) *
          ((t.map fun uv : ℂ × ℂ ↦ 1 - PowerSeries.C (uv.1 * uv.2) * PowerSeries.X).prod *
            (t.map fun uv : ℂ × ℂ ↦ PowerSeries.mk fun r ↦ (uv.1 * uv.2) ^ r).prod) := by ring
      _ = 1 * 1 := by rw [mul_mk_pow_eq_one, ih]
      _ = 1 := one_mul 1

private lemma coeff_X_pow_mul_eq (k : ℕ) (F : PowerSeries ℂ) (n : ℕ) :
    (PowerSeries.X ^ k * F).coeff n = if k ≤ n then F.coeff (n - k) else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rcases n with _ | n
    · rw [ite_eq_right (Nat.not_succ_le_zero k), pow_succ', mul_assoc, mul_comm PowerSeries.X]
      exact PowerSeries.coeff_zero_mul_X _
    · rw [pow_succ', mul_assoc, mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X, ih n]
      by_cases hkn : k ≤ n
      · rw [ite_eq_left hkn, ite_eq_left (Nat.succ_le_succ hkn), Nat.succ_sub_succ_eq_sub]
      · rw [ite_eq_right hkn, ite_eq_right (fun h ↦ hkn (Nat.le_of_succ_le_succ h))]

private lemma coeff_C_mul_X_pow_mul (c : ℂ) (k : ℕ) (F : PowerSeries ℂ) (n : ℕ) :
    (PowerSeries.C c * PowerSeries.X ^ k * F).coeff n =
      if k ≤ n then c * F.coeff (n - k) else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq]
  split_ifs
  · rfl
  · exact mul_zero c

/-- **Ramanujan's Algebraic Cauchy Lemma** (Rankin 1939, and Iwaniec 1997, Lemma 13.1): multiplying
the degree-four local Rankin–Selberg polynomial in `PowerSeries ℂ` by
`∑_{r ≥ 0} A_r(α₁, β₁) A_r(α₂, β₂) X ^ r` yields `1 - α₁ * β₁ * α₂ * β₂ * X ^ 2`. -/
theorem ramanujan_cauchy_powerSeries (α₁ β₁ α₂ β₂ : ℂ) :
    ((1 - PowerSeries.C α₁ * PowerSeries.C α₂ * PowerSeries.X) *
        (1 - PowerSeries.C α₁ * PowerSeries.C β₂ * PowerSeries.X) *
        (1 - PowerSeries.C β₁ * PowerSeries.C α₂ * PowerSeries.X) *
        (1 - PowerSeries.C β₁ * PowerSeries.C β₂ * PowerSeries.X)) *
      PowerSeries.mk (fun r ↦
        (∑ j ∈ Finset.range (r + 1), α₁ ^ j * β₁ ^ (r - j)) *
          (∑ j ∈ Finset.range (r + 1), α₂ ^ j * β₂ ^ (r - j))) =
      1 - PowerSeries.C (α₁ * β₁ * α₂ * β₂) * PowerSeries.X ^ 2 := by
  set s₁ : ℂ := α₁ + β₁
  set p₁ : ℂ := α₁ * β₁
  set s₂ : ℂ := α₂ + β₂
  set p₂ : ℂ := α₂ * β₂
  set e₁ : ℂ := s₁ * s₂
  set e₂ : ℂ := s₁ ^ 2 * p₂ + p₁ * s₂ ^ 2 - 2 * p₁ * p₂
  set e₃ : ℂ := s₁ * s₂ * p₁ * p₂
  set e₄ : ℂ := p₁ ^ 2 * p₂ ^ 2
  set F : PowerSeries ℂ := PowerSeries.mk fun r ↦ localSym1Coeff α₁ β₁ r * localSym1Coeff α₂ β₂ r
  have hF_eq : (PowerSeries.mk fun r ↦
      (∑ j ∈ Finset.range (r + 1), α₁ ^ j * β₁ ^ (r - j)) *
        (∑ j ∈ Finset.range (r + 1), α₂ ^ j * β₂ ^ (r - j))) = F := rfl
  have hpoly : (1 - PowerSeries.C α₁ * PowerSeries.C α₂ * PowerSeries.X) *
        (1 - PowerSeries.C α₁ * PowerSeries.C β₂ * PowerSeries.X) *
        (1 - PowerSeries.C β₁ * PowerSeries.C α₂ * PowerSeries.X) *
        (1 - PowerSeries.C β₁ * PowerSeries.C β₂ * PowerSeries.X) =
      1 - PowerSeries.C e₁ * PowerSeries.X ^ 1 + PowerSeries.C e₂ * PowerSeries.X ^ 2 -
        PowerSeries.C e₃ * PowerSeries.X ^ 3 + PowerSeries.C e₄ * PowerSeries.X ^ 4 := by
    simp only [s₁, p₁, s₂, p₂, e₁, e₂, e₃, e₄, pow_one, map_add, map_sub, map_mul, map_pow,
      map_ofNat]
    ring
  have hRHS : (1 : PowerSeries ℂ) - PowerSeries.C (α₁ * β₁ * α₂ * β₂) * PowerSeries.X ^ 2 =
      1 - PowerSeries.C (p₁ * p₂) * PowerSeries.X ^ 2 * 1 := by simp [p₁, p₂, mul_assoc]
  rw [hF_eq, hpoly, hRHS]
  ext n
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, coeff_C_mul_X_pow_mul]
  have hA2 (m : ℕ) := localSym1Coeff_add_two α₁ β₁ m
  have hB2 (m : ℕ) := localSym1Coeff_add_two α₂ β₂ m
  have ha0 : localSym1Coeff α₁ β₁ 0 = 1 := localSym1Coeff_zero α₁ β₁
  have hb0 : localSym1Coeff α₂ β₂ 0 = 1 := localSym1Coeff_zero α₂ β₂
  have ha1 : localSym1Coeff α₁ β₁ 1 = s₁ := localSym1Coeff_one α₁ β₁
  have hb1 : localSym1Coeff α₂ β₂ 1 = s₂ := localSym1Coeff_one α₂ β₂
  have ha2 : localSym1Coeff α₁ β₁ 2 = s₁ ^ 2 - p₁ := by simpa [s₁, p₁, ha0, ha1, sq] using hA2 0
  have hb2 : localSym1Coeff α₂ β₂ 2 = s₂ ^ 2 - p₂ := by simpa [s₂, p₂, hb0, hb1, sq] using hB2 0
  rcases n with _ | _ | _ | _ | r
  · simp [F, ha0, hb0]
  · simp [F, ha0, hb0, ha1, hb1, e₁]
  · simp only [Nat.reduceLeDiff, ↓reduceIte, F, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      (by decide : (2 : ℕ) ≠ 0), mul_one, ha0, hb0, ha1, hb1, ha2, hb2, e₁, e₂]
    ring
  · have ha3 : localSym1Coeff α₁ β₁ 3 = s₁ * (s₁ ^ 2 - p₁) - p₁ * s₁ := by
      simpa [s₁, p₁, ha1, ha2] using hA2 1
    have hb3 : localSym1Coeff α₂ β₂ 3 = s₂ * (s₂ ^ 2 - p₂) - p₂ * s₂ := by
      simpa [s₂, p₂, hb1, hb2] using hB2 1
    simp only [Nat.reduceLeDiff, ↓reduceIte, F, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      (by decide : (1 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 0), ha0, hb0, ha1, hb1, ha2, hb2, ha3,
      hb3, e₁, e₂, e₃]
    ring
  · rw [ite_eq_left (by omega : 1 ≤ r + 4), ite_eq_left (by omega : 2 ≤ r + 4),
      ite_eq_left (by omega : 3 ≤ r + 4), ite_eq_left (by omega : 4 ≤ r + 4),
      ite_eq_left (by omega : 2 ≤ r + 4), show r + 4 - 1 = r + 3 by omega,
      show r + 4 - 2 = r + 2 by omega, show r + 4 - 3 = r + 1 by omega,
      show r + 4 - 4 = r by omega]
    simp only [F, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [ite_eq_right (by omega : ¬ r + 2 = 0), ite_eq_right (by omega : ¬ r + 4 = 0)]
    have har2 := hA2 r
    have hbr2 := hB2 r
    have har3 := hA2 (r + 1)
    have hbr3 := hB2 (r + 1)
    have har4 := hA2 (r + 2)
    have hbr4 := hB2 (r + 2)
    rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega, har2] at har3
    rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega, hbr2] at hbr3
    rw [show r + 2 + 2 = r + 4 by omega, show r + 2 + 1 = r + 3 by omega, har3, har2] at har4
    rw [show r + 2 + 2 = r + 4 by omega, show r + 2 + 1 = r + 3 by omega, hbr3, hbr2] at hbr4
    rw [har4, hbr4, har3, hbr3, har2, hbr2]
    dsimp only [s₁, p₁, s₂, p₂, e₁, e₂, e₃, e₄]
    ring

/-- Formal inverse consequence of Ramanujan's Cauchy identity on `{α₁, β₁}` and `{α₂, β₂}`. -/
theorem one_sub_X_sq_mul_rankinLocalInvSeries_pair (α₁ β₁ α₂ β₂ : ℂ) :
    (1 - PowerSeries.C (α₁ * β₁ * α₂ * β₂) * PowerSeries.X ^ 2) *
        rankinLocalInvSeries {α₁, β₁} {α₂, β₂} =
      PowerSeries.mk fun r ↦ localSym1Coeff α₁ β₁ r * localSym1Coeff α₂ β₂ r := by
  set P₄ : PowerSeries ℂ :=
    (1 - PowerSeries.C α₁ * PowerSeries.C α₂ * PowerSeries.X) *
      (1 - PowerSeries.C α₁ * PowerSeries.C β₂ * PowerSeries.X) *
      (1 - PowerSeries.C β₁ * PowerSeries.C α₂ * PowerSeries.X) *
      (1 - PowerSeries.C β₁ * PowerSeries.C β₂ * PowerSeries.X)
  have hmul : P₄ * rankinLocalInvSeries {α₁, β₁} {α₂, β₂} = 1 := by
    have h1 := mul_rankinLocalInvSeries {α₁, β₁} {α₂, β₂}
    have hP : ((({α₁, β₁} : Multiset ℂ) ×ˢ ({α₂, β₂} : Multiset ℂ)).map fun pq : ℂ × ℂ ↦
        1 - PowerSeries.C (pq.1 * pq.2) * PowerSeries.X).prod = P₄ := by
      rw [pair_product_pair]
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, map_mul, P₄]
      ring
    rwa [hP] at h1
  have hcauchy : P₄ * (PowerSeries.mk fun r ↦ localSym1Coeff α₁ β₁ r * localSym1Coeff α₂ β₂ r) =
      1 - PowerSeries.C (α₁ * β₁ * α₂ * β₂) * PowerSeries.X ^ 2 :=
    ramanujan_cauchy_powerSeries α₁ β₁ α₂ β₂
  calc
    (1 - PowerSeries.C (α₁ * β₁ * α₂ * β₂) * PowerSeries.X ^ 2) *
        rankinLocalInvSeries {α₁, β₁} {α₂, β₂}
      = (P₄ * (PowerSeries.mk fun r ↦ localSym1Coeff α₁ β₁ r * localSym1Coeff α₂ β₂ r)) *
          rankinLocalInvSeries {α₁, β₁} {α₂, β₂} := by rw [hcauchy]
    _ = (P₄ * rankinLocalInvSeries {α₁, β₁} {α₂, β₂}) *
          (PowerSeries.mk fun r ↦ localSym1Coeff α₁ β₁ r * localSym1Coeff α₂ β₂ r) := by ring
    _ = PowerSeries.mk fun r ↦ localSym1Coeff α₁ β₁ r * localSym1Coeff α₂ β₂ r := by
        rw [hmul, one_mul]

/-- Explicit coefficient expansion of `rankinLocalInvSeries {α₁, β₁} {α₂, β₂}` via Ramanujan's
Cauchy identity. -/
theorem coeff_rankinLocalInvSeries_pair_eq_sum (α₁ β₁ α₂ β₂ : ℂ) (r : ℕ) :
    (rankinLocalInvSeries {α₁, β₁} {α₂, β₂}).coeff r =
      ∑ j ∈ Finset.range (r / 2 + 1),
        (α₁ * β₁ * α₂ * β₂) ^ j * localSym1Coeff α₁ β₁ (r - 2 * j) *
          localSym1Coeff α₂ β₂ (r - 2 * j) := by
  set c : ℂ := α₁ * β₁ * α₂ * β₂
  set G : PowerSeries ℂ := rankinLocalInvSeries {α₁, β₁} {α₂, β₂}
  set H : PowerSeries ℂ := PowerSeries.mk fun m ↦ localSym1Coeff α₁ β₁ m * localSym1Coeff α₂ β₂ m
  have hGH := one_sub_X_sq_mul_rankinLocalInvSeries_pair α₁ β₁ α₂ β₂
  induction r using Nat.twoStepInduction with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) hGH
    rw [sub_mul, one_mul, map_sub, coeff_C_mul_X_pow_mul, ite_eq_right (by decide : ¬ 2 ≤ 0),
      sub_zero] at h0
    rw [h0]
    simp
  | one =>
    have h1 := congrArg (PowerSeries.coeff 1) hGH
    rw [sub_mul, one_mul, map_sub, coeff_C_mul_X_pow_mul, ite_eq_right (by decide : ¬ 2 ≤ 1),
      sub_zero] at h1
    rw [h1]
    simp
  | more m ih0 _ =>
    have hm := congrArg (PowerSeries.coeff (m + 2)) hGH
    rw [sub_mul, one_mul, map_sub, coeff_C_mul_X_pow_mul, ite_eq_left (by omega : 2 ≤ m + 2),
      show m + 2 - 2 = m by omega] at hm
    have hstep : G.coeff (m + 2) = H.coeff (m + 2) + c * G.coeff m := by linear_combination hm
    rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega, Finset.sum_range_succ', pow_zero,
      one_mul, mul_zero, Nat.sub_zero, hstep, ih0, Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show m + 2 - 2 * (j + 1) = m - 2 * j by omega, pow_succ']
      ring
    · exact PowerSeries.coeff_mk (m + 2) _

/-- At `{1, 1}`, the `X ^ 2` coefficient of `rankinLocalInvSeries {1, 1} {1, 1}` equals `10`. -/
theorem coeff_two_rankinLocalInvSeries_ones :
    (rankinLocalInvSeries {1, 1} {1, 1}).coeff 2 = 10 := by
  rw [coeff_rankinLocalInvSeries_pair_eq_sum]
  norm_num [localSym1Coeff_def, Finset.sum_range_succ]

/-- Sharpness of the quadratic numerator `1 - α₁ β₁ α₂ β₂ X ^ 2` (`9 < 10` at `{1, 1}`). -/
theorem localSym1Coeff_sq_lt_coeff_two_rankinLocalInvSeries_ones :
    ‖localSym1Coeff 1 1 2‖ ^ 2 < ((rankinLocalInvSeries {1, 1} {1, 1}).coeff 2).re := by
  rw [coeff_two_rankinLocalInvSeries_ones]
  have h1 : localSym1Coeff 1 1 2 = 3 := by norm_num [localSym1Coeff_def, Finset.sum_range_succ]
  rw [h1]
  norm_num

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h0
  have h1 : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
  linarith

/-- Nonvanishing of `rankinLocalPoly {α₁, β₁} {α₂, β₂} x` when the four products have norm `< 1`.
-/
theorem rankinLocalPoly_pair_ne_zero {α₁ β₁ α₂ β₂ x : ℂ}
    (h₁₁ : ‖α₁ * α₂ * x‖ < 1) (h₁₂ : ‖α₁ * β₂ * x‖ < 1)
    (h₂₁ : ‖β₁ * α₂ * x‖ < 1) (h₂₂ : ‖β₁ * β₂ * x‖ < 1) :
    rankinLocalPoly {α₁, β₁} {α₂, β₂} x ≠ 0 := by
  rw [rankinLocalPoly_pair]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one h₁₁)
      (one_sub_ne_zero_of_norm_lt_one h₁₂)) (one_sub_ne_zero_of_norm_lt_one h₂₁))
    (one_sub_ne_zero_of_norm_lt_one h₂₂)

private lemma hasSum_coeff_mul_pow_mul {P Q : PowerSeries ℂ} {x u v : ℂ}
    (hPn : Summable fun r : ℕ ↦ ‖P.coeff r * x ^ r‖)
    (hQn : Summable fun r : ℕ ↦ ‖Q.coeff r * x ^ r‖)
    (hP : HasSum (fun r : ℕ ↦ P.coeff r * x ^ r) u)
    (hQ : HasSum (fun r : ℕ ↦ Q.coeff r * x ^ r) v) :
    Summable (fun r : ℕ ↦ ‖(P * Q).coeff r * x ^ r‖) ∧
      HasSum (fun r : ℕ ↦ (P * Q).coeff r * x ^ r) (u * v) := by
  have hconv (e : ℕ) :
      (∑ kl ∈ Finset.antidiagonal e, (P.coeff kl.1 * x ^ kl.1) * (Q.coeff kl.2 * x ^ kl.2)) =
        (P * Q).coeff e * x ^ e := by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← (Finset.mem_antidiagonal.mp hkl : kl.1 + kl.2 = e), pow_add]
    ring
  have hsum_norm : Summable fun e : ℕ ↦ ‖(P * Q).coeff e * x ^ e‖ :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hPn hQn).congr fun e ↦ by rw [hconv e]
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hPn hQn
  simp_rw [hconv] at htsum
  rw [hP.tsum_eq, hQ.tsum_eq] at htsum
  exact ⟨hsum_norm, htsum ▸ (Summable.of_norm hsum_norm).hasSum⟩

private lemma hasSum_geometric_powerSeries_eval {z x : ℂ} (hzx : ‖z * x‖ < 1) :
    Summable (fun r : ℕ ↦ ‖(PowerSeries.mk fun e ↦ z ^ e).coeff r * x ^ r‖) ∧
      HasSum (fun r : ℕ ↦ (PowerSeries.mk fun e ↦ z ^ e).coeff r * x ^ r) (1 - z * x)⁻¹ := by
  have hg := hasSum_geometric_of_norm_lt_one hzx
  have hcongr (r : ℕ) : (PowerSeries.mk fun e ↦ z ^ e).coeff r * x ^ r = (z * x) ^ r := by
    rw [PowerSeries.coeff_mk, mul_pow]
  simp_rw [hcongr]
  exact ⟨hg.summable.norm, hg⟩

private lemma hasSum_coeff_rankinLocalInvSeries_pair_aux {α₁ β₁ α₂ β₂ x : ℂ}
    (h₁₁ : ‖α₁ * α₂ * x‖ < 1) (h₁₂ : ‖α₁ * β₂ * x‖ < 1)
    (h₂₁ : ‖β₁ * α₂ * x‖ < 1) (h₂₂ : ‖β₁ * β₂ * x‖ < 1) :
    Summable (fun r : ℕ ↦ ‖(rankinLocalInvSeries {α₁, β₁} {α₂, β₂}).coeff r * x ^ r‖) ∧
      HasSum (fun r : ℕ ↦ (rankinLocalInvSeries {α₁, β₁} {α₂, β₂}).coeff r * x ^ r)
        (rankinLocalPoly {α₁, β₁} {α₂, β₂} x)⁻¹ := by
  obtain ⟨hn₁, hs₁⟩ := hasSum_geometric_powerSeries_eval h₁₁
  obtain ⟨hn₂, hs₂⟩ := hasSum_geometric_powerSeries_eval h₁₂
  obtain ⟨hn₃, hs₃⟩ := hasSum_geometric_powerSeries_eval h₂₁
  obtain ⟨hn₄, hs₄⟩ := hasSum_geometric_powerSeries_eval h₂₂
  obtain ⟨hn₁₂, hs₁₂⟩ := hasSum_coeff_mul_pow_mul hn₁ hn₂ hs₁ hs₂
  obtain ⟨hn₁₂₃, hs₁₂₃⟩ := hasSum_coeff_mul_pow_mul hn₁₂ hn₃ hs₁₂ hs₃
  obtain ⟨hn_all, hs_all⟩ := hasSum_coeff_mul_pow_mul hn₁₂₃ hn₄ hs₁₂₃ hs₄
  rw [rankinLocalInvSeries_pair, rankinLocalPoly_pair]
  refine ⟨hn_all, ?_⟩
  have hinv : ((1 - α₁ * α₂ * x) * (1 - α₁ * β₂ * x) * (1 - β₁ * α₂ * x) * (1 - β₁ * β₂ * x))⁻¹ =
      (1 - α₁ * α₂ * x)⁻¹ * (1 - α₁ * β₂ * x)⁻¹ * (1 - β₁ * α₂ * x)⁻¹ * (1 - β₁ * β₂ * x)⁻¹ := by
    simp only [mul_inv_rev]
    ring
  rwa [hinv]

/-- Absolute `HasSum` evaluation of `rankinLocalInvSeries {α₁, β₁} {α₂, β₂}` to
`(rankinLocalPoly {α₁, β₁} {α₂, β₂} x)⁻¹`. -/
theorem hasSum_coeff_rankinLocalInvSeries_pair {α₁ β₁ α₂ β₂ x : ℂ}
    (h₁₁ : ‖α₁ * α₂ * x‖ < 1) (h₁₂ : ‖α₁ * β₂ * x‖ < 1)
    (h₂₁ : ‖β₁ * α₂ * x‖ < 1) (h₂₂ : ‖β₁ * β₂ * x‖ < 1) :
    HasSum (fun r : ℕ ↦ (rankinLocalInvSeries {α₁, β₁} {α₂, β₂}).coeff r * x ^ r)
      (rankinLocalPoly {α₁, β₁} {α₂, β₂} x)⁻¹ :=
  (hasSum_coeff_rankinLocalInvSeries_pair_aux h₁₁ h₁₂ h₂₁ h₂₂).2

private lemma hasSum_one_sub_C_X_sq_eval (c x : ℂ) :
    Summable (fun r : ℕ ↦ ‖(1 - PowerSeries.C c * PowerSeries.X ^ 2).coeff r * x ^ r‖) ∧
      HasSum (fun r : ℕ ↦ (1 - PowerSeries.C c * PowerSeries.X ^ 2).coeff r * x ^ r)
        (1 - c * x ^ 2) := by
  set P : PowerSeries ℂ := 1 - PowerSeries.C c * PowerSeries.X ^ 2
  have hcoeff (r : ℕ) : P.coeff r = if r = 0 then 1 else if r = 2 then -c else 0 := by
    have hsub : P = 1 - PowerSeries.C c * PowerSeries.X ^ 2 * 1 := by simp [P]
    rw [hsub, map_sub, coeff_C_mul_X_pow_mul]
    rcases r with _ | _ | _ | r
    · simp
    · simp
    · simp
    · rw [ite_eq_left (by omega : 2 ≤ r + 3)]
      simp [show r + 3 ≠ 2 by omega]
  have hsupp : ∀ r ∉ ({0, 2} : Finset ℕ), P.coeff r * x ^ r = 0 := by
    intro r hr
    rw [hcoeff r, ite_eq_right (fun h ↦ hr (by simp [h])),
      ite_eq_right (fun h ↦ hr (by simp [h])), zero_mul]
  have hs : HasSum (fun r : ℕ ↦ P.coeff r * x ^ r) (∑ r ∈ ({0, 2} : Finset ℕ), P.coeff r * x ^ r) :=
    hasSum_sum_of_ne_finset_zero hsupp
  have heval : (∑ r ∈ ({0, 2} : Finset ℕ), P.coeff r * x ^ r) = 1 - c * x ^ 2 := by
    rw [Finset.sum_pair (by decide), hcoeff 0, hcoeff 2]
    norm_num
    ring
  rw [heval] at hs
  exact ⟨hs.summable.norm, hs⟩

/-- Complex-analytic `HasSum` form of Ramanujan's Cauchy identity. -/
theorem hasSum_ramanujan_cauchy_eval {α₁ β₁ α₂ β₂ x : ℂ}
    (h₁₁ : ‖α₁ * α₂ * x‖ < 1) (h₁₂ : ‖α₁ * β₂ * x‖ < 1)
    (h₂₁ : ‖β₁ * α₂ * x‖ < 1) (h₂₂ : ‖β₁ * β₂ * x‖ < 1) :
    HasSum (fun r : ℕ ↦
      (∑ j ∈ Finset.range (r + 1), α₁ ^ j * β₁ ^ (r - j)) *
        (∑ j ∈ Finset.range (r + 1), α₂ ^ j * β₂ ^ (r - j)) * x ^ r)
      ((1 - α₁ * β₁ * α₂ * β₂ * x ^ 2) * (rankinLocalPoly {α₁, β₁} {α₂, β₂} x)⁻¹) := by
  obtain ⟨hnP, hsP⟩ := hasSum_one_sub_C_X_sq_eval (α₁ * β₁ * α₂ * β₂) x
  obtain ⟨hnQ, hsQ⟩ := hasSum_coeff_rankinLocalInvSeries_pair_aux h₁₁ h₁₂ h₂₁ h₂₂
  obtain ⟨-, hsPQ⟩ := hasSum_coeff_mul_pow_mul hnP hnQ hsP hsQ
  rw [one_sub_X_sq_mul_rankinLocalInvSeries_pair] at hsPQ
  exact hsPQ.congr_fun fun r ↦ by simp [localSym1Coeff_def]

/-- **Complex-Analytic Evaluation of Ramanujan's Cauchy Identity**: whenever the four linear
products `α_i * β_j * x` have norm `< 1`, `(1 - α₁ * β₁ * α₂ * β₂ * x ^ 2) *
(rankinLocalPoly {α₁, β₁} {α₂, β₂} x)⁻¹ = ∑' r : ℕ, A r * B r * x ^ r`. -/
theorem ramanujan_cauchy_tsum_eval {α₁ β₁ α₂ β₂ x : ℂ}
    (h₁₁ : ‖α₁ * α₂ * x‖ < 1) (h₁₂ : ‖α₁ * β₂ * x‖ < 1)
    (h₂₁ : ‖β₁ * α₂ * x‖ < 1) (h₂₂ : ‖β₁ * β₂ * x‖ < 1) :
    (1 - α₁ * β₁ * α₂ * β₂ * x ^ 2) * (rankinLocalPoly {α₁, β₁} {α₂, β₂} x)⁻¹ =
      ∑' r : ℕ, (∑ j ∈ Finset.range (r + 1), α₁ ^ j * β₁ ^ (r - j)) *
        (∑ j ∈ Finset.range (r + 1), α₂ ^ j * β₂ ^ (r - j)) * x ^ r :=
  (hasSum_ramanujan_cauchy_eval h₁₁ h₁₂ h₂₁ h₂₂).tsum_eq.symm

private lemma norm_mul_three_lt_one {a b x : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hx : ‖x‖ < 1) :
    ‖a * b * x‖ < 1 := by
  have hab : ‖a * b‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg x) hab).trans_lt hx

/-- Specialization of `ramanujan_cauchy_tsum_eval` to parameters of norm `≤ 1` and `‖x‖ < 1`. -/
theorem ramanujan_cauchy_tsum_eval_of_norm_le_one {α₁ β₁ α₂ β₂ x : ℂ}
    (hα₁ : ‖α₁‖ ≤ 1) (hβ₁ : ‖β₁‖ ≤ 1) (hα₂ : ‖α₂‖ ≤ 1) (hβ₂ : ‖β₂‖ ≤ 1) (hx : ‖x‖ < 1) :
    (1 - α₁ * β₁ * α₂ * β₂ * x ^ 2) * (rankinLocalPoly {α₁, β₁} {α₂, β₂} x)⁻¹ =
      ∑' r : ℕ, (∑ j ∈ Finset.range (r + 1), α₁ ^ j * β₁ ^ (r - j)) *
        (∑ j ∈ Finset.range (r + 1), α₂ ^ j * β₂ ^ (r - j)) * x ^ r :=
  ramanujan_cauchy_tsum_eval (norm_mul_three_lt_one hα₁ hα₂ hx)
    (norm_mul_three_lt_one hα₁ hβ₂ hx) (norm_mul_three_lt_one hβ₁ hα₂ hx)
    (norm_mul_three_lt_one hβ₁ hβ₂ hx)

/-! ### 3. Rankin–Selberg Self-Convolution of Modular Newforms -/

section NewformSelf

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- For every `n : ℕ`, `f.conj.dirichletLift n = conj (f.dirichletLift n)`. -/
theorem dirichletLift_conj_apply (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    f.conj.dirichletLift n = starRingEnd ℂ (f.dirichletLift n) := by
  rw [f.dirichletLift_conj, MulChar.inv_apply_eq_inv']
  by_cases hn : n.Coprime N
  · have hnorm : ‖f.dirichletLift n‖ = 1 := by
      rw [← ZMod.coe_unitOfCoprime n hn]
      exact DirichletCharacter.unit_norm_eq_one f.dirichletLift (ZMod.unitOfCoprime n hn)
    exact Complex.inv_eq_conj hnorm
  · rw [f.dirichletLift_apply_eq_zero n hn, inv_zero, map_zero]

/-- `f.conj.satakeParameters p` is the elementwise complex conjugate of `f.satakeParameters p`. -/
theorem satakeParameters_conj (f : HeckeRing.GL2.Newform N k) (p : ℕ) :
    f.conj.satakeParameters p = (f.satakeParameters p).map (starRingEnd ℂ) := by
  obtain ⟨α, β, hpair⟩ := f.exists_satakeParameters_eq_pair p
  obtain ⟨hsum, hprod⟩ := (f.satakeParameters_eq_pair_iff p).mp hpair
  have hmap : (f.satakeParameters p).map (starRingEnd ℂ) = {starRingEnd ℂ α, starRingEnd ℂ β} := by
    rw [hpair, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      ← Multiset.insert_eq_cons]
  rw [hmap, f.conj.satakeParameters_eq_pair_iff p]
  refine ⟨?_, ?_⟩
  · rw [← map_add, hsum, f.qExpansion_conj, PowerSeries.coeff_map]
  · rw [← map_mul, hprod, map_mul, ← dirichletLift_conj_apply, map_zpow₀, Complex.conj_natCast]

/-- `f.conj.unitarySatakeParameters p` equals `(f.unitarySatakeParameters p).map conj`. -/
theorem unitarySatakeParameters_conj (f : HeckeRing.GL2.Newform N k) (p : ℕ) :
    f.conj.unitarySatakeParameters p = (f.unitarySatakeParameters p).map (starRingEnd ℂ) := by
  rw [HeckeRing.GL2.Newform.unitarySatakeParameters_def,
    HeckeRing.GL2.Newform.unitarySatakeParameters_def, satakeParameters_conj, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ ↦ ?_
  dsimp [Function.comp_apply]
  rw [map_div₀, Complex.conj_ofReal]

/-- Symmetric-power Dirichlet coefficients of `f.conj` equal the conjugates of those of `f`. -/
theorem symmPowerCoeff_conj (f : HeckeRing.GL2.Newform N k) (m n : ℕ) :
    f.conj.symmPowerCoeff m n = starRingEnd ℂ (f.symmPowerCoeff m n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [HeckeRing.GL2.Newform.symmPowerCoeff_def, HeckeRing.GL2.Newform.symmPowerCoeff_def,
      ite_eq_right hn, ite_eq_right hn, map_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [unitarySatakeParameters_conj, HeckeRing.GL2.Newform.coeff_symmPowerLocalInvSeries_map_conj]

/-- Local Rankin–Selberg self-convolution Euler polynomial of `f` at `p`. -/
def rankinSelfLocalFactor (f : HeckeRing.GL2.Newform N k) (p : ℕ) (x : ℂ) : ℂ :=
  rankinLocalPoly (f.unitarySatakeParameters p) (f.conj.unitarySatakeParameters p) x

/-- Definitional expansion of `rankinSelfLocalFactor`. -/
theorem rankinSelfLocalFactor_def (f : HeckeRing.GL2.Newform N k) (p : ℕ) (x : ℂ) :
    rankinSelfLocalFactor f p x =
      rankinLocalPoly (f.unitarySatakeParameters p) (f.conj.unitarySatakeParameters p) x := rfl

/-- Global multiplicative Dirichlet coefficient of $L(s, f \times f_\rho)$ at `n`. -/
def rankinSelfCoeff (f : HeckeRing.GL2.Newform N k) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    (rankinLocalInvSeries (f.unitarySatakeParameters p)
      (f.conj.unitarySatakeParameters p)).coeff (n.factorization p)

/-- Definitional expansion of `rankinSelfCoeff`. -/
theorem rankinSelfCoeff_def (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    rankinSelfCoeff f n = if n = 0 then 0 else ∏ p ∈ n.primeFactors,
      (rankinLocalInvSeries (f.unitarySatakeParameters p)
        (f.conj.unitarySatakeParameters p)).coeff (n.factorization p) := rfl

/-- Logarithmic Euler-product coefficient of $\log L(s, f \times f_\rho)$ at `n`. -/
def rankinSelfLogCoeff (f : HeckeRing.GL2.Newform N k) (n : ℕ) : ℂ :=
  if n.primeFactors.card = 1 then
    rankinLocalPowerSum (f.unitarySatakeParameters n.minFac)
      (f.conj.unitarySatakeParameters n.minFac) (n.factorization n.minFac) /
      (n.factorization n.minFac : ℂ)
  else 0

/-- Definitional expansion of `rankinSelfLogCoeff`. -/
theorem rankinSelfLogCoeff_def (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    rankinSelfLogCoeff f n = if n.primeFactors.card = 1 then
      rankinLocalPowerSum (f.unitarySatakeParameters n.minFac)
        (f.conj.unitarySatakeParameters n.minFac) (n.factorization n.minFac) /
        (n.factorization n.minFac : ℂ) else 0 := rfl

/-- At `x = 0`, `rankinSelfLocalFactor f p 0 = 1`. -/
@[simp] theorem rankinSelfLocalFactor_eval_zero (f : HeckeRing.GL2.Newform N k) (p : ℕ) :
    rankinSelfLocalFactor f p 0 = 1 := by simp [rankinSelfLocalFactor_def]

/-- Invariance of `rankinSelfLocalFactor` under `f ↦ f.conj`. -/
theorem rankinSelfLocalFactor_conj (f : HeckeRing.GL2.Newform N k) (p : ℕ) (x : ℂ) :
    rankinSelfLocalFactor f.conj p x = rankinSelfLocalFactor f p x := by
  rw [rankinSelfLocalFactor_def, rankinSelfLocalFactor_def, f.conj_conj, rankinLocalPoly_comm]

/-- At `n = 0`, `rankinSelfLogCoeff f 0 = 0`. -/
@[simp] theorem rankinSelfLogCoeff_zero (f : HeckeRing.GL2.Newform N k) :
    rankinSelfLogCoeff f 0 = 0 := by simp [rankinSelfLogCoeff_def]

/-- At `n = 1`, `rankinSelfLogCoeff f 1 = 0`. -/
@[simp] theorem rankinSelfLogCoeff_one (f : HeckeRing.GL2.Newform N k) :
    rankinSelfLogCoeff f 1 = 0 := by simp [rankinSelfLogCoeff_def]

/-- Off prime powers, `rankinSelfLogCoeff f n` vanishes. -/
theorem rankinSelfLogCoeff_eq_zero_of_not_isPrimePow (f : HeckeRing.GL2.Newform N k) {n : ℕ}
    (hn : ¬ IsPrimePow n) : rankinSelfLogCoeff f n = 0 := by
  rw [isPrimePow_iff_card_primeFactors_eq_one] at hn
  simp [rankinSelfLogCoeff_def, hn]

private lemma sum_map_pow_unitarySatakeParameters_eq_symmPowerLogDerivCoeff
    (f : HeckeRing.GL2.Newform N k) {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    ((f.unitarySatakeParameters p).map (· ^ m)).sum = f.symmPowerLogDerivCoeff 1 (p ^ m) := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  rw [f.symmPowerLogDerivCoeff_of_eq_pair 1 hp hm hpair, hpair, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [Multiset.insert_eq_cons]

/-- At every prime power `p ^ m` (`1 ≤ m`), `rankinSelfLogCoeff f (p ^ m)` equals
`‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2 / m` unconditionally. -/
theorem rankinSelfLogCoeff_prime_pow (f : HeckeRing.GL2.Newform N k) {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    rankinSelfLogCoeff f (p ^ m) =
      ((‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2 / (m : ℝ) : ℝ) : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  have hcard : (p ^ m).primeFactors.card = 1 := by
    rw [Nat.primeFactors_pow p hm0, hp.primeFactors, Finset.card_singleton]
  have hfac : (p ^ m).factorization p = m := by rw [hp.factorization_pow, Finsupp.single_eq_same]
  rw [rankinSelfLogCoeff_def, ite_eq_left hcard, hp.pow_minFac hm0, hfac,
    unitarySatakeParameters_conj, rankinLocalPowerSum_self_conj,
    sum_map_pow_unitarySatakeParameters_eq_symmPowerLogDerivCoeff f hp hm, Complex.ofReal_div,
    Complex.ofReal_natCast]

/-- Satake-pair formula for `rankinSelfLogCoeff f (p ^ m)` (`1 ≤ m`): `‖α ^ m + β ^ m‖ ^ 2 / m`. -/
theorem rankinSelfLogCoeff_of_eq_pair (f : HeckeRing.GL2.Newform N k) {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) {α β : ℂ} (hpair : f.unitarySatakeParameters p = {α, β}) :
    rankinSelfLogCoeff f (p ^ m) = ((‖α ^ m + β ^ m‖ ^ 2 / (m : ℝ) : ℝ) : ℂ) := by
  rw [rankinSelfLogCoeff_prime_pow f hp hm, f.symmPowerLogDerivCoeff_of_eq_pair 1 hp hm hpair,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- At any prime `p`, `rankinSelfLogCoeff f p` equals `‖f.symmPowerCoeff 1 p‖ ^ 2`. -/
theorem rankinSelfLogCoeff_prime (f : HeckeRing.GL2.Newform N k) {p : ℕ} (hp : p.Prime) :
    rankinSelfLogCoeff f p = ((‖f.symmPowerCoeff 1 p‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  have hcoeff : f.symmPowerCoeff 1 p = α + β := by
    have hp1 := f.symmPowerCoeff_prime_pow 1 hp 1
    rw [pow_one] at hp1
    rw [hp1, hpair, ← localSym1Coeff_eq_coeff_symmPowerLocalInvSeries, localSym1Coeff_one]
  simpa [hcoeff] using rankinSelfLogCoeff_of_eq_pair f hp le_rfl hpair

/-- Global von Mangoldt bridge:
`rankinSelfLogCoeff f n * log n = ‖f.symmPowerLogDerivCoeff 1 n‖ ^ 2 * Λ(n)`. -/
theorem rankinSelfLogCoeff_mul_log_eq_vonMangoldt (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    rankinSelfLogCoeff f n * (Real.log n : ℂ) =
      ((‖f.symmPowerLogDerivCoeff 1 n‖ ^ 2 : ℝ) : ℂ) *
        (ArithmeticFunction.vonMangoldt n : ℂ) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp_nat, hm_pos, rfl⟩ := hn
    have hp : p.Prime := hp_nat.nat_prime
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [rankinSelfLogCoeff_prime_pow f hp hm_pos,
      ArithmeticFunction.vonMangoldt_apply_pow hm_pos.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    field_simp [hm_ne]
  · rw [rankinSelfLogCoeff_eq_zero_of_not_isPrimePow f hn,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
    simp

/-- Unconditional reality: `(rankinSelfLogCoeff f n).im = 0` for every `n : ℕ`. -/
theorem im_rankinSelfLogCoeff (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    (rankinSelfLogCoeff f n).im = 0 := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp_nat, hm_pos, rfl⟩ := hn
    rw [rankinSelfLogCoeff_prime_pow f hp_nat.nat_prime hm_pos, Complex.ofReal_im]
  · rw [rankinSelfLogCoeff_eq_zero_of_not_isPrimePow f hn, Complex.zero_im]

/-- Unconditional nonnegativity `0 ≤ (rankinSelfLogCoeff f n).re` for all `n : ℕ`. -/
theorem re_rankinSelfLogCoeff_nonneg (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    0 ≤ (rankinSelfLogCoeff f n).re := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp_nat, hm_pos, rfl⟩ := hn
    rw [rankinSelfLogCoeff_prime_pow f hp_nat.nat_prime hm_pos, Complex.ofReal_re]
    positivity
  · rw [rankinSelfLogCoeff_eq_zero_of_not_isPrimePow f hn, Complex.zero_re]

/-- **Unconditional Log-L Nonnegativity**: `0 ≤ rankinSelfLogCoeff f n` in `ComplexOrder` for all
`f` and `n : ℕ` (good and bad primes alike, zero Deligne assumptions). -/
theorem rankinSelfLogCoeff_nonneg (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    0 ≤ rankinSelfLogCoeff f n :=
  Complex.nonneg_iff.mpr ⟨re_rankinSelfLogCoeff_nonneg f n, (im_rankinSelfLogCoeff f n).symm⟩

/-- Invariance of `rankinSelfLogCoeff` under `f ↦ f.conj`. -/
theorem rankinSelfLogCoeff_conj (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    rankinSelfLogCoeff f.conj n = rankinSelfLogCoeff f n := by
  rw [rankinSelfLogCoeff_def, rankinSelfLogCoeff_def, f.conj_conj, rankinLocalPowerSum_comm]

/-- At `n = 0`, `rankinSelfCoeff f 0 = 0`. -/
@[simp] theorem rankinSelfCoeff_zero (f : HeckeRing.GL2.Newform N k) :
    rankinSelfCoeff f 0 = 0 := by simp [rankinSelfCoeff_def]

/-- At `n = 1`, `rankinSelfCoeff f 1 = 1`. -/
@[simp] theorem rankinSelfCoeff_one (f : HeckeRing.GL2.Newform N k) :
    rankinSelfCoeff f 1 = 1 := by simp [rankinSelfCoeff_def]

/-- Coprime multiplicativity of `rankinSelfCoeff`. -/
theorem rankinSelfCoeff_mul (f : HeckeRing.GL2.Newform N k) {a b : ℕ} (hab : a.Coprime b) :
    rankinSelfCoeff f (a * b) = rankinSelfCoeff f a * rankinSelfCoeff f b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  simp only [rankinSelfCoeff_def, ha, hb, mul_ne_zero ha hb, ↓reduceIte,
    Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, Finsupp.add_apply]
  rw [Finset.prod_union hab.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hndvd : ¬ p ∣ b := fun h ↦ Finset.disjoint_left.mp hab.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hb⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hndvd : ¬ p ∣ a := fun h ↦ Finset.disjoint_right.mp hab.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, ha⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]

/-- At `p ^ r` (`p` prime), `rankinSelfCoeff f (p ^ r)` is the `r`-th local coefficient at `p`. -/
theorem rankinSelfCoeff_prime_pow (f : HeckeRing.GL2.Newform N k) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    rankinSelfCoeff f (p ^ r) =
      (rankinLocalInvSeries (f.unitarySatakeParameters p)
        (f.conj.unitarySatakeParameters p)).coeff r := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [pow_zero, rankinSelfCoeff_one, coeff_zero_rankinLocalInvSeries]
  · simp [rankinSelfCoeff_def, hp.ne_zero, Nat.primeFactors_pow p hr, hp.primeFactors,
      hp.factorization_pow]

/-- At any prime `p`, `rankinSelfCoeff f p` equals `‖f.symmPowerCoeff 1 p‖ ^ 2`. -/
theorem rankinSelfCoeff_prime (f : HeckeRing.GL2.Newform N k) {p : ℕ} (hp : p.Prime) :
    rankinSelfCoeff f p = ((‖f.symmPowerCoeff 1 p‖ ^ 2 : ℝ) : ℂ) := by
  have hp1 := rankinSelfCoeff_prime_pow f hp 1
  rw [pow_one, coeff_one_rankinLocalInvSeries, unitarySatakeParameters_conj,
    ← map_multiset_sum] at hp1
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  have hsum : (f.unitarySatakeParameters p).sum = f.symmPowerCoeff 1 p := by
    have hs := f.symmPowerCoeff_prime_pow 1 hp 1
    rw [pow_one] at hs
    rw [hs, hpair, ← localSym1Coeff_eq_coeff_symmPowerLocalInvSeries, localSym1Coeff_one]
    simp [Multiset.insert_eq_cons]
  rw [hp1, hsum, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Ramanujan's Cauchy Power-Series Identity on `Newform N k` at Good Primes** (`p.Coprime N`). -/
theorem one_sub_X_sq_mul_rankinLocalInvSeries_good_prime (f : HeckeRing.GL2.Newform N k) {p : ℕ}
    (hp : p.Prime) (hpN : p.Coprime N) :
    (1 - PowerSeries.X ^ 2) *
        rankinLocalInvSeries (f.unitarySatakeParameters p) (f.conj.unitarySatakeParameters p) =
      PowerSeries.mk fun r ↦ ((‖f.symmPowerCoeff 1 (p ^ r)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  obtain ⟨-, hprod⟩ := (f.unitarySatakeParameters_eq_pair_iff hp.ne_zero).mp hpair
  have hconj_pair : f.conj.unitarySatakeParameters p = {starRingEnd ℂ α, starRingEnd ℂ β} := by
    rw [unitarySatakeParameters_conj, hpair, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, ← Multiset.insert_eq_cons]
  have hnorm_χ : ‖f.dirichletLift p‖ = 1 := by
    rw [← ZMod.coe_unitOfCoprime p hpN]
    exact DirichletCharacter.unit_norm_eq_one f.dirichletLift (ZMod.unitOfCoprime p hpN)
  have hprod4 : α * β * starRingEnd ℂ α * starRingEnd ℂ β = 1 := by
    calc
      α * β * starRingEnd ℂ α * starRingEnd ℂ β = (α * β) * starRingEnd ℂ (α * β) := by
        rw [map_mul, mul_assoc]
      _ = f.dirichletLift p * starRingEnd ℂ (f.dirichletLift p) := by rw [hprod]
      _ = ((‖f.dirichletLift p‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = 1 := by rw [hnorm_χ, one_pow, Complex.ofReal_one]
  have hcauchy :=
    one_sub_X_sq_mul_rankinLocalInvSeries_pair α β (starRingEnd ℂ α) (starRingEnd ℂ β)
  rw [hprod4, map_one, one_mul] at hcauchy
  rw [hpair, hconj_pair, hcauchy]
  ext r
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hAr : localSym1Coeff α β r = f.symmPowerCoeff 1 (p ^ r) := by
    rw [localSym1Coeff_eq_coeff_symmPowerLocalInvSeries, ← hpair,
      ← f.symmPowerCoeff_prime_pow 1 hp r]
  have hBr : localSym1Coeff (starRingEnd ℂ α) (starRingEnd ℂ β) r =
      starRingEnd ℂ (f.symmPowerCoeff 1 (p ^ r)) := by
    rw [localSym1Coeff_eq_coeff_symmPowerLocalInvSeries, ← hconj_pair,
      ← f.conj.symmPowerCoeff_prime_pow 1 hp r, symmPowerCoeff_conj]
  rw [hAr, hBr, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Unified Prime-Power Cauchy Formula** (good and bad primes alike, zero Deligne assumptions). -/
theorem rankinSelfCoeff_prime_pow_eq_sum (f : HeckeRing.GL2.Newform N k) {p : ℕ} (hp : p.Prime)
    (r : ℕ) :
    rankinSelfCoeff f (p ^ r) = ∑ j ∈ Finset.range (r / 2 + 1),
      ((‖f.dirichletLift p‖ ^ (2 * j) * ‖f.symmPowerCoeff 1 (p ^ (r - 2 * j))‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  obtain ⟨-, hprod⟩ := (f.unitarySatakeParameters_eq_pair_iff hp.ne_zero).mp hpair
  have hconj_pair : f.conj.unitarySatakeParameters p = {starRingEnd ℂ α, starRingEnd ℂ β} := by
    rw [unitarySatakeParameters_conj, hpair, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, ← Multiset.insert_eq_cons]
  have hprod4 :
      α * β * starRingEnd ℂ α * starRingEnd ℂ β = ((‖f.dirichletLift p‖ ^ 2 : ℝ) : ℂ) := by
    calc
      α * β * starRingEnd ℂ α * starRingEnd ℂ β = (α * β) * starRingEnd ℂ (α * β) := by
        rw [map_mul, mul_assoc]
      _ = f.dirichletLift p * starRingEnd ℂ (f.dirichletLift p) := by rw [hprod]
      _ = ((‖f.dirichletLift p‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [rankinSelfCoeff_prime_pow f hp r, hpair, hconj_pair, coeff_rankinLocalInvSeries_pair_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hA : localSym1Coeff α β (r - 2 * j) = f.symmPowerCoeff 1 (p ^ (r - 2 * j)) := by
    rw [localSym1Coeff_eq_coeff_symmPowerLocalInvSeries, ← hpair,
      ← f.symmPowerCoeff_prime_pow 1 hp (r - 2 * j)]
  have hB : localSym1Coeff (starRingEnd ℂ α) (starRingEnd ℂ β) (r - 2 * j) =
      starRingEnd ℂ (f.symmPowerCoeff 1 (p ^ (r - 2 * j))) := by
    rw [localSym1Coeff_eq_coeff_symmPowerLocalInvSeries, ← hconj_pair,
      ← f.conj.symmPowerCoeff_prime_pow 1 hp (r - 2 * j), symmPowerCoeff_conj]
  rw [hprod4, hA, hB, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow, ← pow_mul, ← Complex.ofReal_mul]

/-- Good-prime (`p.Coprime N`) Cauchy expansion of `rankinSelfCoeff f (p ^ r)`. -/
theorem rankinSelfCoeff_prime_pow_of_coprime (f : HeckeRing.GL2.Newform N k) {p : ℕ}
    (hp : p.Prime) (hpN : p.Coprime N) (r : ℕ) :
    rankinSelfCoeff f (p ^ r) = ∑ j ∈ Finset.range (r / 2 + 1),
      ((‖f.symmPowerCoeff 1 (p ^ (r - 2 * j))‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm : ‖f.dirichletLift p‖ = 1 := by
    rw [← ZMod.coe_unitOfCoprime p hpN]
    exact DirichletCharacter.unit_norm_eq_one f.dirichletLift (ZMod.unitOfCoprime p hpN)
  rw [rankinSelfCoeff_prime_pow_eq_sum f hp r]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hnorm, one_pow, one_mul]

/-- Bad-prime (`¬ p.Coprime N`) formula for `rankinSelfCoeff f (p ^ r)`. -/
theorem rankinSelfCoeff_prime_pow_of_not_coprime (f : HeckeRing.GL2.Newform N k) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p.Coprime N) (r : ℕ) :
    rankinSelfCoeff f (p ^ r) = ((‖f.symmPowerCoeff 1 (p ^ r)‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankinSelfCoeff_prime_pow_eq_sum f hp r, f.dirichletLift_apply_eq_zero p hpN, norm_zero,
    Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, one_mul, Nat.sub_zero]
  have htail : (∑ k ∈ Finset.range (r / 2),
      ((0 ^ (2 * (k + 1)) * ‖f.symmPowerCoeff 1 (p ^ (r - 2 * (k + 1)))‖ ^ 2 : ℝ) : ℂ)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [zero_pow (by omega : 2 * (k + 1) ≠ 0), zero_mul, Complex.ofReal_zero]
  rw [htail, zero_add]

/-- At every good prime `p` (`p.Coprime N`), `1 ≤ (rankinSelfCoeff f (p ^ 2)).re`. -/
theorem one_le_re_rankinSelfCoeff_prime_sq_of_coprime (f : HeckeRing.GL2.Newform N k) {p : ℕ}
    (hp : p.Prime) (hpN : p.Coprime N) : 1 ≤ (rankinSelfCoeff f (p ^ 2)).re := by
  rw [rankinSelfCoeff_prime_pow_of_coprime f hp hpN 2]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, mul_zero, Nat.sub_zero, mul_one,
    Nat.sub_self, pow_zero, f.symmPowerCoeff_one, norm_one, one_pow, Finset.range_zero,
    Finset.sum_empty, zero_add, Complex.add_re, Complex.ofReal_re]
  linarith [sq_nonneg ‖f.symmPowerCoeff 1 (p ^ 2)‖]

private lemma rankinSelfCoeff_eq_ofReal_re_and_le (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    rankinSelfCoeff f n = ((rankinSelfCoeff f n).re : ℂ) ∧
      ‖f.symmPowerCoeff 1 n‖ ^ 2 ≤ (rankinSelfCoeff f n).re := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p r hp _ =>
    set S : ℝ := ∑ j ∈ Finset.range (r / 2 + 1),
      ‖f.dirichletLift p‖ ^ (2 * j) * ‖f.symmPowerCoeff 1 (p ^ (r - 2 * j))‖ ^ 2
    have hS_eq : rankinSelfCoeff f (p ^ r) = (S : ℂ) := by
      rw [rankinSelfCoeff_prime_pow_eq_sum f hp r, Complex.ofReal_sum]
    refine ⟨by rw [hS_eq, Complex.ofReal_re], ?_⟩
    rw [hS_eq, Complex.ofReal_re]
    dsimp only [S]
    rw [Finset.sum_range_succ']
    simp only [mul_zero, pow_zero, one_mul, Nat.sub_zero]
    have htail : 0 ≤ ∑ k ∈ Finset.range (r / 2),
        ‖f.dirichletLift p‖ ^ (2 * (k + 1)) * ‖f.symmPowerCoeff 1 (p ^ (r - 2 * (k + 1)))‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    linarith
  | coprime a b _ _ hcop iha ihb =>
    obtain ⟨ha_eq, ha_le⟩ := iha
    obtain ⟨hb_eq, hb_le⟩ := ihb
    have hmul_eq : rankinSelfCoeff f (a * b) =
        (((rankinSelfCoeff f a).re * (rankinSelfCoeff f b).re : ℝ) : ℂ) := by
      rw [rankinSelfCoeff_mul f hcop]
      nth_rw 1 [ha_eq]
      nth_rw 1 [hb_eq]
      rw [Complex.ofReal_mul]
    refine ⟨by rw [hmul_eq, Complex.ofReal_re], ?_⟩
    rw [hmul_eq, Complex.ofReal_re, f.symmPowerCoeff_mul 1 hcop, norm_mul, mul_pow]
    exact mul_le_mul ha_le hb_le (sq_nonneg _) ((sq_nonneg ‖f.symmPowerCoeff 1 a‖).trans ha_le)

/-- Unconditional reality: `(rankinSelfCoeff f n).im = 0` for every `n : ℕ`. -/
theorem im_rankinSelfCoeff (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    (rankinSelfCoeff f n).im = 0 := by
  rw [(rankinSelfCoeff_eq_ofReal_re_and_le f n).1, Complex.ofReal_im]

/-- **Unconditional Cauchy Lower Bound**: `‖f.symmPowerCoeff 1 n‖ ^ 2 ≤ (rankinSelfCoeff f n).re`
for all `f : Newform N k` and `n : ℕ` (zero Deligne assumptions). -/
theorem norm_symmPowerCoeff_sq_le_re_rankinSelfCoeff (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    ‖f.symmPowerCoeff 1 n‖ ^ 2 ≤ (rankinSelfCoeff f n).re :=
  (rankinSelfCoeff_eq_ofReal_re_and_le f n).2

/-- Unconditional nonnegativity `0 ≤ (rankinSelfCoeff f n).re` for all `n : ℕ`. -/
theorem re_rankinSelfCoeff_nonneg (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    0 ≤ (rankinSelfCoeff f n).re :=
  (sq_nonneg ‖f.symmPowerCoeff 1 n‖).trans (norm_symmPowerCoeff_sq_le_re_rankinSelfCoeff f n)

/-- **Unconditional Multiplicative Nonnegativity**: `0 ≤ rankinSelfCoeff f n` in `ComplexOrder`
for every `f : Newform N k` and `n : ℕ` (zero Deligne assumptions). -/
theorem rankinSelfCoeff_nonneg (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    0 ≤ rankinSelfCoeff f n :=
  Complex.nonneg_iff.mpr ⟨re_rankinSelfCoeff_nonneg f n, (im_rankinSelfCoeff f n).symm⟩

/-- `ComplexOrder` form of the unconditional Cauchy bound on `rankinSelfCoeff`. -/
theorem ofReal_norm_symmPowerCoeff_sq_le_rankinSelfCoeff (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ) ≤ rankinSelfCoeff f n := by
  rw [Complex.le_def, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨norm_symmPowerCoeff_sq_le_re_rankinSelfCoeff f n, (im_rankinSelfCoeff f n).symm⟩

/-- Invariance of `rankinSelfCoeff` under `f ↦ f.conj`. -/
theorem rankinSelfCoeff_conj (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    rankinSelfCoeff f.conj n = rankinSelfCoeff f n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [rankinSelfCoeff_def, rankinSelfCoeff_def, ite_eq_right hn, ite_eq_right hn]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [f.conj_conj, rankinLocalInvSeries_comm]

end NewformSelf

/-! ### 4. Explicit Instantiation on Ramanujan's Weight-Twelve Discriminant -/

/-- Ramanujan's weight-12 cusp form `Δ`, bundled as `HeckeRing.GL2.Newform 1 12`. -/
def discriminantNewform : HeckeRing.GL2.Newform 1 12 where
  toEigenformAwayFromLevel := TauCeti.discriminantEigenform.toEigenformAwayFromLevel
  isNew := by
    rw [TauCeti.cuspFormsNew_one]
    exact Submodule.mem_top
  isNorm := by simpa using ModularForm.discriminant_qExpansion_coeff_one

/-- Definitional expansion of `discriminantNewform`. -/
theorem discriminantNewform_def :
    discriminantNewform.toEigenformAwayFromLevel =
      TauCeti.discriminantEigenform.toEigenformAwayFromLevel := rfl

private lemma coe_discriminantNewform_toCuspForm :
    (discriminantNewform.toCuspForm : ℍ → ℂ) = ModularForm.discriminant := by
  rw [discriminantNewform, HeckeRing.GL2.Eigenform.toEigenformAwayFromLevel_toCuspForm,
    TauCeti.coe_discriminantEigenform]

/-- `discriminantNewform` has trivial nebentypus `1`. -/
@[simp] theorem discriminantNewform_χ : discriminantNewform.χ = 1 := by
  rw [discriminantNewform, HeckeRing.GL2.Eigenform.toEigenformAwayFromLevel_χ,
    TauCeti.discriminantEigenform_χ]

/-- `discriminantNewform` is self-dual (`discriminantNewform.conj = discriminantNewform`). -/
theorem discriminantNewform_conj : discriminantNewform.conj = discriminantNewform :=
  discriminantNewform.conj_eq_self_of_χ_eq_one discriminantNewform_χ

/-- The `n`-th Fourier coefficient of `discriminantNewform` is `(ModularForm.ramanujanTau n : ℂ)`.
-/
theorem qExpansion_coeff_discriminantNewform (n : ℕ) :
    (qExpansion 1 discriminantNewform.toCuspForm).coeff n = (ModularForm.ramanujanTau n : ℂ) := by
  rw [coe_discriminantNewform_toCuspForm, ModularForm.ramanujanTau_spec]

/-- Normalized `Sym¹` Dirichlet coefficient of `discriminantNewform`: `τ(n) / n ^ (11 / 2)`. -/
theorem symmPowerCoeff_one_discriminantNewform (n : ℕ) :
    discriminantNewform.symmPowerCoeff 1 n =
      (ModularForm.ramanujanTau n : ℂ) / (((n : ℝ) ^ (11 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [discriminantNewform.symmPowerCoeff_one_eq_unitary, qExpansion_coeff_discriminantNewform]
  congr 3
  norm_num

/-- At `n = 1`, `rankinSelfCoeff discriminantNewform 1 = 1`. -/
theorem rankinSelfCoeff_discriminantNewform_one :
    rankinSelfCoeff discriminantNewform 1 = 1 := rankinSelfCoeff_one discriminantNewform

private lemma rpow_eleven_half_sq (p : ℕ) : ((p : ℝ) ^ (11 / 2 : ℝ)) ^ 2 = (p : ℝ) ^ 11 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  norm_num

/-- Explicit evaluation at `p = 2`: `rankinSelfCoeff discriminantNewform 2 = 9 / 32`. -/
theorem rankinSelfCoeff_discriminantNewform_two :
    rankinSelfCoeff discriminantNewform 2 = 9 / 32 := by
  rw [rankinSelfCoeff_prime discriminantNewform Nat.prime_two,
    symmPowerCoeff_one_discriminantNewform 2, ModularForm.ramanujanTau_two, norm_div, div_pow,
    Complex.norm_real]
  have hden_pos : 0 < ((2 : ℕ) : ℝ) ^ (11 / 2 : ℝ) := by positivity
  rw [Real.norm_of_nonneg hden_pos.le, rpow_eleven_half_sq 2]
  have hnum : ‖((-24 : ℤ) : ℂ)‖ = 24 := by norm_num
  rw [hnum]
  norm_num

/-- Strict positivity witness: `0 < (rankinSelfCoeff discriminantNewform 2).re`. -/
theorem re_rankinSelfCoeff_discriminantNewform_two_pos :
    0 < (rankinSelfCoeff discriminantNewform 2).re := by
  rw [rankinSelfCoeff_discriminantNewform_two]
  norm_num

/-- Explicit evaluation at `p = 3`: `rankinSelfCoeff discriminantNewform 3 = 784 / 2187`. -/
theorem rankinSelfCoeff_discriminantNewform_three :
    rankinSelfCoeff discriminantNewform 3 = 784 / 2187 := by
  rw [rankinSelfCoeff_prime discriminantNewform Nat.prime_three,
    symmPowerCoeff_one_discriminantNewform 3, ModularForm.ramanujanTau_three, norm_div, div_pow,
    Complex.norm_real]
  have hden_pos : 0 < ((3 : ℕ) : ℝ) ^ (11 / 2 : ℝ) := by positivity
  rw [Real.norm_of_nonneg hden_pos.le, rpow_eleven_half_sq 3]
  have hnum : ‖((252 : ℤ) : ℂ)‖ = 252 := by norm_num
  rw [hnum]
  norm_num

private lemma ramanujanTau_four_eq : ModularForm.ramanujanTau 4 = -1472 := by
  have hrec := ModularForm.ramanujanTau_prime_pow_add_two Nat.prime_two 0
  norm_num [ModularForm.ramanujanTau_one, ModularForm.ramanujanTau_two] at hrec
  exact hrec

private lemma norm_symmPowerCoeff_one_discriminantNewform_four_sq :
    ‖discriminantNewform.symmPowerCoeff 1 4‖ ^ 2 = 529 / 1024 := by
  rw [symmPowerCoeff_one_discriminantNewform 4, ramanujanTau_four_eq, norm_div, div_pow,
    Complex.norm_real]
  have hden : ((4 : ℕ) : ℝ) ^ (11 / 2 : ℝ) = 2048 := by
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((4 : ℕ) : ℝ) ^ (11 / 2 : ℝ)), hden]
  have hnum : ‖((-1472 : ℤ) : ℂ)‖ = 1472 := by norm_num
  rw [hnum]
  norm_num

/-- Explicit evaluation at `4 = 2 ^ 2`: `rankinSelfCoeff discriminantNewform 4 = 1553 / 1024`. -/
theorem rankinSelfCoeff_discriminantNewform_four :
    rankinSelfCoeff discriminantNewform 4 = 1553 / 1024 := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, rankinSelfCoeff_prime_pow_of_coprime discriminantNewform Nat.prime_two
    (Nat.coprime_one_right 2) 2]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, mul_zero, Nat.sub_zero, mul_one,
    Nat.sub_self, pow_zero, discriminantNewform.symmPowerCoeff_one, norm_one, one_pow,
    Finset.range_zero, Finset.sum_empty, zero_add, ← h4,
    norm_symmPowerCoeff_one_discriminantNewform_four_sq]
  norm_num

/-- Strict Cauchy inequality at `n = 4`: `529 / 1024 < 1553 / 1024`. -/
theorem norm_symmPowerCoeff_sq_lt_re_rankinSelfCoeff_discriminantNewform_four :
    ‖discriminantNewform.symmPowerCoeff 1 4‖ ^ 2 <
      (rankinSelfCoeff discriminantNewform 4).re := by
  rw [norm_symmPowerCoeff_one_discriminantNewform_four_sq, rankinSelfCoeff_discriminantNewform_four]
  norm_num

/-- Explicit evaluation at `6 = 2 * 3`: `rankinSelfCoeff discriminantNewform 6 = 49 / 486`. -/
theorem rankinSelfCoeff_discriminantNewform_six :
    rankinSelfCoeff discriminantNewform 6 = 49 / 486 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    rankinSelfCoeff_mul discriminantNewform (by decide : Nat.Coprime 2 3),
    rankinSelfCoeff_discriminantNewform_two, rankinSelfCoeff_discriminantNewform_three]
  norm_num

/-- Logarithmic Rankin–Selberg coefficient at `p = 2`: `9 / 32`. -/
theorem rankinSelfLogCoeff_discriminantNewform_two :
    rankinSelfLogCoeff discriminantNewform 2 = 9 / 32 := by
  rw [rankinSelfLogCoeff_prime discriminantNewform Nat.prime_two,
    ← rankinSelfCoeff_prime discriminantNewform Nat.prime_two,
    rankinSelfCoeff_discriminantNewform_two]

/-- Strict positivity of `rankinSelfLogCoeff discriminantNewform 2`: `0 < 9 / 32`. -/
theorem re_rankinSelfLogCoeff_discriminantNewform_two_pos :
    0 < (rankinSelfLogCoeff discriminantNewform 2).re := by
  rw [rankinSelfLogCoeff_discriminantNewform_two]
  norm_num

/-- At `n = 4 = 2 ^ 2`, the linear `Sym¹` trace of `Δ` is negative (`-55 / 32`). -/
theorem symmPowerLogDerivCoeff_discriminantNewform_four :
    discriminantNewform.symmPowerLogDerivCoeff 1 4 = -55 / 32 := by
  obtain ⟨α, β, hpair⟩ := discriminantNewform.exists_unitarySatakeParameters_eq_pair 2
  obtain ⟨hsum, hprod⟩ :=
    (discriminantNewform.unitarySatakeParameters_eq_pair_iff (by decide : 2 ≠ 0)).mp hpair
  have hχ : discriminantNewform.dirichletLift ((2 : ℕ) : ZMod 1) = 1 := by
    rw [discriminantNewform.dirichletLift_apply_of_coprime (Nat.coprime_one_right 2),
      discriminantNewform_χ, MonoidHom.one_apply, Units.val_one]
  rw [qExpansion_coeff_discriminantNewform 2, ModularForm.ramanujanTau_two] at hsum
  rw [hχ] at hprod
  have hsq : (α + β) ^ 2 = 9 / 32 := by
    rw [hsum, div_pow, ← Complex.ofReal_pow]
    have hden2 : (((2 : ℕ) : ℝ) ^ ((((12 : ℤ) : ℝ) - 1) / 2)) ^ 2 = 2048 := by
      rw [show (((12 : ℤ) : ℝ) - 1) / 2 = 11 / 2 by norm_num, rpow_eleven_half_sq 2]
      norm_num
    rw [hden2]
    norm_num
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
    discriminantNewform.symmPowerLogDerivCoeff_of_eq_pair 1 Nat.prime_two (by decide) hpair,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, one_mul, zero_mul, pow_zero, mul_one]
  calc
    α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := by ring
    _ = 9 / 32 - 2 * 1 := by rw [hsq, hprod]
    _ = -55 / 32 := by norm_num

/-- At `n = 4`, `rankinSelfLogCoeff discriminantNewform 4 = 3025 / 2048 > 0`. -/
theorem rankinSelfLogCoeff_discriminantNewform_four :
    rankinSelfLogCoeff discriminantNewform 4 = 3025 / 2048 := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, rankinSelfLogCoeff_prime_pow discriminantNewform Nat.prime_two (by decide), ← h4,
    symmPowerLogDerivCoeff_discriminantNewform_four]
  norm_num

/-- Off prime powers (`n = 6 = 2 * 3`), `rankinSelfLogCoeff discriminantNewform 6 = 0`. -/
theorem rankinSelfLogCoeff_discriminantNewform_six :
    rankinSelfLogCoeff discriminantNewform 6 = 0 := by
  refine rankinSelfLogCoeff_eq_zero_of_not_isPrimePow discriminantNewform ?_
  rw [isPrimePow_iff_card_primeFactors_eq_one]
  have h2 : 2 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
  have h3 : 3 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by decide, by decide⟩
  have hgt : 1 < (6 : ℕ).primeFactors.card := Finset.one_lt_card.mpr ⟨2, h2, 3, h3, by decide⟩
  omega

end ModularSymbols.RankinEdge.Convolution
end

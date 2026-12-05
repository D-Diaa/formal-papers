module

public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# $\mathfrak{su}(1,1)$ Symmetry and Gamma / Negative-Binomial Duality

Reusable $\mathfrak{su}(1,1)$ Lie-algebra symmetry and polynomial duality framework parametrized
by a general real shape parameter $\alpha > 0$: Gamma and negative-binomial duality polynomials,
exact moments and continuum limits; discrete left and continuous right $\mathfrak{su}(1,1)$
representations with commutators, $r$-fold raising iterates, and intertwining; two-site coproduct
operators and subalgebra `discreteSU11CoprodSubalgebra`; $L^2(\mathrm{NegBin}(\alpha, 1-\theta))$
adjoint duality; cheap diagonal self-duality, finite exponential raising, and shell-conservation
transfer.

## Main declarations

* `gammaDualityPoly`, `gammaDualityPoly₂`, `integral_gammaDualityPoly_gammaMeasure`,
  `negBinDualityPoly`, `negBinDualityPoly₂`, `integral_negBinDualityPoly_negativeBinomialMeasure`,
  `tendsto_negBinDualityPoly_floor_div_pow`, `tendsto_negBinDualityPoly₂_floor_div_pow`.
* `discreteSU11Raise`, `discreteSU11Lower`, `discreteSU11Diag`, `discreteSU11RaiseLM`,
  `discreteSU11LowerLM`, `discreteSU11DiagLM`, `discreteSU11Raise_iterate`, `contSU11Raise`,
  `contSU11Lower`, `contSU11Diag`, `discreteSU11CoprodRaise`, `discreteSU11CoprodLower`,
  `discreteSU11CoprodDiag`, `discreteSU11CoprodRaiseLM`, `discreteSU11CoprodLowerLM`,
  `discreteSU11CoprodDiagLM`, `discreteSU11CoprodSubalgebra`,
  `commute_of_mem_discreteSU11CoprodSubalgebra`, `contSU11CoprodRaise`, `contSU11CoprodLower`,
  `contSU11CoprodDiag`.
* `tsum_mul_discreteSU11Raise_negativeBinomialWeightReal`,
  `tsum_mul_discreteSU11CoprodRaise_prod_negativeBinomialWeightReal`, `cheapNegBinDuality`,
  `cheapNegBinDuality₂`, `sum_discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂`,
  `selfDual_negBinDualityPoly₂_of_commute_coprodRaise`,
  `commute_discreteSU11CoprodSubalgebra_of_selfAdjoint_negBin`,
  `selfDual_negBinDualityPoly₂_of_selfAdjoint_negBin`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

private lemma gamma_nat_succ_add (m k : ℕ) :
    Gamma ((m : ℝ) + 1 + (k : ℝ)) = ((m + k).factorial : ℝ) := by
  rw [show (m : ℝ) + 1 + (k : ℝ) = ((m + k : ℕ) : ℝ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial]

private lemma gamma_two_add (k : ℕ) : Gamma (2 + (k : ℝ)) = ((k + 1).factorial : ℝ) := by
  have h := gamma_nat_succ_add 1 k
  rw [show ((1 : ℕ) : ℝ) + 1 = (2 : ℝ) by norm_num, add_comm 1 k] at h
  exact h

private lemma gamma_add_succ {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Gamma (α + ((k + 1 : ℕ) : ℝ)) = (α + k) * Gamma (α + k) := by
  have hpos : 0 < α + k := by positivity
  rw [show α + ((k + 1 : ℕ) : ℝ) = (α + k) + 1 by push_cast; ring, Gamma_add_one hpos.ne']

/-! ### Gamma duality polynomials -/
section GammaDuality
/-- Single-site Gamma duality polynomial $d_\alpha(k, x) = x^k \Gamma(\alpha)/\Gamma(\alpha+k)$. -/
def gammaDualityPoly (α : ℝ) (k : ℕ) (x : ℝ) : ℝ := x ^ k * Gamma α / Gamma (α + k)

theorem gammaDualityPoly_def (α : ℝ) (k : ℕ) (x : ℝ) :
    gammaDualityPoly α k x = x ^ k * Gamma α / Gamma (α + k) := rfl

@[simp, grind =] theorem gammaDualityPoly_zero {α : ℝ} (hα : 0 < α) (x : ℝ) :
    gammaDualityPoly α 0 x = 1 := by simp [gammaDualityPoly, (Gamma_pos_of_pos hα).ne']

@[simp, grind =] theorem gammaDualityPoly_zero_right (α : ℝ) (k : ℕ) :
    gammaDualityPoly α (k + 1) 0 = 0 := by simp [gammaDualityPoly]

/-- At natural-number shape $\alpha = m + 1$,
`gammaDualityPoly (m + 1) k x = x ^ k * m! / (m + k)!`. -/
theorem gammaDualityPoly_nat_add_one (m k : ℕ) (x : ℝ) :
    gammaDualityPoly ((m : ℝ) + 1) k x =
      x ^ k * (m.factorial : ℝ) / ((m + k).factorial : ℝ) := by
  rw [gammaDualityPoly, Gamma_nat_eq_factorial, gamma_nat_succ_add]

/-- At shape $\alpha = 2$, `gammaDualityPoly 2 k x = x ^ k / (k + 1)!`. -/
theorem gammaDualityPoly_of_two (k : ℕ) (x : ℝ) :
    gammaDualityPoly 2 k x = x ^ k / ((k + 1).factorial : ℝ) := by
  have h := gammaDualityPoly_nat_add_one 1 k x
  rw [show ((1 : ℕ) : ℝ) + 1 = (2 : ℝ) by norm_num, Nat.factorial_one, Nat.cast_one,
    mul_one, add_comm 1 k] at h
  exact h

/-- Nonnegativity of `gammaDualityPoly` for positive shape and nonnegative argument. -/
theorem gammaDualityPoly_nonneg {α : ℝ} (hα : 0 < α) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ gammaDualityPoly α k x :=
  div_nonneg (mul_nonneg (pow_nonneg hx k) (Gamma_pos_of_pos hα).le)
    (Gamma_pos_of_pos (by positivity)).le

/-- Spatial scaling homogeneity of `gammaDualityPoly`. -/
theorem gammaDualityPoly_mul_scale (α : ℝ) (k : ℕ) (c x : ℝ) :
    gammaDualityPoly α k (c * x) = c ^ k * gammaDualityPoly α k x := by
  simp only [gammaDualityPoly, mul_pow]; ring

/-- Degree-raising recurrence $(\alpha + k) d_\alpha(k + 1, x) = x \, d_\alpha(k, x)$. -/
theorem gammaDualityPoly_succ_eq_mul_div {α : ℝ} (hα : 0 < α) (k : ℕ) (x : ℝ) :
    (α + k) * gammaDualityPoly α (k + 1) x = x * gammaDualityPoly α k x := by
  rw [gammaDualityPoly, gammaDualityPoly, gamma_add_succ hα k, pow_succ]
  field_simp [(by positivity : (0 : ℝ) < α + k).ne',
    (Gamma_pos_of_pos (by positivity : 0 < α + k)).ne']

/-- `gammaDualityPoly α k` is integrable against `gammaMeasure α r` for `0 < α, 0 < r`. -/
theorem integrable_gammaDualityPoly_gammaMeasure {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (k : ℕ) :
    Integrable (gammaDualityPoly α k) (gammaMeasure α r) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact ((show Integrable (fun x : ℝ ↦ x ^ k) (gammaMeasure α r) by
      simpa [rpow_natCast] using (integrable_rpow_gammaMeasure_iff hα hr (k : ℝ)).mpr (by linarith)
    ).const_mul (Gamma α / Gamma (α + k))).congr <|
    Eventually.of_forall fun _ ↦ by rw [gammaDualityPoly]; ring

/-- Exact Gamma moment identity: $\int d_\alpha(k, x)\,\mathrm{d}\mathrm{Gamma}(\alpha, r) =
r^{-k}$. -/
theorem integral_gammaDualityPoly_gammaMeasure {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (k : ℕ) :
    ∫ x, gammaDualityPoly α k x ∂gammaMeasure α r = r⁻¹ ^ k := by
  rw [show gammaDualityPoly α k = fun x ↦ (Gamma α / Gamma (α + k)) * x ^ k by
      ext; rw [gammaDualityPoly]; ring,
    integral_const_mul, integral_pow_gammaMeasure hα hr k, inv_pow]
  field_simp [(Gamma_pos_of_pos hα).ne', (Gamma_pos_of_pos (by positivity : 0 < α + k)).ne',
    (pow_pos hr k).ne']

/-- Scale-parametrized Gamma moment identity with rate $\theta^{-1}$ ($\theta > 0$). -/
theorem integral_gammaDualityPoly_gammaMeasure_inv {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (k : ℕ) :
    ∫ x, gammaDualityPoly α k x ∂gammaMeasure α θ⁻¹ = θ ^ k := by
  rw [integral_gammaDualityPoly_gammaMeasure hα (inv_pos.mpr hθ) k, inv_inv]

/-- Two-site product Gamma duality polynomial $d_\alpha^{(2)}(n, m; x, y)$. -/
def gammaDualityPoly₂ (α : ℝ) (n m : ℕ) (x y : ℝ) : ℝ :=
  gammaDualityPoly α n x * gammaDualityPoly α m y

theorem gammaDualityPoly₂_def (α : ℝ) (n m : ℕ) (x y : ℝ) :
    gammaDualityPoly₂ α n m x y = gammaDualityPoly α n x * gammaDualityPoly α m y := rfl

@[simp, grind =] theorem gammaDualityPoly₂_zero_zero {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    gammaDualityPoly₂ α 0 0 x y = 1 := by simp [gammaDualityPoly₂, hα]

/-- Nonnegativity of `gammaDualityPoly₂`. -/
theorem gammaDualityPoly₂_nonneg {α : ℝ} (hα : 0 < α) (n m : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ gammaDualityPoly₂ α n m x y :=
  mul_nonneg (gammaDualityPoly_nonneg hα n hx) (gammaDualityPoly_nonneg hα m hy)

/-- Joint scaling homogeneity of `gammaDualityPoly₂`. -/
theorem gammaDualityPoly₂_mul_scale (α : ℝ) (n m : ℕ) (c x y : ℝ) :
    gammaDualityPoly₂ α n m (c * x) (c * y) = c ^ (n + m) * gammaDualityPoly₂ α n m x y := by
  simp only [gammaDualityPoly₂, gammaDualityPoly_mul_scale, pow_add]; ring
end GammaDuality

/-! ### Negative-Binomial falling-factorial duality polynomials -/
section NegBinDuality
/-- Single-site negative-binomial duality polynomial $D_\alpha(k, n)$. -/
def negBinDualityPoly (α : ℝ) (k n : ℕ) : ℝ := (n.descFactorial k : ℝ) * Gamma α / Gamma (α + k)

theorem negBinDualityPoly_def (α : ℝ) (k n : ℕ) :
    negBinDualityPoly α k n = (n.descFactorial k : ℝ) * Gamma α / Gamma (α + k) := rfl

@[simp, grind =] theorem negBinDualityPoly_zero_left {α : ℝ} (hα : 0 < α) (n : ℕ) :
    negBinDualityPoly α 0 n = 1 := by simp [negBinDualityPoly, (Gamma_pos_of_pos hα).ne']

@[simp, grind =] theorem negBinDualityPoly_eq_zero_of_lt (α : ℝ) {k n : ℕ} (h : n < k) :
    negBinDualityPoly α k n = 0 := by
  simp [negBinDualityPoly, Nat.descFactorial_eq_zero_iff_lt.mpr h]

/-- Factorial-quotient representation of `negBinDualityPoly α k n` when `k ≤ n`. -/
theorem negBinDualityPoly_eq_factorial_div (α : ℝ) {k n : ℕ} (h : k ≤ n) :
    negBinDualityPoly α k n =
      (n.factorial : ℝ) / ((n - k).factorial : ℝ) * (Gamma α / Gamma (α + k)) := by
  have hfac : ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  rw [negBinDualityPoly, show (n.descFactorial k : ℝ) = n.factorial / (n - k).factorial from
    eq_div_of_mul_eq (by positivity) (by linarith)]; ring

/-- Nonnegativity of `negBinDualityPoly` for positive shape `α`. -/
theorem negBinDualityPoly_nonneg {α : ℝ} (hα : 0 < α) (k n : ℕ) : 0 ≤ negBinDualityPoly α k n :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Gamma_pos_of_pos hα).le)
    (Gamma_pos_of_pos (by positivity)).le

/-- Two-site product negative-binomial duality polynomial $D_\alpha^{(2)}(k, l; n, m)$. -/
def negBinDualityPoly₂ (α : ℝ) (k l n m : ℕ) : ℝ :=
  negBinDualityPoly α k n * negBinDualityPoly α l m

theorem negBinDualityPoly₂_def (α : ℝ) (k l n m : ℕ) :
    negBinDualityPoly₂ α k l n m = negBinDualityPoly α k n * negBinDualityPoly α l m := rfl

@[simp, grind =] theorem negBinDualityPoly₂_zero_left {α : ℝ} (hα : 0 < α) (n m : ℕ) :
    negBinDualityPoly₂ α 0 0 n m = 1 := by simp [negBinDualityPoly₂, hα]

@[simp, grind =] theorem negBinDualityPoly₂_eq_zero_of_lt_left (α : ℝ) {k l n m : ℕ}
    (h : n < k) : negBinDualityPoly₂ α k l n m = 0 := by simp [negBinDualityPoly₂, h]

@[simp, grind =] theorem negBinDualityPoly₂_eq_zero_of_lt_right (α : ℝ) {k l n m : ℕ}
    (h : m < l) : negBinDualityPoly₂ α k l n m = 0 := by simp [negBinDualityPoly₂, h]

/-- Nonnegativity of `negBinDualityPoly₂`. -/
theorem negBinDualityPoly₂_nonneg {α : ℝ} (hα : 0 < α) (k l n m : ℕ) :
    0 ≤ negBinDualityPoly₂ α k l n m :=
  mul_nonneg (negBinDualityPoly_nonneg hα k n) (negBinDualityPoly_nonneg hα l m)

private lemma negBinWeight_ne_top {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    negativeBinomialWeight r p k ≠ ⊤ := by
  let _ := isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  rw [← negativeBinomialMeasure_singleton hr hp hp1]; exact measure_ne_top _ _

/-- Exact negative-binomial moment series (`HasSum` form) for `0 < α` and `0 ≤ θ < 1`. -/
theorem hasSum_negBinDualityPoly_mul_negativeBinomialWeightReal {α θ : ℝ} (hα : 0 < α)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ negBinDualityPoly α k n * negativeBinomialWeightReal α (1 - θ) n)
      ((θ / (1 - θ)) ^ k) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁; have hαk : 0 < α + k := by positivity
  have hb := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := α + k)
    (abs_lt.mpr ⟨by linarith, hθ₁⟩)).mul_left ((1 - θ) ^ (α + k))
  rw [show (1 - θ) ^ (α + k) * (1 / (1 - θ) ^ (α + k)) = 1 by
    field_simp [(rpow_pos_of_pos h1θ (α + k)).ne']] at hb
  have hw1 : HasSum (fun m : ℕ ↦ negativeBinomialWeightReal (α + k) (1 - θ) m) 1 :=
    hb.congr_fun fun m ↦ by
      rw [negativeBinomialWeightReal_eq_coeff hαk.le m, show 1 - (1 - θ) = θ by ring]
      change (Ring.multichoose (α + k) m : ℝ) * (1 - θ) ^ (α + k) * θ ^ m =
        (1 - θ) ^ (α + k) * ((Ring.multichoose (α + k) m : ℝ) * θ ^ m); ring
  have h1 := hw1.mul_left ((θ / (1 - θ)) ^ k); rw [mul_one] at h1; rw [← hasSum_nat_add_iff' k]
  have hfin : ∑ i ∈ Finset.range k,
      negBinDualityPoly α k i * negativeBinomialWeightReal α (1 - θ) i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_range.mp hi]
  rw [hfin, sub_zero]
  refine h1.congr_fun fun m ↦ ?_
  have hrpow : (1 - θ).rpow (α + (k : ℝ)) = (1 - θ).rpow α * (1 - θ) ^ k := by
    change (1 - θ) ^ (α + (k : ℝ)) = (1 - θ) ^ α * (1 - θ) ^ k
    rw [rpow_add h1θ, rpow_natCast]
  rw [negBinDualityPoly_eq_factorial_div α (Nat.le_add_left k m), Nat.add_sub_cancel,
    negativeBinomialWeightReal_eq_gamma hα.ne' (m + k),
    negativeBinomialWeightReal_eq_gamma hαk.ne' m, hrpow, show 1 - (1 - θ) = θ by ring,
    show ((m + k : ℕ) : ℝ) + α = (m : ℝ) + (α + (k : ℝ)) by push_cast; ring, pow_add, div_pow]
  field_simp [(Gamma_pos_of_pos hα).ne', (Gamma_pos_of_pos hαk).ne',
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), (pow_pos h1θ k).ne']

/-- Exact negative-binomial moment identity (`tsum` form). -/
theorem tsum_negBinDualityPoly_mul_negativeBinomialWeightReal {α θ : ℝ} (hα : 0 < α)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (k : ℕ) :
    ∑' n : ℕ, negBinDualityPoly α k n * negativeBinomialWeightReal α (1 - θ) n =
      (θ / (1 - θ)) ^ k :=
  (hasSum_negBinDualityPoly_mul_negativeBinomialWeightReal hα hθ₀ hθ₁ k).tsum_eq

/-- `negBinDualityPoly α k` is integrable under `negativeBinomialMeasure α (1 - θ)`. -/
theorem integrable_negBinDualityPoly_negativeBinomialMeasure {α θ : ℝ} (hα : 0 < α)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (k : ℕ) :
    Integrable (negBinDualityPoly α k) (negativeBinomialMeasure α (1 - θ)) := by
  have hp : 0 < 1 - θ := sub_pos.mpr hθ₁; have hp1 : 1 - θ ≤ 1 := by linarith
  rw [negativeBinomialMeasure_eq_sum_dirac hα.le hp hp1,
    integrable_sum_dirac_iff (negBinWeight_ne_top hα.le hp hp1)]
  simp_rw [negativeBinomialWeight_toReal hα.le hp.le hp1, norm_eq_abs]
  exact (hasSum_negBinDualityPoly_mul_negativeBinomialWeightReal hα hθ₀ hθ₁ k).summable.congr
    fun n ↦ by rw [abs_of_nonneg (negBinDualityPoly_nonneg hα k n), mul_comm]

/-- Exact negative-binomial moment identity as a Bochner integral. -/
theorem integral_negBinDualityPoly_negativeBinomialMeasure {α θ : ℝ} (hα : 0 < α)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (k : ℕ) :
    ∫ n, negBinDualityPoly α k n ∂negativeBinomialMeasure α (1 - θ) = (θ / (1 - θ)) ^ k := by
  have hp : 0 < 1 - θ := sub_pos.mpr hθ₁; have hp1 : 1 - θ ≤ 1 := by linarith
  rw [negativeBinomialMeasure_eq_sum_dirac hα.le hp hp1,
    integral_sum_dirac (negBinWeight_ne_top hα.le hp hp1),
    ← tsum_negBinDualityPoly_mul_negativeBinomialWeightReal hα hθ₀ hθ₁ k]
  congr with n; simp only [smul_eq_mul, negativeBinomialWeight_toReal hα.le hp.le hp1, mul_comm]

/-- Continuum scaling limit $D_\alpha(k, \lfloor N x \rfloor) / N^k \to d_\alpha(k, x)$. -/
theorem tendsto_negBinDualityPoly_floor_div_pow (α : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ ↦ negBinDualityPoly α k ⌊(N : ℝ) * x⌋₊ / (N : ℝ) ^ k)
      atTop (𝓝 (gammaDualityPoly α k x)) := by
  have hdesc : Tendsto (fun N : ℕ ↦ (⌊(N : ℝ) * x⌋₊.descFactorial k : ℝ) / (N : ℝ) ^ k)
      atTop (𝓝 (x ^ k)) := by
    rcases hx.eq_or_lt with rfl | hxpos
    · cases k <;> simp
    · have hsub (c : ℝ) : Tendsto (fun N : ℕ ↦ x - c / (N : ℝ)) atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).sub
          ((tendsto_const_nhds (x := c)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hfac (i : ℕ) :
          Tendsto (fun N : ℕ ↦ ((⌊(N : ℝ) * x⌋₊ : ℝ) - i) / (N : ℝ)) atTop (𝓝 x) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hsub (1 + i)) (hsub i) ?_ ?_ <;>
          filter_upwards [eventually_ge_atTop 1] with N hN <;>
          have hNp : (0 : ℝ) < N := by positivity
        · rw [show x - (1 + (i : ℝ)) / N = ((N : ℝ) * x - (1 + i)) / N by field_simp [hNp.ne']]
          exact div_le_div_of_nonneg_right
            (by linarith [Nat.lt_floor_add_one ((N : ℝ) * x)]) hNp.le
        · rw [show x - (i : ℝ) / N = ((N : ℝ) * x - i) / N by field_simp [hNp.ne']]
          exact div_le_div_of_nonneg_right
            (by linarith [Nat.floor_le (mul_nonneg hNp.le hxpos.le)]) hNp.le
      have hlim : Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range k,
          (((⌊(N : ℝ) * x⌋₊ : ℝ) - i) / (N : ℝ))) atTop (𝓝 (x ^ k)) := by
        induction k with
        | zero => simp
        | succ m ih => simpa only [Finset.prod_range_succ, pow_succ] using ih.mul (hfac m)
      obtain ⟨M, hM⟩ := exists_nat_gt ((k : ℝ) / x)
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (max M 1)] with N hN
      have hfl : k ≤ ⌊(N : ℝ) * x⌋₊ := Nat.le_floor ((div_lt_iff₀ hxpos).mp (lt_of_lt_of_le hM
        (by exact_mod_cast le_trans (le_max_left _ _) hN))).le
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      congr 1; exact Finset.prod_congr rfl fun i hi ↦
        (Nat.cast_sub (le_trans (Finset.mem_range.mp hi).le hfl)).symm
  have h := hdesc.mul_const (Gamma α / Gamma (α + k))
  rw [show x ^ k * (Gamma α / Gamma (α + k)) = gammaDualityPoly α k x by
    rw [gammaDualityPoly]; ring] at h
  exact h.congr fun _ ↦ by rw [negBinDualityPoly]; ring

/-- Two-site continuum scaling limit of `negBinDualityPoly₂` to `gammaDualityPoly₂`. -/
theorem tendsto_negBinDualityPoly₂_floor_div_pow (α : ℝ) (k l : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun N : ℕ ↦ negBinDualityPoly₂ α k l ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊ /
        (N : ℝ) ^ (k + l)) atTop (𝓝 (gammaDualityPoly₂ α k l x y)) :=
  ((tendsto_negBinDualityPoly_floor_div_pow α k hx).mul
    (tendsto_negBinDualityPoly_floor_div_pow α l hy)).congr fun _ ↦ by
      rw [negBinDualityPoly₂, pow_add, mul_div_mul_comm]
end NegBinDuality

/-! ### Discrete left $\mathfrak{su}(1,1)$ representation on `ℕ → ℝ` -/
section DiscreteSU11
/-- Discrete raising operator $(K^+ f)(n) = (\alpha + n) f(n + 1)$. -/
def discreteSU11Raise (α : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ := (α + n) * f (n + 1)

/-- Discrete lowering operator $(K^- f)(n) = n f(n - 1)$. -/
def discreteSU11Lower (f : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ) * f (n - 1)

/-- Discrete diagonal operator $(K^0 f)(n) = (\alpha / 2 + n) f(n)$. -/
def discreteSU11Diag (α : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ := (α / 2 + n) * f n
section
variable (α : ℝ) (f : ℕ → ℝ) (n : ℕ)
theorem discreteSU11Raise_def : discreteSU11Raise α f n = (α + n) * f (n + 1) := rfl

theorem discreteSU11Lower_def : discreteSU11Lower f n = (n : ℝ) * f (n - 1) := rfl

theorem discreteSU11Diag_def : discreteSU11Diag α f n = (α / 2 + n) * f n := rfl

@[simp, grind =] theorem discreteSU11Lower_zero : discreteSU11Lower f 0 = 0 := by
  simp [discreteSU11Lower]

@[simp, grind =] theorem discreteSU11Lower_succ :
    discreteSU11Lower f (n + 1) = ((n + 1 : ℕ) : ℝ) * f n := by simp [discreteSU11Lower]
end
/-- `discreteSU11Raise α` as an `ℝ`-linear endomorphism of `ℕ → ℝ`. -/
def discreteSU11RaiseLM (α : ℝ) : Module.End ℝ (ℕ → ℝ) :=
  { toFun := discreteSU11Raise α, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..,
    map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm .. }

/-- `discreteSU11Lower` as an `ℝ`-linear endomorphism of `ℕ → ℝ`. -/
def discreteSU11LowerLM : Module.End ℝ (ℕ → ℝ) :=
  { toFun := discreteSU11Lower, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..,
    map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm .. }

/-- `discreteSU11Diag α` as an `ℝ`-linear endomorphism of `ℕ → ℝ`. -/
def discreteSU11DiagLM (α : ℝ) : Module.End ℝ (ℕ → ℝ) :=
  { toFun := discreteSU11Diag α, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..,
    map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm .. }
section
variable (α : ℝ) (f : ℕ → ℝ)
@[simp, grind =] theorem discreteSU11RaiseLM_apply :
    discreteSU11RaiseLM α f = discreteSU11Raise α f := rfl

@[simp, grind =] theorem discreteSU11LowerLM_apply :
    discreteSU11LowerLM f = discreteSU11Lower f := rfl

@[simp, grind =] theorem discreteSU11DiagLM_apply :
    discreteSU11DiagLM α f = discreteSU11Diag α f := rfl
end
/-- Pointwise commutator $[K^+, K^-] = 2 K^0$. -/
theorem discreteSU11Raise_discreteSU11Lower_sub (α : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    discreteSU11Raise α (discreteSU11Lower f) n - discreteSU11Lower (discreteSU11Raise α f) n =
      2 * discreteSU11Diag α f n := by
  cases n <;> simp only [discreteSU11Raise, discreteSU11Lower, discreteSU11Diag,
    Nat.add_sub_cancel] <;> push_cast <;> ring

/-- Pointwise commutator $[K^+, K^0] = K^+$. -/
theorem discreteSU11Raise_discreteSU11Diag_sub (α : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    discreteSU11Raise α (discreteSU11Diag α f) n -
      discreteSU11Diag α (discreteSU11Raise α f) n = discreteSU11Raise α f n := by
  simp only [discreteSU11Raise, discreteSU11Diag]; push_cast; ring

/-- Pointwise commutator $[K^-, K^0] = -K^-$. -/
theorem discreteSU11Lower_discreteSU11Diag_sub (α : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    discreteSU11Lower (discreteSU11Diag α f) n - discreteSU11Diag α (discreteSU11Lower f) n =
      -discreteSU11Lower f n := by cases n <;> simp [discreteSU11Lower, discreteSU11Diag]; ring

/-- Endomorphism commutator $[K^+, K^-] = 2 \cdot K^0$. -/
theorem discreteSU11RaiseLM_comm_lowerLM (α : ℝ) :
    discreteSU11RaiseLM α * discreteSU11LowerLM -
      discreteSU11LowerLM * discreteSU11RaiseLM α = (2 : ℝ) • discreteSU11DiagLM α := by
  ext f n; exact discreteSU11Raise_discreteSU11Lower_sub α f n

/-- Endomorphism commutator $[K^+, K^0] = K^+$. -/
theorem discreteSU11RaiseLM_comm_diagLM (α : ℝ) :
    discreteSU11RaiseLM α * discreteSU11DiagLM α -
      discreteSU11DiagLM α * discreteSU11RaiseLM α = discreteSU11RaiseLM α := by
  ext f n; exact discreteSU11Raise_discreteSU11Diag_sub α f n

/-- Endomorphism commutator $[K^-, K^0] = -K^-$. -/
theorem discreteSU11LowerLM_comm_diagLM (α : ℝ) :
    discreteSU11LowerLM * discreteSU11DiagLM α -
      discreteSU11DiagLM α * discreteSU11LowerLM = -discreteSU11LowerLM := by
  ext f n; exact discreteSU11Lower_discreteSU11Diag_sub α f n

/-- Exact $r$-fold iterate of `discreteSU11Raise α` when $\alpha + n > 0$. -/
theorem discreteSU11Raise_iterate {α : ℝ} (f : ℕ → ℝ) (r n : ℕ) (hn : 0 < α + n) :
    (discreteSU11Raise α)^[r] f n = (Gamma (α + n + r) / Gamma (α + n)) * f (n + r) := by
  induction r generalizing n hn with
  | zero => simp [div_self (Gamma_pos_of_pos hn).ne']
  | succ r ih =>
    rw [Function.iterate_succ_apply', discreteSU11Raise, ih (n + 1) (by push_cast; linarith),
      show α + ((n + 1 : ℕ) : ℝ) = (α + n) + 1 by push_cast; ring, Gamma_add_one hn.ne',
      show (α + n) + 1 + r = α + n + ((r + 1 : ℕ) : ℝ) by push_cast; ring,
      show n + 1 + r = n + (r + 1) by omega]
    field_simp [hn.ne', (Gamma_pos_of_pos hn).ne']

/-- Constant scalar multiplication commutes with `(discreteSU11Raise α)^[r]`. -/
theorem discreteSU11Raise_iterate_const_mul (α c : ℝ) (f : ℕ → ℝ) (r n : ℕ) :
    (discreteSU11Raise α)^[r] (fun k ↦ c * f k) n = c * (discreteSU11Raise α)^[r] f n := by
  induction r generalizing n with
  | zero => simp
  | succ r ih => simp only [Function.iterate_succ_apply', discreteSU11Raise, ih]; ring
end DiscreteSU11

/-! ### Continuous right $\mathfrak{su}(1,1)$ representation on `ℝ → ℝ` -/
section ContinuousSU11
/-- Continuous raising operator $(\mathcal{K}^+ f)(x) = x f(x)$. -/
def contSU11Raise (f : ℝ → ℝ) (x : ℝ) : ℝ := x * f x

/-- Continuous lowering operator $(\mathcal{K}^- f)(x) = x f''(x) + \alpha f'(x)$. -/
def contSU11Lower (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv (deriv f) x + α * deriv f x

/-- Continuous diagonal operator $(\mathcal{K}^0 f)(x) = x f'(x) + (\alpha / 2) f(x)$. -/
def contSU11Diag (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv f x + (α / 2) * f x
section
variable (α : ℝ) (f : ℝ → ℝ) (x : ℝ)
theorem contSU11Raise_def : contSU11Raise f x = x * f x := rfl

theorem contSU11Lower_def : contSU11Lower α f x = x * deriv (deriv f) x + α * deriv f x := rfl

theorem contSU11Diag_def : contSU11Diag α f x = x * deriv f x + (α / 2) * f x := rfl
end

private lemma hasDerivAt_id_mul {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y : ℝ ↦ y * f y) (f x + x * deriv f x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ y * f y) (1 * f x + x * deriv f x) x :=
    (hasDerivAt_id x).mul hf.hasDerivAt
  simpa using h

/-- Continuous commutator $[\mathcal{K}^+, \mathcal{K}^0] = -\mathcal{K}^+$. -/
theorem contSU11Raise_contSU11Diag_sub (α : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    contSU11Raise (contSU11Diag α f) x - contSU11Diag α (contSU11Raise f) x =
      -contSU11Raise f x := by
  change x * (x * deriv f x + α / 2 * f x) -
    (x * deriv (fun y : ℝ ↦ y * f y) x + α / 2 * (x * f x)) = -(x * f x)
  rw [(hasDerivAt_id_mul hf).deriv]; ring

/-- Continuous commutator $[\mathcal{K}^+, \mathcal{K}^-] = -2 \mathcal{K}^0$ on
`ContDiff ℝ 2 f`. -/
theorem contSU11Raise_contSU11Lower_sub (α : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    contSU11Raise (contSU11Lower α f) x - contSU11Lower α (contSU11Raise f) x =
      -2 * contSU11Diag α f x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    ((show ContDiff ℝ (1 + 1) f from hf).deriv').differentiable (by norm_num)
  have hd1 : deriv (contSU11Raise f) = fun y ↦ f y + y * deriv f y :=
    funext fun y ↦ (hasDerivAt_id_mul (hf1 y)).deriv
  have hd2 : HasDerivAt (fun y ↦ f y + y * deriv f y)
      (deriv f x + (deriv f x + x * deriv (deriv f) x)) x :=
    (hf1 x).hasDerivAt.add (hasDerivAt_id_mul (hf2 x))
  rw [contSU11Raise, contSU11Lower, contSU11Lower, contSU11Diag, hd1, hd2.deriv]; ring

/-- Continuous commutator $[\mathcal{K}^-, \mathcal{K}^0] = \mathcal{K}^-$ on
`ContDiff ℝ 3 f`. -/
theorem contSU11Lower_contSU11Diag_sub (α : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    contSU11Lower α (contSU11Diag α f) x - contSU11Diag α (contSU11Lower α f) x =
      contSU11Lower α f x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hc1 : ContDiff ℝ 2 (deriv f) := (show ContDiff ℝ (2 + 1) f from hf).deriv'
  have hf2 : Differentiable ℝ (deriv f) := hc1.differentiable (by norm_num)
  have hf3 : Differentiable ℝ (deriv (deriv f)) :=
    ((show ContDiff ℝ (1 + 1) (deriv f) from hc1).deriv').differentiable (by norm_num)
  have hd_diag : deriv (contSU11Diag α f) =
      fun y ↦ (deriv f y + y * deriv (deriv f) y) + (α / 2) * deriv f y := funext fun y ↦
    (((hasDerivAt_id_mul (hf2 y)).add ((hf1 y).hasDerivAt.const_mul (α / 2)) :
      HasDerivAt (fun z ↦ z * deriv f z + (α / 2) * f z) _ y)).deriv
  have hd2 : HasDerivAt (deriv (contSU11Diag α f))
      ((deriv (deriv f) x + (deriv (deriv f) x + x * deriv (deriv (deriv f)) x)) +
        (α / 2) * deriv (deriv f) x) x := by
    rw [hd_diag]; exact ((hf2 x).hasDerivAt.add (hasDerivAt_id_mul (hf3 x))).add
      ((hf2 x).hasDerivAt.const_mul (α / 2))
  have hd_low : HasDerivAt (contSU11Lower α f)
      ((deriv (deriv f) x + x * deriv (deriv (deriv f)) x) + α * deriv (deriv f) x) x :=
    (hasDerivAt_id_mul (hf3 x)).add ((hf2 x).hasDerivAt.const_mul α)
  change (x * deriv (deriv (contSU11Diag α f)) x + α * deriv (contSU11Diag α f) x) -
    (x * deriv (contSU11Lower α f) x + α / 2 * (x * deriv (deriv f) x + α * deriv f x)) =
    x * deriv (deriv f) x + α * deriv f x
  rw [hd2.deriv, hd_low.deriv, hd_diag]; ring

private lemma deriv_gammaDualityPoly (α : ℝ) (n : ℕ) (x : ℝ) :
    deriv (gammaDualityPoly α n) x = (n : ℝ) * x ^ (n - 1) * (Gamma α / Gamma (α + n)) := by
  rw [show gammaDualityPoly α n = fun y : ℝ ↦ y ^ n * (Gamma α / Gamma (α + n)) by
      ext; rw [gammaDualityPoly]; ring,
    deriv_mul_const_field, (hasDerivAt_pow n x).deriv]

private lemma deriv_deriv_gammaDualityPoly (α : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (gammaDualityPoly α n)) x =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ (n - 2) * (Gamma α / Gamma (α + n)) := by
  rw [show deriv (gammaDualityPoly α n) =
        fun y : ℝ ↦ (n : ℝ) * (y ^ (n - 1) * (Gamma α / Gamma (α + n))) by
      ext; rw [deriv_gammaDualityPoly]; ring,
    deriv_const_mul_field, deriv_mul_const_field, (hasDerivAt_pow (n - 1) x).deriv,
    show n - 1 - 1 = n - 2 by omega]; ring

/-- Single-site raising intertwining on `gammaDualityPoly`. -/
theorem contSU11Raise_gammaDualityPoly {α : ℝ} (hα : 0 < α) (n : ℕ) (x : ℝ) :
    contSU11Raise (gammaDualityPoly α n) x =
      discreteSU11Raise α (fun k ↦ gammaDualityPoly α k x) n := by
  rw [contSU11Raise, discreteSU11Raise, gammaDualityPoly_succ_eq_mul_div hα n x]

/-- Single-site lowering intertwining on `gammaDualityPoly`. -/
theorem contSU11Lower_gammaDualityPoly {α : ℝ} (hα : 0 < α) (n : ℕ) (x : ℝ) :
    contSU11Lower α (gammaDualityPoly α n) x =
      discreteSU11Lower (fun k ↦ gammaDualityPoly α k x) n := by
  cases n with
  | zero => simp [contSU11Lower, deriv_deriv_gammaDualityPoly, deriv_gammaDualityPoly]
  | succ m =>
    rw [contSU11Lower, discreteSU11Lower_succ, deriv_deriv_gammaDualityPoly,
      deriv_gammaDualityPoly, gammaDualityPoly, gamma_add_succ hα m,
      show m + 1 - 2 = m - 1 by omega]; simp only [Nat.add_sub_cancel]
    have hxpow : x * ((m : ℝ) * x ^ (m - 1)) = (m : ℝ) * x ^ m := by
      cases m <;> [simp; (simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring)]
    rw [show x * (((m + 1 : ℕ) : ℝ) * (m : ℝ) * x ^ (m - 1) *
        (Gamma α / ((α + m) * Gamma (α + m)))) =
      ((m + 1 : ℕ) : ℝ) * (x * ((m : ℝ) * x ^ (m - 1))) *
        (Gamma α / ((α + m) * Gamma (α + m))) by ring, hxpow]
    field_simp [(by positivity : 0 < α + m).ne',
      (Gamma_pos_of_pos (by positivity : 0 < α + m)).ne']; ring

/-- Single-site diagonal intertwining on `gammaDualityPoly`. -/
theorem contSU11Diag_gammaDualityPoly (α : ℝ) (n : ℕ) (x : ℝ) :
    contSU11Diag α (gammaDualityPoly α n) x =
      discreteSU11Diag α (fun k ↦ gammaDualityPoly α k x) n := by
  rw [contSU11Diag, discreteSU11Diag, deriv_gammaDualityPoly, gammaDualityPoly]
  cases n <;> [simp; (simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring)]
end ContinuousSU11

/-! ### Two-site coproduct operators and associative subalgebra -/
section TwoSiteCoproduct
/-- First-site discrete raising operator $K_1^+$. -/
def discreteSU11Raise₁ (α : ℝ) (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := (α + p.1) * f (p.1 + 1, p.2)

/-- Second-site discrete raising operator $K_2^+$. -/
def discreteSU11Raise₂ (α : ℝ) (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := (α + p.2) * f (p.1, p.2 + 1)

/-- Two-site discrete coproduct raising operator $\Delta(K^+) = K_1^+ + K_2^+$. -/
def discreteSU11CoprodRaise (α : ℝ) (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  discreteSU11Raise₁ α f p + discreteSU11Raise₂ α f p

/-- First-site discrete lowering operator $K_1^-$. -/
def discreteSU11Lower₁ (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) * f (p.1 - 1, p.2)

/-- Second-site discrete lowering operator $K_2^-$. -/
def discreteSU11Lower₂ (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) * f (p.1, p.2 - 1)

/-- Two-site discrete coproduct lowering operator $\Delta(K^-) = K_1^- + K_2^-$. -/
def discreteSU11CoprodLower (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  discreteSU11Lower₁ f p + discreteSU11Lower₂ f p

/-- First-site discrete diagonal operator $K_1^0$. -/
def discreteSU11Diag₁ (α : ℝ) (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := (α / 2 + p.1) * f p

/-- Second-site discrete diagonal operator $K_2^0$. -/
def discreteSU11Diag₂ (α : ℝ) (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := (α / 2 + p.2) * f p

/-- Two-site discrete coproduct diagonal operator $\Delta(K^0) = K_1^0 + K_2^0$. -/
def discreteSU11CoprodDiag (α : ℝ) (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  discreteSU11Diag₁ α f p + discreteSU11Diag₂ α f p
section
variable (α : ℝ) (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ)
theorem discreteSU11Raise₁_def : discreteSU11Raise₁ α f p = (α + p.1) * f (p.1 + 1, p.2) := rfl

theorem discreteSU11Raise₂_def : discreteSU11Raise₂ α f p = (α + p.2) * f (p.1, p.2 + 1) := rfl

theorem discreteSU11CoprodRaise_def :
    discreteSU11CoprodRaise α f p = discreteSU11Raise₁ α f p + discreteSU11Raise₂ α f p := rfl

theorem discreteSU11Lower₁_def : discreteSU11Lower₁ f p = (p.1 : ℝ) * f (p.1 - 1, p.2) := rfl

theorem discreteSU11Lower₂_def : discreteSU11Lower₂ f p = (p.2 : ℝ) * f (p.1, p.2 - 1) := rfl

theorem discreteSU11CoprodLower_def :
    discreteSU11CoprodLower f p = discreteSU11Lower₁ f p + discreteSU11Lower₂ f p := rfl

theorem discreteSU11Diag₁_def : discreteSU11Diag₁ α f p = (α / 2 + p.1) * f p := rfl

theorem discreteSU11Diag₂_def : discreteSU11Diag₂ α f p = (α / 2 + p.2) * f p := rfl

theorem discreteSU11CoprodDiag_def :
    discreteSU11CoprodDiag α f p = discreteSU11Diag₁ α f p + discreteSU11Diag₂ α f p := rfl

/-- Closed formula $(\Delta(K^0) f)(n, m) = (\alpha + n + m) f(n, m)$. -/
theorem discreteSU11CoprodDiag_eq : discreteSU11CoprodDiag α f p = (α + p.1 + p.2) * f p := by
  simp only [discreteSU11CoprodDiag, discreteSU11Diag₁, discreteSU11Diag₂]; ring
end
/-- `discreteSU11Raise₁ α` as a linear endomorphism. -/
def discreteSU11Raise₁LM (α : ℝ) : Module.End ℝ (ℕ × ℕ → ℝ) :=
  { toFun := discreteSU11Raise₁ α, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..,
    map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm .. }

/-- `discreteSU11Raise₂ α` as a linear endomorphism. -/
def discreteSU11Raise₂LM (α : ℝ) : Module.End ℝ (ℕ × ℕ → ℝ) :=
  { toFun := discreteSU11Raise₂ α, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..,
    map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm .. }

/-- `discreteSU11CoprodRaise α` as a linear endomorphism. -/
def discreteSU11CoprodRaiseLM (α : ℝ) : Module.End ℝ (ℕ × ℕ → ℝ) :=
  discreteSU11Raise₁LM α + discreteSU11Raise₂LM α

/-- `discreteSU11Lower₁` as a linear endomorphism. -/
def discreteSU11Lower₁LM : Module.End ℝ (ℕ × ℕ → ℝ) :=
  { toFun := discreteSU11Lower₁, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..,
    map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm .. }

/-- `discreteSU11Lower₂` as a linear endomorphism. -/
def discreteSU11Lower₂LM : Module.End ℝ (ℕ × ℕ → ℝ) :=
  { toFun := discreteSU11Lower₂, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..,
    map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm .. }

/-- `discreteSU11CoprodLower` as a linear endomorphism. -/
def discreteSU11CoprodLowerLM : Module.End ℝ (ℕ × ℕ → ℝ) :=
  discreteSU11Lower₁LM + discreteSU11Lower₂LM

/-- `discreteSU11Diag₁ α` as a linear endomorphism. -/
def discreteSU11Diag₁LM (α : ℝ) : Module.End ℝ (ℕ × ℕ → ℝ) :=
  { toFun := discreteSU11Diag₁ α, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..,
    map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm .. }

/-- `discreteSU11Diag₂ α` as a linear endomorphism. -/
def discreteSU11Diag₂LM (α : ℝ) : Module.End ℝ (ℕ × ℕ → ℝ) :=
  { toFun := discreteSU11Diag₂ α, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..,
    map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm .. }

/-- `discreteSU11CoprodDiag α` as a linear endomorphism. -/
def discreteSU11CoprodDiagLM (α : ℝ) : Module.End ℝ (ℕ × ℕ → ℝ) :=
  discreteSU11Diag₁LM α + discreteSU11Diag₂LM α
section
variable (α : ℝ) (f : ℕ × ℕ → ℝ)
@[simp, grind =] theorem discreteSU11Raise₁LM_apply :
    discreteSU11Raise₁LM α f = discreteSU11Raise₁ α f := rfl

@[simp, grind =] theorem discreteSU11Raise₂LM_apply :
    discreteSU11Raise₂LM α f = discreteSU11Raise₂ α f := rfl

@[simp, grind =] theorem discreteSU11CoprodRaiseLM_apply :
    discreteSU11CoprodRaiseLM α f = discreteSU11CoprodRaise α f := rfl

@[simp, grind =] theorem discreteSU11Lower₁LM_apply :
    discreteSU11Lower₁LM f = discreteSU11Lower₁ f := rfl

@[simp, grind =] theorem discreteSU11Lower₂LM_apply :
    discreteSU11Lower₂LM f = discreteSU11Lower₂ f := rfl

@[simp, grind =] theorem discreteSU11CoprodLowerLM_apply :
    discreteSU11CoprodLowerLM f = discreteSU11CoprodLower f := rfl

@[simp, grind =] theorem discreteSU11Diag₁LM_apply :
    discreteSU11Diag₁LM α f = discreteSU11Diag₁ α f := rfl

@[simp, grind =] theorem discreteSU11Diag₂LM_apply :
    discreteSU11Diag₂LM α f = discreteSU11Diag₂ α f := rfl

@[simp, grind =] theorem discreteSU11CoprodDiagLM_apply :
    discreteSU11CoprodDiagLM α f = discreteSU11CoprodDiag α f := rfl
end
/-- Site-1 and site-2 discrete raising operators commute. -/
theorem commute_discreteSU11Raise₁LM_raise₂LM (α : ℝ) :
    Commute (discreteSU11Raise₁LM α) (discreteSU11Raise₂LM α) := by
  ext f ⟨n, m⟩; simp only [mul_apply_eq_comp, discreteSU11Raise₁LM_apply,
    discreteSU11Raise₂LM_apply, discreteSU11Raise₁, discreteSU11Raise₂]; ring

/-- Coproduct commutator $[\Delta(K^+), \Delta(K^-)] = 2 \cdot \Delta(K^0)$. -/
theorem discreteSU11CoprodRaiseLM_comm_lowerLM (α : ℝ) :
    discreteSU11CoprodRaiseLM α * discreteSU11CoprodLowerLM -
      discreteSU11CoprodLowerLM * discreteSU11CoprodRaiseLM α =
      (2 : ℝ) • discreteSU11CoprodDiagLM α := by
  ext f ⟨n, m⟩; simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    discreteSU11CoprodRaiseLM_apply, discreteSU11CoprodLowerLM_apply,
    discreteSU11CoprodDiagLM_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    discreteSU11CoprodRaise, discreteSU11Raise₁, discreteSU11Raise₂,
    discreteSU11CoprodLower, discreteSU11Lower₁, discreteSU11Lower₂, discreteSU11CoprodDiag_eq]
  cases n <;> cases m <;> simp <;> ring

/-- Coproduct commutator $[\Delta(K^+), \Delta(K^0)] = \Delta(K^+)$. -/
theorem discreteSU11CoprodRaiseLM_comm_diagLM (α : ℝ) :
    discreteSU11CoprodRaiseLM α * discreteSU11CoprodDiagLM α -
      discreteSU11CoprodDiagLM α * discreteSU11CoprodRaiseLM α = discreteSU11CoprodRaiseLM α := by
  ext f ⟨n, m⟩; simp only [LinearMap.sub_apply, mul_apply_eq_comp, discreteSU11CoprodRaiseLM_apply,
    discreteSU11CoprodDiagLM_apply, Pi.sub_apply, discreteSU11CoprodRaise,
    discreteSU11Raise₁, discreteSU11Raise₂, discreteSU11CoprodDiag_eq]; push_cast; ring

/-- Coproduct commutator $[\Delta(K^-), \Delta(K^0)] = -\Delta(K^-)$. -/
theorem discreteSU11CoprodLowerLM_comm_diagLM (α : ℝ) :
    discreteSU11CoprodLowerLM * discreteSU11CoprodDiagLM α -
      discreteSU11CoprodDiagLM α * discreteSU11CoprodLowerLM = -discreteSU11CoprodLowerLM := by
  ext f ⟨n, m⟩; simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp,
    discreteSU11CoprodLowerLM_apply, discreteSU11CoprodDiagLM_apply, Pi.sub_apply, Pi.neg_apply,
    discreteSU11CoprodLower, discreteSU11Lower₁, discreteSU11Lower₂, discreteSU11CoprodDiag_eq]
  cases n <;> cases m <;> simp <;> ring

/-- Two-site continuous coproduct raising operator $\Delta(\mathcal{K}^+)$. -/
def contSU11CoprodRaise (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  contSU11Raise (fun x ↦ f (x, p.2)) p.1 + contSU11Raise (fun y ↦ f (p.1, y)) p.2

/-- Two-site continuous coproduct lowering operator $\Delta(\mathcal{K}^-)$. -/
def contSU11CoprodLower (α : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  contSU11Lower α (fun x ↦ f (x, p.2)) p.1 + contSU11Lower α (fun y ↦ f (p.1, y)) p.2

/-- Two-site continuous coproduct diagonal operator $\Delta(\mathcal{K}^0)$. -/
def contSU11CoprodDiag (α : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  contSU11Diag α (fun x ↦ f (x, p.2)) p.1 + contSU11Diag α (fun y ↦ f (p.1, y)) p.2
section
variable (α : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
theorem contSU11CoprodRaise_def : contSU11CoprodRaise f p =
    contSU11Raise (fun x ↦ f (x, p.2)) p.1 + contSU11Raise (fun y ↦ f (p.1, y)) p.2 := rfl

theorem contSU11CoprodLower_def : contSU11CoprodLower α f p =
    contSU11Lower α (fun x ↦ f (x, p.2)) p.1 + contSU11Lower α (fun y ↦ f (p.1, y)) p.2 := rfl

theorem contSU11CoprodDiag_def : contSU11CoprodDiag α f p =
    contSU11Diag α (fun x ↦ f (x, p.2)) p.1 + contSU11Diag α (fun y ↦ f (p.1, y)) p.2 := rfl
end

private lemma deriv_mul_const_fun (f : ℝ → ℝ) (c : ℝ) :
    deriv (fun x ↦ f x * c) = fun x ↦ deriv f x * c := funext fun _ ↦ deriv_mul_const_field c

private lemma deriv_const_mul_fun (c : ℝ) (f : ℝ → ℝ) :
    deriv (fun x ↦ c * f x) = fun x ↦ c * deriv f x := funext fun _ ↦ deriv_const_mul_field c

/-- Two-site raising intertwining on `gammaDualityPoly₂`. -/
theorem contSU11CoprodRaise_gammaDualityPoly₂ {α : ℝ} (hα : 0 < α) (n m : ℕ) (x y : ℝ) :
    contSU11CoprodRaise (fun q ↦ gammaDualityPoly₂ α n m q.1 q.2) (x, y) =
      discreteSU11CoprodRaise α (fun r ↦ gammaDualityPoly₂ α r.1 r.2 x y) (n, m) := by
  have h1 := contSU11Raise_gammaDualityPoly hα n x; have h2 := contSU11Raise_gammaDualityPoly hα m y
  simp only [contSU11CoprodRaise, contSU11Raise, discreteSU11CoprodRaise, discreteSU11Raise₁,
    discreteSU11Raise₂, discreteSU11Raise, gammaDualityPoly₂] at h1 h2 ⊢
  linear_combination gammaDualityPoly α m y * h1 + gammaDualityPoly α n x * h2

/-- Two-site lowering intertwining on `gammaDualityPoly₂`. -/
theorem contSU11CoprodLower_gammaDualityPoly₂ {α : ℝ} (hα : 0 < α) (n m : ℕ) (x y : ℝ) :
    contSU11CoprodLower α (fun q ↦ gammaDualityPoly₂ α n m q.1 q.2) (x, y) =
      discreteSU11CoprodLower (fun r ↦ gammaDualityPoly₂ α r.1 r.2 x y) (n, m) := by
  have h1 := contSU11Lower_gammaDualityPoly hα n x; have h2 := contSU11Lower_gammaDualityPoly hα m y
  simp only [contSU11CoprodLower, contSU11Lower, gammaDualityPoly₂]
  rw [deriv_mul_const_fun (gammaDualityPoly α n),
    deriv_mul_const_fun (deriv (gammaDualityPoly α n)),
    deriv_const_mul_fun (gammaDualityPoly α n x), deriv_const_mul_fun (gammaDualityPoly α n x)]
  simp only [contSU11Lower, discreteSU11CoprodLower, discreteSU11Lower₁, discreteSU11Lower₂,
    discreteSU11Lower] at h1 h2 ⊢
  linear_combination gammaDualityPoly α m y * h1 + gammaDualityPoly α n x * h2

/-- Two-site diagonal intertwining on `gammaDualityPoly₂`. -/
theorem contSU11CoprodDiag_gammaDualityPoly₂ (α : ℝ) (n m : ℕ) (x y : ℝ) :
    contSU11CoprodDiag α (fun q ↦ gammaDualityPoly₂ α n m q.1 q.2) (x, y) =
      discreteSU11CoprodDiag α (fun r ↦ gammaDualityPoly₂ α r.1 r.2 x y) (n, m) := by
  have h1 := contSU11Diag_gammaDualityPoly α n x; have h2 := contSU11Diag_gammaDualityPoly α m y
  simp only [contSU11CoprodDiag, contSU11Diag, gammaDualityPoly₂]
  rw [deriv_mul_const_fun (gammaDualityPoly α n), deriv_const_mul_fun (gammaDualityPoly α n x)]
  simp only [contSU11Diag, discreteSU11CoprodDiag, discreteSU11Diag₁, discreteSU11Diag₂,
    discreteSU11Diag] at h1 h2 ⊢
  linear_combination gammaDualityPoly α m y * h1 + gammaDualityPoly α n x * h2

/-- Associative `ℝ`-subalgebra of `Module.End ℝ (ℕ × ℕ → ℝ)` generated by
$\{\Delta(K^+), \Delta(K^-), \Delta(K^0)\}$. -/
def discreteSU11CoprodSubalgebra (α : ℝ) : Subalgebra ℝ (Module.End ℝ (ℕ × ℕ → ℝ)) :=
  Algebra.adjoin ℝ
    {discreteSU11CoprodRaiseLM α, discreteSU11CoprodLowerLM, discreteSU11CoprodDiagLM α}

theorem discreteSU11CoprodSubalgebra_def (α : ℝ) :
    discreteSU11CoprodSubalgebra α = Algebra.adjoin ℝ
      {discreteSU11CoprodRaiseLM α, discreteSU11CoprodLowerLM, discreteSU11CoprodDiagLM α} := rfl

/-- Commutation closure across `discreteSU11CoprodSubalgebra α`. -/
theorem commute_of_mem_discreteSU11CoprodSubalgebra {α : ℝ} {L : Module.End ℝ (ℕ × ℕ → ℝ)}
    (hR : Commute L (discreteSU11CoprodRaiseLM α)) (hL : Commute L discreteSU11CoprodLowerLM)
    (hD : Commute L (discreteSU11CoprodDiagLM α))
    {A : Module.End ℝ (ℕ × ℕ → ℝ)} (hA : A ∈ discreteSU11CoprodSubalgebra α) : Commute L A := by
  refine Algebra.adjoin_induction (p := fun A _ ↦ Commute L A)
    (mem := fun x hx ↦ ?_) (algebraMap := fun r ↦ Algebra.commute_algebraMap_right r L)
    (add := fun _ _ _ _ hx hy ↦ hx.add_right hy) (mul := fun _ _ _ _ hx hy ↦ hx.mul_right hy) hA
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> [exact hR; exact hL; exact hD]
end TwoSiteCoproduct

/-! ### $L^2(\mathrm{NegBin}(\alpha, 1 - \theta))$ adjoint duality -/
section AdjointSymmetry
/-- Detailed-balance recurrence $(n + 1) w_{\alpha, 1-\theta}(n + 1) =
\theta (\alpha + n) w_{\alpha, 1-\theta}(n)$. -/
theorem succ_mul_negativeBinomialWeightReal {α : ℝ} (hα : 0 < α) (θ : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * negativeBinomialWeightReal α (1 - θ) (n + 1) =
      θ * (α + n) * negativeBinomialWeightReal α (1 - θ) n := by
  rw [negativeBinomialWeightReal_eq_gamma hα.ne' (n + 1),
    negativeBinomialWeightReal_eq_gamma hα.ne' n,
    show ((n + 1 : ℕ) : ℝ) + α = ((n : ℝ) + α) + 1 by push_cast; ring,
    Gamma_add_one (by positivity : 0 < (n : ℝ) + α).ne',
    show ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * n.factorial by
      exact_mod_cast Nat.factorial_succ n,
    show 1 - (1 - θ) = θ by ring, pow_succ]
  field_simp [(Gamma_pos_of_pos hα).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]; ring

private lemma finset_sum_raise_adj {α θ : ℝ} (hα : 0 < α) (hθ : θ ≠ 0)
    (f g : ℕ → ℝ) (N : ℕ) (hf : f N = 0 ∨ g (N + 1) = 0) :
    ∑ n ∈ Finset.range (N + 1),
        f n * discreteSU11Raise α g n * negativeBinomialWeightReal α (1 - θ) n =
      θ⁻¹ * ∑ n ∈ Finset.range (N + 1),
        discreteSU11Lower f n * g n * negativeBinomialWeightReal α (1 - θ) n := by
  have htop : f N * discreteSU11Raise α g N * negativeBinomialWeightReal α (1 - θ) N = 0 := by
    rw [discreteSU11Raise]; rcases hf with h | h <;> simp [h]
  rw [Finset.sum_range_succ, Finset.sum_range_succ', htop, add_zero, discreteSU11Lower_zero,
    zero_mul, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [discreteSU11Raise, discreteSU11Lower_succ]
  have h1 : f n * ((α + n) * g (n + 1)) * negativeBinomialWeightReal α (1 - θ) n =
      θ⁻¹ * (f n * g (n + 1) * (θ * (α + n) * negativeBinomialWeightReal α (1 - θ) n)) := by
    field_simp [hθ]
  rw [h1, ← succ_mul_negativeBinomialWeightReal hα θ n]; ring

/-- Single-site $L^2(\mathrm{NegBin}(\alpha, 1 - \theta))$ adjoint identity between
`discreteSU11Raise` and `discreteSU11Lower` when either `f` or `g` has finite support. -/
theorem tsum_mul_discreteSU11Raise_negativeBinomialWeightReal {α θ : ℝ} (hα : 0 < α)
    (hθ₀ : 0 < θ) (f g : ℕ → ℝ)
    (hfin : (Function.support f).Finite ∨ (Function.support g).Finite) :
    ∑' n : ℕ, f n * discreteSU11Raise α g n * negativeBinomialWeightReal α (1 - θ) n =
      θ⁻¹ * ∑' n : ℕ, discreteSU11Lower f n * g n * negativeBinomialWeightReal α (1 - θ) n := by
  classical
  have getBd {h : ℕ → ℝ} (hh : (Function.support h).Finite) : ∃ N, ∀ n, N ≤ n → h n = 0 :=
    ⟨hh.toFinset.sup id + 1, fun n hn ↦ by
      by_contra hne
      have : n ≤ hh.toFinset.sup id := Finset.le_sup (f := id) (hh.mem_toFinset.mpr hne); omega⟩
  obtain ⟨N, hN⟩ : ∃ N, (∀ n, N ≤ n → f n = 0) ∨ (∀ n, N ≤ n → g n = 0) :=
    hfin.elim (fun h ↦ (getBd h).imp fun _ ↦ Or.inl) (fun h ↦ (getBd h).imp fun _ ↦ Or.inr)
  rw [tsum_eq_sum (s := Finset.range (N + 2)) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; rw [discreteSU11Raise]
      rcases hN with h | h <;> [simp [h n (by omega)]; simp [h (n + 1) (by omega)]],
    tsum_eq_sum (s := Finset.range (N + 2)) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; rw [discreteSU11Lower]
      rcases hN with h | h <;> [simp [h (n - 1) (by omega)]; simp [h n (by omega)]]]
  exact finset_sum_raise_adj hα hθ₀.ne' f g (N + 1)
    (hN.imp (fun h ↦ h (N + 1) (by omega)) (fun h ↦ h (N + 2) (by omega)))

/-- Two-site product $L^2(\mathrm{NegBin}(\alpha, 1 - \theta)^{\otimes 2})$ adjoint identity
between `discreteSU11CoprodRaise` and `discreteSU11CoprodLower`. -/
theorem tsum_mul_discreteSU11CoprodRaise_prod_negativeBinomialWeightReal {α θ : ℝ}
    (hα : 0 < α) (hθ₀ : 0 < θ) (f g : ℕ × ℕ → ℝ)
    (hfin : (Function.support f).Finite ∨ (Function.support g).Finite) :
    ∑' p : ℕ × ℕ, f p * discreteSU11CoprodRaise α g p *
        (negativeBinomialWeightReal α (1 - θ) p.1 * negativeBinomialWeightReal α (1 - θ) p.2) =
      θ⁻¹ * ∑' p : ℕ × ℕ, discreteSU11CoprodLower f p * g p *
        (negativeBinomialWeightReal α (1 - θ) p.1 *
          negativeBinomialWeightReal α (1 - θ) p.2) := by
  classical
  let w k := negativeBinomialWeightReal α (1 - θ) k
  have getBd {h : ℕ × ℕ → ℝ} (hh : (Function.support h).Finite) :
      ∃ N, ∀ p : ℕ × ℕ, N ≤ p.1 ∨ N ≤ p.2 → h p = 0 :=
    ⟨hh.toFinset.sup (fun p ↦ max p.1 p.2) + 1, fun p hp ↦ by
      by_contra hne
      have := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) (hh.mem_toFinset.mpr hne); omega⟩
  obtain ⟨N, hN⟩ : ∃ N, (∀ p : ℕ × ℕ, N ≤ p.1 ∨ N ≤ p.2 → f p = 0) ∨
      (∀ p : ℕ × ℕ, N ≤ p.1 ∨ N ≤ p.2 → g p = 0) :=
    hfin.elim (fun h ↦ (getBd h).imp fun _ ↦ Or.inl) (fun h ↦ (getBd h).imp fun _ ↦ Or.inr)
  set M := N + 1; set S : Finset (ℕ × ℕ) := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
  have hrow (a : ℝ) (F G : ℕ → ℝ) (hbd : F M = 0 ∨ G (M + 1) = 0) :
      ∑ n ∈ Finset.range (M + 1), F n * discreteSU11Raise α G n * (w n * a) =
      θ⁻¹ * ∑ n ∈ Finset.range (M + 1), discreteSU11Lower F n * G n * (w n * a) := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, finset_sum_raise_adj hα hθ₀.ne' F G M hbd, mul_assoc, ← Finset.sum_mul]
  change ∑' p, f p * discreteSU11CoprodRaise α g p * (w p.1 * w p.2) =
    θ⁻¹ * ∑' p, discreteSU11CoprodLower f p * g p * (w p.1 * w p.2)
  rw [tsum_eq_sum (s := S) fun ⟨n, m⟩ hp ↦ by
      simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      rw [discreteSU11CoprodRaise, discreteSU11Raise₁, discreteSU11Raise₂]
      rcases hN with h | h <;> [simp [h (n, m) (by omega)];
        simp [h (n + 1, m) (by omega), h (n, m + 1) (by omega)]],
    tsum_eq_sum (s := S) fun ⟨n, m⟩ hp ↦ by
      simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      rw [discreteSU11CoprodLower, discreteSU11Lower₁, discreteSU11Lower₂]
      rcases hN with h | h <;> [simp [h (n - 1, m) (by omega), h (n, m - 1) (by omega)];
        simp [h (n, m) (by omega)]]]
  have h1 : ∑ p ∈ S, f p * discreteSU11Raise₁ α g p * (w p.1 * w p.2) =
      θ⁻¹ * ∑ p ∈ S, discreteSU11Lower₁ f p * g p * (w p.1 * w p.2) := by
    rw [Finset.sum_product_right, Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ hrow (w m) (fun n ↦ f (n, m)) (fun n ↦ g (n, m))
      (hN.imp (fun h ↦ h (M, m) (Or.inl (by omega))) (fun h ↦ h (M + 1, m) (Or.inl (by omega))))
  have h2 : ∑ p ∈ S, f p * discreteSU11Raise₂ α g p * (w p.1 * w p.2) =
      θ⁻¹ * ∑ p ∈ S, discreteSU11Lower₂ f p * g p * (w p.1 * w p.2) := by
    rw [Finset.sum_product, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by
      simpa only [mul_comm (w n), discreteSU11Raise₂, discreteSU11Raise, discreteSU11Lower₂,
        discreteSU11Lower] using hrow (w n) (fun m ↦ f (n, m)) (fun m ↦ g (n, m))
          (hN.imp (fun h ↦ h (n, M) (Or.inr (by omega))) (fun h ↦ h (n, M + 1) (Or.inr (by omega))))
  have hL : ∑ p ∈ S, f p * discreteSU11CoprodRaise α g p * (w p.1 * w p.2) =
      (∑ p ∈ S, f p * discreteSU11Raise₁ α g p * (w p.1 * w p.2)) +
      ∑ p ∈ S, f p * discreteSU11Raise₂ α g p * (w p.1 * w p.2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [discreteSU11CoprodRaise]; ring
  have hR : ∑ p ∈ S, discreteSU11CoprodLower f p * g p * (w p.1 * w p.2) =
      (∑ p ∈ S, discreteSU11Lower₁ f p * g p * (w p.1 * w p.2)) +
      ∑ p ∈ S, discreteSU11Lower₂ f p * g p * (w p.1 * w p.2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [discreteSU11CoprodLower]; ring
  rw [hL, hR, h1, h2, mul_add]

private lemma finite_support_of_box {f : ℕ × ℕ → ℝ} (K : ℕ)
    (hK : ∀ n m : ℕ, K ≤ n ∨ K ≤ m → f (n, m) = 0) : (Function.support f).Finite := by
  refine (Finset.finite_toSet (Finset.range K ×ˢ Finset.range K)).subset fun ⟨n, m⟩ hp ↦ ?_
  by_contra hnot; simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
    not_and_or, not_lt] at hnot; exact hp (hK n m hnot)

private lemma finite_support_singleton (p : ℕ × ℕ) :
    (Function.support (fun q : ℕ × ℕ ↦ if q = p then (1 : ℝ) else 0)).Finite :=
  (Set.finite_singleton p).subset fun _ hq ↦ by by_contra h; exact hq (ite_eq_right h)

private lemma apply_eq_of_shells {L : Module.End ℝ (ℕ × ℕ → ℝ)}
    (hshell : ∀ (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ),
      (∀ q : ℕ × ℕ, q.1 + q.2 = p.1 + p.2 → f q = 0) → L f p = 0)
    {f g : ℕ × ℕ → ℝ} {p : ℕ × ℕ}
    (heq : ∀ q : ℕ × ℕ, q.1 + q.2 = p.1 + p.2 → f q = g q) : L f p = L g p := by
  have hsub := hshell (f - g) p fun q hq ↦ sub_eq_zero.mpr (heq q hq)
  rw [map_sub, Pi.sub_apply] at hsub; exact sub_eq_zero.mp hsub

/-- Any shell-preserving linear operator `L` commutes with $\Delta(K^0)$. -/
theorem commute_discreteSU11CoprodDiagLM_of_preserves_shells (α : ℝ)
    {L : Module.End ℝ (ℕ × ℕ → ℝ)}
    (hshell : ∀ (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ),
      (∀ q : ℕ × ℕ, q.1 + q.2 = p.1 + p.2 → f q = 0) → L f p = 0) :
    Commute L (discreteSU11CoprodDiagLM α) := by
  ext f p; simp only [mul_apply_eq_comp, discreteSU11CoprodDiagLM_apply, discreteSU11CoprodDiag_eq]
  rw [apply_eq_of_shells hshell (g := (α + p.1 + p.2) • f) fun q hq ↦ by
      have : (q.1 : ℝ) + q.2 = (p.1 : ℝ) + p.2 := by exact_mod_cast hq
      rw [discreteSU11CoprodDiag_eq, Pi.smul_apply, smul_eq_mul,
        show α + q.1 + q.2 = α + p.1 + p.2 by linarith],
    map_smul, Pi.smul_apply, smul_eq_mul]
end AdjointSymmetry

/-! ### Cheap diagonal self-duality & exponential raising -/
section CheapDualityAndTransfer
/-- Single-site cheap diagonal self-duality kernel. -/
def cheapNegBinDuality (α : ℝ) (k n : ℕ) : ℝ :=
  if k = n then (n.factorial : ℝ) * Gamma α / Gamma (α + n) else 0

theorem cheapNegBinDuality_def (α : ℝ) (k n : ℕ) : cheapNegBinDuality α k n =
    if k = n then (n.factorial : ℝ) * Gamma α / Gamma (α + n) else 0 := rfl

@[simp, grind =] theorem cheapNegBinDuality_self (α : ℝ) (n : ℕ) :
    cheapNegBinDuality α n n = (n.factorial : ℝ) * Gamma α / Gamma (α + n) := by
  simp [cheapNegBinDuality]

@[simp, grind =] theorem cheapNegBinDuality_of_ne (α : ℝ) {k n : ℕ} (h : k ≠ n) :
    cheapNegBinDuality α k n = 0 := by simp [cheapNegBinDuality, h]

/-- Symmetry of `cheapNegBinDuality` in `(k, n)`. -/
theorem cheapNegBinDuality_symm (α : ℝ) (k n : ℕ) :
    cheapNegBinDuality α k n = cheapNegBinDuality α n k := by
  by_cases h : k = n <;> [(subst h; rfl); simp [h, Ne.symm h]]

/-- Two-site product cheap diagonal self-duality kernel. -/
def cheapNegBinDuality₂ (α : ℝ) (k l n m : ℕ) : ℝ :=
  cheapNegBinDuality α k n * cheapNegBinDuality α l m

theorem cheapNegBinDuality₂_def (α : ℝ) (k l n m : ℕ) :
    cheapNegBinDuality₂ α k l n m = cheapNegBinDuality α k n * cheapNegBinDuality α l m := rfl

/-- Symmetry of `cheapNegBinDuality₂` in `(k, l) ↔ (n, m)`. -/
theorem cheapNegBinDuality₂_symm (α : ℝ) (k l n m : ℕ) :
    cheapNegBinDuality₂ α k l n m = cheapNegBinDuality₂ α n m k l := by
  rw [cheapNegBinDuality₂, cheapNegBinDuality₂, cheapNegBinDuality_symm α k n,
    cheapNegBinDuality_symm α l m]

/-- Single-site termwise evaluation of `(discreteSU11Raise α)^[r]` on `cheapNegBinDuality`. -/
theorem discreteSU11Raise_iterate_cheapNegBinDuality {α : ℝ} (hα : 0 < α) (r k n : ℕ) :
    (1 / (r.factorial : ℝ)) *
        (discreteSU11Raise α)^[r] (fun j ↦ cheapNegBinDuality α j n) k =
      if k + r = n then negBinDualityPoly α k n else 0 := by
  rw [discreteSU11Raise_iterate (fun j ↦ cheapNegBinDuality α j n) r k (by positivity)]
  by_cases hkr : k + r = n
  · rw [ite_eq_left hkr, cheapNegBinDuality, ite_eq_left hkr,
      negBinDualityPoly_eq_factorial_div α (by omega : k ≤ n),
      show α + (k : ℝ) + r = α + n by
        have : ((k + r : ℕ) : ℝ) = n := by exact_mod_cast hkr
        push_cast at this; linarith, show n - k = r by omega]
    field_simp [(Gamma_pos_of_pos (by positivity : 0 < α + n)).ne',
      (Gamma_pos_of_pos (by positivity : 0 < α + k)).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]
  · rw [ite_eq_right hkr, cheapNegBinDuality_of_ne α hkr]; simp

/-- Single-site iterate of `discreteSU11Raise` on `cheapNegBinDuality` vanishes for $r > n$. -/
theorem discreteSU11Raise_iterate_cheapNegBinDuality_eq_zero_of_gt {α : ℝ} (hα : 0 < α)
    {r k n : ℕ} (hr : n < r) :
    (1 / (r.factorial : ℝ)) * (discreteSU11Raise α)^[r] (fun j ↦ cheapNegBinDuality α j n) k =
      0 := by rw [discreteSU11Raise_iterate_cheapNegBinDuality hα, ite_eq_right (by omega)]

/-- Exact finite exponential raising (single-site). -/
theorem sum_discreteSU11Raise_iterate_cheapNegBinDuality {α : ℝ} (hα : 0 < α) (k n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (1 / (r.factorial : ℝ)) *
        (discreteSU11Raise α)^[r] (fun j ↦ cheapNegBinDuality α j n) k =
      negBinDualityPoly α k n := by
  simp_rw [discreteSU11Raise_iterate_cheapNegBinDuality hα]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single (n - k) (fun _ _ _ ↦ ite_eq_right (by omega))
      (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]; exact ite_eq_left (by omega)
  · rw [negBinDualityPoly_eq_zero_of_lt α (by omega)]
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)

/-- Single-site exponential raising (`HasSum` form). -/
theorem hasSum_discreteSU11Raise_iterate_cheapNegBinDuality {α : ℝ} (hα : 0 < α) (k n : ℕ) :
    HasSum (fun r : ℕ ↦ (1 / (r.factorial : ℝ)) *
        (discreteSU11Raise α)^[r] (fun j ↦ cheapNegBinDuality α j n) k)
      (negBinDualityPoly α k n) := by
  rw [← sum_discreteSU11Raise_iterate_cheapNegBinDuality hα k n]
  exact hasSum_sum_of_ne_finset_zero fun r hr ↦
    discreteSU11Raise_iterate_cheapNegBinDuality_eq_zero_of_gt hα
      (by rw [Finset.mem_range, not_lt] at hr; omega)

/-- Single-site exponential raising (`tsum` form). -/
theorem tsum_discreteSU11Raise_iterate_cheapNegBinDuality {α : ℝ} (hα : 0 < α) (k n : ℕ) :
    ∑' r : ℕ, (1 / (r.factorial : ℝ)) *
        (discreteSU11Raise α)^[r] (fun j ↦ cheapNegBinDuality α j n) k =
      negBinDualityPoly α k n :=
  (hasSum_discreteSU11Raise_iterate_cheapNegBinDuality hα k n).tsum_eq

private lemma raise₁_pow (α : ℝ) (i : ℕ) (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    (discreteSU11Raise₁LM α ^ i) f p = (discreteSU11Raise α)^[i] (fun u ↦ f (u, p.2)) p.1 := by
  induction i generalizing p with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_apply_eq_comp, discreteSU11Raise₁LM_apply, discreteSU11Raise₁,
      ih (p.1 + 1, p.2), Function.iterate_succ_apply', discreteSU11Raise]

private lemma raise₂_pow (α : ℝ) (j : ℕ) (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    (discreteSU11Raise₂LM α ^ j) f p = (discreteSU11Raise α)^[j] (fun v ↦ f (p.1, v)) p.2 := by
  induction j generalizing p with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, discreteSU11Raise₂LM_apply, discreteSU11Raise₂,
      ih (p.1, p.2 + 1), Function.iterate_succ_apply', discreteSU11Raise]

private lemma coprodRaise_iterate_eq_pow (α : ℝ) (r : ℕ) (f : ℕ × ℕ → ℝ) :
    (discreteSU11CoprodRaise α)^[r] f = (discreteSU11CoprodRaiseLM α ^ r) f := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp,
      discreteSU11CoprodRaiseLM_apply, ih]

private lemma two_site_raise_term {α : ℝ} (hα : 0 < α) (r k l n m : ℕ) :
    (1 / (r.factorial : ℝ)) * (discreteSU11CoprodRaise α)^[r]
        (fun p ↦ cheapNegBinDuality₂ α p.1 p.2 n m) (k, l) =
      ∑ i ∈ Finset.range (r + 1),
        (if k + i = n then negBinDualityPoly α k n else 0) *
          (if l + (r - i) = m then negBinDualityPoly α l m else 0) := by
  let f₁ u := cheapNegBinDuality α u n; let f₂ v := cheapNegBinDuality α v m
  change (1 / (r.factorial : ℝ)) *
      (discreteSU11CoprodRaise α)^[r] (fun p ↦ f₁ p.1 * f₂ p.2) (k, l) = _
  rw [coprodRaise_iterate_eq_pow,
    show discreteSU11CoprodRaiseLM α ^ r = ∑ i ∈ Finset.range (r + 1),
        ((discreteSU11Raise₁LM α) ^ i * (discreteSU11Raise₂LM α) ^ (r - i)) *
          (r.choose i : Module.End ℝ (ℕ × ℕ → ℝ)) by
      simpa [discreteSU11CoprodRaiseLM] using (commute_discreteSU11Raise₁LM_raise₂LM α).add_pow r,
    LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hterm : (((discreteSU11Raise₁LM α ^ i * discreteSU11Raise₂LM α ^ (r - i)) *
      (r.choose i : Module.End ℝ (ℕ × ℕ → ℝ))) (fun p ↦ f₁ p.1 * f₂ p.2)) (k, l) =
      (r.choose i : ℝ) * ((discreteSU11Raise α)^[i] f₁ k * (discreteSU11Raise α)^[r - i] f₂ l) := by
    have hnat : (r.choose i : Module.End ℝ (ℕ × ℕ → ℝ)) (fun p ↦ f₁ p.1 * f₂ p.2) =
        (r.choose i : ℝ) • (fun p ↦ f₁ p.1 * f₂ p.2) := by ext; simp
    have hfun : (fun u ↦ (discreteSU11Raise₂LM α ^ (r - i)) (fun p ↦ f₁ p.1 * f₂ p.2) (u, l)) =
        fun u ↦ (discreteSU11Raise α)^[r - i] f₂ l * f₁ u := by
      ext u; rw [raise₂_pow]
      simpa [mul_comm] using discreteSU11Raise_iterate_const_mul α (f₁ u) f₂ (r - i) l
    rw [mul_apply_eq_comp, hnat, map_smul, Pi.smul_apply, smul_eq_mul]; congr 1
    rw [mul_apply_eq_comp, raise₁_pow, hfun, discreteSU11Raise_iterate_const_mul]; ring
  rw [hterm, ← discreteSU11Raise_iterate_cheapNegBinDuality hα i k n,
    ← discreteSU11Raise_iterate_cheapNegBinDuality hα (r - i) l m]
  have hcf : (r.choose i : ℝ) * (i.factorial : ℝ) * ((r - i).factorial : ℝ) = r.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
  have hdiv : (r.choose i : ℝ) / r.factorial = (1 / i.factorial) * (1 / (r - i).factorial) := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - i))]; linarith
  set P := (discreteSU11Raise α)^[i] f₁ k * (discreteSU11Raise α)^[r - i] f₂ l
  calc 1 / (r.factorial : ℝ) * ((r.choose i : ℝ) * P) = ((r.choose i : ℝ) / r.factorial) * P := by
        ring
    _ = _ := by rw [hdiv]; simp only [P, f₁, f₂]; ring

/-- Two-site iterate of `discreteSU11CoprodRaise` on `cheapNegBinDuality₂` vanishes for
$r > n + m$. -/
theorem discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂_eq_zero_of_gt {α : ℝ} (hα : 0 < α)
    {r k l n m : ℕ} (hr : n + m < r) :
    (1 / (r.factorial : ℝ)) * (discreteSU11CoprodRaise α)^[r]
        (fun p ↦ cheapNegBinDuality₂ α p.1 p.2 n m) (k, l) = 0 := by
  rw [two_site_raise_term hα]; refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h1 : k + i = n <;> [simp [show l + (r - i) ≠ m by omega]; simp [h1]]

/-- Exact finite exponential raising (two-site) for any $M \ge n + m$. -/
theorem sum_discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂_of_le {α : ℝ} (hα : 0 < α)
    {M : ℕ} (k l n m : ℕ) (hM : n + m ≤ M) :
    ∑ r ∈ Finset.range (M + 1), (1 / (r.factorial : ℝ)) * (discreteSU11CoprodRaise α)^[r]
        (fun p ↦ cheapNegBinDuality₂ α p.1 p.2 n m) (k, l) =
      negBinDualityPoly₂ α k l n m := by
  simp_rw [two_site_raise_term hα]
  by_cases hkl : k ≤ n ∧ l ≤ m
  · rcases hkl with ⟨hkn, hlm⟩
    rw [Finset.sum_eq_single ((n - k) + (m - l)) (fun r _ hne ↦ Finset.sum_eq_zero fun i hi ↦ by
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases h1 : k + i = n <;> [simp [show l + (r - i) ≠ m by omega]; simp [h1]])
      (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem),
      Finset.sum_eq_single (n - k) (fun i _ _ ↦ by simp [show k + i ≠ n by omega])
        (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]
    simp [show k + (n - k) = n by omega, show l + (m - l) = m by omega, negBinDualityPoly₂]
  · rcases (not_and_or.mp hkl).imp not_le.mp not_le.mp with hk | hl
    · rw [negBinDualityPoly₂_eq_zero_of_lt_left α hk]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        simp [show k + i ≠ n by omega]
    · rw [negBinDualityPoly₂_eq_zero_of_lt_right α hl]
      exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        simp [show l + (r - i) ≠ m by omega]

/-- Exact finite exponential raising (two-site, sharp upper range `n + m + 1`). -/
theorem sum_discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂ {α : ℝ} (hα : 0 < α)
    (k l n m : ℕ) :
    ∑ r ∈ Finset.range (n + m + 1), (1 / (r.factorial : ℝ)) * (discreteSU11CoprodRaise α)^[r]
        (fun p ↦ cheapNegBinDuality₂ α p.1 p.2 n m) (k, l) =
      negBinDualityPoly₂ α k l n m :=
  sum_discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂_of_le hα k l n m le_rfl

/-- Two-site exponential raising (`HasSum` form). -/
theorem hasSum_discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂ {α : ℝ} (hα : 0 < α)
    (k l n m : ℕ) :
    HasSum (fun r : ℕ ↦ (1 / (r.factorial : ℝ)) * (discreteSU11CoprodRaise α)^[r]
        (fun p ↦ cheapNegBinDuality₂ α p.1 p.2 n m) (k, l))
      (negBinDualityPoly₂ α k l n m) := by
  rw [← sum_discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂ hα k l n m]
  exact hasSum_sum_of_ne_finset_zero fun r hr ↦
    discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂_eq_zero_of_gt hα
      (by rw [Finset.mem_range, not_lt] at hr; omega)

/-- Two-site exponential raising (`tsum` form). -/
theorem tsum_discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂ {α : ℝ} (hα : 0 < α)
    (k l n m : ℕ) :
    ∑' r : ℕ, (1 / (r.factorial : ℝ)) * (discreteSU11CoprodRaise α)^[r]
        (fun p ↦ cheapNegBinDuality₂ α p.1 p.2 n m) (k, l) =
      negBinDualityPoly₂ α k l n m :=
  (hasSum_discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂ hα k l n m).tsum_eq

private lemma coprodRaise_iterate_swap (α : ℝ) (T : Module.End ℝ (ℕ × ℕ → ℝ))
    (F : ℕ × ℕ → ℕ × ℕ → ℝ) (q : ℕ × ℕ) : ∀ (r : ℕ) (p : ℕ × ℕ),
      (discreteSU11CoprodRaise α)^[r] (fun u ↦ T (fun v ↦ F u v) q) p =
        T (fun v ↦ (discreteSU11CoprodRaise α)^[r] (fun u ↦ F u v) p) q := by
  intro r; induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro p
    rw [Function.iterate_succ_apply', discreteSU11CoprodRaise, discreteSU11Raise₁,
      discreteSU11Raise₂, ih (p.1 + 1, p.2), ih (p.1, p.2 + 1),
      show (fun v ↦ (discreteSU11CoprodRaise α)^[r + 1] (fun u ↦ F u v) p) =
          (α + p.1) • (fun v ↦ (discreteSU11CoprodRaise α)^[r] (fun u ↦ F u v) (p.1 + 1, p.2)) +
          (α + p.2) • (fun v ↦ (discreteSU11CoprodRaise α)^[r] (fun u ↦ F u v) (p.1, p.2 + 1)) by
        ext v; rw [Function.iterate_succ_apply']
        simp [discreteSU11CoprodRaise, discreteSU11Raise₁, discreteSU11Raise₂],
      map_add, map_smul, map_smul]; simp

/-- Symmetry-generated self-duality transfer: if `T : Module.End ℝ (ℕ × ℕ → ℝ)` is locally
finite on shells, commutes with $\Delta(K^+)$, and is self-dual wrt `cheapNegBinDuality₂ α`,
then `T` is self-dual wrt `negBinDualityPoly₂ α`. -/
theorem selfDual_negBinDualityPoly₂_of_commute_coprodRaise {α : ℝ} (hα : 0 < α)
    {T : Module.End ℝ (ℕ × ℕ → ℝ)}
    (hloc : ∀ q : ℕ × ℕ, ∃ M : ℕ, ∀ f : ℕ × ℕ → ℝ,
      (∀ v : ℕ × ℕ, v.1 + v.2 ≤ M → f v = 0) → T f q = 0)
    (hcomm : Commute T (discreteSU11CoprodRaiseLM α))
    (hcheap : ∀ k l n m : ℕ,
      T (fun p ↦ cheapNegBinDuality₂ α p.1 p.2 n m) (k, l) =
        T (fun q ↦ cheapNegBinDuality₂ α k l q.1 q.2) (n, m))
    (k l n m : ℕ) :
    T (fun p ↦ negBinDualityPoly₂ α p.1 p.2 n m) (k, l) =
      T (fun q ↦ negBinDualityPoly₂ α k l q.1 q.2) (n, m) := by
  obtain ⟨M₀, hM₀⟩ := hloc (n, m); let M : ℕ := max M₀ (n + m)
  have hMloc (f g : ℕ × ℕ → ℝ) (hfg : ∀ v : ℕ × ℕ, v.1 + v.2 ≤ M → f v = g v) :
      T f (n, m) = T g (n, m) := sub_eq_zero.mp <| by
    simpa [map_sub] using hM₀ (f - g) fun v hv ↦ sub_eq_zero.mpr (hfg v (hv.trans (le_max_left ..)))
  have hcomm_iter (r : ℕ) (f : ℕ × ℕ → ℝ) :
      T ((discreteSU11CoprodRaise α)^[r] f) = (discreteSU11CoprodRaise α)^[r] (T f) := by
    rw [coprodRaise_iterate_eq_pow, coprodRaise_iterate_eq_pow]
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun (hcomm.pow_right r).eq f
  rw [show (fun p : ℕ × ℕ ↦ negBinDualityPoly₂ α p.1 p.2 n m) =
      ∑ r ∈ Finset.range (M + 1), (1 / (r.factorial : ℝ)) •
        ((discreteSU11CoprodRaise α)^[r] (fun u ↦ cheapNegBinDuality₂ α u.1 u.2 n m)) by
      ext ⟨a, b⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (sum_discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂_of_le hα a b n m
        (le_max_right _ _)).symm, map_sum, Finset.sum_apply]
  trans T (∑ r ∈ Finset.range (M + 1), (1 / (r.factorial : ℝ)) •
      (fun v : ℕ × ℕ ↦ (discreteSU11CoprodRaise α)^[r]
        (fun u ↦ cheapNegBinDuality₂ α u.1 u.2 v.1 v.2) (k, l))) (n, m)
  · rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; congr 1
    rw [hcomm_iter r, show T (fun u ↦ cheapNegBinDuality₂ α u.1 u.2 n m) =
        fun u ↦ T (fun v ↦ cheapNegBinDuality₂ α u.1 u.2 v.1 v.2) (n, m) from
      funext fun ⟨a, b⟩ ↦ hcheap a b n m]
    exact coprodRaise_iterate_swap α T (fun u v ↦ cheapNegBinDuality₂ α u.1 u.2 v.1 v.2)
      (n, m) r (k, l)
  · exact hMloc _ _ fun ⟨a, b⟩ hab ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_discreteSU11CoprodRaise_iterate_cheapNegBinDuality₂_of_le hα k l a b hab
end CheapDualityAndTransfer

/-! ### Self-adjoint symmetry and duality transfer -/
section SelfAdjointTransfer
variable {α θ : ℝ} (hα : 0 < α) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
  {L : Module.End ℝ (ℕ × ℕ → ℝ)}
  (hshell : ∀ (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ),
    (∀ q : ℕ × ℕ, q.1 + q.2 = p.1 + p.2 → f q = 0) → L f p = 0)
  (hsymm : ∀ f g : ℕ × ℕ → ℝ,
    (Function.support f).Finite → (Function.support g).Finite →
    ∑' p : ℕ × ℕ, f p * L g p *
      (negativeBinomialWeightReal α (1 - θ) p.1 * negativeBinomialWeightReal α (1 - θ) p.2) =
    ∑' p : ℕ × ℕ, L f p * g p *
      (negativeBinomialWeightReal α (1 - θ) p.1 * negativeBinomialWeightReal α (1 - θ) p.2))

include hα hθ₀ hθ₁ hshell hsymm in
/-- Shell-preserving operator that is self-adjoint against the product negative-binomial weight
and commutes with $\Delta(K^+)$ also commutes with $\Delta(K^-)$. -/
theorem commute_discreteSU11CoprodLowerLM_of_selfAdjoint_negBin
    (hcommR : Commute L (discreteSU11CoprodRaiseLM α)) :
    Commute L discreteSU11CoprodLowerLM := by
  classical
  ext f p; simp only [mul_apply_eq_comp, discreteSU11CoprodLowerLM_apply]
  let g : ℕ × ℕ → ℝ := fun q ↦ if q.1 + q.2 ≤ p.1 + p.2 then f q else 0
  have hg_fin : (Function.support g).Finite :=
    finite_support_of_box (p.1 + p.2 + 1) fun _ _ _ ↦ ite_eq_right (by omega)
  have hLg_fin : (Function.support (L g)).Finite :=
    finite_support_of_box (p.1 + p.2 + 1) fun n m _ ↦
      hshell g (n, m) fun _ _ ↦ ite_eq_right (by omega)
  rw [apply_eq_of_shells hshell (g := discreteSU11CoprodLower g) fun ⟨a, b⟩ _ ↦ by
      simp only [discreteSU11CoprodLower, discreteSU11Lower₁, discreteSU11Lower₂,
        show g (a - 1, b) = f (a - 1, b) from ite_eq_left (by omega),
        show g (a, b - 1) = f (a, b - 1) from ite_eq_left (by omega)],
    show discreteSU11CoprodLower (L f) p = discreteSU11CoprodLower (L g) p by
      rcases p with ⟨n, m⟩
      simp only [discreteSU11CoprodLower, discreteSU11Lower₁, discreteSU11Lower₂,
        apply_eq_of_shells hshell (f := f) (g := g) (p := (n - 1, m)) fun _ _ ↦
          (ite_eq_left (by omega)).symm,
        apply_eq_of_shells hshell (f := f) (g := g) (p := (n, m - 1)) fun _ _ ↦
          (ite_eq_left (by omega)).symm]]
  let W (q : ℕ × ℕ) :=
    negativeBinomialWeightReal α (1 - θ) q.1 * negativeBinomialWeightReal α (1 - θ) q.2
  let δ : ℕ × ℕ → ℝ := fun q ↦ if q = p then 1 else 0
  have hw_pos : 0 < W p := mul_pos
    ((negativeBinomialWeightReal_pos_iff hα.le (sub_pos.mpr hθ₁) (by linarith) p.1).mpr
      (Or.inr ⟨hα, by linarith⟩))
    ((negativeBinomialWeightReal_pos_iff hα.le (sub_pos.mpr hθ₁) (by linarith) p.2).mpr
      (Or.inr ⟨hα, by linarith⟩))
  have hlow_g_fin : (Function.support (discreteSU11CoprodLower g)).Finite :=
    finite_support_of_box (p.1 + p.2 + 2) fun n m _ ↦ by
      simp [discreteSU11CoprodLower, discreteSU11Lower₁, discreteSU11Lower₂, g,
        ite_eq_right (by omega : ¬ (n - 1) + m ≤ p.1 + p.2),
        ite_eq_right (by omega : ¬ n + (m - 1) ≤ p.1 + p.2)]
  have hraise_δ_fin : (Function.support (discreteSU11CoprodRaise α δ)).Finite :=
    finite_support_of_box (max p.1 p.2 + 1) fun n m _ ↦ by
      simp [discreteSU11CoprodRaise, discreteSU11Raise₁, discreteSU11Raise₂, δ,
        ite_eq_right (show (n + 1, m) ≠ p by intro h; cases h; omega),
        ite_eq_right (show (n, m + 1) ≠ p by intro h; cases h; omega)]
  have hadj1 : ∑' q, g q * discreteSU11CoprodRaise α (L δ) q * W q =
      θ⁻¹ * ∑' q, discreteSU11CoprodLower g q * L δ q * W q :=
    tsum_mul_discreteSU11CoprodRaise_prod_negativeBinomialWeightReal hα hθ₀ g (L δ) (Or.inl hg_fin)
  have hadj2 : ∑' q, L g q * discreteSU11CoprodRaise α δ q * W q =
      θ⁻¹ * ∑' q, discreteSU11CoprodLower (L g) q * δ q * W q :=
    tsum_mul_discreteSU11CoprodRaise_prod_negativeBinomialWeightReal
      hα hθ₀ (L g) δ (Or.inl hLg_fin)
  refine mul_right_cancel₀ hw_pos.ne' ?_
  calc L (discreteSU11CoprodLower g) p * W p
      = ∑' q, δ q * L (discreteSU11CoprodLower g) q * W q := by
          rw [tsum_eq_single p fun q hq ↦ by simp [δ, hq]]; simp [δ]
    _ = ∑' q, L δ q * discreteSU11CoprodLower g q * W q :=
          hsymm δ (discreteSU11CoprodLower g) (finite_support_singleton p) hlow_g_fin
    _ = ∑' q, discreteSU11CoprodLower g q * L δ q * W q := by congr with q; ring
    _ = θ * ∑' q, g q * discreteSU11CoprodRaise α (L δ) q * W q := by rw [hadj1]; field_simp
    _ = θ * ∑' q, g q * L (discreteSU11CoprodRaise α δ) q * W q := by
          rw [show discreteSU11CoprodRaise α (L δ) = L (discreteSU11CoprodRaise α δ) by
            simpa [mul_apply_eq_comp] using (LinearMap.congr_fun hcommR.eq δ).symm]
    _ = θ * ∑' q, L g q * discreteSU11CoprodRaise α δ q * W q :=
          congrArg (θ * ·) (hsymm g (discreteSU11CoprodRaise α δ) hg_fin hraise_δ_fin)
    _ = ∑' q, discreteSU11CoprodLower (L g) q * δ q * W q := by rw [hadj2]; field_simp
    _ = _ := by rw [tsum_eq_single p fun q hq ↦ by simp [δ, hq]]; simp [δ]

include hα hθ₀ hθ₁ hshell hsymm in
/-- Full symmetry transfer theorem: a shell-preserving, `negativeBinomialWeightReal`-self-adjoint
operator commuting with $\Delta(K^+)$ commutes with every element of
`discreteSU11CoprodSubalgebra α`. -/
theorem commute_discreteSU11CoprodSubalgebra_of_selfAdjoint_negBin
    (hcommR : Commute L (discreteSU11CoprodRaiseLM α))
    {A : Module.End ℝ (ℕ × ℕ → ℝ)} (hA : A ∈ discreteSU11CoprodSubalgebra α) : Commute L A :=
  commute_of_mem_discreteSU11CoprodSubalgebra hcommR
    (commute_discreteSU11CoprodLowerLM_of_selfAdjoint_negBin hα hθ₀ hθ₁ hshell hsymm hcommR)
    (commute_discreteSU11CoprodDiagLM_of_preserves_shells α hshell) hA

include hα hθ₀ hθ₁ hshell hsymm in
/-- Bridge from product negative-binomial self-adjointness and shell conservation to cheap
diagonal self-duality wrt `cheapNegBinDuality₂ α`. -/
theorem selfDual_cheapNegBinDuality₂_of_selfAdjoint_negBin (k l n m : ℕ) :
    L (fun p ↦ cheapNegBinDuality₂ α p.1 p.2 n m) (k, l) =
      L (fun q ↦ cheapNegBinDuality₂ α k l q.1 q.2) (n, m) := by
  classical
  by_cases hsum : k + l = n + m
  · let δ (u : ℕ × ℕ) (p : ℕ × ℕ) : ℝ := if p = u then 1 else 0
    let w j := negativeBinomialWeightReal α (1 - θ) j
    have hsmul (a b : ℕ) : (fun p : ℕ × ℕ ↦ cheapNegBinDuality₂ α p.1 p.2 a b) =
        (cheapNegBinDuality α a a * cheapNegBinDuality α b b) • δ (a, b) := by
      ext ⟨u, v⟩; by_cases h : (u, v) = (a, b)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [δ, cheapNegBinDuality₂]
      · simp only [Pi.smul_apply, smul_eq_mul, δ, ite_eq_right h, mul_zero, cheapNegBinDuality₂]
        by_cases hu : u = a <;> [simp [show v ≠ b from fun hv ↦ h (Prod.ext hu hv)]; simp [hu]]
    have hwc (j : ℕ) : w j * cheapNegBinDuality α j j = (1 - θ).rpow α * θ ^ j := by
      dsimp only [w]
      rw [negativeBinomialWeightReal_eq_gamma hα.ne' j, cheapNegBinDuality_self,
        show 1 - (1 - θ) = θ by ring, show (j : ℝ) + α = α + j by ring]
      field_simp [(Gamma_pos_of_pos hα).ne', (Gamma_pos_of_pos (by positivity : 0 < α + j)).ne',
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
    have hbal : L (δ (n, m)) (k, l) * (w k * w l) = L (δ (k, l)) (n, m) * (w n * w m) := by
      have h := hsymm (δ (k, l)) (δ (n, m))
        (finite_support_singleton _) (finite_support_singleton _)
      rw [tsum_eq_single (k, l) (fun p hp ↦ by simp [δ, hp]),
        tsum_eq_single (n, m) (fun p hp ↦ by simp [δ, hp])] at h
      simpa [δ, w] using h
    rw [hsmul n m, show (fun q : ℕ × ℕ ↦ cheapNegBinDuality₂ α k l q.1 q.2) =
        fun q ↦ cheapNegBinDuality₂ α q.1 q.2 k l from
        funext fun q ↦ cheapNegBinDuality₂_symm α k l q.1 q.2,
      hsmul k l, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    set C : ℝ := (1 - θ).rpow α * (1 - θ).rpow α * θ ^ (k + l)
    have hCpos : 0 < C := mul_pos (mul_pos (rpow_pos_of_pos (sub_pos.mpr hθ₁) α)
      (rpow_pos_of_pos (sub_pos.mpr hθ₁) α)) (pow_pos hθ₀ (k + l))
    have hpair (a b : ℕ) : (w a * w b) * (cheapNegBinDuality α a a * cheapNegBinDuality α b b) =
        (1 - θ).rpow α * (1 - θ).rpow α * θ ^ (a + b) := by
      rw [show (w a * w b) * (cheapNegBinDuality α a a * cheapNegBinDuality α b b) =
          (w a * cheapNegBinDuality α a a) * (w b * cheapNegBinDuality α b b) by ring,
        hwc a, hwc b, pow_add]; ring
    have hkl : (w k * w l) * (cheapNegBinDuality α k k * cheapNegBinDuality α l l) = C := hpair k l
    have hnm : (w n * w m) * (cheapNegBinDuality α n n * cheapNegBinDuality α m m) = C := by
      rw [hpair n m, ← hsum]
    refine mul_left_cancel₀ hCpos.ne' ?_
    linear_combination
      (cheapNegBinDuality α k k * cheapNegBinDuality α l l) *
        (cheapNegBinDuality α n n * cheapNegBinDuality α m m) * hbal -
      (cheapNegBinDuality α n n * cheapNegBinDuality α m m * L (δ (n, m)) (k, l)) * hkl +
      (cheapNegBinDuality α k k * cheapNegBinDuality α l l * L (δ (k, l)) (n, m)) * hnm
  · rw [hshell _ (k, l) fun ⟨a, b⟩ _ ↦ by
        rcases (show a ≠ n ∨ b ≠ m by omega) with h | h <;> simp [cheapNegBinDuality₂, h],
      hshell _ (n, m) fun ⟨a, b⟩ _ ↦ by
        rcases (show k ≠ a ∨ l ≠ b by omega) with h | h <;> simp [cheapNegBinDuality₂, h]]

include hα hθ₀ hθ₁ hshell hsymm in
/-- End-to-end self-duality theorem: any shell-preserving `L` that is self-adjoint against the
product negative-binomial weight and commutes with $\Delta(K^+)$ is self-dual wrt
`negBinDualityPoly₂ α`. -/
theorem selfDual_negBinDualityPoly₂_of_selfAdjoint_negBin
    (hcommR : Commute L (discreteSU11CoprodRaiseLM α)) (k l n m : ℕ) :
    L (fun p ↦ negBinDualityPoly₂ α p.1 p.2 n m) (k, l) =
      L (fun q ↦ negBinDualityPoly₂ α k l q.1 q.2) (n, m) :=
  selfDual_negBinDualityPoly₂_of_commute_coprodRaise hα
    (fun q ↦ ⟨q.1 + q.2, fun f hf ↦ hshell f q fun v hv ↦ hf v hv.le⟩) hcommR
    (selfDual_cheapNegBinDuality₂_of_selfAdjoint_negBin hα hθ₀ hθ₁ hshell hsymm) k l n m
end SelfAdjointTransfer

/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses
/-- Concrete evaluation witness for `gammaDualityPoly` at $\alpha = 2$. -/
theorem gammaDualityPoly_two_witness (x : ℝ) :
    gammaDualityPoly 2 0 x = 1 ∧ gammaDualityPoly 2 1 x = x / 2 ∧
      gammaDualityPoly 2 2 x = x ^ 2 / 6 := by
  refine ⟨gammaDualityPoly_zero two_pos x, ?_, ?_⟩ <;>
    (rw [gammaDualityPoly_of_two]; norm_num [Nat.factorial])

/-- Concrete evaluation witness for `negBinDualityPoly` and `cheapNegBinDuality` at $\alpha = 2$. -/
theorem negBinDualityPoly_two_witness :
    negBinDualityPoly 2 1 3 = 3 / 2 ∧ negBinDualityPoly 2 2 3 = 1 ∧
      cheapNegBinDuality 2 2 2 = 1 / 3 ∧ cheapNegBinDuality 2 1 2 = 0 := by
  have hG3 : Gamma (2 + ((1 : ℕ) : ℝ)) = 2 := by rw [gamma_two_add 1]; norm_num [Nat.factorial]
  have hG4 : Gamma (2 + ((2 : ℕ) : ℝ)) = 6 := by rw [gamma_two_add 2]; norm_num [Nat.factorial]
  refine ⟨?_, ?_, ?_, cheapNegBinDuality_of_ne 2 (by decide)⟩
  · rw [negBinDualityPoly, Gamma_two, hG3]; norm_num [Nat.descFactorial]
  · rw [negBinDualityPoly, Gamma_two, hG4]; norm_num [Nat.descFactorial]
  · rw [cheapNegBinDuality_self, Gamma_two, hG4]; norm_num [Nat.factorial]

/-- Active non-vacuity witness: `LinearMap.id` commutes with every element of
`discreteSU11CoprodSubalgebra α`. -/
theorem id_commute_discreteSU11CoprodSubalgebra_witness (α : ℝ)
    {A : Module.End ℝ (ℕ × ℕ → ℝ)} (hA : A ∈ discreteSU11CoprodSubalgebra α) :
    Commute (LinearMap.id : Module.End ℝ (ℕ × ℕ → ℝ)) A :=
  commute_of_mem_discreteSU11CoprodSubalgebra
    (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) hA

/-- Sharpness counterexample: dropping the derivative term from `contSU11Diag` violates BOTH
the commutator $[\mathcal{K}^+, \mathcal{K}^0] = -\mathcal{K}^+$ AND the intertwining relation
$\mathcal{K}^0 d_\alpha = K^0 d_\alpha$. -/
theorem contSU11Diag_noDeriv_counterexample {α : ℝ} (hα : 0 < α) :
    let badDiag : (ℝ → ℝ) → ℝ → ℝ := fun f x ↦ (x + α / 2) * f x
    (∃ f : ℝ → ℝ, ContDiff ℝ 3 f ∧ ∃ x : ℝ,
      contSU11Raise (badDiag f) x - badDiag (contSU11Raise f) x ≠ -contSU11Raise f x) ∧
    (∃ n : ℕ, ∃ x : ℝ,
      badDiag (gammaDualityPoly α n) x ≠
        discreteSU11Diag α (fun k ↦ gammaDualityPoly α k x) n) := by
  intro badDiag; refine ⟨⟨fun _ ↦ 1, contDiff_const, 1, ?_⟩, ⟨0, 1, ?_⟩⟩
  · simp only [badDiag, contSU11Raise]; ring_nf; norm_num
  · simp only [badDiag, discreteSU11Diag, gammaDualityPoly_zero hα, Nat.cast_zero, add_zero,
      mul_one]; linarith
end Witnesses

end ProbabilityTheory

end

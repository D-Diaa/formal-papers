module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Abscissa-One Euler-Product Convergence and Boundary Nonvanishing
Absolute convergence and nonvanishing of unramified partial Rankin-Selberg Euler products
above `Re(s) = 1` (`jacquet_shalika_abscissa_one_convergence`), built on prime-norm bounds
(`primeNorm_log_pos`, `primeNorm_cast_complex_ne_zero`, `norm_primeNorm_cpow_neg_lt_one`),
together with punctured continuation and Landau-de la Vallee Poussin-Shahidi pole-order
nonvanishing on `Re(s) = 1` (`shahidi_boundary_nonvanishing_re_eq_one`).
-/

@[expose] public section

namespace Automorphic.AbscissaOneConvergence

/-! ### Section 1: Prime-Norm Exponential Decay and Geometric Tail Majorants -/
private lemma primeNorm_cast_real_gt_one (q : ℕ) (hq : 2 ≤ q) : (1 : ℝ) < (q : ℝ) :=
  Nat.one_lt_cast.mpr (by omega)
private lemma primeNorm_cast_real_pos (q : ℕ) (hq : 2 ≤ q) : (0 : ℝ) < (q : ℝ) := by
  linarith [primeNorm_cast_real_gt_one q hq]
/-- The real natural logarithm of any prime norm `q >= 2` is strictly positive. -/
theorem primeNorm_log_pos (q : ℕ) (hq : 2 ≤ q) : 0 < Real.log (q : ℝ) :=
  Real.log_pos (primeNorm_cast_real_gt_one q hq)
/-- Every integer prime norm `q >= 2` casts to a nonzero complex number. -/
theorem primeNorm_cast_complex_ne_zero (q : ℕ) (hq : 2 ≤ q) : (q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)
/-- For any prime norm `q >= 2` and `s : C`, the Dirichlet weight `q ^ (-s)` is nonzero. -/
theorem primeNorm_cpow_neg_ne_zero (q : ℕ) (hq : 2 ≤ q) (s : ℂ) : (q : ℂ) ^ (-s) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (primeNorm_cast_complex_ne_zero q hq)]
  exact Complex.exp_ne_zero _
private lemma primeNorm_complex_log_eq (q : ℕ) (hq : 2 ≤ q) :
    Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast q, Complex.ofReal_log (primeNorm_cast_real_pos q hq).le]
/-- Exact modulus identity `||(q : C) ^ (-s)|| = (q : R) ^ (-s.re)` for `q >= 2`. -/
theorem norm_primeNorm_cpow_neg (q : ℕ) (hq : 2 ≤ q) (s : ℂ) :
    ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
  rw [← Complex.ofReal_natCast q,
    Complex.norm_cpow_eq_rpow_re_of_pos (primeNorm_cast_real_pos q hq), Complex.neg_re]
private lemma primeNorm_rpow_neg_strictAnti (q : ℕ) (hq : 2 ≤ q) (σ₁ σ₂ : ℝ) (hσ : σ₁ < σ₂) :
    (q : ℝ) ^ (-σ₂) < (q : ℝ) ^ (-σ₁) :=
  Real.rpow_lt_rpow_of_exponent_lt (primeNorm_cast_real_gt_one q hq) (neg_lt_neg hσ)
private lemma primeNorm_rpow_neg_anti (q : ℕ) (hq : 2 ≤ q) (σ₁ σ₂ : ℝ) (hσ : σ₁ ≤ σ₂) :
    (q : ℝ) ^ (-σ₂) ≤ (q : ℝ) ^ (-σ₁) :=
  Real.rpow_le_rpow_of_exponent_le (primeNorm_cast_real_gt_one q hq).le (neg_le_neg hσ)
/-- Strict modulus monotonicity of `(q : C) ^ (-s)` with respect to `s.re` for `q >= 2`. -/
theorem norm_primeNorm_cpow_neg_lt_of_re_lt (q : ℕ) (hq : 2 ≤ q) (s₁ s₂ : ℂ)
    (hs : s₁.re < s₂.re) : ‖(q : ℂ) ^ (-s₂)‖ < ‖(q : ℂ) ^ (-s₁)‖ := by
  rw [norm_primeNorm_cpow_neg q hq s₂, norm_primeNorm_cpow_neg q hq s₁]
  exact primeNorm_rpow_neg_strictAnti q hq s₁.re s₂.re hs
/-- On `1 <= s.re`, `||(q : C) ^ (-s)|| <= (q : R) ^ (-1)` for every `q >= 2`. -/
theorem norm_primeNorm_cpow_neg_le_inv (q : ℕ) (hq : 2 ≤ q) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖(q : ℂ) ^ (-s)‖ ≤ (q : ℝ) ^ (-1 : ℝ) := by
  rw [norm_primeNorm_cpow_neg q hq s]
  exact primeNorm_rpow_neg_anti q hq 1 s.re hs
/-- Uniform contraction `||(q : C) ^ (-s)|| <= 1 / 2` on `1 <= s.re` for all `q >= 2`. -/
theorem norm_primeNorm_cpow_neg_le_half (q : ℕ) (hq : 2 ≤ q) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖(q : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  refine (norm_primeNorm_cpow_neg_le_inv q hq s hs).trans ?_
  rw [Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast hq)
/-- Strict open-disk contraction `||(q : C) ^ (-s)|| < 1` on `1 < s.re` for `q >= 2`. -/
theorem norm_primeNorm_cpow_neg_lt_one (q : ℕ) (hq : 2 ≤ q) (s : ℂ) (hs : 1 < s.re) :
    ‖(q : ℂ) ^ (-s)‖ < 1 := by linarith [norm_primeNorm_cpow_neg_le_half q hq s hs.le]
/-- Multiplicative power law `(q : C) ^ (-(k * s)) = ((q : C) ^ (-s)) ^ k` for `q >= 2`. -/
theorem primeNorm_cpow_neg_nat_mul (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (s : ℂ) :
    (q : ℂ) ^ (-((k : ℂ) * s)) = ((q : ℂ) ^ (-s)) ^ k := by
  have hq0 := primeNorm_cast_complex_ne_zero q hq
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_nat_mul]
  congr 1
  ring
/-- Complex differentiability of `z |-> (q : C) ^ (-z)` at every `s : C` for `q >= 2`. -/
theorem differentiableAt_primeNorm_cpow_neg (q : ℕ) (hq : 2 ≤ q) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => (q : ℂ) ^ (-z)) s := by
  have hfun : (fun z : ℂ => (q : ℂ) ^ (-z)) =
    fun z : ℂ => Complex.exp (Complex.log (q : ℂ) * (-z)) :=
    funext fun z => Complex.cpow_def_of_ne_zero (primeNorm_cast_complex_ne_zero q hq) (-z)
  rw [hfun]
  fun_prop
/-- Real part of `(q : C) ^ (-(k * (sigma + t * I)))` as `q ^ (-k * sigma) * cos(k * t * log q)`. -/
theorem primeNorm_cpow_re_eq_rpow_mul_cos (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (σ t : ℝ) :
    ((q : ℂ) ^ (-((k : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))).re =
    (q : ℝ) ^ (-((k : ℝ) * σ)) * Real.cos ((k : ℝ) * t * Real.log (q : ℝ)) := by
  rw [Complex.cpow_def_of_ne_zero (primeNorm_cast_complex_ne_zero q hq),
    primeNorm_complex_log_eq q hq]
  have hexp : (Real.log (q : ℝ) : ℂ) * (-((k : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) =
    ((-(k : ℝ) * σ * Real.log (q : ℝ) : ℝ) : ℂ) +
    ((-(k : ℝ) * t * Real.log (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
  rw [Real.rpow_def_of_pos (primeNorm_cast_real_pos q hq),
    show Real.log (q : ℝ) * -((k : ℝ) * σ) = -(k : ℝ) * σ * Real.log (q : ℝ) by ring,
    show -(k : ℝ) * t * Real.log (q : ℝ) = -((k : ℝ) * t * Real.log (q : ℝ)) by ring,
    Real.cos_neg]
/-- Local Satake eigenproduct modulus bound `||a * star b * q ^ (-s)|| <= q ^ (t1 + t2 - Re s)`. -/
theorem eigenproduct_norm_le_rpow (q : ℕ) (hq : 2 ≤ q) (α β s : ℂ) (θ₁ θ₂ : ℝ)
    (hα : ‖α‖ ≤ (q : ℝ) ^ θ₁) (hβ : ‖β‖ ≤ (q : ℝ) ^ θ₂) :
    ‖α * star β * (q : ℂ) ^ (-s)‖ ≤ (q : ℝ) ^ (θ₁ + θ₂ - s.re) := by
  have hqpos := primeNorm_cast_real_pos q hq
  rw [norm_mul, norm_mul, norm_star, norm_primeNorm_cpow_neg q hq s]
  calc
    ‖α‖ * ‖β‖ * (q : ℝ) ^ (-s.re) ≤ (q : ℝ) ^ θ₁ * (q : ℝ) ^ θ₂ * (q : ℝ) ^ (-s.re) := by gcongr
    _ = (q : ℝ) ^ (θ₁ + θ₂ - s.re) := by
          rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos, sub_eq_add_neg]
/-- Whenever `theta_1 + theta_2 < s.re` and `q >= 2`, `||a * star b * q ^ (-s)|| < 1`. -/
theorem eigenproduct_norm_lt_one_of_sum_lt_re (q : ℕ) (hq : 2 ≤ q) (α β s : ℂ) (θ₁ θ₂ : ℝ)
    (hα : ‖α‖ ≤ (q : ℝ) ^ θ₁) (hβ : ‖β‖ ≤ (q : ℝ) ^ θ₂) (hs : θ₁ + θ₂ < s.re) :
    ‖α * star β * (q : ℂ) ^ (-s)‖ < 1 := by
  have hexp : θ₁ + θ₂ - s.re < 0 := by linarith
  have hlt := Real.rpow_lt_rpow_of_exponent_lt (primeNorm_cast_real_gt_one q hq) hexp
  rw [Real.rpow_zero] at hlt
  exact lt_of_le_of_lt (eigenproduct_norm_le_rpow q hq α β s θ₁ θ₂ hα hβ) hlt
/-- Under `theta_1 + theta_2 < s.re` and `q >= 2`, the local inverse Euler factor is nonzero. -/
theorem local_inverse_factor_ne_zero_of_sum_lt_re (q : ℕ) (hq : 2 ≤ q) (α β s : ℂ)
    (θ₁ θ₂ : ℝ) (hα : ‖α‖ ≤ (q : ℝ) ^ θ₁) (hβ : ‖β‖ ≤ (q : ℝ) ^ θ₂)
    (hs : θ₁ + θ₂ < s.re) : 1 - α * star β * (q : ℂ) ^ (-s) ≠ 0 := by
  have hlt := eigenproduct_norm_lt_one_of_sum_lt_re q hq α β s θ₁ θ₂ hα hβ hs
  intro hzero
  rw [(sub_eq_zero.mp hzero).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt
/-- Exponential of `sum_{m>=0} z^(m+1)/(m+1)` equals `(1 - z)^(-1)` on `||z|| < 1`. -/
theorem exp_tsum_div_succ_eq_inv_one_sub (z : ℂ) (hz : ‖z‖ < 1) :
    Complex.exp (∑' m : ℕ, z ^ (m + 1) / ((m : ℂ) + 1)) = (1 - z)⁻¹ := by
  have hne : 1 - z ≠ 0 := by
    intro h0
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hz
    exact lt_irrefl 1 hz
  rw [(Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq, Complex.exp_neg, Complex.exp_log hne]
/-- Prime-square higher-power logarithmic tail series `sum_{n>=0} r^(n+2)/(n+2)`. -/
noncomputable def primeSquareTailSeries (r : ℝ) : ℝ := ∑' n : ℕ, r ^ (n + 2) / ((n : ℝ) + 2)
/-- At `r = 0`, the prime-square logarithmic tail vanishes identically. -/
@[scoped simp]
theorem primeSquareTailSeries_zero : primeSquareTailSeries 0 = 0 := by simp [primeSquareTailSeries]
private lemma primeSquareTail_term_le (r : ℝ) (hr0 : 0 ≤ r) (n : ℕ) :
    r ^ (n + 2) / ((n : ℝ) + 2) ≤ (r ^ 2 / 2) * r ^ n := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine (div_le_div_of_nonneg_left (by positivity) zero_lt_two hn2).trans_eq ?_
  ring
private lemma summable_primeSquareTail (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => r ^ (n + 2) / ((n : ℝ) + 2)) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (primeSquareTail_term_le r hr0)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2 / 2))
/-- Geometric prime-square tail majorant: `primeSquareTailSeries r <= r ^ 2 / (2 * (1 - r))`. -/
theorem primeSquareTailSeries_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    primeSquareTailSeries r ≤ r ^ 2 / (2 * (1 - r)) := by
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2 / 2)
  have hle := Summable.tsum_le_tsum (primeSquareTail_term_le r hr0)
    (summable_primeSquareTail r hr0 hr1) hgeom.summable
  rw [hgeom.tsum_eq] at hle
  have h1r : 1 - r ≠ 0 := by linarith
  have hrew : (r ^ 2 / 2) * (1 - r)⁻¹ = r ^ 2 / (2 * (1 - r)) := by field_simp [h1r]
  rwa [hrew] at hle
/-- Shifted-index prime-square tail bound `sum_{m>=1} r^(m+1)/(m+1) <= r ^ 2 / (2 * (1 - r))`. -/
theorem tsum_succ_primeSquare_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' m : ℕ, r ^ (m + 1 + 1) / ((m + 1 : ℝ) + 1)) ≤ r ^ 2 / (2 * (1 - r)) := by
  have heq : (fun m : ℕ => r ^ (m + 1 + 1) / ((m + 1 : ℝ) + 1)) =
    fun m : ℕ => r ^ (m + 2) / ((m : ℝ) + 2) := funext fun m => by
    congr 1
    ring
  rw [heq]
  exact primeSquareTailSeries_le r hr0 hr1
/-! ### Section 2: Cuspidal Abscissa Pairs and Local Logarithmic Euler Factors -/
/-- Data-only unramified Satake and prime-norm configuration on `GL_m x GL_n` over `V`. -/
@[scoped ext]
structure CuspidalAbscissaPair (V : Type*) where
  /-- Degree `m` of the first general linear factor `GL_m`. -/
  leftRank : ℕ
  /-- Degree `n` of the second general linear factor `GL_n`. -/
  rightRank : ℕ
  /-- Real Satake growth exponent `theta_1` of the first factor. -/
  leftExponent : ℝ
  /-- Real Satake growth exponent `theta_2` of the second factor. -/
  rightExponent : ℝ
  /-- Integer residue-cardinality prime norm `q_v` at place `v`. -/
  normSeq : V → ℕ
  /-- Unramified Satake eigenvalues `alpha_{v,i}` of the first factor. -/
  leftSatake : V → ℕ → ℂ
  /-- Unramified Satake eigenvalues `beta_{v,j}` of the second factor. -/
  rightSatake : V → ℕ → ℂ
/-- Default inhabited instance on `CuspidalAbscissaPair V`. -/
scoped instance instInhabitedCuspidalAbscissaPair (V : Type*) :
    Inhabited (CuspidalAbscissaPair V) :=
  ⟨{ leftRank := 2, rightRank := 2, leftExponent := 0, rightExponent := 0,
     normSeq := fun _ => 2, leftSatake := fun _ i => ((i + 1 : ℕ) : ℂ),
     rightSatake := fun _ j => ((j + 2 : ℕ) : ℂ) }⟩
/-- Effective abscissa of local Satake contraction `max 1 (theta_1 + theta_2)`. -/
noncomputable def convergenceAbscissa {V : Type*} (E : CuspidalAbscissaPair V) : ℝ :=
  max 1 (E.leftExponent + E.rightExponent)
/-- Whenever `theta_1 + theta_2 <= 1`, the effective convergence abscissa equals `1`. -/
@[scoped simp] theorem convergenceAbscissa_eq_one_of_le {V : Type*} (E : CuspidalAbscissaPair V)
  (h : E.leftExponent + E.rightExponent ≤ 1) : convergenceAbscissa E = 1 := max_eq_left h
/-- Prime-power Satake trace `a_{pi_1}(v^k) = sum_{i < m} alpha_{v,i}^k`. -/
noncomputable def leftPrimePowerTrace {V : Type*} (E : CuspidalAbscissaPair V) (v : V) (k : ℕ) :
  ℂ := ∑ i ∈ Finset.range E.leftRank, (E.leftSatake v i) ^ k
/-- Prime-power Satake trace `a_{pi_2}(v^k) = sum_{j < n} beta_{v,j}^k`. -/
noncomputable def rightPrimePowerTrace {V : Type*} (E : CuspidalAbscissaPair V) (v : V) (k : ℕ) :
  ℂ := ∑ j ∈ Finset.range E.rightRank, (E.rightSatake v j) ^ k
/-- At `k = 0`, the left prime-power Satake trace equals the rank `m`. -/
@[scoped simp] theorem leftPrimePowerTrace_zero {V : Type*} (E : CuspidalAbscissaPair V) (v : V) :
    leftPrimePowerTrace E v 0 = (E.leftRank : ℂ) := by simp [leftPrimePowerTrace]
/-- At `k = 0`, the right prime-power Satake trace equals the rank `n`. -/
@[scoped simp] theorem rightPrimePowerTrace_zero {V : Type*} (E : CuspidalAbscissaPair V) (v : V) :
    rightPrimePowerTrace E v 0 = (E.rightRank : ℂ) := by simp [rightPrimePowerTrace]
/-- Local inverse Rankin-Selberg Euler factor `prod_{i<m} prod_{j<n} (1 - a_i b_j* q^{-s})`. -/
noncomputable def localInverseEulerFactor {V : Type*} (E : CuspidalAbscissaPair V)
  (v : V) (s : ℂ) : ℂ := ∏ i ∈ Finset.range E.leftRank, ∏ j ∈ Finset.range E.rightRank,
  (1 - E.leftSatake v i * star (E.rightSatake v j) * (E.normSeq v : ℂ) ^ (-s))
/-- Local unramified Rankin-Selberg Euler factor `L_v(s, pi_1 x tilde pi_2)`. -/
noncomputable def localEulerFactor {V : Type*} (E : CuspidalAbscissaPair V) (v : V) (s : ℂ) : ℂ :=
  (localInverseEulerFactor E v s)⁻¹
/-- Individual `m`-th term `(k = m + 1)` of the local logarithmic Euler series. -/
noncomputable def localLogEulerTerm {V : Type*} (E : CuspidalAbscissaPair V)
  (v : V) (m : ℕ) (s : ℂ) : ℂ :=
  (leftPrimePowerTrace E v (m + 1) * star (rightPrimePowerTrace E v (m + 1)) *
  (E.normSeq v : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) / ((m : ℂ) + 1)
/-- Convergent local logarithmic Euler factor `lambda_v(s) = sum_{m>=0} localLogEulerTerm`. -/
noncomputable def localLogEuler {V : Type*} (E : CuspidalAbscissaPair V) (v : V) (s : ℂ) : ℂ :=
  ∑' m : ℕ, localLogEulerTerm E v m s
/-- Nonnegative local self-Rankin logarithmic series of the left factor at real `sigma`. -/
noncomputable def selfRankinLocalLogLeft {V : Type*} (E : CuspidalAbscissaPair V)
  (v : V) (σ : ℝ) : ℝ := ∑' m : ℕ, ‖leftPrimePowerTrace E v (m + 1)‖ ^ 2 *
  (E.normSeq v : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1)
/-- Nonnegative local self-Rankin logarithmic series of the right factor at real `sigma`. -/
noncomputable def selfRankinLocalLogRight {V : Type*} (E : CuspidalAbscissaPair V)
  (v : V) (σ : ℝ) : ℝ := ∑' m : ℕ, ‖rightPrimePowerTrace E v (m + 1)‖ ^ 2 *
  (E.normSeq v : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1)
/-- Cuspidal rank (`m, n >= 2`) and subcritical exponent sum (`theta_1 + theta_2 < 1`). -/
def IsCuspidalRankExponent {V : Type*} (E : CuspidalAbscissaPair V) : Prop :=
  2 ≤ E.leftRank ∧ 2 ≤ E.rightRank ∧ 0 ≤ E.leftExponent ∧ 0 ≤ E.rightExponent ∧
  E.leftExponent + E.rightExponent < 1
/-- Jacquet-Shalika unitary Satake exponent bound (`theta_1, theta_2 < 1/2`) and `2 <= q_v`. -/
def IsUnitaryExponentBounded {V : Type*} (E : CuspidalAbscissaPair V) : Prop :=
  IsCuspidalRankExponent E ∧ E.leftExponent < 1 / 2 ∧ E.rightExponent < 1 / 2 ∧
  ∀ v : V, 2 ≤ E.normSeq v
/-- Pointwise Satake eigenvalue majorization and finite-rank support condition on `E`. -/
def IsSatakeMajorized {V : Type*} (E : CuspidalAbscissaPair V) : Prop :=
  (∀ v : V, ∀ i : ℕ, ‖E.leftSatake v i‖ ≤ (E.normSeq v : ℝ) ^ E.leftExponent) ∧
  (∀ v : V, ∀ j : ℕ, ‖E.rightSatake v j‖ ≤ (E.normSeq v : ℝ) ^ E.rightExponent) ∧
  (∀ v : V, ∀ i : ℕ, E.leftRank ≤ i → E.leftSatake v i = 0) ∧
  (∀ v : V, ∀ j : ℕ, E.rightRank ≤ j → E.rightSatake v j = 0)
/-- Non-polarity of every local Satake eigenfactor at `(v, s)`, guarded by `2 <= q_v`. -/
def IsNonPolarAtAbscissa {V : Type*} (E : CuspidalAbscissaPair V) (v : V) (s : ℂ) : Prop :=
  2 ≤ E.normSeq v ∧ ∀ i ∈ Finset.range E.leftRank, ∀ j ∈ Finset.range E.rightRank,
  1 - E.leftSatake v i * star (E.rightSatake v j) * (E.normSeq v : ℂ) ^ (-s) ≠ 0
/-- Full unitary cuspidal admissibility: Satake `< 1/2` bounds, majorization, and summability. -/
def IsUnitaryCuspidalPair {V : Type*} (E : CuspidalAbscissaPair V) : Prop :=
  IsUnitaryExponentBounded E ∧ IsSatakeMajorized E ∧
  (∀ σ : ℝ, 1 < σ → Summable (fun v : V => selfRankinLocalLogLeft E v σ)) ∧
  (∀ σ : ℝ, 1 < σ → Summable (fun v : V => selfRankinLocalLogRight E v σ))
/-- Above `convergenceAbscissa E`, every place `v` with `2 <= q_v` is non-polar. -/
theorem isNonPolarAtAbscissa_of_abscissa_lt_re {V : Type*} (E : CuspidalAbscissaPair V)
  (v : V) (s : ℂ) (hq : 2 ≤ E.normSeq v) (hmaj : IsSatakeMajorized E)
  (hs : convergenceAbscissa E < s.re) : IsNonPolarAtAbscissa E v s :=
  ⟨hq, fun i _ j _ => local_inverse_factor_ne_zero_of_sum_lt_re (E.normSeq v) hq
  (E.leftSatake v i) (E.rightSatake v j) s E.leftExponent E.rightExponent
  (hmaj.1 v i) (hmaj.2.1 v j) (lt_of_le_of_lt (le_max_right 1 _) hs)⟩
/-- Every unitary-exponent-bounded Satake-majorized pair is non-polar on `1 < s.re`. -/
theorem isNonPolarAtAbscissa_of_one_lt_re {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (s : ℂ) (hexp : IsUnitaryExponentBounded E) (hmaj : IsSatakeMajorized E)
    (hs : 1 < s.re) : IsNonPolarAtAbscissa E v s := by
  have habs := convergenceAbscissa_eq_one_of_le E hexp.1.2.2.2.2.le
  exact isNonPolarAtAbscissa_of_abscissa_lt_re E v s (hexp.2.2.2 v) hmaj (habs.symm ▸ hs)
/-- Nonvanishing and multiplicative inverse law for `localEulerFactor` under non-polarity. -/
theorem localEulerFactor_ne_zero_of_isNonPolar {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (s : ℂ) (hnp : IsNonPolarAtAbscissa E v s) :
    localInverseEulerFactor E v s ≠ 0 ∧ localEulerFactor E v s ≠ 0 ∧
    localEulerFactor E v s * localInverseEulerFactor E v s = 1 := by
  have hinv : localInverseEulerFactor E v s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    Finset.prod_ne_zero_iff.mpr fun j hj => hnp.2 i hi j hj
  exact ⟨hinv, inv_ne_zero hinv, inv_mul_cancel₀ hinv⟩
/-- Algebraic tensor-trace expansion of `a_{pi_1}(v^k) * bar{a_{pi_2}(v^k)} * q_v^{-k s}`. -/
theorem trace_mul_conj_cpow_eq_double_sum {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (hq : 2 ≤ E.normSeq v) (k : ℕ) (s : ℂ) :
    leftPrimePowerTrace E v k * star (rightPrimePowerTrace E v k) *
    (E.normSeq v : ℂ) ^ (-((k : ℂ) * s)) =
    ∑ i ∈ Finset.range E.leftRank, ∑ j ∈ Finset.range E.rightRank,
    (E.leftSatake v i * star (E.rightSatake v j) * (E.normSeq v : ℂ) ^ (-s)) ^ k := by
  rw [primeNorm_cpow_neg_nat_mul (E.normSeq v) hq k s]
  unfold leftPrimePowerTrace rightPrimePowerTrace
  rw [star_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_pow, mul_pow, mul_pow]
private lemma norm_finset_pow_sum_le (d q : ℕ) (θ : ℝ) (f : ℕ → ℂ)
    (hf : ∀ i : ℕ, ‖f i‖ ≤ (q : ℝ) ^ θ) (k : ℕ) :
    ‖∑ i ∈ Finset.range d, (f i) ^ k‖ ≤ (d : ℝ) * ((q : ℝ) ^ θ) ^ k :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_pow (f i) k).le.trans (pow_le_pow_left₀ (norm_nonneg _) (hf i) k)).trans_eq (by simp))
/-- Upper modulus bound on the left prime-power Satake trace (`||a_1(v^k)|| <= m q^{k t1}`). -/
theorem norm_leftPrimePowerTrace_le {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (hq : 2 ≤ E.normSeq v) (hmaj : IsSatakeMajorized E) (k : ℕ) :
    ‖leftPrimePowerTrace E v k‖ ≤ (E.leftRank : ℝ) * ((E.normSeq v : ℝ) ^ E.leftExponent) ^ k := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
  unfold leftPrimePowerTrace
  rw [hr]
  exact norm_finset_pow_sum_le E.leftRank (2 + r) E.leftExponent (E.leftSatake v)
    (fun i => hr ▸ hmaj.1 v i) k
/-- Upper modulus bound on the right prime-power Satake trace (`||a_2(v^k)|| <= n q^{k t2}`). -/
theorem norm_rightPrimePowerTrace_le {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (hq : 2 ≤ E.normSeq v) (hmaj : IsSatakeMajorized E) (k : ℕ) :
    ‖rightPrimePowerTrace E v k‖ ≤
    (E.rightRank : ℝ) * ((E.normSeq v : ℝ) ^ E.rightExponent) ^ k := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
  unfold rightPrimePowerTrace
  rw [hr]
  exact norm_finset_pow_sum_le E.rightRank (2 + r) E.rightExponent (E.rightSatake v)
    (fun j => hr ▸ hmaj.2.1 v j) k
/-- Pointwise bound on `||localLogEulerTerm E v m s||` by `m * n * r_v(s)^(m+1) / (m + 1)`. -/
theorem norm_localLogEulerTerm_le {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (hq : 2 ≤ E.normSeq v) (hmaj : IsSatakeMajorized E) (m : ℕ) (s : ℂ) :
    ‖localLogEulerTerm E v m s‖ ≤ (E.leftRank : ℝ) * (E.rightRank : ℝ) *
    ((E.normSeq v : ℝ) ^ (E.leftExponent + E.rightExponent - s.re)) ^ (m + 1) / ((m : ℝ) + 1) := by
  have hqpos := primeNorm_cast_real_pos (E.normSeq v) hq
  unfold localLogEulerTerm
  have hm1 : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by norm_cast
  rw [norm_div, hm1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [norm_mul, norm_mul, norm_star, primeNorm_cpow_neg_nat_mul (E.normSeq v) hq (m + 1) s,
    norm_pow, norm_primeNorm_cpow_neg (E.normSeq v) hq s]
  have hL := norm_leftPrimePowerTrace_le E v hq hmaj (m + 1)
  have hR := norm_rightPrimePowerTrace_le E v hq hmaj (m + 1)
  have hrpow : ((E.normSeq v : ℝ) ^ E.leftExponent) ^ (m + 1) *
    ((E.normSeq v : ℝ) ^ E.rightExponent) ^ (m + 1) * ((E.normSeq v : ℝ) ^ (-s.re)) ^ (m + 1) =
    ((E.normSeq v : ℝ) ^ (E.leftExponent + E.rightExponent - s.re)) ^ (m + 1) := by
    rw [← mul_pow, ← mul_pow, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, sub_eq_add_neg]
  calc
    ‖leftPrimePowerTrace E v (m + 1)‖ * ‖rightPrimePowerTrace E v (m + 1)‖ *
        ((E.normSeq v : ℝ) ^ (-s.re)) ^ (m + 1)
        ≤ ((E.leftRank : ℝ) * ((E.normSeq v : ℝ) ^ E.leftExponent) ^ (m + 1)) *
            ((E.rightRank : ℝ) * ((E.normSeq v : ℝ) ^ E.rightExponent) ^ (m + 1)) *
            ((E.normSeq v : ℝ) ^ (-s.re)) ^ (m + 1) := by gcongr
    _ = (E.leftRank : ℝ) * (E.rightRank : ℝ) *
          ((E.normSeq v : ℝ) ^ (E.leftExponent + E.rightExponent - s.re)) ^ (m + 1) := by
          rw [← hrpow]
          ring
/-- Absolute summability of `localLogEulerTerm` when `theta_1 + theta_2 < s.re` and `2 <= q_v`. -/
theorem summable_norm_localLogEulerTerm {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (s : ℂ) (hq : 2 ≤ E.normSeq v) (hmaj : IsSatakeMajorized E)
    (hs : E.leftExponent + E.rightExponent < s.re) :
    Summable (fun m : ℕ => ‖localLogEulerTerm E v m s‖) := by
  set r : ℝ := (E.normSeq v : ℝ) ^ (E.leftExponent + E.rightExponent - s.re)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (primeNorm_cast_real_pos (E.normSeq v) hq).le _
  have hr1 : r < 1 := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (primeNorm_cast_real_gt_one (E.normSeq v) hq)
      (by linarith : E.leftExponent + E.rightExponent - s.re < 0)
    rwa [Real.rpow_zero] at hlt
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left ((E.leftRank : ℝ) * (E.rightRank : ℝ) * r))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine (norm_localLogEulerTerm_le E v hq hmaj m s).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) zero_lt_one hm1).trans_eq ?_
  ring
/-- Exact local exponential-to-Euler-factor identity above `theta_1 + theta_2`. -/
theorem exp_localLogEuler_eq_localEulerFactor {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (s : ℂ) (hq : 2 ≤ E.normSeq v) (hmaj : IsSatakeMajorized E)
    (hs : E.leftExponent + E.rightExponent < s.re) :
    Complex.exp (localLogEuler E v s) = localEulerFactor E v s := by
  have hsum_outer :
    HasSum (fun m : ℕ => ∑ i ∈ Finset.range E.leftRank, ∑ j ∈ Finset.range E.rightRank,
    (E.leftSatake v i * star (E.rightSatake v j) *
    (E.normSeq v : ℂ) ^ (-s)) ^ (m + 1) / ((m : ℂ) + 1))
    (∑ i ∈ Finset.range E.leftRank, ∑ j ∈ Finset.range E.rightRank, -Complex.log
    (1 - E.leftSatake v i * star (E.rightSatake v j) * (E.normSeq v : ℂ) ^ (-s))) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => Complex.hasSum_taylorSeries_neg_log'
    (eigenproduct_norm_lt_one_of_sum_lt_re (E.normSeq v) hq (E.leftSatake v i)
    (E.rightSatake v j) s E.leftExponent E.rightExponent (hmaj.1 v i) (hmaj.2.1 v j) hs)
  have hterm_eq : (fun m : ℕ => localLogEulerTerm E v m s) =
    fun m : ℕ => ∑ i ∈ Finset.range E.leftRank, ∑ j ∈ Finset.range E.rightRank,
    (E.leftSatake v i * star (E.rightSatake v j) *
    (E.normSeq v : ℂ) ^ (-s)) ^ (m + 1) / ((m : ℂ) + 1) := funext fun m => by
    unfold localLogEulerTerm
    rw [trace_mul_conj_cpow_eq_double_sum E v hq (m + 1) s, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
  unfold localLogEuler localEulerFactor localInverseEulerFactor
  rw [hterm_eq, hsum_outer.tsum_eq, Complex.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.exp_neg, Complex.exp_log (local_inverse_factor_ne_zero_of_sum_lt_re (E.normSeq v)
    hq (E.leftSatake v i) (E.rightSatake v j) s E.leftExponent E.rightExponent
    (hmaj.1 v i) (hmaj.2.1 v j) hs)]
/-- Prime-square tail bound at place `v` after subtracting the `k = 1` Dirichlet term. -/
theorem norm_localLogEuler_sub_linear_le {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (s : ℂ) (hq : 2 ≤ E.normSeq v) (hmaj : IsSatakeMajorized E)
    (hs : E.leftExponent + E.rightExponent < s.re) :
    ‖localLogEuler E v s - leftPrimePowerTrace E v 1 * star (rightPrimePowerTrace E v 1) *
    (E.normSeq v : ℂ) ^ (-s)‖ ≤ (E.leftRank : ℝ) * (E.rightRank : ℝ) *
    (((E.normSeq v : ℝ) ^ (E.leftExponent + E.rightExponent - s.re)) ^ 2 /
    (2 * (1 - (E.normSeq v : ℝ) ^ (E.leftExponent + E.rightExponent - s.re)))) := by
  have hsum_norm := summable_norm_localLogEulerTerm E v s hq hmaj hs
  have hterm0 : localLogEulerTerm E v 0 s = leftPrimePowerTrace E v 1 *
    star (rightPrimePowerTrace E v 1) * (E.normSeq v : ℂ) ^ (-s) := by simp [localLogEulerTerm]
  unfold localLogEuler
  rw [Summable.tsum_eq_zero_add hsum_norm.of_norm, hterm0, add_sub_cancel_left]
  set r : ℝ := (E.normSeq v : ℝ) ^ (E.leftExponent + E.rightExponent - s.re)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (primeNorm_cast_real_pos (E.normSeq v) hq).le _
  have hr1 : r < 1 := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (primeNorm_cast_real_gt_one (E.normSeq v) hq)
      (by linarith : E.leftExponent + E.rightExponent - s.re < 0)
    rwa [Real.rpow_zero] at hlt
  have hshift := (summable_nat_add_iff 1).mpr hsum_norm
  calc
    ‖∑' m : ℕ, localLogEulerTerm E v (m + 1) s‖
        ≤ ∑' m : ℕ, ‖localLogEulerTerm E v (m + 1) s‖ := norm_tsum_le_tsum_norm hshift
    _ ≤ ∑' m : ℕ, (E.leftRank : ℝ) * (E.rightRank : ℝ) * (r ^ (m + 2) / ((m : ℝ) + 2)) := by
          refine Summable.tsum_le_tsum (fun m => ?_) hshift
            ((summable_primeSquareTail r hr0 hr1).mul_left ((E.leftRank : ℝ) * (E.rightRank : ℝ)))
          have hb := norm_localLogEulerTerm_le E v hq hmaj (m + 1) s
          have hrew : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by
            push_cast
            ring
          rw [hrew] at hb
          simpa [mul_div_assoc] using hb
    _ = (E.leftRank : ℝ) * (E.rightRank : ℝ) * primeSquareTailSeries r := tsum_mul_left
    _ ≤ (E.leftRank : ℝ) * (E.rightRank : ℝ) * (r ^ 2 / (2 * (1 - r))) :=
          mul_le_mul_of_nonneg_left (primeSquareTailSeries_le r hr0 hr1) (by positivity)
private lemma summable_and_tsum_trace_sq_le (d q : ℕ) (hq : 2 ≤ q) (θ σ : ℝ)
    (hθ : 2 * θ < σ) (f : ℕ → ℂ) (hf : ∀ i : ℕ, ‖f i‖ ≤ (q : ℝ) ^ θ) :
    Summable (fun m : ℕ => ‖∑ i ∈ Finset.range d, (f i) ^ (m + 1)‖ ^ 2 *
    (q : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1)) ∧
    (∑' m : ℕ, ‖∑ i ∈ Finset.range d, (f i) ^ (m + 1)‖ ^ 2 *
    (q : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1)) ≤
    ((d : ℝ) ^ 2 * (q : ℝ) ^ (2 * θ - σ)) * (1 - (q : ℝ) ^ (2 * θ - σ))⁻¹ := by
  have hqpos := primeNorm_cast_real_pos q hq
  set r : ℝ := (q : ℝ) ^ (2 * θ - σ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hqpos.le _
  have hr1 : r < 1 := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (primeNorm_cast_real_gt_one q hq)
      (by linarith : 2 * θ - σ < 0)
    rwa [Real.rpow_zero] at hlt
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((d : ℝ) ^ 2 * r)
  have hterm_le : ∀ m : ℕ, ‖∑ i ∈ Finset.range d, (f i) ^ (m + 1)‖ ^ 2 *
    (q : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1) ≤ ((d : ℝ) ^ 2 * r) * r ^ m := by
    intro m
    have hsq : ‖∑ i ∈ Finset.range d, (f i) ^ (m + 1)‖ ^ 2 ≤
      (d : ℝ) ^ 2 * (((q : ℝ) ^ θ) ^ (m + 1)) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_finset_pow_sum_le d q θ f hf (m + 1)) 2).trans_eq
      (by ring)
    have hrpow : (((q : ℝ) ^ θ) ^ (m + 1)) ^ 2 * (q : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) =
      r ^ (m + 1) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ θ) (m + 1), ← Real.rpow_mul hqpos.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos,
        ← Real.rpow_natCast r (m + 1), ← Real.rpow_mul hqpos.le]
      congr 1
      push_cast
      ring
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hnum : ‖∑ i ∈ Finset.range d, (f i) ^ (m + 1)‖ ^ 2 *
      (q : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) ≤ (d : ℝ) ^ 2 * r ^ (m + 1) := by
      refine (mul_le_mul_of_nonneg_right hsq (by positivity)).trans_eq ?_
      rw [mul_assoc, hrpow]
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hm1).trans_eq (by ring)
  have hsum := Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le hgeom.summable
  refine ⟨hsum, ?_⟩
  rw [← hgeom.tsum_eq]
  exact Summable.tsum_le_tsum hterm_le hsum hgeom.summable
private lemma summable_selfRankinLocalLogLeft_terms {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (σ : ℝ) (hexp : IsUnitaryExponentBounded E) (hmaj : IsSatakeMajorized E)
    (hσ : 1 < σ) : Summable (fun m : ℕ => ‖leftPrimePowerTrace E v (m + 1)‖ ^ 2 *
    (E.normSeq v : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1)) :=
  (summable_and_tsum_trace_sq_le E.leftRank (E.normSeq v) (hexp.2.2.2 v) E.leftExponent σ
    (by linarith [hexp.2.1]) (E.leftSatake v) (hmaj.1 v)).1
private lemma summable_selfRankinLocalLogRight_terms {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (σ : ℝ) (hexp : IsUnitaryExponentBounded E) (hmaj : IsSatakeMajorized E)
    (hσ : 1 < σ) : Summable (fun m : ℕ => ‖rightPrimePowerTrace E v (m + 1)‖ ^ 2 *
    (E.normSeq v : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1)) :=
  (summable_and_tsum_trace_sq_le E.rightRank (E.normSeq v) (hexp.2.2.2 v) E.rightExponent σ
    (by linarith [hexp.2.2.1]) (E.rightSatake v) (hmaj.2.1 v)).1
/-- Nonnegativity of both local self-Rankin logarithmic weights. -/
theorem selfRankinLocalLog_nonneg {V : Type*} (E : CuspidalAbscissaPair V) (v : V) (σ : ℝ) :
    0 ≤ selfRankinLocalLogLeft E v σ ∧ 0 ≤ selfRankinLocalLogRight E v σ :=
  ⟨tsum_nonneg fun _ => by positivity, tsum_nonneg fun _ => by positivity⟩
/-- Arithmetic-geometric mean bound on `||localLogEuler E v s||` via self-Rankin logs. -/
theorem norm_localLogEuler_le_selfRankin_avg {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (s : ℂ) (hexp : IsUnitaryExponentBounded E) (hmaj : IsSatakeMajorized E)
    (hs : 1 < s.re) : ‖localLogEuler E v s‖ ≤
    (selfRankinLocalLogLeft E v s.re + selfRankinLocalLogRight E v s.re) / 2 := by
  have hq := hexp.2.2.2 v
  have hqpos := primeNorm_cast_real_pos (E.normSeq v) hq
  have hsum_term := summable_norm_localLogEulerTerm E v s hq hmaj (lt_trans hexp.1.2.2.2.2 hs)
  have hsum_L := summable_selfRankinLocalLogLeft_terms E v s.re hexp hmaj hs
  have hsum_R := summable_selfRankinLocalLogRight_terms E v s.re hexp hmaj hs
  refine (norm_tsum_le_tsum_norm hsum_term).trans ?_
  have htsum_eq : (∑' m : ℕ, (‖leftPrimePowerTrace E v (m + 1)‖ ^ 2 *
    (E.normSeq v : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s.re)) / ((m : ℝ) + 1) +
    ‖rightPrimePowerTrace E v (m + 1)‖ ^ 2 *
    (E.normSeq v : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s.re)) / ((m : ℝ) + 1)) / 2) =
    (selfRankinLocalLogLeft E v s.re + selfRankinLocalLogRight E v s.re) / 2 := by
    rw [tsum_div_const, Summable.tsum_add hsum_L hsum_R]
    rfl
  rw [← htsum_eq]
  refine Summable.tsum_le_tsum (fun m => ?_) hsum_term ((hsum_L.add hsum_R).div_const 2)
  unfold localLogEulerTerm
  have hm1 : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by norm_cast
  have hcpow_norm : ‖(E.normSeq v : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))‖ =
    (E.normSeq v : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s.re)) := by
    rw [primeNorm_cpow_neg_nat_mul (E.normSeq v) hq (m + 1) s, norm_pow,
      norm_primeNorm_cpow_neg (E.normSeq v) hq s,
      ← Real.rpow_natCast ((E.normSeq v : ℝ) ^ (-s.re)) (m + 1), ← Real.rpow_mul hqpos.le]
    congr 1
    ring
  rw [norm_div, hm1, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_mul, norm_mul, norm_star, hcpow_norm]
  set a := ‖leftPrimePowerTrace E v (m + 1)‖
  set b := ‖rightPrimePowerTrace E v (m + 1)‖
  set w := (E.normSeq v : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s.re))
  have h2 : (2 * a * b) * w ≤ (a ^ 2 + b ^ 2) * w :=
    mul_le_mul_of_nonneg_right (two_mul_le_add_sq a b) (Real.rpow_nonneg hqpos.le _)
  have hrew : (a ^ 2 * w / ((m : ℝ) + 1) + b ^ 2 * w / ((m : ℝ) + 1)) / 2 =
    ((a ^ 2 * w + b ^ 2 * w) / 2) / ((m : ℝ) + 1) := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
/-! ### Section 3: Partial Euler Products, Number Fields, and Jacquet-Shalika Theorem 5.3 -/
/-- Partial logarithmic Rankin-Selberg series outside a bad set `S : Set V`. -/
noncomputable def partialLogRankinL {V : Type*} (E : CuspidalAbscissaPair V)
  (S : Set V) (s : ℂ) : ℂ := ∑' v : ↑Sᶜ, localLogEuler E v.1 s
/-- Partial Rankin-Selberg Euler product `exp(partialLogRankinL E S s)`. -/
noncomputable def partialRankinL {V : Type*} (E : CuspidalAbscissaPair V)
  (S : Set V) (s : ℂ) : ℂ := Complex.exp (partialLogRankinL E S s)
/-- Global self-Rankin logarithmic modulus majorant `M^S(sigma)` outside `S`. -/
noncomputable def rankinLogMajorant {V : Type*} (E : CuspidalAbscissaPair V)
  (S : Set V) (σ : ℝ) : ℝ := ((∑' v : ↑Sᶜ, selfRankinLocalLogLeft E v.1 σ) +
  (∑' v : ↑Sᶜ, selfRankinLocalLogRight E v.1 σ)) / 2
/-- Absolute `Q`-degree `[F : Q] * m * n` of the Rankin-Selberg tensor Euler product over `F`. -/
noncomputable def numberFieldTensorDegree (F : Type*) [Field F] [NumberField F] {V : Type*}
  (E : CuspidalAbscissaPair V) : ℕ := Module.finrank ℚ F * E.leftRank * E.rightRank
/-- When the excluded set `S` is `Set.univ`, the partial logarithmic sum vanishes. -/
@[scoped simp] theorem partialLogRankinL_univ {V : Type*} (E : CuspidalAbscissaPair V) (s : ℂ) :
    partialLogRankinL E Set.univ s = 0 := by simp [partialLogRankinL]
/-- When the excluded set `S` is `Set.univ`, the partial Euler product equals `1`. -/
@[scoped simp] theorem partialRankinL_univ {V : Type*} (E : CuspidalAbscissaPair V) (s : ℂ) :
    partialRankinL E Set.univ s = 1 := by simp [partialRankinL]
/-- Every cuspidal rank pair (`m, n >= 2`) over a number field `F` has tensor degree `>= 4`. -/
theorem numberFieldTensorDegree_ge_four (F : Type*) [Field F] [NumberField F] {V : Type*}
    (E : CuspidalAbscissaPair V) (hrank : IsCuspidalRankExponent E) :
    0 < Module.finrank ℚ F ∧ 4 ≤ numberFieldTensorDegree F E := by
  have hfin : 0 < Module.finrank ℚ F := Module.finrank_pos
  refine ⟨hfin, ?_⟩
  unfold numberFieldTensorDegree
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.succ_le_of_lt hfin) (Nat.mul_le_mul hrank.1 hrank.2.1)
/-- Finite-set Euler product agreement on any `T : Finset V` above `theta_1 + theta_2`. -/
theorem exp_sum_localLogEuler_eq_prod {V : Type*} (E : CuspidalAbscissaPair V)
    (T : Finset V) (s : ℂ) (hq : ∀ v ∈ T, 2 ≤ E.normSeq v) (hmaj : IsSatakeMajorized E)
    (hs : E.leftExponent + E.rightExponent < s.re) :
    Complex.exp (∑ v ∈ T, localLogEuler E v s) = ∏ v ∈ T, localEulerFactor E v s := by
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl fun v hv =>
    exp_localLogEuler_eq_localEulerFactor E v s (hq v hv) hmaj hs
/-- Finite-support agreement when `localLogEuler` vanishes outside `T : Finset ↑Sᶜ`. -/
theorem partialRankinL_eq_finset_prod_of_support_subset {V : Type*}
    (E : CuspidalAbscissaPair V) (S : Set V) (T : Finset ↑Sᶜ) (s : ℂ)
    (hq : ∀ v ∈ T, 2 ≤ E.normSeq v.1) (hmaj : IsSatakeMajorized E)
    (hs : E.leftExponent + E.rightExponent < s.re)
    (hsupp : ∀ v : ↑Sᶜ, v ∉ T → localLogEuler E v.1 s = 0) :
    partialRankinL E S s = ∏ v ∈ T, localEulerFactor E v.1 s := by
  unfold partialRankinL partialLogRankinL
  rw [tsum_eq_sum hsupp, Complex.exp_sum]
  exact Finset.prod_congr rfl fun v hv =>
    exp_localLogEuler_eq_localEulerFactor E v.1 s (hq v hv) hmaj hs
/-- Convergent infinite Euler product (`HasProd`) under absolute log-Euler summability. -/
theorem hasProd_localEulerFactor_of_summable {V : Type*} (E : CuspidalAbscissaPair V)
    (S : Set V) (s : ℂ) (hq : ∀ v : ↑Sᶜ, 2 ≤ E.normSeq v.1) (hmaj : IsSatakeMajorized E)
    (hs : E.leftExponent + E.rightExponent < s.re)
    (hsum : Summable (fun v : ↑Sᶜ => ‖localLogEuler E v.1 s‖)) :
    HasProd (fun v : ↑Sᶜ => localEulerFactor E v.1 s) (partialRankinL E S s) := by
  have hprod : HasProd (fun v : ↑Sᶜ => Complex.exp (localLogEuler E v.1 s))
    (partialRankinL E S s) := hsum.of_norm.hasSum.cexp
  have hcongr : (fun v : ↑Sᶜ => Complex.exp (localLogEuler E v.1 s)) =
    fun v : ↑Sᶜ => localEulerFactor E v.1 s :=
    funext fun v => exp_localLogEuler_eq_localEulerFactor E v.1 s (hq v) hmaj hs
  rwa [hcongr] at hprod
/-- Global summability of `||localLogEuler E _ s||` outside any set `S : Set V` on `1 < s.re`. -/
theorem summable_norm_localLogEuler_outside {V : Type*} (E : CuspidalAbscissaPair V)
    (S : Set V) (s : ℂ) (hadm : IsUnitaryCuspidalPair E) (hs : 1 < s.re) :
    Summable (fun v : ↑Sᶜ => ‖localLogEuler E v.1 s‖) := by
  have hL : Summable (fun v : ↑Sᶜ => selfRankinLocalLogLeft E v.1 s.re) :=
    (hadm.2.2.1 s.re hs).comp_injective (Subtype.val_injective (p := fun v => v ∈ Sᶜ))
  have hR : Summable (fun v : ↑Sᶜ => selfRankinLocalLogRight E v.1 s.re) :=
    (hadm.2.2.2 s.re hs).comp_injective (Subtype.val_injective (p := fun v => v ∈ Sᶜ))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun v => norm_localLogEuler_le_selfRankin_avg E v.1 s hadm.1 hadm.2.1 hs)
    ((hL.add hR).div_const 2)
/-- Jacquet-Shalika Unconditional Half-Plane Convergence and Nonvanishing Theorem (`1 < s.re`). -/
theorem jacquet_shalika_abscissa_one_convergence {V : Type*} (S : Set V)
    (E : CuspidalAbscissaPair V) (hadm : IsUnitaryCuspidalPair E) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun v : ↑Sᶜ => ‖localLogEuler E v.1 s‖) ∧
    HasProd (fun v : ↑Sᶜ => localEulerFactor E v.1 s) (partialRankinL E S s) ∧
    partialRankinL E S s ≠ 0 ∧ Real.exp (-rankinLogMajorant E S s.re) ≤ ‖partialRankinL E S s‖ ∧
    ‖partialRankinL E S s‖ ≤ Real.exp (rankinLogMajorant E S s.re) := by
  have hsum := summable_norm_localLogEuler_outside E S s hadm hs
  have hprod := hasProd_localEulerFactor_of_summable E S s
    (fun v => hadm.1.2.2.2 v.1) hadm.2.1 (lt_trans hadm.1.1.2.2.2.2 hs) hsum
  have hL : Summable (fun v : ↑Sᶜ => selfRankinLocalLogLeft E v.1 s.re) :=
    (hadm.2.2.1 s.re hs).comp_injective (Subtype.val_injective (p := fun v => v ∈ Sᶜ))
  have hR : Summable (fun v : ↑Sᶜ => selfRankinLocalLogRight E v.1 s.re) :=
    (hadm.2.2.2 s.re hs).comp_injective (Subtype.val_injective (p := fun v => v ∈ Sᶜ))
  have htsum_eq : (∑' v : ↑Sᶜ, (selfRankinLocalLogLeft E v.1 s.re +
    selfRankinLocalLogRight E v.1 s.re) / 2) = rankinLogMajorant E S s.re := by
    rw [tsum_div_const, Summable.tsum_add hL hR]
    rfl
  have hnorm_sum : ‖partialLogRankinL E S s‖ ≤ rankinLogMajorant E S s.re :=
    (norm_tsum_le_tsum_norm hsum).trans (htsum_eq ▸ Summable.tsum_le_tsum
      (fun v => norm_localLogEuler_le_selfRankin_avg E v.1 s hadm.1 hadm.2.1 hs)
      hsum ((hL.add hR).div_const 2))
  have hre_bounds := abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm_sum)
  have hmod : ‖partialRankinL E S s‖ = Real.exp (partialLogRankinL E S s).re := Complex.norm_exp _
  exact ⟨hsum, hprod, Complex.exp_ne_zero _, hmod.symm ▸ Real.exp_le_exp.mpr hre_bounds.1,
    hmod.symm ▸ Real.exp_le_exp.mpr hre_bounds.2⟩
/-- Number-field specialization of Jacquet-Shalika half-plane convergence over `[NumberField F]`. -/
theorem jacquet_shalika_numberField_euler_product (F : Type*) [Field F] [NumberField F]
    {V : Type*} (S : Set V) [Finite S] (E : CuspidalAbscissaPair V)
    (hadm : IsUnitaryCuspidalPair E) (s : ℂ) (hs : 1 < s.re) :
    Set.Finite S ∧ 4 ≤ numberFieldTensorDegree F E ∧
    HasProd (fun v : ↑Sᶜ => localEulerFactor E v.1 s) (partialRankinL E S s) ∧
    partialRankinL E S s ≠ 0 ∧ Real.exp (-rankinLogMajorant E S s.re) ≤ ‖partialRankinL E S s‖ := by
  have hjs := jacquet_shalika_abscissa_one_convergence S E hadm s hs
  exact ⟨Set.toFinite S, (numberFieldTensorDegree_ge_four F E hadm.1.1).2,
    hjs.2.1, hjs.2.2.1, hjs.2.2.2.1⟩
/-- Enlarging a finite bad set `(S : Set V) [Finite S]` by any `Finset V` preserves finiteness. -/
theorem finite_badSet_union {V : Type*} (S : Set V) [Finite S] (Δ : Finset V) :
  Set.Finite (S ∪ (Δ : Set V)) := (Set.toFinite S).union Δ.finite_toSet
/-- Finite bad-set enlargement identity multiplying by local inverse Euler factors. -/
theorem partialRankinL_enlarge_finite_badSet (F : Type*) [Field F] [NumberField F]
    {V : Type*} (S : Set V) [Finite S] (Δ : Finset V) (hdisj : Disjoint S (Δ : Set V))
    (E : CuspidalAbscissaPair V) (hadm : IsUnitaryCuspidalPair E) (s : ℂ) (hs : 1 < s.re) :
    Set.Finite (S ∪ (Δ : Set V)) ∧ 4 ≤ numberFieldTensorDegree F E ∧
    partialRankinL E (S ∪ (Δ : Set V)) s =
    partialRankinL E S s * ∏ v ∈ Δ, localInverseEulerFactor E v s ∧
    partialRankinL E (S ∪ (Δ : Set V)) s ≠ 0 := by
  have hsum_U := (summable_norm_localLogEuler_outside E (S ∪ (Δ : Set V)) s hadm hs).of_norm
  classical
  have hmem : ∀ v ∈ Δ, v ∉ S := fun v hv hvS => Set.disjoint_left.mp hdisj hvS hv
  let e : ↑(S ∪ (Δ : Set V))ᶜ ⊕ ↑Δ ≃ ↑Sᶜ :=
    { toFun := Sum.elim (fun x => ⟨x.1, fun hxS => x.2 (Or.inl hxS)⟩)
        (fun x => ⟨x.1, hmem x.1 x.2⟩),
      invFun := fun y => if hy : y.1 ∈ Δ then Sum.inr ⟨y.1, hy⟩
        else Sum.inl ⟨y.1, fun hu => hu.elim y.2 fun hD => hy hD⟩,
      left_inv := fun z => by
        cases z with
        | inl x => simp [show x.1 ∉ Δ from fun hx => x.2 (Or.inr hx)]
        | inr x => simp [x.2],
      right_inv := fun y => by
        by_cases hy : y.1 ∈ Δ
        · simp [hy]
        · simp [hy] }
  have hfin_eq : (∑' x : ↑Δ, localLogEuler E x.1 s) = ∑ v ∈ Δ, localLogEuler E v s := by
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach Δ fun v => localLogEuler E v s
  have htsum_split : partialLogRankinL E S s =
    partialLogRankinL E (S ∪ (Δ : Set V)) s + ∑ v ∈ Δ, localLogEuler E v s := by
    unfold partialLogRankinL
    rw [← e.tsum_eq (fun y : ↑Sᶜ => localLogEuler E y.1 s),
      Summable.tsum_sum hsum_U (hasSum_fintype _).summable]
    exact congrArg (partialLogRankinL E (S ∪ (Δ : Set V)) s + ·) hfin_eq
  have hexp_S : partialRankinL E S s =
    partialRankinL E (S ∪ (Δ : Set V)) s * ∏ v ∈ Δ, localEulerFactor E v s := by
    unfold partialRankinL
    rw [htsum_split, Complex.exp_add, exp_sum_localLogEuler_eq_prod E Δ s
      (fun v _ => hadm.1.2.2.2 v) hadm.2.1 (lt_trans hadm.1.1.2.2.2.2 hs)]
  have hprod_cancel :
    (∏ v ∈ Δ, localEulerFactor E v s) * (∏ v ∈ Δ, localInverseEulerFactor E v s) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ => (localEulerFactor_ne_zero_of_isNonPolar E v s
      (isNonPolarAtAbscissa_of_one_lt_re E v s hadm.1 hadm.2.1 hs)).2.2
  refine ⟨finite_badSet_union S Δ, (numberFieldTensorDegree_ge_four F E hadm.1.1).2,
    ?_, Complex.exp_ne_zero _⟩
  rw [hexp_S, mul_assoc, hprod_cancel, mul_one]
/-! ### Section 4: Self-Rankin `3-4-1` Positivity and Shahidi Boundary Nonvanishing -/
/-- Diagonal self-Rankin pair `pi_1 x tilde pi_1` associated to the left component of `E`. -/
def selfRankinPair {V : Type*} (E : CuspidalAbscissaPair V) : CuspidalAbscissaPair V :=
  { leftRank := E.leftRank, rightRank := E.leftRank,
    leftExponent := E.leftExponent, rightExponent := E.leftExponent,
    normSeq := E.normSeq, leftSatake := E.leftSatake, rightSatake := E.leftSatake }
/-- Admissibility of `selfRankinPair E` whenever `E` is an admissible unitary cuspidal pair. -/
theorem isUnitaryCuspidalPair_selfRankinPair {V : Type*} (E : CuspidalAbscissaPair V)
    (hadm : IsUnitaryCuspidalPair E) : IsUnitaryCuspidalPair (selfRankinPair E) := by
  refine ⟨⟨⟨hadm.1.1.1, hadm.1.1.1, hadm.1.1.2.2.1, hadm.1.1.2.2.1, ?_⟩,
    hadm.1.2.1, hadm.1.2.1, hadm.1.2.2.2⟩,
    ⟨hadm.2.1.1, hadm.2.1.1, hadm.2.1.2.2.1, hadm.2.1.2.2.1⟩, hadm.2.2.1, hadm.2.2.1⟩
  simp only [selfRankinPair]
  linarith [hadm.1.2.1]
/-- Classical trigonometric inequality `0 <= 3 + 4 * cos theta + cos (2 * theta)`. -/
theorem three_four_one_trig_nonneg (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  have hid : 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  rw [hid]
  positivity
private lemma re_localLogEuler_selfRankin {V : Type*} (E : CuspidalAbscissaPair V)
    (v : V) (σ t : ℝ) (hexp : IsUnitaryExponentBounded E) (hmaj : IsSatakeMajorized E)
    (hσ : 1 < σ) : (localLogEuler (selfRankinPair E) v ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
    ∑' m : ℕ, (‖leftPrimePowerTrace E v (m + 1)‖ ^ 2 *
    (E.normSeq v : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1)) *
    Real.cos (((m + 1 : ℕ) : ℝ) * t * Real.log (E.normSeq v : ℝ)) := by
  have hmaj_self : IsSatakeMajorized (selfRankinPair E) := ⟨hmaj.1, hmaj.1, hmaj.2.2.1, hmaj.2.2.1⟩
  have hs_re : (selfRankinPair E).leftExponent + (selfRankinPair E).rightExponent <
    ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simp only [selfRankinPair, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    linarith [hexp.2.1]
  have hsum_c := (summable_norm_localLogEulerTerm (selfRankinPair E) v
    ((σ : ℂ) + (t : ℂ) * Complex.I) (hexp.2.2.2 v) hmaj_self hs_re).of_norm
  unfold localLogEuler
  change Complex.reCLM (∑' m : ℕ,
    localLogEulerTerm (selfRankinPair E) v m ((σ : ℂ) + (t : ℂ) * Complex.I)) = _
  rw [Complex.reCLM.map_tsum hsum_c]
  congr 1
  ext m
  change (localLogEulerTerm (selfRankinPair E) v m ((σ : ℂ) + (t : ℂ) * Complex.I)).re = _
  unfold localLogEulerTerm
  have htrace_sq : leftPrimePowerTrace (selfRankinPair E) v (m + 1) *
    star (rightPrimePowerTrace (selfRankinPair E) v (m + 1)) =
    ((‖leftPrimePowerTrace E v (m + 1)‖ ^ 2 : ℝ) : ℂ) := by
    change leftPrimePowerTrace E v (m + 1) * star (leftPrimePowerTrace E v (m + 1)) = _
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hm_real : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by norm_cast
  change (leftPrimePowerTrace (selfRankinPair E) v (m + 1) *
    star (rightPrimePowerTrace (selfRankinPair E) v (m + 1)) *
    (E.normSeq v : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) /
    ((m : ℂ) + 1)).re = _
  rw [htrace_sq, hm_real, div_eq_mul_inv, ← Complex.ofReal_inv]
  set z := (E.normSeq v : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
  have hcomm : ((‖leftPrimePowerTrace E v (m + 1)‖ ^ 2 : ℝ) : ℂ) * z * (((m : ℝ) + 1)⁻¹ : ℝ) =
    (((‖leftPrimePowerTrace E v (m + 1)‖ ^ 2 * ((m : ℝ) + 1)⁻¹ : ℝ)) : ℂ) * z := by
    push_cast
    ring
  rw [hcomm, Complex.re_ofReal_mul,
    primeNorm_cpow_re_eq_rpow_mul_cos (E.normSeq v) (hexp.2.2.2 v) (m + 1) σ t]
  ring
/-- Unconditional `3-4-1` logarithmic and modulus positivity for self-Rankin Euler products. -/
theorem selfRankin_three_four_one_positivity {V : Type*} (E : CuspidalAbscissaPair V)
    (S : Set V) (hadm : IsUnitaryCuspidalPair E) (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * Real.log ‖partialRankinL (selfRankinPair E) S (σ : ℂ)‖ +
    4 * Real.log ‖partialRankinL (selfRankinPair E) S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
    Real.log ‖partialRankinL (selfRankinPair E) S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ∧
    1 ≤ ‖partialRankinL (selfRankinPair E) S (σ : ℂ)‖ ^ 3 *
    ‖partialRankinL (selfRankinPair E) S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
    ‖partialRankinL (selfRankinPair E) S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ := by
  have hself := isUnitaryCuspidalPair_selfRankinPair E hadm
  let pt : ℝ → ℂ := fun τ => (σ : ℂ) + (τ : ℂ) * Complex.I
  have hpt0 : (σ : ℂ) = pt 0 := by simp [pt]
  have hpt1 : (σ : ℂ) + (t : ℂ) * Complex.I = pt t := rfl
  have hpt2 : (σ : ℂ) + 2 * (t : ℂ) * Complex.I = pt (2 * t) := by
    dsimp [pt]
    push_cast
    ring
  rw [hpt2, hpt1, hpt0]
  have hlog_eq : ∀ z : ℂ, Real.log ‖partialRankinL (selfRankinPair E) S z‖ =
    (partialLogRankinL (selfRankinPair E) S z).re := fun z => by
    unfold partialRankinL
    rw [Complex.norm_exp, Real.log_exp]
  rw [hlog_eq (pt 0), hlog_eq (pt t), hlog_eq (pt (2 * t))]
  have hsum : ∀ τ : ℝ, Summable (fun v : ↑Sᶜ => localLogEuler (selfRankinPair E) v.1 (pt τ)) :=
    fun τ => (summable_norm_localLogEuler_outside (selfRankinPair E) S (pt τ) hself
      (by simpa [pt] using hσ)).of_norm
  have hsr := fun τ : ℝ => Complex.reCLM.summable (hsum τ)
  have hnonneg : 0 ≤ 3 * (partialLogRankinL (selfRankinPair E) S (pt 0)).re +
    4 * (partialLogRankinL (selfRankinPair E) S (pt t)).re +
    (partialLogRankinL (selfRankinPair E) S (pt (2 * t))).re := by
    change 0 ≤ 3 * Complex.reCLM (∑' v : ↑Sᶜ, localLogEuler (selfRankinPair E) v.1 (pt 0)) +
      4 * Complex.reCLM (∑' v : ↑Sᶜ, localLogEuler (selfRankinPair E) v.1 (pt t)) +
      Complex.reCLM (∑' v : ↑Sᶜ, localLogEuler (selfRankinPair E) v.1 (pt (2 * t)))
    rw [Complex.reCLM.map_tsum (hsum 0), Complex.reCLM.map_tsum (hsum t),
      Complex.reCLM.map_tsum (hsum (2 * t)), ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add ((hsr 0).mul_left 3) ((hsr t).mul_left 4),
      ← Summable.tsum_add (((hsr 0).mul_left 3).add ((hsr t).mul_left 4)) (hsr (2 * t))]
    refine tsum_nonneg fun v => ?_
    change 0 ≤ 3 * (localLogEuler (selfRankinPair E) v.1 (pt 0)).re +
      4 * (localLogEuler (selfRankinPair E) v.1 (pt t)).re +
      (localLogEuler (selfRankinPair E) v.1 (pt (2 * t))).re
    rw [re_localLogEuler_selfRankin E v.1 σ 0 hadm.1 hadm.2.1 hσ,
      re_localLogEuler_selfRankin E v.1 σ t hadm.1 hadm.2.1 hσ,
      re_localLogEuler_selfRankin E v.1 σ (2 * t) hadm.1 hadm.2.1 hσ]
    have hbase := summable_selfRankinLocalLogLeft_terms E v.1 σ hadm.1 hadm.2.1 hσ
    have hcos_sum : ∀ τ : ℝ, Summable (fun m : ℕ => (‖leftPrimePowerTrace E v.1 (m + 1)‖ ^ 2 *
      (E.normSeq v.1 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1)) *
      Real.cos (((m + 1 : ℕ) : ℝ) * τ * Real.log (E.normSeq v.1 : ℝ))) := fun τ =>
      Summable.of_norm_bounded hbase fun m => by
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add ((hcos_sum 0).mul_left 3) ((hcos_sum t).mul_left 4),
      ← Summable.tsum_add (((hcos_sum 0).mul_left 3).add ((hcos_sum t).mul_left 4))
      (hcos_sum (2 * t))]
    refine tsum_nonneg fun m => ?_
    set w := ‖leftPrimePowerTrace E v.1 (m + 1)‖ ^ 2 *
      (E.normSeq v.1 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1)
    set θ := ((m + 1 : ℕ) : ℝ) * t * Real.log (E.normSeq v.1 : ℝ)
    have hcos2 : Real.cos (((m + 1 : ℕ) : ℝ) * (2 * t) * Real.log (E.normSeq v.1 : ℝ)) =
      Real.cos (2 * θ) := by
      congr 1
      dsimp [θ]
      ring
    simp only [mul_zero, zero_mul, Real.cos_zero, hcos2]
    have hcomb : 3 * (w * 1) + 4 * (w * Real.cos θ) + w * Real.cos (2 * θ) =
      w * (3 + 4 * Real.cos θ + Real.cos (2 * θ)) := by ring
    rw [hcomb]
    exact mul_nonneg (by positivity) (three_four_one_trig_nonneg θ)
  refine ⟨hnonneg, ?_⟩
  unfold partialRankinL
  rw [Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.one_le_exp ?_
  push_cast
  exact hnonneg
/-- Data-only boundary Laurent-order and modulus-scale configuration for a `3-4-1` triple. -/
@[scoped ext]
structure ShahidiBoundaryOrders where
  /-- Right-sided pole order `r_0` of the central factor at `s = 1`. -/
  centralPoleOrder : ℤ
  /-- Vanishing order `z_1` of the target factor at `s = 1 + i t`. -/
  targetVanishingOrder : ℤ
  /-- Right-sided pole order `r_2` of the double-shifted factor at `s = 1 + 2 i t`. -/
  doubleShiftPoleOrder : ℤ
  /-- Positive asymptotic scale constant `C_0` at `s = 1`. -/
  centralScale : ℝ
  /-- Positive asymptotic scale constant `C_1` at `s = 1 + i t`. -/
  targetScale : ℝ
  /-- Positive asymptotic scale constant `C_2` at `s = 1 + 2 i t`. -/
  doubleShiftScale : ℝ
  /-- Nonzero imaginary ordinate `t` on the boundary line `Re(s) = 1`. -/
  imaginaryShift : ℝ
/-- Default inhabited instance on `ShahidiBoundaryOrders`. -/
scoped instance instInhabitedShahidiBoundaryOrders : Inhabited ShahidiBoundaryOrders :=
  ⟨{ centralPoleOrder := 1, targetVanishingOrder := 0, doubleShiftPoleOrder := 0,
     centralScale := 1, targetScale := 1, doubleShiftScale := 1, imaginaryShift := 1 }⟩
/-- Total `3-4-1` weighted pole budget `3 * r_0 + r_2`. -/
def weightedPoleBudget (B : ShahidiBoundaryOrders) : ℤ :=
  3 * B.centralPoleOrder + B.doubleShiftPoleOrder
/-- Positivity of the three asymptotic scales and nonvanishing ordinate `t != 0`. -/
def IsPositiveScaleOrders (B : ShahidiBoundaryOrders) : Prop :=
  0 < B.centralScale ∧ 0 < B.targetScale ∧ 0 < B.doubleShiftScale ∧ B.imaginaryShift ≠ 0
/-- Compatibility of a boundary order configuration with the `3-4-1` Landau-Shahidi law. -/
def IsLandauShahidiCompatible (B : ShahidiBoundaryOrders) : Prop := IsPositiveScaleOrders B ∧
  4 * B.targetVanishingOrder ≤ 3 * B.centralPoleOrder + B.doubleShiftPoleOrder ∧
  1 ≤ B.centralScale ^ 3 * B.targetScale ^ 4 * B.doubleShiftScale
/-- Subcritical non-polar boundary regime (`0 <= z_1` and `3 * r_0 + r_2 <= 3`). -/
def IsNonPolarBoundaryOrders (B : ShahidiBoundaryOrders) : Prop :=
  IsLandauShahidiCompatible B ∧ 0 ≤ B.targetVanishingOrder ∧
  3 * B.centralPoleOrder + B.doubleShiftPoleOrder ≤ 3
/-- Every `IsNonPolarBoundaryOrders` configuration forces exact vanishing order `z_1 = 0`. -/
theorem targetVanishingOrder_eq_zero_of_nonPolar (B : ShahidiBoundaryOrders)
    (hB : IsNonPolarBoundaryOrders B) : B.targetVanishingOrder = 0 := by
  have h4 := le_trans hB.1.2.1 hB.2.2
  have h0 := hB.2.1
  omega
private lemma landau_shahidi_order_le_of_nhds (δ C₀ C₁ C₂ : ℝ) (r₀ z₁ r₂ : ℤ)
    (f₀ f₁ f₂ : ℝ → ℝ) (hδ : 0 < δ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hpos : ∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ → 0 < f₀ σ ∧ 0 < f₁ σ ∧ 0 < f₂ σ)
    (htrig : ∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ →
    0 ≤ 3 * Real.log (f₀ σ) + 4 * Real.log (f₁ σ) + Real.log (f₂ σ))
    (hb₀ : ∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ → (σ - 1) ^ r₀ * f₀ σ ≤ C₀)
    (hb₁ : ∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ → f₁ σ ≤ C₁ * (σ - 1) ^ z₁)
    (hb₂ : ∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ → (σ - 1) ^ r₂ * f₂ σ ≤ C₂) : 4 * z₁ ≤ 3 * r₀ + r₂ := by
  by_contra hlt
  push Not at hlt
  have hk_real : (1 : ℝ) ≤ ((4 * z₁ - 3 * r₀ - r₂ : ℤ) : ℝ) := by exact_mod_cast (by omega)
  let M : ℝ := 3 * Real.log C₀ + 4 * Real.log C₁ + Real.log C₂
  let ε : ℝ := min (min (δ / 2) (1 / 2)) (Real.exp (-(|M| + 2)))
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by norm_num)) (Real.exp_pos _)
  have hε_le_δ : ε ≤ δ := by
    have h1 : ε ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hlog_ε : Real.log ε ≤ -(|M| + 2) := (Real.log_le_iff_le_exp hε_pos).mpr (min_le_right _ _)
  let σ : ℝ := 1 + ε
  have hσ1 : 1 < σ := by linarith [hε_pos]
  have hσ2 : σ ≤ 1 + δ := by linarith [hε_le_δ]
  have hσ_sub : σ - 1 = ε := by ring
  obtain ⟨hp0, hp1, hp2⟩ := hpos σ hσ1 hσ2
  have hlog_p : ∀ (y C : ℝ) (r : ℤ), 0 < y → 0 < C → (σ - 1) ^ r * y ≤ C →
    Real.log y ≤ Real.log C - (r : ℝ) * Real.log ε := fun y C r hy hC hm => by
    rw [hσ_sub] at hm
    rw [← Real.log_zpow, ← Real.log_div hC.ne' (zpow_pos hε_pos r).ne']
    exact Real.log_le_log hy ((le_div_iff₀' (zpow_pos hε_pos r)).mpr hm)
  have hlog0 := hlog_p (f₀ σ) C₀ r₀ hp0 hC₀ (hb₀ σ hσ1 hσ2)
  have hlog2 := hlog_p (f₂ σ) C₂ r₂ hp2 hC₂ (hb₂ σ hσ1 hσ2)
  have hlog1 : Real.log (f₁ σ) ≤ Real.log C₁ + (z₁ : ℝ) * Real.log ε := by
    have hmul := hb₁ σ hσ1 hσ2
    rw [hσ_sub] at hmul
    rw [← Real.log_zpow, ← Real.log_mul hC₁.ne' (zpow_pos hε_pos z₁).ne']
    exact Real.log_le_log hp1 hmul
  have hcast : ((4 * z₁ - 3 * r₀ - r₂ : ℤ) : ℝ) = 4 * (z₁ : ℝ) - 3 * (r₀ : ℝ) - (r₂ : ℝ) := by
    push_cast
    ring
  have hk_mul : ((4 * z₁ - 3 * r₀ - r₂ : ℤ) : ℝ) * Real.log ε ≤ 1 * Real.log ε :=
    mul_le_mul_of_nonpos_right hk_real (by linarith [abs_nonneg M])
  have hsum_le : 3 * Real.log (f₀ σ) + 4 * Real.log (f₁ σ) + Real.log (f₂ σ) ≤
    M + ((4 * z₁ - 3 * r₀ - r₂ : ℤ) : ℝ) * Real.log ε := by
    rw [hcast]
    dsimp [M]
    linarith
  linarith [htrig σ hσ1 hσ2, le_abs_self M]
/-- Landau-de la Vallee Poussin-Shahidi `3-4-1` pole-zero order bound on `(1, 2]`. -/
theorem landau_shahidi_three_four_one_order_le (C₀ C₁ C₂ : ℝ) (r₀ z₁ r₂ : ℤ)
    (f₀ f₁ f₂ : ℝ → ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hpos : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → 0 < f₀ σ ∧ 0 < f₁ σ ∧ 0 < f₂ σ)
    (htrig : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    0 ≤ 3 * Real.log (f₀ σ) + 4 * Real.log (f₁ σ) + Real.log (f₂ σ))
    (hb₀ : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → (σ - 1) ^ r₀ * f₀ σ ≤ C₀)
    (hb₁ : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → f₁ σ ≤ C₁ * (σ - 1) ^ z₁)
    (hb₂ : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → (σ - 1) ^ r₂ * f₂ σ ≤ C₂) : 4 * z₁ ≤ 3 * r₀ + r₂ := by
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  exact landau_shahidi_order_le_of_nhds 1 C₀ C₁ C₂ r₀ z₁ r₂ f₀ f₁ f₂ zero_lt_one hC₀ hC₁ hC₂
    (by simpa [h2] using hpos) (by simpa [h2] using htrig) (by simpa [h2] using hb₀)
    (by simpa [h2] using hb₁) (by simpa [h2] using hb₂)
/-- Weighted pole-budget order theorem (`4 * z_1 <= rCentral + rDouble`), forcing `z_1 = 0`. -/
theorem shahidi_weighted_pole_budget_vanishing_eq_zero (C₀ C₁ C₂ : ℝ)
    (rCentral z₁ rDouble : ℤ) (g₀ f₁ g₂ : ℝ → ℝ)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hz₁ : 0 ≤ z₁)
    (hpos : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → 0 < g₀ σ ∧ 0 < f₁ σ ∧ 0 < g₂ σ)
    (htrig : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → 0 ≤ Real.log (g₀ σ) + 4 * Real.log (f₁ σ) + Real.log (g₂ σ))
    (hb₀ : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → (σ - 1) ^ rCentral * g₀ σ ≤ C₀)
    (hb₁ : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → f₁ σ ≤ C₁ * (σ - 1) ^ z₁)
    (hb₂ : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → (σ - 1) ^ rDouble * g₂ σ ≤ C₂) :
    4 * z₁ ≤ rCentral + rDouble ∧ (rCentral + rDouble ≤ 3 → z₁ = 0) := by
  have hord : 4 * z₁ ≤ 3 * (0 : ℤ) + (rCentral + rDouble) := by
    refine landau_shahidi_three_four_one_order_le 1 C₁ (C₀ * C₂) 0 z₁ (rCentral + rDouble)
      (fun _ => 1) f₁ (fun σ => g₀ σ * g₂ σ) zero_lt_one hC₁ (mul_pos hC₀ hC₂)
      (fun σ h1 h2 =>
        ⟨zero_lt_one, (hpos σ h1 h2).2.1, mul_pos (hpos σ h1 h2).1 (hpos σ h1 h2).2.2⟩)
      (fun σ h1 h2 => ?_) (fun _ _ _ => by simp) hb₁ (fun σ h1 h2 => ?_)
    · rw [Real.log_one, mul_zero, zero_add,
        Real.log_mul (hpos σ h1 h2).1.ne' (hpos σ h1 h2).2.2.ne']
      linarith [htrig σ h1 h2]
    · have hsub : 0 < σ - 1 := by linarith
      rw [zpow_add₀ hsub.ne']
      refine (by ring : (σ - 1) ^ rCentral * (σ - 1) ^ rDouble * (g₀ σ * g₂ σ) =
        ((σ - 1) ^ rCentral * g₀ σ) * ((σ - 1) ^ rDouble * g₂ σ)).trans_le ?_
      exact mul_le_mul (hb₀ σ h1 h2) (hb₂ σ h1 h2)
        (mul_nonneg (zpow_nonneg hsub.le _) (hpos σ h1 h2).2.2.le) hC₀.le
  exact ⟨by omega, fun _ => by omega⟩
/-- Right-sided pole-order bound `(sigma - 1)^r * ||F(sigma + t * I)|| <= C` on `1 < sigma <= 2`. -/
def HasPoleOrderBoundAtOne (F : ℂ → ℂ) (t : ℝ) (r : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 → (σ - 1) ^ r * ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C
/-- Punctured holomorphic extension of `partialRankinL E S` across `1 <= Re(s)` away from `0, 1`. -/
def IsPuncturedBoundaryExtension {V : Type*} (E : CuspidalAbscissaPair V)
  (S : Set V) (L : ℂ → ℂ) : Prop := (∀ z : ℂ, 1 < z.re → L z = partialRankinL E S z) ∧
  (∀ s : ℂ, s ≠ 0 → s ≠ 1 → 1 ≤ s.re → DifferentiableAt ℂ L s)
/-- Non-polar `3-4-1` boundary condition at ordinate `t` with pole budget `3 * r_0 + r_2 <= 3`. -/
def IsNonPolarBoundary (L₀ L₁ L₂ : ℂ → ℂ) (t : ℝ) (r₀ r₂ : ℤ) : Prop :=
  3 * r₀ + r₂ ≤ 3 ∧ HasPoleOrderBoundAtOne L₀ 0 r₀ ∧ HasPoleOrderBoundAtOne L₂ (2 * t) r₂ ∧
  ∀ σ : ℝ, 1 < σ → σ ≤ 2 → 1 ≤ ‖L₀ (σ : ℂ)‖ ^ 3 * ‖L₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
  ‖L₂ ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖
private lemma linear_vanishing_bound_of_differentiableAt_zero (L : ℂ → ℂ) (s : ℂ)
    (hd : DifferentiableAt ℂ L s) (hz : L s = 0) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ → ‖L (s + ((σ - 1 : ℝ) : ℂ))‖ ≤ C * (σ - 1) := by
  have hlo := (hasDerivAt_iff_isLittleO.mp hd.hasDerivAt).bound (zero_lt_one : (0 : ℝ) < 1)
  rcases Metric.eventually_nhds_iff.mp hlo with ⟨δ₀, hδ₀, hball⟩
  let δ := min (δ₀ / 2) 1
  refine ⟨δ, lt_min (by linarith) zero_lt_one, min_le_right _ _,
    ‖deriv L s‖ + 1, by positivity, fun σ hσ1 hσ2 => ?_⟩
  have hsub_pos : 0 < σ - 1 := by linarith
  have hδ_le : δ ≤ δ₀ / 2 := min_le_left _ _
  have hnorm_x : ‖((σ - 1 : ℝ) : ℂ)‖ = σ - 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsub_pos.le]
  have hdist : dist (s + ((σ - 1 : ℝ) : ℂ)) s < δ₀ := by
    rw [dist_eq_norm, add_sub_cancel_left, hnorm_x]
    linarith
  have hb := hball hdist
  simp only [hz, sub_zero, add_sub_cancel_left, one_mul, hnorm_x] at hb
  have hsmul : ‖((σ - 1 : ℝ) : ℂ) • deriv L s‖ = ‖deriv L s‖ * (σ - 1) := by
    rw [norm_smul, hnorm_x, mul_comm]
  have htri := norm_le_insert' (L (s + ((σ - 1 : ℝ) : ℂ))) (((σ - 1 : ℝ) : ℂ) • deriv L s)
  linarith
/-- Shahidi boundary nonvanishing theorem (`L_1(s) != 0`) at punctured points on `Re(s) = 1`. -/
theorem shahidi_boundary_nonvanishing_re_eq_one {V : Type*} (E : CuspidalAbscissaPair V)
    (S : Set V) (L₀ L₁ L₂ : ℂ → ℂ) (r₀ r₂ : ℤ) (s : ℂ) (hre : s.re = 1) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hext : IsPuncturedBoundaryExtension E S L₁)
    (hbnd : IsNonPolarBoundary L₀ L₁ L₂ s.im r₀ r₂) : L₁ s ≠ 0 := by
  intro hzero
  obtain ⟨δ, hδ_pos, hδ_le1, C₁, hC₁, hlin⟩ :=
    linear_vanishing_bound_of_differentiableAt_zero L₁ s (hext.2 s hs0 hs1 (by linarith)) hzero
  obtain ⟨C₀, hC₀, hb₀⟩ := hbnd.2.1
  obtain ⟨C₂, hC₂, hb₂⟩ := hbnd.2.2.1
  have hshift_eq : ∀ σ : ℝ, s + ((σ - 1 : ℝ) : ℂ) = (σ : ℂ) + (s.im : ℂ) * Complex.I :=
    fun σ => Complex.ext (by simp [hre]) (by simp)
  have hpos_all : ∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ →
    0 < ‖L₀ (σ : ℂ)‖ ∧ 0 < ‖L₁ ((σ : ℂ) + (s.im : ℂ) * Complex.I)‖ ∧
    0 < ‖L₂ ((σ : ℂ) + 2 * (s.im : ℂ) * Complex.I)‖ := fun σ h1 h2 => by
    have hp := hbnd.2.2.2 σ h1 (by linarith)
    exact ⟨lt_of_le_of_ne (norm_nonneg _) (fun hz => by norm_num [← hz] at hp),
      lt_of_le_of_ne (norm_nonneg _) (fun hz => by norm_num [← hz] at hp),
      lt_of_le_of_ne (norm_nonneg _) (fun hz => by norm_num [← hz] at hp)⟩
  have hord : 4 * (1 : ℤ) ≤ 3 * r₀ + r₂ := by
    refine landau_shahidi_order_le_of_nhds δ C₀ C₁ C₂ r₀ 1 r₂
      (fun σ => ‖L₀ (σ : ℂ)‖) (fun σ => ‖L₁ ((σ : ℂ) + (s.im : ℂ) * Complex.I)‖)
      (fun σ => ‖L₂ ((σ : ℂ) + 2 * (s.im : ℂ) * Complex.I)‖) hδ_pos hC₀ hC₁ hC₂ hpos_all ?_
      (fun σ h1 h2 => by simpa using hb₀ σ h1 (by linarith)) ?_ ?_
    · intro σ h1 h2
      obtain ⟨hp0, hp1, hp2⟩ := hpos_all σ h1 h2
      have hlog := Real.log_le_log zero_lt_one (hbnd.2.2.2 σ h1 (by linarith))
      rw [Real.log_one,
        Real.log_mul (mul_ne_zero (pow_ne_zero 3 hp0.ne') (pow_ne_zero 4 hp1.ne')) hp2.ne',
        Real.log_mul (pow_ne_zero 3 hp0.ne') (pow_ne_zero 4 hp1.ne'),
        Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      exact hlog
    · intro σ h1 h2
      rw [zpow_one, ← hshift_eq σ]
      exact hlin σ h1 h2
    · intro σ h1 h2
      have h2t : (σ : ℂ) + ((2 * s.im : ℝ) : ℂ) * Complex.I =
        (σ : ℂ) + 2 * (s.im : ℂ) * Complex.I := by
        push_cast
        ring
      simpa [h2t] using hb₂ σ h1 (by linarith)
  have hbudget := hbnd.1
  omega
/-- Combined Punctured Closed Half-Plane Nonvanishing (`1 <= s.re`, `s != 0`, `s != 1`). -/
theorem punctured_closed_half_plane_nonvanishing {V : Type*} (E : CuspidalAbscissaPair V)
    (S : Set V) (L₀ L₁ L₂ : ℂ → ℂ) (r₀ r₂ : ℤ) (s : ℂ)
    (hs_re : 1 ≤ s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hext : IsPuncturedBoundaryExtension E S L₁)
    (hbnd : s.re = 1 → IsNonPolarBoundary L₀ L₁ L₂ s.im r₀ r₂) : L₁ s ≠ 0 := by
  rcases eq_or_lt_of_le hs_re with hre1 | hgt1
  · exact shahidi_boundary_nonvanishing_re_eq_one E S L₀ L₁ L₂ r₀ r₂ s
      hre1.symm hs0 hs1 hext (hbnd hre1.symm)
  · rw [hext.1 s hgt1]
    exact Complex.exp_ne_zero _
/-- Self-Rankin Punctured Boundary Nonvanishing Corollary (`s.re = 1`, `s != 0`, `s != 1`). -/
theorem selfRankin_punctured_boundary_nonvanishing {V : Type*} (E : CuspidalAbscissaPair V)
    (S : Set V) (L : ℂ → ℂ) (s : ℂ) (hadm : IsUnitaryCuspidalPair E)
    (hre : s.re = 1) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hext : IsPuncturedBoundaryExtension (selfRankinPair E) S L)
    (hpole0 : HasPoleOrderBoundAtOne L 0 1)
    (hpole2 : HasPoleOrderBoundAtOne L (2 * s.im) 0) : L s ≠ 0 := by
  refine shahidi_boundary_nonvanishing_re_eq_one (selfRankinPair E) S L L L 1 0 s
    hre hs0 hs1 hext ⟨by omega, hpole0, hpole2, fun σ h1 _ => ?_⟩
  rw [hext.1 _ (by simpa using h1), hext.1 _ (by simpa using h1), hext.1 _ (by simpa using h1)]
  exact (selfRankin_three_four_one_positivity E S hadm σ s.im h1).2

/-! ### Section 5: Ground Producers, Concrete Instantiations, and Sharpness -/
private lemma summable_tower_component (d a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (θ σ : ℝ) (hθ : 2 * θ < σ) (qSeq : ℕ → ℕ) (hseq : ∀ k : ℕ, qSeq k = a * b ^ k)
    (hq_ge : ∀ k : ℕ, 2 ≤ qSeq k) (sat : ℕ → ℕ → ℂ)
    (hsat : ∀ k i : ℕ, ‖sat k i‖ ≤ (qSeq k : ℝ) ^ θ) :
    Summable (fun k : ℕ => ∑' m : ℕ, ‖∑ i ∈ Finset.range d, (sat k i) ^ (m + 1)‖ ^ 2 *
    (qSeq k : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1)) := by
  have hb_gt1 := primeNorm_cast_real_gt_one b hb
  have ha_pos := primeNorm_cast_real_pos a ha
  have hb_pos := primeNorm_cast_real_pos b hb
  set δ : ℝ := 2 * θ - σ
  have hδ : δ < 0 := by linarith
  set ρ : ℝ := (b : ℝ) ^ δ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hb_pos.le _
  have hρ1 : ρ < 1 := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hb_gt1 hδ
    rwa [Real.rpow_zero] at hlt
  set r0 : ℝ := (2 : ℝ) ^ δ
  have hr0_lt1 : r0 < 1 := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hδ
    rwa [Real.rpow_zero] at hlt
  let K : ℝ := (d : ℝ) ^ 2 * (a : ℝ) ^ δ / (1 - r0)
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left K)
  have hqk := hq_ge k
  set rk : ℝ := (qSeq k : ℝ) ^ δ
  have hrk_le : rk ≤ r0 := Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast hqk) hδ.le
  have hrk_split : rk = (a : ℝ) ^ δ * ρ ^ k := by
    dsimp [rk, ρ]
    rw [hseq k]
    push_cast
    rw [Real.mul_rpow ha_pos.le (pow_nonneg hb_pos.le k),
      ← Real.rpow_natCast (b : ℝ) k, ← Real.rpow_mul hb_pos.le,
      ← Real.rpow_natCast ((b : ℝ) ^ δ) k, ← Real.rpow_mul hb_pos.le, mul_comm (k : ℝ) δ]
  calc
    (∑' m : ℕ, ‖∑ i ∈ Finset.range d, (sat k i) ^ (m + 1)‖ ^ 2 *
        (qSeq k : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * σ)) / ((m : ℝ) + 1))
        ≤ ((d : ℝ) ^ 2 * rk) * (1 - rk)⁻¹ :=
          (summable_and_tsum_trace_sq_le d (qSeq k) hqk θ σ hθ (sat k) (hsat k)).2
    _ ≤ ((d : ℝ) ^ 2 * rk) * (1 - r0)⁻¹ := by gcongr
    _ = K * ρ ^ k := by
          rw [show K = (d : ℝ) ^ 2 * (a : ℝ) ^ δ / (1 - r0) from rfl, hrk_split, div_eq_mul_inv]
          ring
private lemma summable_selfRankin_of_exp_normTower (E : CuspidalAbscissaPair ℕ) (a b : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hseq : ∀ k : ℕ, E.normSeq k = a * b ^ k)
    (hexp : IsUnitaryExponentBounded E) (hmaj : IsSatakeMajorized E) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun k : ℕ => selfRankinLocalLogLeft E k σ) ∧
    Summable (fun k : ℕ => selfRankinLocalLogRight E k σ) :=
  ⟨summable_tower_component E.leftRank a b ha hb E.leftExponent σ (by linarith [hexp.2.1])
      E.normSeq hseq hexp.2.2.2 E.leftSatake hmaj.1,
    summable_tower_component E.rightRank a b ha hb E.rightExponent σ (by linarith [hexp.2.2.1])
      E.normSeq hseq hexp.2.2.2 E.rightSatake hmaj.2.1⟩
/-- Positive producer 1 (`GL_2 x GL_3`, Satake exponents `1/6` and `1/4`, norm `2 * 3^k`). -/
noncomputable def rankTwoThreeAbscissaPair : CuspidalAbscissaPair ℕ :=
  { leftRank := 2, rightRank := 3, leftExponent := 1 / 6, rightExponent := 1 / 4,
    normSeq := fun k => 2 * 3 ^ k,
    leftSatake := fun k i => if i < 2 then
      (((i + 1 : ℕ) : ℂ) / 3) * Complex.ofReal (((2 * 3 ^ k : ℕ) : ℝ) ^ (1 / 6 : ℝ)) else 0,
    rightSatake := fun k j => if j < 3 then (((j + 1 : ℕ) : ℂ) / 5) * (-1 : ℂ) ^ j *
      Complex.ofReal (((2 * 3 ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ)) else 0 }
/-- Positive producer 2 (`GL_3 x GL_2`, Satake exponents `1/5` and `2/9`, norm `3 * 5^k`). -/
noncomputable def rankThreeTwoAbscissaPair : CuspidalAbscissaPair ℕ :=
  { leftRank := 3, rightRank := 2, leftExponent := 1 / 5, rightExponent := 2 / 9,
    normSeq := fun k => 3 * 5 ^ k,
    leftSatake := fun k i => if i < 3 then (((i + 1 : ℕ) : ℂ) / 5) * Complex.I ^ i *
      Complex.ofReal (((3 * 5 ^ k : ℕ) : ℝ) ^ (1 / 5 : ℝ)) else 0,
    rightSatake := fun k j => if j < 2 then
      (((j + 1 : ℕ) : ℂ) / 3) * Complex.ofReal (((3 * 5 ^ k : ℕ) : ℝ) ^ (2 / 9 : ℝ)) else 0 }
/-- Positive producer 3 (`GL_4 x GL_5`, Satake exponents `2/7` and `1/8`, norm `5 * 7^k`). -/
noncomputable def rankFourFiveAbscissaPair : CuspidalAbscissaPair ℕ :=
  { leftRank := 4, rightRank := 5, leftExponent := 2 / 7, rightExponent := 1 / 8,
    normSeq := fun k => 5 * 7 ^ k,
    leftSatake := fun k i => if i < 4 then (((i + 1 : ℕ) : ℂ) / 6) * (-1 : ℂ) ^ i *
      Complex.ofReal (((5 * 7 ^ k : ℕ) : ℝ) ^ (2 / 7 : ℝ)) else 0,
    rightSatake := fun k j => if j < 5 then (((j + 1 : ℕ) : ℂ) / 7) * Complex.I ^ j *
      Complex.ofReal (((5 * 7 ^ k : ℕ) : ℝ) ^ (1 / 8 : ℝ)) else 0 }
/-- Negative producer (`GL_2 x GL_2` with supercritical Satake exponents `3/5 + 3/5 = 6/5`). -/
noncomputable def supercriticalAbscissaPair : CuspidalAbscissaPair ℕ :=
  { leftRank := 2, rightRank := 2, leftExponent := 3 / 5, rightExponent := 3 / 5,
    normSeq := fun k => 2 * 3 ^ k,
    leftSatake := fun k i =>
      if i < 2 then Complex.ofReal (((2 * 3 ^ k : ℕ) : ℝ) ^ (3 / 5 : ℝ)) else 0,
    rightSatake := fun k j =>
      if j < 2 then Complex.ofReal (((2 * 3 ^ k : ℕ) : ℝ) ^ (3 / 5 : ℝ)) else 0 }
private lemma norm_phased_satake_le (d K q : ℕ) (hdK : d ≤ K) (hK : 0 < K)
    (θ : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (i : ℕ) : ‖if i < d then (((i + 1 : ℕ) : ℂ) / (K : ℂ)) * u ^ i *
    Complex.ofReal ((q : ℝ) ^ θ) else 0‖ ≤ (q : ℝ) ^ θ := by
  have hpos : 0 ≤ (q : ℝ) ^ θ := by positivity
  split_ifs with hi
  · rw [norm_mul, norm_mul, norm_pow, hu, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hpos]
    have hcast : (((i + 1 : ℕ) : ℂ) / (K : ℂ)) = Complex.ofReal (((i + 1 : ℕ) : ℝ) / (K : ℝ)) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hiK : ((i + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ K)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    exact mul_le_of_le_one_left hpos ((div_le_one hK_pos).mpr hiK)
  · rw [norm_zero]
    exact hpos
private lemma isUnitaryCuspidalPair_of_tower (E : CuspidalAbscissaPair ℕ) (a b K₁ K₂ : ℕ)
    (u₁ u₂ : ℂ) (hr1 : 2 ≤ E.leftRank) (hr2 : 2 ≤ E.rightRank)
    (he1 : 0 ≤ E.leftExponent) (he2 : 0 ≤ E.rightExponent)
    (hsum : E.leftExponent + E.rightExponent < 1)
    (hlt1 : E.leftExponent < 1 / 2) (hlt2 : E.rightExponent < 1 / 2)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hseq : ∀ k : ℕ, E.normSeq k = a * b ^ k)
    (hK1 : E.leftRank ≤ K₁) (hK1p : 0 < K₁) (hK2 : E.rightRank ≤ K₂) (hK2p : 0 < K₂)
    (hu1 : ‖u₁‖ = 1) (hu2 : ‖u₂‖ = 1)
    (hL : ∀ k i : ℕ, E.leftSatake k i = if i < E.leftRank then
      (((i + 1 : ℕ) : ℂ) / (K₁ : ℂ)) * u₁ ^ i *
      Complex.ofReal ((E.normSeq k : ℝ) ^ E.leftExponent) else 0)
    (hR : ∀ k j : ℕ, E.rightSatake k j = if j < E.rightRank then
      (((j + 1 : ℕ) : ℂ) / (K₂ : ℂ)) * u₂ ^ j *
      Complex.ofReal ((E.normSeq k : ℝ) ^ E.rightExponent) else 0) :
    IsUnitaryCuspidalPair E := by
  have hexp : IsUnitaryExponentBounded E :=
    ⟨⟨hr1, hr2, he1, he2, hsum⟩, hlt1, hlt2, fun k => by
      have hb1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
      rw [hseq k]
      exact le_trans ha (Nat.le_mul_of_pos_right a (by omega))⟩
  have hmaj : IsSatakeMajorized E :=
    ⟨fun k i => hL k i ▸ norm_phased_satake_le _ K₁ _ hK1 hK1p _ u₁ hu1 i,
      fun k j => hR k j ▸ norm_phased_satake_le _ K₂ _ hK2 hK2p _ u₂ hu2 j,
      fun k i hi => by
        rw [hL k i]
        simp [show ¬ i < E.leftRank by omega],
      fun k j hj => by
        rw [hR k j]
        simp [show ¬ j < E.rightRank by omega]⟩
  exact ⟨hexp, hmaj,
    fun σ hσ => (summable_selfRankin_of_exp_normTower E a b ha hb hseq hexp hmaj σ hσ).1,
    fun σ hσ => (summable_selfRankin_of_exp_normTower E a b ha hb hseq hexp hmaj σ hσ).2⟩
/-- Ground admissibility proof for `rankTwoThreeAbscissaPair`. -/
theorem isUnitaryCuspidalPair_rankTwoThree : IsUnitaryCuspidalPair rankTwoThreeAbscissaPair :=
  isUnitaryCuspidalPair_of_tower rankTwoThreeAbscissaPair 2 3 3 5 1 (-1)
    (by decide) (by decide) (by norm_num [rankTwoThreeAbscissaPair])
    (by norm_num [rankTwoThreeAbscissaPair]) (by norm_num [rankTwoThreeAbscissaPair])
    (by norm_num [rankTwoThreeAbscissaPair]) (by norm_num [rankTwoThreeAbscissaPair])
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    norm_one (by simp) (fun _ _ => by simp [rankTwoThreeAbscissaPair])
    (fun _ _ => by simp [rankTwoThreeAbscissaPair])
/-- Ground admissibility proof for `rankThreeTwoAbscissaPair`. -/
theorem isUnitaryCuspidalPair_rankThreeTwo : IsUnitaryCuspidalPair rankThreeTwoAbscissaPair :=
  isUnitaryCuspidalPair_of_tower rankThreeTwoAbscissaPair 3 5 5 3 Complex.I 1
    (by decide) (by decide) (by norm_num [rankThreeTwoAbscissaPair])
    (by norm_num [rankThreeTwoAbscissaPair]) (by norm_num [rankThreeTwoAbscissaPair])
    (by norm_num [rankThreeTwoAbscissaPair]) (by norm_num [rankThreeTwoAbscissaPair])
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    Complex.norm_I norm_one (fun _ _ => by simp [rankThreeTwoAbscissaPair])
    (fun _ _ => by simp [rankThreeTwoAbscissaPair])
/-- Ground admissibility proof for `rankFourFiveAbscissaPair`. -/
theorem isUnitaryCuspidalPair_rankFourFive : IsUnitaryCuspidalPair rankFourFiveAbscissaPair :=
  isUnitaryCuspidalPair_of_tower rankFourFiveAbscissaPair 5 7 6 7 (-1) Complex.I
    (by decide) (by decide) (by norm_num [rankFourFiveAbscissaPair])
    (by norm_num [rankFourFiveAbscissaPair]) (by norm_num [rankFourFiveAbscissaPair])
    (by norm_num [rankFourFiveAbscissaPair]) (by norm_num [rankFourFiveAbscissaPair])
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    (by simp) Complex.norm_I (fun _ _ => by simp [rankFourFiveAbscissaPair])
    (fun _ _ => by simp [rankFourFiveAbscissaPair])
/-- Closed ground verification of pairwise distinctness and structural rank/exponent bounds. -/
theorem positive_abscissaPairs_distinct :
    rankTwoThreeAbscissaPair ≠ rankThreeTwoAbscissaPair ∧
    rankThreeTwoAbscissaPair ≠ rankFourFiveAbscissaPair ∧
    rankTwoThreeAbscissaPair.leftRank + rankThreeTwoAbscissaPair.rightRank +
    rankFourFiveAbscissaPair.normSeq 0 = 9 ∧
    rankTwoThreeAbscissaPair.leftExponent < rankThreeTwoAbscissaPair.rightExponent := by
  refine ⟨fun h => ?_, fun h => ?_,
    by norm_num [rankTwoThreeAbscissaPair, rankThreeTwoAbscissaPair, rankFourFiveAbscissaPair],
    by norm_num [rankTwoThreeAbscissaPair, rankThreeTwoAbscissaPair]⟩
  · have hr := congrArg CuspidalAbscissaPair.leftRank h
    norm_num [rankTwoThreeAbscissaPair, rankThreeTwoAbscissaPair] at hr
  · have hr := congrArg CuspidalAbscissaPair.leftRank h
    norm_num [rankThreeTwoAbscissaPair, rankFourFiveAbscissaPair] at hr
/-- Closed ground verification of Satake coordinate and partial Euler-product nonvanishing. -/
theorem positive_abscissaPairs_nonvanishing :
    rankTwoThreeAbscissaPair.leftSatake 0 0 ≠ 0 ∧
    rankThreeTwoAbscissaPair.rightSatake 0 0 ≠ 0 ∧
    partialRankinL rankTwoThreeAbscissaPair ∅ (2 : ℂ) ≠ 0 ∧
    partialRankinL rankFourFiveAbscissaPair {0} (2 + Complex.I) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rankTwoThreeAbscissaPair, Nat.zero_lt_two, ↓reduceIte]
    exact mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne')
  · simp only [rankThreeTwoAbscissaPair, Nat.zero_lt_two, ↓reduceIte]
    exact mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne')
  · exact (jacquet_shalika_abscissa_one_convergence (∅ : Set ℕ) rankTwoThreeAbscissaPair
      isUnitaryCuspidalPair_rankTwoThree (2 : ℂ) (by norm_num)).2.2.1
  · exact (jacquet_shalika_numberField_euler_product ℚ ({0} : Set ℕ) rankFourFiveAbscissaPair
      isUnitaryCuspidalPair_rankFourFive (2 + Complex.I) (by simp)).2.2.2.1
/-- Ground verification of non-polarity at `s = 2` and rational tensor degree `6`. -/
theorem ground_rankThreeTwo_nonPolar_and_degree :
    IsNonPolarAtAbscissa rankThreeTwoAbscissaPair 0 (2 : ℂ) ∧
    numberFieldTensorDegree ℚ rankThreeTwoAbscissaPair = 6 ∧
    partialRankinL rankThreeTwoAbscissaPair ∅ (3 / 2 : ℂ) ≠ 0 :=
  ⟨isNonPolarAtAbscissa_of_one_lt_re rankThreeTwoAbscissaPair 0 (2 : ℂ)
      isUnitaryCuspidalPair_rankThreeTwo.1 isUnitaryCuspidalPair_rankThreeTwo.2.1 (by norm_num),
    by simp [numberFieldTensorDegree, Module.finrank_self, rankThreeTwoAbscissaPair],
    (jacquet_shalika_abscissa_one_convergence (∅ : Set ℕ) rankThreeTwoAbscissaPair
      isUnitaryCuspidalPair_rankThreeTwo (3 / 2 : ℂ) (by norm_num)).2.2.1⟩
/-- Sharpness 1: `supercriticalAbscissaPair` (`theta_1 = theta_2 = 3/5`) fails admissibility. -/
theorem supercriticalAbscissaPair_sharpness : ¬ IsUnitaryCuspidalPair supercriticalAbscissaPair ∧
    convergenceAbscissa supercriticalAbscissaPair = 6 / 5 ∧
    localInverseEulerFactor supercriticalAbscissaPair 0 (6 / 5 : ℂ) = 0 ∧
    ¬ Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) := by
  refine ⟨fun hadm => ?_, by norm_num [convergenceAbscissa, supercriticalAbscissaPair], ?_, ?_⟩
  · have hlt := hadm.1.1.2.2.2.2
    norm_num [supercriticalAbscissaPair] at hlt
  · unfold localInverseEulerFactor
    have hfactor : 1 - supercriticalAbscissaPair.leftSatake 0 0 *
      star (supercriticalAbscissaPair.rightSatake 0 0) *
      (supercriticalAbscissaPair.normSeq 0 : ℂ) ^ (-(6 / 5 : ℂ)) = 0 := by
      simp only [supercriticalAbscissaPair, Nat.zero_lt_two, ↓reduceIte, pow_zero, mul_one,
        Complex.star_def]
      rw [Complex.conj_ofReal]
      have hexp : (-(6 / 5 : ℂ)) = Complex.ofReal (-(6 / 5 : ℝ)) := by norm_num
      have hcpow : (2 : ℂ) ^ (-(6 / 5 : ℂ)) = Complex.ofReal ((2 : ℝ) ^ (-(6 / 5 : ℝ))) := by
        rw [show (2 : ℂ) = Complex.ofReal (2 : ℝ) by norm_num, hexp,
          Complex.ofReal_cpow (by norm_num)]
      have hreal : Complex.ofReal ((2 : ℝ) ^ (3 / 5 : ℝ)) *
        Complex.ofReal ((2 : ℝ) ^ (3 / 5 : ℝ)) * (2 : ℂ) ^ (-(6 / 5 : ℂ)) = 1 := by
        rw [hcpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      exact sub_eq_zero.mpr hreal.symm
    change (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range 2, _) = 0
    rw [Finset.prod_range_succ, Finset.prod_range_one,
      Finset.prod_range_succ, Finset.prod_range_one, hfactor]
    ring
  · intro hsum
    have hshift : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      simpa [one_div] using hsum
    exact Real.not_summable_natCast_inv hshift
/-- Positive boundary producer 1: subcritical non-polar distinct cuspidal boundary orders. -/
noncomputable def distinctCuspidalBoundaryOrders : ShahidiBoundaryOrders :=
  { centralPoleOrder := 1, targetVanishingOrder := 0, doubleShiftPoleOrder := -1,
    centralScale := 2, targetScale := 3 / 2, doubleShiftScale := 5 / 4, imaginaryShift := 7 / 4 }
/-- Positive boundary producer 2: compatible higher-pole isobaric boundary orders. -/
noncomputable def isobaricPairBoundaryOrders : ShahidiBoundaryOrders :=
  { centralPoleOrder := 2, targetVanishingOrder := 1, doubleShiftPoleOrder := 0,
    centralScale := 3, targetScale := 5 / 3, doubleShiftScale := 7 / 3, imaginaryShift := 11 / 3 }
/-- Positive boundary producer 3: compatible meromorphic twisted boundary orders. -/
noncomputable def twistedSelfDualBoundaryOrders : ShahidiBoundaryOrders :=
  { centralPoleOrder := 0, targetVanishingOrder := -1, doubleShiftPoleOrder := 2,
    centralScale := 4, targetScale := 9 / 5, doubleShiftScale := 6 / 5, imaginaryShift := 13 / 5 }
/-- Negative boundary producer: forbidden simple zero (`z_1 = 1`) under budget `3(1) + 0 = 3`. -/
def forbiddenBoundaryZeroOrders : ShahidiBoundaryOrders :=
  { centralPoleOrder := 1, targetVanishingOrder := 1, doubleShiftPoleOrder := 0,
    centralScale := 2, targetScale := 1, doubleShiftScale := 2, imaginaryShift := 1 }
/-- Compatibility and negative sharpness across all four `ShahidiBoundaryOrders` producers. -/
theorem boundaryOrders_producers_compatibility :
    IsNonPolarBoundaryOrders distinctCuspidalBoundaryOrders ∧
    IsLandauShahidiCompatible isobaricPairBoundaryOrders ∧
    IsLandauShahidiCompatible twistedSelfDualBoundaryOrders ∧
    ¬ IsLandauShahidiCompatible forbiddenBoundaryZeroOrders := by
  refine ⟨?_, ?_, ?_, fun hc => ?_⟩
  · unfold IsNonPolarBoundaryOrders IsLandauShahidiCompatible IsPositiveScaleOrders
    norm_num [distinctCuspidalBoundaryOrders]
  · unfold IsLandauShahidiCompatible IsPositiveScaleOrders
    norm_num [isobaricPairBoundaryOrders]
  · unfold IsLandauShahidiCompatible IsPositiveScaleOrders
    norm_num [twistedSelfDualBoundaryOrders]
  · have hle := hc.2.1
    dsimp [forbiddenBoundaryZeroOrders] at hle
    omega
/-- Distinctness, pole-budget evaluation, vanishing order `0`, and scale sum across producers. -/
theorem boundaryOrders_producers_distinct_and_scales :
    distinctCuspidalBoundaryOrders ≠ isobaricPairBoundaryOrders ∧
    isobaricPairBoundaryOrders ≠ twistedSelfDualBoundaryOrders ∧
    weightedPoleBudget distinctCuspidalBoundaryOrders +
    twistedSelfDualBoundaryOrders.doubleShiftPoleOrder = 4 ∧
    distinctCuspidalBoundaryOrders.targetVanishingOrder = 0 ∧
    distinctCuspidalBoundaryOrders.centralScale + isobaricPairBoundaryOrders.targetScale +
    twistedSelfDualBoundaryOrders.doubleShiftScale +
    distinctCuspidalBoundaryOrders.imaginaryShift > 6 := by
  have h1 : IsNonPolarBoundaryOrders distinctCuspidalBoundaryOrders :=
    boundaryOrders_producers_compatibility.1
  refine ⟨fun heq => ?_, fun heq => ?_, rfl,
    targetVanishingOrder_eq_zero_of_nonPolar _ h1,
    by norm_num [distinctCuspidalBoundaryOrders, isobaricPairBoundaryOrders,
      twistedSelfDualBoundaryOrders]⟩
  · have hc := congrArg ShahidiBoundaryOrders.centralPoleOrder heq
    norm_num [distinctCuspidalBoundaryOrders, isobaricPairBoundaryOrders] at hc
  · have hc := congrArg ShahidiBoundaryOrders.doubleShiftPoleOrder heq
    norm_num [isobaricPairBoundaryOrders, twistedSelfDualBoundaryOrders] at hc
/-- Non-constant rational single-place Euler extension of `rankTwoThreeAbscissaPair` at `0`. -/
noncomputable def singlePlaceBoundaryExtension (z : ℂ) : ℂ :=
  localEulerFactor rankTwoThreeAbscissaPair 0 z
/-- Meromorphic simple-pole function `(z - 1)^{-1}` illustrating central-pole sharpness at `1`. -/
noncomputable def centralSimplePole (z : ℂ) : ℂ := (z - 1)⁻¹
/-- Holomorphic simple zero `z - 1` showing necessity of `s != 1` when `3 r_0 + r_2 = 4`. -/
def centralSimpleZero (z : ℂ) : ℂ := z - 1
private lemma differentiableAt_finset_prod {ι : Type*} (I : Finset ι) (g : ι → ℂ → ℂ) (s : ℂ)
    (hg : ∀ i ∈ I, DifferentiableAt ℂ (g i) s) :
    DifferentiableAt ℂ (fun z : ℂ => ∏ i ∈ I, g i z) s := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons a B _ ih =>
      simp only [Finset.prod_cons]
      exact (hg a (Finset.mem_cons_self a B)).mul (ih fun b hb => hg b (Finset.mem_cons_of_mem hb))
/-- Ground producer theorem for `IsPuncturedBoundaryExtension` and `s = 1` pole sharpness. -/
theorem punctured_extension_and_central_pole_sharpness :
    IsPuncturedBoundaryExtension rankTwoThreeAbscissaPair {k : ℕ | 1 ≤ k}
    singlePlaceBoundaryExtension ∧ singlePlaceBoundaryExtension (1 + Complex.I) ≠ 0 ∧
    HasPoleOrderBoundAtOne centralSimplePole 0 1 ∧ (∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    1 ≤ ‖centralSimplePole (σ : ℂ)‖ ^ 3 * ‖centralSimpleZero (σ : ℂ)‖ ^ 4 *
    ‖centralSimplePole (σ : ℂ)‖) ∧ centralSimpleZero 1 = 0 := by
  have hadm := isUnitaryCuspidalPair_rankTwoThree
  have hnp : ∀ s : ℂ, 1 ≤ s.re → IsNonPolarAtAbscissa rankTwoThreeAbscissaPair 0 s :=
    fun s hs => ⟨hadm.1.2.2.2 0, fun i _ j _ => local_inverse_factor_ne_zero_of_sum_lt_re _
      (hadm.1.2.2.2 0) _ _ s _ _ (hadm.2.1.1 0 i) (hadm.2.1.2.1 0 j)
      (lt_of_lt_of_le hadm.1.1.2.2.2.2 hs)⟩
  have hext : IsPuncturedBoundaryExtension rankTwoThreeAbscissaPair {k : ℕ | 1 ≤ k}
    singlePlaceBoundaryExtension := by
    refine ⟨fun z hz => ?_, fun s _ _ hs => ?_⟩
    · unfold singlePlaceBoundaryExtension partialRankinL partialLogRankinL
      have hsupp : ∀ v : ↑({k : ℕ | 1 ≤ k} : Set ℕ)ᶜ,
        v ∉ ({⟨0, by simp⟩} : Finset ↑({k : ℕ | 1 ≤ k} : Set ℕ)ᶜ) →
        localLogEuler rankTwoThreeAbscissaPair v.1 z = 0 := fun v hv => by
        have hnot : ¬ (1 ≤ v.1) := v.2
        exact (hv (Finset.mem_singleton.mpr (Subtype.ext (by omega : v.1 = 0)))).elim
      rw [tsum_eq_sum hsupp, Finset.sum_singleton]
      exact (exp_localLogEuler_eq_localEulerFactor rankTwoThreeAbscissaPair 0 z
        (hadm.1.2.2.2 0) hadm.2.1 (lt_trans hadm.1.1.2.2.2.2 hz)).symm
    · unfold singlePlaceBoundaryExtension localEulerFactor
      refine DifferentiableAt.inv ?_ (localEulerFactor_ne_zero_of_isNonPolar _ 0 s (hnp s hs)).1
      unfold localInverseEulerFactor
      refine differentiableAt_finset_prod _ _ s fun i _ =>
        differentiableAt_finset_prod _ _ s fun j _ => ?_
      exact (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const _).mul
        (differentiableAt_primeNorm_cpow_neg _ (hadm.1.2.2.2 0) s))
  have hcast : ∀ σ : ℝ, (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := fun σ => by
    push_cast
    ring
  refine ⟨hext, (localEulerFactor_ne_zero_of_isNonPolar _ 0 _ (hnp (1 + Complex.I) (by simp))).2.1,
    ⟨1, zero_lt_one, fun σ h1 _ => ?_⟩, fun σ h1 _ => ?_, by simp [centralSimpleZero]⟩
  · have hsub : 0 < σ - 1 := by linarith
    unfold centralSimplePole
    simp only [Complex.ofReal_zero, zero_mul, add_zero, hcast σ, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hsub.le, zpow_one, mul_inv_cancel₀ hsub.ne', le_refl]
  · have hsub : 0 < σ - 1 := by linarith
    unfold centralSimplePole centralSimpleZero
    rw [hcast σ, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsub.le]
    have hprod : ((σ - 1)⁻¹) ^ 3 * (σ - 1) ^ 4 * (σ - 1)⁻¹ = (1 : ℝ) := by field_simp [hsub.ne']
    linarith
/-- Non-constant concrete producer theorem for `IsNonPolarBoundary` on `1 < sigma <= 2`. -/
theorem concrete_isNonPolarBoundary_shifted :
    IsNonPolarBoundary (fun z => z) (fun z => z) (fun z => z) 1 0 0 := by
  refine ⟨by omega, ⟨2, by norm_num, fun σ h1 h2 => ?_⟩,
    ⟨4, by norm_num, fun σ h1 h2 => ?_⟩, fun σ h1 _ => ?_⟩
  · simp only [zpow_zero, one_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real]
    rw [Real.norm_of_nonneg (by linarith)]
    exact h2
  · simp only [zpow_zero, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  · have hge1 : ∀ z : ℂ, σ = z.re → 1 ≤ ‖z‖ := fun z hz =>
      le_trans h1.le (le_trans (le_abs_self σ) (hz ▸ Complex.abs_re_le_norm z))
    have h0 := hge1 (σ : ℂ) (by simp)
    have h1_re := hge1 ((σ : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) (by simp)
    have h2_re := hge1 ((σ : ℂ) + 2 * ((1 : ℝ) : ℂ) * Complex.I) (by simp)
    calc
      (1 : ℝ) = 1 ^ 3 * 1 ^ 4 * 1 := by norm_num
      _ ≤ ‖(σ : ℂ)‖ ^ 3 * ‖(σ : ℂ) + ((1 : ℝ) : ℂ) * Complex.I‖ ^ 4 *
            ‖(σ : ℂ) + 2 * ((1 : ℝ) : ℂ) * Complex.I‖ := by gcongr

end Automorphic.AbscissaOneConvergence

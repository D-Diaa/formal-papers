module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Unitary Gindikin-Karpelevich Ratios and Siegel Intertwining Normalization

Unramified local Euler factors, Gindikin-Karpelevich numerator and denominator products,
telescoping restricted-root decompositions, and parahoric Siegel intertwining operators for
the quasi-split unitary group `U(n, n)(F_v)` over an unramified local quadratic extension
`E_v / F_v` of residue cardinality `2 ≤ q` (Gindikin-Karpelevich 1962, Shimura 1997
Theorem 19.8, and Tan 1999 Proposition 2.1):

1. Unramified quadratic places `UnramifiedQuadraticPlace` with `quadSign ∈ {1, -1}`,
   `inverseEulerFactor`, `localEulerFactor`, and `baseChangeEulerFactor`, proving norm
   bounds, nonvanishing, and holomorphy on `0 < z.re` for `2 ≤ q`.
2. Rank-`n` products `gindikinNumerator`, `gindikinDenominator`, and `gindikinRatio`,
   proving holomorphy and nonvanishing of `gindikinDenominator` on `-1 / 2 < s.re` and
   `0 ≤ s.re`, holomorphy and nonvanishing of `gindikinRatio` on `((n : ℝ) - 1) / 2 < s.re`,
   rank recurrences, base-change pairing, and `longRootProduct * shortRootProduct`.
3. Genuine non-scalar `ℂ`-linear intertwining operators `siegelIntertwiner` and
   `normalizedIntertwiner` on `EuclideanSpace ℂ (Fin 2)`, spherical eigenvalue action,
   involutive composition `M_v^*(-s) ∘ M_v^*(s) = id`, and unitarity on `s.re = 0`.
4. Closed `0`-binder ground configurations at ranks `n = 2, 3` (`q = 3, 5, 7`) and sharpness
   counterexamples on `2s - (n - 1) = 0`, simple-zero derivative `log q ≠ 0`, and `q = 1`.
-/

@[expose] public section

open Complex Finset

namespace NumberTheory.Automorphic.UnitaryGindikinRatio

/-! ### Unramified local quadratic places and splitting sign arithmetic -/

/-- Unramified non-archimedean local quadratic extension datum `E_v / F_v` specified by
the residue field cardinality `residueCard` of `F_v` and the inertness flag `isInert`. -/
structure UnramifiedQuadraticPlace where
  /-- Residue field cardinality `q_v = |𝒪_{F,v} / ϖ_v 𝒪_{F,v}|` of the base place `v`. -/
  residueCard : ℕ
  /-- Splitting flag: `false` for a split place and `true` for an inert quadratic place. -/
  isInert : Bool

/-- Unramified local unitary Siegel Eisenstein configuration bundling an unramified
quadratic place `place`, the Hermitian Witt rank `siegelRank` of `U(n, n)(F_v)`, and the
splitting character parity exponent `charParity` where `χ_v|_{F_v^×} = ω_{E_v/F_v}^m`. -/
structure UnramifiedSiegelParameter where
  /-- Underlying unramified local quadratic extension place `E_v / F_v`. -/
  place : UnramifiedQuadraticPlace
  /-- Unitary Siegel rank `n` of `U(n, n)(F_v)`. -/
  siegelRank : ℕ
  /-- Integer parity exponent `m` of the restriction of `χ_v` to `F_v^×`. -/
  charParity : ℤ

/-- Value `ε_v ∈ {1, -1}` of the unramified quadratic character `ω_{E_v/F_v}(ϖ_v)` on a
uniformizer of `F_v`: `+1` at split places and `-1` at inert places. -/
def quadSign (P : UnramifiedQuadraticPlace) : ℤ := if P.isInert then -1 else 1

/-- At a split place (`isInert = false`), the quadratic character sign equals `1`. -/
@[scoped simp]
theorem quadSign_split (q : ℕ) : quadSign { residueCard := q, isInert := false } = 1 := rfl

/-- At an inert place (`isInert = true`), the quadratic character sign equals `-1`. -/
@[scoped simp]
theorem quadSign_inert (q : ℕ) : quadSign { residueCard := q, isInert := true } = -1 := rfl

/-- Every unramified quadratic place has splitting sign `1` or `-1`. -/
theorem quadSign_dichotomy (P : UnramifiedQuadraticPlace) :
    quadSign P = 1 ∨ quadSign P = -1 := by
  unfold quadSign
  cases P.isInert
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The square of the quadratic character sign is identically `1` in `ℤ` and `ℂ`. -/
@[scoped simp]
theorem quadSign_sq (P : UnramifiedQuadraticPlace) :
    quadSign P ^ 2 = 1 ∧ (quadSign P : ℂ) ^ 2 = 1 := by
  rcases quadSign_dichotomy P with h | h
  · simp [h]
  · simp [h]

private theorem quadSign_complex_dichotomy (P : UnramifiedQuadraticPlace) :
    (quadSign P : ℂ) = 1 ∨ (quadSign P : ℂ) = -1 :=
  (quadSign_dichotomy P).imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h)

private theorem quadSign_cast_ne_zero (P : UnramifiedQuadraticPlace) : (quadSign P : ℂ) ≠ 0 := by
  rcases quadSign_complex_dichotomy P with h | h
  · simp [h]
  · simp [h]

/-- Integer powers of `(quadSign P : ℂ)` depend only on the exponent modulo `2`, are
invariant under negation, and have unit complex norm. -/
theorem quadSign_zpow_period_and_norm (P : UnramifiedQuadraticPlace) (r : ℤ) :
    (quadSign P : ℂ) ^ (r + 2) = (quadSign P : ℂ) ^ r ∧
      (quadSign P : ℂ) ^ (-r) = (quadSign P : ℂ) ^ r ∧
      ‖(quadSign P : ℂ) ^ r‖ = 1 := by
  have hsq : (quadSign P : ℂ) ^ (2 : ℤ) = 1 := by exact_mod_cast (quadSign_sq P).1
  refine ⟨by rw [zpow_add₀ (quadSign_cast_ne_zero P), hsq, mul_one], ?_, ?_⟩
  · rcases quadSign_complex_dichotomy P with h | h
    · rw [h, one_zpow, one_zpow]
    · rw [h, zpow_neg, ← inv_zpow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
  · rcases quadSign_complex_dichotomy P with h | h
    · rw [h, one_zpow, norm_one]
    · rw [h, norm_zpow, norm_neg, norm_one, one_zpow]

private theorem quadSign_zpow_even_add (P : UnramifiedQuadraticPlace) (r t : ℤ) :
    (quadSign P : ℂ) ^ (r + 2 * t) = (quadSign P : ℂ) ^ r := by
  have hsq : (quadSign P : ℂ) ^ (2 : ℤ) = 1 := by exact_mod_cast (quadSign_sq P).1
  rw [zpow_add₀ (quadSign_cast_ne_zero P), zpow_mul, hsq, one_zpow, mul_one]

private theorem quadSign_zpow_sub_eq_add (P : UnramifiedQuadraticPlace) (m : ℤ) (k : ℕ) :
    (quadSign P : ℂ) ^ (m - ((k : ℤ) + 1)) = (quadSign P : ℂ) ^ (m + (k : ℤ) + 1) := by
  rw [show m + (k : ℤ) + 1 = (m - ((k : ℤ) + 1)) + 2 * ((k : ℤ) + 1) by ring,
    quadSign_zpow_even_add]

private theorem quadSign_zpow_dichotomy (P : UnramifiedQuadraticPlace) (r : ℤ) :
    (quadSign P : ℂ) ^ r = 1 ∨ (quadSign P : ℂ) ^ r = -1 := by
  rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inl (by rw [show t + t = 0 + 2 * t by ring, quadSign_zpow_even_add, zpow_zero])
  · rw [show 2 * t + 1 = 1 + 2 * t by ring, quadSign_zpow_even_add, zpow_one]
    exact quadSign_complex_dichotomy P

private theorem sq_quadSign_zpow (P : UnramifiedQuadraticPlace) (r : ℤ) :
    (quadSign P : ℂ) ^ r * (quadSign P : ℂ) ^ r = 1 := by
  rcases quadSign_zpow_dichotomy P r with h | h
  · simp [h]
  · norm_num [h]

/-! ### Local Hecke-Dirichlet Euler factor and quadratic base-change factor -/

/-- Reciprocal local Euler polynomial `D_v(z, r) = 1 - ε_v^r (q_v : ℂ)^{-z}`. -/
noncomputable def inverseEulerFactor (P : UnramifiedQuadraticPlace) (z : ℂ) (r : ℤ) : ℂ :=
  1 - (quadSign P : ℂ) ^ r * (P.residueCard : ℂ) ^ (-z)

/-- Local unramified Euler factor `L_v(z, r) = (1 - ε_v^r (q_v : ℂ)^{-z})⁻¹`. -/
noncomputable def localEulerFactor (P : UnramifiedQuadraticPlace) (z : ℂ) (r : ℤ) : ℂ :=
  (inverseEulerFactor P z r)⁻¹

/-- Local quadratic base-change factor `L_{E_v}(z) = L_v(z, 0) * L_v(z, 1)`. -/
noncomputable def baseChangeEulerFactor (P : UnramifiedQuadraticPlace) (z : ℂ) : ℂ :=
  localEulerFactor P z 0 * localEulerFactor P z 1

/-- Explicit unfolding of `localEulerFactor` as `(1 - ε_v^r q_v^{-z})⁻¹`. -/
@[scoped simp]
theorem localEulerFactor_eq_inv_sub (P : UnramifiedQuadraticPlace) (z : ℂ) (r : ℤ) :
    localEulerFactor P z r = (1 - (quadSign P : ℂ) ^ r * (P.residueCard : ℂ) ^ (-z))⁻¹ := rfl

/-- Periodicity of `inverseEulerFactor` and `localEulerFactor` mod `2` in parity `r`. -/
theorem localEulerFactor_parity_two (P : UnramifiedQuadraticPlace) (z : ℂ) (r : ℤ) :
    inverseEulerFactor P z (r + 2) = inverseEulerFactor P z r ∧
      localEulerFactor P z (r + 2) = localEulerFactor P z r := by
  have hp := (quadSign_zpow_period_and_norm P r).1
  exact ⟨by simp only [inverseEulerFactor, hp],
    by simp only [localEulerFactor, inverseEulerFactor, hp]⟩

private theorem localEulerFactor_even_shift (P : UnramifiedQuadraticPlace) (z : ℂ) (r t : ℤ) :
    localEulerFactor P z (r + 2 * t) = localEulerFactor P z r := by
  simp only [localEulerFactor, inverseEulerFactor, quadSign_zpow_even_add]

private theorem residueCard_pos_of_two_le {P : UnramifiedQuadraticPlace}
    (hq : 2 ≤ P.residueCard) : 0 < P.residueCard :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) hq

private theorem residueCard_cast_ne_zero {P : UnramifiedQuadraticPlace}
    (hq : 2 ≤ P.residueCard) : (P.residueCard : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (residueCard_pos_of_two_le hq))

private theorem one_lt_residueCard_real {P : UnramifiedQuadraticPlace}
    (hq : 2 ≤ P.residueCard) : (1 : ℝ) < (P.residueCard : ℝ) := by
  have h2 : (2 : ℝ) ≤ (P.residueCard : ℝ) := by exact_mod_cast hq
  linarith

/-- Norm identity and strict contraction `‖ε_v^r q_v^{-z}‖ = q_v^{-Re(z)} < 1` on the
open right half-plane `0 < z.re` whenever `2 ≤ P.residueCard`. -/
theorem norm_quadSign_mul_cpow_lt_one (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (z : ℂ) (hz : 0 < z.re) (r : ℤ) :
    ‖(quadSign P : ℂ) ^ r * (P.residueCard : ℂ) ^ (-z)‖ =
        (P.residueCard : ℝ) ^ (-z.re) ∧
      (P.residueCard : ℝ) ^ (-z.re) < 1 := by
  have hn1 : ‖(quadSign P : ℂ) ^ r‖ = 1 := (quadSign_zpow_period_and_norm P r).2.2
  have hn2 : ‖(P.residueCard : ℂ) ^ (-z)‖ = (P.residueCard : ℝ) ^ ((-z).re) :=
    Complex.norm_natCast_cpow_of_pos (residueCard_pos_of_two_le hq) (-z)
  refine ⟨by rw [norm_mul, hn1, one_mul, hn2, Complex.neg_re], ?_⟩
  exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard_real hq) (neg_neg_of_pos hz)

/-- Explicit two-sided norm bounds on `inverseEulerFactor` for `2 ≤ P.residueCard` and
`0 < z.re`. -/
theorem norm_inverseEulerFactor_bounds (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (z : ℂ) (hz : 0 < z.re) (r : ℤ) :
    0 < 1 - (P.residueCard : ℝ) ^ (-z.re) ∧
      1 - (P.residueCard : ℝ) ^ (-z.re) ≤ ‖inverseEulerFactor P z r‖ ∧
      ‖inverseEulerFactor P z r‖ ≤ 1 + (P.residueCard : ℝ) ^ (-z.re) := by
  obtain ⟨hnorm, hlt⟩ := norm_quadSign_mul_cpow_lt_one P hq z hz r
  set w : ℂ := (quadSign P : ℂ) ^ r * (P.residueCard : ℂ) ^ (-z)
  refine ⟨by linarith, ?_, ?_⟩
  · have htri : ‖(1 : ℂ)‖ - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := norm_sub_norm_le 1 w
    rwa [norm_one, hnorm] at htri
  · have htri : ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le 1 w
    rwa [norm_one, hnorm] at htri

/-- Nonvanishing of `1 - ε_v^r q_v^{-z}` and `localEulerFactor` together with their
multiplicative inverse relation on `0 < z.re` whenever `2 ≤ P.residueCard`. -/
theorem localEulerFactor_ne_zero (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (z : ℂ) (hz : 0 < z.re) (r : ℤ) :
    1 - (quadSign P : ℂ) ^ r * (P.residueCard : ℂ) ^ (-z) ≠ 0 ∧
      localEulerFactor P z r ≠ 0 ∧
      inverseEulerFactor P z r * localEulerFactor P z r = 1 := by
  obtain ⟨hpos, hle, _⟩ := norm_inverseEulerFactor_bounds P hq z hz r
  have hinv_ne : inverseEulerFactor P z r ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hpos hle)
  exact ⟨hinv_ne, inv_ne_zero hinv_ne, mul_inv_cancel₀ hinv_ne⟩

/-- Cleared-denominator two-sided norm bounds on `localEulerFactor` for `2 ≤ P.residueCard`
and `0 < z.re`. -/
theorem norm_localEulerFactor_bounds (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (z : ℂ) (hz : 0 < z.re) (r : ℤ) :
    1 ≤ (1 + (P.residueCard : ℝ) ^ (-z.re)) * ‖localEulerFactor P z r‖ ∧
      (1 - (P.residueCard : ℝ) ^ (-z.re)) * ‖localEulerFactor P z r‖ ≤ 1 := by
  obtain ⟨hpos, hlow, hupp⟩ := norm_inverseEulerFactor_bounds P hq z hz r
  have hinv_pos : 0 < ‖inverseEulerFactor P z r‖ := lt_of_lt_of_le hpos hlow
  have hmul_eq : ‖inverseEulerFactor P z r‖ * ‖localEulerFactor P z r‖ = 1 := by
    rw [localEulerFactor, norm_inv]
    exact mul_inv_cancel₀ (ne_of_gt hinv_pos)
  have hl_nn : 0 ≤ ‖localEulerFactor P z r‖ := norm_nonneg _
  exact ⟨hmul_eq.symm.trans_le (mul_le_mul_of_nonneg_right hupp hl_nn),
    (mul_le_mul_of_nonneg_right hlow hl_nn).trans_eq hmul_eq⟩

/-- Entire complex differentiability of `inverseEulerFactor` whenever `2 ≤ P.residueCard`. -/
theorem differentiable_inverseEulerFactor (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (r : ℤ) :
    Differentiable ℂ (fun z : ℂ => inverseEulerFactor P z r) := by
  intro z
  exact (differentiableAt_const (1 : ℂ)).sub
    (((differentiableAt_id (x := z)).neg.const_cpow
      (Or.inl (residueCard_cast_ne_zero hq))).const_mul ((quadSign P : ℂ) ^ r))

/-- Holomorphy (`DifferentiableAt ℂ`) of `localEulerFactor` on `0 < z.re` for
`2 ≤ P.residueCard`. -/
theorem differentiableAt_localEulerFactor (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (z : ℂ) (hz : 0 < z.re) (r : ℤ) :
    DifferentiableAt ℂ (fun w : ℂ => localEulerFactor P w r) z :=
  (differentiable_inverseEulerFactor P hq r z).inv (localEulerFactor_ne_zero P hq z hz r).1

private theorem differentiableAt_localEulerFactor_comp (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) {f : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ f s)
    (hre : 0 < (f s).re) (r : ℤ) :
    DifferentiableAt ℂ (fun w : ℂ => localEulerFactor P (f w) r) s :=
  (differentiableAt_localEulerFactor P hq (f s) hre r).comp s hf

/-- For every parity `r : ℤ`, pairing consecutive parities `r` and `r + 1` yields the
quadratic base-change Euler factor `baseChangeEulerFactor P z`. -/
theorem baseChangeEulerFactor_eq_consecutive_pair (P : UnramifiedQuadraticPlace)
    (z : ℂ) (r : ℤ) :
    localEulerFactor P z r * localEulerFactor P z (r + 1) = baseChangeEulerFactor P z := by
  rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t + 1 = 1 + 2 * t by ring, localEulerFactor_even_shift,
      show t + t = 0 + 2 * t by ring, localEulerFactor_even_shift]
    rfl
  · rw [show 2 * t + 1 + 1 = 0 + 2 * (t + 1) by ring, localEulerFactor_even_shift,
      show 2 * t + 1 = 1 + 2 * t by ring, localEulerFactor_even_shift, mul_comm]
    rfl

/-- Explicit split and inert formulas for the quadratic base-change Euler factor:
`L_{E_v}(z) = (1 - q_v^{-z})⁻¹ ^ 2` when split, and `(1 - q_v^{-2z})⁻¹` when inert. -/
theorem baseChangeEulerFactor_split_and_inert (q : ℕ) (hq : 1 ≤ q) (z : ℂ) :
    baseChangeEulerFactor { residueCard := q, isInert := false } z =
        (1 - (q : ℂ) ^ (-z))⁻¹ ^ 2 ∧
      baseChangeEulerFactor { residueCard := q, isInert := true } z =
        (1 - (q : ℂ) ^ (-(2 * z)))⁻¹ := by
  refine ⟨by simp only [baseChangeEulerFactor, localEulerFactor, inverseEulerFactor,
      quadSign_split, Int.cast_one, zpow_zero, zpow_one, one_mul, sq], ?_⟩
  unfold baseChangeEulerFactor localEulerFactor inverseEulerFactor
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have h2z : (q : ℂ) ^ (-(2 * z)) = ((q : ℂ) ^ (-z)) ^ 2 := by
    rw [show -(2 * z) = (-z) + (-z) by ring, Complex.cpow_add (-z) (-z) hq0, sq]
  rw [quadSign_inert, Int.cast_neg, Int.cast_one, zpow_zero, zpow_one, one_mul, neg_one_mul,
    sub_neg_eq_add, ← mul_inv, h2z]
  congr 1
  ring

/-- Nonvanishing and holomorphy of `baseChangeEulerFactor` on `0 < z.re` for `2 ≤ q_v`. -/
theorem baseChangeEulerFactor_ne_zero_and_holomorphic (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (z : ℂ) (hz : 0 < z.re) :
    baseChangeEulerFactor P z ≠ 0 ∧
      DifferentiableAt ℂ (fun w : ℂ => baseChangeEulerFactor P w) z :=
  ⟨mul_ne_zero (localEulerFactor_ne_zero P hq z hz 0).2.1
      (localEulerFactor_ne_zero P hq z hz 1).2.1,
    (differentiableAt_localEulerFactor P hq z hz 0).mul
      (differentiableAt_localEulerFactor P hq z hz 1)⟩

/-! ### Unramified Gindikin-Karpelevich numerator, denominator, and ratio for `U(n, n)` -/

/-- Unramified Gindikin-Karpelevich numerator product for `U(n, n)(F_v)`:
`a_{n,v}(s, m) = ∏_{k ∈ range n} L_v(2s - k, m + k)`. -/
noncomputable def gindikinNumerator (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ)
    (m : ℤ) : ℂ :=
  ∏ k ∈ Finset.range n, localEulerFactor P (2 * s - (k : ℂ)) (m + (k : ℤ))

/-- Unramified Gindikin-Karpelevich denominator product for `U(n, n)(F_v)`:
`b_{n,v}(s, m) = ∏_{k ∈ range n} L_v(2s + k + 1, m - (k + 1))`. -/
noncomputable def gindikinDenominator (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ)
    (m : ℤ) : ℂ :=
  ∏ k ∈ Finset.range n, localEulerFactor P (2 * s + (k : ℂ) + 1) (m - ((k : ℤ) + 1))

/-- Unramified Gindikin-Karpelevich spherical normalizing ratio
`c_{n,v}(s, m) = a_{n,v}(s, m) / b_{n,v}(s, m)` for `U(n, n)(F_v)`. -/
noncomputable def gindikinRatio (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ)
    (m : ℤ) : ℂ :=
  gindikinNumerator P n s m / gindikinDenominator P n s m

/-- Rank-`0` normalization `a_{0,v} = 1`, `b_{0,v} = 1`, and `c_{0,v} = 1`. -/
@[scoped simp]
theorem gindikin_zero (P : UnramifiedQuadraticPlace) (s : ℂ) (m : ℤ) :
    gindikinNumerator P 0 s m = 1 ∧
      gindikinDenominator P 0 s m = 1 ∧
      gindikinRatio P 0 s m = 1 := by
  simp [gindikinRatio, gindikinNumerator, gindikinDenominator]

/-- Rank-`1` unfolding for `U(1, 1)(F_v)`: `a_{1,v}(s, m) = L_v(2s, m)` and
`b_{1,v}(s, m) = L_v(2s + 1, m - 1)`. -/
@[scoped simp]
theorem gindikin_one (P : UnramifiedQuadraticPlace) (s : ℂ) (m : ℤ) :
    gindikinNumerator P 1 s m = localEulerFactor P (2 * s) m ∧
      gindikinDenominator P 1 s m = localEulerFactor P (2 * s + 1) (m - 1) := by
  simp [gindikinNumerator, gindikinDenominator]

/-- Inductive rank-`n` to rank-`(n + 1)` step recurrences for `gindikinNumerator`,
`gindikinDenominator`, and `gindikinRatio`. -/
theorem gindikin_succ (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ) (m : ℤ) :
    gindikinNumerator P (n + 1) s m =
        gindikinNumerator P n s m * localEulerFactor P (2 * s - (n : ℂ)) (m + (n : ℤ)) ∧
      gindikinDenominator P (n + 1) s m =
        gindikinDenominator P n s m *
          localEulerFactor P (2 * s + (n : ℂ) + 1) (m - ((n : ℤ) + 1)) ∧
      gindikinRatio P (n + 1) s m =
        gindikinRatio P n s m *
          (localEulerFactor P (2 * s - (n : ℂ)) (m + (n : ℤ)) /
            localEulerFactor P (2 * s + (n : ℂ) + 1) (m - ((n : ℤ) + 1))) := by
  have ha : gindikinNumerator P (n + 1) s m =
      gindikinNumerator P n s m * localEulerFactor P (2 * s - (n : ℂ)) (m + (n : ℤ)) :=
    Finset.prod_range_succ _ n
  have hb : gindikinDenominator P (n + 1) s m =
      gindikinDenominator P n s m *
        localEulerFactor P (2 * s + (n : ℂ) + 1) (m - ((n : ℤ) + 1)) :=
    Finset.prod_range_succ _ n
  exact ⟨ha, hb, by simp only [gindikinRatio, ha, hb, mul_div_mul_comm]⟩

/-- Klingen parabolic parameter-shift recurrences peeling off the `k = 0` factor. -/
theorem gindikin_klingen_shift (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ) (m : ℤ) :
    gindikinNumerator P (n + 1) s m =
        localEulerFactor P (2 * s) m * gindikinNumerator P n (s - 1 / 2) (m + 1) ∧
      gindikinDenominator P (n + 1) s m =
        localEulerFactor P (2 * s + 1) (m - 1) *
          gindikinDenominator P n (s + 1 / 2) (m - 1) := by
  refine ⟨?_, ?_⟩
  · rw [gindikinNumerator, Finset.prod_range_succ', mul_comm]
    simp only [Nat.cast_zero, sub_zero, add_zero]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show 2 * s - ((k : ℂ) + 1) = 2 * (s - 1 / 2) - (k : ℂ) by ring,
      show m + ((k : ℤ) + 1) = m + 1 + (k : ℤ) by ring]
  · rw [gindikinDenominator, Finset.prod_range_succ', mul_comm]
    simp only [Nat.cast_zero, add_zero, zero_add]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show 2 * s + ((k : ℂ) + 1) + 1 = 2 * (s + 1 / 2) + (k : ℂ) + 1 by ring,
      show m - ((k : ℤ) + 1 + 1) = m - 1 - ((k : ℤ) + 1) by ring]

/-- Equivalent positive-parity expression for `gindikinDenominator` via `ε_v^2 = 1`. -/
theorem gindikinDenominator_eq_add_parity (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ)
    (m : ℤ) :
    gindikinDenominator P n s m =
      ∏ k ∈ Finset.range n, localEulerFactor P (2 * s + (k : ℂ) + 1) (m + (k : ℤ) + 1) :=
  Finset.prod_congr rfl fun k _ => by
    simp only [localEulerFactor, inverseEulerFactor, quadSign_zpow_sub_eq_add]

/-- Quadratic base-change pairing identity expressing `m` times `m + 1` via `L_{E_v}`. -/
theorem gindikin_baseChange_pairing (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ)
    (m : ℤ) :
    gindikinNumerator P n s m * gindikinNumerator P n s (m + 1) =
        (∏ k ∈ Finset.range n, baseChangeEulerFactor P (2 * s - (k : ℂ))) ∧
      gindikinDenominator P n s m * gindikinDenominator P n s (m + 1) =
        (∏ k ∈ Finset.range n, baseChangeEulerFactor P (2 * s + (k : ℂ) + 1)) ∧
      gindikinRatio P n s m * gindikinRatio P n s (m + 1) =
        (∏ k ∈ Finset.range n, baseChangeEulerFactor P (2 * s - (k : ℂ))) /
          (∏ k ∈ Finset.range n, baseChangeEulerFactor P (2 * s + (k : ℂ) + 1)) := by
  have ha : gindikinNumerator P n s m * gindikinNumerator P n s (m + 1) =
      ∏ k ∈ Finset.range n, baseChangeEulerFactor P (2 * s - (k : ℂ)) := by
    rw [gindikinNumerator, gindikinNumerator, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by
      rw [show m + 1 + (k : ℤ) = (m + (k : ℤ)) + 1 by ring,
        baseChangeEulerFactor_eq_consecutive_pair]
  have hb : gindikinDenominator P n s m * gindikinDenominator P n s (m + 1) =
      ∏ k ∈ Finset.range n, baseChangeEulerFactor P (2 * s + (k : ℂ) + 1) := by
    rw [gindikinDenominator, gindikinDenominator, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by
      rw [show m + 1 - ((k : ℤ) + 1) = (m - ((k : ℤ) + 1)) + 1 by ring,
        baseChangeEulerFactor_eq_consecutive_pair]
  exact ⟨ha, hb, by rw [gindikinRatio, gindikinRatio, div_mul_div_comm, ha, hb]⟩

/-! ### Domain of convergence, nonvanishing, and holomorphy -/

/-- Positivity of the local Euler-factor real parts for `S : UnramifiedSiegelParameter` on
`-1 / 2 < s.re` and on `((S.siegelRank : ℝ) - 1) / 2 < s.re`. -/
theorem gindikin_factor_re_pos (S : UnramifiedSiegelParameter) (k : ℕ) (s : ℂ) :
    (-1 / 2 < s.re → 0 < (2 * s + (k : ℂ) + 1).re) ∧
      (k ∈ Finset.range S.siegelRank → ((S.siegelRank : ℝ) - 1) / 2 < s.re →
        0 < (2 * s - (k : ℂ)).re ∧ 1 < (2 * s + (k : ℂ) + 1).re) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hre1 : (2 * s + (k : ℂ) + 1).re = 2 * s.re + (k : ℝ) + 1 := by simp
  have hre2 : (2 * s - (k : ℂ)).re = 2 * s.re - (k : ℝ) := by simp
  refine ⟨fun _ => by linarith, fun hk _ => ?_⟩
  have hle : (k : ℝ) + 1 ≤ (S.siegelRank : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
  exact ⟨by linarith, by linarith⟩

/-- Nonvanishing and holomorphy of `gindikinDenominator` on `-1 / 2 < s.re` for
`2 ≤ P.residueCard`. -/
theorem gindikinDenominator_ne_zero_and_holomorphic (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) (s : ℂ) (hs : -1 / 2 < s.re) (m : ℤ) :
    gindikinDenominator P n s m ≠ 0 ∧
      DifferentiableAt ℂ (fun w : ℂ => gindikinDenominator P n w m) s := by
  have hpos : ∀ k : ℕ, 0 < (2 * s + (k : ℂ) + 1).re := fun k =>
    (gindikin_factor_re_pos { place := P, siegelRank := n, charParity := m } k s).1 hs
  refine ⟨Finset.prod_ne_zero_iff.mpr fun k _ => (localEulerFactor_ne_zero P hq _ (hpos k) _).2.1,
    DifferentiableAt.fun_finsetProd fun k _ => ?_⟩
  exact differentiableAt_localEulerFactor_comp P hq
    (((differentiableAt_id.const_mul 2).add (differentiableAt_const (k : ℂ))).add
      (differentiableAt_const 1)) (hpos k) _

/-- Nonvanishing and holomorphy of `gindikinDenominator` on the closed right half-plane
`0 ≤ s.re` for `2 ≤ P.residueCard`. -/
theorem gindikinDenominator_closedRightHalfPlane (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) (s : ℂ) (hs : 0 ≤ s.re) (m : ℤ) :
    gindikinDenominator P n s m ≠ 0 ∧
      DifferentiableAt ℂ (fun w : ℂ => gindikinDenominator P n w m) s :=
  gindikinDenominator_ne_zero_and_holomorphic P hq n s (by linarith) m

/-- Nonvanishing and holomorphy of `gindikinNumerator` on `((n : ℝ) - 1) / 2 < s.re` for
`2 ≤ P.residueCard`. -/
theorem gindikinNumerator_ne_zero_and_holomorphic (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) (s : ℂ) (hs : ((n : ℝ) - 1) / 2 < s.re) (m : ℤ) :
    gindikinNumerator P n s m ≠ 0 ∧
      DifferentiableAt ℂ (fun w : ℂ => gindikinNumerator P n w m) s := by
  have hpos : ∀ k ∈ Finset.range n, 0 < (2 * s - (k : ℂ)).re := fun k hk =>
    ((gindikin_factor_re_pos { place := P, siegelRank := n, charParity := m } k s).2 hk hs).1
  refine ⟨Finset.prod_ne_zero_iff.mpr fun k hk =>
      (localEulerFactor_ne_zero P hq _ (hpos k hk) _).2.1,
    DifferentiableAt.fun_finsetProd fun k hk => ?_⟩
  exact differentiableAt_localEulerFactor_comp P hq
    ((differentiableAt_id.const_mul 2).sub (differentiableAt_const (k : ℂ))) (hpos k hk) _

/-- Nonvanishing of `gindikinDenominator` and `gindikinRatio`, together with holomorphy of
`gindikinRatio`, on `((n : ℝ) - 1) / 2 < s.re` for `2 ≤ P.residueCard`. -/
theorem gindikinRatio_holomorphic_and_ne_zero (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) (s : ℂ) (hs : ((n : ℝ) - 1) / 2 < s.re) (m : ℤ) :
    gindikinDenominator P n s m ≠ 0 ∧
      gindikinRatio P n s m ≠ 0 ∧
      DifferentiableAt ℂ (fun w : ℂ => gindikinRatio P n w m) s := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  obtain ⟨ha_ne, ha_diff⟩ := gindikinNumerator_ne_zero_and_holomorphic P hq n s hs m
  obtain ⟨hb_ne, hb_diff⟩ := gindikinDenominator_ne_zero_and_holomorphic P hq n s (by linarith) m
  exact ⟨hb_ne, div_ne_zero ha_ne hb_ne, ha_diff.fun_div hb_diff hb_ne⟩

/-! ### Telescoping restricted-root factorization over long and short roots of `C_n` -/

/-- Product over the `n` diagonal long roots `2 λ_j = 2s + n - 1 - 2j` (`0 ≤ j < n`) in
the Siegel unipotent radical of `U(n, n)(F_v)`. -/
noncomputable def longRootProduct (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ)
    (m : ℤ) : ℂ :=
  ∏ j ∈ Finset.range n,
    localEulerFactor P (2 * s + (n : ℂ) - 1 - 2 * (j : ℂ))
        (if (2 : ℤ) * (j : ℤ) < (n : ℤ) - 1 then m + (n : ℤ) else m + (n : ℤ) + 1) /
      localEulerFactor P (2 * s + (n : ℂ) - 2 * (j : ℂ))
        (if (2 : ℤ) * (j : ℤ) ≤ (n : ℤ) - 1 then m + (n : ℤ) else m + (n : ℤ) + 1)

/-- Product over the `n(n - 1) / 2` off-diagonal short roots `λ_i + λ_j` (`0 ≤ i < j < n`)
in the Siegel unipotent radical of `U(n, n)(F_v)`. -/
noncomputable def shortRootProduct (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j,
    baseChangeEulerFactor P (2 * s + (n : ℂ) - 1 - (i : ℂ) - (j : ℂ)) /
      baseChangeEulerFactor P (2 * s + (n : ℂ) - (i : ℂ) - (j : ℂ))

private theorem finset_prod_div_telescope (g : ℕ → ℂ) (N : ℕ)
    (hg : ∀ i ∈ Finset.range (N + 1), g i ≠ 0) :
    (∏ i ∈ Finset.range N, g (i + 1) / g i) = g N / g 0 := by
  have haux : ∀ k, k ≤ N → (∏ i ∈ Finset.range k, g (i + 1) / g i) = g k / g 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      exact (div_self (hg 0 (Finset.mem_range.mpr (by omega)))).symm
    | succ k ih =>
      rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hk)]
      have hgk : g k ≠ 0 := hg k (Finset.mem_range.mpr (by omega))
      rw [div_mul_div_comm, mul_comm (g k) (g (k + 1))]
      exact mul_div_mul_right (g (k + 1)) (g 0) hgk
  exact haux N (le_refl N)

/-- Column-by-column telescoping of `shortRootProduct` at rank `n + 1` on the
Gindikin-Karpelevich half-plane. -/
theorem shortRootProduct_column_telescoping (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) (s : ℂ)
    (hs : (((n + 1 : ℕ) : ℝ) - 1) / 2 < s.re) :
    shortRootProduct P (n + 1) s =
      ∏ j ∈ Finset.range n,
        baseChangeEulerFactor P (2 * s + ((n + 1 : ℕ) : ℂ) - 2 * ((j : ℂ) + 1)) /
          baseChangeEulerFactor P (2 * s + ((n + 1 : ℕ) : ℂ) - ((j : ℂ) + 1)) := by
  rw [shortRootProduct, Finset.prod_range_succ']
  simp only [Finset.range_zero, Finset.prod_empty, mul_one]
  refine Finset.prod_congr rfl fun j hj => ?_
  set g : ℕ → ℂ := fun i =>
    baseChangeEulerFactor P (2 * s + ((n + 1 : ℕ) : ℂ) - (i : ℂ) - ((j + 1 : ℕ) : ℂ))
  have hg_ne : ∀ i ∈ Finset.range (j + 2), g i ≠ 0 := fun i hi => by
    have hi_le : (i : ℝ) ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
    have hr : (2 * s + ((n + 1 : ℕ) : ℂ) - (i : ℂ) - ((j + 1 : ℕ) : ℂ)).re =
        2 * s.re + ((n : ℝ) + 1) - (i : ℝ) - ((j : ℝ) + 1) := by
      push_cast
      simp
    push_cast at hs
    exact (baseChangeEulerFactor_ne_zero_and_holomorphic P hq _ (by linarith)).1
  have hstep : (∏ i ∈ Finset.range (j + 1),
      baseChangeEulerFactor P
          (2 * s + ((n + 1 : ℕ) : ℂ) - 1 - (i : ℂ) - ((j + 1 : ℕ) : ℂ)) /
        baseChangeEulerFactor P
          (2 * s + ((n + 1 : ℕ) : ℂ) - (i : ℂ) - ((j + 1 : ℕ) : ℂ))) =
      ∏ i ∈ Finset.range (j + 1), g (i + 1) / g i :=
    Finset.prod_congr rfl fun i _ => by
      simp only [g, Nat.cast_add, Nat.cast_one]
      congr 2
      ring
  rw [hstep, finset_prod_div_telescope g (j + 1) hg_ne]
  simp only [g, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
  congr 2
  ring

/-- Inductive peel-off recurrence for `shortRootProduct` from rank `n` (at `s - 1/2`)
to rank `n + 1` (at `s`) on the Gindikin-Karpelevich half-plane. -/
theorem shortRootProduct_succ (P : UnramifiedQuadraticPlace) (hq : 2 ≤ P.residueCard)
    (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : (((n + 1 : ℕ) : ℝ) - 1) / 2 < s.re) :
    shortRootProduct P (n + 1) s =
      (baseChangeEulerFactor P (2 * s) / baseChangeEulerFactor P (2 * s + (n : ℂ))) *
        shortRootProduct P n (s - 1 / 2) := by
  rw [shortRootProduct, Finset.prod_range_succ']
  simp only [Finset.range_zero, Finset.prod_empty, mul_one]
  have hsplit : (∏ j ∈ Finset.range n, ∏ i ∈ Finset.range (j + 1),
      baseChangeEulerFactor P
          (2 * s + ((n + 1 : ℕ) : ℂ) - 1 - (i : ℂ) - ((j + 1 : ℕ) : ℂ)) /
        baseChangeEulerFactor P
          (2 * s + ((n + 1 : ℕ) : ℂ) - (i : ℂ) - ((j + 1 : ℕ) : ℂ))) =
      (∏ j ∈ Finset.range n,
        baseChangeEulerFactor P (2 * s + (n : ℂ) - ((j : ℂ) + 1)) /
          baseChangeEulerFactor P (2 * s + (n : ℂ) - (j : ℂ))) *
        shortRootProduct P n (s - 1 / 2) := by
    rw [shortRootProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
      rw [show 2 * s + ((n : ℂ) + 1) - 1 - ((j : ℂ) + 1) = 2 * s + (n : ℂ) - ((j : ℂ) + 1) by ring,
        show 2 * s + ((n : ℂ) + 1) - ((j : ℂ) + 1) = 2 * s + (n : ℂ) - (j : ℂ) by ring]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show 2 * s + ((n : ℂ) + 1) - 1 - ((i : ℂ) + 1) - ((j : ℂ) + 1) =
            2 * (s - 1 / 2) + (n : ℂ) - 1 - (i : ℂ) - (j : ℂ) by ring,
        show 2 * s + ((n : ℂ) + 1) - ((i : ℂ) + 1) - ((j : ℂ) + 1) =
            2 * (s - 1 / 2) + (n : ℂ) - (i : ℂ) - (j : ℂ) by ring]
  rw [hsplit]
  congr 1
  set h : ℕ → ℂ := fun j => baseChangeEulerFactor P (2 * s + (n : ℂ) - (j : ℂ))
  have hh_ne : ∀ j ∈ Finset.range (n + 1), h j ≠ 0 := fun j hj => by
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hr : (2 * s + (n : ℂ) - (j : ℂ)).re = 2 * s.re + (n : ℝ) - (j : ℝ) := by simp
    push_cast at hs
    exact (baseChangeEulerFactor_ne_zero_and_holomorphic P hq _ (by linarith)).1
  have hform : (∏ j ∈ Finset.range n,
      baseChangeEulerFactor P (2 * s + (n : ℂ) - ((j : ℂ) + 1)) /
        baseChangeEulerFactor P (2 * s + (n : ℂ) - (j : ℂ))) =
      ∏ j ∈ Finset.range n, h (j + 1) / h j :=
    Finset.prod_congr rfl fun j _ => by simp only [h, Nat.cast_add, Nat.cast_one]
  rw [hform, finset_prod_div_telescope h n hh_ne]
  simp only [h, Nat.cast_zero, sub_zero, add_sub_cancel_right]

private theorem longRoot_term_match (P : UnramifiedQuadraticPlace) (n j : ℕ) (s : ℂ) (m : ℤ)
    (hnum : (2 : ℤ) * (j : ℤ) ≠ (n : ℤ) - 2)
    (hden : (2 : ℤ) * (j : ℤ) ≠ (n : ℤ) - 1) :
    localEulerFactor P (2 * (s - 1 / 2) + (n : ℂ) - 1 - 2 * (j : ℂ))
        (if (2 : ℤ) * (j : ℤ) < (n : ℤ) - 1 then m + 1 + (n : ℤ) else m + 1 + (n : ℤ) + 1) /
      localEulerFactor P (2 * (s - 1 / 2) + (n : ℂ) - 2 * (j : ℂ))
        (if (2 : ℤ) * (j : ℤ) ≤ (n : ℤ) - 1 then m + 1 + (n : ℤ) else m + 1 + (n : ℤ) + 1) =
    localEulerFactor P (2 * s + ((n + 1 : ℕ) : ℂ) - 1 - 2 * ((j + 1 : ℕ) : ℂ))
        (if (2 : ℤ) * ((j + 1 : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) - 1 then
          m + ((n + 1 : ℕ) : ℤ) else m + ((n + 1 : ℕ) : ℤ) + 1) /
      localEulerFactor P (2 * s + ((n + 1 : ℕ) : ℂ) - 2 * ((j + 1 : ℕ) : ℂ))
        (if (2 : ℤ) * ((j + 1 : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) - 1 then
          m + ((n + 1 : ℕ) : ℤ) else m + ((n + 1 : ℕ) : ℤ) + 1) := by
  have hmeq : m + 1 + (n : ℤ) = m + ((n + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  congr 1
  · congr 1
    · simp only [Nat.cast_add, Nat.cast_one]
      ring
    · by_cases hc : (2 : ℤ) * (j : ℤ) < (n : ℤ) - 1
      · rw [ite_eq_left hc, ite_eq_left (by omega), hmeq]
      · rw [ite_eq_right hc, ite_eq_right (by omega), hmeq]
  · congr 1
    · simp only [Nat.cast_add, Nat.cast_one]
      ring
    · by_cases hc : (2 : ℤ) * (j : ℤ) ≤ (n : ℤ) - 1
      · rw [ite_eq_left hc, ite_eq_left (by omega), hmeq]
      · rw [ite_eq_right hc, ite_eq_right (by omega), hmeq]

private theorem localEulerFactor_congr_mod_two (P : UnramifiedQuadraticPlace)
    {z₁ z₂ : ℂ} {r₁ r₂ : ℤ} (t : ℤ) (hz : z₁ = z₂) (hr : r₁ = r₂ + 2 * t) :
    localEulerFactor P z₁ r₁ = localEulerFactor P z₂ r₂ := by
  rw [hz, hr, localEulerFactor_even_shift]

private theorem longRootProduct_succ (P : UnramifiedQuadraticPlace) (hq : 2 ≤ P.residueCard)
    (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : (((n + 1 : ℕ) : ℝ) - 1) / 2 < s.re) (m : ℤ) :
    longRootProduct P (n + 1) s m =
      (localEulerFactor P (2 * s + (n : ℂ)) (m + (n : ℤ) + 1) /
          localEulerFactor P (2 * s + (n : ℂ) + 1) (m + (n : ℤ) + 1)) *
        (localEulerFactor P (2 * s) m / localEulerFactor P (2 * s) (m + 1)) *
        longRootProduct P n (s - 1 / 2) (m + 1) := by
  rw [longRootProduct, Finset.prod_range_succ', mul_comm _ (localEulerFactor _ _ _ / _)]
  have h0_lt : (2 : ℤ) * ((0 : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) - 1 := by omega
  have h0_le : (2 : ℤ) * ((0 : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) - 1 := by omega
  have hj0 : localEulerFactor P (2 * s + ((n + 1 : ℕ) : ℂ) - 1 - 2 * ((0 : ℕ) : ℂ))
        (if (2 : ℤ) * ((0 : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) - 1 then
          m + ((n + 1 : ℕ) : ℤ) else m + ((n + 1 : ℕ) : ℤ) + 1) /
      localEulerFactor P (2 * s + ((n + 1 : ℕ) : ℂ) - 2 * ((0 : ℕ) : ℂ))
        (if (2 : ℤ) * ((0 : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) - 1 then
          m + ((n + 1 : ℕ) : ℤ) else m + ((n + 1 : ℕ) : ℤ) + 1) =
      localEulerFactor P (2 * s + (n : ℂ)) (m + (n : ℤ) + 1) /
        localEulerFactor P (2 * s + (n : ℂ) + 1) (m + (n : ℤ) + 1) := by
    rw [ite_eq_left h0_lt, ite_eq_left h0_le]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero, ← add_assoc,
      add_sub_cancel_right]
  rw [hj0, mul_assoc]
  congr 1
  have hs_pos : 0 < (2 * s).re := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hr : (2 * s).re = 2 * s.re := by simp
    push_cast at hs
    linarith
  have hL0 := (localEulerFactor_ne_zero P hq (2 * s) hs_pos m).2.1
  have hL1 := (localEulerFactor_ne_zero P hq (2 * s) hs_pos (m + 1)).2.1
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    set N : ℕ := k + 1 + (k + 1)
    have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [longRootProduct, ← Finset.mul_prod_erase _ _ hk_mem]
    symm
    rw [← Finset.mul_prod_erase _ _ hk_mem, ← mul_assoc]
    congr 1
    · have hc1 : (2 : ℤ) * (k : ℤ) < (N : ℤ) - 1 := by omega
      have hc2 : ¬ ((2 : ℤ) * ((k + 1 : ℕ) : ℤ) < ((N + 1 : ℕ) : ℤ) - 1) := by omega
      have hc3 : (2 : ℤ) * (k : ℤ) ≤ (N : ℤ) - 1 := by omega
      have hc4 : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) ≤ ((N + 1 : ℕ) : ℤ) - 1 := by omega
      rw [ite_eq_left hc1, ite_eq_right hc2, ite_eq_left hc3, ite_eq_left hc4]
      simp only [N, Nat.cast_add, Nat.cast_one]
      have he1 : localEulerFactor P (2 * (s - 1 / 2) + ((k : ℂ) + 1 + ((k : ℂ) + 1)) - 1 -
            2 * (k : ℂ)) (m + 1 + ((k : ℤ) + 1 + ((k : ℤ) + 1))) =
          localEulerFactor P (2 * s) (m + 1) :=
        localEulerFactor_congr_mod_two P ((k : ℤ) + 1) (by ring) (by ring)
      have he2 : localEulerFactor P (2 * s + ((k : ℂ) + 1 + ((k : ℂ) + 1) + 1) - 1 -
            2 * ((k : ℂ) + 1)) (m + ((k : ℤ) + 1 + ((k : ℤ) + 1) + 1) + 1) =
          localEulerFactor P (2 * s) m :=
        localEulerFactor_congr_mod_two P ((k : ℤ) + 2) (by ring) (by ring)
      have hd1 : localEulerFactor P (2 * (s - 1 / 2) + ((k : ℂ) + 1 + ((k : ℂ) + 1)) -
            2 * (k : ℂ)) (m + 1 + ((k : ℤ) + 1 + ((k : ℤ) + 1))) =
          localEulerFactor P (2 * s + 1) (m + 1 + 2 * ((k : ℤ) + 1)) :=
        localEulerFactor_congr_mod_two P 0 (by ring) (by ring)
      have hd2 : localEulerFactor P (2 * s + ((k : ℂ) + 1 + ((k : ℂ) + 1) + 1) -
            2 * ((k : ℂ) + 1)) (m + ((k : ℤ) + 1 + ((k : ℤ) + 1) + 1)) =
          localEulerFactor P (2 * s + 1) (m + 1 + 2 * ((k : ℤ) + 1)) :=
        localEulerFactor_congr_mod_two P 0 (by ring) (by ring)
      have hden_ne : localEulerFactor P (2 * s + 1) (m + 1 + 2 * ((k : ℤ) + 1)) ≠ 0 := by
        have hr : (2 * s + 1).re = (2 * s).re + 1 := by simp
        exact (localEulerFactor_ne_zero P hq _ (by linarith) _).2.1
      rw [he1, he2, hd1, hd2]
      field_simp [hL0, hL1, hden_ne]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj_ne : j ≠ k := (Finset.mem_erase.mp hj).1
      exact longRoot_term_match P N j s m (by omega) (by omega)
  · set N : ℕ := 2 * t + 1
    have ht_mem : t ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [longRootProduct, ← Finset.mul_prod_erase _ _ ht_mem]
    symm
    rw [← Finset.mul_prod_erase _ _ ht_mem, ← mul_assoc]
    congr 1
    · have hc1 : ¬ ((2 : ℤ) * (t : ℤ) < (N : ℤ) - 1) := by omega
      have hc2 : ¬ ((2 : ℤ) * ((t + 1 : ℕ) : ℤ) < ((N + 1 : ℕ) : ℤ) - 1) := by omega
      have hc3 : (2 : ℤ) * (t : ℤ) ≤ (N : ℤ) - 1 := by omega
      have hc4 : ¬ ((2 : ℤ) * ((t + 1 : ℕ) : ℤ) ≤ ((N + 1 : ℕ) : ℤ) - 1) := by omega
      rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3, ite_eq_right hc4]
      simp only [N, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hn1 : localEulerFactor P (2 * (s - 1 / 2) + (2 * (t : ℂ) + 1) - 1 - 2 * (t : ℂ))
            (m + 1 + (2 * (t : ℤ) + 1) + 1) =
          localEulerFactor P (2 * s - 1) (m + 2 * (t : ℤ) + 3) :=
        localEulerFactor_congr_mod_two P 0 (by ring) (by ring)
      have hn2 : localEulerFactor P (2 * s + (2 * (t : ℂ) + 1 + 1) - 1 - 2 * ((t : ℂ) + 1))
            (m + (2 * (t : ℤ) + 1 + 1) + 1) =
          localEulerFactor P (2 * s - 1) (m + 2 * (t : ℤ) + 3) :=
        localEulerFactor_congr_mod_two P 0 (by ring) (by ring)
      have hd1 : localEulerFactor P (2 * (s - 1 / 2) + (2 * (t : ℂ) + 1) - 2 * (t : ℂ))
            (m + 1 + (2 * (t : ℤ) + 1)) = localEulerFactor P (2 * s) m :=
        localEulerFactor_congr_mod_two P ((t : ℤ) + 1) (by ring) (by ring)
      have hd2 : localEulerFactor P (2 * s + (2 * (t : ℂ) + 1 + 1) - 2 * ((t : ℂ) + 1))
            (m + (2 * (t : ℤ) + 1 + 1) + 1) = localEulerFactor P (2 * s) (m + 1) :=
        localEulerFactor_congr_mod_two P ((t : ℤ) + 1) (by ring) (by ring)
      rw [hn1, hn2, hd1, hd2]
      field_simp [hL0, hL1]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj_ne : j ≠ t := (Finset.mem_erase.mp hj).1
      exact longRoot_term_match P N j s m (by omega) (by omega)

/-- Exact Gindikin-Karpelevich restricted-root decomposition for `U(n, n)(F_v)`: on
`((n : ℝ) - 1) / 2 < s.re` with `2 ≤ P.residueCard`, `gindikinRatio` equals
`longRootProduct * shortRootProduct`. -/
theorem gindikinRatio_restrictedRoot_factorization (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) :
    ∀ (s : ℂ), ((n : ℝ) - 1) / 2 < s.re → ∀ (m : ℤ),
      gindikinRatio P n s m = longRootProduct P n s m * shortRootProduct P n s := by
  induction n with
  | zero =>
    intro s _ m
    simp [gindikinRatio, gindikinNumerator, gindikinDenominator, longRootProduct, shortRootProduct]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro s _ m
      rw [gindikinRatio, (gindikin_one P s m).1, (gindikin_one P s m).2]
      unfold longRootProduct shortRootProduct
      have hc1 : ¬ ((2 : ℤ) * ((0 : ℕ) : ℤ) < ((0 + 1 : ℕ) : ℤ) - 1) := by omega
      have hc2 : (2 : ℤ) * ((0 : ℕ) : ℤ) ≤ ((0 + 1 : ℕ) : ℤ) - 1 := by omega
      rw [Finset.prod_range_one, Finset.prod_range_one, Finset.range_zero, Finset.prod_empty,
        mul_one, ite_eq_right hc1, ite_eq_left hc2]
      simp only [zero_add, Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero, add_sub_cancel_right]
      rw [show m + 1 + 1 = m + 2 * 1 by ring, localEulerFactor_even_shift,
        show m + 1 = (m - 1) + 2 * 1 by ring, localEulerFactor_even_shift]
    · intro s hs m
      have hs_shift : ((n : ℝ) - 1) / 2 < (s - 1 / 2).re := by
        have hr : (s - 1 / 2).re = s.re - 1 / 2 := by
          rw [Complex.sub_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num]
        push_cast at hs
        linarith
      rw [longRootProduct_succ P hq n hn s hs m, shortRootProduct_succ P hq n hn s hs]
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hs_re : (n : ℝ) / 2 < s.re := by
        push_cast at hs
        linarith
      have h2s_pos : 0 < (2 * s).re := by
        have hr : (2 * s).re = 2 * s.re := by simp
        linarith
      have h2sn_pos : 0 < (2 * s + (n : ℂ)).re := by
        have hr : (2 * s + (n : ℂ)).re = 2 * s.re + (n : ℝ) := by simp
        linarith
      have hL2s_m := (localEulerFactor_ne_zero P hq (2 * s) h2s_pos m).2.1
      have hL2s_m1 := (localEulerFactor_ne_zero P hq (2 * s) h2s_pos (m + 1)).2.1
      have hL2sn_0 := (localEulerFactor_ne_zero P hq (2 * s + (n : ℂ)) h2sn_pos (m - (n : ℤ))).2.1
      have hL2sn_1 :=
        (localEulerFactor_ne_zero P hq (2 * s + (n : ℂ)) h2sn_pos (m + (n : ℤ) + 1)).2.1
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      have hb_shift : gindikinDenominator P (r + 1) (s - 1 / 2) (m + 1) =
          localEulerFactor P (2 * s) m * gindikinDenominator P r s m := by
        rw [gindikinDenominator, Finset.prod_range_succ', mul_comm]
        simp only [Nat.cast_zero, add_zero, zero_add]
        rw [show 2 * (s - 1 / 2) + 1 = 2 * s by ring, show m + 1 - 1 = m by ring]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [Nat.cast_add, Nat.cast_one]
        rw [show 2 * (s - 1 / 2) + ((k : ℂ) + 1) + 1 = 2 * s + (k : ℂ) + 1 by ring,
          show m + 1 - ((k : ℤ) + 1 + 1) = m - ((k : ℤ) + 1) by ring]
      have hb_succ2 : gindikinDenominator P (r + 1 + 1) s m =
          gindikinDenominator P r s m *
            localEulerFactor P (2 * s + ((r + 1 : ℕ) : ℂ)) (m - ((r + 1 : ℕ) : ℤ)) *
            localEulerFactor P (2 * s + ((r + 1 : ℕ) : ℂ) + 1)
              (m - (((r + 1 : ℕ) : ℤ) + 1)) := by
        rw [(gindikin_succ P (r + 1) s m).2.1, (gindikin_succ P r s m).2.1]
        have hzr : 2 * s + (r : ℂ) + 1 = 2 * s + ((r + 1 : ℕ) : ℂ) := by
          push_cast
          ring
        have hmr : m - ((r : ℤ) + 1) = m - ((r + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hzr, hmr]
      have hbr_ne := (gindikinDenominator_ne_zero_and_holomorphic P hq r s (by linarith) m).1
      have hb_shift_ne : gindikinDenominator P (r + 1) (s - 1 / 2) (m + 1) ≠ 0 := by
        rw [hb_shift]
        exact mul_ne_zero hL2s_m hbr_ne
      have hnum_ih : gindikinNumerator P (r + 1) (s - 1 / 2) (m + 1) =
          (longRootProduct P (r + 1) (s - 1 / 2) (m + 1) *
            shortRootProduct P (r + 1) (s - 1 / 2)) *
            gindikinDenominator P (r + 1) (s - 1 / 2) (m + 1) :=
        (div_eq_iff hb_shift_ne).mp (ih (s - 1 / 2) hs_shift (m + 1))
      have ha_succ := (gindikin_klingen_shift P (r + 1) s m).1
      have hbc_2s := (baseChangeEulerFactor_eq_consecutive_pair P (2 * s) m).symm
      have hbc_2sn : baseChangeEulerFactor P (2 * s + ((r + 1 : ℕ) : ℂ)) =
          localEulerFactor P (2 * s + ((r + 1 : ℕ) : ℂ)) (m - ((r + 1 : ℕ) : ℤ)) *
            localEulerFactor P (2 * s + ((r + 1 : ℕ) : ℂ)) (m + ((r + 1 : ℕ) : ℤ) + 1) := by
        rw [← baseChangeEulerFactor_eq_consecutive_pair P _ (m - ((r + 1 : ℕ) : ℤ))]
        congr 1
        rw [show m - ((r + 1 : ℕ) : ℤ) + 1 =
              (m + ((r + 1 : ℕ) : ℤ) + 1) + 2 * (-((r + 1 : ℕ) : ℤ)) by ring,
          localEulerFactor_even_shift]
      have hden_par : localEulerFactor P (2 * s + ((r + 1 : ℕ) : ℂ) + 1)
            (m - (((r + 1 : ℕ) : ℤ) + 1)) =
          localEulerFactor P (2 * s + ((r + 1 : ℕ) : ℂ) + 1)
            (m + ((r + 1 : ℕ) : ℤ) + 1) := by
        simp only [localEulerFactor, inverseEulerFactor, quadSign_zpow_sub_eq_add]
      have hLlast_ne : localEulerFactor P (2 * s + ((r + 1 : ℕ) : ℂ) + 1)
          (m + ((r + 1 : ℕ) : ℤ) + 1) ≠ 0 := by
        have hr_eq : (2 * s + ((r + 1 : ℕ) : ℂ) + 1).re =
            2 * s.re + ((r + 1 : ℕ) : ℝ) + 1 := by simp
        exact (localEulerFactor_ne_zero P hq _ (by linarith) _).2.1
      rw [gindikinRatio, ha_succ, hnum_ih, hb_succ2, hb_shift, hden_par, hbc_2s, hbc_2sn]
      field_simp [hL2s_m, hL2s_m1, hL2sn_0, hL2sn_1, hbr_ne, hLlast_ne]

/-- Nonvanishing of both `longRootProduct` and `shortRootProduct` on `((n : ℝ) - 1) / 2 < s.re`
for `2 ≤ P.residueCard`. -/
theorem restrictedRootProducts_ne_zero (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) (s : ℂ) (hs : ((n : ℝ) - 1) / 2 < s.re) (m : ℤ) :
    longRootProduct P n s m ≠ 0 ∧ shortRootProduct P n s ≠ 0 := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun j hj => ?_, Finset.prod_ne_zero_iff.mpr fun j hj => ?_⟩
  · have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
    have hr1 : (2 * s + (n : ℂ) - 1 - 2 * (j : ℂ)).re = 2 * s.re + (n : ℝ) - 1 - 2 * (j : ℝ) := by
      simp
    have hr2 : (2 * s + (n : ℂ) - 2 * (j : ℂ)).re = 2 * s.re + (n : ℝ) - 2 * (j : ℝ) := by simp
    exact div_ne_zero (localEulerFactor_ne_zero P hq _ (by linarith) _).2.1
      (localEulerFactor_ne_zero P hq _ (by linarith) _).2.1
  · refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
    have hi_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi)
    have hr1 : (2 * s + (n : ℂ) - 1 - (i : ℂ) - (j : ℂ)).re =
        2 * s.re + (n : ℝ) - 1 - (i : ℝ) - (j : ℝ) := by simp
    have hr2 : (2 * s + (n : ℂ) - (i : ℂ) - (j : ℂ)).re =
        2 * s.re + (n : ℝ) - (i : ℝ) - (j : ℝ) := by simp
    exact div_ne_zero (baseChangeEulerFactor_ne_zero_and_holomorphic P hq _ (by linarith)).1
      (baseChangeEulerFactor_ne_zero_and_holomorphic P hq _ (by linarith)).1

/-! ### Concrete parahoric Siegel intertwining operator `M_v(s, χ_v)` and normalization -/

/-- Standard `K_v`-spherical test vector `Φ_v^0 = (1, 1)` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def sphericalSection : EuclideanSpace ℂ (Fin 2) :=
  !₂[1, 1]

/-- Dual `K_v`-spherical test vector `Φ_v^{0,*} = (ε_v^m, ε_v^m)` twisted by `ε_v^m`. -/
noncomputable def dualSphericalSection (P : UnramifiedQuadraticPlace) (m : ℤ) :
    EuclideanSpace ℂ (Fin 2) := !₂[(quadSign P : ℂ) ^ m, (quadSign P : ℂ) ^ m]

/-- Anti-spherical Iwahori test vector `Ψ_v^{iw} = (1, -1)` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def iwahoriAntiSphericalSection : EuclideanSpace ℂ (Fin 2) := !₂[1, -1]

/-- Squared Hilbert norms `‖Φ_v^0‖^2 = 2`, `‖Φ_v^{0,*}‖^2 = 2`, and orthogonality
`⟪Φ_v^0, Ψ_v^{iw}⟫ = 0` in `EuclideanSpace ℂ (Fin 2)`. -/
theorem parahoricBasis_norms_and_orthogonality (P : UnramifiedQuadraticPlace) (m : ℤ) :
    ‖sphericalSection‖ ^ 2 = 2 ∧
      ‖dualSphericalSection P m‖ ^ 2 = 2 ∧
      inner ℂ sphericalSection iwahoriAntiSphericalSection = 0 := by
  have hn : ‖(quadSign P : ℂ) ^ m‖ = 1 := (quadSign_zpow_period_and_norm P m).2.2
  refine ⟨by rw [EuclideanSpace.norm_sq_eq]
             norm_num [Fin.sum_univ_two, sphericalSection], ?_,
    by rw [EuclideanSpace.inner_eq_star_dotProduct]
       simp [dotProduct, Fin.sum_univ_two, sphericalSection, iwahoriAntiSphericalSection]⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, dualSphericalSection, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hn]
  norm_num

/-- `2 × 2` symmetric Weyl-circulant matrix of the normalized local intertwining operator
`M_v^*(s, χ_v)` in the parahoric cell basis. -/
noncomputable def normalizedSiegelMatrix (P : UnramifiedQuadraticPlace) (s : ℂ)
    (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let eps : ℂ := (quadSign P : ℂ) ^ m
  let u : ℂ := eps * (P.residueCard : ℂ) ^ (-(2 * s))
  Matrix.of ![![(eps + u) / 2, (eps - u) / 2], ![(eps - u) / 2, (eps + u) / 2]]

/-- `2 × 2` symmetric Weyl-circulant matrix of the unnormalized Siegel intertwining operator
`M_v(s, χ_v)` in the parahoric cell basis. -/
noncomputable def siegelIntertwinerMatrix (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ)
    (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := gindikinRatio P n s m
  let eps : ℂ := (quadSign P : ℂ) ^ m
  let u : ℂ := eps * (P.residueCard : ℂ) ^ (-(2 * s))
  Matrix.of ![![c * (eps + u) / 2, c * (eps - u) / 2],
    ![c * (eps - u) / 2, c * (eps + u) / 2]]

/-- Normalized local Siegel intertwining operator `M_v^*(s, χ_v)` on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def normalizedIntertwiner (P : UnramifiedQuadraticPlace) (s : ℂ) (m : ℤ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanLin (normalizedSiegelMatrix P s m)

/-- Unnormalized Gindikin-Karpelevich local Siegel intertwining operator `M_v(s, χ_v)` on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def siegelIntertwiner (P : UnramifiedQuadraticPlace) (n : ℕ) (s : ℂ)
    (m : ℤ) : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanLin (siegelIntertwinerMatrix P n s m)

private theorem circulant2_mul_eq_one {a b c d : ℂ} (hac : a * c = 1) (hbd : b * d = 1) :
    Matrix.of ![![(a + b) / 2, (a - b) / 2], ![(a - b) / 2, (a + b) / 2]] *
      Matrix.of ![![(c + d) / 2, (c - d) / 2], ![(c - d) / 2, (c + d) / 2]] = 1 := by
  have hdiag : (a + b) / 2 * ((c + d) / 2) + (a - b) / 2 * ((c - d) / 2) = 1 := by
    calc
      (a + b) / 2 * ((c + d) / 2) + (a - b) / 2 * ((c - d) / 2)
        = (2 * (a * c) + 2 * (b * d)) / 4 := by ring
      _ = (2 * 1 + 2 * 1) / 4 := by rw [hac, hbd]
      _ = 1 := by norm_num
  have hoff : (a + b) / 2 * ((c - d) / 2) + (a - b) / 2 * ((c + d) / 2) = 0 := by
    calc
      (a + b) / 2 * ((c - d) / 2) + (a - b) / 2 * ((c + d) / 2)
        = (2 * (a * c) - 2 * (b * d)) / 4 := by ring
      _ = (2 * 1 - 2 * 1) / 4 := by rw [hac, hbd]
      _ = 0 := by norm_num
  have hdiag' : (a - b) / 2 * ((c - d) / 2) + (a + b) / 2 * ((c + d) / 2) = 1 := by
    rw [add_comm]
    exact hdiag
  have hoff' : (a - b) / 2 * ((c + d) / 2) + (a + b) / 2 * ((c - d) / 2) = 0 := by
    rw [add_comm]
    exact hoff
  ext i j
  fin_cases i
  · fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hoff
  · fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hoff'
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hdiag'

/-- Trace and determinant of `normalizedSiegelMatrix`, matching the sum and product of
its two parahoric-Iwahori eigenvalues `ε_v^m` and `ε_v^m q_v^{-2s}`. -/
theorem trace_and_det_normalizedSiegelMatrix (P : UnramifiedQuadraticPlace) (s : ℂ) (m : ℤ) :
    Matrix.trace (normalizedSiegelMatrix P s m) =
        (quadSign P : ℂ) ^ m * (1 + (P.residueCard : ℂ) ^ (-(2 * s))) ∧
      Matrix.det (normalizedSiegelMatrix P s m) = (P.residueCard : ℂ) ^ (-(2 * s)) := by
  set eps : ℂ := (quadSign P : ℂ) ^ m
  set u : ℂ := (P.residueCard : ℂ) ^ (-(2 * s))
  have heps2 : eps * eps = 1 := sq_quadSign_zpow P m
  refine ⟨?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, normalizedSiegelMatrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [Matrix.det_fin_two]
    simp only [normalizedSiegelMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc
      (eps + eps * u) / 2 * ((eps + eps * u) / 2) - (eps - eps * u) / 2 * ((eps - eps * u) / 2)
        = (eps * eps) * u := by ring
      _ = u := by rw [heps2, one_mul]

/-- Exact matrix and operator normalization relation
`M_v(s, χ_v) = c_{n,v}(s, m) • M_v^*(s, χ_v)`. -/
theorem siegelIntertwiner_eq_gindikinRatio_smul (P : UnramifiedQuadraticPlace) (n : ℕ)
    (s : ℂ) (m : ℤ) :
    siegelIntertwinerMatrix P n s m =
        gindikinRatio P n s m • normalizedSiegelMatrix P s m ∧
      siegelIntertwiner P n s m =
        gindikinRatio P n s m • normalizedIntertwiner P s m := by
  have hmat : siegelIntertwinerMatrix P n s m =
      gindikinRatio P n s m • normalizedSiegelMatrix P s m := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [siegelIntertwinerMatrix, normalizedSiegelMatrix, mul_div_assoc]
      · simp [siegelIntertwinerMatrix, normalizedSiegelMatrix, mul_div_assoc]
    · fin_cases j
      · simp [siegelIntertwinerMatrix, normalizedSiegelMatrix, mul_div_assoc]
      · simp [siegelIntertwinerMatrix, normalizedSiegelMatrix, mul_div_assoc]
  exact ⟨hmat, by rw [siegelIntertwiner, normalizedIntertwiner, hmat, LinearEquiv.map_smul]⟩

/-- Action of `normalizedIntertwiner` on the spherical and anti-spherical Iwahori sections. -/
theorem normalizedIntertwiner_eigenlines (P : UnramifiedQuadraticPlace) (s : ℂ) (m : ℤ) :
    normalizedIntertwiner P s m sphericalSection = dualSphericalSection P m ∧
      normalizedIntertwiner P s m iwahoriAntiSphericalSection =
        ((quadSign P : ℂ) ^ m * (P.residueCard : ℂ) ^ (-(2 * s))) •
          iwahoriAntiSphericalSection := by
  refine ⟨PiLp.ext fun i => ?_, PiLp.ext fun i => ?_⟩
  · fin_cases i
    · simp [normalizedIntertwiner, Matrix.toLpLin_apply, sphericalSection, dualSphericalSection,
        normalizedSiegelMatrix]
      ring
    · simp [normalizedIntertwiner, Matrix.toLpLin_apply, sphericalSection, dualSphericalSection,
        normalizedSiegelMatrix]
      ring
  · fin_cases i
    · simp [normalizedIntertwiner, Matrix.toLpLin_apply, iwahoriAntiSphericalSection,
        normalizedSiegelMatrix]
      ring
    · simp [normalizedIntertwiner, Matrix.toLpLin_apply, iwahoriAntiSphericalSection,
        normalizedSiegelMatrix]
      ring

/-- Unramified Gindikin-Karpelevich spherical intertwining formula for `U(n, n)(F_v)`:
`M_v(s, χ_v) Φ_v^0 = (a_{n,v}(s, m) / b_{n,v}(s, m)) • Φ_v^{0,*}` with `b_{n,v}(s, m) ≠ 0`. -/
theorem siegelIntertwiner_sphericalSection (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) (s : ℂ) (hs : ((n : ℝ) - 1) / 2 < s.re) (m : ℤ) :
    gindikinDenominator P n s m ≠ 0 ∧
      siegelIntertwiner P n s m sphericalSection =
        (gindikinNumerator P n s m / gindikinDenominator P n s m) •
          dualSphericalSection P m := by
  refine ⟨(gindikinRatio_holomorphic_and_ne_zero P hq n s hs m).1, ?_⟩
  rw [(siegelIntertwiner_eq_gindikinRatio_smul P n s m).2, LinearMap.smul_apply,
    (normalizedIntertwiner_eigenlines P s m).1, gindikinRatio]

/-- Genuine non-scalarity of `normalizedIntertwiner` and `siegelIntertwiner` on
`((n : ℝ) - 1) / 2 < s.re` for `2 ≤ P.residueCard` and `1 ≤ n`. -/
theorem siegelIntertwiner_not_scalar (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) (hn : 1 ≤ n) (s : ℂ)
    (hs : ((n : ℝ) - 1) / 2 < s.re) (m : ℤ) (c : ℂ) :
    (∃ v : EuclideanSpace ℂ (Fin 2), normalizedIntertwiner P s m v ≠ c • v) ∧
      (∃ v : EuclideanSpace ℂ (Fin 2), siegelIntertwiner P n s m v ≠ c • v) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : (2 * s).re = 2 * s.re := by simp
  have hpow_ne_one : (P.residueCard : ℂ) ^ (-(2 * s)) ≠ 1 := fun h1 => by
    obtain ⟨heq, hlt⟩ := norm_quadSign_mul_cpow_lt_one P hq (2 * s) (by linarith) 0
    rw [zpow_zero, one_mul, h1, norm_one] at heq
    exact lt_irrefl 1 (heq.trans_lt hlt)
  have heps_ne : (quadSign P : ℂ) ^ m ≠ 0 := zpow_ne_zero m (quadSign_cast_ne_zero P)
  have heig_ne : (quadSign P : ℂ) ^ m * (P.residueCard : ℂ) ^ (-(2 * s)) ≠
      (quadSign P : ℂ) ^ m := fun heq =>
    hpow_ne_one (mul_left_cancel₀ heps_ne (heq.trans (mul_one _).symm))
  have hnorm_nonscalar : ∀ a : ℂ,
      ∃ v : EuclideanSpace ℂ (Fin 2), normalizedIntertwiner P s m v ≠ a • v := fun a => by
    by_cases ha : a = (quadSign P : ℂ) ^ m
    · refine ⟨iwahoriAntiSphericalSection, fun hcon => heig_ne ?_⟩
      rw [(normalizedIntertwiner_eigenlines P s m).2, ha] at hcon
      have h0 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) => w.ofLp 0) hcon
      simpa [iwahoriAntiSphericalSection] using h0
    · refine ⟨sphericalSection, fun hcon => ha ?_⟩
      rw [(normalizedIntertwiner_eigenlines P s m).1] at hcon
      have h0 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) => w.ofLp 0) hcon
      simpa [dualSphericalSection, sphericalSection] using h0.symm
  refine ⟨hnorm_nonscalar c, ?_⟩
  have hcr_ne := (gindikinRatio_holomorphic_and_ne_zero P hq n s hs m).2.1
  obtain ⟨v, hv⟩ := hnorm_nonscalar (c / gindikinRatio P n s m)
  refine ⟨v, fun hcon => hv ?_⟩
  rw [(siegelIntertwiner_eq_gindikinRatio_smul P n s m).2, LinearMap.smul_apply] at hcon
  have hdiv : gindikinRatio P n s m • ((c / gindikinRatio P n s m) • v) = c • v := by
    rw [smul_smul, mul_div_cancel₀ c hcr_ne]
  exact smul_right_injective (EuclideanSpace ℂ (Fin 2)) hcr_ne (hcon.trans hdiv.symm)

/-- Involutive functional equation `M_v^*(-s, χ_v) ∘ M_v^*(s, χ_v) = id` on
`EuclideanSpace ℂ (Fin 2)` and on `sphericalSection` for `2 ≤ P.residueCard`. -/
theorem normalizedIntertwiner_comp_neg (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (s : ℂ) (m : ℤ) :
    normalizedSiegelMatrix P (-s) m * normalizedSiegelMatrix P s m = 1 ∧
      (normalizedIntertwiner P (-s) m).comp (normalizedIntertwiner P s m) = LinearMap.id ∧
      normalizedIntertwiner P (-s) m (normalizedIntertwiner P s m sphericalSection) =
        sphericalSection := by
  have hq0 : (P.residueCard : ℂ) ≠ 0 := residueCard_cast_ne_zero hq
  have heps2 : (quadSign P : ℂ) ^ m * (quadSign P : ℂ) ^ m = 1 := sq_quadSign_zpow P m
  have hpow_mul : (P.residueCard : ℂ) ^ (-(2 * (-s))) * (P.residueCard : ℂ) ^ (-(2 * s)) = 1 := by
    rw [← Complex.cpow_add _ _ hq0, show -(2 * (-s)) + -(2 * s) = 0 by ring, Complex.cpow_zero]
  have hu_prod : ((quadSign P : ℂ) ^ m * (P.residueCard : ℂ) ^ (-(2 * (-s)))) *
      ((quadSign P : ℂ) ^ m * (P.residueCard : ℂ) ^ (-(2 * s))) = 1 := by
    rw [mul_mul_mul_comm, heps2, hpow_mul, mul_one]
  have hmat : normalizedSiegelMatrix P (-s) m * normalizedSiegelMatrix P s m = 1 :=
    circulant2_mul_eq_one heps2 hu_prod
  have hcomp : (normalizedIntertwiner P (-s) m).comp (normalizedIntertwiner P s m) =
      LinearMap.id := by
    rw [normalizedIntertwiner, normalizedIntertwiner, ← Matrix.toLpLin_mul_same, hmat,
      Matrix.toLpLin_one]
  exact ⟨hmat, hcomp, LinearMap.congr_fun hcomp sphericalSection⟩

/-- Unitary matrix identity, sesquilinear inner-product preservation, and Hilbert norm
preservation of `normalizedIntertwiner` on `s.re = 0` for `2 ≤ P.residueCard`. -/
theorem normalizedIntertwiner_unitary_imagAxis (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (s : ℂ) (hs : s.re = 0) (m : ℤ)
    (u v : EuclideanSpace ℂ (Fin 2)) :
    (normalizedSiegelMatrix P s m).conjTranspose * normalizedSiegelMatrix P s m = 1 ∧
      inner ℂ (normalizedIntertwiner P s m u) (normalizedIntertwiner P s m v) =
        inner ℂ u v ∧
      ‖normalizedIntertwiner P s m v‖ = ‖v‖ := by
  set eps : ℂ := (quadSign P : ℂ) ^ m
  set w : ℂ := eps * (P.residueCard : ℂ) ^ (-(2 * s))
  have heps_star : star eps = eps := by
    rcases quadSign_zpow_dichotomy P m with h | h
    · simp only [eps, h, star_one]
    · simp only [eps, h, star_neg, star_one]
  have heps2 : eps * eps = 1 := sq_quadSign_zpow P m
  have hw_norm : ‖w‖ = 1 := by
    have hre0 : (-(2 * s)).re = 0 := by simp [hs]
    rw [norm_mul, (quadSign_zpow_period_and_norm P m).2.2, one_mul,
      Complex.norm_natCast_cpow_of_pos (residueCard_pos_of_two_le hq), hre0, Real.rpow_zero]
  have hw_star_mul : star w * w = 1 := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj', hw_norm]
    norm_num
  have hct : (normalizedSiegelMatrix P s m).conjTranspose =
      Matrix.of ![![(eps + star w) / 2, (eps - star w) / 2],
        ![(eps - star w) / 2, (eps + star w) / 2]] := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [normalizedSiegelMatrix, Matrix.conjTranspose_apply, star_div₀, heps_star, eps, w]
      · simp [normalizedSiegelMatrix, Matrix.conjTranspose_apply, star_div₀, heps_star, eps, w]
    · fin_cases j
      · simp [normalizedSiegelMatrix, Matrix.conjTranspose_apply, star_div₀, heps_star, eps, w]
      · simp [normalizedSiegelMatrix, Matrix.conjTranspose_apply, star_div₀, heps_star, eps, w]
  have hmat : (normalizedSiegelMatrix P s m).conjTranspose * normalizedSiegelMatrix P s m = 1 := by
    rw [hct]
    exact circulant2_mul_eq_one heps2 hw_star_mul
  have hinner_pair : ∀ x y : EuclideanSpace ℂ (Fin 2),
      inner ℂ (normalizedIntertwiner P s m x) (normalizedIntertwiner P s m y) = inner ℂ x y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [normalizedIntertwiner, Matrix.toLpLin_apply]
    rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hmat, Matrix.vecMul_one, dotProduct_comm]
  refine ⟨hmat, hinner_pair u v, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner_pair v v]

private theorem euclidean2_decomp (w : EuclideanSpace ℂ (Fin 2)) :
    w = (w.ofLp 0) • (!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) +
      (w.ofLp 1) • (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp
  · simp

/-- Entire complex differentiability of `normalizedIntertwiner` and holomorphy of
`siegelIntertwiner` on `((n : ℝ) - 1) / 2 < s.re` whenever `2 ≤ P.residueCard`. -/
theorem differentiableAt_siegelIntertwiners (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) (s : ℂ) (m : ℤ) (v : EuclideanSpace ℂ (Fin 2)) :
    DifferentiableAt ℂ (fun w : ℂ => normalizedIntertwiner P w m v) s ∧
      (((n : ℝ) - 1) / 2 < s.re →
        DifferentiableAt ℂ (fun w : ℂ => siegelIntertwiner P n w m v) s) := by
  have hq0 : (P.residueCard : ℂ) ≠ 0 := residueCard_cast_ne_zero hq
  have hu : DifferentiableAt ℂ
      (fun w : ℂ => (quadSign P : ℂ) ^ m * (P.residueCard : ℂ) ^ (-(2 * w))) s :=
    ((differentiableAt_id.const_mul 2).neg.const_cpow (Or.inl hq0)).const_mul _
  have hplus := ((differentiableAt_const ((quadSign P : ℂ) ^ m)).add hu).div_const 2
  have hminus := ((differentiableAt_const ((quadSign P : ℂ) ^ m)).sub hu).div_const 2
  have hc0 : DifferentiableAt ℂ (fun w : ℂ => (normalizedIntertwiner P w m v).ofLp 0) s := by
    refine ((hplus.mul_const (v.ofLp 0)).add (hminus.mul_const (v.ofLp 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)
    simp [normalizedIntertwiner, Matrix.toLpLin_apply, normalizedSiegelMatrix, dotProduct,
      Fin.sum_univ_two]
  have hc1 : DifferentiableAt ℂ (fun w : ℂ => (normalizedIntertwiner P w m v).ofLp 1) s := by
    refine ((hminus.mul_const (v.ofLp 0)).add (hplus.mul_const (v.ofLp 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)
    simp [normalizedIntertwiner, Matrix.toLpLin_apply, normalizedSiegelMatrix, dotProduct,
      Fin.sum_univ_two]
  have hnorm_diff : DifferentiableAt ℂ (fun w : ℂ => normalizedIntertwiner P w m v) s := by
    refine ((hc0.smul_const (!₂[1, 0] : EuclideanSpace ℂ (Fin 2))).add
      (hc1.smul_const (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => (euclidean2_decomp _))
  refine ⟨hnorm_diff, fun hs => ?_⟩
  have hfun2 : (fun w : ℂ => siegelIntertwiner P n w m v) =
      fun w : ℂ => gindikinRatio P n w m • normalizedIntertwiner P w m v :=
    funext fun w => by
      rw [(siegelIntertwiner_eq_gindikinRatio_smul P n w m).2, LinearMap.smul_apply]
  rw [hfun2]
  exact (gindikinRatio_holomorphic_and_ne_zero P hq n s hs m).2.2.smul hnorm_diff

/-! ### Closed `0`-binder ground producers at ranks `n = 2` and `n = 3` -/

/-- Concrete split quadratic place over residue cardinality `q = 3` (`ε_v = +1`). -/
def splitPlace3 : UnramifiedQuadraticPlace := { residueCard := 3, isInert := false }

/-- Concrete inert quadratic place over residue cardinality `q = 5` (`ε_v = -1`). -/
def inertPlace5 : UnramifiedQuadraticPlace := { residueCard := 5, isInert := true }

/-- Concrete inert quadratic place over residue cardinality `q = 7` (`ε_v = -1`). -/
def inertPlace7 : UnramifiedQuadraticPlace := { residueCard := 7, isInert := true }

/-- Degenerate boundary counterexample place with residue cardinality `q = 1`. -/
def degeneratePlace1 : UnramifiedQuadraticPlace := { residueCard := 1, isInert := false }

/-- Rank-`2` split unitary Siegel configuration (`q = 3`, `ε_v = 1`, even parity `m = 0`). -/
def splitRank2EvenParam : UnramifiedSiegelParameter := ⟨splitPlace3, 2, 0⟩

/-- Rank-`3` split unitary Siegel configuration (`q = 3`, `ε_v = 1`, odd parity `m = 1`). -/
def splitRank3OddParam : UnramifiedSiegelParameter := ⟨splitPlace3, 3, 1⟩

/-- Rank-`2` inert unitary Siegel configuration (`q = 5`, `ε_v = -1`, odd parity `m = 1`). -/
def inertRank2OddParam : UnramifiedSiegelParameter := ⟨inertPlace5, 2, 1⟩

/-- Rank-`3` inert unitary Siegel configuration (`q = 7`, `ε_v = -1`, even parity `m = 2`). -/
def inertRank3EvenParam : UnramifiedSiegelParameter := ⟨inertPlace7, 3, 2⟩

private theorem localEulerFactor_at_nat (P : UnramifiedQuadraticPlace) (z : ℂ) (k : ℕ)
    (hz : z = (k : ℂ)) (r : ℤ) :
    localEulerFactor P z r =
      (1 - (quadSign P : ℂ) ^ r * ((P.residueCard : ℂ) ^ k)⁻¹)⁻¹ := by
  rw [hz, localEulerFactor, inverseEulerFactor, Complex.cpow_neg, Complex.cpow_natCast]

/-- Exact field projections and admissibility bounds for `splitPlace3`, `inertPlace5`, and
`inertPlace7`. -/
theorem groundPlaces_fields_and_signs :
    (2 ≤ UnramifiedQuadraticPlace.residueCard splitPlace3 ∧
      UnramifiedQuadraticPlace.isInert splitPlace3 = false ∧ quadSign splitPlace3 = 1) ∧
    (2 ≤ UnramifiedQuadraticPlace.residueCard inertPlace5 ∧
      UnramifiedQuadraticPlace.isInert inertPlace5 = true ∧ quadSign inertPlace5 = -1) ∧
    (2 ≤ UnramifiedQuadraticPlace.residueCard inertPlace7 ∧
      UnramifiedQuadraticPlace.isInert inertPlace7 = true ∧ quadSign inertPlace7 = -1) := by
  decide

/-- Closed evaluation of `splitRank2EvenParam` (`n = 2`, `q = 3`, `ε_v = 1`, `m = 0`) at
`s = 1`, exercising every field and exact ratio `130 / 81`. -/
theorem splitRank2EvenParam_ground_eval :
    UnramifiedSiegelParameter.place splitRank2EvenParam = splitPlace3 ∧
      UnramifiedSiegelParameter.siegelRank splitRank2EvenParam = 2 ∧
      UnramifiedSiegelParameter.charParity splitRank2EvenParam = 0 ∧
      siegelIntertwiner splitRank2EvenParam.place splitRank2EvenParam.siegelRank 1
          splitRank2EvenParam.charParity sphericalSection =
        (130 / 81 : ℂ) • dualSphericalSection splitPlace3 0 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hs : (((2 : ℕ) : ℝ) - 1) / 2 < (1 : ℂ).re := by norm_num
  simp only [splitRank2EvenParam]
  rw [(siegelIntertwiner_sphericalSection splitPlace3 (by decide) 2 1 hs 0).2]
  congr 1
  simp only [gindikinNumerator, gindikinDenominator, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, one_mul]
  rw [localEulerFactor_at_nat splitPlace3 _ 2 (by norm_num),
    localEulerFactor_at_nat splitPlace3 _ 1 (by norm_num),
    localEulerFactor_at_nat splitPlace3 _ 3 (by norm_num),
    localEulerFactor_at_nat splitPlace3 _ 4 (by norm_num)]
  norm_num [splitPlace3, quadSign]

/-- Closed evaluation of `inertRank2OddParam` (`n = 2`, `q = 5`, `ε_v = -1`, `m = 1`) at
`s = 1`, exercising every field, exact ratio `9703 / 8125`, and dual vector `(-1, -1)`. -/
theorem inertRank2OddParam_ground_eval :
    UnramifiedSiegelParameter.place inertRank2OddParam = inertPlace5 ∧
      UnramifiedSiegelParameter.siegelRank inertRank2OddParam = 2 ∧
      UnramifiedSiegelParameter.charParity inertRank2OddParam = 1 ∧
      siegelIntertwiner inertRank2OddParam.place inertRank2OddParam.siegelRank 1
          inertRank2OddParam.charParity sphericalSection =
        (9703 / 8125 : ℂ) • (!₂[-1, -1] : EuclideanSpace ℂ (Fin 2)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hs : (((2 : ℕ) : ℝ) - 1) / 2 < (1 : ℂ).re := by norm_num
  have hdual : dualSphericalSection inertPlace5 1 = (!₂[-1, -1] : EuclideanSpace ℂ (Fin 2)) := by
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [dualSphericalSection, inertPlace5]
    · simp [dualSphericalSection, inertPlace5]
  simp only [inertRank2OddParam]
  rw [(siegelIntertwiner_sphericalSection inertPlace5 (by decide) 2 1 hs 1).2, hdual]
  congr 1
  simp only [gindikinNumerator, gindikinDenominator, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, one_mul]
  rw [localEulerFactor_at_nat inertPlace5 _ 2 (by norm_num),
    localEulerFactor_at_nat inertPlace5 _ 1 (by norm_num),
    localEulerFactor_at_nat inertPlace5 _ 3 (by norm_num),
    localEulerFactor_at_nat inertPlace5 _ 4 (by norm_num)]
  norm_num [inertPlace5, quadSign]

/-- Closed evaluation of `splitRank3OddParam` (`n = 3`, `q = 3`, `ε_v = 1`, `m = 1`) at
`s = 3 / 2`, exercising every field and exact ratio `33880 / 19683`. -/
theorem splitRank3OddParam_ground_eval :
    UnramifiedSiegelParameter.place splitRank3OddParam = splitPlace3 ∧
      UnramifiedSiegelParameter.siegelRank splitRank3OddParam = 3 ∧
      UnramifiedSiegelParameter.charParity splitRank3OddParam = 1 ∧
      gindikinRatio splitRank3OddParam.place splitRank3OddParam.siegelRank (3 / 2 : ℂ)
          splitRank3OddParam.charParity =
        (33880 / 19683 : ℂ) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [splitRank3OddParam, gindikinRatio, gindikinNumerator, gindikinDenominator,
    Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  rw [localEulerFactor_at_nat splitPlace3 _ 3 (by norm_num),
    localEulerFactor_at_nat splitPlace3 _ 2 (by norm_num),
    localEulerFactor_at_nat splitPlace3 _ 1 (by norm_num),
    localEulerFactor_at_nat splitPlace3 _ 4 (by norm_num),
    localEulerFactor_at_nat splitPlace3 _ 5 (by norm_num),
    localEulerFactor_at_nat splitPlace3 _ 6 (by norm_num)]
  norm_num [splitPlace3, quadSign]

/-- Closed evaluation of `inertRank3EvenParam` (`n = 3`, `q = 7`, `ε_v = -1`, `m = 2`) at
`s = 3 / 2`, exercising every field, numerator `117649 / 102600`, and root factorization. -/
theorem inertRank3EvenParam_ground_eval :
    UnramifiedSiegelParameter.place inertRank3EvenParam = inertPlace7 ∧
      UnramifiedSiegelParameter.siegelRank inertRank3EvenParam = 3 ∧
      UnramifiedSiegelParameter.charParity inertRank3EvenParam = 2 ∧
      (gindikinNumerator inertRank3EvenParam.place inertRank3EvenParam.siegelRank (3 / 2 : ℂ)
          inertRank3EvenParam.charParity = (117649 / 102600 : ℂ) ∧
        gindikinRatio inertRank3EvenParam.place inertRank3EvenParam.siegelRank (3 / 2 : ℂ)
            inertRank3EvenParam.charParity =
          longRootProduct inertPlace7 3 (3 / 2 : ℂ) 2 *
            shortRootProduct inertPlace7 3 (3 / 2 : ℂ)) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp only [inertRank3EvenParam, gindikinNumerator, Finset.prod_range_succ, Finset.range_zero,
      Finset.prod_empty, one_mul]
    rw [localEulerFactor_at_nat inertPlace7 _ 3 (by norm_num),
      localEulerFactor_at_nat inertPlace7 _ 2 (by norm_num),
      localEulerFactor_at_nat inertPlace7 _ 1 (by norm_num)]
    norm_num [inertPlace7, quadSign]
  · have hs : (((3 : ℕ) : ℝ) - 1) / 2 < (3 / 2 : ℂ).re := by norm_num
    exact gindikinRatio_restrictedRoot_factorization inertPlace7 (by decide) 3 (3 / 2 : ℂ) hs 2

/-! ### Sharpness counterexamples: boundary pole hyperplane and `q = 1` collapse -/

/-- General rank-`n` boundary pole obstruction along `s = ((n : ℂ) - 1) / 2` (`2s - (n - 1) = 0`):
whenever `1 ≤ n` and `ε_v^{m + n - 1} = 1`, the top (`k = n - 1`) reciprocal Euler factor in
`gindikinNumerator` vanishes while `gindikinDenominator` remains nonzero (`2 ≤ P.residueCard`). -/
theorem boundary_hyperplane_pole_obstruction (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (n : ℕ) (hn : 1 ≤ n) (m : ℤ)
    (hsign : (quadSign P : ℂ) ^ (m + (n : ℤ) - 1) = 1) :
    inverseEulerFactor P (2 * (((n : ℂ) - 1) / 2) - ((n : ℂ) - 1)) (m + (n : ℤ) - 1) = 0 ∧
      (∏ k ∈ Finset.range n,
          inverseEulerFactor P (2 * (((n : ℂ) - 1) / 2) - (k : ℂ)) (m + (k : ℤ))) = 0 ∧
      gindikinDenominator P n (((n : ℂ) - 1) / 2) m ≠ 0 := by
  have htop : inverseEulerFactor P (2 * (((n : ℂ) - 1) / 2) - ((n : ℂ) - 1))
      (m + (n : ℤ) - 1) = 0 := by
    rw [show 2 * (((n : ℂ) - 1) / 2) - ((n : ℂ) - 1) = 0 by ring,
      inverseEulerFactor, hsign, neg_zero, Complex.cpow_zero, one_mul, sub_self]
  refine ⟨htop, ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [Finset.prod_range_succ]
    have harg : 2 * ((((r + 1 : ℕ) : ℂ) - 1) / 2) - (r : ℂ) = 0 := by
      push_cast
      ring
    have hpar : m + (r : ℤ) = m + ((r + 1 : ℕ) : ℤ) - 1 := by
      push_cast
      ring
    rw [harg, hpar, inverseEulerFactor, hsign, neg_zero, Complex.cpow_zero, one_mul, sub_self,
      mul_zero]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hr : ((((n : ℂ) - 1) / 2)).re = ((n : ℝ) - 1) / 2 := by simp [Complex.div_ofNat_re]
    exact (gindikinDenominator_ne_zero_and_holomorphic P hq n _ (by linarith) m).1

/-- Simple-zero derivative at `z = 0`: when `2 ≤ P.residueCard` and `ε_v^r = 1`,
`inverseEulerFactor P z r` vanishes at `z = 0` with nonzero derivative `Real.log q_v`. -/
theorem hasDerivAt_inverseEulerFactor_simple_zero (P : UnramifiedQuadraticPlace)
    (hq : 2 ≤ P.residueCard) (r : ℤ) (hsign : (quadSign P : ℂ) ^ r = 1) :
    inverseEulerFactor P 0 r = 0 ∧
      HasDerivAt (fun z : ℂ => inverseEulerFactor P z r) (Real.log P.residueCard : ℂ) 0 ∧
      (Real.log P.residueCard : ℂ) ≠ 0 := by
  have h0 : inverseEulerFactor P 0 r = 0 := by
    rw [inverseEulerFactor, hsign, neg_zero, Complex.cpow_zero, one_mul, sub_self]
  have hq_pos : (0 : ℝ) < (P.residueCard : ℝ) := lt_trans zero_lt_one (one_lt_residueCard_real hq)
  have hd_pow : HasDerivAt (fun z : ℂ => (P.residueCard : ℂ) ^ (-z))
      ((P.residueCard : ℂ) ^ (-(0 : ℂ)) * Complex.log (P.residueCard : ℂ) * (-1)) 0 :=
    (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl (residueCard_cast_ne_zero hq))
  have hlog : Complex.log (P.residueCard : ℂ) = (Real.log P.residueCard : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hq_pos.le]
  have hd_inv : HasDerivAt (fun z : ℂ => inverseEulerFactor P z r)
      (Real.log P.residueCard : ℂ) 0 := by
    rw [show (fun z : ℂ => inverseEulerFactor P z r) =
        fun z : ℂ => (1 : ℂ) - (P.residueCard : ℂ) ^ (-z) from
      funext fun z => by simp only [inverseEulerFactor, hsign, one_mul]]
    convert (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub hd_pow using 1
    rw [neg_zero, Complex.cpow_zero, one_mul, hlog]
    ring
  exact ⟨h0, hd_inv,
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (one_lt_residueCard_real hq)))⟩

/-- Concrete ground boundary pole obstructions at rank `n = 2`, `s = 1 / 2`, `m = 1` for
both `splitPlace3` (`q = 3`) and `inertPlace5` (`q = 5`). -/
theorem boundary_obstruction_rank2_split_and_inert :
    (inverseEulerFactor splitPlace3 (2 * (1 / 2 : ℂ) - (1 : ℂ)) (1 + 1) = 0 ∧
      gindikinDenominator splitPlace3 2 (1 / 2 : ℂ) 1 ≠ 0) ∧
    (inverseEulerFactor inertPlace5 (2 * (1 / 2 : ℂ) - (1 : ℂ)) (1 + 1) = 0 ∧
      gindikinDenominator inertPlace5 2 (1 / 2 : ℂ) 1 ≠ 0) := by
  have hs_split := boundary_hyperplane_pole_obstruction splitPlace3 (by decide) 2 (by decide) 1
    (by simp [splitPlace3])
  have hs_inert := boundary_hyperplane_pole_obstruction inertPlace5 (by decide) 2 (by decide) 1
    (by norm_num [inertPlace5, quadSign])
  rw [show (((2 : ℕ) : ℂ) - 1) / 2 = (1 / 2 : ℂ) by norm_num,
    show ((2 : ℕ) : ℂ) - 1 = (1 : ℂ) by norm_num,
    show (1 : ℤ) + ((2 : ℕ) : ℤ) - 1 = 1 + 1 by norm_num] at hs_split hs_inert
  exact ⟨⟨hs_split.1, hs_split.2.2⟩, ⟨hs_inert.1, hs_inert.2.2⟩⟩

/-- Degenerate `q = 1` collapse (`degeneratePlace1`): when `residueCard = 1`,
`inverseEulerFactor degeneratePlace1 z 0 = 0` for all `z : ℂ`, proving `2 ≤ q` is sharp. -/
theorem degeneratePlace1_sharpness_collapse :
    1 ≤ degeneratePlace1.residueCard ∧
      ¬ (2 ≤ degeneratePlace1.residueCard) ∧
      (∀ z : ℂ, inverseEulerFactor degeneratePlace1 z 0 = 0) ∧
      (∏ k ∈ Finset.range 2,
          inverseEulerFactor degeneratePlace1 (2 * (2 : ℂ) - (k : ℂ)) (k : ℤ)) = 0 := by
  refine ⟨by decide, by decide, fun z => ?_, ?_⟩
  · simp [inverseEulerFactor, degeneratePlace1, quadSign]
  · rw [Finset.prod_range_succ, Finset.prod_range_succ]
    simp [inverseEulerFactor, degeneratePlace1, quadSign]

end NumberTheory.Automorphic.UnitaryGindikinRatio

end

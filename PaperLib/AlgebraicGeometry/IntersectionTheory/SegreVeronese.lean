module

public import PaperLib.AlgebraicGeometry.IntersectionTheory.ChernSegre

/-!
# Multivariate Segre–Veronese and Friedland–Ottaviani Generating-Series Calculus

This module establishes (under standard Lean axioms) formal power-series and multivariate
generating-series identities
comparing the Segre–Veronese rational generating series against the Friedland–Ottaviani
multivariate polynomial, corresponding:

1. **Univariate Segre–Veronese and Friedland–Ottaviani factor coefficients**
   (`\label{def:it-segre-veronese-factors}`):
   the univariate factor coefficients `segreFactorCoeff`, `segreVeroneseGenFactorCoeff`, and
   `friedlandOttavianiFactorCoeff`, the power-series identification
   `coeff_binomialSeries_mul_neg_two_eq_segreVeroneseGenFactorCoeff`, the single-factor identity
   `segreFactorCoeff_eq_friedlandOttavianiFactorCoeff` proved via `AluffiChernCalculus`, and the
   exact closed-form identity `segreVeroneseSingleFactor_closed_form`:
   $(\omega - 2) [(1 - \omega X)^{-1} (1 - X)^{d+1} (1 - 2 X)^{-1}]_d = (\omega - 1)^{d+1} - 1$.
2. **Multivariate Segre–Veronese = Friedland–Ottaviani theorem**
   (`\label{thm:it-segre-veronese-friedland-ottaviani}`):
   the recursive multinomial list convolutions `segreVeroneseListCoeff` and
   `friedlandOttavianiListCoeff`, the genuine `MvPowerSeries (Fin p) ℤ` generating series
   `segreVeroneseSeries` and `MvPolynomial (Fin p) ℤ` polynomial `friedlandOttavianiPoly`, their
   top multidegree extractions `segreVeroneseMvCoeff` and `friedlandOttavianiMvCoeff`, the
   exact bridge theorems `segreVeroneseMvCoeff_eq_listCoeff` and
   `friedlandOttavianiMvCoeff_eq_listCoeff`, and the main equality
   `segreVeroneseMvCoeff_eq_friedlandOttavianiMvCoeff`.
3. **Under standard Lean axioms, concrete evaluation witnesses**:
   `segreVeroneseMvCoeff_witnesses`.

## Main declarations

* `AlgebraicGeometry.segreFactorCoeff`, `AlgebraicGeometry.segreVeroneseGenFactorCoeff`,
  `AlgebraicGeometry.friedlandOttavianiFactorCoeff`
* `AlgebraicGeometry.coeff_binomialSeries_mul_neg_two_eq_segreVeroneseGenFactorCoeff`,
  `AlgebraicGeometry.segreFactorCoeff_eq_friedlandOttavianiFactorCoeff`,
  `AlgebraicGeometry.segreVeroneseSingleFactor_closed_form`
* `AlgebraicGeometry.segreVeroneseListCoeff`, `AlgebraicGeometry.friedlandOttavianiListCoeff`,
  `AlgebraicGeometry.segreVeroneseListCoeff_eq_friedlandOttavianiListCoeff`
* `AlgebraicGeometry.segreVeroneseSeries`, `AlgebraicGeometry.friedlandOttavianiPoly`,
  `AlgebraicGeometry.segreVeroneseMvCoeff`, `AlgebraicGeometry.friedlandOttavianiMvCoeff`,
  `AlgebraicGeometry.coeff_invOfUnit_one_sub_linear`,
  `AlgebraicGeometry.coeff_prod_univariate_segreFactor`
* `AlgebraicGeometry.segreVeroneseMvCoeff_eq_listCoeff`,
  `AlgebraicGeometry.friedlandOttavianiMvCoeff_eq_listCoeff`,
  `AlgebraicGeometry.segreVeroneseMvCoeff_eq_friedlandOttavianiMvCoeff`
* `AlgebraicGeometry.segreVeroneseMvCoeff_witnesses`
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### 1. Univariate Segre–Veronese and Friedland–Ottaviani Factor Coefficients -/

section UnivariateSegreVeronese

/-- Univariate Segre–Veronese factor coefficient: the $r$-th coefficient of
$(1 - X)^m (1 - 2 X)^{-1}$, given explicitly by
$\sum_{k = 0}^r (-1)^k \binom{m}{k} 2^{r - k}$. -/
def segreFactorCoeff (m r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (Nat.choose m k : ℤ) * (2 : ℤ) ^ (r - k)

/-- Definitional unfolding of `segreFactorCoeff`. -/
lemma segreFactorCoeff_def (m r : ℕ) :
    segreFactorCoeff m r =
      ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (Nat.choose m k : ℤ) * (2 : ℤ) ^ (r - k) := rfl

/-- Degree-$0$ coefficient of $(1 - X)^m (1 - 2 X)^{-1}$ is $1$. -/
@[simp, grind =] lemma segreFactorCoeff_zero (m : ℕ) : segreFactorCoeff m 0 = 1 := by
  simp [segreFactorCoeff_def]

/-- Generalized univariate Segre–Veronese factor coefficient: the $r$-th coefficient of
$(1 - X)^m (1 - 2 \omega X)^{-1}$, given by
$\sum_{k = 0}^r (-1)^k \binom{m}{k} (2 \omega)^{r - k}$. -/
def segreVeroneseGenFactorCoeff (m : ℕ) (ω : ℤ) (r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (Nat.choose m k : ℤ) * (2 * ω) ^ (r - k)

/-- Definitional unfolding of `segreVeroneseGenFactorCoeff`. -/
lemma segreVeroneseGenFactorCoeff_def (m : ℕ) (ω : ℤ) (r : ℕ) :
    segreVeroneseGenFactorCoeff m ω r =
      ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (Nat.choose m k : ℤ) * (2 * ω) ^ (r - k) := rfl

/-- At weight $\omega = 1$, `segreVeroneseGenFactorCoeff` specializes to `segreFactorCoeff`. -/
@[simp, grind =] lemma segreVeroneseGenFactorCoeff_one (m r : ℕ) :
    segreVeroneseGenFactorCoeff m 1 r = segreFactorCoeff m r := by
  simp [segreVeroneseGenFactorCoeff_def, segreFactorCoeff_def]

/-- Formal power-series identification of `segreVeroneseGenFactorCoeff`:
$[(1 - X)^m (1 - 2 \omega X)^{-1}]_r = \mathrm{segreVeroneseGenFactorCoeff}(m, \omega, r)$. -/
theorem coeff_binomialSeries_mul_neg_two_eq_segreVeroneseGenFactorCoeff (m : ℕ) (ω : ℤ) (r : ℕ) :
    (binomialSeries (-1 : ℤ) m * binomialSeries (-2 * ω) (-1)).coeff r =
      segreVeroneseGenFactorCoeff m ω r := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    segreVeroneseGenFactorCoeff_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_binomialSeries, binomialSeries_neg_one, PowerSeries.coeff_mk, Ring.choose_natCast,
    zsmul_eq_mul, Int.cast_id, show -(-2 * ω) = 2 * ω by ring]
  ring

/-- Friedland–Ottaviani alternating binomial factor coefficient
$\sum_{j = 0}^r (-1)^j \binom{m - 1 - r + j}{j}$ (valid for $r < m$). -/
def friedlandOttavianiFactorCoeff (m r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (Nat.choose (m - 1 - r + j) j : ℤ)

/-- Definitional unfolding of `friedlandOttavianiFactorCoeff`. -/
lemma friedlandOttavianiFactorCoeff_def (m r : ℕ) :
    friedlandOttavianiFactorCoeff m r =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (Nat.choose (m - 1 - r + j) j : ℤ) := rfl

/-- At $r = 0$, `friedlandOttavianiFactorCoeff m 0 = 1`. -/
@[simp, grind =] lemma friedlandOttavianiFactorCoeff_zero (m : ℕ) :
    friedlandOttavianiFactorCoeff m 0 = 1 := by
  simp [friedlandOttavianiFactorCoeff_def]

/-- Exact single-factor combinatorial identity for every $r < m$:
\[
  \sum_{k = 0}^r (-1)^k \binom{m}{k} 2^{r - k}
  = \sum_{j = 0}^r (-1)^j \binom{m - 1 - r + j}{j}.
\] -/
theorem segreFactorCoeff_eq_friedlandOttavianiFactorCoeff {m r : ℕ} (hr : r < m) :
    segreFactorCoeff m r = friedlandOttavianiFactorCoeff m r := by
  set a : ℕ := m - 1 - r
  have hm : (m : ℤ) = ((r : ℤ) - 1) + ((a : ℤ) + 2) := by omega
  have hL := coeff_binomialSeries_mul_neg_two_eq_segreVeroneseGenFactorCoeff m 1 r
  simp only [mul_one, segreVeroneseGenFactorCoeff_one] at hL
  rw [← hL, hm, ← binomialSeries_mul, mul_assoc,
    coeff_binomialSeries_sub_one_mul_eq_aluffiTensorLine_neg]
  rw [neg_neg, aluffiTensorLine_mul, PaperLib.AlgebraicGeometry.aluffiTensorLine_binomialSeries,
    PaperLib.AlgebraicGeometry.aluffiTensorLine_binomialSeries]
  have hz1 : (-1 : ℤ) + 1 = 0 := by ring
  have hz2 : (-2 : ℤ) + 1 = -1 := by ring
  rw [hz1, hz2, binomialSeries_zero_left, one_mul, show -(-1 : ℤ) = (1 : ℤ) by omega]
  have hmul :
      binomialSeries (1 : ℤ) (-((a : ℤ) + 2)) *
          (binomialSeries (-1 : ℤ) (-1) * binomialSeries 1 1) =
        binomialSeries (1 : ℤ) (-((a : ℤ) + 1)) * binomialSeries (-1 : ℤ) (-1) := by
    calc
      binomialSeries (1 : ℤ) (-((a : ℤ) + 2)) *
          (binomialSeries (-1 : ℤ) (-1) * binomialSeries 1 1)
        = (binomialSeries (1 : ℤ) (-((a : ℤ) + 2)) * binomialSeries 1 1) *
            binomialSeries (-1 : ℤ) (-1) := by ring
      _ = binomialSeries (1 : ℤ) (-((a : ℤ) + 1)) * binomialSeries (-1 : ℤ) (-1) := by
          rw [binomialSeries_mul, show -((a : ℤ) + 2) + 1 = -((a : ℤ) + 1) by omega]
  rw [hmul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    friedlandOttavianiFactorCoeff_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [coeff_binomialSeries, binomialSeries_neg_one, PowerSeries.coeff_mk, neg_neg, one_pow,
    one_pow, zsmul_eq_mul, Int.cast_id, mul_one, mul_one, Ring.choose_neg]
  have hidx : (a : ℤ) + 1 + (j : ℤ) - 1 = ((a + j : ℕ) : ℤ) := by push_cast; ring
  rw [hidx, Ring.choose_natCast, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
    Int.cast_id]

/-- Exact single-factor closed-form identity ($p = 1$): for every $d \in \mathbb{N}$ and
$\omega \in \mathbb{Z}$,
\[
  (\omega - 2) \bigl[(1 - \omega X)^{-1} (1 - X)^{d + 1} (1 - 2 X)^{-1}\bigr]_d
  = (\omega - 1)^{d + 1} - 1.
\] -/
theorem segreVeroneseSingleFactor_closed_form (d : ℕ) (ω : ℤ) :
    (ω - 2) * (binomialSeries (-ω) (-1) * binomialSeries (-1 : ℤ) (d + 1) *
        binomialSeries (-2 : ℤ) (-1)).coeff d =
      (ω - 1) ^ (d + 1) - 1 := by
  have hpf :
      PowerSeries.C (ω - 2) * (binomialSeries (-ω) (-1) * binomialSeries (-2 : ℤ) (-1)) =
        PowerSeries.C ω * binomialSeries (-ω) (-1) -
          PowerSeries.C (2 : ℤ) * binomialSeries (-2 : ℤ) (-1) := by
    have hmul :
        (PowerSeries.C ω * binomialSeries (-ω) (-1) -
            PowerSeries.C (2 : ℤ) * binomialSeries (-2 : ℤ) (-1)) *
          (binomialSeries (-ω) 1 * binomialSeries (-2 : ℤ) 1) =
        PowerSeries.C (ω - 2) := by
      have hω := binomialSeries_mul_neg (-ω) (-1)
      have h2 := binomialSeries_mul_neg (-2 : ℤ) (-1)
      rw [neg_neg] at hω h2
      calc
        (PowerSeries.C ω * binomialSeries (-ω) (-1) -
            PowerSeries.C (2 : ℤ) * binomialSeries (-2 : ℤ) (-1)) *
          (binomialSeries (-ω) 1 * binomialSeries (-2 : ℤ) 1)
          = PowerSeries.C ω * (binomialSeries (-ω) (-1) * binomialSeries (-ω) 1) *
              binomialSeries (-2 : ℤ) 1 -
            PowerSeries.C 2 * (binomialSeries (-2 : ℤ) (-1) * binomialSeries (-2 : ℤ) 1) *
              binomialSeries (-ω) 1 := by ring
        _ = PowerSeries.C ω * binomialSeries (-2 : ℤ) 1 -
              PowerSeries.C 2 * binomialSeries (-ω) 1 := by rw [hω, h2, mul_one, mul_one]
        _ = PowerSeries.C (ω - 2) := by
              rw [binomialSeries_one, binomialSeries_one, map_sub, map_neg, map_neg]; ring
    have hω := binomialSeries_mul_neg (-ω) 1
    have h2 := binomialSeries_mul_neg (-2 : ℤ) 1
    calc
      PowerSeries.C (ω - 2) * (binomialSeries (-ω) (-1) * binomialSeries (-2 : ℤ) (-1))
        = (PowerSeries.C ω * binomialSeries (-ω) (-1) -
            PowerSeries.C 2 * binomialSeries (-2 : ℤ) (-1)) *
            ((binomialSeries (-ω) 1 * binomialSeries (-ω) (-1)) *
              (binomialSeries (-2 : ℤ) 1 * binomialSeries (-2 : ℤ) (-1))) := by
            rw [← hmul]; ring
      _ = PowerSeries.C ω * binomialSeries (-ω) (-1) -
            PowerSeries.C 2 * binomialSeries (-2 : ℤ) (-1) := by rw [hω, h2, mul_one, mul_one]
  have hseries :
      PowerSeries.C (ω - 2) * (binomialSeries (-ω) (-1) * binomialSeries (-1 : ℤ) (d + 1) *
          binomialSeries (-2 : ℤ) (-1)) =
        PowerSeries.C ω * (binomialSeries (-ω) (-1) * binomialSeries (-1 : ℤ) (d + 1)) -
          PowerSeries.C 2 * (binomialSeries (-2 : ℤ) (-1) * binomialSeries (-1 : ℤ) (d + 1)) := by
    calc
      PowerSeries.C (ω - 2) * (binomialSeries (-ω) (-1) * binomialSeries (-1 : ℤ) (d + 1) *
          binomialSeries (-2 : ℤ) (-1))
        = (PowerSeries.C (ω - 2) * (binomialSeries (-ω) (-1) * binomialSeries (-2 : ℤ) (-1))) *
            binomialSeries (-1 : ℤ) (d + 1) := by ring
      _ = (PowerSeries.C ω * binomialSeries (-ω) (-1) -
            PowerSeries.C 2 * binomialSeries (-2 : ℤ) (-1)) *
            binomialSeries (-1 : ℤ) (d + 1) := by rw [hpf]
      _ = PowerSeries.C ω * (binomialSeries (-ω) (-1) * binomialSeries (-1 : ℤ) (d + 1)) -
            PowerSeries.C 2 * (binomialSeries (-2 : ℤ) (-1) * binomialSeries (-1 : ℤ) (d + 1)) := by
            ring
  have hsingle : ∀ a : ℤ,
      a * (binomialSeries (-a) (-1) * binomialSeries (-1 : ℤ) (d + 1)).coeff d =
        (a - 1) ^ (d + 1) - (-1 : ℤ) ^ (d + 1) := fun a ↦ by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    have hbin := add_pow a (-1 : ℤ) (d + 1)
    rw [Finset.sum_range_succ'] at hbin
    simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.cast_one, Nat.sub_zero,
      mul_one] at hbin
    have hsub : (a - 1) ^ (d + 1) - (-1 : ℤ) ^ (d + 1) =
        ∑ k ∈ Finset.range (d + 1), a ^ (k + 1) * (-1 : ℤ) ^ (d - k) *
          (Nat.choose (d + 1) (k + 1) : ℤ) := by
      rw [show a + (-1 : ℤ) = a - 1 by ring] at hbin
      rw [← eq_sub_of_add_eq hbin.symm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [hsub]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only
    have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [binomialSeries_neg_one, PowerSeries.coeff_mk, neg_neg, coeff_binomialSeries,
      show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast,
      zsmul_eq_mul, Int.cast_id]
    have hch : Nat.choose (d + 1) (d - k) = Nat.choose (d + 1) (k + 1) := by
      rw [show d - k = d + 1 - (k + 1) by omega, Nat.choose_symm (by omega)]
    rw [hch, pow_succ']
    ring
  have hc := congr_arg (PowerSeries.coeff d) hseries
  rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    hsingle ω, hsingle 2] at hc
  have h21 : (2 - 1 : ℤ) ^ (d + 1) = 1 := by norm_num
  rw [hc, h21]
  ring

end UnivariateSegreVeronese

/-! ### 2. Multivariate Segre–Veronese = Friedland–Ottaviani Theorem -/

section MultivariateSegreVeronese

/-- Multinomial-weighted convolution of a list of `(d_i, ω_i)` factors against the univariate
Segre–Veronese factor coefficients `segreFactorCoeff (d_i + 1) (d_i - k_i)`. -/
def segreVeroneseListCoeff : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 1
  | (d, ω) :: rest, s =>
    ∑ k ∈ Finset.range (d + 1),
      (Nat.choose (s + k) k : ℤ) * ω ^ k *
        segreFactorCoeff (d + 1) (d - k) * segreVeroneseListCoeff rest (s + k)

/-- Definitional unfolding of `segreVeroneseListCoeff` on the empty list. -/
@[simp, grind =] lemma segreVeroneseListCoeff_nil (s : ℕ) :
    segreVeroneseListCoeff [] s = 1 := rfl

/-- Definitional unfolding of `segreVeroneseListCoeff` on a nonempty list. -/
@[simp, grind =] lemma segreVeroneseListCoeff_cons (d : ℕ) (ω : ℤ) (rest : List (ℕ × ℤ)) (s : ℕ) :
    segreVeroneseListCoeff ((d, ω) :: rest) s =
      ∑ k ∈ Finset.range (d + 1),
        (Nat.choose (s + k) k : ℤ) * ω ^ k *
          segreFactorCoeff (d + 1) (d - k) * segreVeroneseListCoeff rest (s + k) := rfl

/-- Multinomial-weighted convolution of a list of `(d_i, ω_i)` factors against the
Friedland–Ottaviani alternating binomial factor coefficients
`friedlandOttavianiFactorCoeff (d_i + 1) (d_i - k_i)`. -/
def friedlandOttavianiListCoeff : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 1
  | (d, ω) :: rest, s =>
    ∑ k ∈ Finset.range (d + 1),
      (Nat.choose (s + k) k : ℤ) * ω ^ k *
        friedlandOttavianiFactorCoeff (d + 1) (d - k) * friedlandOttavianiListCoeff rest (s + k)

/-- Definitional unfolding of `friedlandOttavianiListCoeff` on the empty list. -/
@[simp, grind =] lemma friedlandOttavianiListCoeff_nil (s : ℕ) :
    friedlandOttavianiListCoeff [] s = 1 := rfl

/-- Definitional unfolding of `friedlandOttavianiListCoeff` on a nonempty list. -/
@[simp, grind =] lemma friedlandOttavianiListCoeff_cons (d : ℕ) (ω : ℤ) (rest : List (ℕ × ℤ))
    (s : ℕ) :
    friedlandOttavianiListCoeff ((d, ω) :: rest) s =
      ∑ k ∈ Finset.range (d + 1),
        (Nat.choose (s + k) k : ℤ) * ω ^ k *
          friedlandOttavianiFactorCoeff (d + 1) (d - k) *
          friedlandOttavianiListCoeff rest (s + k) := rfl

/-- Exact multi-factor list equality between the Segre–Veronese and Friedland–Ottaviani
generating-series coefficients for every list of `(d_i, ω_i)` factors and every initial
multinomial offset `s`. -/
theorem segreVeroneseListCoeff_eq_friedlandOttavianiListCoeff :
    ∀ (factors : List (ℕ × ℤ)) (s : ℕ),
      segreVeroneseListCoeff factors s = friedlandOttavianiListCoeff factors s
  | [], _ => rfl
  | (d, ω) :: rest, s => by
    simp only [segreVeroneseListCoeff_cons, friedlandOttavianiListCoeff_cons]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [segreFactorCoeff_eq_friedlandOttavianiFactorCoeff (by omega),
      segreVeroneseListCoeff_eq_friedlandOttavianiListCoeff rest (s + k)]

/-- The multivariate Segre–Veronese formal power series in $\mathbb{Z}\llbracket h_0, \dots,
h_{p-1} \rrbracket$:
\[
  F_{\mathrm{SV}}(h)
  = \Bigl(1 - \sum_{i = 0}^{p - 1} \omega_i h_i\Bigr)^{-1}
    \prod_{i = 0}^{p - 1} \frac{(1 - h_i)^{d_i + 1}}{1 - 2 h_i}.
\] -/
noncomputable def segreVeroneseSeries {p : ℕ} (d : Fin p → ℕ) (ω : Fin p → ℤ) :
    MvPowerSeries (Fin p) ℤ :=
  MvPowerSeries.invOfUnit (1 - ∑ i : Fin p, MvPowerSeries.C (ω i) * MvPowerSeries.X i) 1 *
    ∏ i : Fin p,
      ((1 - MvPowerSeries.X i) ^ (d i + 1) *
        MvPowerSeries.invOfUnit (1 - MvPowerSeries.C (2 : ℤ) * MvPowerSeries.X i) 1)

/-- Definitional unfolding of `segreVeroneseSeries`. -/
lemma segreVeroneseSeries_def {p : ℕ} (d : Fin p → ℕ) (ω : Fin p → ℤ) :
    segreVeroneseSeries d ω =
      MvPowerSeries.invOfUnit (1 - ∑ i : Fin p, MvPowerSeries.C (ω i) * MvPowerSeries.X i) 1 *
        ∏ i : Fin p,
          ((1 - MvPowerSeries.X i) ^ (d i + 1) *
            MvPowerSeries.invOfUnit (1 - MvPowerSeries.C (2 : ℤ) * MvPowerSeries.X i) 1) := rfl

/-- The Friedland–Ottaviani multivariate polynomial in $\mathbb{Z}[z_0, \dots, z_{p-1}]$:
\[
  P_{\mathrm{FO}}(z)
  = \prod_{i = 0}^{p - 1} \frac{\hat{z}_i^{d_i + 1} - z_i^{d_i + 1}}{\hat{z}_i - z_i}
  = \prod_{i = 0}^{p - 1} \sum_{j = 0}^{d_i} \hat{z}_i^{d_i - j} z_i^j,
  \qquad \hat{z}_i := \Bigl(\sum_{r = 0}^{p - 1} \omega_r z_r\Bigr) - z_i.
\] -/
noncomputable def friedlandOttavianiPoly {p : ℕ} (d : Fin p → ℕ) (ω : Fin p → ℤ) :
    MvPolynomial (Fin p) ℤ :=
  let S : MvPolynomial (Fin p) ℤ := ∑ r : Fin p, MvPolynomial.C (ω r) * MvPolynomial.X r
  ∏ i : Fin p, ∑ j ∈ Finset.range (d i + 1), (S - MvPolynomial.X i) ^ (d i - j) *
    MvPolynomial.X i ^ j

/-- Definitional unfolding of `friedlandOttavianiPoly`. -/
lemma friedlandOttavianiPoly_def {p : ℕ} (d : Fin p → ℕ) (ω : Fin p → ℤ) :
    friedlandOttavianiPoly d ω =
      ∏ i : Fin p, ∑ j ∈ Finset.range (d i + 1),
        ((∑ r : Fin p, MvPolynomial.C (ω r) * MvPolynomial.X r) - MvPolynomial.X i) ^ (d i - j) *
          MvPolynomial.X i ^ j := rfl

/-- The top multidegree $h_0^{d_0} \cdots h_{p-1}^{d_{p-1}}$ coefficient extracted from
`segreVeroneseSeries d ω`. -/
noncomputable def segreVeroneseMvCoeff {p : ℕ} (d : Fin p → ℕ) (ω : Fin p → ℤ) : ℤ :=
  MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm d) (segreVeroneseSeries d ω)

/-- Definitional unfolding of `segreVeroneseMvCoeff`. -/
lemma segreVeroneseMvCoeff_def {p : ℕ} (d : Fin p → ℕ) (ω : Fin p → ℤ) :
    segreVeroneseMvCoeff d ω =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm d) (segreVeroneseSeries d ω) := rfl

/-- The top multidegree $z_0^{d_0} \cdots z_{p-1}^{d_{p-1}}$ coefficient extracted from
`friedlandOttavianiPoly d ω`. -/
noncomputable def friedlandOttavianiMvCoeff {p : ℕ} (d : Fin p → ℕ) (ω : Fin p → ℤ) : ℤ :=
  (friedlandOttavianiPoly d ω).coeff (Finsupp.equivFunOnFinite.symm d)

/-- Definitional unfolding of `friedlandOttavianiMvCoeff`. -/
lemma friedlandOttavianiMvCoeff_def {p : ℕ} (d : Fin p → ℕ) (ω : Fin p → ℤ) :
    friedlandOttavianiMvCoeff d ω =
      (friedlandOttavianiPoly d ω).coeff (Finsupp.equivFunOnFinite.symm d) := rfl

/-- Helper: multinomial-weighted convolution over `Fin p` expressed directly via
`Nat.multinomial Finset.univ k`. -/
private lemma segreVeroneseListCoeff_eq_sum_pi :
    ∀ (p : ℕ) (d : Fin p → ℕ) (ω : Fin p → ℤ) (s : ℕ),
      segreVeroneseListCoeff (List.ofFn fun i ↦ (d i, ω i)) s =
        ∑ k : ∀ i : Fin p, Fin (d i + 1),
          (Nat.choose (s + ∑ i : Fin p, (k i : ℕ)) s : ℤ) *
            (Nat.multinomial Finset.univ (fun i ↦ (k i : ℕ)) : ℤ) *
            (∏ i : Fin p, ω i ^ (k i : ℕ) * segreFactorCoeff (d i + 1) (d i - (k i : ℕ)))
  | 0, d, ω, s => by simp [Nat.multinomial_empty]
  | p + 1, d, ω, s => by
    rw [List.ofFn_succ, segreVeroneseListCoeff_cons]
    let e : (Fin (d 0 + 1) × (∀ i : Fin p, Fin (d i.succ + 1))) ≃
        (∀ i : Fin (p + 1), Fin (d i + 1)) :=
      { toFun := fun ⟨k₀, k'⟩ i ↦ Fin.cases k₀ k' i
        invFun := fun k ↦ (k 0, fun i ↦ k i.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun k ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    rw [segreVeroneseListCoeff_eq_sum_pi p (fun i ↦ d i.succ) (fun i ↦ ω i.succ) (s + k₀),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    set T : ℕ := ∑ i : Fin p, (k' i : ℕ)
    have hsum : (∑ i : Fin (p + 1), (e (k₀, k') i : ℕ)) = (k₀ : ℕ) + T := by
      rw [Fin.sum_univ_succ]; rfl
    have hprod : (∏ i : Fin (p + 1),
        ω i ^ (e (k₀, k') i : ℕ) * segreFactorCoeff (d i + 1) (d i - (e (k₀, k') i : ℕ))) =
        ω 0 ^ (k₀ : ℕ) * segreFactorCoeff (d 0 + 1) (d 0 - (k₀ : ℕ)) *
          ∏ i : Fin p,
            ω i.succ ^ (k' i : ℕ) * segreFactorCoeff (d i.succ + 1) (d i.succ - (k' i : ℕ)) := by
      rw [Fin.prod_univ_succ]; rfl
    have hmult :
        Nat.multinomial Finset.univ (fun i : Fin (p + 1) ↦ (e (k₀, k') i : ℕ)) =
          Nat.choose ((k₀ : ℕ) + T) (k₀ : ℕ) *
            Nat.multinomial Finset.univ (fun i : Fin p ↦ (k' i : ℕ)) := by
      have hpos : 0 < Nat.factorial (k₀ : ℕ) * ∏ i : Fin p, Nat.factorial (k' i : ℕ) :=
        Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
      refine Nat.eq_of_mul_eq_mul_left hpos ?_
      have hfac :
          Nat.factorial (k₀ : ℕ) * (∏ i : Fin p, Nat.factorial (k' i : ℕ)) =
            ∏ i : Fin (p + 1), Nat.factorial (e (k₀, k') i : ℕ) := by
        rw [Fin.prod_univ_succ]; rfl
      rw [hfac, Nat.multinomial_spec, hsum, ← hfac]
      have hspec := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin p)))
        (f := fun i ↦ (k' i : ℕ))
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (k₀ : ℕ) T)
      rw [Nat.add_sub_cancel_left] at hch
      calc
        Nat.factorial ((k₀ : ℕ) + T)
          = Nat.choose ((k₀ : ℕ) + T) (k₀ : ℕ) * Nat.factorial (k₀ : ℕ) *
              Nat.factorial T := hch.symm
        _ = Nat.choose ((k₀ : ℕ) + T) (k₀ : ℕ) * Nat.factorial (k₀ : ℕ) *
              ((∏ i : Fin p, Nat.factorial (k' i : ℕ)) *
                Nat.multinomial Finset.univ (fun i : Fin p ↦ (k' i : ℕ))) := by rw [← hspec]
        _ = Nat.factorial (k₀ : ℕ) * (∏ i : Fin p, Nat.factorial (k' i : ℕ)) *
              (Nat.choose ((k₀ : ℕ) + T) (k₀ : ℕ) *
                Nat.multinomial Finset.univ (fun i : Fin p ↦ (k' i : ℕ))) := by ring
    have hch_nat :
        Nat.choose (s + k₀) k₀ * Nat.choose (s + k₀ + T) (s + k₀) =
          Nat.choose (s + ((k₀ : ℕ) + T)) s * Nat.choose ((k₀ : ℕ) + T) k₀ := by
      have h1 := Nat.choose_mul (n := s + k₀ + T) (k := s + k₀) (s := s) (by omega)
      rw [Nat.choose_symm_add (a := s) (b := k₀), show s + k₀ + T - s = k₀ + T by omega,
        show s + k₀ - s = k₀ by omega] at h1
      rw [← add_assoc, mul_comm]
      exact h1
    have hch_int :
        (Nat.choose (s + k₀) k₀ : ℤ) * (Nat.choose (s + k₀ + T) (s + k₀) : ℤ) =
          (Nat.choose (s + ((k₀ : ℕ) + T)) s : ℤ) * (Nat.choose ((k₀ : ℕ) + T) k₀ : ℤ) := by
      exact_mod_cast hch_nat
    rw [hsum, hprod, hmult, Nat.cast_mul]
    calc
      (Nat.choose (s + k₀) k₀ : ℤ) * ω 0 ^ (k₀ : ℕ) *
          segreFactorCoeff (d 0 + 1) (d 0 - (k₀ : ℕ)) *
          ((Nat.choose (s + k₀ + T) (s + k₀) : ℤ) *
            (Nat.multinomial Finset.univ (fun i ↦ (k' i : ℕ)) : ℤ) *
            ∏ i : Fin p,
              ω i.succ ^ (k' i : ℕ) * segreFactorCoeff (d i.succ + 1) (d i.succ - (k' i : ℕ)))
        = ((Nat.choose (s + k₀) k₀ : ℤ) * (Nat.choose (s + k₀ + T) (s + k₀) : ℤ)) *
            (Nat.multinomial Finset.univ (fun i ↦ (k' i : ℕ)) : ℤ) *
            (ω 0 ^ (k₀ : ℕ) * segreFactorCoeff (d 0 + 1) (d 0 - (k₀ : ℕ)) *
              ∏ i : Fin p,
                ω i.succ ^ (k' i : ℕ) *
                  segreFactorCoeff (d i.succ + 1) (d i.succ - (k' i : ℕ))) := by ring
      _ = _ := by rw [hch_int]; ring

private lemma invOfUnit_one_eq_of_mul {p : ℕ} {A G : MvPowerSeries (Fin p) ℤ}
    (hL : MvPowerSeries.constantCoeff A = ((1 : ℤˣ) : ℤ)) (hmul : A * G = 1) :
    MvPowerSeries.invOfUnit A 1 = G := by
  calc
    MvPowerSeries.invOfUnit A 1 = MvPowerSeries.invOfUnit A 1 * (A * G) := by rw [hmul, mul_one]
    _ = (MvPowerSeries.invOfUnit A 1 * A) * G := by ring
    _ = G := by rw [MvPowerSeries.invOfUnit_mul A 1 hL, one_mul]

/-- Multinomial expansion of `(1 - ∑ i, ω_i X_i)⁻¹` in `MvPowerSeries (Fin p) ℤ`: the
exponent-`e` coefficient equals `(∑_i e_i)! / (∏_i e_i!) · ∏_i ω_i^{e_i}`. -/
theorem coeff_invOfUnit_one_sub_linear {p : ℕ} (ω : Fin p → ℤ) (e : Fin p →₀ ℕ) :
    MvPowerSeries.coeff e
      (MvPowerSeries.invOfUnit (1 - ∑ i : Fin p, MvPowerSeries.C (ω i) * MvPowerSeries.X i) 1) =
      (Nat.multinomial Finset.univ (fun i ↦ e i) : ℤ) * ∏ i : Fin p, ω i ^ e i := by
  let G : MvPowerSeries (Fin p) ℤ :=
    fun n ↦ (Nat.multinomial Finset.univ (fun i ↦ n i) : ℤ) * ∏ i : Fin p, ω i ^ n i
  have hinv : MvPowerSeries.invOfUnit
      (1 - ∑ i : Fin p, MvPowerSeries.C (ω i) * MvPowerSeries.X i) 1 = G := by
    refine invOfUnit_one_eq_of_mul (by simp) ?_
    ext n
    rw [sub_mul, one_mul, map_sub, Finset.sum_mul, map_sum]
    have hX : ∀ i : Fin p,
        MvPowerSeries.coeff n (MvPowerSeries.C (ω i) * MvPowerSeries.X i * G) =
          if 1 ≤ n i then ω i * G (n - Finsupp.single i 1) else 0 := fun i ↦ by
      rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.X_def,
        MvPowerSeries.coeff_monomial_mul]
      by_cases hi : 1 ≤ n i
      · have hle : Finsupp.single i 1 ≤ n := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using hi
          · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
        rw [ite_eq_left hle, ite_eq_left hi, one_mul]; rfl
      · rw [ite_eq_right (fun hle ↦ hi (by simpa using hle i)), ite_eq_right hi, mul_zero]
    simp_rw [hX]
    by_cases hn : n = 0
    · subst hn
      have h0 : Nat.multinomial (Finset.univ : Finset (Fin p)) (fun _ ↦ 0) = 1 := by
        have hspec := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin p))) (f := fun _ ↦ 0)
        simpa using hspec
      change G 0 - ∑ i : Fin p, (if 1 ≤ (0 : Fin p →₀ ℕ) i then _ else 0) = 1
      simp [G, h0]
    · rw [MvPowerSeries.coeff_one, ite_eq_right hn, sub_eq_zero]
      have hterm : ∀ i : Fin p,
          (if 1 ≤ n i then ω i * G (n - Finsupp.single i 1) else 0) =
            (if 1 ≤ n i then (Nat.multinomial Finset.univ
                (fun j : Fin p ↦ ((n - Finsupp.single i 1 : Fin p →₀ ℕ) j)) : ℤ) else 0) *
              ∏ j : Fin p, ω j ^ n j := fun i ↦ by
        by_cases hi : 1 ≤ n i
        · rw [ite_eq_left hi, ite_eq_left hi]
          dsimp only [G]
          have hprod : ω i * ∏ j : Fin p, ω j ^ ((n - Finsupp.single i 1 : Fin p →₀ ℕ) j) =
              ∏ j : Fin p, ω j ^ n j := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ (fun j ↦ ω j ^ n j) (Finset.mem_univ i),
              ← mul_assoc]
            congr 1
            · rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← pow_succ',
                Nat.sub_add_cancel hi]
            · refine Finset.prod_congr rfl fun j hj ↦ ?_
              rw [Finsupp.tsub_apply,
                Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, Nat.sub_zero]
          rw [mul_left_comm, hprod]
        · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
      simp_rw [hterm, ← Finset.sum_mul]
      rw [MvPowerSeries.coeff_apply]
      dsimp only [G]
      congr 1
      have hsum_pos : 0 < ∑ i : Fin p, n i := by
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin p, n i ≠ 0 := by
          by_contra hall; push Not at hall; exact hn (Finsupp.ext hall)
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi₀)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
      have hpascal_nat :
          Nat.multinomial Finset.univ (fun i ↦ n i) =
            ∑ i : Fin p,
              if 1 ≤ n i then
                Nat.multinomial Finset.univ
                  (fun j : Fin p ↦ ((n - Finsupp.single i 1 : Fin p →₀ ℕ) j))
              else 0 := by
        have hpos_prod : 0 < ∏ j : Fin p, Nat.factorial (n j) :=
          Finset.prod_pos fun j _ ↦ Nat.factorial_pos (n j)
        refine Nat.eq_of_mul_eq_mul_right hpos_prod ?_
        rw [mul_comm (Nat.multinomial _ _), Nat.multinomial_spec, Finset.sum_mul]
        have hstep : ∀ i : Fin p,
            (if 1 ≤ n i then
              Nat.multinomial Finset.univ
                (fun j : Fin p ↦ ((n - Finsupp.single i 1 : Fin p →₀ ℕ) j))
              else 0) * ∏ j : Fin p, Nat.factorial (n j) =
              n i * Nat.factorial ((∑ j : Fin p, n j) - 1) := fun i ↦ by
          by_cases hi : 1 ≤ n i
          · rw [ite_eq_left hi]
            have hfac_prod :
                ∏ j : Fin p, Nat.factorial (n j) =
                  n i * ∏ j : Fin p, Nat.factorial ((n - Finsupp.single i 1 : Fin p →₀ ℕ) j) := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase Finset.univ
                  (fun j ↦ Nat.factorial ((n - Finsupp.single i 1 : Fin p →₀ ℕ) j))
                  (Finset.mem_univ i), ← mul_assoc]
              congr 1
              · rw [Finsupp.tsub_apply, Finsupp.single_eq_same,
                  ← Nat.mul_factorial_pred (by omega)]
              · refine Finset.prod_congr rfl fun j hj ↦ ?_
                rw [Finsupp.tsub_apply,
                  Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, Nat.sub_zero]
            have hsum_sub :
                ∑ j : Fin p, ((n - Finsupp.single i 1 : Fin p →₀ ℕ) j) =
                  (∑ j : Fin p, n j) - 1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase Finset.univ (fun j ↦ n j) (Finset.mem_univ i)]
              have hrest :
                  ∑ j ∈ Finset.univ.erase i, ((n - Finsupp.single i 1 : Fin p →₀ ℕ) j) =
                    ∑ j ∈ Finset.univ.erase i, n j :=
                Finset.sum_congr rfl fun j hj ↦ by
                  rw [Finsupp.tsub_apply,
                    Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, Nat.sub_zero]
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hrest]
              omega
            rw [hfac_prod, mul_left_comm, mul_comm (Nat.multinomial _ _),
              Nat.multinomial_spec, hsum_sub]
          · rw [ite_eq_right hi, zero_mul, show n i = 0 by omega, zero_mul]
        simp_rw [hstep, ← Finset.sum_mul]
        exact (Nat.mul_factorial_pred hsum_pos.ne').symm
      rw [hpascal_nat, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : 1 ≤ n i <;> simp [hi]
  rw [hinv]; rfl

private noncomputable def embedUni {p : ℕ} (i : Fin p) (f : PowerSeries ℤ) :
    MvPowerSeries (Fin p) ℤ := fun e ↦ if e = Finsupp.single i (e i) then f.coeff (e i) else 0

private lemma embedUni_mul {p : ℕ} (i : Fin p) (f g : PowerSeries ℤ) :
    embedUni i (f * g) = embedUni i f * embedUni i g := by
  ext e; rw [MvPowerSeries.coeff_mul]
  change (if e = Finsupp.single i (e i) then (f * g).coeff (e i) else 0) =
    ∑ uv ∈ Finset.antidiagonal e,
      (if uv.1 = Finsupp.single i (uv.1 i) then f.coeff (uv.1 i) else 0) *
        (if uv.2 = Finsupp.single i (uv.2 i) then g.coeff (uv.2 i) else 0)
  by_cases he : e = Finsupp.single i (e i)
  · rw [ite_eq_left he, PowerSeries.coeff_mul]
    have hsupp (u w : Fin p →₀ ℕ) (huw : u + w = e) : u = Finsupp.single i (u i) :=
      Finsupp.ext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · have hj : u j + w j = 0 := by
            simpa [Finsupp.single_eq_of_ne hji] using congr_arg (fun z : Fin p →₀ ℕ ↦ z j)
              (huw.trans he)
          rw [Finsupp.single_eq_of_ne hji]; omega
    refine Finset.sum_bij (fun ab _ ↦ (Finsupp.single i ab.1, Finsupp.single i ab.2))
      (fun ab hab ↦ by rw [Finset.mem_antidiagonal, ← Finsupp.single_add,
        Finset.mem_antidiagonal.mp hab, ← he])
      (fun _ _ _ _ h ↦ Prod.ext (by simpa using congr_arg (fun q ↦ q.1 i) h)
        (by simpa using congr_arg (fun q ↦ q.2 i) h))
      (fun uv huv ↦ ⟨(uv.1 i, uv.2 i), Finset.mem_antidiagonal.mpr (by
          simpa using congr_arg (fun w : Fin p →₀ ℕ ↦ w i) (Finset.mem_antidiagonal.mp huv)),
        Prod.ext (hsupp uv.1 uv.2 (Finset.mem_antidiagonal.mp huv)).symm
          (hsupp uv.2 uv.1 ((add_comm _ _).trans (Finset.mem_antidiagonal.mp huv))).symm⟩)
      (fun _ _ ↦ by simp)
  · rw [ite_eq_right he]; symm; refine Finset.sum_eq_zero fun uv huv ↦ ?_
    by_cases h1 : uv.1 = Finsupp.single i (uv.1 i)
    · have h2 : uv.2 ≠ Finsupp.single i (uv.2 i) := fun h2 ↦ he <| by
        rw [← Finset.mem_antidiagonal.mp huv, h1, h2, ← Finsupp.single_add]; simp
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma coeff_univariate_segreFactor_mv {p : ℕ} (i : Fin p) (m : ℕ) (ω : ℤ)
    (e : Fin p →₀ ℕ) :
    MvPowerSeries.coeff e
      ((1 - MvPowerSeries.X i) ^ m *
        MvPowerSeries.invOfUnit (1 - MvPowerSeries.C (2 * ω) * MvPowerSeries.X i) 1) =
      if e = Finsupp.single i (e i) then segreVeroneseGenFactorCoeff m ω (e i) else 0 := by
  have hlin (c : ℤ) : embedUni i (binomialSeries c 1) =
      1 + MvPowerSeries.C c * MvPowerSeries.X i := by
    ext v; change (if v = Finsupp.single i (v i) then (binomialSeries c 1).coeff (v i) else 0) =
      MvPowerSeries.coeff v (1 + MvPowerSeries.C c * MvPowerSeries.X i)
    rw [binomialSeries_one, (MvPowerSeries.coeff v).map_add, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_X]
    by_cases hv0 : v = 0
    · subst hv0; simp [ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]
    · by_cases hv1 : v = Finsupp.single i 1
      · subst hv1; simp [MvPowerSeries.coeff_one, hv0]
      · rw [MvPowerSeries.coeff_one, ite_eq_right hv0, ite_eq_right hv1, mul_zero, add_zero]
        split_ifs with hs
        · rw [map_add, PowerSeries.coeff_one,
            ite_eq_right (fun h0 ↦ hv0 (by rw [hs, h0, Finsupp.single_zero])), zero_add,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
            ite_eq_right (fun h1 ↦ hv1 (by rw [hs, h1])), mul_zero]
        · rfl
  have hone : embedUni i (1 : PowerSeries ℤ) = 1 := by
    simpa [binomialSeries_zero_left] using hlin 0
  have hpow : embedUni i (binomialSeries (-1 : ℤ) m) = (1 - MvPowerSeries.X i) ^ m := by
    induction m with
    | zero => simpa [binomialSeries_zero_right] using hone
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, ← binomialSeries_mul, embedUni_mul, ih, hlin (-1),
        map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, pow_succ]
  have hinv : embedUni i (binomialSeries (-2 * ω) (-1)) =
      MvPowerSeries.invOfUnit (1 - MvPowerSeries.C (2 * ω) * MvPowerSeries.X i) 1 := by
    have h1 := hlin (-2 * ω)
    rw [show (-2 * ω : ℤ) = -(2 * ω) by ring, map_neg, neg_mul, ← sub_eq_add_neg] at h1
    refine (invOfUnit_one_eq_of_mul (by simp) ?_).symm
    rw [← h1, ← embedUni_mul, show (-2 * ω : ℤ) = -(2 * ω) by ring, binomialSeries_mul_neg, hone]
  rw [← hpow, ← hinv, ← embedUni_mul]
  change (if e = Finsupp.single i (e i) then
      (binomialSeries (-1 : ℤ) m * binomialSeries (-2 * ω) (-1)).coeff (e i) else 0) = _
  rw [coeff_binomialSeries_mul_neg_two_eq_segreVeroneseGenFactorCoeff]

/-- Coefficient extraction for a product of univariate Segre–Veronese factors
`∏ i, (1 - X_i)^{m_i} (1 - 2 ω_i X_i)⁻¹` at an arbitrary multidegree `v : Fin p →₀ ℕ`. -/
theorem coeff_prod_univariate_segreFactor {p : ℕ} (m : Fin p → ℕ) (ω : Fin p → ℤ)
    (v : Fin p →₀ ℕ) :
    MvPowerSeries.coeff v
      (∏ i : Fin p,
        ((1 - MvPowerSeries.X i) ^ (m i) *
          MvPowerSeries.invOfUnit (1 - MvPowerSeries.C (2 * ω i) * MvPowerSeries.X i) 1)) =
      ∏ i : Fin p, segreVeroneseGenFactorCoeff (m i) (ω i) (v i) := by
  rw [MvPowerSeries.coeff_prod]
  let l₀ : Fin p →₀ (Fin p →₀ ℕ) :=
    Finsupp.equivFunOnFinite.symm fun i ↦ Finsupp.single i (v i)
  have hl₀_mem : l₀ ∈ (Finset.univ : Finset (Fin p)).finsuppAntidiag v := by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
    ext j; rw [Finsupp.finsetSum_apply]
    change ∑ i : Fin p, Finsupp.single i (v i) j = v j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Finsupp.single_eq_of_ne (Ne.symm hij)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [Finset.sum_eq_single l₀]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    change MvPowerSeries.coeff (Finsupp.single i (v i)) _ = _
    rw [coeff_univariate_segreFactor_mv]; simp
  · intro l hl hne
    rw [Finset.mem_finsuppAntidiag] at hl
    by_cases hall : ∀ i : Fin p, l i = Finsupp.single i (l i i)
    · exfalso; apply hne; ext i j
      have hvi : v i = l i i := by
        rw [← hl.1, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        intro r _ hri; rw [hall r, Finsupp.single_eq_of_ne (Ne.symm hri)]
      change l i j = Finsupp.single i (v i) j
      rw [hall i, hvi]
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [coeff_univariate_segreFactor_mv, ite_eq_right hi₀]
  · intro hnot; exact absurd hl₀_mem hnot

/-- Exact identification of the genuine multivariate power-series coefficient
`segreVeroneseMvCoeff d ω` with the recursive list convolution `segreVeroneseListCoeff`. -/
theorem segreVeroneseMvCoeff_eq_listCoeff {p : ℕ} (d : Fin p → ℕ) (ω : Fin p → ℤ) :
    segreVeroneseMvCoeff d ω = segreVeroneseListCoeff (List.ofFn fun i ↦ (d i, ω i)) 0 := by
  rw [segreVeroneseMvCoeff_def, segreVeroneseSeries_def, MvPowerSeries.coeff_mul,
    segreVeroneseListCoeff_eq_sum_pi]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hprod_coeff : ∀ v : Fin p →₀ ℕ,
      MvPowerSeries.coeff v
        (∏ i : Fin p,
          ((1 - MvPowerSeries.X i) ^ (d i + 1) *
            MvPowerSeries.invOfUnit (1 - MvPowerSeries.C (2 : ℤ) * MvPowerSeries.X i) 1)) =
        ∏ i : Fin p, segreFactorCoeff (d i + 1) (v i) := fun v ↦ by
    simpa only [mul_one, segreVeroneseGenFactorCoeff_one] using
      coeff_prod_univariate_segreFactor (fun i ↦ d i + 1) (fun _ ↦ 1) v
  let φ : (∀ i : Fin p, Fin (d i + 1)) → (Fin p →₀ ℕ) × (Fin p →₀ ℕ) :=
    fun k ↦ (Finsupp.equivFunOnFinite.symm (fun i ↦ (k i : ℕ)),
             Finsupp.equivFunOnFinite.symm (fun i ↦ d i - (k i : ℕ)))
  symm
  refine Finset.sum_bij (fun k _ ↦ φ k) ?_ ?_ ?_ ?_
  · intro k _; rw [Finset.mem_antidiagonal]; ext i
    change (k i : ℕ) + (d i - (k i : ℕ)) = d i
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (k i).isLt)
  · intro k₁ _ k₂ _ heq; funext i; exact Fin.ext (congr_arg (fun p ↦ p.1 i) heq)
  · intro uv huv; rw [Finset.mem_antidiagonal] at huv
    have hhi : ∀ i : Fin p, uv.1 i + uv.2 i = d i := fun i ↦
      congr_arg (fun f : Fin p →₀ ℕ ↦ f i) huv
    refine ⟨fun i ↦ ⟨uv.1 i, Nat.lt_succ_of_le (by have := hhi i; omega)⟩, Finset.mem_univ _, ?_⟩
    refine Prod.ext (Finsupp.ext fun _ ↦ rfl) (Finsupp.ext fun i ↦ ?_)
    have := hhi i; change d i - uv.1 i = uv.2 i; omega
  · intro k _
    rw [coeff_invOfUnit_one_sub_linear, hprod_coeff, Finset.prod_mul_distrib, mul_assoc]; rfl

private lemma friedlandOttavianiFactor_expand {p : ℕ} (S : MvPolynomial (Fin p) ℤ) (i : Fin p)
    (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (S - MvPolynomial.X i) ^ (m - j) * MvPolynomial.X i ^ j =
      ∑ r ∈ Finset.range (m + 1),
        MvPolynomial.C (friedlandOttavianiFactorCoeff (m + 1) (m - r)) *
          S ^ r * MvPolynomial.X i ^ (m - r) := by
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (S - MvPolynomial.X i) ^ (m - j) * MvPolynomial.X i ^ j =
        ∑ r ∈ Finset.range (m + 1),
          if r ≤ m - j then
            MvPolynomial.C ((-1 : ℤ) ^ (m - j - r) * (Nat.choose (m - j) r : ℤ)) *
              S ^ r * MvPolynomial.X i ^ (m - r)
          else 0 := fun j hj ↦ by
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul,
      ← Finset.sum_subset (Finset.range_mono (show m - j + 1 ≤ m + 1 by omega))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrmj : r ≤ m - j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      rw [ite_eq_left hrmj, neg_eq_neg_one_mul, mul_pow,
        show (-1 : MvPolynomial (Fin p) ℤ) ^ (m - j - r) =
            MvPolynomial.C ((-1 : ℤ) ^ (m - j - r)) by simp,
        show (Nat.choose (m - j) r : MvPolynomial (Fin p) ℤ) =
            MvPolynomial.C (Nat.choose (m - j) r : ℤ) by simp,
        map_mul]
      calc
        S ^ r * (MvPolynomial.C ((-1 : ℤ) ^ (m - j - r)) * MvPolynomial.X i ^ (m - j - r)) *
            MvPolynomial.C (Nat.choose (m - j) r : ℤ) * MvPolynomial.X i ^ j
          = MvPolynomial.C ((-1 : ℤ) ^ (m - j - r)) * MvPolynomial.C (Nat.choose (m - j) r : ℤ) *
              S ^ r * (MvPolynomial.X i ^ (m - j - r) * MvPolynomial.X i ^ j) := by ring
        _ = _ := by rw [← pow_add, show (m - j - r) + j = m - r by omega]
    · intro r _ hr; rw [Finset.mem_range] at hr; exact ite_eq_right (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [friedlandOttavianiFactorCoeff_def, map_sum, Finset.sum_mul, Finset.sum_mul]
  have hfilt :
      ∑ j ∈ Finset.range (m + 1),
        (if r ≤ m - j then
          MvPolynomial.C ((-1 : ℤ) ^ (m - j - r) * (Nat.choose (m - j) r : ℤ)) *
            S ^ r * MvPolynomial.X i ^ (m - r)
        else 0) =
      ∑ j ∈ Finset.range (m - r + 1),
        MvPolynomial.C ((-1 : ℤ) ^ (m - j - r) * (Nat.choose (m - j) r : ℤ)) *
          S ^ r * MvPolynomial.X i ^ (m - r) := by
    rw [← Finset.sum_subset (Finset.range_mono (show m - r + 1 ≤ m + 1 by omega))]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        have := Nat.le_of_lt_succ (Finset.mem_range.mp hj); exact ite_eq_left (by omega)
    · intro j hj1 hj2
      rw [Finset.mem_range] at hj1 hj2
      exact ite_eq_right (by omega)
  rw [hfilt, ← Finset.sum_range_reflect (fun j ↦
    MvPolynomial.C ((-1 : ℤ) ^ j * (Nat.choose (m + 1 - 1 - (m - r) + j) j : ℤ)) *
      S ^ r * MvPolynomial.X i ^ (m - r)) (m - r + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjmr : j ≤ m - r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hch : Nat.choose (m - j) r = Nat.choose (m - j) (m - j - r) :=
    (Nat.choose_symm (show r ≤ m - j by omega)).symm
  rw [show m - r + 1 - 1 - j = m - j - r by omega,
    show m + 1 - 1 - (m - r) + (m - j - r) = m - j by omega, hch]

private lemma prod_X_pow_eq_monomial_equiv {p : ℕ} (k : Fin p → ℕ) :
    (∏ i : Fin p, (MvPolynomial.X i : MvPolynomial (Fin p) ℤ) ^ k i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
  let e : Fin p →₀ ℕ := Finsupp.equivFunOnFinite.symm k
  rw [← MvPolynomial.prod_X_pow_eq_monomial (s := e)]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-- Exact identification of the genuine multivariate polynomial coefficient
`friedlandOttavianiMvCoeff d ω` with the recursive list convolution
`friedlandOttavianiListCoeff`. -/
theorem friedlandOttavianiMvCoeff_eq_listCoeff {p : ℕ} (d : Fin p → ℕ) (ω : Fin p → ℤ) :
    friedlandOttavianiMvCoeff d ω =
      friedlandOttavianiListCoeff (List.ofFn fun i ↦ (d i, ω i)) 0 := by
  rw [← segreVeroneseListCoeff_eq_friedlandOttavianiListCoeff, segreVeroneseListCoeff_eq_sum_pi]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [friedlandOttavianiMvCoeff_def, friedlandOttavianiPoly_def]
  set S : MvPolynomial (Fin p) ℤ := ∑ r : Fin p, MvPolynomial.C (ω r) * MvPolynomial.X r
  have hexp :
      (∏ i : Fin p, ∑ j ∈ Finset.range (d i + 1),
        (S - MvPolynomial.X i) ^ (d i - j) * MvPolynomial.X i ^ j) =
      ∑ r : ∀ i : Fin p, Fin (d i + 1),
        MvPolynomial.C (∏ i : Fin p, friedlandOttavianiFactorCoeff (d i + 1) (d i - (r i : ℕ))) *
          S ^ (∑ i : Fin p, (r i : ℕ)) *
          ∏ i : Fin p, MvPolynomial.X i ^ (d i - (r i : ℕ)) := by
    have h1 :
        (∏ i : Fin p, ∑ j ∈ Finset.range (d i + 1),
          (S - MvPolynomial.X i) ^ (d i - j) * MvPolynomial.X i ^ j) =
        ∏ i : Fin p, ∑ r : Fin (d i + 1),
          MvPolynomial.C (friedlandOttavianiFactorCoeff (d i + 1) (d i - (r : ℕ))) *
            S ^ (r : ℕ) * MvPolynomial.X i ^ (d i - (r : ℕ)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [friedlandOttavianiFactor_expand S i (d i), ← Fin.sum_univ_eq_sum_range]
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hexp, MvPolynomial.coeff_sum]
  have hS_pow : ∀ (N : ℕ) (e : Fin p →₀ ℕ),
      (S ^ N).coeff e =
        if ∑ i : Fin p, e i = N then
          (Nat.multinomial Finset.univ (fun i ↦ e i) : ℤ) * ∏ i : Fin p, ω i ^ e i
        else 0 := fun N e ↦ by
    rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    have hterm : ∀ k : Fin p → ℕ,
        ((Nat.multinomial Finset.univ k : MvPolynomial (Fin p) ℤ) *
            ∏ i : Fin p, (MvPolynomial.C (ω i) * MvPolynomial.X i) ^ k i).coeff e =
          if Finsupp.equivFunOnFinite.symm k = e then
            (Nat.multinomial Finset.univ k : ℤ) * ∏ i : Fin p, ω i ^ k i
          else 0 := fun k ↦ by
      have hprod_eq :
          (Nat.multinomial Finset.univ k : MvPolynomial (Fin p) ℤ) *
              ∏ i : Fin p, (MvPolynomial.C (ω i) * MvPolynomial.X i) ^ k i =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k)
              ((Nat.multinomial Finset.univ k : ℤ) * ∏ i : Fin p, ω i ^ k i) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
        rw [prod_X_pow_eq_monomial_equiv, ← MvPolynomial.C_eq_natCast,
          ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, zero_add, zero_add, mul_one]
      rw [hprod_eq, MvPolynomial.coeff_monomial]
    simp_rw [hterm]
    by_cases hsum : ∑ i : Fin p, e i = N
    · rw [ite_eq_left hsum]
      have he_mem : (fun i : Fin p ↦ e i) ∈ Finset.piAntidiag Finset.univ N :=
        Finset.mem_piAntidiag.mpr ⟨hsum, fun i _ ↦ Finset.mem_univ i⟩
      rw [Finset.sum_eq_single (fun i : Fin p ↦ e i)]
      · have he_eq : (Finsupp.equivFunOnFinite.symm fun i : Fin p ↦ e i) = e :=
          Finsupp.ext fun _ ↦ rfl
        rw [ite_eq_left he_eq]
      · intro k _ hne
        rw [ite_eq_right]
        intro heq; apply hne; funext i
        exact congr_arg (fun f : Fin p →₀ ℕ ↦ f i) heq
      · intro hnot; exact absurd he_mem hnot
    · rw [ite_eq_right hsum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_piAntidiag] at hk
      rw [ite_eq_right]
      intro heq; apply hsum
      have hk' : (fun i ↦ e i) = k :=
        funext fun i ↦ (congr_arg (fun f : Fin p →₀ ℕ ↦ f i) heq).symm
      rw [hk', hk.1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [prod_X_pow_eq_monomial_equiv, mul_assoc, MvPolynomial.coeff_C_mul]
  have hle : (Finsupp.equivFunOnFinite.symm fun i : Fin p ↦ d i - (r i : ℕ)) ≤
      Finsupp.equivFunOnFinite.symm d := fun i ↦ Nat.sub_le (d i) (r i : ℕ)
  have hsub :
      Finsupp.equivFunOnFinite.symm d -
          (Finsupp.equivFunOnFinite.symm fun i : Fin p ↦ d i - (r i : ℕ)) =
        Finsupp.equivFunOnFinite.symm (fun i : Fin p ↦ (r i : ℕ)) := by
    ext i; change d i - (d i - (r i : ℕ)) = (r i : ℕ)
    exact Nat.sub_sub_self (Nat.le_of_lt_succ (r i).isLt)
  rw [MvPolynomial.coeff_mul_monomial', ite_eq_left hle, mul_one, hsub, hS_pow]
  have heq_sum :
      (∑ i : Fin p, (Finsupp.equivFunOnFinite.symm fun j : Fin p ↦ (r j : ℕ)) i) =
        ∑ i : Fin p, (r i : ℕ) := rfl
  rw [ite_eq_left heq_sum]
  have hfac : ∀ i : Fin p,
      friedlandOttavianiFactorCoeff (d i + 1) (d i - (r i : ℕ)) =
        segreFactorCoeff (d i + 1) (d i - (r i : ℕ)) := fun i ↦
    (segreFactorCoeff_eq_friedlandOttavianiFactorCoeff (by have := (r i).isLt; omega)).symm
  simp_rw [hfac]
  change (∏ i : Fin p, segreFactorCoeff (d i + 1) (d i - (r i : ℕ))) *
      ((Nat.multinomial Finset.univ (fun i ↦ (r i : ℕ)) : ℤ) * ∏ i : Fin p, ω i ^ (r i : ℕ)) = _
  rw [Finset.prod_mul_distrib]
  ring

/-- **Multivariate Segre–Veronese = Friedland–Ottaviani Theorem**: for every $p \in \mathbb{N}$,
dimension tuple $d : \mathrm{Fin}\, p \to \mathbb{N}$, and weight tuple $\omega : \mathrm{Fin}\, p
\to \mathbb{Z}$, the $h_0^{d_0} \cdots h_{p-1}^{d_{p-1}}$-coefficient of the Segre–Veronese formal
power series
$(1 - \sum_i \omega_i h_i)^{-1} \prod_i (1 - h_i)^{d_i + 1} (1 - 2 h_i)^{-1}$
equals the $z_0^{d_0} \cdots z_{p-1}^{d_{p-1}}$-coefficient of the Friedland–Ottaviani polynomial
$\prod_i (\hat{z}_i^{d_i + 1} - z_i^{d_i + 1}) / (\hat{z}_i - z_i)$. -/
theorem segreVeroneseMvCoeff_eq_friedlandOttavianiMvCoeff {p : ℕ} (d : Fin p → ℕ)
    (ω : Fin p → ℤ) :
    segreVeroneseMvCoeff d ω = friedlandOttavianiMvCoeff d ω := by
  rw [segreVeroneseMvCoeff_eq_listCoeff, friedlandOttavianiMvCoeff_eq_listCoeff,
    segreVeroneseListCoeff_eq_friedlandOttavianiListCoeff]

end MultivariateSegreVeronese

/-! ### 3. standard Lean axioms Evaluation Witnesses -/

section Witnesses

/-- Concrete Segre–Veronese / Friedland–Ottaviani evaluations on nontrivial products over
$\mathbb{Z}$, verifying both single-factor closed forms (`d = ![1], ω = ![2] ↦ 2` and
`d = ![2], ω = ![3] ↦ 7`) and multi-factor products (`d = ![1, 1], ω = ![1, 1] ↦ 2`). -/
theorem segreVeroneseMvCoeff_witnesses :
    segreVeroneseMvCoeff ![1] ![2] = 2 ∧
    friedlandOttavianiMvCoeff ![1] ![2] = 2 ∧
    segreVeroneseMvCoeff ![1, 1] ![1, 1] = 2 ∧
    segreVeroneseMvCoeff ![2] ![3] = 7 ∧
    friedlandOttavianiMvCoeff ![2] ![3] = 7 := by
  have h1 : segreVeroneseMvCoeff ![1] ![2] = 2 := by
    rw [segreVeroneseMvCoeff_eq_listCoeff]; decide
  have h2 : friedlandOttavianiMvCoeff ![1] ![2] = 2 := by
    rw [← segreVeroneseMvCoeff_eq_friedlandOttavianiMvCoeff, h1]
  have h3 : segreVeroneseMvCoeff ![1, 1] ![1, 1] = 2 := by
    rw [segreVeroneseMvCoeff_eq_listCoeff]; decide
  have h4 : segreVeroneseMvCoeff ![2] ![3] = 7 := by
    rw [segreVeroneseMvCoeff_eq_listCoeff]; decide
  have h5 : friedlandOttavianiMvCoeff ![2] ![3] = 7 := by
    rw [← segreVeroneseMvCoeff_eq_friedlandOttavianiMvCoeff, h4]
  exact ⟨h1, h2, h3, h4, h5⟩

end Witnesses

end AlgebraicGeometry

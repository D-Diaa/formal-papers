module

public import PaperLib.Analysis.OrthogonalPolynomials.Romanovski
public import PaperLib.Analysis.OrthogonalPolynomials.MonicJacobi
public import PaperLib.Analysis.OrthogonalPolynomials.FavardInterlacing

/-!
# Monic Pseudo-Jacobi Polynomials

Defines the monic pseudo-Jacobi polynomials `PaperLib.Polynomial.monicPseudoJacobiPoly a b n` in
`ℝ[X]` by normalizing `Polynomial.romanovskiPoly (2 * b) (a + 1) n`, connects them to complex
monic Jacobi polynomials with conjugate parameters `a ± i b` at imaginary argument `i X`,
establishes their exact degree, three-term recurrence, finite-prefix Favard positivity,
real-rootedness, root interlacing, parameter-shift mixed recurrence, and concrete non-vacuity and
sharpness witnesses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.monicPseudoJacobiPoly`: `n`-th monic pseudo-Jacobi polynomial in `ℝ[X]`.
* `PaperLib.Polynomial.pseudoJacobiAlpha`, `PaperLib.Polynomial.pseudoJacobiBeta`: three-term
  recurrence coefficients for monic pseudo-Jacobi polynomials.
* `PaperLib.Polynomial.pseudoJacobiZero`: ascending real zero selector on `Fin n`.

## Main results

* `PaperLib.Polynomial.monicPseudoJacobiPoly_def`,
  `PaperLib.Polynomial.monicPseudoJacobiPoly_zero`,
  `PaperLib.Polynomial.monicPseudoJacobiPoly_one`,
  `PaperLib.Polynomial.map_algebraMap_monicPseudoJacobiPoly`,
  `PaperLib.Polynomial.coeff_monicPseudoJacobiPoly_self`,
  `PaperLib.Polynomial.natDegree_monicPseudoJacobiPoly`,
  `PaperLib.Polynomial.monic_monicPseudoJacobiPoly`,
  `PaperLib.Polynomial.natDegree_monicPseudoJacobiPoly_of_lt`,
  `PaperLib.Polynomial.monic_monicPseudoJacobiPoly_of_lt`.
* `PaperLib.Polynomial.pseudoJacobiAlpha_def`, `PaperLib.Polynomial.pseudoJacobiBeta_def`,
  `PaperLib.Polynomial.monicPseudoJacobiPoly_three_term`,
  `PaperLib.Polynomial.monicPseudoJacobiPoly_eq_monicThreeTerm_of_lt`,
  `PaperLib.Polynomial.monicPseudoJacobiPoly_eq_monicThreeTerm`,
  `PaperLib.Polynomial.pseudoJacobiBeta_pos_of_lt`.
* `PaperLib.Polynomial.splits_monicPseudoJacobiPoly`,
  `PaperLib.Polynomial.separable_monicPseudoJacobiPoly`,
  `PaperLib.Polynomial.nodup_roots_monicPseudoJacobiPoly`,
  `PaperLib.Polynomial.card_roots_monicPseudoJacobiPoly`,
  `PaperLib.Polynomial.pseudoJacobiZero_def`,
  `PaperLib.Polynomial.strictMono_pseudoJacobiZero`,
  `PaperLib.Polynomial.eval_pseudoJacobiZero`,
  `PaperLib.Polynomial.pseudoJacobiZero_interlace`,
  `PaperLib.Polynomial.strictInterlaces_monicPseudoJacobiPoly_succ`.
* `PaperLib.Polynomial.monicPseudoJacobiPoly_mixed_shift`.

## References

* R. Koekoek, P. A. Lesky, and R. F. Swarttouw, *Hypergeometric Orthogonal Polynomials and Their
  q-Analogues*, Springer, 2010, doi:10.1007/978-3-642-05014-5.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, doi:10.1017/cbo9781107325982.
* E. A. van Doorn, *Representations and bounds for zeros of orthogonal polynomials and eigenvalues
  of sign-symmetric tri-diagonal matrices*, J. Approx. Theory **51** (1987), 254–266,
  doi:10.1016/0021-9045(87)90038-4.
* W. Gautschi, *Computational Aspects of Three-Term Recurrence Relations*, SIAM Rev. **9** (1967),
  24–82, doi:10.1137/1009002.

## Tags

orthogonal polynomials, pseudo-Jacobi polynomials, Romanovski polynomials, zero interlacing,
three-term recurrence
-/

public section

open PaperLib.Polynomial

noncomputable section

open Filter Finset Polynomial

namespace PaperLib.Polynomial

/-! ### Section 1: Definition, Complex Monic Jacobi Bridge, and Exact Degree -/

section Definition

/-- The `n`-th monic pseudo-Jacobi polynomial in `ℝ[X]` for parameters `a b : ℝ`, defined as the
monic normalization of `romanovskiPoly (2 * b) (a + 1) n`. -/
def monicPseudoJacobiPoly (a b : ℝ) (n : ℕ) : ℝ[X] :=
  C (((romanovskiPoly (2 * b) (a + 1) n).coeff n)⁻¹) * romanovskiPoly (2 * b) (a + 1) n

/-- Definitional expansion of `PaperLib.Polynomial.monicPseudoJacobiPoly`. -/
theorem monicPseudoJacobiPoly_def (a b : ℝ) (n : ℕ) :
    monicPseudoJacobiPoly a b n =
      C (((romanovskiPoly (2 * b) (a + 1) n).coeff n)⁻¹) *
        romanovskiPoly (2 * b) (a + 1) n := by rfl

/-- The degree-`0` monic pseudo-Jacobi polynomial is `1`. -/
@[simp, grind =]
theorem monicPseudoJacobiPoly_zero (a b : ℝ) : monicPseudoJacobiPoly a b 0 = 1 := by
  simp [monicPseudoJacobiPoly_def, romanovskiPoly_zero]

/-- The degree-`1` monic pseudo-Jacobi polynomial is `X + b / (a + 1)` whenever `a + 1 ≠ 0`. -/
theorem monicPseudoJacobiPoly_one (a b : ℝ) (ha : a + 1 ≠ 0) :
    monicPseudoJacobiPoly a b 1 = X + C (b / (a + 1)) := by
  rw [monicPseudoJacobiPoly_def, romanovskiPoly_one]
  have hc : (C (a + 1) * X + C (2 * b / 2)).coeff 1 = a + 1 := by simp
  rw [hc, mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul, ← C_mul]
  congr 2
  field_simp [ha]

private lemma romanovski_reg_iff_pseudoJacobi_reg (a : ℝ) (n : ℕ) :
    (∀ k < n, 2 * (a + 1) + (n : ℝ) - 1 + k ≠ 0) ↔
      (∀ k < n, 2 * a + (n : ℝ) + 1 + k ≠ 0) := by
  constructor <;> intro h k hk
  · convert h k hk using 1; ring
  · convert h k hk using 1; ring

private lemma pseudoJacobi_reg_of_lt {a : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) :
    ∀ k < n, 2 * a + (n : ℝ) + 1 + k ≠ 0 := by
  intro k hk
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkeq | hklt
  · have hkn : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
    intro hzero
    apply hne
    linarith
  · have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hklt
    linarith

private lemma pseudoJacobi_reg_of_lt_sub_half {a : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) - 1 / 2) :
    ∀ k < n, 2 * a + (n : ℝ) + 1 + k ≠ 0 :=
  pseudoJacobi_reg_of_lt (by linarith) (by linarith)

/-- Exact complex bridge from `monicPseudoJacobiPoly a b n` to `monicJacobiPoly ℂ` with
complex-conjugate parameters `a ± i b` and imaginary argument `i X`. -/
theorem map_algebraMap_monicPseudoJacobiPoly (a b : ℝ) (n : ℕ) :
    (monicPseudoJacobiPoly a b n).map (algebraMap ℝ ℂ) =
      (-Complex.I) ^ n •
        (monicJacobiPoly ℂ ((a : ℂ) + Complex.I * b)
          ((a : ℂ) - Complex.I * b) n).comp (C Complex.I * X) := by
  rw [monicPseudoJacobiPoly_def, Polynomial.map_mul, map_C, map_algebraMap_romanovskiPoly,
    monicJacobiPoly_def, mul_comp, C_comp, smul_eq_C_mul, smul_eq_C_mul]
  have hparam1 : ((a + 1 - 1 : ℝ) : ℂ) + Complex.I * ((2 * b : ℝ) : ℂ) / 2 =
      (a : ℂ) + Complex.I * b := by push_cast; ring
  have hparam2 : ((a + 1 - 1 : ℝ) : ℂ) - Complex.I * ((2 * b : ℝ) : ℂ) / 2 =
      (a : ℂ) - Complex.I * b := by push_cast; ring
  rw [hparam1, hparam2]
  have hscale :
      (algebraMap ℝ ℂ) (((romanovskiPoly (2 * b) (a + 1) n).coeff n)⁻¹) =
        (2 : ℂ) ^ n /
          Ring.choose (((a : ℂ) + Complex.I * b) + ((a : ℂ) - Complex.I * b) +
            2 * (n : ℂ)) n := by
    rw [coeff_romanovskiPoly_self, map_inv₀, map_div₀, map_pow]
    have hsum : ((a : ℂ) + Complex.I * b) + ((a : ℂ) - Complex.I * b) + 2 * (n : ℂ) =
        (algebraMap ℝ ℂ) (2 * (a + 1) + 2 * (n : ℝ) - 2) := by
      simp only [Complex.coe_algebraMap]
      push_cast
      ring
    rw [hsum, ← Ring.map_choose (algebraMap ℝ ℂ)]
    simp only [Complex.coe_algebraMap, map_ofNat, inv_div]
  rw [hscale]
  ring

/-- Degree bound `(monicPseudoJacobiPoly a b n).degree ≤ n`. -/
theorem degree_monicPseudoJacobiPoly_le (a b : ℝ) (n : ℕ) :
    (monicPseudoJacobiPoly a b n).degree ≤ (n : WithBot ℕ) := by
  rw [monicPseudoJacobiPoly_def]
  exact (degree_mul_le _ _).trans
    ((add_le_add degree_C_le (degree_romanovskiPoly_le _ _ n)).trans (by simp))

/-- Natural degree bound `(monicPseudoJacobiPoly a b n).natDegree ≤ n`. -/
theorem natDegree_monicPseudoJacobiPoly_le (a b : ℝ) (n : ℕ) :
    (monicPseudoJacobiPoly a b n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_monicPseudoJacobiPoly_le a b n)

/-- Top coefficient `[X^n] (monicPseudoJacobiPoly a b n) = 1` under the regularity condition
`∀ k < n, 2 * a + (n : ℝ) + 1 + k ≠ 0`. -/
theorem coeff_monicPseudoJacobiPoly_self (a b : ℝ) (n : ℕ)
    (hreg : ∀ k < n, 2 * a + (n : ℝ) + 1 + k ≠ 0) :
    (monicPseudoJacobiPoly a b n).coeff n = 1 := by
  have hrom : (romanovskiPoly (2 * b) (a + 1) n).coeff n ≠ 0 :=
    coeff_romanovskiPoly_self_ne_zero (2 * b) (a + 1) n
      ((romanovski_reg_iff_pseudoJacobi_reg a n).mpr hreg)
  rw [monicPseudoJacobiPoly_def, coeff_C_mul, inv_mul_cancel₀ hrom]

/-- Exact `WithBot ℕ`-valued degree of `monicPseudoJacobiPoly a b n` under regularity. -/
theorem degree_monicPseudoJacobiPoly (a b : ℝ) (n : ℕ)
    (hreg : ∀ k < n, 2 * a + (n : ℝ) + 1 + k ≠ 0) :
    (monicPseudoJacobiPoly a b n).degree = (n : WithBot ℕ) :=
  le_antisymm (degree_monicPseudoJacobiPoly_le a b n)
    (le_degree_of_ne_zero (by rw [coeff_monicPseudoJacobiPoly_self a b n hreg]; exact one_ne_zero))

/-- Exact natural degree `(monicPseudoJacobiPoly a b n).natDegree = n` under regularity. -/
theorem natDegree_monicPseudoJacobiPoly (a b : ℝ) (n : ℕ)
    (hreg : ∀ k < n, 2 * a + (n : ℝ) + 1 + k ≠ 0) :
    (monicPseudoJacobiPoly a b n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_monicPseudoJacobiPoly a b n hreg)

/-- `monicPseudoJacobiPoly a b n` is monic under regularity. -/
theorem monic_monicPseudoJacobiPoly (a b : ℝ) (n : ℕ)
    (hreg : ∀ k < n, 2 * a + (n : ℝ) + 1 + k ≠ 0) :
    (monicPseudoJacobiPoly a b n).Monic := by
  rw [Monic, leadingCoeff, natDegree_monicPseudoJacobiPoly a b n hreg]
  exact coeff_monicPseudoJacobiPoly_self a b n hreg

/-- `monicPseudoJacobiPoly a b n` is nonzero under regularity. -/
theorem monicPseudoJacobiPoly_ne_zero (a b : ℝ) (n : ℕ)
    (hreg : ∀ k < n, 2 * a + (n : ℝ) + 1 + k ≠ 0) :
    monicPseudoJacobiPoly a b n ≠ 0 :=
  (monic_monicPseudoJacobiPoly a b n hreg).ne_zero

/-- Exact natural degree `(monicPseudoJacobiPoly a b n).natDegree = n` when
`a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem natDegree_monicPseudoJacobiPoly_of_lt {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) :
    (monicPseudoJacobiPoly a b n).natDegree = n :=
  natDegree_monicPseudoJacobiPoly a b n (pseudoJacobi_reg_of_lt ha hne)

/-- `monicPseudoJacobiPoly a b n` is monic when `a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem monic_monicPseudoJacobiPoly_of_lt {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) :
    (monicPseudoJacobiPoly a b n).Monic :=
  monic_monicPseudoJacobiPoly a b n (pseudoJacobi_reg_of_lt ha hne)

/-- Exact natural degree `(monicPseudoJacobiPoly a b n).natDegree = n` when
`a < -(n : ℝ) - 1 / 2`. -/
theorem natDegree_monicPseudoJacobiPoly_of_lt_sub_half {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) - 1 / 2) :
    (monicPseudoJacobiPoly a b n).natDegree = n :=
  natDegree_monicPseudoJacobiPoly a b n (pseudoJacobi_reg_of_lt_sub_half ha)

/-- `monicPseudoJacobiPoly a b n` is monic when `a < -(n : ℝ) - 1 / 2`. -/
theorem monic_monicPseudoJacobiPoly_of_lt_sub_half {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) - 1 / 2) :
    (monicPseudoJacobiPoly a b n).Monic :=
  monic_monicPseudoJacobiPoly a b n (pseudoJacobi_reg_of_lt_sub_half ha)

end Definition

/-! ### Section 2: Three-Term Recurrence, Favard Bridge, Roots, and Interlacing -/

section RecurrenceAndZeros

/-- Diagonal three-term recurrence coefficient `α_k(a, b)` for monic pseudo-Jacobi polynomials. -/
def pseudoJacobiAlpha (a b : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then -b / (a + 1) else -(a * b) / (((k : ℝ) + a) * ((k : ℝ) + a + 1))

/-- Definitional formula for `PaperLib.Polynomial.pseudoJacobiAlpha`. -/
theorem pseudoJacobiAlpha_def (a b : ℝ) (k : ℕ) :
    pseudoJacobiAlpha a b k =
      if k = 0 then -b / (a + 1) else -(a * b) / (((k : ℝ) + a) * ((k : ℝ) + a + 1)) := by rfl

/-- Specialization of `pseudoJacobiAlpha` at index `0`. -/
@[simp]
theorem pseudoJacobiAlpha_zero (a b : ℝ) : pseudoJacobiAlpha a b 0 = -b / (a + 1) := by
  simp [pseudoJacobiAlpha_def]

/-- Specialization of `pseudoJacobiAlpha` at nonzero index `k + 1`. -/
@[simp]
theorem pseudoJacobiAlpha_succ (a b : ℝ) (k : ℕ) :
    pseudoJacobiAlpha a b (k + 1) =
      -(a * b) / ((((k + 1 : ℕ) : ℝ) + a) * (((k + 1 : ℕ) : ℝ) + a + 1)) := by
  simp [pseudoJacobiAlpha_def]

/-- Sub-diagonal three-term recurrence coefficient `β_k(a, b)` for monic pseudo-Jacobi
polynomials. -/
def pseudoJacobiBeta (a b : ℝ) (k : ℕ) : ℝ :=
  -((k : ℝ) * (((k : ℝ) + a) ^ 2 + b ^ 2) * ((k : ℝ) + 2 * a)) /
    (((k : ℝ) + a) ^ 2 * (2 * (k : ℝ) + 2 * a + 1) * (2 * (k : ℝ) + 2 * a - 1))

/-- Definitional formula for `PaperLib.Polynomial.pseudoJacobiBeta`. -/
theorem pseudoJacobiBeta_def (a b : ℝ) (k : ℕ) :
    pseudoJacobiBeta a b k =
      -((k : ℝ) * (((k : ℝ) + a) ^ 2 + b ^ 2) * ((k : ℝ) + 2 * a)) /
        (((k : ℝ) + a) ^ 2 * (2 * (k : ℝ) + 2 * a + 1) *
          (2 * (k : ℝ) + 2 * a - 1)) := by rfl

/-- The sub-diagonal coefficient `pseudoJacobiBeta a b 0` vanishes. -/
@[simp]
theorem pseudoJacobiBeta_zero (a b : ℝ) : pseudoJacobiBeta a b 0 = 0 := by
  simp [pseudoJacobiBeta_def]

private lemma monicJacobiRecBeta_pseudoJacobi_succ (a b : ℝ) (k : ℕ)
    (h0 : ((k + 1 : ℕ) : ℝ) + a ≠ 0) (h1 : ((k + 1 : ℕ) : ℝ) + a + 1 ≠ 0) :
    monicJacobiRecBeta ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) (k + 1) =
      Complex.I * (pseudoJacobiAlpha a b (k + 1) : ℂ) := by
  rw [monicJacobiRecBeta_def, pseudoJacobiAlpha_succ]
  have h0c : (((k + 1 : ℕ) : ℂ) + a) ≠ 0 := by exact_mod_cast h0
  have h1c : (((k + 1 : ℕ) : ℂ) + a + 1) ≠ 0 := by exact_mod_cast h1
  push_cast at h0c h1c ⊢
  rw [show ((a : ℂ) + Complex.I * b + ((a : ℂ) - Complex.I * b) + 2 * ((k : ℂ) + 1)) =
      2 * ((k : ℂ) + 1 + a) by ring,
    show 2 * ((k : ℂ) + 1 + a) + 2 = 2 * ((k : ℂ) + 1 + a + 1) by ring]
  field_simp [h0c, h1c]
  ring

private lemma monicJacobiRecGamma_pseudoJacobi_succ (a b : ℝ) (k : ℕ)
    (h0 : ((k + 1 : ℕ) : ℝ) + a ≠ 0)
    (hm : 2 * ((k + 1 : ℕ) : ℝ) + 2 * a - 1 ≠ 0)
    (hp : 2 * ((k + 1 : ℕ) : ℝ) + 2 * a + 1 ≠ 0) :
    monicJacobiRecGamma ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) (k + 1) =
      -(pseudoJacobiBeta a b (k + 1) : ℂ) := by
  rw [monicJacobiRecGamma_def, pseudoJacobiBeta_def]
  have h0c : (((k + 1 : ℕ) : ℂ) + a) ≠ 0 := by exact_mod_cast h0
  have hmc : (2 * ((k + 1 : ℕ) : ℂ) + 2 * a - 1) ≠ 0 := by exact_mod_cast hm
  have hpc : (2 * ((k + 1 : ℕ) : ℂ) + 2 * a + 1) ≠ 0 := by exact_mod_cast hp
  push_cast at h0c hmc hpc ⊢
  rw [show ((a : ℂ) + Complex.I * b + ((a : ℂ) - Complex.I * b) + 2 * ((k : ℂ) + 1)) =
      2 * ((k : ℂ) + 1 + a) by ring,
    show 2 * ((k : ℂ) + 1 + a) - 1 = 2 * ((k : ℂ) + 1) + 2 * a - 1 by ring,
    show 2 * ((k : ℂ) + 1 + a) + 1 = 2 * ((k : ℂ) + 1) + 2 * a + 1 by ring]
  field_simp [h0c, hmc, hpc]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Three-term recurrence for monic pseudo-Jacobi polynomials at nonzero degree `n + 1`:
`P_{n + 2} = (X - α_{n + 1}) P_{n + 1} - β_{n + 1} P_n`. -/
theorem monicPseudoJacobiPoly_three_term_succ (a b : ℝ) (n : ℕ)
    (hreg : ∀ m, n + 1 ≤ m → m ≤ 2 * n + 4 → 2 * a + (m : ℝ) ≠ 0) :
    monicPseudoJacobiPoly a b (n + 2) =
      (X - C (pseudoJacobiAlpha a b (n + 1))) * monicPseudoJacobiPoly a b (n + 1) -
        C (pseudoJacobiBeta a b (n + 1)) * monicPseudoJacobiPoly a b n := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, map_C, Complex.coe_algebraMap,
    map_algebraMap_monicPseudoJacobiPoly]
  have hregC : ∀ m, n + 1 ≤ m → m ≤ 2 * n + 4 →
      ((a : ℂ) + Complex.I * b) + ((a : ℂ) - Complex.I * b) + (m : ℂ) ≠ 0 := fun m hm1 hm2 ↦ by
    have hr := hreg m hm1 hm2
    have hc : ((a : ℂ) + Complex.I * b) + ((a : ℂ) - Complex.I * b) + (m : ℂ) =
        ((2 * a + (m : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact Complex.ofReal_ne_zero.mpr hr
  have hJ := congrArg (fun P : ℂ[X] ↦ P.comp (C Complex.I * X))
    (monicJacobiPoly_three_term ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) (n + 1)
      fun m hm1 hm2 ↦ hregC m hm1 hm2)
  simp only [sub_comp, mul_comp, X_comp, C_comp, Nat.add_sub_cancel] at hJ
  have h0 : ((n + 1 : ℕ) : ℝ) + a ≠ 0 := fun h ↦ hreg (2 * n + 2) (by omega) (by omega) (by
    push_cast at h ⊢; linear_combination 2 * h)
  have h1 : ((n + 1 : ℕ) : ℝ) + a + 1 ≠ 0 := fun h ↦ hreg (2 * n + 4) (by omega) (by omega) (by
    push_cast at h ⊢; linear_combination 2 * h)
  have hm : 2 * ((n + 1 : ℕ) : ℝ) + 2 * a - 1 ≠ 0 :=
    fun h ↦ hreg (2 * n + 1) (by omega) (by omega) (by push_cast at h ⊢; linear_combination h)
  have hp : 2 * ((n + 1 : ℕ) : ℝ) + 2 * a + 1 ≠ 0 :=
    fun h ↦ hreg (2 * n + 3) (by omega) (by omega) (by push_cast at h ⊢; linear_combination h)
  rw [monicJacobiRecBeta_pseudoJacobi_succ a b n h0 h1,
    monicJacobiRecGamma_pseudoJacobi_succ a b n h0 hm hp] at hJ
  have hI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have hIp : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [show n + 1 + 1 = n + 2 from rfl] at hJ
  rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
  rw [show (-Complex.I) ^ (n + 2) = (-Complex.I) * (-Complex.I) ^ (n + 1) by ring]
  have hpow2 : (-Complex.I) * (-Complex.I) ^ (n + 1) = -((-Complex.I) ^ n) := by
    calc (-Complex.I) * (-Complex.I) ^ (n + 1)
        = (-Complex.I) ^ 2 * (-Complex.I) ^ n := by ring
      _ = (-1) * (-Complex.I) ^ n := by rw [hI2]
      _ = -((-Complex.I) ^ n) := by ring
  calc C ((-Complex.I) * (-Complex.I) ^ (n + 1)) *
          (monicJacobiPoly ℂ ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) (n + 2)).comp
            (C Complex.I * X)
      = C ((-Complex.I) * (-Complex.I) ^ (n + 1)) *
          ((C Complex.I * X - C (Complex.I * (pseudoJacobiAlpha a b (n + 1) : ℂ))) *
              (monicJacobiPoly ℂ ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) (n + 1)).comp
                (C Complex.I * X) -
            C (-(pseudoJacobiBeta a b (n + 1) : ℂ)) *
              (monicJacobiPoly ℂ ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) n).comp
                (C Complex.I * X)) := by rw [hJ]
    _ = C (-Complex.I) * (C Complex.I * X - C (Complex.I * (pseudoJacobiAlpha a b (n + 1) : ℂ))) *
            (C ((-Complex.I) ^ (n + 1)) *
              (monicJacobiPoly ℂ ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) (n + 1)).comp
                (C Complex.I * X)) -
          C (-((-Complex.I) * (-Complex.I) ^ (n + 1))) * C (pseudoJacobiBeta a b (n + 1) : ℂ) *
            (monicJacobiPoly ℂ ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) n).comp
              (C Complex.I * X) := by
        simp only [map_mul, map_neg]
        ring
    _ = (X - C (pseudoJacobiAlpha a b (n + 1) : ℂ)) *
            (C ((-Complex.I) ^ (n + 1)) *
              (monicJacobiPoly ℂ ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) (n + 1)).comp
                (C Complex.I * X)) -
          C (pseudoJacobiBeta a b (n + 1) : ℂ) *
            (C ((-Complex.I) ^ n) *
              (monicJacobiPoly ℂ ((a : ℂ) + Complex.I * b) ((a : ℂ) - Complex.I * b) n).comp
                (C Complex.I * X)) := by
        have hlin : C (-Complex.I) * (C Complex.I * X -
            C (Complex.I * (pseudoJacobiAlpha a b (n + 1) : ℂ))) =
            X - C (pseudoJacobiAlpha a b (n + 1) : ℂ) := by
          rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul, ← mul_assoc, hIp, C_1, one_mul, one_mul]
        rw [hlin, hpow2, neg_neg]
        ring

/-- Three-term recurrence for monic pseudo-Jacobi polynomials at all degrees `n : ℕ`
(for `n = 0`, only `a + 1 ≠ 0` is needed). -/
theorem monicPseudoJacobiPoly_three_term (a b : ℝ) (n : ℕ)
    (hreg : ∀ m, n ≤ m → m ≤ 2 * n + 2 → m ≠ 0 → 2 * a + (m : ℝ) ≠ 0) :
    monicPseudoJacobiPoly a b (n + 1) =
      (X - C (pseudoJacobiAlpha a b n)) * monicPseudoJacobiPoly a b n -
        C (pseudoJacobiBeta a b n) * monicPseudoJacobiPoly a b (n - 1) := by
  cases n with
  | zero =>
    have ha1 : a + 1 ≠ 0 := fun h ↦ hreg 2 (by omega) (by omega) (by omega) (by
      push_cast; linear_combination 2 * h)
    rw [monicPseudoJacobiPoly_one a b ha1, monicPseudoJacobiPoly_zero, pseudoJacobiAlpha_zero,
      pseudoJacobiBeta_zero, map_zero, zero_mul, sub_zero, mul_one,
      sub_eq_add_neg, ← C_neg, neg_div, neg_neg]
  | succ m =>
    exact monicPseudoJacobiPoly_three_term_succ a b m
      fun j hj1 hj2 ↦ hreg j hj1 (by omega) (by omega)

private lemma pseudoJacobi_three_term_reg_of_lt {a : ℝ} {N : ℕ}
    (ha : a < -(N : ℝ) - 1 / 2) (hne : a ≠ -(N : ℝ) - 1) :
    ∀ m, 1 ≤ m → m ≤ 2 * N + 2 → 2 * a + (m : ℝ) ≠ 0 := by
  intro m hm1 hm2
  rcases eq_or_lt_of_le hm2 with hmeq | hmlt
  · subst hmeq
    intro hz
    apply hne
    push_cast at hz
    linarith
  · have hm' : (m : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_iff.mp hmlt
    linarith

/-- Identification of `monicPseudoJacobiPoly a b k` with `monicThreeTerm` up to degree `N + 1`
whenever `a < -(N : ℝ) - 1 / 2` and `a ≠ -(N : ℝ) - 1`. -/
theorem monicPseudoJacobiPoly_eq_monicThreeTerm_of_lt {a b : ℝ} {N : ℕ}
    (ha : a < -(N : ℝ) - 1 / 2) (hne : a ≠ -(N : ℝ) - 1) {k : ℕ} (hk : k ≤ N + 1) :
    monicPseudoJacobiPoly a b k =
      monicThreeTerm (pseudoJacobiAlpha a b) (pseudoJacobiBeta a b) k := by
  have hreg := pseudoJacobi_three_term_reg_of_lt ha hne
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have ha1 : a + 1 ≠ 0 := fun h ↦ hreg 2 (by omega) (by omega) (by
      push_cast; linear_combination 2 * h)
    rw [monicPseudoJacobiPoly_one a b ha1, monicThreeTerm_one, pseudoJacobiAlpha_zero,
      sub_eq_add_neg, ← C_neg, neg_div, neg_neg]
  | more m ih0 ih1 =>
    rw [monicPseudoJacobiPoly_three_term_succ a b m
        (fun j hj1 hj2 ↦ hreg j (by omega) (by omega)),
      monicThreeTerm_add_two, ih0 (by omega), ih1 (by omega)]

/-- Identification of `monicPseudoJacobiPoly a b n` with `monicThreeTerm` whenever
`a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem monicPseudoJacobiPoly_eq_monicThreeTerm {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) :
    monicPseudoJacobiPoly a b n =
      monicThreeTerm (pseudoJacobiAlpha a b) (pseudoJacobiBeta a b) n := by
  cases n with
  | zero => simp
  | succ N =>
    exact monicPseudoJacobiPoly_eq_monicThreeTerm_of_lt
      (by push_cast at ha; linarith)
      (fun h ↦ hne (by push_cast; linarith)) le_rfl

/-- Positivity of the sub-diagonal recurrence coefficients `pseudoJacobiBeta a b (k + 1)` for all
`k < n` whenever `a < -(n : ℝ) - 1 / 2`. -/
theorem pseudoJacobiBeta_pos_of_lt {a b : ℝ} {n : ℕ} (ha : a < -(n : ℝ) - 1 / 2)
    {k : ℕ} (hk : k < n) : 0 < pseudoJacobiBeta a b (k + 1) := by
  rw [pseudoJacobiBeta_def]
  have hk1n : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hka2 : 0 < (((k + 1 : ℕ) : ℝ) + a) ^ 2 := sq_pos_of_neg (by linarith)
  have hsum : 0 < (((k + 1 : ℕ) : ℝ) + a) ^ 2 + b ^ 2 := by positivity
  have hk2a : ((k + 1 : ℕ) : ℝ) + 2 * a < 0 := by linarith
  have hdenp : 2 * ((k + 1 : ℕ) : ℝ) + 2 * a + 1 < 0 := by linarith
  have hdenm : 2 * ((k + 1 : ℕ) : ℝ) + 2 * a - 1 < 0 := by linarith
  have hnum : 0 < -(((k + 1 : ℕ) : ℝ) * ((((k + 1 : ℕ) : ℝ) + a) ^ 2 + b ^ 2) *
      (((k + 1 : ℕ) : ℝ) + 2 * a)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hkpos hsum) hk2a)
  have hden : 0 < (((k + 1 : ℕ) : ℝ) + a) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + 2 * a + 1) *
      (2 * ((k + 1 : ℕ) : ℝ) + 2 * a - 1) := by
    rw [mul_assoc]
    exact mul_pos hka2 (mul_pos_of_neg_of_neg hdenp hdenm)
  exact div_pos hnum hden

/-- Real splitting of `monicPseudoJacobiPoly a b n` when `a < -(n : ℝ) + 1 / 2` and
`a ≠ -(n : ℝ)`. -/
theorem splits_monicPseudoJacobiPoly {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) :
    (monicPseudoJacobiPoly a b n).Splits := by
  cases n with
  | zero => simp [Splits.one]
  | succ N =>
    rw [monicPseudoJacobiPoly_eq_monicThreeTerm ha hne]
    exact splits_monicThreeTerm_of_lt
      (fun k hk ↦ pseudoJacobiBeta_pos_of_lt (by push_cast at ha; linarith) hk) le_rfl

/-- Separability of `monicPseudoJacobiPoly a b n` over `ℝ` when `a < -(n : ℝ) + 1 / 2` and
`a ≠ -(n : ℝ)`. -/
theorem separable_monicPseudoJacobiPoly {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) :
    (monicPseudoJacobiPoly a b n).Separable := by
  cases n with
  | zero => simp [separable_one]
  | succ N =>
    rw [monicPseudoJacobiPoly_eq_monicThreeTerm ha hne]
    exact separable_monicThreeTerm_of_lt
      (fun k hk ↦ pseudoJacobiBeta_pos_of_lt (by push_cast at ha; linarith) hk) le_rfl

/-- Simplicity (`Nodup`) of the real roots of `monicPseudoJacobiPoly a b n` when
`a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem nodup_roots_monicPseudoJacobiPoly {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) :
    (monicPseudoJacobiPoly a b n).roots.Nodup :=
  Polynomial.nodup_roots (separable_monicPseudoJacobiPoly ha hne)

/-- Exact count `n` of real roots (with multiplicity) of `monicPseudoJacobiPoly a b n` when
`a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem card_roots_monicPseudoJacobiPoly {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) :
    (monicPseudoJacobiPoly a b n).roots.card = n := by
  rw [← (splits_monicPseudoJacobiPoly ha hne).natDegree_eq_card_roots,
    natDegree_monicPseudoJacobiPoly_of_lt ha hne]

/-- Exact count `n` of distinct real roots of `monicPseudoJacobiPoly a b n` when
`a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem card_roots_toFinset_monicPseudoJacobiPoly {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) :
    (monicPseudoJacobiPoly a b n).roots.toFinset.card = n := by
  classical
  rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr (nodup_roots_monicPseudoJacobiPoly ha hne),
    card_roots_monicPseudoJacobiPoly ha hne]

/-- The `k`-th smallest real zero of `monicPseudoJacobiPoly a b n` for `k : Fin n` (defaulting to
`0` outside the distinct-real-root regime). -/
def pseudoJacobiZero (a b : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  orderedRoot (monicPseudoJacobiPoly a b n) n k

/-- Definitional characterization of `PaperLib.Polynomial.pseudoJacobiZero` on `Fin n`. -/
theorem pseudoJacobiZero_def (a b : ℝ) (n : ℕ) :
    pseudoJacobiZero a b n = fun k : Fin n ↦ orderedRoot (monicPseudoJacobiPoly a b n) n k := by
  rfl

/-- Pointwise evaluation characterization of `PaperLib.Polynomial.pseudoJacobiZero`. -/
theorem pseudoJacobiZero_apply (a b : ℝ) (n : ℕ) (k : Fin n) :
    pseudoJacobiZero a b n k = orderedRoot (monicPseudoJacobiPoly a b n) n k := by rfl

/-- Identification of `pseudoJacobiZero a b n k` with `favardZero` for the pseudo-Jacobi
recurrence coefficients when `a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem pseudoJacobiZero_eq_favardZero {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) (k : Fin n) :
    pseudoJacobiZero a b n k = favardZero (pseudoJacobiAlpha a b) (pseudoJacobiBeta a b) n k := by
  rw [pseudoJacobiZero_apply, monicPseudoJacobiPoly_eq_monicThreeTerm ha hne,
    favardZero_apply, orderedRoot_def]

/-- Strict monotonicity of the ordered real zeros `pseudoJacobiZero a b n` on `Fin n` when
`a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem strictMono_pseudoJacobiZero {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) :
    StrictMono (pseudoJacobiZero a b n) := by
  rw [pseudoJacobiZero_def]
  exact strictMono_orderedRoot (card_roots_toFinset_monicPseudoJacobiPoly ha hne)

/-- Every `pseudoJacobiZero a b n k` lies in `(monicPseudoJacobiPoly a b n).roots` when
`a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem pseudoJacobiZero_mem_roots {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) (k : Fin n) :
    pseudoJacobiZero a b n k ∈ (monicPseudoJacobiPoly a b n).roots := by
  rw [pseudoJacobiZero_apply]
  exact orderedRoot_mem_roots (card_roots_toFinset_monicPseudoJacobiPoly ha hne) k

/-- Evaluation of `monicPseudoJacobiPoly a b n` at `pseudoJacobiZero a b n k` is `0` when
`a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem eval_pseudoJacobiZero {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) (k : Fin n) :
    (monicPseudoJacobiPoly a b n).eval (pseudoJacobiZero a b n k) = 0 := by
  rw [pseudoJacobiZero_apply]
  exact eval_orderedRoot (card_roots_toFinset_monicPseudoJacobiPoly ha hne) k

/-- Characterization of `(monicPseudoJacobiPoly a b n).roots` as the image of
`pseudoJacobiZero a b n` when `a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem mem_roots_monicPseudoJacobiPoly_iff_exists_pseudoJacobiZero {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) {x : ℝ} :
    x ∈ (monicPseudoJacobiPoly a b n).roots ↔ ∃ k : Fin n, pseudoJacobiZero a b n k = x := by
  constructor
  · intro hx
    have hmem : x ∈ (monicPseudoJacobiPoly a b n).roots.toFinset := Multiset.mem_toFinset.mpr hx
    have hcard := card_roots_toFinset_monicPseudoJacobiPoly (b := b) ha hne
    let e := (monicPseudoJacobiPoly a b n).roots.toFinset.orderEmbOfFin hcard
    have hrange : Set.range e = ((monicPseudoJacobiPoly a b n).roots.toFinset : Set ℝ) :=
      Finset.range_orderEmbOfFin _ hcard
    have hmem' : x ∈ Set.range e := hrange ▸ hmem
    rcases hmem' with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [pseudoJacobiZero_apply, orderedRoot_eq_orderEmbOfFin hcard k]
  · rintro ⟨k, rfl⟩
    exact pseudoJacobiZero_mem_roots ha hne k

/-- Every complex root of `monicPseudoJacobiPoly a b n` is purely real (`z.im = 0`) when
`a < -(n : ℝ) + 1 / 2` and `a ≠ -(n : ℝ)`. -/
theorem im_eq_zero_of_eval_map_monicPseudoJacobiPoly_eq_zero {a b : ℝ} {n : ℕ}
    (ha : a < -(n : ℝ) + 1 / 2) (hne : a ≠ -(n : ℝ)) {z : ℂ}
    (hz : ((monicPseudoJacobiPoly a b n).map (algebraMap ℝ ℂ)).eval z = 0) : z.im = 0 := by
  have hne0 : (monicPseudoJacobiPoly a b n).map (algebraMap ℝ ℂ) ≠ 0 :=
    (monic_monicPseudoJacobiPoly_of_lt ha hne).map (algebraMap ℝ ℂ) |>.ne_zero
  have hzmem : z ∈ ((monicPseudoJacobiPoly a b n).map (algebraMap ℝ ℂ)).roots :=
    (mem_roots hne0).mpr hz
  rw [(splits_monicPseudoJacobiPoly ha hne).roots_map (algebraMap ℝ ℂ), Multiset.mem_map] at hzmem
  rcases hzmem with ⟨r, _, rfl⟩
  simp

/-- Strict interlacing of ordered zeros `pseudoJacobiZero a b (n + 1)` and
`pseudoJacobiZero a b n` when `1 ≤ n`, `a < -(n : ℝ) - 1 / 2`, and `a ≠ -(n : ℝ) - 1`. -/
theorem pseudoJacobiZero_interlace {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : a < -(n : ℝ) - 1 / 2) (hne : a ≠ -(n : ℝ) - 1) (k : ℕ) (hk : k < n) :
    pseudoJacobiZero a b (n + 1) ⟨k, by omega⟩ < pseudoJacobiZero a b n ⟨k, hk⟩ ∧
      pseudoJacobiZero a b n ⟨k, hk⟩ < pseudoJacobiZero a b (n + 1) ⟨k + 1, by omega⟩ := by
  have ha1 : a < -((n + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; linarith
  have hne1 : a ≠ -((n + 1 : ℕ) : ℝ) := fun h ↦ hne (by push_cast at h; linarith)
  have ha0 : a < -(n : ℝ) + 1 / 2 := by linarith
  have hne0 : a ≠ -(n : ℝ) := by linarith
  rw [pseudoJacobiZero_eq_favardZero ha1 hne1, pseudoJacobiZero_eq_favardZero ha0 hne0,
    pseudoJacobiZero_eq_favardZero ha1 hne1]
  exact favardZero_interlace_of_lt (fun j hj ↦ pseudoJacobiBeta_pos_of_lt ha hj) hn le_rfl k hk

/-- Consecutive monic pseudo-Jacobi polynomials `monicPseudoJacobiPoly a b (n + 1)` and
`monicPseudoJacobiPoly a b n` strictly interlace on `ℝ` whenever `1 ≤ n`,
`a < -(n : ℝ) - 1 / 2`, and `a ≠ -(n : ℝ) - 1`. -/
theorem strictInterlaces_monicPseudoJacobiPoly_succ {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : a < -(n : ℝ) - 1 / 2) (hne : a ≠ -(n : ℝ) - 1) :
    StrictInterlaces (monicPseudoJacobiPoly a b (n + 1)) (monicPseudoJacobiPoly a b n) := by
  have ha1 : a < -((n + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; linarith
  have hne1 : a ≠ -((n + 1 : ℕ) : ℝ) := fun h ↦ hne (by push_cast at h; linarith)
  have ha0 : a < -(n : ℝ) + 1 / 2 := by linarith
  have hne0 : a ≠ -(n : ℝ) := by linarith
  rw [monicPseudoJacobiPoly_eq_monicThreeTerm ha1 hne1,
    monicPseudoJacobiPoly_eq_monicThreeTerm ha0 hne0]
  exact strictInterlaces_monicThreeTerm_succ_of_lt
    (fun j hj ↦ pseudoJacobiBeta_pos_of_lt ha hj) hn le_rfl

end RecurrenceAndZeros

/-! ### Section 3: Parameter-Shift Mixed Recurrence -/

section MixedShift

private lemma monicPseudoJacobiPoly_two_of_ne {a b : ℝ}
    (ha2 : a + 2 ≠ 0) (h2a3 : 2 * a + 3 ≠ 0) :
    monicPseudoJacobiPoly a b 2 =
      X ^ 2 + C (2 * b / (a + 2)) * X +
        C ((2 * b ^ 2 + a + 2) / ((a + 2) * (2 * a + 3))) := by
  rw [monicPseudoJacobiPoly_def, romanovskiPoly_two]
  have hc :
      (C ((a + 1 + 1) * (2 * (a + 1) + 1) / 4) * X ^ 2 +
        C (2 * b * (2 * (a + 1) + 1) / 4) * X +
        C (((2 * b) ^ 2 + 2 * (a + 1) + 2) / 8)).coeff 2 =
        (a + 2) * (2 * a + 3) / 4 := by
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
    ring
  rw [hc, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← C_mul]
  rw [show a + 1 + 1 = a + 2 by ring, show 2 * (a + 1) + 1 = 2 * a + 3 by ring]
  have hden : (a + 2) * (2 * a + 3) / 4 ≠ 0 := div_ne_zero (mul_ne_zero ha2 h2a3) (by norm_num)
  have h2 : ((a + 2) * (2 * a + 3) / 4)⁻¹ * ((a + 2) * (2 * a + 3) / 4) = 1 := inv_mul_cancel₀ hden
  have h1 : ((a + 2) * (2 * a + 3) / 4)⁻¹ * (2 * b * (2 * a + 3) / 4) = 2 * b / (a + 2) := by
    rw [inv_mul_eq_div, div_eq_div_iff hden ha2]; ring
  have h0 : ((a + 2) * (2 * a + 3) / 4)⁻¹ * (((2 * b) ^ 2 + 2 * (a + 1) + 2) / 8) =
      (2 * b ^ 2 + a + 2) / ((a + 2) * (2 * a + 3)) := by
    rw [inv_mul_eq_div, div_eq_div_iff hden (mul_ne_zero ha2 h2a3)]; ring
  rw [h2, h1, h0, C_1, one_mul]

private lemma monicPseudoJacobiPoly_mixed_shift_one {a b : ℝ}
    (ha : a < -(1 : ℝ) - 3 / 2) (hne : a ≠ -(1 : ℝ) - 2) :
    C (2 * (2 * a + 1 + 1) * (2 * a + 1 + 2) * ((a + 1 + 1) ^ 2 + b ^ 2) /
        ((1 + a + 1) * (2 * a + 2 * 1 + 1) * (2 * a + 2 * 1 + 2) *
          (2 * a + 2 * 1 + 3))) * monicPseudoJacobiPoly a b 1 =
      -(X - C (b / (1 + a + 1))) * monicPseudoJacobiPoly (a + 1) b 2 +
        (X ^ 2 - C (b * (1 + 1) / ((a + 1 + 1) * (a + 1 + 2))) * X +
          C (((a + 1 + 1) * (a + 1 + 2) * (2 * a + 1 + 2) + b ^ 2 * (1 + 1)) /
            ((a + 1 + 1) * (a + 1 + 2) * (2 * a + 2 * 1 + 3)))) *
          monicPseudoJacobiPoly (a + 1) b 1 := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have ha2 : a + 2 ≠ 0 := by linarith
  have ha3 : a + 3 ≠ 0 := fun h ↦ hne (by linarith)
  have h2a5 : 2 * a + 5 ≠ 0 := by linarith
  have h2a3 : 2 * a + 3 ≠ 0 := by linarith
  have h2a4 : 2 * a + 4 ≠ 0 := by linarith
  have ha1_1 : a + 1 + 1 ≠ 0 := fun h ↦ ha2 (by linarith)
  have ha1_2 : (a + 1) + 2 ≠ 0 := fun h ↦ ha3 (by linarith)
  have h2a1_3 : 2 * (a + 1) + 3 ≠ 0 := fun h ↦ h2a5 (by linarith)
  rw [monicPseudoJacobiPoly_one a b ha1, monicPseudoJacobiPoly_one (a + 1) b ha1_1,
    monicPseudoJacobiPoly_two_of_ne ha1_2 h2a1_3]
  have h_s1 : 1 + a + 1 = a + 2 := by ring
  have h_a1 : a + 1 + 1 = a + 2 := by ring
  have h_a2 : a + 1 + 2 = a + 3 := by ring
  have h_2a1 : 2 * a + 2 * 1 + 1 = 2 * a + 3 := by ring
  have h_2a2 : 2 * a + 2 * 1 + 2 = 2 * a + 4 := by ring
  have h_2a3 : 2 * a + 2 * 1 + 3 = 2 * a + 5 := by ring
  have h_2a1_3 : 2 * (a + 1) + 3 = 2 * a + 5 := by ring
  rw [h_s1, h_a1, h_a2, h_2a1, h_2a2, h_2a3, h_2a1_3]
  set cL := 2 * (2 * a + 1 + 1) * (2 * a + 1 + 2) * ((a + 2) ^ 2 + b ^ 2) /
      ((a + 2) * (2 * a + 3) * (2 * a + 4) * (2 * a + 5))
  set cs := b / (a + 2)
  set c2 := 2 * b / (a + 3)
  set c20 := (2 * b ^ 2 + a + 3) / ((a + 3) * (2 * a + 5))
  set c1 := b * (1 + 1) / ((a + 2) * (a + 3))
  set c0 := ((a + 2) * (a + 3) * (2 * a + 1 + 2) + b ^ 2 * (1 + 1)) /
      ((a + 2) * (a + 3) * (2 * a + 5))
  have hL : C cL * (X + C (b / (a + 1))) = C cL * X + C (cL * (b / (a + 1))) := by
    rw [mul_add, ← C_mul]
  have hR : -(X - C cs) * (X ^ 2 + C c2 * X + C c20) +
      (X ^ 2 - C c1 * X + C c0) * (X + C (b / (a + 2))) =
      C (cs - c2 - c1 + b / (a + 2)) * X ^ 2 +
        C (cs * c2 - c20 - c1 * (b / (a + 2)) + c0) * X +
        C (cs * c20 + c0 * (b / (a + 2))) := by
    simp only [C_add, C_sub, C_mul]; ring
  rw [show (2 * b ^ 2 + (a + 1) + 2) / ((a + 3) * (2 * a + 5)) = c20 by
      dsimp only [c20]; congr 1; ring, hL, hR]
  have h2id : cs - c2 - c1 + b / (a + 2) = 0 := by
    dsimp only [cs, c2, c1]; field_simp [ha2, ha3]; ring
  have h1id : cL = cs * c2 - c20 - c1 * (b / (a + 2)) + c0 := by
    dsimp only [cL, cs, c2, c20, c1, c0]; field_simp [ha2, ha3, h2a3, h2a4, h2a5]; ring
  have h0id : cL * (b / (a + 1)) = cs * c20 + c0 * (b / (a + 2)) := by
    dsimp only [cL, cs, c20, c0]; field_simp [ha1, ha2, ha3, h2a3, h2a4, h2a5]; ring
  rw [h2id, map_zero, zero_mul, zero_add, ← h1id, ← h0id]

private lemma mixed_shift_γ1 (a b : ℝ) (m : ℕ) :
    monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 1) =
      4 * ((m : ℂ) + 1) * (((a : ℂ) + (m : ℂ) + 2) ^ 2 + (b : ℂ) ^ 2) *
        (2 * (a : ℂ) + (m : ℂ) + 3) /
        ((2 * (a : ℂ) + 2 * (m : ℂ) + 3) * (2 * (a : ℂ) + 2 * (m : ℂ) + 4) ^ 2 *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 5)) := by
  rw [monicJacobiRecGamma_def]
  have h1 : (((a : ℂ) + 1 + Complex.I * b) + ((a : ℂ) + 1 - Complex.I * b) +
      2 * ((m + 1 : ℕ) : ℂ)) = 2 * (a : ℂ) + 2 * (m : ℂ) + 4 := by push_cast; ring
  have h2 : (((a : ℂ) + 1 + Complex.I * b) + ((a : ℂ) + 1 - Complex.I * b) +
      ((m + 1 : ℕ) : ℂ)) = 2 * (a : ℂ) + (m : ℂ) + 3 := by push_cast; ring
  have h3 : (((a : ℂ) + 1 + Complex.I * b) + ((m + 1 : ℕ) : ℂ)) *
      (((a : ℂ) + 1 - Complex.I * b) + ((m + 1 : ℕ) : ℂ)) =
      ((a : ℂ) + (m : ℂ) + 2) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [h1, mul_assoc (4 * ((m + 1 : ℕ) : ℂ)), h3, h2]
  push_cast
  congr 1; ring

private lemma mixed_shift_γ2 (a b : ℝ) (m : ℕ) :
    monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 2) =
      4 * ((m : ℂ) + 2) * (((a : ℂ) + (m : ℂ) + 3) ^ 2 + (b : ℂ) ^ 2) *
        (2 * (a : ℂ) + (m : ℂ) + 4) /
        ((2 * (a : ℂ) + 2 * (m : ℂ) + 5) * (2 * (a : ℂ) + 2 * (m : ℂ) + 6) ^ 2 *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 7)) := by
  rw [monicJacobiRecGamma_def]
  have h1 : (((a : ℂ) + 1 + Complex.I * b) + ((a : ℂ) + 1 - Complex.I * b) +
      2 * ((m + 2 : ℕ) : ℂ)) = 2 * (a : ℂ) + 2 * (m : ℂ) + 6 := by push_cast; ring
  have h2 : (((a : ℂ) + 1 + Complex.I * b) + ((a : ℂ) + 1 - Complex.I * b) +
      ((m + 2 : ℕ) : ℂ)) = 2 * (a : ℂ) + (m : ℂ) + 4 := by push_cast; ring
  have h3 : (((a : ℂ) + 1 + Complex.I * b) + ((m + 2 : ℕ) : ℂ)) *
      (((a : ℂ) + 1 - Complex.I * b) + ((m + 2 : ℕ) : ℂ)) =
      ((a : ℂ) + (m : ℂ) + 3) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [h1, mul_assoc (4 * ((m + 2 : ℕ) : ℂ)), h3, h2]
  push_cast
  congr 1; ring

private lemma mixed_shift_γt (a b : ℝ) (m : ℕ) :
    monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1) =
      -4 * ((m : ℂ) + 1) * ((m : ℂ) + 2) * (((a : ℂ) + (m : ℂ) + 2) ^ 2 + (b : ℂ) ^ 2) /
        ((2 * (a : ℂ) + 2 * (m : ℂ) + 3) * (2 * (a : ℂ) + 2 * (m : ℂ) + 4) ^ 2 *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 5)) := by
  rw [monicJacobiStructGammaTilde_def]
  have h1 : (((a : ℂ) + 1 + Complex.I * b) + ((a : ℂ) + 1 - Complex.I * b) +
      2 * ((m + 1 : ℕ) : ℂ)) = 2 * (a : ℂ) + 2 * (m : ℂ) + 4 := by push_cast; ring
  have h3 : (((a : ℂ) + 1 + Complex.I * b) + ((m + 1 : ℕ) : ℂ)) *
      (((a : ℂ) + 1 - Complex.I * b) + ((m + 1 : ℕ) : ℂ)) =
      ((a : ℂ) + (m : ℂ) + 2) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [h1, mul_assoc (4 * ((m + 1 : ℕ) : ℂ) * _), h3]
  push_cast
  congr 1 <;> ring

private lemma mixed_shift_β1 (a b : ℝ) (m : ℕ) :
    monicJacobiRecBeta ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 1) =
      -4 * Complex.I * (b : ℂ) * ((a : ℂ) + 1) /
        ((2 * (a : ℂ) + 2 * (m : ℂ) + 4) * (2 * (a : ℂ) + 2 * (m : ℂ) + 6)) := by
  rw [monicJacobiRecBeta_def]
  have h1 : (((a : ℂ) + 1 - Complex.I * b) ^ 2 - ((a : ℂ) + 1 + Complex.I * b) ^ 2) =
      -4 * Complex.I * (b : ℂ) * ((a : ℂ) + 1) := by ring
  have h2 : (((a : ℂ) + 1 + Complex.I * b) + ((a : ℂ) + 1 - Complex.I * b) +
      2 * ((m + 1 : ℕ) : ℂ)) = 2 * (a : ℂ) + 2 * (m : ℂ) + 4 := by push_cast; ring
  rw [h1, h2]
  congr 1; ring

private lemma mixed_shift_β2 (a b : ℝ) (m : ℕ) :
    monicJacobiRecBeta ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 2) =
      -4 * Complex.I * (b : ℂ) * ((a : ℂ) + 1) /
        ((2 * (a : ℂ) + 2 * (m : ℂ) + 6) * (2 * (a : ℂ) + 2 * (m : ℂ) + 8)) := by
  rw [monicJacobiRecBeta_def]
  have h1 : (((a : ℂ) + 1 - Complex.I * b) ^ 2 - ((a : ℂ) + 1 + Complex.I * b) ^ 2) =
      -4 * Complex.I * (b : ℂ) * ((a : ℂ) + 1) := by ring
  have h2 : (((a : ℂ) + 1 + Complex.I * b) + ((a : ℂ) + 1 - Complex.I * b) +
      2 * ((m + 2 : ℕ) : ℂ)) = 2 * (a : ℂ) + 2 * (m : ℂ) + 6 := by push_cast; ring
  rw [h1, h2]
  congr 1; ring

private lemma mixed_shift_βt (a b : ℝ) (m : ℕ) :
    monicJacobiStructBetaTilde ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1) =
      4 * Complex.I * (b : ℂ) * ((m : ℂ) + 2) /
        ((2 * (a : ℂ) + 2 * (m : ℂ) + 4) * (2 * (a : ℂ) + 2 * (m : ℂ) + 6)) := by
  rw [monicJacobiStructBetaTilde_def]
  have h1 : (((a : ℂ) + 1 + Complex.I * b) - ((a : ℂ) + 1 - Complex.I * b)) =
      2 * Complex.I * (b : ℂ) := by ring
  have h2 : (((a : ℂ) + 1 + Complex.I * b) + ((a : ℂ) + 1 - Complex.I * b) +
      2 * ((m + 1 : ℕ) : ℂ)) = 2 * (a : ℂ) + 2 * (m : ℂ) + 4 := by push_cast; ring
  rw [h1, h2]
  push_cast
  congr 1 <;> ring

private lemma mixed_shift_L_rel (a b : ℝ) (m : ℕ)
    (h1 : (a : ℂ) + (m : ℂ) + 3 ≠ 0) (hm1 : 2 * (a : ℂ) + 2 * (m : ℂ) + 3 ≠ 0)
    (h0 : 2 * (a : ℂ) + 2 * (m : ℂ) + 4 ≠ 0) (hp1 : 2 * (a : ℂ) + 2 * (m : ℂ) + 5 ≠ 0)
    (hp2 : 2 * (a : ℂ) + 2 * (m : ℂ) + 6 ≠ 0) (hp3 : 2 * (a : ℂ) + 2 * (m : ℂ) + 7 ≠ 0) :
    monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
        monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 2) =
      -(monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
          ((a : ℂ) + 1 - Complex.I * b) (m + 1)) *
        (2 * (2 * (a : ℂ) + (m : ℂ) + 3) * (2 * (a : ℂ) + (m : ℂ) + 4) *
          (((a : ℂ) + (m : ℂ) + 3) ^ 2 + (b : ℂ) ^ 2) /
          (((a : ℂ) + (m : ℂ) + 3) * (2 * (a : ℂ) + 2 * (m : ℂ) + 5) *
            (2 * (a : ℂ) + 2 * (m : ℂ) + 6) * (2 * (a : ℂ) + 2 * (m : ℂ) + 7))) := by
  rw [mixed_shift_γ1 a b m, mixed_shift_γ2 a b m, mixed_shift_γt a b m]
  have hd1 : (2 * (a : ℂ) + 2 * (m : ℂ) + 3) * (2 * (a : ℂ) + 2 * (m : ℂ) + 4) ^ 2 *
      (2 * (a : ℂ) + 2 * (m : ℂ) + 5) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm1 (pow_ne_zero 2 h0)) hp1
  have hd2 : (2 * (a : ℂ) + 2 * (m : ℂ) + 5) * (2 * (a : ℂ) + 2 * (m : ℂ) + 6) ^ 2 *
      (2 * (a : ℂ) + 2 * (m : ℂ) + 7) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp1 (pow_ne_zero 2 hp2)) hp3
  have hd3 : ((a : ℂ) + (m : ℂ) + 3) * (2 * (a : ℂ) + 2 * (m : ℂ) + 5) *
      (2 * (a : ℂ) + 2 * (m : ℂ) + 6) * (2 * (a : ℂ) + 2 * (m : ℂ) + 7) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1 hp1) hp2) hp3
  rw [← neg_div, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero hd1 hd2) (mul_ne_zero hd1 hd3)]
  ring

private lemma mixed_shift_h3_const (a b : ℝ) (m : ℕ)
    (h1 : (a : ℂ) + (m : ℂ) + 3 ≠ 0) (hm1 : 2 * (a : ℂ) + 2 * (m : ℂ) + 3 ≠ 0)
    (h0 : 2 * (a : ℂ) + 2 * (m : ℂ) + 4 ≠ 0) (hp1 : 2 * (a : ℂ) + 2 * (m : ℂ) + 5 ≠ 0)
    (hp2 : 2 * (a : ℂ) + 2 * (m : ℂ) + 6 ≠ 0) :
    -(monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
          monicJacobiStructBetaTilde ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 1) -
        monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
          monicJacobiRecBeta ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 1)) * Complex.I =
      -(monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
          ((a : ℂ) + 1 - Complex.I * b) (m + 1)) *
        ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3)) := by
  rw [mixed_shift_γ1 a b m, mixed_shift_βt a b m, mixed_shift_γt a b m, mixed_shift_β1 a b m]
  have hd1 : (2 * (a : ℂ) + 2 * (m : ℂ) + 3) * (2 * (a : ℂ) + 2 * (m : ℂ) + 4) ^ 2 *
      (2 * (a : ℂ) + 2 * (m : ℂ) + 5) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm1 (pow_ne_zero 2 h0)) hp1
  have hd12 : (2 * (a : ℂ) + 2 * (m : ℂ) + 4) * (2 * (a : ℂ) + 2 * (m : ℂ) + 6) ≠ 0 :=
    mul_ne_zero h0 hp2
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← neg_div, div_mul_eq_mul_div,
    ← neg_div, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd1 hd12)
    (mul_ne_zero hd1 h1)]
  ring_nf; rw [Complex.I_sq]; ring

private lemma mixed_shift_h2_lin (a b : ℝ) (m : ℕ)
    (h1 : (a : ℂ) + (m : ℂ) + 3 ≠ 0) (h2 : (a : ℂ) + (m : ℂ) + 4 ≠ 0)
    (hm1 : 2 * (a : ℂ) + 2 * (m : ℂ) + 3 ≠ 0) (h0 : 2 * (a : ℂ) + 2 * (m : ℂ) + 4 ≠ 0)
    (hp1 : 2 * (a : ℂ) + 2 * (m : ℂ) + 5 ≠ 0) (hp2 : 2 * (a : ℂ) + 2 * (m : ℂ) + 6 ≠ 0) :
    (monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
          monicJacobiStructBetaTilde ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 1) -
        monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
          monicJacobiRecBeta ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 1)) * Complex.I -
      monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
          ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
        Complex.I *
        monicJacobiRecBeta ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 2) =
      monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
          ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
        ((b : ℂ) * ((m : ℂ) + 3) / (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4))) := by
  have h3c := mixed_shift_h3_const a b m h1 hm1 h0 hp1 hp2
  rw [neg_mul, neg_mul] at h3c
  have hlin := neg_inj.mp h3c
  rw [hlin, mixed_shift_β2 a b m, mul_assoc _ Complex.I, ← mul_sub]
  congr 1
  have hhp2 : 2 * (a : ℂ) + 2 * (m : ℂ) + 6 = 2 * ((a : ℂ) + (m : ℂ) + 3) := by ring
  have hhp4 : 2 * (a : ℂ) + 2 * (m : ℂ) + 8 = 2 * ((a : ℂ) + (m : ℂ) + 4) := by ring
  rw [hhp2, hhp4, mul_div_assoc',
    div_sub_div _ _ h1 (mul_ne_zero (mul_ne_zero two_ne_zero h1) (mul_ne_zero two_ne_zero h2)),
    div_eq_div_iff (mul_ne_zero h1 (mul_ne_zero (mul_ne_zero two_ne_zero h1)
      (mul_ne_zero two_ne_zero h2))) (mul_ne_zero h1 h2)]
  ring_nf; rw [Complex.I_sq]; ring

private lemma mixed_shift_h2_const (a b : ℝ) (m : ℕ)
    (h1 : (a : ℂ) + (m : ℂ) + 3 ≠ 0) (h2 : (a : ℂ) + (m : ℂ) + 4 ≠ 0)
    (hm1 : 2 * (a : ℂ) + 2 * (m : ℂ) + 3 ≠ 0) (h0 : 2 * (a : ℂ) + 2 * (m : ℂ) + 4 ≠ 0)
    (hp1 : 2 * (a : ℂ) + 2 * (m : ℂ) + 5 ≠ 0) (hp2 : 2 * (a : ℂ) + 2 * (m : ℂ) + 6 ≠ 0)
    (hp3 : 2 * (a : ℂ) + 2 * (m : ℂ) + 7 ≠ 0) :
    monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 2) *
        (monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 1) -
          monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 1)) -
      (monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
          monicJacobiStructBetaTilde ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 1) -
        monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
          monicJacobiRecBeta ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 1)) *
        monicJacobiRecBeta ((a : ℂ) + 1 + Complex.I * b) ((a : ℂ) + 1 - Complex.I * b) (m + 2) =
      -(monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
          ((a : ℂ) + 1 - Complex.I * b) (m + 1)) *
        ((((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) * (2 * (a : ℂ) + (m : ℂ) + 4) +
            (b : ℂ) ^ 2 * ((m : ℂ) + 3)) /
          (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
            (2 * (a : ℂ) + 2 * (m : ℂ) + 7))) := by
  have h3c := mixed_shift_h3_const a b m h1 hm1 h0 hp1 hp2
  rw [neg_mul, neg_mul] at h3c
  have hlin := neg_inj.mp h3c
  have hprod : (monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
      monicJacobiStructBetaTilde ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1) -
      monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1) *
      monicJacobiRecBeta ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1)) =
      -(monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1)) * Complex.I *
        ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3)) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hlin]
    ring_nf; rw [Complex.I_sq]; ring
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  have hd1 : (2 * (a : ℂ) + 2 * (m : ℂ) + 3) * (2 * (a : ℂ) + 2 * (m : ℂ) + 4) ^ 2 *
      (2 * (a : ℂ) + 2 * (m : ℂ) + 5) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm1 (pow_ne_zero 2 h0)) hp1
  have hdiff : monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1) -
      monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1) =
      -(monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1)) *
        ((2 * (a : ℂ) + 2 * (m : ℂ) + 5) / ((m : ℂ) + 2)) := by
    rw [mixed_shift_γ1 a b m, mixed_shift_γt a b m, ← sub_div, ← neg_div, div_mul_div_comm,
      div_eq_div_iff hd1 (mul_ne_zero hd1 hm2)]
    ring
  have hd2 : (2 * (a : ℂ) + 2 * (m : ℂ) + 5) * (2 * (a : ℂ) + 2 * (m : ℂ) + 6) ^ 2 *
      (2 * (a : ℂ) + 2 * (m : ℂ) + 7) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp1 (pow_ne_zero 2 hp2)) hp3
  have hγ2_s : monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 2) *
      ((2 * (a : ℂ) + 2 * (m : ℂ) + 5) / ((m : ℂ) + 2)) =
      (((a : ℂ) + (m : ℂ) + 3) ^ 2 + (b : ℂ) ^ 2) * (2 * (a : ℂ) + (m : ℂ) + 4) /
        (((a : ℂ) + (m : ℂ) + 3) ^ 2 * (2 * (a : ℂ) + 2 * (m : ℂ) + 7)) := by
    rw [mixed_shift_γ2 a b m, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd2 hm2)
      (mul_ne_zero (pow_ne_zero 2 h1) hp3)]
    have hhp2 : 2 * (a : ℂ) + 2 * (m : ℂ) + 6 = 2 * ((a : ℂ) + (m : ℂ) + 3) := by ring
    rw [hhp2]; ring
  have hterm2 : Complex.I * ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3)) *
      (-4 * Complex.I * (b : ℂ) * ((a : ℂ) + 1) /
        ((2 * (a : ℂ) + 2 * (m : ℂ) + 6) * (2 * (a : ℂ) + 2 * (m : ℂ) + 8))) =
      (b : ℂ) ^ 2 * ((a : ℂ) + 1) /
        (((a : ℂ) + (m : ℂ) + 3) ^ 2 * ((a : ℂ) + (m : ℂ) + 4)) := by
    have hhp2 : 2 * (a : ℂ) + 2 * (m : ℂ) + 6 = 2 * ((a : ℂ) + (m : ℂ) + 3) := by ring
    have hhp4 : 2 * (a : ℂ) + 2 * (m : ℂ) + 8 = 2 * ((a : ℂ) + (m : ℂ) + 4) := by ring
    rw [hhp2, hhp4, mul_div_assoc' Complex.I (b : ℂ), div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero h1 (mul_ne_zero (mul_ne_zero two_ne_zero h1)
        (mul_ne_zero two_ne_zero h2))) (mul_ne_zero (pow_ne_zero 2 h1) h2)]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hdiff, hprod]
  rw [show monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 2) *
      (-(monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1)) *
        ((2 * (a : ℂ) + 2 * (m : ℂ) + 5) / ((m : ℂ) + 2))) -
      -(monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1)) * Complex.I *
        ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3)) *
      monicJacobiRecBeta ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 2) =
      -(monicJacobiStructGammaTilde ((a : ℂ) + 1 + Complex.I * b)
        ((a : ℂ) + 1 - Complex.I * b) (m + 1)) *
      (monicJacobiRecGamma ((a : ℂ) + 1 + Complex.I * b)
          ((a : ℂ) + 1 - Complex.I * b) (m + 2) *
          ((2 * (a : ℂ) + 2 * (m : ℂ) + 5) / ((m : ℂ) + 2)) -
        Complex.I * ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3)) *
          monicJacobiRecBeta ((a : ℂ) + 1 + Complex.I * b)
            ((a : ℂ) + 1 - Complex.I * b) (m + 2)) by ring]
  congr 1
  rw [hγ2_s, mixed_shift_β2 a b m, hterm2]
  have h123 : ((a : ℂ) + (m : ℂ) + 3) ^ 2 * ((a : ℂ) + (m : ℂ) + 4) *
      (2 * (a : ℂ) + 2 * (m : ℂ) + 7) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) h2) hp3
  rw [show (((a : ℂ) + (m : ℂ) + 3) ^ 2 + (b : ℂ) ^ 2) * (2 * (a : ℂ) + (m : ℂ) + 4) /
        (((a : ℂ) + (m : ℂ) + 3) ^ 2 * (2 * (a : ℂ) + 2 * (m : ℂ) + 7)) =
      ((((a : ℂ) + (m : ℂ) + 3) ^ 2 + (b : ℂ) ^ 2) * (2 * (a : ℂ) + (m : ℂ) + 4) *
          ((a : ℂ) + (m : ℂ) + 4)) /
        (((a : ℂ) + (m : ℂ) + 3) ^ 2 * ((a : ℂ) + (m : ℂ) + 4) *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 7)) from by
        rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) hp3) h123]; ring]
  rw [show (b : ℂ) ^ 2 * ((a : ℂ) + 1) /
        (((a : ℂ) + (m : ℂ) + 3) ^ 2 * ((a : ℂ) + (m : ℂ) + 4)) =
      ((b : ℂ) ^ 2 * ((a : ℂ) + 1) * (2 * (a : ℂ) + 2 * (m : ℂ) + 7)) /
        (((a : ℂ) + (m : ℂ) + 3) ^ 2 * ((a : ℂ) + (m : ℂ) + 4) *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 7)) from by
        rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) h2) h123]; ring]
  rw [show (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) * (2 * (a : ℂ) + (m : ℂ) + 4) +
          (b : ℂ) ^ 2 * ((m : ℂ) + 3)) /
        (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 7)) =
      ((((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) * (2 * (a : ℂ) + (m : ℂ) + 4) +
          (b : ℂ) ^ 2 * ((m : ℂ) + 3)) * ((a : ℂ) + (m : ℂ) + 3)) /
        (((a : ℂ) + (m : ℂ) + 3) ^ 2 * ((a : ℂ) + (m : ℂ) + 4) *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 7)) from by
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) hp3) h123]; ring]
  rw [← sub_div]
  congr 1
  ring

private lemma mixed_shift_jacobi_comb (z₁ z₂ : ℂ) (m : ℕ)
    (hreg_low : ∀ j, m + 1 ≤ j → j ≤ 2 * m + 4 → z₁ + z₂ + (j : ℂ) ≠ 0)
    (hreg_hi : ∀ j, m + 2 ≤ j → j ≤ 2 * m + 6 → z₁ + z₂ + (j : ℂ) ≠ 0) :
    C (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiRecGamma z₁ z₂ (m + 2)) *
        (monicJacobiPoly ℂ (z₁ - 1) (z₂ - 1) (m + 2)).comp (C Complex.I * X) =
      -(C (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
            monicJacobiStructGammaTilde z₁ z₂ (m + 1) * monicJacobiRecBeta z₁ z₂ (m + 1)) +
          C (monicJacobiStructGammaTilde z₁ z₂ (m + 1) * Complex.I) * X) *
          (monicJacobiPoly ℂ z₁ z₂ (m + 3)).comp (C Complex.I * X) +
        (C (monicJacobiRecGamma z₁ z₂ (m + 2) *
            (monicJacobiRecGamma z₁ z₂ (m + 1) - monicJacobiStructGammaTilde z₁ z₂ (m + 1))) +
          (C (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
              monicJacobiStructGammaTilde z₁ z₂ (m + 1) * monicJacobiRecBeta z₁ z₂ (m + 1)) +
            C (monicJacobiStructGammaTilde z₁ z₂ (m + 1) * Complex.I) * X) *
            (C Complex.I * X - C (monicJacobiRecBeta z₁ z₂ (m + 2)))) *
          (monicJacobiPoly ℂ z₁ z₂ (m + 2)).comp (C Complex.I * X) := by
  have hsec := congrArg (fun P : ℂ[X] ↦ P.comp (C Complex.I * X))
    (monicJacobiPoly_second_structure z₁ z₂ (m + 1) hreg_low)
  have h3t1 := congrArg (fun P : ℂ[X] ↦ P.comp (C Complex.I * X))
    (monicJacobiPoly_three_term z₁ z₂ (m + 1) hreg_low)
  have h3t2 := congrArg (fun P : ℂ[X] ↦ P.comp (C Complex.I * X))
    (monicJacobiPoly_three_term z₁ z₂ (m + 2) hreg_hi)
  simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp, Nat.add_sub_cancel] at hsec h3t1 h3t2
  rw [show m + 2 - 1 = m + 1 from rfl] at h3t2
  set J0 := (monicJacobiPoly ℂ z₁ z₂ m).comp (C Complex.I * X)
  set J1 := (monicJacobiPoly ℂ z₁ z₂ (m + 1)).comp (C Complex.I * X)
  set J2 := (monicJacobiPoly ℂ z₁ z₂ (m + 2)).comp (C Complex.I * X)
  set J3 := (monicJacobiPoly ℂ z₁ z₂ (m + 3)).comp (C Complex.I * X)
  set J' := (monicJacobiPoly ℂ (z₁ - 1) (z₂ - 1) (m + 2)).comp (C Complex.I * X)
  set β1 := monicJacobiRecBeta z₁ z₂ (m + 1)
  set γ1 := monicJacobiRecGamma z₁ z₂ (m + 1)
  set β2 := monicJacobiRecBeta z₁ z₂ (m + 2)
  set γ2 := monicJacobiRecGamma z₁ z₂ (m + 2)
  set βt := monicJacobiStructBetaTilde z₁ z₂ (m + 1)
  set γt := monicJacobiStructGammaTilde z₁ z₂ (m + 1)
  have hJ0 : C γ1 * J0 = (C Complex.I * X - C β1) * J1 - J2 := by rw [h3t1]; ring
  have hJ1 : C γ2 * J1 = (C Complex.I * X - C β2) * J2 - J3 := by rw [h3t2]; ring
  have hstep1 : C γ1 * J' = C (γ1 - γt) * J2 +
      (C (γ1 * βt - γt * β1) + C (γt * Complex.I) * X) * J1 := by
    calc C γ1 * J' = C γ1 * J2 + C (γ1 * βt) * J1 + C γt * (C γ1 * J0) := by
          rw [hsec]; simp only [C_mul]; ring
      _ = C (γ1 - γt) * J2 + (C (γ1 * βt - γt * β1) + C (γt * Complex.I) * X) * J1 := by
          rw [hJ0]; simp only [map_sub, map_mul]; ring
  calc C (γ1 * γ2) * J' = C γ2 * (C γ1 * J') := by simp only [map_mul]; ring
    _ = C (γ2 * (γ1 - γt)) * J2 +
          (C (γ1 * βt - γt * β1) + C (γt * Complex.I) * X) * (C γ2 * J1) := by
        rw [hstep1]; simp only [map_mul]; ring
    _ = -(C (γ1 * βt - γt * β1) + C (γt * Complex.I) * X) * J3 +
          (C (γ2 * (γ1 - γt)) + (C (γ1 * βt - γt * β1) + C (γt * Complex.I) * X) *
            (C Complex.I * X - C β2)) * J2 := by
        rw [hJ1]; ring

private lemma monicPseudoJacobiPoly_mixed_shift_succ_two {a b : ℝ} {m : ℕ}
    (ha : a < -((m + 2 : ℕ) : ℝ) - 3 / 2) (hne : a ≠ -((m + 2 : ℕ) : ℝ) - 2) :
    C (2 * (2 * a + ((m + 2 : ℕ) : ℝ) + 1) * (2 * a + ((m + 2 : ℕ) : ℝ) + 2) *
          ((a + ((m + 2 : ℕ) : ℝ) + 1) ^ 2 + b ^ 2) /
        ((((m + 2 : ℕ) : ℝ) + a + 1) * (2 * a + 2 * ((m + 2 : ℕ) : ℝ) + 1) *
          (2 * a + 2 * ((m + 2 : ℕ) : ℝ) + 2) * (2 * a + 2 * ((m + 2 : ℕ) : ℝ) + 3))) *
        monicPseudoJacobiPoly a b (m + 2) =
      -(X - C (b / (((m + 2 : ℕ) : ℝ) + a + 1))) *
          monicPseudoJacobiPoly (a + 1) b (m + 3) +
        (X ^ 2 - C (b * (((m + 2 : ℕ) : ℝ) + 1) /
            ((a + ((m + 2 : ℕ) : ℝ) + 1) * (a + ((m + 2 : ℕ) : ℝ) + 2))) * X +
          C (((a + ((m + 2 : ℕ) : ℝ) + 1) * (a + ((m + 2 : ℕ) : ℝ) + 2) *
              (2 * a + ((m + 2 : ℕ) : ℝ) + 2) + b ^ 2 * (((m + 2 : ℕ) : ℝ) + 1)) /
            ((a + ((m + 2 : ℕ) : ℝ) + 1) * (a + ((m + 2 : ℕ) : ℝ) + 2) *
              (2 * a + 2 * ((m + 2 : ℕ) : ℝ) + 3)))) *
          monicPseudoJacobiPoly (a + 1) b (m + 2) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_neg,
    Polynomial.map_pow, map_X, map_C, Complex.coe_algebraMap,
    map_algebraMap_monicPseudoJacobiPoly]
  set z₁ : ℂ := (a : ℂ) + 1 + Complex.I * b
  set z₂ : ℂ := (a : ℂ) + 1 - Complex.I * b
  rw [show ((a + 1 : ℝ) : ℂ) + Complex.I * b = z₁ by push_cast; rfl,
    show ((a + 1 : ℝ) : ℂ) - Complex.I * b = z₂ by push_cast; rfl,
    show (a : ℂ) + Complex.I * b = z₁ - 1 by dsimp only [z₁]; ring,
    show (a : ℂ) - Complex.I * b = z₂ - 1 by dsimp only [z₂]; ring]
  have han1 : (a : ℂ) + (m : ℂ) + 3 ≠ 0 := by
    exact_mod_cast (by push_cast at ha; linarith : a + (m : ℝ) + 3 ≠ 0)
  have han2 : (a : ℂ) + (m : ℂ) + 4 ≠ 0 := by
    exact_mod_cast (fun h ↦ hne (by push_cast; linarith) : a + (m : ℝ) + 4 ≠ 0)
  have hh2anm1 : 2 * (a : ℂ) + 2 * (m : ℂ) + 3 ≠ 0 := by
    exact_mod_cast (by push_cast at ha; linarith : 2 * a + 2 * (m : ℝ) + 3 ≠ 0)
  have hh2an0 : 2 * (a : ℂ) + 2 * (m : ℂ) + 4 ≠ 0 := by
    exact_mod_cast (by push_cast at ha; linarith : 2 * a + 2 * (m : ℝ) + 4 ≠ 0)
  have hh2an1 : 2 * (a : ℂ) + 2 * (m : ℂ) + 5 ≠ 0 := by
    exact_mod_cast (by push_cast at ha; linarith : 2 * a + 2 * (m : ℝ) + 5 ≠ 0)
  have hh2an2 : 2 * (a : ℂ) + 2 * (m : ℂ) + 6 ≠ 0 := by
    exact_mod_cast (by push_cast at ha; linarith : 2 * a + 2 * (m : ℝ) + 6 ≠ 0)
  have hh2an3 : 2 * (a : ℂ) + 2 * (m : ℂ) + 7 ≠ 0 := by
    exact_mod_cast (by push_cast at ha; linarith : 2 * a + 2 * (m : ℝ) + 7 ≠ 0)
  have hreg_low : ∀ j, m + 1 ≤ j → j ≤ 2 * m + 4 → z₁ + z₂ + (j : ℂ) ≠ 0 := fun j _ hj2 ↦ by
    have hr : 2 * a + 2 + (j : ℝ) ≠ 0 := by
      have hjr : (j : ℝ) ≤ 2 * (m : ℝ) + 4 := by exact_mod_cast hj2
      push_cast at ha; linarith
    rw [show z₁ + z₂ + (j : ℂ) = ((2 * a + 2 + (j : ℝ) : ℝ) : ℂ) by
      dsimp only [z₁, z₂]; push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hr
  have hreg_hi : ∀ j, m + 2 ≤ j → j ≤ 2 * m + 6 → z₁ + z₂ + (j : ℂ) ≠ 0 := fun j _ hj2 ↦ by
    have hr : 2 * a + 2 + (j : ℝ) ≠ 0 := by
      rcases eq_or_lt_of_le hj2 with rfl | hjlt
      · exact fun h ↦ hne (by push_cast at h ⊢; linarith)
      · have hjr : (j : ℝ) ≤ 2 * (m : ℝ) + 5 := by exact_mod_cast Nat.lt_succ_iff.mp hjlt
        push_cast at ha; linarith
    rw [show z₁ + z₂ + (j : ℂ) = ((2 * a + 2 + (j : ℝ) : ℝ) : ℂ) by
      dsimp only [z₁, z₂]; push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hr
  have hγt_ne : monicJacobiStructGammaTilde z₁ z₂ (m + 1) ≠ 0 := by
    rw [show z₁ = (a : ℂ) + 1 + Complex.I * b from rfl,
      show z₂ = (a : ℂ) + 1 - Complex.I * b from rfl, mixed_shift_γt]
    have hsq : ((a : ℂ) + (m : ℂ) + 2) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
      rw [show ((a : ℂ) + (m : ℂ) + 2) ^ 2 + (b : ℂ) ^ 2 =
          (((a + (m : ℝ) + 2) ^ 2 + b ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by
        have : 0 < (a + (m : ℝ) + 2) ^ 2 := sq_pos_of_neg (by push_cast at ha; linarith)
        positivity)
    refine div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (by exact_mod_cast Nat.succ_ne_zero m)) (by exact_mod_cast Nat.succ_ne_zero (m + 1))) hsq)
      (mul_ne_zero (mul_ne_zero hh2anm1 (pow_ne_zero 2 hh2an0)) hh2an1)
  set γt := monicJacobiStructGammaTilde z₁ z₂ (m + 1)
  set M := -γt
  have hMc : M ≠ 0 := neg_ne_zero.mpr hγt_ne
  have hcomb := mixed_shift_jacobi_comb z₁ z₂ m hreg_low hreg_hi
  have hL_rel := mixed_shift_L_rel a b m han1 hh2anm1 hh2an0 hh2an1 hh2an2 hh2an3
  have h3_const := mixed_shift_h3_const a b m han1 hh2anm1 hh2an0 hh2an1 hh2an2
  have h2_lin := mixed_shift_h2_lin a b m han1 han2 hh2anm1 hh2an0 hh2an1 hh2an2
  have h2_const :=
    mixed_shift_h2_const a b m han1 han2 hh2anm1 hh2an0 hh2an1 hh2an2 hh2an3
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpow3 : (-Complex.I) ^ (m + 3) = (-Complex.I) * (-Complex.I) ^ (m + 2) := by ring
  rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, show m + 2 + 1 = m + 3 from rfl]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
  push_cast
  have hLc_rw : (2 * (2 * (a : ℂ) + ((m : ℂ) + 2) + 1) * (2 * (a : ℂ) + ((m : ℂ) + 2) + 2) *
      (((a : ℂ) + ((m : ℂ) + 2) + 1) ^ 2 + (b : ℂ) ^ 2) /
      ((((m : ℂ) + 2 + (a : ℂ) + 1) * (2 * (a : ℂ) + 2 * ((m : ℂ) + 2) + 1) *
        (2 * (a : ℂ) + 2 * ((m : ℂ) + 2) + 2) * (2 * (a : ℂ) + 2 * ((m : ℂ) + 2) + 3)))) =
      2 * (2 * (a : ℂ) + (m : ℂ) + 3) * (2 * (a : ℂ) + (m : ℂ) + 4) *
        (((a : ℂ) + (m : ℂ) + 3) ^ 2 + (b : ℂ) ^ 2) /
        (((a : ℂ) + (m : ℂ) + 3) * (2 * (a : ℂ) + 2 * (m : ℂ) + 5) *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 6) * (2 * (a : ℂ) + 2 * (m : ℂ) + 7)) := by
    congr 1 <;> ring
  have hcs_rw : (b : ℂ) / ((m : ℂ) + 2 + (a : ℂ) + 1) = (b : ℂ) / ((a : ℂ) + (m : ℂ) + 3) := by
    congr 1; ring
  have hc1_rw : (b : ℂ) * ((m : ℂ) + 2 + 1) /
      (((a : ℂ) + ((m : ℂ) + 2) + 1) * ((a : ℂ) + ((m : ℂ) + 2) + 2)) =
      (b : ℂ) * ((m : ℂ) + 3) / (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4)) := by
    congr 1 <;> ring
  have hc0_rw : (((a : ℂ) + ((m : ℂ) + 2) + 1) * ((a : ℂ) + ((m : ℂ) + 2) + 2) *
      (2 * (a : ℂ) + ((m : ℂ) + 2) + 2) + (b : ℂ) ^ 2 * ((m : ℂ) + 2 + 1)) /
      (((a : ℂ) + ((m : ℂ) + 2) + 1) * ((a : ℂ) + ((m : ℂ) + 2) + 2) *
        (2 * (a : ℂ) + 2 * ((m : ℂ) + 2) + 3)) =
      (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) * (2 * (a : ℂ) + (m : ℂ) + 4) +
          (b : ℂ) ^ 2 * ((m : ℂ) + 3)) /
        (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 7)) := by
    congr 1 <;> ring
  rw [hLc_rw, hcs_rw, hc1_rw, hc0_rw]
  apply mul_left_cancel₀ (C_ne_zero.mpr hMc)
  have hLHS : C M * (C (2 * (2 * (a : ℂ) + (m : ℂ) + 3) * (2 * (a : ℂ) + (m : ℂ) + 4) *
        (((a : ℂ) + (m : ℂ) + 3) ^ 2 + (b : ℂ) ^ 2) /
        (((a : ℂ) + (m : ℂ) + 3) * (2 * (a : ℂ) + 2 * (m : ℂ) + 5) *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 6) * (2 * (a : ℂ) + 2 * (m : ℂ) + 7))) *
      (C ((-Complex.I) ^ (m + 2)) *
        (monicJacobiPoly ℂ (z₁ - 1) (z₂ - 1) (m + 2)).comp (C Complex.I * X))) =
      C ((-Complex.I) ^ (m + 2)) *
        (C (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiRecGamma z₁ z₂ (m + 2)) *
          (monicJacobiPoly ℂ (z₁ - 1) (z₂ - 1) (m + 2)).comp (C Complex.I * X)) := by
    rw [← mul_assoc (C M), ← C_mul]
    dsimp only [M, γt, z₁, z₂]
    rw [← hL_rel]
    simp only [C_mul]; ring
  have hP3 : C M * (-(X - C ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3))) *
        (C (-Complex.I) * (monicJacobiPoly ℂ z₁ z₂ (m + 3)).comp (C Complex.I * X))) =
      -(C (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
            monicJacobiStructGammaTilde z₁ z₂ (m + 1) * monicJacobiRecBeta z₁ z₂ (m + 1)) +
          C (γt * Complex.I) * X) *
        (monicJacobiPoly ℂ z₁ z₂ (m + 3)).comp (C Complex.I * X) := by
    have h1 : M * Complex.I = -(γt * Complex.I) := by dsimp only [M]; ring
    have h0 : M * ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3)) * (-Complex.I) =
        -(monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
          monicJacobiStructGammaTilde z₁ z₂ (m + 1) * monicJacobiRecBeta z₁ z₂ (m + 1)) := by
      have h3c : M * ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3)) =
          -(monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
            monicJacobiStructGammaTilde z₁ z₂ (m + 1) * monicJacobiRecBeta z₁ z₂ (m + 1)) *
            Complex.I := by
        dsimp only [M, γt, z₁, z₂]
        exact h3_const.symm
      rw [h3c]; ring_nf; rw [hI2]; ring
    calc C M * (-(X - C ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3))) *
            (C (-Complex.I) * (monicJacobiPoly ℂ z₁ z₂ (m + 3)).comp (C Complex.I * X)))
        = (C (M * Complex.I) * X +
            C (M * ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3)) * (-Complex.I))) *
            (monicJacobiPoly ℂ z₁ z₂ (m + 3)).comp (C Complex.I * X) := by
          simp only [map_neg, map_mul]; ring
      _ = -(C (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
              monicJacobiStructGammaTilde z₁ z₂ (m + 1) * monicJacobiRecBeta z₁ z₂ (m + 1)) +
            C (γt * Complex.I) * X) *
          (monicJacobiPoly ℂ z₁ z₂ (m + 3)).comp (C Complex.I * X) := by
          rw [h1, h0]; simp only [map_neg]; ring
  have hP2 : C M * (X ^ 2 - C ((b : ℂ) * ((m : ℂ) + 3) /
          (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4))) * X +
        C ((((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) * (2 * (a : ℂ) + (m : ℂ) + 4) +
            (b : ℂ) ^ 2 * ((m : ℂ) + 3)) /
          (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
            (2 * (a : ℂ) + 2 * (m : ℂ) + 7)))) =
      C (monicJacobiRecGamma z₁ z₂ (m + 2) *
          (monicJacobiRecGamma z₁ z₂ (m + 1) - γt)) +
        (C (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
            γt * monicJacobiRecBeta z₁ z₂ (m + 1)) + C (γt * Complex.I) * X) *
          (C Complex.I * X - C (monicJacobiRecBeta z₁ z₂ (m + 2))) := by
    have hx2 : M = γt * Complex.I * Complex.I := by
      dsimp only [M]; ring_nf; rw [hI2]; ring
    have hx1 : -(M * ((b : ℂ) * ((m : ℂ) + 3) /
          (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4)))) =
        (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
          γt * monicJacobiRecBeta z₁ z₂ (m + 1)) * Complex.I -
          γt * Complex.I * monicJacobiRecBeta z₁ z₂ (m + 2) := by
      have h2l : -M * ((b : ℂ) * ((m : ℂ) + 3) /
            (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4))) =
          (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
            γt * monicJacobiRecBeta z₁ z₂ (m + 1)) * Complex.I -
            γt * Complex.I * monicJacobiRecBeta z₁ z₂ (m + 2) := by
        dsimp only [M, γt, z₁, z₂]
        rw [neg_neg]
        exact h2_lin.symm
      rw [← h2l]; ring
    have hx0 : M * ((((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
          (2 * (a : ℂ) + (m : ℂ) + 4) + (b : ℂ) ^ 2 * ((m : ℂ) + 3)) /
        (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
          (2 * (a : ℂ) + 2 * (m : ℂ) + 7))) =
        monicJacobiRecGamma z₁ z₂ (m + 2) * (monicJacobiRecGamma z₁ z₂ (m + 1) - γt) -
          (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
            γt * monicJacobiRecBeta z₁ z₂ (m + 1)) * monicJacobiRecBeta z₁ z₂ (m + 2) := by
      dsimp only [M, γt, z₁, z₂]
      exact h2_const.symm
    calc C M * (X ^ 2 - C ((b : ℂ) * ((m : ℂ) + 3) /
            (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4))) * X +
          C ((((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) * (2 * (a : ℂ) + (m : ℂ) + 4) +
              (b : ℂ) ^ 2 * ((m : ℂ) + 3)) /
            (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
              (2 * (a : ℂ) + 2 * (m : ℂ) + 7))))
        = C M * X ^ 2 +
            C (-(M * ((b : ℂ) * ((m : ℂ) + 3) /
              (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4))))) * X +
            C (M * ((((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
                (2 * (a : ℂ) + (m : ℂ) + 4) + (b : ℂ) ^ 2 * ((m : ℂ) + 3)) /
              (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
                (2 * (a : ℂ) + 2 * (m : ℂ) + 7)))) := by
          simp only [map_neg, map_mul]; ring
      _ = C (γt * Complex.I * Complex.I) * X ^ 2 +
            C ((monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
              γt * monicJacobiRecBeta z₁ z₂ (m + 1)) * Complex.I -
              γt * Complex.I * monicJacobiRecBeta z₁ z₂ (m + 2)) * X +
            C (monicJacobiRecGamma z₁ z₂ (m + 2) * (monicJacobiRecGamma z₁ z₂ (m + 1) - γt) -
              (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
                γt * monicJacobiRecBeta z₁ z₂ (m + 1)) *
                monicJacobiRecBeta z₁ z₂ (m + 2)) := by
          rw [hx1, hx0, hx2]
      _ = C (monicJacobiRecGamma z₁ z₂ (m + 2) * (monicJacobiRecGamma z₁ z₂ (m + 1) - γt)) +
            (C (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiStructBetaTilde z₁ z₂ (m + 1) -
                γt * monicJacobiRecBeta z₁ z₂ (m + 1)) + C (γt * Complex.I) * X) *
              (C Complex.I * X - C (monicJacobiRecBeta z₁ z₂ (m + 2))) := by
          simp only [map_sub, map_mul]; ring
  rw [hLHS]
  symm
  rw [hpow3]
  calc C M * (-(X - C ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3))) *
          (C ((-Complex.I) * (-Complex.I) ^ (m + 2)) *
            (monicJacobiPoly ℂ z₁ z₂ (m + 3)).comp (C Complex.I * X)) +
        (X ^ 2 - C ((b : ℂ) * ((m : ℂ) + 3) /
            (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4))) * X +
          C ((((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) * (2 * (a : ℂ) + (m : ℂ) + 4) +
              (b : ℂ) ^ 2 * ((m : ℂ) + 3)) /
            (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
              (2 * (a : ℂ) + 2 * (m : ℂ) + 7)))) *
          (C ((-Complex.I) ^ (m + 2)) *
            (monicJacobiPoly ℂ z₁ z₂ (m + 2)).comp (C Complex.I * X)))
      = C ((-Complex.I) ^ (m + 2)) *
          (C M * (-(X - C ((b : ℂ) / ((a : ℂ) + (m : ℂ) + 3))) *
              (C (-Complex.I) * (monicJacobiPoly ℂ z₁ z₂ (m + 3)).comp (C Complex.I * X))) +
            C M * (X ^ 2 - C ((b : ℂ) * ((m : ℂ) + 3) /
                (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4))) * X +
              C ((((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
                  (2 * (a : ℂ) + (m : ℂ) + 4) + (b : ℂ) ^ 2 * ((m : ℂ) + 3)) /
                (((a : ℂ) + (m : ℂ) + 3) * ((a : ℂ) + (m : ℂ) + 4) *
                  (2 * (a : ℂ) + 2 * (m : ℂ) + 7)))) *
              (monicJacobiPoly ℂ z₁ z₂ (m + 2)).comp (C Complex.I * X)) := by
        simp only [map_mul]; ring
    _ = C ((-Complex.I) ^ (m + 2)) *
          (C (monicJacobiRecGamma z₁ z₂ (m + 1) * monicJacobiRecGamma z₁ z₂ (m + 2)) *
            (monicJacobiPoly ℂ (z₁ - 1) (z₂ - 1) (m + 2)).comp (C Complex.I * X)) := by
        rw [hP3, hP2, ← hcomb]

/-- Mixed parameter-shift recurrence for monic pseudo-Jacobi polynomials: for `1 ≤ n`,
`a < -(n : ℝ) - 3 / 2`, and `a ≠ -(n : ℝ) - 2`, expresses `monicPseudoJacobiPoly a b n` as a
polynomial linear combination of `monicPseudoJacobiPoly (a + 1) b (n + 1)` and
`monicPseudoJacobiPoly (a + 1) b n`. -/
theorem monicPseudoJacobiPoly_mixed_shift {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : a < -(n : ℝ) - 3 / 2) (hne : a ≠ -(n : ℝ) - 2) :
    C (2 * (2 * a + (n : ℝ) + 1) * (2 * a + (n : ℝ) + 2) * ((a + (n : ℝ) + 1) ^ 2 + b ^ 2) /
        (((n : ℝ) + a + 1) * (2 * a + 2 * (n : ℝ) + 1) * (2 * a + 2 * (n : ℝ) + 2) *
          (2 * a + 2 * (n : ℝ) + 3))) * monicPseudoJacobiPoly a b n =
      -(X - C (b / ((n : ℝ) + a + 1))) * monicPseudoJacobiPoly (a + 1) b (n + 1) +
        (X ^ 2 - C (b * ((n : ℝ) + 1) / ((a + (n : ℝ) + 1) * (a + (n : ℝ) + 2))) * X +
          C (((a + (n : ℝ) + 1) * (a + (n : ℝ) + 2) * (2 * a + (n : ℝ) + 2) +
              b ^ 2 * ((n : ℝ) + 1)) /
            ((a + (n : ℝ) + 1) * (a + (n : ℝ) + 2) * (2 * a + 2 * (n : ℝ) + 3)))) *
          monicPseudoJacobiPoly (a + 1) b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | zero =>
    simpa only [zero_add, Nat.cast_one] using
      monicPseudoJacobiPoly_mixed_shift_one (by simpa using ha) (by simpa using hne)
  | succ m =>
    rw [show m + 1 + 1 = m + 2 by omega] at ha hne ⊢
    exact monicPseudoJacobiPoly_mixed_shift_succ_two ha hne

end MixedShift

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness at `a = -4`, `b = 2`: `monicPseudoJacobiPoly (-4) 2 1 =
X - C (2 / 3)` and `monicPseudoJacobiPoly (-4) 2 2 = X ^ 2 - C 2 * X + C (3 / 5)` split with
distinct real zeros that strictly interlace, and `monicPseudoJacobiPoly (-4) 2 1` satisfies the
mixed parameter-shift identity. -/
private theorem monicPseudoJacobiPoly_witness_pos :
    monicPseudoJacobiPoly (-4) 2 1 = X - C (2 / 3) ∧
      monicPseudoJacobiPoly (-4) 2 2 = X ^ 2 - C 2 * X + C (3 / 5) ∧
      (monicPseudoJacobiPoly (-4) 2 2).Splits ∧
      (monicPseudoJacobiPoly (-4) 2 2).Separable ∧
      (monicPseudoJacobiPoly (-4) 2 2).roots.card = 2 ∧
      StrictInterlaces (monicPseudoJacobiPoly (-4) 2 2) (monicPseudoJacobiPoly (-4) 2 1) ∧
      pseudoJacobiZero (-4) 2 2 ⟨0, by decide⟩ < pseudoJacobiZero (-4) 2 1 ⟨0, by decide⟩ ∧
      pseudoJacobiZero (-4) 2 1 ⟨0, by decide⟩ < pseudoJacobiZero (-4) 2 2 ⟨1, by decide⟩ ∧
      pseudoJacobiZero (-4) 2 1 ⟨0, by decide⟩ = 2 / 3 ∧
      C (4 : ℝ) * monicPseudoJacobiPoly (-4) 2 1 =
        -(X + C 1) * monicPseudoJacobiPoly (-3) 2 2 +
          (X ^ 2 - C 2 * X + C (1 / 3)) * monicPseudoJacobiPoly (-3) 2 1 := by
  have hp1 : monicPseudoJacobiPoly (-4) 2 1 = X - C (2 / 3) := by
    rw [monicPseudoJacobiPoly_one (-4) 2 (by norm_num), sub_eq_add_neg, ← C_neg]
    congr 2; norm_num
  have hp2 : monicPseudoJacobiPoly (-4) 2 2 = X ^ 2 - C 2 * X + C (3 / 5) := by
    rw [monicPseudoJacobiPoly_two_of_ne (a := -4) (b := 2) (by norm_num) (by norm_num),
      sub_eq_add_neg]
    norm_num
  have ha2 : (-4 : ℝ) < -((2 : ℕ) : ℝ) + 1 / 2 := by norm_num
  have hne2 : (-4 : ℝ) ≠ -((2 : ℕ) : ℝ) := by norm_num
  have ha1 : (-4 : ℝ) < -((1 : ℕ) : ℝ) - 1 / 2 := by norm_num
  have hne1 : (-4 : ℝ) ≠ -((1 : ℕ) : ℝ) - 1 := by norm_num
  have hinter := pseudoJacobiZero_interlace (a := -4) (b := 2) (n := 1) le_rfl ha1 hne1 0
    zero_lt_one
  have hz1 : pseudoJacobiZero (-4) 2 1 ⟨0, by decide⟩ = 2 / 3 := by
    have hev := eval_pseudoJacobiZero (a := -4) (b := 2) (n := 1) (by norm_num) (by norm_num)
      ⟨0, by decide⟩
    rw [hp1, eval_sub, eval_X, eval_C] at hev
    linarith
  have hshift := monicPseudoJacobiPoly_mixed_shift (a := -4) (b := 2) (n := 1) le_rfl
    (by norm_num) (by norm_num)
  norm_num at hshift
  rw [show (-1 + -X : ℝ[X]) = -(X + C 1) by simp only [map_one]; ring] at hshift
  exact ⟨hp1, hp2, splits_monicPseudoJacobiPoly ha2 hne2,
    separable_monicPseudoJacobiPoly ha2 hne2, card_roots_monicPseudoJacobiPoly ha2 hne2,
    strictInterlaces_monicPseudoJacobiPoly_succ (n := 1) le_rfl ha1 hne1,
    hinter.1, hinter.2, hz1, hshift⟩

/-- Sharpness witness for the parameter threshold `a < -(n : ℝ) + 1 / 2`: at `n = 2`, `a = -1`
(which satisfies `2 * a + 2 + 1 + k ≠ 0` for `k < 2`, hence `natDegree = 2`),
`monicPseudoJacobiPoly (-1) 0 2 = X ^ 2 + 1` fails to split over `ℝ`, and therefore fails to
strictly interlace `monicPseudoJacobiPoly (-1) 0 1`. -/
private theorem not_splits_monicPseudoJacobiPoly_witness :
    monicPseudoJacobiPoly (-1) 0 2 = X ^ 2 + 1 ∧
      (monicPseudoJacobiPoly (-1) 0 2).natDegree = 2 ∧
      ¬ (monicPseudoJacobiPoly (-1) 0 2).Splits ∧
      ¬ StrictInterlaces (monicPseudoJacobiPoly (-1) 0 2)
          (monicPseudoJacobiPoly (-1) 0 1) := by
  have hp2 : monicPseudoJacobiPoly (-1) 0 2 = X ^ 2 + 1 := by
    rw [monicPseudoJacobiPoly_two_of_ne (a := -1) (b := 0) (by norm_num) (by norm_num)]
    norm_num
  have hns : ¬ (monicPseudoJacobiPoly (-1) 0 2).Splits := by
    intro hspl
    rw [hp2] at hspl
    have hcard : (X ^ 2 + 1 : ℝ[X]).roots.card = 2 := by
      rw [← hspl.natDegree_eq_card_roots]
      compute_degree!
    have hne : (X ^ 2 + 1 : ℝ[X]).roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      norm_num at hcard
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
    have hev : (X ^ 2 + 1 : ℝ[X]).eval r = 0 := (mem_roots (by
      intro h0
      have := congrArg (fun P : ℝ[X] ↦ P.eval 0) h0
      norm_num at this)).mp hr
    simp only [eval_add, eval_pow, eval_X, eval_one] at hev
    nlinarith [sq_nonneg r]
  have hdeg : (monicPseudoJacobiPoly (-1) 0 2).natDegree = 2 := by
    rw [hp2]
    compute_degree!
  have hni : ¬ StrictInterlaces (monicPseudoJacobiPoly (-1) 0 2)
      (monicPseudoJacobiPoly (-1) 0 1) := fun h ↦ hns (strictInterlaces_iff _ _ |>.mp h).1
  exact ⟨hp2, hdeg, hns, hni⟩

end Witnesses

end PaperLib.Polynomial

end

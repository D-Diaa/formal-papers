module

public import PaperLib.Combinatorics.SimplePolytope.FaceVector
public import PaperLib.Combinatorics.SimplePolytope.Permutohedron

/-!
# `γ`-Polynomials, Unique `γ`-Expansions, and Gal's Conjecture for Simple Polytopes

The `γ`-basis and unique `γ`-expansion of palindromic polynomials (`gammaBasisPoly`, `gammaExpand`,
`polyGammaCoeff`, `polyGammaPoly`), its identification with `permutohedronGammaPoly` on Eulerian
polynomials `permutohedronEulerianPoly`, the `γ`-vector and `γ`-polynomial of combinatorial simple
polytopes (`CombPolytope.gammaVector`, `CombPolytope.gammaPoly`), combinatorial invariance, product
multiplicativity, standard interval/cube/simplex evaluations, and the canonical open-conjecture
formulation of Gal's nonnegativity conjecture (`CombPolytope.GalConjectureFor`,
`CombPolytope.GalConjecture`) following the `Mathlib` `RiemannHypothesis` /
`PaperLib/CONJECTURES.md` pattern, together with unconditional low-dimensional (`dim ≤ 3`) and
hypercube witnesses and sharp non-flag simplex counterexamples (`γ₁(Δ²) = -1 < 0`).

## Main declarations

- `gammaBasisPoly`, `gammaExpand`, `polyGammaCoeff`, `polyGammaPoly`, `gammaExpand_injective`,
  `gammaExpand_polyGammaPoly_of_palindromic`, `eq_polyGammaPoly_of_gammaExpand_eq`: degree-`n`
  `γ`-basis, expansion map, recursive `γ`-coefficient extraction, and existence/uniqueness of
  `γ`-expansions for palindromic polynomials.
- `gammaExpand_permutohedronGammaPoly`, `polyGammaPoly_permutohedronEulerianPoly`,
  `polyGammaCoeff_permutohedronEulerianPoly`, `coeff_permutohedronEulerianPoly_sub`: bridge to
  permutohedron `γ`-polynomials and Eulerian polynomials from `Permutohedron`.
- `CombPolytope.gammaVector`, `CombPolytope.gammaPoly`,
  `CombPolytope.eq_gammaPoly_of_gammaExpand_eq`,
  `CombPolytope.IsSimpleCombPolytope.gammaExpand_gammaPoly`,
  `CombPolytope.IsSimpleCombPolytope.hPoly_eq_sum_gammaVector`,
  `CombPolytope.IsSimpleCombPolytope.biHPoly_eq_sum_gammaVector`,
  `CombPolytope.IsSimpleCombPolytope.evalBiHPoly_eq_sum_gammaVector`,
  `CombPolytope.IsSimpleCombPolytope.gammaVector_zero`,
  `CombPolytope.IsSimpleCombPolytope.gammaVector_one`,
  `CombPolytope.IsSimpleCombPolytope.eval_neg_one_hPoly_even`,
  `CombPolytope.IsSimpleCombPolytope.eval_neg_one_hPoly_odd`: `γ`-vectors, `γ`-polynomials,
  univariate/bivariate `γ`-decompositions, and low-degree / `t = -1` evaluations.
- `CombPolytope.IsCombEquiv.gammaVector_eq`, `CombPolytope.IsCombEquiv.gammaPoly_eq`,
  `CombPolytope.IsSimpleCombPolytope.gammaPoly_prod`,
  `CombPolytope.IsSimpleCombPolytope.gammaVector_prod_nonneg`,
  `CombPolytope.gammaPoly_intervalCombPolytope`, `CombPolytope.gammaPoly_cubeCombPolytope`,
  `CombPolytope.gammaVector_cubeCombPolytope`, `CombPolytope.gammaVector_simplexCombPolytope_one`,
  `CombPolytope.gammaPoly_simplexCombPolytope_two`,
  `CombPolytope.gammaVector_simplexCombPolytope_two_one`: invariance, product multiplicativity,
  and standard cube/simplex evaluations.
- `CombPolytope.GalConjectureFor`, `CombPolytope.GalConjecture`,
  `CombPolytope.GalConjectureFor.hVector_nonneg`,
  `CombPolytope.GalConjectureFor.charneyDavis_nonneg`,
  `CombPolytope.GalConjecture.galConjectureFor`, `CombPolytope.galConjectureFor_of_dim_le_one`,
  `CombPolytope.galConjectureFor_of_dim_eq_two`, `CombPolytope.galConjectureFor_of_dim_eq_three`,
  `CombPolytope.galConjectureFor_of_dim_le_three`,
  `CombPolytope.galConjectureFor_cubeCombPolytope`,
  `CombPolytope.not_galConjectureFor_simplexCombPolytope_two`,
  `CombPolytope.exists_galConjectureFor_fin_four`,
  `CombPolytope.exists_not_galConjectureFor_fin_four`: canonical Gal conjecture predicate, (under
  standard Lean axioms)
  conditional corollaries, unconditional low-dimensional/cube witnesses, and sharp non-flag
  witnesses.
-/

public section

/-! ### 1. The `γ`-basis and unique `γ`-expansion of univariate polynomials -/

section GammaBasis

open Polynomial

/-- The `i`-th degree-`n` `γ`-basis polynomial `t^i (1 + t)^{n - 2i}` for `2 * i ≤ n` (and `0`
otherwise). -/
noncomputable def gammaBasisPoly (n i : ℕ) : Polynomial ℤ :=
  if 2 * i ≤ n then Polynomial.X ^ i * (1 + Polynomial.X) ^ (n - 2 * i) else 0

/-- Definitional equation for `gammaBasisPoly`. -/
theorem gammaBasisPoly_def (n i : ℕ) :
    gammaBasisPoly n i =
      if 2 * i ≤ n then Polynomial.X ^ i * (1 + Polynomial.X) ^ (n - 2 * i) else 0 := by rfl

/-- Evaluation of `gammaBasisPoly n i` in range `2 * i ≤ n`. -/
theorem gammaBasisPoly_of_le {n i : ℕ} (hi : 2 * i ≤ n) :
    gammaBasisPoly n i = Polynomial.X ^ i * (1 + Polynomial.X) ^ (n - 2 * i) := by
  rw [gammaBasisPoly_def, ite_eq_left hi]

/-- Vanishing of `gammaBasisPoly n i` out of range `n < 2 * i`. -/
theorem gammaBasisPoly_of_gt {n i : ℕ} (hi : n < 2 * i) : gammaBasisPoly n i = 0 := by
  rw [gammaBasisPoly_def, ite_eq_right (not_le.mpr hi)]

/-- Exact coefficient formula for `gammaBasisPoly n i`. -/
theorem coeff_gammaBasisPoly (n i k : ℕ) :
    (gammaBasisPoly n i).coeff k =
      if 2 * i ≤ n ∧ i ≤ k ∧ k ≤ n - i then ((n - 2 * i).choose (k - i) : ℤ) else 0 := by
  by_cases hi : 2 * i ≤ n
  · rw [gammaBasisPoly_of_le hi, Polynomial.coeff_X_pow_mul']
    by_cases hik : i ≤ k
    · rw [ite_eq_left hik, Polynomial.coeff_one_add_X_pow]
      by_cases hkn : k ≤ n - i
      · rw [ite_eq_left ⟨hi, hik, hkn⟩]
      · rw [ite_eq_right (fun h ↦ hkn h.2.2), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · rw [ite_eq_right hik, ite_eq_right (fun h ↦ hik h.2.1)]
  · rw [gammaBasisPoly_of_gt (not_le.mp hi), Polynomial.coeff_zero, ite_eq_right (fun h ↦ hi h.1)]

/-- Every coefficient of `gammaBasisPoly n i` is nonnegative. -/
theorem coeff_gammaBasisPoly_nonneg (n i k : ℕ) : 0 ≤ (gammaBasisPoly n i).coeff k := by
  rw [coeff_gammaBasisPoly]; split_ifs <;> positivity

/-- Every `gammaBasisPoly n i` has `natDegree ≤ n`. -/
theorem natDegree_gammaBasisPoly_le (n i : ℕ) : (gammaBasisPoly n i).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_gammaBasisPoly, ite_eq_right]; intro h; omega

/-- Every `gammaBasisPoly n i` is palindromic of degree `n`. -/
theorem coeff_gammaBasisPoly_sub (n i : ℕ) {k : ℕ} (hk : k ≤ n) :
    (gammaBasisPoly n i).coeff (n - k) = (gammaBasisPoly n i).coeff k := by
  rw [coeff_gammaBasisPoly, coeff_gammaBasisPoly]
  by_cases h : 2 * i ≤ n ∧ i ≤ k ∧ k ≤ n - i
  · rw [ite_eq_left ⟨h.1, by omega, by omega⟩, ite_eq_left h,
      ← Nat.choose_symm (show k - i ≤ n - 2 * i by omega),
      show n - 2 * i - (k - i) = n - k - i by omega]
  · rw [ite_eq_right h, ite_eq_right]; intro h'; exact h ⟨h'.1, by omega, by omega⟩

/-- Homogenization of `gammaBasisPoly n i` in degree `n` equals `(α t)^i (α + t)^{n - 2i}`. -/
theorem homogenizePoly_gammaBasisPoly {n i : ℕ} (hi : 2 * i ≤ n) :
    homogenizePoly n (gammaBasisPoly n i) =
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ i *
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (n - 2 * i) := by
  rw [gammaBasisPoly_of_le hi]
  have hX : ∀ k : ℕ, homogenizePoly (2 * k) ((Polynomial.X : Polynomial ℤ) ^ k) =
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_succ,
        homogenizePoly_mul ((Polynomial.natDegree_X_pow_le k).trans (by omega))
          (Polynomial.natDegree_X_le.trans (by decide)), ih, homogenizePoly_two_X, pow_succ]
  have hdeg1 : ((Polynomial.X : Polynomial ℤ) ^ i).natDegree ≤ 2 * i :=
    (Polynomial.natDegree_X_pow_le i).trans (by omega)
  have hdeg2 : ((1 + Polynomial.X : Polynomial ℤ) ^ (n - 2 * i)).natDegree ≤ n - 2 * i := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have h1 : (1 + Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le 1 Polynomial.X).trans (by simp)
    exact (Nat.mul_le_mul_left _ h1).trans (by omega)
  have hmul := homogenizePoly_mul hdeg1 hdeg2
  rw [Nat.add_sub_of_le hi, hX i, homogenizePoly_one_add_X_pow] at hmul
  exact hmul

/-- Expanding a `γ`-polynomial `g` in the degree-`n` `γ`-basis:
`∑_{i = 0}^{⌊n/2⌋} g_i t^i (1 + t)^{n - 2i}`. -/
noncomputable def gammaExpand (n : ℕ) (g : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n / 2 + 1), Polynomial.C (g.coeff i) * gammaBasisPoly n i

/-- Definitional expansion of `gammaExpand`. -/
theorem gammaExpand_def (n : ℕ) (g : Polynomial ℤ) :
    gammaExpand n g =
      ∑ i ∈ Finset.range (n / 2 + 1), Polynomial.C (g.coeff i) * gammaBasisPoly n i := by rfl

/-- `gammaExpand n` is additive. -/
@[simp, grind =]
theorem gammaExpand_add (n : ℕ) (g₁ g₂ : Polynomial ℤ) :
    gammaExpand n (g₁ + g₂) = gammaExpand n g₁ + gammaExpand n g₂ := by
  simp only [gammaExpand_def, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

/-- `gammaExpand n` preserves subtraction. -/
@[simp, grind =]
theorem gammaExpand_sub (n : ℕ) (g₁ g₂ : Polynomial ℤ) :
    gammaExpand n (g₁ - g₂) = gammaExpand n g₁ - gammaExpand n g₂ := by
  simp only [gammaExpand_def, Polynomial.coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- `gammaExpand n 1 = (1 + X)^n`. -/
@[simp, grind =]
theorem gammaExpand_one (n : ℕ) : gammaExpand n 1 = (1 + Polynomial.X) ^ n := by
  rw [gammaExpand_def, Finset.sum_eq_single 0]
  · simp [gammaBasisPoly_of_le (i := 0) (by omega)]
  · intro i _ hi0; simp [Polynomial.coeff_one, hi0]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- Degree bound for `gammaExpand n g`. -/
theorem natDegree_gammaExpand_le (n : ℕ) (g : Polynomial ℤ) :
    (gammaExpand n g).natDegree ≤ n := by
  rw [gammaExpand_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_gammaBasisPoly_le n i)

/-- Every `gammaExpand n g` is palindromic of degree `n`. -/
theorem coeff_gammaExpand_sub (n : ℕ) (g : Polynomial ℤ) {k : ℕ} (hk : k ≤ n) :
    (gammaExpand n g).coeff (n - k) = (gammaExpand n g).coeff k := by
  simp only [gammaExpand_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_gammaBasisPoly_sub n i hk]

/-- Multiplying a `γ`-polynomial by `X` corresponds to multiplying its expansion by `X` with
degree shifted by `2`. -/
theorem gammaExpand_X_mul {n : ℕ} (hn : 2 ≤ n) (g : Polynomial ℤ) :
    gammaExpand n (Polynomial.X * g) = Polynomial.X * gammaExpand (n - 2) g := by
  rw [gammaExpand_def, gammaExpand_def, Finset.mul_sum,
    show n / 2 + 1 = (n - 2) / 2 + 1 + 1 by omega, Finset.sum_range_succ']
  simp only [Polynomial.coeff_X_mul_zero, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : 2 * i ≤ n - 2 := by have := Finset.mem_range.mp hi; omega
  rw [Polynomial.coeff_X_mul, gammaBasisPoly_of_le (by omega), gammaBasisPoly_of_le hi',
    show n - 2 * (i + 1) = n - 2 - 2 * i by omega, pow_succ]; ring

/-- `gammaExpand` is multiplicative on degree-bounded `γ`-polynomials. -/
theorem gammaExpand_mul {m n : ℕ} {g₁ g₂ : Polynomial ℤ}
    (hg₁ : g₁.natDegree ≤ m / 2) (hg₂ : g₂.natDegree ≤ n / 2) :
    gammaExpand (m + n) (g₁ * g₂) = gammaExpand m g₁ * gammaExpand n g₂ := by
  rw [gammaExpand_def, gammaExpand_def, gammaExpand_def, Finset.sum_mul_sum]
  simp_rw [coeff_mul_eq_sum_range hg₁ hg₂, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have ha' : 2 * a ≤ m := by have := Finset.mem_range.mp ha; omega
  have hb' : 2 * b ≤ n := by have := Finset.mem_range.mp hb; omega
  rw [Finset.sum_eq_single (a + b)]
  · rw [ite_eq_left rfl, map_mul, gammaBasisPoly_of_le (by omega), gammaBasisPoly_of_le ha',
      gammaBasisPoly_of_le hb',
      show m + n - 2 * (a + b) = (m - 2 * a) + (n - 2 * b) by omega, pow_add, pow_add]; ring
  · intro k _ hk; rw [ite_eq_right hk.symm, map_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h

/-- Linear independence of the degree-`n` `γ`-basis: if `g.natDegree ≤ n / 2` and
`gammaExpand n g = 0`, then `g = 0`. -/
theorem eq_zero_of_gammaExpand_eq_zero {n : ℕ} {g : Polynomial ℤ}
    (hg : g.natDegree ≤ n / 2) (h0 : gammaExpand n g = 0) : g = 0 := by
  ext i
  rw [Polynomial.coeff_zero]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i ≤ n / 2
    · have hc := congrArg (fun p ↦ p.coeff i) h0
      rw [gammaExpand_def, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
      have hsingle :
          ∑ j ∈ Finset.range (n / 2 + 1),
            (Polynomial.C (g.coeff j) * gammaBasisPoly n j).coeff i = g.coeff i := by
        rw [Finset.sum_eq_single i]
        · rw [Polynomial.coeff_C_mul, coeff_gammaBasisPoly,
            ite_eq_left ⟨by omega, le_rfl, by omega⟩, Nat.sub_self, Nat.choose_zero_right,
            Nat.cast_one, mul_one]
        · intro j _ hji
          rw [Polynomial.coeff_C_mul]
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · rw [ih j hlt, zero_mul]
          · rw [coeff_gammaBasisPoly, ite_eq_right (fun h ↦ by omega), mul_zero]
        · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
      exact hsingle.symm.trans hc
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Injectivity of `gammaExpand n` on polynomials of degree at most `n / 2`. -/
theorem gammaExpand_injective {n : ℕ} {g₁ g₂ : Polynomial ℤ}
    (hg₁ : g₁.natDegree ≤ n / 2) (hg₂ : g₂.natDegree ≤ n / 2)
    (heq : gammaExpand n g₁ = gammaExpand n g₂) : g₁ = g₂ :=
  sub_eq_zero.mp (eq_zero_of_gammaExpand_eq_zero (n := n)
    ((Polynomial.natDegree_sub_le g₁ g₂).trans (max_le hg₁ hg₂))
    (by rw [gammaExpand_sub, heq, sub_self]))

/-- Recursive extraction of the `i`-th degree-`n` `γ`-coefficient of `p : Polynomial ℤ`. -/
def polyGammaCoeff (n : ℕ) (p : Polynomial ℤ) (i : ℕ) : ℤ :=
  if 2 * i ≤ n then
    p.coeff i - ∑ j : Fin i,
      polyGammaCoeff n p j.1 * (((n - 2 * j.1).choose (i - j.1) : ℕ) : ℤ)
  else 0
termination_by i
decreasing_by exact j.2

/-- Out-of-range vanishing of `polyGammaCoeff`. -/
theorem polyGammaCoeff_eq_zero_of_gt {n : ℕ} (p : Polynomial ℤ) {i : ℕ} (hi : n / 2 < i) :
    polyGammaCoeff n p i = 0 := by
  rw [polyGammaCoeff, ite_eq_right (by omega)]

/-- Triangular recurrence satisfied by `polyGammaCoeff n p i` for `2 * i ≤ n`. -/
theorem polyGammaCoeff_of_le {n : ℕ} (p : Polynomial ℤ) {i : ℕ} (hi : 2 * i ≤ n) :
    polyGammaCoeff n p i =
      p.coeff i - ∑ j ∈ Finset.range i,
        polyGammaCoeff n p j * (((n - 2 * j).choose (i - j) : ℕ) : ℤ) := by
  rw [polyGammaCoeff, ite_eq_left hi,
    Fin.sum_univ_eq_sum_range
      (fun j ↦ polyGammaCoeff n p j * (((n - 2 * j).choose (i - j) : ℕ) : ℤ)) i]

/-- Constant-term evaluation `polyGammaCoeff n p 0 = p.coeff 0`. -/
@[simp, grind =]
theorem polyGammaCoeff_zero (n : ℕ) (p : Polynomial ℤ) :
    polyGammaCoeff n p 0 = p.coeff 0 := by
  rw [polyGammaCoeff_of_le p (Nat.zero_le n)]; simp

/-- Linear-term evaluation `polyGammaCoeff n p 1 = p.coeff 1 - n * p.coeff 0` for `2 ≤ n`. -/
theorem polyGammaCoeff_one {n : ℕ} (p : Polynomial ℤ) (hn : 2 ≤ n) :
    polyGammaCoeff n p 1 = p.coeff 1 - (n : ℤ) * p.coeff 0 := by
  rw [polyGammaCoeff_of_le p hn, Finset.sum_range_one, polyGammaCoeff_zero]
  simp only [mul_zero, Nat.sub_zero, Nat.choose_one_right]; ring

/-- The degree-`n` `γ`-polynomial extracted from `p : Polynomial ℤ`. -/
noncomputable def polyGammaPoly (n : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n / 2 + 1), Polynomial.C (polyGammaCoeff n p i) * Polynomial.X ^ i

/-- Definitional equation for `polyGammaPoly`. -/
theorem polyGammaPoly_def (n : ℕ) (p : Polynomial ℤ) :
    polyGammaPoly n p =
      ∑ i ∈ Finset.range (n / 2 + 1), Polynomial.C (polyGammaCoeff n p i) * Polynomial.X ^ i := by
  rfl

/-- The `i`-th coefficient of `polyGammaPoly n p` equals `polyGammaCoeff n p i`. -/
@[simp, grind =]
theorem coeff_polyGammaPoly (n : ℕ) (p : Polynomial ℤ) (i : ℕ) :
    (polyGammaPoly n p).coeff i = polyGammaCoeff n p i := by
  rw [polyGammaPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ≤ n / 2
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero, polyGammaCoeff_eq_zero_of_gt p (by omega)]
    intro j hj; simp [show i ≠ j by have := Finset.mem_range.mp hj; omega]

/-- `polyGammaPoly n p` has `natDegree ≤ n / 2`. -/
theorem natDegree_polyGammaPoly_le (n : ℕ) (p : Polynomial ℤ) :
    (polyGammaPoly n p).natDegree ≤ n / 2 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coeff_polyGammaPoly, polyGammaCoeff_eq_zero_of_gt p hi]

/-- Every palindromic polynomial `p` of degree `≤ n` equals the `γ`-expansion of
`polyGammaPoly n p`. -/
theorem gammaExpand_polyGammaPoly_of_palindromic {n : ℕ} {p : Polynomial ℤ}
    (hdeg : p.natDegree ≤ n) (hpal : ∀ k ≤ n, p.coeff (n - k) = p.coeff k) :
    gammaExpand n (polyGammaPoly n p) = p := by
  have hlow : ∀ k, 2 * k ≤ n → (gammaExpand n (polyGammaPoly n p)).coeff k = p.coeff k := by
    intro k hk
    rw [gammaExpand_def, Polynomial.finsetSum_coeff]
    have htrunc :
        ∑ j ∈ Finset.range (n / 2 + 1),
            (Polynomial.C ((polyGammaPoly n p).coeff j) * gammaBasisPoly n j).coeff k =
          ∑ j ∈ Finset.range (k + 1),
            polyGammaCoeff n p j * (((n - 2 * j).choose (k - j) : ℕ) : ℤ) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n / 2 + 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Polynomial.coeff_C_mul, coeff_polyGammaPoly, coeff_gammaBasisPoly,
          ite_eq_left ⟨by omega, hjk, by omega⟩]
      · intro j _ hnot
        have hkj : k < j := by by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
        rw [Polynomial.coeff_C_mul, coeff_gammaBasisPoly, ite_eq_right (fun h ↦ by omega), mul_zero]
    rw [htrunc, Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
      polyGammaCoeff_of_le p hk]; ring
  ext k
  by_cases hkn : k ≤ n
  · by_cases h2k : 2 * k ≤ n
    · exact hlow k h2k
    · rw [← coeff_gammaExpand_sub n _ hkn, ← hpal k hkn]; exact hlow (n - k) (by omega)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_gammaExpand_le n _) (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))]

/-- Uniqueness of the `γ`-polynomial: any `g` of degree `≤ n / 2` expanding to `p` equals
`polyGammaPoly n p`. -/
theorem eq_polyGammaPoly_of_gammaExpand_eq {n : ℕ} {g p : Polynomial ℤ}
    (hg : g.natDegree ≤ n / 2) (heq : gammaExpand n g = p) : g = polyGammaPoly n p :=
  gammaExpand_injective hg (natDegree_polyGammaPoly_le n p)
    (by rw [heq, gammaExpand_polyGammaPoly_of_palindromic (heq ▸ natDegree_gammaExpand_le n g)
      (fun k hk ↦ by rw [← heq, coeff_gammaExpand_sub n g hk])])

/-- Bridge to `Permutohedron`: expanding `permutohedronGammaPoly n` in the degree-`n` `γ`-basis
recovers the `(n + 1)`-st Eulerian polynomial `permutohedronEulerianPoly n`. -/
theorem gammaExpand_permutohedronGammaPoly (n : ℕ) :
    gammaExpand n (permutohedronGammaPoly n) = permutohedronEulerianPoly n := by
  rw [gammaExpand_def, ← sum_permutohedronGamma_mul_X_pow_mul_one_add_X_pow n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_permutohedronGammaPoly,
    gammaBasisPoly_of_le (by have := Finset.mem_range.mp hi; omega), mul_assoc]

/-- The extracted degree-`n` `γ`-polynomial of the `(n + 1)`-st Eulerian polynomial
`permutohedronEulerianPoly n` equals `permutohedronGammaPoly n`. -/
@[simp, grind =]
theorem polyGammaPoly_permutohedronEulerianPoly (n : ℕ) :
    polyGammaPoly n (permutohedronEulerianPoly n) = permutohedronGammaPoly n :=
  (eq_polyGammaPoly_of_gammaExpand_eq (natDegree_permutohedronGammaPoly n).le
    (gammaExpand_permutohedronGammaPoly n)).symm

/-- The extracted `i`-th degree-`n` `γ`-coefficient of `permutohedronEulerianPoly n` equals
`permutohedronGamma n i`. -/
@[simp, grind =]
theorem polyGammaCoeff_permutohedronEulerianPoly (n i : ℕ) :
    polyGammaCoeff n (permutohedronEulerianPoly n) i = permutohedronGamma n i := by
  rw [← coeff_polyGammaPoly, polyGammaPoly_permutohedronEulerianPoly, coeff_permutohedronGammaPoly]

/-- Palindromicity of the `(n + 1)`-st Eulerian polynomial `permutohedronEulerianPoly n`. -/
theorem coeff_permutohedronEulerianPoly_sub (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    (permutohedronEulerianPoly n).coeff (n - k) = (permutohedronEulerianPoly n).coeff k := by
  rw [← gammaExpand_permutohedronGammaPoly n]
  exact coeff_gammaExpand_sub n (permutohedronGammaPoly n) hk

end GammaBasis

/-! ### 2. `γ`-vectors and `γ`-polynomials of `CombPolytope` -/

namespace CombPolytope

section GammaPolynomials

open Polynomial

variable {F G : Type*}

/-- The `i`-th `γ`-number `γ_i(P)` of a combinatorial polytope `P`. -/
noncomputable def gammaVector (P : CombPolytope F) (i : ℕ) : ℤ :=
  polyGammaCoeff P.dim P.hPoly i

/-- Definitional equation for `CombPolytope.gammaVector`. -/
theorem gammaVector_def (P : CombPolytope F) (i : ℕ) :
    P.gammaVector i = polyGammaCoeff P.dim P.hPoly i := by rfl

/-- Out-of-range vanishing `P.gammaVector i = 0` for `P.dim / 2 < i`. -/
theorem gammaVector_eq_zero_of_gt (P : CombPolytope F) {i : ℕ} (hi : P.dim / 2 < i) :
    P.gammaVector i = 0 :=
  polyGammaCoeff_eq_zero_of_gt P.hPoly hi

/-- The `γ`-polynomial `γ(P)(τ) = ∑_{i = 0}^{⌊n/2⌋} γ_i(P) τ^i ∈ ℤ[τ]`. -/
noncomputable def gammaPoly (P : CombPolytope F) : Polynomial ℤ :=
  polyGammaPoly P.dim P.hPoly

/-- Definitional equation for `CombPolytope.gammaPoly`. -/
theorem gammaPoly_def (P : CombPolytope F) : P.gammaPoly = polyGammaPoly P.dim P.hPoly := by rfl

/-- Explicit sum representation `γ(P)(τ) = ∑_{i = 0}^{⌊n/2⌋} γ_i(P) τ^i`. -/
theorem gammaPoly_eq_sum_gammaVector (P : CombPolytope F) :
    P.gammaPoly =
      ∑ i ∈ Finset.range (P.dim / 2 + 1), Polynomial.C (P.gammaVector i) * Polynomial.X ^ i := by
  rfl

/-- The `i`-th coefficient of `P.gammaPoly` equals `P.gammaVector i`. -/
@[simp, grind =]
theorem coeff_gammaPoly (P : CombPolytope F) (i : ℕ) : P.gammaPoly.coeff i = P.gammaVector i :=
  coeff_polyGammaPoly P.dim P.hPoly i

/-- Degree bound `P.gammaPoly.natDegree ≤ P.dim / 2`. -/
theorem natDegree_gammaPoly_le (P : CombPolytope F) : P.gammaPoly.natDegree ≤ P.dim / 2 :=
  natDegree_polyGammaPoly_le P.dim P.hPoly

/-- Uniqueness of `P.gammaPoly`: any `g` of degree `≤ P.dim / 2` with `gammaExpand P.dim g =
P.hPoly` equals `P.gammaPoly`. -/
theorem eq_gammaPoly_of_gammaExpand_eq {P : CombPolytope F} {g : Polynomial ℤ}
    (hg : g.natDegree ≤ P.dim / 2) (heq : gammaExpand P.dim g = P.hPoly) : g = P.gammaPoly :=
  eq_polyGammaPoly_of_gammaExpand_eq hg heq

/-- For every simple combinatorial polytope, `gammaExpand P.dim P.gammaPoly = P.hPoly`. -/
theorem IsSimpleCombPolytope.gammaExpand_gammaPoly [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) : gammaExpand P.dim P.gammaPoly = P.hPoly :=
  gammaExpand_polyGammaPoly_of_palindromic (natDegree_hPoly_le P) fun _ hi ↦ by
    rw [coeff_hPoly, coeff_hPoly]; exact hP.hVector_sub_eq hi

/-- Explicit univariate `γ`-expansion of `h(P)(t)`:
`h(P)(t) = ∑_{i = 0}^{⌊n/2⌋} γ_i(P) t^i (1 + t)^{n - 2i}`. -/
theorem IsSimpleCombPolytope.hPoly_eq_sum_gammaVector [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) :
    P.hPoly =
      ∑ i ∈ Finset.range (P.dim / 2 + 1),
        Polynomial.C (P.gammaVector i) * Polynomial.X ^ i *
          (1 + Polynomial.X) ^ (P.dim - 2 * i) := by
  rw [← hP.gammaExpand_gammaPoly, gammaExpand_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_gammaPoly, gammaBasisPoly_of_le (by have := Finset.mem_range.mp hi; omega), mul_assoc]

/-- Explicit bivariate `γ`-expansion of `H(P)(α, t)`:
`H(P)(α, t) = ∑_{i = 0}^{⌊n/2⌋} γ_i(P) (α t)^i (α + t)^{n - 2i}`. -/
theorem IsSimpleCombPolytope.biHPoly_eq_sum_gammaVector [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) :
    P.biHPoly =
      ∑ i ∈ Finset.range (P.dim / 2 + 1),
        MvPolynomial.C (P.gammaVector i) * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ i *
          (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (P.dim - 2 * i) := by
  rw [biHPoly_def, ← hP.gammaExpand_gammaPoly, gammaExpand_def, homogenizePoly_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [homogenizePoly_C_mul, coeff_gammaPoly,
    homogenizePoly_gammaBasisPoly (by have := Finset.mem_range.mp hi; omega), mul_assoc]

/-- Evaluated bivariate `γ`-expansion in any commutative ring `R`:
`H(P)(a, t) = ∑_{i = 0}^{⌊n/2⌋} γ_i(P) (a t)^i (a + t)^{n - 2i}`. -/
theorem IsSimpleCombPolytope.evalBiHPoly_eq_sum_gammaVector [DecidableEq F] {R : Type*}
    [CommRing R] {P : CombPolytope F} (hP : P.IsSimpleCombPolytope) (a t : R) :
    P.evalBiHPoly a t =
      ∑ i ∈ Finset.range (P.dim / 2 + 1),
        (P.gammaVector i : R) * (a * t) ^ i * (a + t) ^ (P.dim - 2 * i) := by
  rw [evalBiHPoly_def, hP.biHPoly_eq_sum_gammaVector, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
  simp

/-- Constant-term `γ`-number `γ_0(P) = 1` for every simple combinatorial polytope. -/
theorem IsSimpleCombPolytope.gammaVector_zero [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) : P.gammaVector 0 = 1 := by
  rw [gammaVector_def, polyGammaCoeff_zero, coeff_hPoly, hP.hVector_zero_eq_one]

/-- Linear `γ`-number in terms of `h_1`: `γ_1(P) = h_1(P) - n` for `2 ≤ P.dim`. -/
theorem IsSimpleCombPolytope.gammaVector_one_eq_hVector_sub [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hd : 2 ≤ P.dim) :
    P.gammaVector 1 = P.hVector 1 - P.dim := by
  rw [gammaVector_def, polyGammaCoeff_one P.hPoly hd, coeff_hPoly, coeff_hPoly,
    hP.hVector_zero_eq_one, mul_one]

/-- Linear `γ`-number in terms of the facet count: `γ_1(P) = f_{n - 1}(P) - 2n` for `2 ≤ P.dim`. -/
theorem IsSimpleCombPolytope.gammaVector_one [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hd : 2 ≤ P.dim) :
    P.gammaVector 1 = (P.fVector (P.dim - 1) : ℤ) - 2 * P.dim := by
  rw [hP.gammaVector_one_eq_hVector_sub hd, hP.hVector_one_eq (by omega)]; ring

/-- Evaluation of `h(P)(-1)` for even-dimensional simple polytopes:
`h(P)(-1) = (-1)^m γ_m(P)` when `P.dim = 2 * m`. -/
theorem IsSimpleCombPolytope.eval_neg_one_hPoly_even [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {m : ℕ} (hm : P.dim = 2 * m) :
    P.hPoly.eval (-1) = (-1 : ℤ) ^ m * P.gammaVector m := by
  rw [hP.hPoly_eq_sum_gammaVector, ← Polynomial.coe_evalRingHom, map_sum, hm,
    show 2 * m / 2 = m by omega, Finset.sum_eq_single m]
  · simp [mul_comm]
  · intro i hi him
    have : i < m := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow (by omega : 2 * m - 2 * i ≠ 0)]
  · exact fun h ↦ absurd (Finset.self_mem_range_succ m) h

/-- Evaluation of `h(P)(-1)` vanishes for every odd-dimensional simple polytope. -/
theorem IsSimpleCombPolytope.eval_neg_one_hPoly_odd [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {m : ℕ} (hm : P.dim = 2 * m + 1) :
    P.hPoly.eval (-1) = 0 := by
  rw [hP.hPoly_eq_sum_gammaVector, ← Polynomial.coe_evalRingHom, map_sum, hm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have : i ≤ m := by have := Finset.mem_range.mp hi; omega
  simp [zero_pow (by omega : 2 * m + 1 - 2 * i ≠ 0)]

/-- Combinatorial equivalence preserves the `γ`-vector. -/
theorem IsCombEquiv.gammaVector_eq {P : CombPolytope F} {Q : CombPolytope G}
    (h : IsCombEquiv P Q) (i : ℕ) : P.gammaVector i = Q.gammaVector i := by
  rw [gammaVector_def, gammaVector_def, h.dim_eq, h.hPoly_eq]

/-- Combinatorial equivalence preserves the `γ`-polynomial. -/
theorem IsCombEquiv.gammaPoly_eq {P : CombPolytope F} {Q : CombPolytope G}
    (h : IsCombEquiv P Q) : P.gammaPoly = Q.gammaPoly := by
  rw [gammaPoly_def, gammaPoly_def, h.dim_eq, h.hPoly_eq]

/-- Product multiplicativity of `γ`-polynomials for simple polytopes:
`γ(P × Q) = γ(P) * γ(Q)`. -/
theorem IsSimpleCombPolytope.gammaPoly_prod [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G}
    (hP : P.IsSimpleCombPolytope) (hQ : Q.IsSimpleCombPolytope) :
    (P.prod Q).gammaPoly = P.gammaPoly * Q.gammaPoly := by
  symm
  refine eq_gammaPoly_of_gammaExpand_eq ?_ ?_
  · rw [dim_prod]
    exact Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add (natDegree_gammaPoly_le P) (natDegree_gammaPoly_le Q)).trans (by omega))
  · rw [dim_prod, gammaExpand_mul (natDegree_gammaPoly_le P) (natDegree_gammaPoly_le Q),
      hP.gammaExpand_gammaPoly, hQ.gammaExpand_gammaPoly,
      hPoly_prod (fun _ h ↦ hP.card_le_dim h) (fun _ h ↦ hQ.card_le_dim h)]

/-- Nonnegativity of `γ`-vectors is preserved under Cartesian products of simple polytopes. -/
theorem IsSimpleCombPolytope.gammaVector_prod_nonneg [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G}
    (hP : P.IsSimpleCombPolytope) (hQ : Q.IsSimpleCombPolytope)
    (hPnn : ∀ i, 0 ≤ P.gammaVector i) (hQnn : ∀ i, 0 ≤ Q.gammaVector i) (k : ℕ) :
    0 ≤ (P.prod Q).gammaVector k := by
  rw [← coeff_gammaPoly, hP.gammaPoly_prod hQ, Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ by
    rw [coeff_gammaPoly, coeff_gammaPoly]; exact mul_nonneg (hPnn p.1) (hQnn p.2)

end GammaPolynomials

/-! ### 3. `γ`-polynomial evaluations for standard intervals, cubes, and simplices -/

section StandardModels

open Polynomial

/-- The `γ`-polynomial of the standard `1`-interval `I¹` is `1`. -/
theorem gammaPoly_intervalCombPolytope : intervalCombPolytope.gammaPoly = 1 := by
  symm
  refine eq_gammaPoly_of_gammaExpand_eq (by simp) ?_
  rw [dim_intervalCombPolytope, gammaExpand_one, pow_one, hPoly_intervalCombPolytope, add_comm]

/-- The `γ`-polynomial of the standard `n`-cube `Iⁿ` is `1`. -/
@[simp, grind =]
theorem gammaPoly_cubeCombPolytope (n : ℕ) : (cubeCombPolytope n).gammaPoly = 1 := by
  symm
  refine eq_gammaPoly_of_gammaExpand_eq (by simp) ?_
  rw [dim_cubeCombPolytope, gammaExpand_one, hPoly_cubeCombPolytope, add_comm]

/-- The `γ`-vector of the standard `n`-cube `Iⁿ` is `1` at `0` and `0` elsewhere. -/
@[simp, grind =]
theorem gammaVector_cubeCombPolytope (n i : ℕ) :
    (cubeCombPolytope n).gammaVector i = if i = 0 then 1 else 0 := by
  rw [← coeff_gammaPoly, gammaPoly_cubeCombPolytope, Polynomial.coeff_one]

/-- For `n = 0`, `γ(Δ⁰) = 1`. -/
@[simp, grind =]
theorem gammaPoly_simplexCombPolytope_zero : (simplexCombPolytope 0).gammaPoly = 1 := by
  symm
  refine eq_gammaPoly_of_gammaExpand_eq (by simp) ?_
  rw [dim_simplexCombPolytope, gammaExpand_one, pow_zero, hPoly_simplexCombPolytope]; simp

/-- For `n = 1`, `γ(Δ¹) = 1`. -/
@[simp, grind =]
theorem gammaPoly_simplexCombPolytope_one : (simplexCombPolytope 1).gammaPoly = 1 := by
  rw [← isCombEquiv_intervalCombPolytope_simplexCombPolytope_one.gammaPoly_eq,
    gammaPoly_intervalCombPolytope]

/-- For every `2 ≤ n`, `γ₁(Δⁿ) = 1 - n < 0`. -/
theorem gammaVector_simplexCombPolytope_one {n : ℕ} (hn : 2 ≤ n) :
    (simplexCombPolytope n).gammaVector 1 = 1 - (n : ℤ) := by
  rw [(isSimpleCombPolytope_simplexCombPolytope n).gammaVector_one_eq_hVector_sub
      (by rwa [dim_simplexCombPolytope]),
    hVector_simplexCombPolytope, ite_eq_left (by omega), dim_simplexCombPolytope]

/-- Explicit `γ`-polynomial of the combinatorial triangle `Δ²`: `γ(Δ²)(τ) = 1 - τ`. -/
theorem gammaPoly_simplexCombPolytope_two :
    (simplexCombPolytope 2).gammaPoly = 1 - Polynomial.X := by
  symm
  refine eq_gammaPoly_of_gammaExpand_eq
    ((Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)) ?_
  rw [dim_simplexCombPolytope, gammaExpand_def, Finset.sum_range_succ, Finset.sum_range_one,
    hPoly_simplexCombPolytope, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [gammaBasisPoly_of_le (by decide : 2 * 0 ≤ 2),
    gammaBasisPoly_of_le (by decide : 2 * 1 ≤ 2), Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X]
  norm_num; ring

/-- Explicit negative witness: `γ₁(Δ²) = -1`. -/
theorem gammaVector_simplexCombPolytope_two_one :
    (simplexCombPolytope 2).gammaVector 1 = -1 := by
  simpa using gammaVector_simplexCombPolytope_one (n := 2) le_rfl

end StandardModels

/-! ### 4. Canonical open conjecture: Gal's nonnegativity conjecture -/

section GalConjecture

variable {F G : Type*}

/-- Object-level Gal nonnegativity property for a combinatorial polytope `P`:
every `γ`-coefficient `γ_i(P)` is nonnegative. -/
def GalConjectureFor (P : CombPolytope F) : Prop :=
  ∀ i : ℕ, 0 ≤ P.gammaVector i

/-- Definitional unfolding of `CombPolytope.GalConjectureFor`. -/
theorem galConjectureFor_def (P : CombPolytope F) :
    P.GalConjectureFor = ∀ i : ℕ, 0 ≤ P.gammaVector i := by rfl

/-- Characterization of `CombPolytope.GalConjectureFor`. -/
@[simp, grind =]
theorem galConjectureFor_iff {P : CombPolytope F} :
    P.GalConjectureFor ↔ ∀ i : ℕ, 0 ≤ P.gammaVector i := Iff.rfl

/-- `GalConjectureFor` is invariant under combinatorial equivalence. -/
theorem GalConjectureFor.of_isCombEquiv {P : CombPolytope F} {Q : CombPolytope G}
    (h : IsCombEquiv P Q) (hP : P.GalConjectureFor) : Q.GalConjectureFor := fun i ↦
  h.gammaVector_eq i ▸ hP i

/-- `GalConjectureFor` is closed under Cartesian products of simple combinatorial polytopes. -/
theorem GalConjectureFor.prod [DecidableEq F] [DecidableEq G]
    {P : CombPolytope F} {Q : CombPolytope G}
    (hP : P.IsSimpleCombPolytope) (hQ : Q.IsSimpleCombPolytope)
    (hPG : P.GalConjectureFor) (hQG : Q.GalConjectureFor) :
    (P.prod Q).GalConjectureFor :=
  hP.gammaVector_prod_nonneg hQ hPG hQG

/-- For a simple combinatorial polytope, `GalConjectureFor` implies nonnegativity of every
`h`-vector entry `h_k(P) ≥ 0`. -/
theorem GalConjectureFor.hVector_nonneg [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hG : P.GalConjectureFor) (k : ℕ) :
    0 ≤ P.hVector k := by
  rw [hVector_def, ← hP.gammaExpand_gammaPoly, gammaExpand_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul, coeff_gammaPoly]
  exact mul_nonneg (hG i) (coeff_gammaBasisPoly_nonneg P.dim i k)

/-- For an even-dimensional simple combinatorial polytope (`P.dim = 2 * m`), `GalConjectureFor`
implies the Charney–Davis inequality `0 ≤ (-1)^m h(P)(-1)`. -/
theorem GalConjectureFor.charneyDavis_nonneg [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hG : P.GalConjectureFor) {m : ℕ} (hm : P.dim = 2 * m) :
    0 ≤ (-1 : ℤ) ^ m * P.hPoly.eval (-1) := by
  rw [hP.eval_neg_one_hPoly_even hm, ← mul_assoc, ← mul_pow]
  simpa using hG m

/-- Every simple combinatorial polytope of dimension `≤ 1` satisfies `GalConjectureFor`. -/
theorem galConjectureFor_of_dim_le_one [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hd : P.dim ≤ 1) : P.GalConjectureFor := fun i ↦ by
  cases i with
  | zero => rw [hP.gammaVector_zero]; exact zero_le_one
  | succ k => rw [gammaVector_eq_zero_of_gt P (by omega)]

private theorem fVector_zero_eq_fVector_one_of_dim_two [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hd : P.dim = 2) : P.fVector 0 = P.fVector 1 := by
  have hev := hPoly_eval_one_eq_fVector_zero P
  rw [hPoly_eq_sum_hVector, hd, Polynomial.eval_finsetSum, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hev
  have hh0 : P.hVector 0 = 1 := hP.gammaVector_zero ▸ by
    rw [gammaVector_def, polyGammaCoeff_zero, coeff_hPoly]
  have hh2 : P.hVector 2 = 1 := hd ▸ hP.hVector_dim_eq_one
  have hh1 : P.hVector 1 = (P.fVector 1 : ℤ) - 2 := by
    have := hP.hVector_one_eq (by omega)
    simpa [hd] using this
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, hh0, hh1, hh2] at hev
  omega

private theorem four_le_fVector_one_of_flag_dim_two [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hflag : P.IsFlagPolytope) (hd : P.dim = 2) :
    4 ≤ P.fVector 1 := by
  have hfin : Finite F := hP.finite
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : P.fVector 1 = Fintype.card F := by
    simpa [hd] using hP.fVector_dim_sub_one_eq_card (by omega)
  rw [hcardF]
  have hdeg2 : ∀ f : F, Fintype.card (FaceFacet P {f}) = 2 := fun f ↦ by
    have hPf := hP.face (hP.singleton_mem f)
    have hdim1 : (P.face {f}).dim = 1 := by rw [dim_face, hd, Finset.card_singleton]
    have h1 := hPf.hVector_one_eq (by omega)
    have h1' : (P.face {f}).hVector 1 = 1 := hdim1 ▸ hPf.hVector_dim_eq_one
    have hfc : (P.face {f}).fVector 0 = Fintype.card (FaceFacet P {f}) := by
      simpa [hdim1, hd] using hPf.fVector_dim_sub_one_eq_card (by omega)
    rw [hdim1, Nat.sub_self, h1', hfc] at h1
    omega
  obtain ⟨τ, -, -, hτcard⟩ := hP.pure hP.empty_mem
  obtain ⟨a, -⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
  obtain ⟨x₁, x₂, hxne⟩ := Fintype.exists_pair_of_one_lt_card (by rw [hdeg2 a]; decide)
  let b : F := x₁.1
  let c : F := x₂.1
  have hab : b ≠ a := fun h ↦ x₁.2.1 (Finset.mem_singleton.mpr h)
  have hac : c ≠ a := fun h ↦ x₂.2.1 (Finset.mem_singleton.mpr h)
  have hbc : b ≠ c := fun h ↦ hxne (Subtype.ext h)
  have hba_mem : ({b, a} : Finset F) ∈ P.nerve := x₁.2.2
  have hca_mem : ({c, a} : Finset F) ∈ P.nerve := x₂.2.2
  have hcard3 : ({a, b, c} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab.symm, hac.symm]
  have h3le : 3 ≤ Fintype.card F := hcard3 ▸ Finset.card_le_univ _
  by_contra hlt
  have hcardEq : Fintype.card F = 3 := by omega
  have huniv : ({a, b, c} : Finset F) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard3, hcardEq])
  obtain ⟨y₁, y₂, hyne⟩ := Fintype.exists_pair_of_one_lt_card (by rw [hdeg2 b]; decide)
  have hy_in : ∀ y : FaceFacet P {b}, y.1 = a ∨ y.1 = c := fun y ↦ by
    have hmem : y.1 ∈ ({a, b, c} : Finset F) := huniv ▸ Finset.mem_univ y.1
    have hne : y.1 ≠ b := fun h ↦ y.2.1 (Finset.mem_singleton.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact Or.inl h
    · exact absurd h hne
    · exact Or.inr h
  have hcb_mem : ({c, b} : Finset F) ∈ P.nerve := by
    rcases hy_in y₁ with h1 | h1
    · rcases hy_in y₂ with h2 | h2
      · exact absurd (Subtype.ext (h1.trans h2.symm)) hyne
      · exact h2 ▸ y₂.2.2
    · exact h1 ▸ y₁.2.2
  have h3mem : ({a, b, c} : Finset F) ∈ P.nerve := by
    refine hflag.mem_of_pairwise (Finset.insert_nonempty a _) fun u v hu hv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · simpa using hP.singleton_mem _
    · rwa [Finset.pair_comm]
    · rwa [Finset.pair_comm]
    · exact hba_mem
    · simpa using hP.singleton_mem _
    · rwa [Finset.pair_comm]
    · exact hca_mem
    · exact hcb_mem
    · simpa using hP.singleton_mem _
  have hle2 := hP.card_le_dim h3mem
  omega

/-- Every flag simple combinatorial `2`-polytope satisfies `GalConjectureFor`. -/
theorem galConjectureFor_of_dim_eq_two [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hflag : P.IsFlagPolytope) (hd : P.dim = 2) :
    P.GalConjectureFor := fun i ↦ by
  match i with
  | 0 => rw [hP.gammaVector_zero]; exact zero_le_one
  | 1 =>
    have h4 := four_le_fVector_one_of_flag_dim_two hP hflag hd
    have hg1 := hP.gammaVector_one (by omega)
    rw [hd] at hg1
    norm_num at hg1
    omega
  | k + 2 => rw [gammaVector_eq_zero_of_gt P (by omega)]

/-- Every flag simple combinatorial `3`-polytope satisfies `GalConjectureFor`. -/
theorem galConjectureFor_of_dim_eq_three [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hflag : P.IsFlagPolytope) (hd : P.dim = 3) :
    P.GalConjectureFor := fun i ↦ by
  match i with
  | 0 => rw [hP.gammaVector_zero]; exact zero_le_one
  | 1 =>
    have hfin : Finite F := hP.finite
    let _ : Fintype F := Fintype.ofFinite F
    have hfacet_eq : ∀ f : F, (P.face {f}).fVector 0 = (P.face {f}).fVector 1 := fun f ↦
      fVector_zero_eq_fVector_one_of_dim_two (hP.face (hP.singleton_mem f))
        (by rw [dim_face, hd, Finset.card_singleton])
    have hfacet_ge4 : ∀ f : F, 4 ≤ (P.face {f}).fVector 1 := fun f ↦
      four_le_fVector_one_of_flag_dim_two (hP.face (hP.singleton_mem f))
        (hflag.face hP.isDownwardClosed (hP.singleton_mem f))
        (by rw [dim_face, hd, Finset.card_singleton])
    have hsum := hP.sum_fPoly_face_singleton
    have hc0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hsum
    have hc1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hsum
    simp only [Polynomial.finsetSum_coeff, coeff_fPoly, Polynomial.coeff_sub,
      ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hd] at hc0 hc1
    have h3f0_eq_2f1 : (3 : ℤ) * (P.fVector 0 : ℤ) = 2 * (P.fVector 1 : ℤ) := by
      have heq : ∑ f : F, ((P.face {f}).fVector 0 : ℤ) = ∑ f : F, ((P.face {f}).fVector 1 : ℤ) :=
        Finset.sum_congr rfl fun f _ ↦ by exact_mod_cast hfacet_eq f
      rw [hc0, hc1] at heq
      push_cast at heq
      linarith
    have heuler : (P.fVector 0 : ℤ) - P.fVector 1 + P.fVector 2 = 2 := by
      have hh0 : P.hPoly.eval 0 = 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_hPoly, hP.hVector_zero_eq_one]
      rw [hPoly_def, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, zero_sub, fPoly_def, hd, Polynomial.eval_finsetSum,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hh0
      have hf3 : P.fVector 3 = 1 := hd ▸ fVector_dim_eq_one hP.empty_mem
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        hf3] at hh0
      norm_num at hh0
      linarith
    have h4f2 : (4 : ℤ) * (P.fVector 2 : ℤ) ≤ 2 * (P.fVector 1 : ℤ) := by
      have hcard : P.fVector 2 = Fintype.card F := by
        simpa [hd] using hP.fVector_dim_sub_one_eq_card (by omega)
      have hle : ∑ _f : F, (4 : ℤ) ≤ ∑ f : F, ((P.face {f}).fVector 1 : ℤ) :=
        Finset.sum_le_sum fun f _ ↦ by exact_mod_cast hfacet_ge4 f
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard, hc1] at hle
      push_cast at hle
      linarith
    have hg1 := hP.gammaVector_one (by omega)
    rw [hd] at hg1
    norm_num at hg1
    omega
  | k + 2 => rw [gammaVector_eq_zero_of_gt P (by omega)]

/-- Unconditional low-dimensional Gal's conjecture: every flag simple combinatorial polytope of
dimension `≤ 3` satisfies `GalConjectureFor`. -/
theorem galConjectureFor_of_dim_le_three [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hflag : P.IsFlagPolytope) (hd : P.dim ≤ 3) :
    P.GalConjectureFor := by
  rcases Nat.lt_or_eq_of_le hd with hlt | h3
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h1 | h2
    · exact galConjectureFor_of_dim_le_one hP (Nat.lt_succ_iff.mp h1)
    · exact galConjectureFor_of_dim_eq_two hP hflag h2
  · exact galConjectureFor_of_dim_eq_three hP hflag h3

/-- Every standard hypercube `Iⁿ` satisfies `GalConjectureFor`. -/
theorem galConjectureFor_cubeCombPolytope (n : ℕ) :
    (cubeCombPolytope n).GalConjectureFor := fun i ↦ by
  rw [gammaVector_cubeCombPolytope]; split_ifs <;> decide

/-- Sharpness of flagness: for every `2 ≤ n`, the non-flag `n`-simplex `Δⁿ` violates
`GalConjectureFor`. -/
theorem not_galConjectureFor_simplexCombPolytope {n : ℕ} (hn : 2 ≤ n) :
    ¬ (simplexCombPolytope n).GalConjectureFor := fun h ↦ by
  have h1 := h 1; rw [gammaVector_simplexCombPolytope_one hn] at h1; omega

/-- Sharp non-flag witness: the combinatorial `2`-simplex `Δ²` violates `GalConjectureFor`
(`γ₁(Δ²) = -1 < 0`). -/
theorem not_galConjectureFor_simplexCombPolytope_two :
    ¬ (simplexCombPolytope 2).GalConjectureFor :=
  not_galConjectureFor_simplexCombPolytope le_rfl

/-- Canonical statement of Gal's nonnegativity conjecture (2005): every flag combinatorial simple
polytope has a nonnegative `γ`-vector. Formalized as an open `Prop` hypothesis following the
`Mathlib` `RiemannHypothesis` pattern. -/
def GalConjecture : Prop :=
  ∀ (F : Type) [Fintype F] [DecidableEq F] (P : CombPolytope F),
    P.IsSimpleCombPolytope → P.IsFlagPolytope → P.GalConjectureFor

/-- Definitional unfolding of `CombPolytope.GalConjecture`. -/
theorem galConjecture_def :
    GalConjecture =
      ∀ (F : Type) [Fintype F] [DecidableEq F] (P : CombPolytope F),
        P.IsSimpleCombPolytope → P.IsFlagPolytope → P.GalConjectureFor := by rfl

/-- Characterization of `CombPolytope.GalConjecture`. -/
@[simp, grind =]
theorem galConjecture_iff :
    GalConjecture ↔
      ∀ (F : Type) [Fintype F] [DecidableEq F] (P : CombPolytope F),
        P.IsSimpleCombPolytope → P.IsFlagPolytope → P.GalConjectureFor := Iff.rfl

/-- Under standard Lean axioms, universe-polymorphic transfer: `GalConjecture` implies
`P.GalConjectureFor` for any
flag combinatorial simple polytope on an arbitrary facet carrier `F : Type*`. -/
theorem GalConjecture.galConjectureFor [DecidableEq F] {P : CombPolytope F}
    (hGal : GalConjecture) (hP : P.IsSimpleCombPolytope) (hflag : P.IsFlagPolytope) :
    P.GalConjectureFor := by
  have hfin : Finite F := hP.finite
  let _ : Fintype F := Fintype.ofFinite F
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  have heq : IsCombEquiv P (P.mapEquiv e) := IsCombEquiv.of_mapEquiv P e
  exact (hGal (Fin (Fintype.card F)) (P.mapEquiv e)
    (heq.isSimpleCombPolytope hP) (heq.isFlagPolytope hflag)).of_isCombEquiv heq.symm

/-- Conditional consequence of Gal's conjecture: every flag simple polytope has nonnegative
`γ`-vector entries. -/
theorem GalConjecture.gammaVector_nonneg [DecidableEq F] {P : CombPolytope F}
    (hGal : GalConjecture) (hP : P.IsSimpleCombPolytope) (hflag : P.IsFlagPolytope) (i : ℕ) :
    0 ≤ P.gammaVector i :=
  hGal.galConjectureFor hP hflag i

/-- Conditional consequence of Gal's conjecture: every flag simple polytope has nonnegative
`h`-vector entries. -/
theorem GalConjecture.hVector_nonneg [DecidableEq F] {P : CombPolytope F}
    (hGal : GalConjecture) (hP : P.IsSimpleCombPolytope) (hflag : P.IsFlagPolytope) (k : ℕ) :
    0 ≤ P.hVector k :=
  (hGal.galConjectureFor hP hflag).hVector_nonneg hP k

/-- Conditional consequence of Gal's conjecture: every even-dimensional flag simple polytope
satisfies the Charney–Davis inequality `0 ≤ (-1)^m h(P)(-1)`. -/
theorem GalConjecture.charneyDavis_nonneg [DecidableEq F] {P : CombPolytope F}
    (hGal : GalConjecture) (hP : P.IsSimpleCombPolytope) (hflag : P.IsFlagPolytope)
    {m : ℕ} (hm : P.dim = 2 * m) :
    0 ≤ (-1 : ℤ) ^ m * P.hPoly.eval (-1) :=
  (hGal.galConjectureFor hP hflag).charneyDavis_nonneg hP hm

/-- Positive `[Nontrivial]` witness: there exists a flag simple polytope on `Fin 4` satisfying
`GalConjectureFor` (a relabeled `2`-cube). -/
theorem exists_galConjectureFor_fin_four :
    ∃ P : CombPolytope (Fin 4),
      P.IsSimpleCombPolytope ∧ P.IsFlagPolytope ∧ P.GalConjectureFor := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  have heq : IsCombEquiv (cubeCombPolytope 2) ((cubeCombPolytope 2).mapEquiv e) :=
    IsCombEquiv.of_mapEquiv _ e
  exact ⟨(cubeCombPolytope 2).mapEquiv e,
    heq.isSimpleCombPolytope (isSimpleCombPolytope_cubeCombPolytope 2),
    heq.isFlagPolytope (isFlagPolytope_cubeCombPolytope 2),
    (galConjectureFor_cubeCombPolytope 2).of_isCombEquiv heq⟩

/-- Negative `[Nontrivial]` witness: there exists a simple polytope on `Fin 4` failing
`GalConjectureFor` (the `3`-simplex `Δ³`). -/
theorem exists_not_galConjectureFor_fin_four :
    ∃ P : CombPolytope (Fin 4),
      P.IsSimpleCombPolytope ∧ ¬ P.GalConjectureFor :=
  ⟨simplexCombPolytope 3, isSimpleCombPolytope_simplexCombPolytope 3,
    not_galConjectureFor_simplexCombPolytope (by decide)⟩

end GalConjecture

end CombPolytope

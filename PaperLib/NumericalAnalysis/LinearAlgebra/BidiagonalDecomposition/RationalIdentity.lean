module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multivariate Rational-Function Identities and Matrix Entry Extension from Real Open Simplices

Reusable algebraic extension theorems showing that multivariate complex polynomials and rational
matrix expressions agreeing on the real open strictly-increasing simplex in `(a, b)^n` agree
globally on the nonvanishing Zariski open locus in `ℂ^n`:

1. **Multivariate polynomial vanishing on real open boxes and strictly increasing simplices**:
   - `PaperLib.NumericalAnalysis.mvPolynomial_eq_zero_of_eval_ofReal_box`: a polynomial
     `P : MvPolynomial (Fin n) ℂ` vanishing at `Complex.ofReal ∘ x` on a nonempty real open box
     `∏ i, (l i, u i)` (`∀ i, l i < u i`) is identically zero.
   - `PaperLib.NumericalAnalysis.mvPolynomial_eq_zero_of_eval_ofReal_increasing_Ioo`:
     specialization to strictly increasing tuples `x : Fin n → ℝ` inside `(a, b)` (`a < b`) via
     disjoint interval subdivision.
2. **Rational-function identity extension**:
   - `PaperLib.NumericalAnalysis.mvPolynomial_cross_mul_eq_of_increasing_Ioo` and
     `PaperLib.NumericalAnalysis.mvPolynomial_div_eq_of_increasing_Ioo`: equality of two rational
     expressions `num₁ / den₁ = num₂ / den₂` (`den₁ ≠ 0`, `den₂ ≠ 0`) on strictly increasing
     tuples in `(a, b)` where denominators are nonzero implies `num₁ * den₂ = num₂ * den₁` and
     extends to all `z : Fin n → ℂ` with `eval z den₁ ≠ 0` and `eval z den₂ ≠ 0`.
3. **Closure of rational functions and rational matrices (`IsRatFamily`, `IsRatMatrix`)**:
   - `PaperLib.NumericalAnalysis.IsRatFamily`: scalar functions `(Fin n → ℂ) → ℂ` represented on
     the nonvanishing locus of a denominator family `S : Finset (MvPolynomial (Fin n) ℂ)` by a
     rational quotient `num / den` (`den ≠ 0`), closed under constants, coordinates, reciprocals of
     nonzero members of `S`, `+`, `-`, `*`, `/`, finite sums/products, and determinants.
   - `PaperLib.NumericalAnalysis.IsRatMatrix`: matrix functions
     `(Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ` with `IsRatFamily S` entries, closed under `0`, `1`,
     constants, `+`, `-`, scalar and matrix multiplication, transpose, submatrices, diagonals, and
     `List.prod`, together with `PaperLib.NumericalAnalysis.isRatMatrix_eq_of_increasing_Ioo`.
4. **Concrete non-vacuous benchmark and sharpness witnesses**:
   - A `2 × 2` symbolic elimination factorization `L(z) * U(z)` with `S = {X 0}` extending from
     `0 < x₀ < x₁ < x₂ < 1` to all `z : Fin 3 → ℂ` with `z 0 ≠ 0` (proven in the `example` in
     section 4).
   - `PaperLib.NumericalAnalysis.mvPolynomial_eq_zero_box_sharp_fin_one`: sharpness showing
     `l i < u i` cannot be weakened to `l i ≤ u i`.

## Main definitions

- `PaperLib.NumericalAnalysis.IsRatFamily`: scalar functions `(Fin n → ℂ) → ℂ` represented by a
  multivariate rational quotient on the common nonvanishing locus of `S`.
- `PaperLib.NumericalAnalysis.IsRatMatrix`: matrix-valued functions whose entries belong to
  `PaperLib.NumericalAnalysis.IsRatFamily S`.

## Main results

- `PaperLib.NumericalAnalysis.mvPolynomial_eq_zero_of_eval_ofReal_box`,
  `PaperLib.NumericalAnalysis.mvPolynomial_eq_zero_of_eval_ofReal_increasing_Ioo`,
  `PaperLib.NumericalAnalysis.mvPolynomial_cross_mul_eq_of_increasing_Ioo`,
  `PaperLib.NumericalAnalysis.mvPolynomial_div_eq_of_increasing_Ioo`.
- `PaperLib.NumericalAnalysis.isRatFamily_def`,
  `PaperLib.NumericalAnalysis.isRatFamily_iff`,
  `PaperLib.NumericalAnalysis.IsRatFamily.mono`,
  `PaperLib.NumericalAnalysis.IsRatFamily.congr`,
  `PaperLib.NumericalAnalysis.isRatFamily_const`,
  `PaperLib.NumericalAnalysis.isRatFamily_coord`,
  `PaperLib.NumericalAnalysis.isRatFamily_eval`,
  `PaperLib.NumericalAnalysis.isRatFamily_of_mem`,
  `PaperLib.NumericalAnalysis.IsRatFamily.neg`,
  `PaperLib.NumericalAnalysis.IsRatFamily.add`,
  `PaperLib.NumericalAnalysis.IsRatFamily.sub`,
  `PaperLib.NumericalAnalysis.IsRatFamily.mul`,
  `PaperLib.NumericalAnalysis.IsRatFamily.pow`,
  `PaperLib.NumericalAnalysis.isRatFamily_sum`,
  `PaperLib.NumericalAnalysis.isRatFamily_prod`,
  `PaperLib.NumericalAnalysis.IsRatFamily.inv`,
  `PaperLib.NumericalAnalysis.IsRatFamily.div`,
  `PaperLib.NumericalAnalysis.IsRatFamily.eq_of_increasing_Ioo`.
- `PaperLib.NumericalAnalysis.isRatMatrix_def`,
  `PaperLib.NumericalAnalysis.isRatMatrix_iff`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.mono`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.congr`,
  `PaperLib.NumericalAnalysis.isRatMatrix_const`,
  `PaperLib.NumericalAnalysis.isRatMatrix_zero`,
  `PaperLib.NumericalAnalysis.isRatMatrix_one`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.neg`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.add`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.sub`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.smul`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.mul`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.pow`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.transpose`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.submatrix`,
  `PaperLib.NumericalAnalysis.isRatMatrix_diagonal`,
  `PaperLib.NumericalAnalysis.IsRatMatrix.det`,
  `PaperLib.NumericalAnalysis.isRatMatrix_list_prod`,
  `PaperLib.NumericalAnalysis.isRatMatrix_ofFn_prod`,
  `PaperLib.NumericalAnalysis.isRatMatrix_eq_of_increasing_Ioo`.
- `PaperLib.NumericalAnalysis.mvPolynomial_eq_zero_box_sharp_fin_one`.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, Philadelphia, PA,
  2013.
* J. W. Demmel and P. Koev, *The accurate and efficient solution of a totally positive generalized
  Vandermonde linear system*, SIAM J. Matrix Anal. Appl. (2005),
  `doi:10.1137/s0895479804440335`.
* P. Koev, *Accurate computations with totally nonnegative matrices*, SIAM J. Matrix Anal. Appl.
  (2007), `doi:10.1137/04061903x`.
* A. Marco, J.-J. Martínez, and J. M. Peña, *Accurate bidiagonal decomposition of totally
  positive Cauchy–Vandermonde matrices and applications*, Linear Algebra Appl. (2016),
  `doi:10.1016/j.laa.2016.12.003`.
-/

public section

namespace PaperLib.NumericalAnalysis

/-! ### 1. Multivariate Polynomial Vanishing on Real Open Boxes and Increasing Simplices -/

section PolynomialVanishing

/-- A multivariate complex polynomial vanishing on the real image of a nonempty open box
`∏ i, Set.Ioo (l i) (u i)` (`∀ i, l i < u i`) is identically zero. -/
theorem mvPolynomial_eq_zero_of_eval_ofReal_box {n : ℕ}
    {P : MvPolynomial (Fin n) ℂ} {l u : Fin n → ℝ}
    (hlu : ∀ i, l i < u i)
    (hP : ∀ x : Fin n → ℝ, (∀ i, l i < x i ∧ x i < u i) →
      MvPolynomial.eval (Complex.ofReal ∘ x) P = 0) :
    P = 0 := by
  let s : Fin n → Set ℂ := fun i ↦ Complex.ofReal '' Set.Ioo (l i) (u i)
  have hs : ∀ i, (s i).Infinite := fun i ↦
    (Set.Ioo_infinite (hlu i)).image Complex.ofReal_injective.injOn
  refine MvPolynomial.funext_set s hs (q := 0) fun z hz ↦ ?_
  choose x hx using fun i ↦ hz i trivial
  have hxe : Complex.ofReal ∘ x = z := funext fun i ↦ (hx i).2
  rw [← hxe, map_zero]
  exact hP x fun i ↦ (hx i).1

/-- A multivariate complex polynomial vanishing on all strictly increasing real tuples
`x : Fin n → ℝ` lying in `(a, b)` (`a < b`) is identically zero. -/
theorem mvPolynomial_eq_zero_of_eval_ofReal_increasing_Ioo {n : ℕ}
    {P : MvPolynomial (Fin n) ℂ} {a b : ℝ} (hab : a < b)
    (hP : ∀ x : Fin n → ℝ, StrictMono x → (∀ i, a < x i ∧ x i < b) →
      MvPolynomial.eval (Complex.ofReal ∘ x) P = 0) :
    P = 0 := by
  let l : Fin n → ℝ := fun i ↦ a + (b - a) * (i : ℝ) / n
  let u : Fin n → ℝ := fun i ↦ a + (b - a) * ((i : ℝ) + 1) / n
  have hlu : ∀ i : Fin n, l i < u i := by
    intro i
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
    have _hba : 0 < b - a := sub_pos.mpr hab
    have hnum : (b - a) * (i : ℝ) < (b - a) * ((i : ℝ) + 1) := by nlinarith
    have hdiv : (b - a) * (i : ℝ) / n < (b - a) * ((i : ℝ) + 1) / n :=
      div_lt_div_of_pos_right hnum hn
    dsimp only [l, u]
    linarith
  refine mvPolynomial_eq_zero_of_eval_ofReal_box hlu fun x hx ↦ hP x ?_ ?_
  · intro i j hij
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hij_nat : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    have hij_real : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij_nat
    have hmul : (b - a) * ((i : ℝ) + 1) ≤ (b - a) * (j : ℝ) :=
      mul_le_mul_of_nonneg_left hij_real hba.le
    have hdiv : (b - a) * ((i : ℝ) + 1) / n ≤ (b - a) * (j : ℝ) / n :=
      div_le_div_of_nonneg_right hmul hn.le
    have hui : x i < u i := (hx i).2
    have hlj : l j < x j := (hx j).1
    have hul : u i ≤ l j := by
      dsimp only [u, l]
      linarith
    exact hui.trans (hul.trans_lt hlj)
  · intro i
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hi_le : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have ha_le : a ≤ l i := by
      dsimp only [l]
      have : 0 ≤ (b - a) * (i : ℝ) / n := by positivity
      linarith
    have hu_le : u i ≤ b := by
      dsimp only [u]
      have hmul : (b - a) * ((i : ℝ) + 1) ≤ (b - a) * n :=
        mul_le_mul_of_nonneg_left hi_le hba.le
      have hdiv : (b - a) * ((i : ℝ) + 1) / n ≤ (b - a) * n / n :=
        div_le_div_of_nonneg_right hmul hn.le
      have hcancel : (b - a) * (n : ℝ) / n = b - a := mul_div_cancel_right₀ _ hn.ne'
      linarith
    exact ⟨ha_le.trans_lt (hx i).1, (hx i).2.trans_le hu_le⟩

end PolynomialVanishing

/-! ### 2. Rational-Function Identity Extension to `ℂ^n` -/

section RationalExtension

/-- If two rational expressions `num₁ / den₁` and `num₂ / den₂` (`den₁ ≠ 0`, `den₂ ≠ 0`) agree on
all strictly increasing real tuples in `(a, b)` (`a < b`) where both denominators are nonzero, then
`num₁ * den₂ = num₂ * den₁` in `MvPolynomial (Fin n) ℂ`. -/
theorem mvPolynomial_cross_mul_eq_of_increasing_Ioo {n : ℕ} {a b : ℝ}
    {num₁ den₁ num₂ den₂ : MvPolynomial (Fin n) ℂ}
    (hab : a < b) (hden₁ : den₁ ≠ 0) (hden₂ : den₂ ≠ 0)
    (heq : ∀ x : Fin n → ℝ, StrictMono x → (∀ i, a < x i ∧ x i < b) →
      MvPolynomial.eval (Complex.ofReal ∘ x) den₁ ≠ 0 →
      MvPolynomial.eval (Complex.ofReal ∘ x) den₂ ≠ 0 →
      MvPolynomial.eval (Complex.ofReal ∘ x) num₁ /
          MvPolynomial.eval (Complex.ofReal ∘ x) den₁ =
        MvPolynomial.eval (Complex.ofReal ∘ x) num₂ /
          MvPolynomial.eval (Complex.ofReal ∘ x) den₂) :
    num₁ * den₂ = num₂ * den₁ := by
  let Q : MvPolynomial (Fin n) ℂ := (num₁ * den₂ - num₂ * den₁) * den₁ * den₂
  have hQ : Q = 0 := by
    refine mvPolynomial_eq_zero_of_eval_ofReal_increasing_Ioo hab fun x hx hbox ↦ ?_
    dsimp only [Q]
    simp only [map_mul, map_sub]
    by_cases h1 : MvPolynomial.eval (Complex.ofReal ∘ x) den₁ = 0
    · simp [h1]
    · by_cases h2 : MvPolynomial.eval (Complex.ofReal ∘ x) den₂ = 0
      · simp [h2]
      · have hdiv := heq x hx hbox h1 h2
        have hcross :
            MvPolynomial.eval (Complex.ofReal ∘ x) num₁ *
                MvPolynomial.eval (Complex.ofReal ∘ x) den₂ =
              MvPolynomial.eval (Complex.ofReal ∘ x) num₂ *
                MvPolynomial.eval (Complex.ofReal ∘ x) den₁ :=
          (div_eq_div_iff h1 h2).mp hdiv
        rw [hcross, sub_self, zero_mul, zero_mul]
  have hsub : num₁ * den₂ - num₂ * den₁ = 0 := by
    rcases mul_eq_zero.mp hQ with h12 | h2
    · exact (mul_eq_zero.mp h12).resolve_right hden₁
    · exact absurd h2 hden₂
  exact sub_eq_zero.mp hsub

/-- If two rational expressions `num₁ / den₁` and `num₂ / den₂` (`den₁ ≠ 0`, `den₂ ≠ 0`) agree on
all strictly increasing real tuples in `(a, b)` (`a < b`) where both denominators are nonzero, then
they agree at every `z : Fin n → ℂ` where both denominators are nonzero. -/
theorem mvPolynomial_div_eq_of_increasing_Ioo {n : ℕ} {a b : ℝ}
    {num₁ den₁ num₂ den₂ : MvPolynomial (Fin n) ℂ}
    (hab : a < b) (hden₁ : den₁ ≠ 0) (hden₂ : den₂ ≠ 0)
    (heq : ∀ x : Fin n → ℝ, StrictMono x → (∀ i, a < x i ∧ x i < b) →
      MvPolynomial.eval (Complex.ofReal ∘ x) den₁ ≠ 0 →
      MvPolynomial.eval (Complex.ofReal ∘ x) den₂ ≠ 0 →
      MvPolynomial.eval (Complex.ofReal ∘ x) num₁ /
          MvPolynomial.eval (Complex.ofReal ∘ x) den₁ =
        MvPolynomial.eval (Complex.ofReal ∘ x) num₂ /
          MvPolynomial.eval (Complex.ofReal ∘ x) den₂) :
    ∀ z : Fin n → ℂ,
      MvPolynomial.eval z den₁ ≠ 0 → MvPolynomial.eval z den₂ ≠ 0 →
      MvPolynomial.eval z num₁ / MvPolynomial.eval z den₁ =
        MvPolynomial.eval z num₂ / MvPolynomial.eval z den₂ := by
  have hcross := mvPolynomial_cross_mul_eq_of_increasing_Ioo hab hden₁ hden₂ heq
  intro z hz₁ hz₂
  refine (div_eq_div_iff hz₁ hz₂).mpr ?_
  have heval := congrArg (MvPolynomial.eval z) hcross
  simpa only [map_mul] using heval

end RationalExtension

/-! ### 3. Rational Function Families and Rational Matrix Closure -/

section RatFamily

/-- A function `f : (Fin n → ℂ) → ℂ` belongs to the rational family `IsRatFamily S` relative to
a finite denominator set `S : Finset (MvPolynomial (Fin n) ℂ)` if there exist multivariate
polynomials `num den` with `den ≠ 0` such that at every `z : Fin n → ℂ` where all polynomials in
`S` are nonzero, `eval z den ≠ 0` and `f z = eval z num / eval z den`. -/
def IsRatFamily {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ))
    (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ num den : MvPolynomial (Fin n) ℂ, den ≠ 0 ∧
    ∀ z, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) →
      MvPolynomial.eval z den ≠ 0 ∧ f z = MvPolynomial.eval z num / MvPolynomial.eval z den

/-- Definitional unfolding lemma for `PaperLib.NumericalAnalysis.IsRatFamily`. -/
theorem isRatFamily_def {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ))
    (f : (Fin n → ℂ) → ℂ) :
    IsRatFamily S f =
      (∃ num den : MvPolynomial (Fin n) ℂ, den ≠ 0 ∧
        ∀ z, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) →
          MvPolynomial.eval z den ≠ 0 ∧
            f z = MvPolynomial.eval z num / MvPolynomial.eval z den) := by
  rfl

/-- Characterization of `PaperLib.NumericalAnalysis.IsRatFamily`. -/
@[grind =]
theorem isRatFamily_iff {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {f : (Fin n → ℂ) → ℂ} :
    IsRatFamily S f ↔
      ∃ num den : MvPolynomial (Fin n) ℂ, den ≠ 0 ∧
        ∀ z, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) →
          MvPolynomial.eval z den ≠ 0 ∧ f z = MvPolynomial.eval z num / MvPolynomial.eval z den :=
  Iff.rfl

/-- Monotonicity of `IsRatFamily` under enlargement of the denominator set `S`. -/
theorem IsRatFamily.mono {n : ℕ} {S T : Finset (MvPolynomial (Fin n) ℂ)}
    {f : (Fin n → ℂ) → ℂ} (hST : S ⊆ T) (hf : IsRatFamily S f) :
    IsRatFamily T f := by
  rcases hf with ⟨num, den, hden, h⟩
  exact ⟨num, den, hden, fun z hz ↦ h z fun d hd ↦ hz d (hST hd)⟩

/-- Congruence of `IsRatFamily` on the locus where every `d ∈ S` is nonzero. -/
theorem IsRatFamily.congr {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {f g : (Fin n → ℂ) → ℂ} (hf : IsRatFamily S f)
    (heq : ∀ z, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) → f z = g z) :
    IsRatFamily S g := by
  rcases hf with ⟨num, den, hden, h⟩
  refine ⟨num, den, hden, fun z hz ↦ ?_⟩
  obtain ⟨hdz, hfz⟩ := h z hz
  exact ⟨hdz, (heq z hz).symm.trans hfz⟩

/-- Every finite family of nonzero multivariate complex polynomials admits a common nonvanishing
point in `ℂ^n`. -/
private theorem exists_eval_ne_zero_of_forall_ne_zero {n : ℕ}
    {S : Finset (MvPolynomial (Fin n) ℂ)} (hS : ∀ d ∈ S, d ≠ 0) :
    ∃ z : Fin n → ℂ, ∀ d ∈ S, MvPolynomial.eval z d ≠ 0 := by
  have hprod : (∏ d ∈ S, d) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
  by_contra h
  push Not at h
  have hzero : ∀ x : Fin n → ℝ, (∀ i : Fin n, (0 : ℝ) < x i ∧ x i < 1) →
      MvPolynomial.eval (Complex.ofReal ∘ x) (∏ d ∈ S, d) = 0 := by
    intro x _
    obtain ⟨d, hd, hdz⟩ := h (Complex.ofReal ∘ x)
    rw [map_prod]
    exact Finset.prod_eq_zero hd hdz
  exact hprod (mvPolynomial_eq_zero_of_eval_ofReal_box (fun _ ↦ zero_lt_one' ℝ) hzero)

/-- Constant functions belong to `IsRatFamily S`. -/
theorem isRatFamily_const {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ)) (c : ℂ) :
    IsRatFamily S (fun _ ↦ c) := by
  refine ⟨MvPolynomial.C c, 1, one_ne_zero, fun z _ ↦ ?_⟩
  simp

/-- Coordinate projections `z ↦ z i` belong to `IsRatFamily S`. -/
theorem isRatFamily_coord {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ)) (i : Fin n) :
    IsRatFamily S (fun z ↦ z i) := by
  refine ⟨MvPolynomial.X i, 1, one_ne_zero, fun z _ ↦ ?_⟩
  simp

/-- Polynomial evaluation `z ↦ MvPolynomial.eval z p` belongs to `IsRatFamily S`. -/
theorem isRatFamily_eval {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ))
    (p : MvPolynomial (Fin n) ℂ) :
    IsRatFamily S (fun z ↦ MvPolynomial.eval z p) := by
  refine ⟨p, 1, one_ne_zero, fun z _ ↦ ?_⟩
  simp

/-- The reciprocal `z ↦ (eval z d)⁻¹` of any nonzero member `d ∈ S` belongs to `IsRatFamily S`. -/
theorem isRatFamily_of_mem {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {d : MvPolynomial (Fin n) ℂ} (hd : d ∈ S) (h0 : d ≠ 0) :
    IsRatFamily S (fun z ↦ (MvPolynomial.eval z d)⁻¹) := by
  refine ⟨1, d, h0, fun z hz ↦ ⟨hz d hd, ?_⟩⟩
  rw [map_one, one_div]

/-- Negation preserves `IsRatFamily S`. -/
theorem IsRatFamily.neg {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {f : (Fin n → ℂ) → ℂ} (hf : IsRatFamily S f) :
    IsRatFamily S (fun z ↦ -f z) := by
  rcases hf with ⟨num, den, hden, h⟩
  refine ⟨-num, den, hden, fun z hz ↦ ?_⟩
  obtain ⟨hdz, hfz⟩ := h z hz
  exact ⟨hdz, by simp [hfz, neg_div]⟩

/-- Addition preserves `IsRatFamily S`. -/
theorem IsRatFamily.add {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {f g : (Fin n → ℂ) → ℂ} (hf : IsRatFamily S f) (hg : IsRatFamily S g) :
    IsRatFamily S (fun z ↦ f z + g z) := by
  rcases hf with ⟨nf, df, hdf, hf'⟩
  rcases hg with ⟨ng, dg, hdg, hg'⟩
  refine ⟨nf * dg + ng * df, df * dg, mul_ne_zero hdf hdg, fun z hz ↦ ?_⟩
  obtain ⟨hdfz, hfz⟩ := hf' z hz
  obtain ⟨hdgz, hgz⟩ := hg' z hz
  refine ⟨by simp [hdfz, hdgz], ?_⟩
  simp only [map_add, map_mul, hfz, hgz]
  field_simp [hdfz, hdgz]

/-- Subtraction preserves `IsRatFamily S`. -/
theorem IsRatFamily.sub {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {f g : (Fin n → ℂ) → ℂ} (hf : IsRatFamily S f) (hg : IsRatFamily S g) :
    IsRatFamily S (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Multiplication preserves `IsRatFamily S`. -/
theorem IsRatFamily.mul {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {f g : (Fin n → ℂ) → ℂ} (hf : IsRatFamily S f) (hg : IsRatFamily S g) :
    IsRatFamily S (fun z ↦ f z * g z) := by
  rcases hf with ⟨nf, df, hdf, hf'⟩
  rcases hg with ⟨ng, dg, hdg, hg'⟩
  refine ⟨nf * ng, df * dg, mul_ne_zero hdf hdg, fun z hz ↦ ?_⟩
  obtain ⟨hdfz, hfz⟩ := hf' z hz
  obtain ⟨hdgz, hgz⟩ := hg' z hz
  refine ⟨by simp [hdfz, hdgz], ?_⟩
  simp only [map_mul, hfz, hgz]
  ring

/-- Natural-number powers preserve `IsRatFamily S`. -/
theorem IsRatFamily.pow {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {f : (Fin n → ℂ) → ℂ} (hf : IsRatFamily S f) (k : ℕ) :
    IsRatFamily S (fun z ↦ (f z) ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero] using isRatFamily_const S 1
  | succ k ih =>
    simpa only [pow_succ] using ih.mul hf

/-- Finite sums of `IsRatFamily S` functions remain in `IsRatFamily S`. -/
theorem isRatFamily_sum {n : ℕ} {ι : Type*} (S : Finset (MvPolynomial (Fin n) ℂ))
    (t : Finset ι) (f : ι → (Fin n → ℂ) → ℂ)
    (hf : ∀ i ∈ t, IsRatFamily S (f i)) :
    IsRatFamily S (fun z ↦ ∑ i ∈ t, f i z) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isRatFamily_const S 0
  | @insert a s has ih =>
    have ha : IsRatFamily S (f a) := hf a (Finset.mem_insert_self a s)
    have hs : IsRatFamily S (fun z ↦ ∑ i ∈ s, f i z) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert has] using ha.add hs

/-- Finite products of `IsRatFamily S` functions remain in `IsRatFamily S`. -/
theorem isRatFamily_prod {n : ℕ} {ι : Type*} (S : Finset (MvPolynomial (Fin n) ℂ))
    (t : Finset ι) (f : ι → (Fin n → ℂ) → ℂ)
    (hf : ∀ i ∈ t, IsRatFamily S (f i)) :
    IsRatFamily S (fun z ↦ ∏ i ∈ t, f i z) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using isRatFamily_const S 1
  | @insert a s has ih =>
    have ha : IsRatFamily S (f a) := hf a (Finset.mem_insert_self a s)
    have hs : IsRatFamily S (fun z ↦ ∏ i ∈ s, f i z) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert has] using ha.mul hs

/-- Reciprocals preserve `IsRatFamily S` when `S` consists of nonzero polynomials and the
function does not vanish on the common nonvanishing locus of `S`. -/
theorem IsRatFamily.inv {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    (hS : ∀ d ∈ S, d ≠ 0) {g : (Fin n → ℂ) → ℂ} (hg : IsRatFamily S g)
    (hg0 : ∀ z, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) → g z ≠ 0) :
    IsRatFamily S (fun z ↦ (g z)⁻¹) := by
  rcases hg with ⟨ng, dg, _, hg'⟩
  obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero_of_forall_ne_zero hS
  obtain ⟨_, hgz₀⟩ := hg' z₀ hz₀
  have hng : ng ≠ 0 := by
    intro hzero
    apply hg0 z₀ hz₀
    rw [hgz₀, hzero, map_zero, zero_div]
  refine ⟨dg, ng, hng, fun z hz ↦ ?_⟩
  obtain ⟨_, hgz⟩ := hg' z hz
  have hngz : MvPolynomial.eval z ng ≠ 0 := by
    intro hzero
    apply hg0 z hz
    rw [hgz, hzero, zero_div]
  refine ⟨hngz, ?_⟩
  dsimp only
  rw [hgz, inv_div]

/-- Division preserves `IsRatFamily S` when `S` consists of nonzero polynomials and the
denominator function does not vanish on the common nonvanishing locus of `S`. -/
theorem IsRatFamily.div {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    (hS : ∀ d ∈ S, d ≠ 0) {f g : (Fin n → ℂ) → ℂ}
    (hf : IsRatFamily S f) (hg : IsRatFamily S g)
    (hg0 : ∀ z, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) → g z ≠ 0) :
    IsRatFamily S (fun z ↦ f z / g z) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hS hg0)

/-- Two `IsRatFamily S` functions (`∀ d ∈ S, d ≠ 0`) that agree on strictly increasing real
tuples in `(a, b)` (`a < b`) outside the zero set of `S` agree on the entire nonvanishing locus
of `S` in `ℂ^n`. -/
theorem IsRatFamily.eq_of_increasing_Ioo {n : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    (hS : ∀ d ∈ S, d ≠ 0) {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (hf₁ : IsRatFamily S f₁) (hf₂ : IsRatFamily S f₂) {a b : ℝ} (hab : a < b)
    (heq : ∀ x : Fin n → ℝ, StrictMono x → (∀ i, a < x i ∧ x i < b) →
      (∀ d ∈ S, MvPolynomial.eval (Complex.ofReal ∘ x) d ≠ 0) →
      f₁ (Complex.ofReal ∘ x) = f₂ (Complex.ofReal ∘ x)) :
    ∀ z : Fin n → ℂ, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) → f₁ z = f₂ z := by
  rcases hf₁ with ⟨n₁, d₁, hd₁, h₁⟩
  rcases hf₂ with ⟨n₂, d₂, hd₂, h₂⟩
  let P_S : MvPolynomial (Fin n) ℂ := ∏ d ∈ S, d
  have hPS : P_S ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
  let Q : MvPolynomial (Fin n) ℂ := (n₁ * d₂ - n₂ * d₁) * d₁ * d₂ * P_S
  have hQ : Q = 0 := by
    refine mvPolynomial_eq_zero_of_eval_ofReal_increasing_Ioo hab fun x hx hbox ↦ ?_
    dsimp only [Q]
    simp only [map_mul, map_sub]
    by_cases hdx : ∀ d ∈ S, MvPolynomial.eval (Complex.ofReal ∘ x) d ≠ 0
    · obtain ⟨hd₁x, hf₁x⟩ := h₁ (Complex.ofReal ∘ x) hdx
      obtain ⟨hd₂x, hf₂x⟩ := h₂ (Complex.ofReal ∘ x) hdx
      have hdiv : MvPolynomial.eval (Complex.ofReal ∘ x) n₁ /
            MvPolynomial.eval (Complex.ofReal ∘ x) d₁ =
          MvPolynomial.eval (Complex.ofReal ∘ x) n₂ /
            MvPolynomial.eval (Complex.ofReal ∘ x) d₂ := by
        rw [← hf₁x, ← hf₂x]
        exact heq x hx hbox hdx
      have hcross :
          MvPolynomial.eval (Complex.ofReal ∘ x) n₁ *
              MvPolynomial.eval (Complex.ofReal ∘ x) d₂ =
            MvPolynomial.eval (Complex.ofReal ∘ x) n₂ *
              MvPolynomial.eval (Complex.ofReal ∘ x) d₁ :=
        (div_eq_div_iff hd₁x hd₂x).mp hdiv
      rw [hcross, sub_self, zero_mul, zero_mul, zero_mul]
    · push Not at hdx
      obtain ⟨d, hdS, hd0⟩ := hdx
      have hPS0 : MvPolynomial.eval (Complex.ofReal ∘ x) P_S = 0 := by
        dsimp only [P_S]
        rw [map_prod]
        exact Finset.prod_eq_zero hdS hd0
      rw [hPS0, mul_zero]
  have hcross : n₁ * d₂ = n₂ * d₁ := by
    have hsub : n₁ * d₂ - n₂ * d₁ = 0 := by
      rcases mul_eq_zero.mp hQ with h12 | hps
      · rcases mul_eq_zero.mp h12 with h1 | hd₂0
        · exact (mul_eq_zero.mp h1).resolve_right hd₁
        · exact absurd hd₂0 hd₂
      · exact absurd hps hPS
    exact sub_eq_zero.mp hsub
  intro z hz
  obtain ⟨hd₁z, hf₁z⟩ := h₁ z hz
  obtain ⟨hd₂z, hf₂z⟩ := h₂ z hz
  rw [hf₁z, hf₂z]
  refine (div_eq_div_iff hd₁z hd₂z).mpr ?_
  have heval := congrArg (MvPolynomial.eval z) hcross
  simpa only [map_mul] using heval

end RatFamily

section RatMatrix

/-- A matrix-valued function `M : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ` belongs to
`IsRatMatrix S` if each entry function `z ↦ M z i j` belongs to `IsRatFamily S`. -/
def IsRatMatrix {n m k : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ))
    (M : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ) : Prop :=
  ∀ i j, IsRatFamily S (fun z ↦ M z i j)

/-- Definitional unfolding lemma for `PaperLib.NumericalAnalysis.IsRatMatrix`. -/
theorem isRatMatrix_def {n m k : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ))
    (M : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ) :
    IsRatMatrix S M = (∀ i j, IsRatFamily S (fun z ↦ M z i j)) := by
  rfl

/-- Characterization of `PaperLib.NumericalAnalysis.IsRatMatrix`. -/
@[grind =]
theorem isRatMatrix_iff {n m k : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {M : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ} :
    IsRatMatrix S M ↔ ∀ i j, IsRatFamily S (fun z ↦ M z i j) := Iff.rfl

/-- Monotonicity of `IsRatMatrix` under enlargement of `S`. -/
theorem IsRatMatrix.mono {n m k : ℕ} {S T : Finset (MvPolynomial (Fin n) ℂ)}
    {M : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ}
    (hST : S ⊆ T) (hM : IsRatMatrix S M) :
    IsRatMatrix T M :=
  fun i j ↦ (hM i j).mono hST

/-- Congruence of `IsRatMatrix` on the locus where every `d ∈ S` is nonzero. -/
theorem IsRatMatrix.congr {n m k : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {M₁ M₂ : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ}
    (hM₁ : IsRatMatrix S M₁)
    (heq : ∀ z, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) → M₁ z = M₂ z) :
    IsRatMatrix S M₂ :=
  fun i j ↦ (hM₁ i j).congr fun z hz ↦ congrArg (fun A ↦ A i j) (heq z hz)

/-- Constant matrix functions belong to `IsRatMatrix S`. -/
theorem isRatMatrix_const {n m k : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ))
    (A : Matrix (Fin m) (Fin k) ℂ) :
    IsRatMatrix S (fun _ ↦ A) :=
  fun i j ↦ isRatFamily_const S (A i j)

/-- The zero matrix function belongs to `IsRatMatrix S`. -/
theorem isRatMatrix_zero {n m k : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ)) :
    IsRatMatrix S (fun _ ↦ (0 : Matrix (Fin m) (Fin k) ℂ)) :=
  isRatMatrix_const S 0

/-- The identity matrix function belongs to `IsRatMatrix S`. -/
theorem isRatMatrix_one {n m : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ)) :
    IsRatMatrix S (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℂ)) :=
  isRatMatrix_const S 1

/-- Negation preserves `IsRatMatrix S`. -/
theorem IsRatMatrix.neg {n m k : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {M : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ} (hM : IsRatMatrix S M) :
    IsRatMatrix S (fun z ↦ -M z) :=
  fun i j ↦ (hM i j).neg

/-- Addition preserves `IsRatMatrix S`. -/
theorem IsRatMatrix.add {n m k : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {M₁ M₂ : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ}
    (hM₁ : IsRatMatrix S M₁) (hM₂ : IsRatMatrix S M₂) :
    IsRatMatrix S (fun z ↦ M₁ z + M₂ z) :=
  fun i j ↦ (hM₁ i j).add (hM₂ i j)

/-- Subtraction preserves `IsRatMatrix S`. -/
theorem IsRatMatrix.sub {n m k : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {M₁ M₂ : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ}
    (hM₁ : IsRatMatrix S M₁) (hM₂ : IsRatMatrix S M₂) :
    IsRatMatrix S (fun z ↦ M₁ z - M₂ z) :=
  fun i j ↦ (hM₁ i j).sub (hM₂ i j)

/-- Pointwise scalar multiplication by an `IsRatFamily S` function preserves `IsRatMatrix S`. -/
theorem IsRatMatrix.smul {n m k : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {c : (Fin n → ℂ) → ℂ} {M : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ}
    (hc : IsRatFamily S c) (hM : IsRatMatrix S M) :
    IsRatMatrix S (fun z ↦ c z • M z) :=
  fun i j ↦ hc.mul (hM i j)

/-- Matrix multiplication preserves `IsRatMatrix S`. -/
theorem IsRatMatrix.mul {n m k r : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {M₁ : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ}
    {M₂ : (Fin n → ℂ) → Matrix (Fin k) (Fin r) ℂ}
    (hM₁ : IsRatMatrix S M₁) (hM₂ : IsRatMatrix S M₂) :
    IsRatMatrix S (fun z ↦ M₁ z * M₂ z) := by
  intro i j
  simpa only [Matrix.mul_apply] using
    isRatFamily_sum S Finset.univ (fun l z ↦ M₁ z i l * M₂ z l j)
      fun l _ ↦ (hM₁ i l).mul (hM₂ l j)

/-- Natural-number matrix powers preserve `IsRatMatrix S`. -/
theorem IsRatMatrix.pow {n m : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {M : (Fin n → ℂ) → Matrix (Fin m) (Fin m) ℂ} (hM : IsRatMatrix S M) (k : ℕ) :
    IsRatMatrix S (fun z ↦ (M z) ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero] using isRatMatrix_one S
  | succ k ih =>
    simpa only [pow_succ] using ih.mul hM

/-- Transposition preserves `IsRatMatrix S`. -/
theorem IsRatMatrix.transpose {n m k : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {M : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ} (hM : IsRatMatrix S M) :
    IsRatMatrix S (fun z ↦ (M z).transpose) :=
  fun i j ↦ hM j i

/-- Submatrix extraction preserves `IsRatMatrix S`. -/
theorem IsRatMatrix.submatrix {n m₁ k₁ m₂ k₂ : ℕ}
    {S : Finset (MvPolynomial (Fin n) ℂ)}
    {M : (Fin n → ℂ) → Matrix (Fin m₁) (Fin k₁) ℂ}
    (hM : IsRatMatrix S M) (r : Fin m₂ → Fin m₁) (c : Fin k₂ → Fin k₁) :
    IsRatMatrix S (fun z ↦ (M z).submatrix r c) :=
  fun i j ↦ hM (r i) (c j)

/-- Diagonal matrices built from `IsRatFamily S` diagonal entries belong to `IsRatMatrix S`. -/
theorem isRatMatrix_diagonal {n m : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {d : (Fin n → ℂ) → Fin m → ℂ} (hd : ∀ i, IsRatFamily S (fun z ↦ d z i)) :
    IsRatMatrix S (fun z ↦ Matrix.diagonal (d z)) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simpa only [Matrix.diagonal_apply_eq] using hd i
  · simpa only [Matrix.diagonal_apply_ne _ hij] using isRatFamily_const S 0

/-- The determinant of a square `IsRatMatrix S` belongs to `IsRatFamily S`. -/
theorem IsRatMatrix.det {n m : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    {M : (Fin n → ℂ) → Matrix (Fin m) (Fin m) ℂ} (hM : IsRatMatrix S M) :
    IsRatFamily S (fun z ↦ (M z).det) := by
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      IsRatFamily S (fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, M z (σ i) i) :=
    fun σ ↦ (isRatFamily_const S ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul
      (isRatFamily_prod S Finset.univ (fun i z ↦ M z (σ i) i) fun i _ ↦ hM (σ i) i)
  simpa only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul] using
    isRatFamily_sum S Finset.univ
      (fun σ z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, M z (σ i) i)
      fun σ _ ↦ hterm σ

/-- List products of square `IsRatMatrix S` functions belong to `IsRatMatrix S`. -/
theorem isRatMatrix_list_prod {n m : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    (L : List ((Fin n → ℂ) → Matrix (Fin m) (Fin m) ℂ))
    (hL : ∀ M ∈ L, IsRatMatrix S M) :
    IsRatMatrix S (fun z ↦ (L.map (fun M ↦ M z)).prod) := by
  induction L with
  | nil =>
    simpa only [List.map_nil, List.prod_nil] using isRatMatrix_one S
  | cons M Ms ih =>
    have hM : IsRatMatrix S M := hL M List.mem_cons_self
    have hMs : IsRatMatrix S (fun z ↦ (Ms.map (fun N ↦ N z)).prod) :=
      ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN)
    simpa only [List.map_cons, List.prod_cons] using hM.mul hMs

/-- Finite `List.ofFn` products of square `IsRatMatrix S` functions belong to `IsRatMatrix S`. -/
theorem isRatMatrix_ofFn_prod {n m r : ℕ} {S : Finset (MvPolynomial (Fin n) ℂ)}
    (F : Fin r → (Fin n → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (hF : ∀ k, IsRatMatrix S (F k)) :
    IsRatMatrix S (fun z ↦ (List.ofFn (fun k ↦ F k z)).prod) := by
  have hmap : ∀ z : Fin n → ℂ,
      (List.ofFn (fun k ↦ F k z)).prod =
        ((List.ofFn F).map (fun M ↦ M z)).prod := by
    intro z
    rw [List.map_ofFn]
    rfl
  refine (isRatMatrix_list_prod (List.ofFn F) ?_).congr (fun z _ ↦ (hmap z).symm)
  intro M hM
  rw [List.mem_ofFn] at hM
  obtain ⟨k, rfl⟩ := hM
  exact hF k

/-- Two `IsRatMatrix S` matrix functions (`∀ d ∈ S, d ≠ 0`) that agree on strictly increasing real
tuples in `(a, b)` (`a < b`) outside the zero set of `S` agree for every `z : Fin n → ℂ`
where all polynomials in `S` are nonzero. -/
theorem isRatMatrix_eq_of_increasing_Ioo {n m k : ℕ}
    {S : Finset (MvPolynomial (Fin n) ℂ)} (hS : ∀ d ∈ S, d ≠ 0)
    {M₁ M₂ : (Fin n → ℂ) → Matrix (Fin m) (Fin k) ℂ}
    (hM₁ : IsRatMatrix S M₁) (hM₂ : IsRatMatrix S M₂) {a b : ℝ} (hab : a < b)
    (heq : ∀ x : Fin n → ℝ, StrictMono x → (∀ i, a < x i ∧ x i < b) →
      (∀ d ∈ S, MvPolynomial.eval (Complex.ofReal ∘ x) d ≠ 0) →
      M₁ (Complex.ofReal ∘ x) = M₂ (Complex.ofReal ∘ x)) :
    ∀ z : Fin n → ℂ, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) → M₁ z = M₂ z := by
  intro z hz
  ext i j
  exact (hM₁ i j).eq_of_increasing_Ioo hS (hM₂ i j) hab
    (fun x hx hbox hdx ↦ congrArg (fun A ↦ A i j) (heq x hx hbox hdx)) z hz

end RatMatrix

/-! ### 4. Concrete Benchmark and Sharpness Witnesses -/

section Witnesses

-- Concrete `2 × 2` symbolic elimination factorization `L(z) * U(z) = A(z)` on `Fin 3 → ℂ`
-- with `S = {MvPolynomial.X 0}`: verifying `IsRatMatrix S` closure and rational extension from
-- `0 < x₀ < x₁ < x₂ < 1` to all `z : Fin 3 → ℂ` with `z 0 ≠ 0`.
example :
    let S : Finset (MvPolynomial (Fin 3) ℂ) := {MvPolynomial.X 0}
    let L : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 1, 0 => z 1 / z 0
        | 1, 1 => 1
        | _, _ => 0
    let U : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => z 0
        | 0, 1 => z 1
        | 1, 1 => z 2 - z 1 * z 1 / z 0
        | _, _ => 0
    let A : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => z 0
        | 0, 1 => z 1
        | 1, 0 => z 1
        | 1, 1 => z 2
        | _, _ => 0
    IsRatMatrix S (fun z ↦ L z * U z) ∧
      ∀ z : Fin 3 → ℂ, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) → L z * U z = A z := by
  intro S L U A
  have hS : ∀ d ∈ S, d ≠ 0 := by
    intro d hd
    rw [Finset.mem_singleton] at hd
    rw [hd]
    exact MvPolynomial.X_ne_zero 0
  have hz0 : IsRatFamily S (fun z ↦ z 0) := isRatFamily_coord S 0
  have hz1 : IsRatFamily S (fun z ↦ z 1) := isRatFamily_coord S 1
  have hz2 : IsRatFamily S (fun z ↦ z 2) := isRatFamily_coord S 2
  have hz0_ne : ∀ z : Fin 3 → ℂ, (∀ d ∈ S, MvPolynomial.eval z d ≠ 0) → z 0 ≠ 0 := by
    intro z hz
    simpa only [MvPolynomial.eval_X] using hz (MvPolynomial.X 0) (Finset.mem_singleton_self _)
  have hL : IsRatMatrix S L := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact isRatFamily_const S 1
    · exact isRatFamily_const S 0
    · exact hz1.div hS hz0 hz0_ne
    · exact isRatFamily_const S 1
  have hU : IsRatMatrix S U := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hz0
    · exact hz1
    · exact isRatFamily_const S 0
    · exact hz2.sub ((hz1.mul hz1).div hS hz0 hz0_ne)
  have hA : IsRatMatrix S A := by
    intro i j
    fin_cases i <;> fin_cases j <;> assumption
  have hLU : IsRatMatrix S (fun z ↦ L z * U z) := hL.mul hU
  refine ⟨hLU, isRatMatrix_eq_of_increasing_Ioo hS hLU hA (zero_lt_one' ℝ) ?_⟩
  intro x _ _ hxS
  have hx0 : (x 0 : ℂ) ≠ 0 := hz0_ne (Complex.ofReal ∘ x) hxS
  ext i j
  fin_cases i <;> fin_cases j
  · simp [L, U, A, Matrix.mul_apply]
  · simp [L, U, A, Matrix.mul_apply]
  · simp [L, U, A, Matrix.mul_apply, div_mul_cancel₀ _ hx0]
  · simp [L, U, A, Matrix.mul_apply]
    field_simp [hx0]
    ring

/-- Sharpness witness showing that `mvPolynomial_eq_zero_of_eval_ofReal_box` fails when
strict inequality `l i < u i` is weakened to `l i ≤ u i` (a degenerate single-point box). -/
theorem mvPolynomial_eq_zero_box_sharp_fin_one :
    ∃ (P : MvPolynomial (Fin 1) ℂ) (l u : Fin 1 → ℝ),
      (∀ i, l i ≤ u i) ∧
      (∀ x : Fin 1 → ℝ, (∀ i, l i < x i ∧ x i < u i) →
        MvPolynomial.eval (Complex.ofReal ∘ x) P = 0) ∧
      P ≠ 0 := by
  refine ⟨MvPolynomial.X 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl, ?_,
    MvPolynomial.X_ne_zero 0⟩
  intro x hx
  exact absurd ((hx 0).1.trans (hx 0).2) (lt_irrefl 0)

end Witnesses

end PaperLib.NumericalAnalysis

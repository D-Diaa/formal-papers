module

public import PaperLib.Combinatorics.Krawtchouk.Binary
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FinCases

/-!
# Multivariate Krawtchouk Polynomials and Multinomial Orthogonality

Reusable multivariate Krawtchouk polynomial theory following Diaconis and Griffiths over
commutative semirings, commutative rings, and rational algebras, formalised in Lean with standard
axioms:

1. **Multinomial index sets and stars-and-bars**: multinomial weight `Krawtchouk.multinomialProb`
   on `Finset.piAntidiag Finset.univ n`, nonnegativity over ordered semirings, multinomial power
   expansion `Krawtchouk.sum_piAntidiag_multinomialProb_eq_pow`, and the stars-and-bars
   cardinality formula `Krawtchouk.card_piAntidiag_univ`.
2. **Multivariate Krawtchouk generating functions, coefficients, and polynomials**: the
   homogeneous generating polynomial `Krawtchouk.mvGenFun`, extracted coefficient
   `Krawtchouk.mvCoeff`, degree-sum vanishing, evaluation at pure-state and unit multi-indices
   (`Krawtchouk.mvCoeff_eval_single_mul`, `Krawtchouk.mvCoeff_single_single`), reduced
   generating-function representation `Krawtchouk.mvCoeff_reduced` when a reference row of the
   underlying matrix is identically `1`, and the general polynomial extension `Krawtchouk.mvPoly`
   in arbitrary scalar variables `ξ : ι → R` over any `ℚ`-algebra via falling factorials
   (`descPochhammer`), agreeing with `Krawtchouk.mvCoeff` on integer simplices
   (`Krawtchouk.mvPoly_natCast_eq_mvCoeff`).
3. **Diaconis–Griffiths multinomial orthogonality**: bivariate generating-function identity
   `Krawtchouk.sum_multinomialProb_smul_rename_mvGenFun` in `MvPolynomial (ι ⊕ ι) R` and full
   multinomial orthogonality `Krawtchouk.sum_multinomialProb_mul_mvCoeff` for any row-orthogonal
   matrix `h` with respect to weights `p`.
4. **Univariate binary specialization and concrete witnesses**: identification of two-variable
   Krawtchouk coefficients for `Krawtchouk.finTwoSignMatrix` with `TauCeti.krawtchouk 2`
   (`Krawtchouk.mvCoeff_finTwo_eq_tauCeti_two`), together with concrete three-variable rational
   orthogonality, fractional evaluation, and boundary-sharpness witnesses.

## Main declarations

- `Krawtchouk.multinomialProb`, `Krawtchouk.multinomialProb_def`, `Krawtchouk.multinomialProb_eq`,
  `Krawtchouk.map_multinomialProb`, `Krawtchouk.multinomialProb_nonneg`,
  `Krawtchouk.sum_piAntidiag_multinomialProb_eq_pow`,
  `Krawtchouk.card_piAntidiag_univ_eq_multichoose`, `Krawtchouk.card_piAntidiag_univ`,
  `Krawtchouk.piAntidiag_univ_one`.
- `Krawtchouk.mvGenFun`, `Krawtchouk.mvGenFun_def`, `Krawtchouk.mvGenFun_zero`,
  `Krawtchouk.map_mvGenFun`, `Krawtchouk.isHomogeneous_mvGenFun`, `Krawtchouk.mvCoeff`,
  `Krawtchouk.mvCoeff_def`, `Krawtchouk.map_mvCoeff`, `Krawtchouk.mvCoeff_zero`,
  `Krawtchouk.mvCoeff_zero_zero`, `Krawtchouk.mvCoeff_eq_zero_of_sum_ne`,
  `Krawtchouk.mvCoeff_eval_single_mul`, `Krawtchouk.mvCoeff_single_single`,
  `Krawtchouk.mvCoeff_reduced`, `Krawtchouk.mvPoly`, `Krawtchouk.mvPoly_def`,
  `Krawtchouk.mvPoly_zero`, `Krawtchouk.mvPoly_single`, `Krawtchouk.map_mvPoly`,
  `Krawtchouk.mvPoly_natCast_eq_mvCoeff`.
- `Krawtchouk.sum_multinomialProb_smul_rename_mvGenFun`,
  `Krawtchouk.sum_multinomialProb_mul_mvCoeff`, `Krawtchouk.sum_multinomialProb_mul_mvCoeff_self`,
  `Krawtchouk.sum_multinomialProb_mul_mvCoeff_of_ne`.
- `Krawtchouk.finTwoSignMatrix`, `Krawtchouk.mvCoeff_finTwo_eq_tauCeti_two`,
  `Krawtchouk.mvCoeff_finTwo_cast_eq_tauCeti_two`, `Krawtchouk.finThreeOrthoMatrix`,
  `Krawtchouk.finThreeOrthoWeights`, `Krawtchouk.finThreeOrthoNorms`,
  `Krawtchouk.exists_mvKrawtchouk_finThree_witness`,
  `Krawtchouk.exists_mvKrawtchouk_sharpness_witnesses`.
-/

@[expose] public section

namespace Krawtchouk

open Finset

/-! ### Multinomial Index Sets, Weights, and Stars-and-Bars -/

section MultinomialSimplex

/-- Multinomial probability weight $\binom{n}{\alpha} \prod_{i \in \iota} p_i^{\alpha_i}$
associated with weights $p : \iota \to R$ and multi-index $\alpha : \iota \to \mathbb{N}$
(where $n = \sum_{i \in \iota} \alpha_i$). -/
def multinomialProb {ι R : Type*} [Fintype ι] [CommSemiring R] (p : ι → R) (α : ι → ℕ) : R :=
  (Nat.multinomial Finset.univ α : R) * ∏ i : ι, p i ^ α i

/-- Definitional unfolding of `Krawtchouk.multinomialProb`. -/
theorem multinomialProb_def {ι R : Type*} [Fintype ι] [CommSemiring R] (p : ι → R) (α : ι → ℕ) :
    multinomialProb p α = (Nat.multinomial Finset.univ α : R) * ∏ i : ι, p i ^ α i :=
  rfl

/-- Simplification of `Krawtchouk.multinomialProb`. -/
@[simp, grind =]
theorem multinomialProb_eq {ι R : Type*} [Fintype ι] [CommSemiring R] (p : ι → R) (α : ι → ℕ) :
    multinomialProb p α = (Nat.multinomial Finset.univ α : R) * ∏ i : ι, p i ^ α i :=
  rfl

/-- Ring-homomorphism compatibility of `Krawtchouk.multinomialProb`. -/
theorem map_multinomialProb {ι R S : Type*} [Fintype ι] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : ι → R) (α : ι → ℕ) :
    f (multinomialProb p α) = multinomialProb (fun i ↦ f (p i)) α := by
  simp only [multinomialProb_def, map_mul, map_natCast, map_prod, map_pow]

/-- Nonnegativity of `Krawtchouk.multinomialProb` over an ordered semiring when all weights
$p_i$ are nonnegative. -/
theorem multinomialProb_nonneg {ι R : Type*} [Fintype ι] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {p : ι → R} (hp : ∀ i : ι, 0 ≤ p i) (α : ι → ℕ) :
    0 ≤ multinomialProb p α :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hp i) (α i))

/-- Multinomial theorem written in terms of `Krawtchouk.multinomialProb`:
$\sum_{\alpha \in \Delta_n(\iota)} \mathrm{multinomialProb}(p, \alpha)
  = \bigl(\sum_i p_i\bigr)^n$. -/
theorem sum_piAntidiag_multinomialProb_eq_pow {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (p : ι → R) (n : ℕ) :
    ∑ α ∈ Finset.piAntidiag Finset.univ n, multinomialProb p α = (∑ i : ι, p i) ^ n := by
  simpa only [multinomialProb_def] using (Finset.sum_pow_eq_sum_piAntidiag Finset.univ p n).symm

/-- Multichoose cardinality of the multinomial index simplex
`Finset.piAntidiag Finset.univ n`. -/
theorem card_piAntidiag_univ_eq_multichoose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset ι) n).card =
      Nat.multichoose (Fintype.card ι) n := by
  classical
  rw [← Finset.map_sym_eq_piAntidiag Finset.univ n, Finset.card_map, Finset.sym_univ,
    Finset.card_univ, Sym.card_sym_eq_multichoose]

/-- **Stars-and-bars** cardinality of the discrete simplex `Finset.piAntidiag Finset.univ n`
over any nonempty finite index type `ι`:
$\lvert \Delta_n(\iota) \rvert = \binom{n + \lvert \iota \rvert - 1}{\lvert \iota \rvert - 1}$. -/
theorem card_piAntidiag_univ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset ι) n).card =
      (n + Fintype.card ι - 1).choose (Fintype.card ι - 1) := by
  rw [card_piAntidiag_univ_eq_multichoose, Nat.multichoose_eq]
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hle : n ≤ Fintype.card ι + n - 1 := by omega
  have hsub : Fintype.card ι + n - 1 - n = Fintype.card ι - 1 := by omega
  have hcomm : Fintype.card ι + n - 1 = n + Fintype.card ι - 1 := by omega
  rw [← hsub, ← hcomm]
  exact (Nat.choose_symm hle).symm

/-- Characterization of the degree-$1$ simplex `Finset.piAntidiag Finset.univ 1` as the image of
standard unit vectors `Pi.single j 1`. -/
theorem piAntidiag_univ_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Finset.piAntidiag (Finset.univ : Finset ι) 1 =
      Finset.univ.image (fun j : ι ↦ (Pi.single j 1 : ι → ℕ)) := by
  ext f
  simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Finset.mem_image,
    true_and]
  constructor
  · intro hf
    have hex : ∃ j : ι, f j ≠ 0 := by
      by_contra h0
      push Not at h0
      have hsum0 : ∑ i : ι, f i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
      exact absurd (hsum0.symm.trans hf) zero_ne_one
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same]
      have hle : f i ≤ ∑ k : ι, f k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact le_antisymm (Nat.pos_of_ne_zero hj) (hle.trans_eq hf)
    · rw [Pi.single_eq_of_ne hij]
      by_contra hfi
      have hsum2 : f i + f j ≤ ∑ k : ι, f k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        exact Nat.add_le_add_left (Nat.le_add_right _ _) _
      have hi_pos : 1 ≤ f i := Nat.pos_of_ne_zero (Ne.symm hfi)
      have hj_pos : 1 ≤ f j := Nat.pos_of_ne_zero hj
      rw [hf] at hsum2
      omega
  · rintro ⟨j, rfl⟩
    simp

end MultinomialSimplex

/-! ### Multivariate Krawtchouk Generating Functions, Coefficients, and Polynomials -/

section MultivariateDefinitions

/-- Multivariate Krawtchouk generating polynomial in variables $(w_l)_{l \in \iota}$:
$G_h(w; \xi) = \prod_{j \in \iota} \bigl(\sum_{l \in \iota} h_{l, j} w_l\bigr)^{\xi_j}$. -/
noncomputable def mvGenFun {ι R : Type*} [Fintype ι] [CommSemiring R]
    (h : ι → ι → R) (ξ : ι → ℕ) : MvPolynomial ι R :=
  ∏ j : ι, (∑ l : ι, MvPolynomial.C (h l j) * MvPolynomial.X l) ^ ξ j

/-- Definitional unfolding of `Krawtchouk.mvGenFun`. -/
theorem mvGenFun_def {ι R : Type*} [Fintype ι] [CommSemiring R]
    (h : ι → ι → R) (ξ : ι → ℕ) :
    mvGenFun h ξ = ∏ j : ι, (∑ l : ι, MvPolynomial.C (h l j) * MvPolynomial.X l) ^ ξ j :=
  rfl

/-- At $\xi = 0$, the multivariate Krawtchouk generating polynomial is $1$. -/
@[simp]
theorem mvGenFun_zero {ι R : Type*} [Fintype ι] [CommSemiring R]
    (h : ι → ι → R) : mvGenFun h 0 = 1 := by
  simp [mvGenFun_def]

/-- Ring-homomorphism compatibility of `Krawtchouk.mvGenFun`. -/
theorem map_mvGenFun {ι R S : Type*} [Fintype ι] [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (h : ι → ι → R) (ξ : ι → ℕ) :
    MvPolynomial.map f (mvGenFun h ξ) = mvGenFun (fun l j ↦ f (h l j)) ξ := by
  simp only [mvGenFun_def, map_prod, map_pow, map_sum, map_mul, MvPolynomial.map_C,
    MvPolynomial.map_X]

/-- The generating polynomial `Krawtchouk.mvGenFun h ξ` is homogeneous of total degree
$\sum_{j \in \iota} \xi_j$. -/
theorem isHomogeneous_mvGenFun {ι R : Type*} [Fintype ι] [CommSemiring R]
    (h : ι → ι → R) (ξ : ι → ℕ) :
    (mvGenFun h ξ).IsHomogeneous (∑ j : ι, ξ j) := by
  refine MvPolynomial.IsHomogeneous.prod Finset.univ _ ξ fun j _ ↦ ?_
  have hlin : (∑ l : ι, MvPolynomial.C (h l j) * MvPolynomial.X l).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun l _ ↦
      MvPolynomial.isHomogeneous_C_mul_X (h l j) l
  simpa only [one_mul] using hlin.pow (ξ j)

/-- Multivariate Krawtchouk coefficient `mvCoeff h α ξ`, defined as the coefficient of
$w^\alpha = \prod_{l \in \iota} w_l^{\alpha_l}$ in `Krawtchouk.mvGenFun h ξ`. -/
noncomputable def mvCoeff {ι R : Type*} [Fintype ι] [CommSemiring R]
    (h : ι → ι → R) (α ξ : ι → ℕ) : R :=
  (mvGenFun h ξ).coeff (Finsupp.equivFunOnFinite.symm α)

/-- Definitional unfolding of `Krawtchouk.mvCoeff`. -/
theorem mvCoeff_def {ι R : Type*} [Fintype ι] [CommSemiring R]
    (h : ι → ι → R) (α ξ : ι → ℕ) :
    mvCoeff h α ξ = (mvGenFun h ξ).coeff (Finsupp.equivFunOnFinite.symm α) :=
  rfl

/-- Ring-homomorphism compatibility of `Krawtchouk.mvCoeff`. -/
theorem map_mvCoeff {ι R S : Type*} [Fintype ι] [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (h : ι → ι → R) (α ξ : ι → ℕ) :
    f (mvCoeff h α ξ) = mvCoeff (fun l j ↦ f (h l j)) α ξ := by
  rw [mvCoeff_def, mvCoeff_def, ← MvPolynomial.coeff_map, map_mvGenFun]

/-- At $\xi = 0$, `mvCoeff h α 0` equals $1$ when $\alpha = 0$ and $0$ otherwise. -/
theorem mvCoeff_zero {ι R : Type*} [Fintype ι] [CommSemiring R]
    (h : ι → ι → R) (α : ι → ℕ) :
    mvCoeff h α 0 = if α = 0 then 1 else 0 := by
  classical
  rw [mvCoeff_def, mvGenFun_zero, MvPolynomial.coeff_one]
  have hzero : (Finsupp.equivFunOnFinite.symm (0 : ι → ℕ) : ι →₀ ℕ) = 0 := by
    ext i
    simp
  have hiff : (0 : ι →₀ ℕ) = Finsupp.equivFunOnFinite.symm α ↔ α = 0 := by
    constructor
    · intro h0
      exact Finsupp.equivFunOnFinite.symm.injective (hzero.trans h0).symm
    · rintro rfl
      exact hzero.symm
  by_cases hα : α = 0
  · subst hα
    simp [hzero]
  · have hne : (0 : ι →₀ ℕ) ≠ Finsupp.equivFunOnFinite.symm α := fun h0 ↦ hα (hiff.mp h0)
    simp [hα, hne]

/-- At $\alpha = 0$ and $\xi = 0$, `mvCoeff h 0 0 = 1`. -/
@[simp]
theorem mvCoeff_zero_zero {ι R : Type*} [Fintype ι] [CommSemiring R]
    (h : ι → ι → R) :
    mvCoeff h 0 0 = 1 := by
  classical
  simp [mvCoeff_zero]

/-- Degree-sum vanishing: whenever $\sum_{i \in \iota} \alpha_i \ne \sum_{j \in \iota} \xi_j$,
`mvCoeff h α ξ = 0`. -/
theorem mvCoeff_eq_zero_of_sum_ne {ι R : Type*} [Fintype ι] [CommSemiring R]
    (h : ι → ι → R) {α ξ : ι → ℕ} (hne : ∑ i : ι, α i ≠ ∑ j : ι, ξ j) :
    mvCoeff h α ξ = 0 := by
  rw [mvCoeff_def]
  refine (isHomogeneous_mvGenFun h ξ).coeff_eq_zero ?_
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
  simpa using hne

/-- Pure-state evaluation: if column $j_0$ of $h$ is identically $1$, then evaluating at
$\xi = n e_{j_0}$ gives the multinomial coefficient $\binom{n}{\alpha}$ whenever
$\sum_{i \in \iota} \alpha_i = n$. -/
theorem mvCoeff_eval_single_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {h : ι → ι → R} {j₀ : ι} (hh : ∀ l : ι, h l j₀ = 1) {α : ι → ℕ} {n : ℕ}
    (hsum : ∑ i : ι, α i = n) :
    mvCoeff h α (n • Pi.single j₀ 1) = (Nat.multinomial Finset.univ α : R) := by
  have hgen : mvGenFun h (n • Pi.single j₀ 1) = (∑ l : ι, MvPolynomial.X l) ^ n := by
    rw [mvGenFun_def, Finset.prod_eq_single j₀]
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hh, map_one, one_mul]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hj
      exact absurd (Finset.mem_univ j₀) hj
  rw [mvCoeff_def, hgen, MvPolynomial.coeff_sum_X_pow_of_fintype]
  have hdsum :
      ((Finsupp.equivFunOnFinite.symm α).sum fun _ m ↦ m) = ∑ i : ι, α i := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)]
    simp
  rw [hdsum, hsum]
  simp only [↓reduceIte]
  rw [← Finsupp.multinomial_of_support_subset (Finset.subset_univ _)]
  congr 1

/-- Unit-index evaluation: `mvCoeff h (Pi.single l₀ 1) (Pi.single j₀ 1) = h l₀ j₀`. -/
@[simp]
theorem mvCoeff_single_single {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (h : ι → ι → R) (l₀ j₀ : ι) :
    mvCoeff h (Pi.single l₀ 1) (Pi.single j₀ 1) = h l₀ j₀ := by
  have hgen :
      mvGenFun h (Pi.single j₀ 1) = ∑ l : ι, MvPolynomial.C (h l j₀) * MvPolynomial.X l := by
    rw [mvGenFun_def, Finset.prod_eq_single j₀]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hj
      exact absurd (Finset.mem_univ j₀) hj
  have hsingle :
      (Finsupp.equivFunOnFinite.symm (Pi.single l₀ 1) : ι →₀ ℕ) = Finsupp.single l₀ 1 := by
    ext l
    simp [Finsupp.single_apply]
  rw [mvCoeff_def, hgen, hsingle, MvPolynomial.coeff_sum, Finset.sum_eq_single l₀]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    simp
  · intro l _ hl
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have hne : Finsupp.single l 1 ≠ Finsupp.single l₀ 1 := by
      intro heq
      have hc := DFunLike.congr_fun heq l
      simp [hl] at hc
    simp [hne]
  · intro hl₀
    exact absurd (Finset.mem_univ l₀) hl₀

private lemma sum_support_ite_eq_coeff {ι α R : Type*} [DecidableEq α] [CommSemiring R]
    (P : MvPolynomial ι R) (f : (ι →₀ ℕ) → α) (u₀ : ι →₀ ℕ)
    (hunique : ∀ u ∈ P.support, f u = f u₀ → u = u₀) :
    (∑ u ∈ P.support, if f u = f u₀ then P.coeff u else 0) = P.coeff u₀ := by
  by_cases hu₀ : u₀ ∈ P.support
  · rw [Finset.sum_eq_single u₀]
    · simp
    · intro u hu hne
      rw [ite_eq_right]
      exact fun h ↦ hne (hunique u hu h)
    · intro hnot
      exact absurd hu₀ hnot
  · rw [MvPolynomial.notMem_support_iff.mp hu₀]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [ite_eq_right]
    exact fun h ↦ hu₀ (hunique u hu h ▸ hu)

private noncomputable def eraseFinsupp {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (d : ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun l ↦ if l = i₀ then 0 else d l)

private lemma eraseFinsupp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (d : ι →₀ ℕ)
    (l : ι) :
    eraseFinsupp i₀ d l = if l = i₀ then 0 else d l :=
  rfl

private lemma aeval_ite_one_X_monomial {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (i₀ : ι) (d : ι →₀ ℕ) (r : R) :
    MvPolynomial.aeval (fun l : ι ↦ if l = i₀ then (1 : MvPolynomial ι R) else MvPolynomial.X l)
        (MvPolynomial.monomial d r) =
      MvPolynomial.monomial (eraseFinsupp i₀ d) r := by
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun l ↦ by split_ifs <;> simp),
    MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [eraseFinsupp_apply]
  split_ifs with hl
  · simp
  · rfl

/-- Reduced generating-function representation: when row $i_0$ of $h$ is identically $1$ and
$\sum_{i \in \iota} \alpha_i = \sum_{j \in \iota} \xi_j$, `mvCoeff h α ξ` equals the coefficient
of $\prod_{l \ne i_0} w_l^{\alpha_l}$ in the dehomogenized generating polynomial obtained by
setting $w_{i_0} = 1$. -/
theorem mvCoeff_reduced {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {h : ι → ι → R} {i₀ : ι} (hh : ∀ j : ι, h i₀ j = 1) {α ξ : ι → ℕ}
    (hsum : ∑ i : ι, α i = ∑ j : ι, ξ j) :
    mvCoeff h α ξ =
      (∏ j : ι,
        (1 + ∑ l ∈ Finset.univ.erase i₀, MvPolynomial.C (h l j) * MvPolynomial.X l) ^ ξ j).coeff
        (Finsupp.equivFunOnFinite.symm (fun l ↦ if l = i₀ then 0 else α l)) := by
  let evalOne : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    MvPolynomial.aeval (fun l : ι ↦ if l = i₀ then (1 : MvPolynomial ι R) else MvPolynomial.X l)
  have heval_gen :
      evalOne (mvGenFun h ξ) =
        ∏ j : ι,
          (1 + ∑ l ∈ Finset.univ.erase i₀, MvPolynomial.C (h l j) * MvPolynomial.X l) ^ ξ j := by
    simp only [evalOne, mvGenFun_def, map_prod, map_pow, map_sum, map_mul, MvPolynomial.algHom_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte, hh j, map_one, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
  let d₀ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  have hd'_eq : eraseFinsupp i₀ d₀ =
      Finsupp.equivFunOnFinite.symm (fun l ↦ if l = i₀ then 0 else α l) := rfl
  rw [← hd'_eq, ← heval_gen]
  have heval_sum :
      evalOne (mvGenFun h ξ) =
        ∑ d ∈ (mvGenFun h ξ).support,
          MvPolynomial.monomial (eraseFinsupp i₀ d) ((mvGenFun h ξ).coeff d) := by
    conv_lhs => rw [MvPolynomial.as_sum (mvGenFun h ξ)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ aeval_ite_one_X_monomial i₀ d _
  rw [heval_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hhom := isHomogeneous_mvGenFun h ξ
  symm
  refine sum_support_ite_eq_coeff (mvGenFun h ξ) (eraseFinsupp i₀) d₀ fun d hd herase ↦ ?_
  have hd_deg : ∑ l : ι, d l = ∑ l : ι, d₀ l := by
    have hweight := hhom (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply,
      Finsupp.sum_of_support_subset d (Finset.subset_univ _) (fun _ e ↦ e • (1 : ι → ℕ) _)
        (fun _ _ ↦ by simp)] at hweight
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hweight
    exact hweight.trans hsum.symm
  have herase_l : ∀ l ∈ Finset.univ.erase i₀, d l = d₀ l := by
    intro l hl
    have hl_ne : l ≠ i₀ := Finset.ne_of_mem_erase hl
    have hcongr := DFunLike.congr_fun herase l
    simpa only [eraseFinsupp_apply, hl_ne, ↓reduceIte] using hcongr
  have hsum_erase : ∑ l ∈ Finset.univ.erase i₀, d l = ∑ l ∈ Finset.univ.erase i₀, d₀ l :=
    Finset.sum_congr rfl herase_l
  have hd_split := Finset.add_sum_erase Finset.univ (fun l ↦ d l) (Finset.mem_univ i₀)
  have hd₀_split := Finset.add_sum_erase Finset.univ (fun l ↦ d₀ l) (Finset.mem_univ i₀)
  have hdi₀ : d i₀ = d₀ i₀ := by omega
  ext l
  by_cases hl : l = i₀
  · subst hl
    exact hdi₀
  · exact herase_l l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)

/-- General polynomial extension `mvPoly h i₀ α ξ` of multivariate Krawtchouk polynomials to
arbitrary scalar arguments `ξ : ι → R` over any commutative `ℚ`-algebra `R`, defined via
falling factorials `descPochhammer R`. -/
noncomputable def mvPoly {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (h : ι → ι → R) (i₀ : ι) (α : ι → ℕ) (ξ : ι → R) : R :=
  ∑ r ∈ Fintype.piFinset (fun l : ι ↦
      if l = i₀ then {0} else Finset.piAntidiag Finset.univ (α l)),
    ∏ j : ι,
      algebraMap ℚ R
        ((∏ l ∈ Finset.univ.erase i₀, ((r l j).factorial : ℚ))⁻¹) *
        (descPochhammer R (∑ l ∈ Finset.univ.erase i₀, r l j)).eval (ξ j) *
        ∏ l ∈ Finset.univ.erase i₀, h l j ^ r l j

/-- Definitional unfolding of `Krawtchouk.mvPoly`. -/
theorem mvPoly_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (h : ι → ι → R) (i₀ : ι) (α : ι → ℕ) (ξ : ι → R) :
    mvPoly h i₀ α ξ =
      ∑ r ∈ Fintype.piFinset (fun l : ι ↦
          if l = i₀ then {0} else Finset.piAntidiag Finset.univ (α l)),
        ∏ j : ι,
          algebraMap ℚ R
            ((∏ l ∈ Finset.univ.erase i₀, ((r l j).factorial : ℚ))⁻¹) *
            (descPochhammer R (∑ l ∈ Finset.univ.erase i₀, r l j)).eval (ξ j) *
            ∏ l ∈ Finset.univ.erase i₀, h l j ^ r l j :=
  rfl

/-- At $\alpha = 0$, the multivariate Krawtchouk polynomial `mvPoly h i₀ 0 ξ` is identically $1$. -/
@[simp]
theorem mvPoly_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (h : ι → ι → R) (i₀ : ι) (ξ : ι → R) :
    mvPoly h i₀ 0 ξ = 1 := by
  rw [mvPoly_def]
  have hset :
      (Fintype.piFinset fun l : ι ↦
        if l = i₀ then ({0} : Finset (ι → ℕ))
        else Finset.piAntidiag Finset.univ ((0 : ι → ℕ) l)) = {(0 : ι → ι → ℕ)} := by
    ext r
    simp only [Fintype.mem_piFinset, Pi.zero_apply, Finset.piAntidiag_zero,
      ite_self, Finset.mem_singleton]
    constructor
    · intro hr
      ext l j
      exact congrFun (hr l) j
    · rintro rfl l
      exact rfl
  rw [hset, Finset.sum_singleton]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp

/-- Degree-one evaluation of `Krawtchouk.mvPoly`: for $l_1 \ne i_0$,
`mvPoly h i₀ (Pi.single l₁ 1) ξ = ∑ j, h l₁ j * ξ j`. -/
theorem mvPoly_single {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (h : ι → ι → R) {i₀ l₁ : ι} (hl₁ : l₁ ≠ i₀) (ξ : ι → R) :
    mvPoly h i₀ (Pi.single l₁ 1) ξ = ∑ j : ι, h l₁ j * ξ j := by
  rw [mvPoly_def]
  let rOf : ι → ι → ι → ℕ := fun j l k ↦ if l = l₁ ∧ k = j then 1 else 0
  let S_r := Fintype.piFinset (fun l : ι ↦
    if l = i₀ then ({0} : Finset (ι → ℕ))
    else Finset.piAntidiag Finset.univ ((Pi.single l₁ 1 : ι → ℕ) l))
  change ∑ r ∈ S_r, _ = ∑ j : ι, h l₁ j * ξ j
  symm
  refine Finset.sum_bij (fun j _ ↦ rOf j) ?_ ?_ ?_ ?_
  · intro j _
    rw [Fintype.mem_piFinset]
    intro l
    by_cases hli₀ : l = i₀
    · subst hli₀
      simp only [↓reduceIte, Finset.mem_singleton]
      ext k
      simp [rOf, Ne.symm hl₁]
    · rw [ite_eq_right hli₀]
      by_cases hll₁ : l = l₁
      · subst hll₁
        rw [Pi.single_eq_same, piAntidiag_univ_one, Finset.mem_image]
        refine ⟨j, Finset.mem_univ j, ?_⟩
        ext k
        simp [rOf, Pi.single_apply, eq_comm]
      · rw [Pi.single_eq_of_ne hll₁, Finset.piAntidiag_zero, Finset.mem_singleton]
        ext k
        simp [rOf, hll₁]
  · intro j₁ _ j₂ _ heq
    have h1 := congrFun (congrFun heq l₁) j₁
    by_contra hne
    simp [rOf, hne] at h1
  · intro r hr
    rw [Fintype.mem_piFinset] at hr
    have hrl₁ := hr l₁
    rw [ite_eq_right hl₁, Pi.single_eq_same, piAntidiag_univ_one, Finset.mem_image] at hrl₁
    obtain ⟨j, _, hj⟩ := hrl₁
    refine ⟨j, Finset.mem_univ j, ?_⟩
    ext l k
    by_cases hli₀ : l = i₀
    · subst hli₀
      have h0 := hr l
      simp only [↓reduceIte, Finset.mem_singleton] at h0
      simp [rOf, h0, Ne.symm hl₁]
    · by_cases hll₁ : l = l₁
      · subst hll₁
        rw [← hj]
        simp [rOf, Pi.single_apply, eq_comm]
      · have h0 := hr l
        rw [ite_eq_right hli₀, Pi.single_eq_of_ne hll₁, Finset.piAntidiag_zero,
          Finset.mem_singleton] at h0
        simp [rOf, h0, hll₁]
  · intro j _
    rw [Finset.prod_eq_single j]
    · have hl₁_mem : l₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hl₁, Finset.mem_univ l₁⟩
      have hsum_e : ∑ l ∈ Finset.univ.erase i₀, rOf j l j = 1 := by
        rw [Finset.sum_eq_single l₁]
        · simp [rOf]
        · intro l _ hne; simp [rOf, hne]
        · intro hnot; exact absurd hl₁_mem hnot
      have hprod_f : ∏ l ∈ Finset.univ.erase i₀, ((rOf j l j).factorial : ℚ) = 1 :=
        Finset.prod_eq_one fun l _ ↦ by
          by_cases hll₁ : l = l₁
          · subst hll₁; simp [rOf]
          · simp [rOf, hll₁]
      have hprod_h : ∏ l ∈ Finset.univ.erase i₀, h l j ^ rOf j l j = h l₁ j := by
        rw [Finset.prod_eq_single l₁]
        · simp [rOf]
        · intro l _ hne; simp [rOf, hne]
        · intro hnot; exact absurd hl₁_mem hnot
      rw [hprod_f, inv_one, map_one, one_mul, hsum_e, descPochhammer_one, Polynomial.eval_X,
        hprod_h, mul_comm]
    · intro k _ hkj
      have hsum0 : ∑ l ∈ Finset.univ.erase i₀, rOf j l k = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by simp [rOf, hkj]
      have hprodf1 : ∏ l ∈ Finset.univ.erase i₀, ((rOf j l k).factorial : ℚ) = 1 :=
        Finset.prod_eq_one fun l _ ↦ by simp [rOf, hkj]
      have hprodh1 : ∏ l ∈ Finset.univ.erase i₀, h l k ^ rOf j l k = 1 :=
        Finset.prod_eq_one fun l _ ↦ by simp [rOf, hkj]
      rw [hprodf1, inv_one, map_one, one_mul, hsum0, descPochhammer_zero, Polynomial.eval_one,
        hprodh1, mul_one]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- `ℚ`-algebra homomorphism compatibility of `Krawtchouk.mvPoly`. -/
theorem map_mvPoly {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (h : ι → ι → R) (i₀ : ι) (α : ι → ℕ)
    (ξ : ι → R) :
    φ (mvPoly h i₀ α ξ) = mvPoly (fun l j ↦ φ (h l j)) i₀ α (fun j ↦ φ (ξ j)) := by
  simp only [mvPoly_def, map_sum, map_prod, map_mul, AlgHom.commutes, map_pow]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  congr 1
  rw [← descPochhammer_map φ.toRingHom, Polynomial.eval_map]
  simpa using Polynomial.hom_eval₂ (descPochhammer R _) (RingHom.id R) φ.toRingHom (ξ j)

private lemma coeff_one_add_sum_erase_pow {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (i₀ : ι) (c : ι → R) (n : ℕ) {β : ι →₀ ℕ} (hβ₀ : β i₀ = 0) :
    ((1 + ∑ l ∈ Finset.univ.erase i₀, MvPolynomial.C (c l) * MvPolynomial.X l) ^ n).coeff β =
      algebraMap ℚ R ((∏ l ∈ Finset.univ.erase i₀, ((β l).factorial : ℚ))⁻¹) *
        (descPochhammer R (∑ l ∈ Finset.univ.erase i₀, β l)).eval (n : R) *
        ∏ l ∈ Finset.univ.erase i₀, c l ^ β l := by
  let c' : ι → R := fun l ↦ if l = i₀ then 0 else c l
  let L : MvPolynomial ι R := ∑ l ∈ Finset.univ.erase i₀, MvPolynomial.C (c l) * MvPolynomial.X l
  let m : ℕ := ∑ l ∈ Finset.univ.erase i₀, β l
  have hL : L = ∑ l : ι, c' l • MvPolynomial.X l := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [c', ↓reduceIte, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hl), MvPolynomial.smul_eq_C_mul]
  have hsum_univ : ∑ l : ι, β l = m := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hβ₀, zero_add]
  have hβ_sum : β.sum (fun _ e ↦ e) = m := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl), hsum_univ]
  have hβ_deg : β.degree = m := by
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) (fun l _ hl ↦ Finsupp.notMem_support_iff.mp hl),
      hsum_univ]
  have hL_hom : L.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum (Finset.univ.erase i₀) _ 1 fun l _ ↦
      MvPolynomial.isHomogeneous_C_mul_X (c l) l
  have hpow_coeff : ((1 + L) ^ n).coeff β = (n.choose m : R) * (L ^ m).coeff β := by
    rw [add_comm 1 L, add_pow]
    simp only [one_pow, mul_one, MvPolynomial.coeff_sum, ← MvPolynomial.C_eq_natCast]
    have hterm (k : ℕ) :
        (L ^ k * MvPolynomial.C (n.choose k : R)).coeff β = (n.choose k : R) * (L ^ k).coeff β := by
      rw [mul_comm, MvPolynomial.coeff_C_mul]
    simp_rw [hterm]
    by_cases hmn : m ≤ n
    · rw [Finset.sum_eq_single m]
      · intro k _ hkm
        have hk_hom : (L ^ k).IsHomogeneous k := by
          simpa only [one_mul] using hL_hom.pow k
        rw [hk_hom.coeff_eq_zero, mul_zero]
        rw [hβ_deg]
        exact Ne.symm hkm
      · intro hm_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm_not
    · have hgt : n < m := Nat.lt_of_not_ge hmn
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_hom : (L ^ k).IsHomogeneous k := by
        simpa only [one_mul] using hL_hom.pow k
      rw [hk_hom.coeff_eq_zero, mul_zero]
      rw [hβ_deg]
      omega
  have hLm : (L ^ m).coeff β =
      (Nat.multinomial Finset.univ β : R) * ∏ l ∈ Finset.univ.erase i₀, c l ^ β l := by
    rw [hL, MvPolynomial.coeff_linearCombination_X_pow_of_fintype, hβ_sum]
    simp only [↓reduceIte]
    rw [← Finsupp.multinomial_of_support_subset (Finset.subset_univ β.support)]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hβ₀, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    dsimp only [c']
    rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
  have hnat :
      (∏ l ∈ Finset.univ.erase i₀, (β l).factorial) *
        (n.choose m * Nat.multinomial Finset.univ β) = n.descFactorial m := by
    have hspec := Nat.multinomial_spec Finset.univ β
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hβ₀,
      Nat.factorial_zero, one_mul, hsum_univ] at hspec
    calc
      (∏ l ∈ Finset.univ.erase i₀, (β l).factorial) *
          (n.choose m * Nat.multinomial Finset.univ β)
        = n.choose m * ((∏ l ∈ Finset.univ.erase i₀, (β l).factorial) *
            Nat.multinomial Finset.univ β) := by ring
      _ = n.choose m * m.factorial := by rw [hspec]
      _ = m.factorial * n.choose m := mul_comm _ _
      _ = n.descFactorial m := (Nat.descFactorial_eq_factorial_mul_choose n m).symm
  have hcast :
      (∏ l ∈ Finset.univ.erase i₀, ((β l).factorial : R)) *
        ((n.choose m : R) * (Nat.multinomial Finset.univ β : R)) =
        (descPochhammer R m).eval (n : R) := by
    have h := congrArg (Nat.cast (R := R)) hnat
    push_cast at h
    rwa [descPochhammer_eval_eq_descFactorial]
  let D : ℚ := ∏ l ∈ Finset.univ.erase i₀, ((β l).factorial : ℚ)
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hD_map : algebraMap ℚ R D = ∏ l ∈ Finset.univ.erase i₀, ((β l).factorial : R) := by
    simp only [D, map_prod, map_natCast]
  have hfrac :
      (n.choose m : R) * (Nat.multinomial Finset.univ β : R) =
        algebraMap ℚ R (D⁻¹) * (descPochhammer R m).eval (n : R) := by
    calc
      (n.choose m : R) * (Nat.multinomial Finset.univ β : R)
        = (algebraMap ℚ R (D⁻¹) * algebraMap ℚ R D) *
            ((n.choose m : R) * (Nat.multinomial Finset.univ β : R)) := by
            rw [← map_mul, inv_mul_cancel₀ hD_ne, map_one, one_mul]
      _ = algebraMap ℚ R (D⁻¹) *
            ((∏ l ∈ Finset.univ.erase i₀, ((β l).factorial : R)) *
              ((n.choose m : R) * (Nat.multinomial Finset.univ β : R))) := by
            rw [hD_map, mul_assoc]
      _ = algebraMap ℚ R (D⁻¹) * (descPochhammer R m).eval (n : R) := by rw [hcast]
  rw [hpow_coeff, hLm, ← mul_assoc, hfrac]

private lemma prod_monomial_mv {ι κ R : Type*} [Fintype κ] [CommSemiring R]
    (u : κ → (ι →₀ ℕ)) (c : κ → R) :
    (∏ j : κ, MvPolynomial.monomial (u j) (c j)) =
      MvPolynomial.monomial (∑ j : κ, u j) (∏ j : κ, c j) := by
  classical
  suffices ∀ s : Finset κ,
      (∏ j ∈ s, MvPolynomial.monomial (u j) (c j)) =
        MvPolynomial.monomial (∑ j ∈ s, u j) (∏ j ∈ s, c j) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      MvPolynomial.monomial_mul_monomial]

private lemma finset_sum_finsupp_apply {ι κ : Type*} (s : Finset κ) (x : κ → (ι →₀ ℕ)) (l : ι) :
    (∑ j ∈ s, x j) l = ∑ j ∈ s, x j l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma coeff_prod_mv_eq_sum_bounded {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (F : ι → MvPolynomial ι R) (d : ι →₀ ℕ) :
    (∏ j : ι, F j).coeff d =
      ∑ x ∈ Fintype.piFinset (fun _ : ι ↦
          (Fintype.piFinset (fun l : ι ↦ Finset.Iic (d l))).map
            Finsupp.equivFunOnFinite.symm.toEmbedding),
        if ∑ j : ι, x j = d then ∏ j : ι, (F j).coeff (x j) else 0 := by
  let B : Finset (ι →₀ ℕ) :=
    (Fintype.piFinset (fun l : ι ↦ Finset.Iic (d l))).map
      Finsupp.equivFunOnFinite.symm.toEmbedding
  have hprod :
      (∏ j : ι, F j) =
        ∑ x ∈ Fintype.piFinset (fun j : ι ↦ (F j).support),
          MvPolynomial.monomial (∑ j : ι, x j) (∏ j : ι, (F j).coeff (x j)) := by
    conv_lhs =>
      arg 2
      ext j
      rw [MvPolynomial.as_sum (F j)]
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun x _ ↦ prod_monomial_mv x (fun j ↦ (F j).coeff (x j))
  rw [hprod, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  let S₁ : Finset (ι → (ι →₀ ℕ)) := Fintype.piFinset (fun j : ι ↦ (F j).support)
  let S₂ : Finset (ι → (ι →₀ ℕ)) := Fintype.piFinset (fun _ : ι ↦ B)
  let g : (ι → (ι →₀ ℕ)) → R :=
    fun x ↦ if ∑ j : ι, x j = d then ∏ j : ι, (F j).coeff (x j) else 0
  change ∑ x ∈ S₁, g x = ∑ x ∈ S₂, g x
  have h1 : ∑ x ∈ S₁, g x = ∑ x ∈ S₁ ∩ S₂, g x := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun x hx₁ hx_not ↦ ?_
    have hx₂ : x ∉ S₂ := fun hx₂ ↦ hx_not (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩)
    have hsum_ne : ∑ j : ι, x j ≠ d := by
      intro hsum_eq
      apply hx₂
      rw [Fintype.mem_piFinset]
      intro j
      simp only [B, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Iic,
        Equiv.coe_toEmbedding]
      refine ⟨fun l ↦ x j l, fun l ↦ ?_, by ext l; rfl⟩
      have hle : x j l ≤ ∑ j' : ι, x j' l :=
        Finset.single_le_sum (f := fun j' ↦ x j' l) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hcongr : (∑ j' : ι, x j') l = d l := DFunLike.congr_fun hsum_eq l
      rw [finset_sum_finsupp_apply] at hcongr
      exact hle.trans_eq hcongr
    simp [g, hsum_ne]
  have h2 : ∑ x ∈ S₂, g x = ∑ x ∈ S₁ ∩ S₂, g x := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun x hx₂ hx_not ↦ ?_
    have hx₁ : x ∉ S₁ := fun hx₁ ↦ hx_not (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩)
    simp only [S₁, Fintype.mem_piFinset, not_forall] at hx₁
    obtain ⟨j, hj⟩ := hx₁
    have hcoeff0 : (F j).coeff (x j) = 0 := MvPolynomial.notMem_support_iff.mp hj
    have hprod0 : ∏ j' : ι, (F j').coeff (x j') = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hcoeff0
    simp [g, hprod0]
  exact h1.trans h2.symm

/-- Agreement of the polynomial extension `Krawtchouk.mvPoly` with `Krawtchouk.mvCoeff` at
integer tuples $\xi \in \mathbb{N}^\iota$ when row $i_0$ of $h$ is identically $1$ and
$\sum_{i \in \iota} \alpha_i = \sum_{j \in \iota} \xi_j$. -/
theorem mvPoly_natCast_eq_mvCoeff {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] {h : ι → ι → R} {i₀ : ι} (hh : ∀ j : ι, h i₀ j = 1)
    {α ξ : ι → ℕ} (hsum : ∑ i : ι, α i = ∑ j : ι, ξ j) :
    mvPoly h i₀ α (fun j ↦ (ξ j : R)) = mvCoeff h α ξ := by
  rw [mvCoeff_reduced hh hsum, mvPoly_def]
  let P : ι → MvPolynomial ι R := fun j ↦
    (1 + ∑ l ∈ Finset.univ.erase i₀, MvPolynomial.C (h l j) * MvPolynomial.X l) ^ ξ j
  let d' : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun l ↦ if l = i₀ then 0 else α l)
  let B : Finset (ι →₀ ℕ) :=
    (Fintype.piFinset (fun l : ι ↦ Finset.Iic (d' l))).map
      Finsupp.equivFunOnFinite.symm.toEmbedding
  let S_x : Finset (ι → (ι →₀ ℕ)) :=
    {x ∈ Fintype.piFinset (fun _ : ι ↦ B) | ∑ j : ι, x j = d'}
  let S_r : Finset (ι → ι → ℕ) :=
    Fintype.piFinset (fun l : ι ↦ if l = i₀ then {0} else Finset.piAntidiag Finset.univ (α l))
  have hd'_apply (l : ι) : d' l = if l = i₀ then 0 else α l := rfl
  have hprod :
      (∏ j : ι, P j).coeff d' = ∑ x ∈ S_x, ∏ j : ι, (P j).coeff (x j) := by
    rw [coeff_prod_mv_eq_sum_bounded P d', Finset.sum_filter]
  rw [hprod]
  symm
  refine Finset.sum_bij (fun x _ l j ↦ x j l) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [S_x, Finset.mem_filter, Fintype.mem_piFinset] at hx
    rcases hx with ⟨_, hsum_x⟩
    rw [Fintype.mem_piFinset]
    intro l
    have hsum_l : ∑ j : ι, x j l = d' l := by
      have hc := DFunLike.congr_fun hsum_x l
      rwa [finset_sum_finsupp_apply] at hc
    by_cases hl : l = i₀
    · subst hl
      simp only [hd'_apply, ↓reduceIte, Finset.sum_eq_zero_iff, Finset.mem_univ,
        forall_true_left] at hsum_l
      simp only [↓reduceIte, Finset.mem_singleton]
      ext j
      exact hsum_l j
    · rw [ite_eq_right hl, Finset.mem_piAntidiag]
      refine ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
      rw [hsum_l, hd'_apply, ite_eq_right hl]
  · intro x₁ _ x₂ _ heq
    ext j l
    exact congrFun (congrFun heq l) j
  · intro r hr
    rw [Fintype.mem_piFinset] at hr
    let x : ι → (ι →₀ ℕ) := fun j ↦ Finsupp.equivFunOnFinite.symm (fun l ↦ r l j)
    have hrow_sum (l : ι) : ∑ j : ι, r l j = d' l := by
      have hrl := hr l
      by_cases hl : l = i₀
      · subst hl
        simp only [↓reduceIte, Finset.mem_singleton] at hrl
        simp [hrl, hd'_apply]
      · rw [ite_eq_right hl, Finset.mem_piAntidiag] at hrl
        rw [hd'_apply, ite_eq_right hl]
        exact hrl.1
    have hx_mem : x ∈ S_x := by
      simp only [S_x, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [B, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Iic,
          Equiv.coe_toEmbedding]
        refine ⟨fun l ↦ r l j, fun l ↦ ?_, rfl⟩
        rw [← hrow_sum l]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      · ext l
        rw [finset_sum_finsupp_apply]
        exact hrow_sum l
    exact ⟨x, hx_mem, rfl⟩
  · intro x hx
    simp only [S_x, Finset.mem_filter] at hx
    rcases hx with ⟨_, hsum_x⟩
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hxi₀ : x j i₀ = 0 := by
      have hc := DFunLike.congr_fun hsum_x i₀
      rw [finset_sum_finsupp_apply, hd'_apply] at hc
      simp only [↓reduceIte, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left] at hc
      exact hc j
    exact coeff_one_add_sum_erase_pow i₀ (fun l ↦ h l j) (ξ j) hxi₀

end MultivariateDefinitions

/-! ### Diaconis–Griffiths Multinomial Orthogonality -/

section MultinomialOrthogonality

private noncomputable def sumFinsupp {ι : Type*} [Fintype ι] (α β : ι → ℕ) : (ι ⊕ ι) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim α β)

private lemma sumFinsupp_apply_inl {ι : Type*} [Fintype ι] (α β : ι → ℕ) (l : ι) :
    sumFinsupp α β (.inl l) = α l :=
  rfl

private lemma sumFinsupp_apply_inr {ι : Type*} [Fintype ι] (α β : ι → ℕ) (k : ι) :
    sumFinsupp α β (.inr k) = β k :=
  rfl

private lemma coeff_rename_inl_mul_rename_inr {ι R : Type*} [Fintype ι] [CommSemiring R]
    (P Q : MvPolynomial ι R) (α β : ι → ℕ) :
    (MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr Q).coeff (sumFinsupp α β) =
      P.coeff (Finsupp.equivFunOnFinite.symm α) * Q.coeff (Finsupp.equivFunOnFinite.symm β) := by
  classical
  have hexpand :
      MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr Q =
        ∑ u ∈ P.support, ∑ v ∈ Q.support,
          MvPolynomial.monomial (u.mapDomain Sum.inl + v.mapDomain Sum.inr)
            (P.coeff u * Q.coeff v) := by
    conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.monomial_mul_monomial]
  rw [hexpand, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  let u₀ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  let v₀ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm β
  have hiff (u v : ι →₀ ℕ) :
      u.mapDomain Sum.inl + v.mapDomain Sum.inr = sumFinsupp α β ↔ u = u₀ ∧ v = v₀ := by
    constructor
    · intro h
      constructor
      · ext l
        have hl := DFunLike.congr_fun h (.inl l)
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero, sumFinsupp_apply_inl] at hl
        exact hl
      · ext k
        have hk := DFunLike.congr_fun h (.inr k)
        rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add,
          sumFinsupp_apply_inr] at hk
        exact hk
    · rintro ⟨rfl, rfl⟩
      ext (l | k)
      · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
        rfl
      · rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]
        rfl
  have hinner (u : ι →₀ ℕ) :
      (∑ v ∈ Q.support,
        if u.mapDomain Sum.inl + v.mapDomain Sum.inr = sumFinsupp α β then
          P.coeff u * Q.coeff v
        else 0) =
      if u = u₀ then P.coeff u₀ * Q.coeff v₀ else 0 := by
    by_cases hu : u = u₀
    · subst hu
      by_cases hv₀ : v₀ ∈ Q.support
      · rw [Finset.sum_eq_single v₀]
        · simp [hiff]
        · intro v _ hvne
          rw [ite_eq_right]
          intro h
          exact hvne ((hiff u₀ v).mp h).2
        · intro hnot
          exact absurd hv₀ hnot
      · have hq0 : Q.coeff v₀ = 0 := MvPolynomial.notMem_support_iff.mp hv₀
        simp only [hq0, mul_zero, ite_self]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [ite_eq_right]
        intro h
        exact hv₀ (((hiff u₀ v).mp h).2 ▸ hv)
    · rw [ite_eq_right hu]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [ite_eq_right]
      intro h
      exact hu ((hiff u v).mp h).1
  simp_rw [hinner]
  dsimp only [u₀, v₀]
  by_cases hu₀ : u₀ ∈ P.support
  · rw [Finset.sum_eq_single u₀]
    · simp [u₀]
    · intro u _ hune
      rw [ite_eq_right hune]
    · intro hnot
      exact absurd hu₀ hnot
  · have hp0 : P.coeff u₀ = 0 := MvPolynomial.notMem_support_iff.mp hu₀
    change ∑ u ∈ P.support, (if u = u₀ then P.coeff u₀ * Q.coeff v₀ else 0) =
      P.coeff u₀ * Q.coeff v₀
    rw [hp0, zero_mul]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [ite_eq_right]
    intro heq
    exact hu₀ (heq ▸ hu)

/-- Bivariate generating-function orthogonality identity in `MvPolynomial (ι ⊕ ι) R`:
for any row-orthogonal matrix $h$ satisfying
$\sum_{j \in \iota} h_{l, j} h_{k, j} p_j = \delta_{l, k} a_k$,
$$\sum_{\gamma \in \Delta_n(\iota)} \mathrm{multinomialProb}(p, \gamma)\,
  G_h(w; \gamma) G_h(u; \gamma)
  = \Bigl(\sum_{k \in \iota} a_k w_k u_k\Bigr)^n.$$ -/
theorem sum_multinomialProb_smul_rename_mvGenFun {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (h : ι → ι → R) (p a : ι → R)
    (horth : ∀ l k : ι, ∑ j : ι, h l j * h k j * p j = if l = k then a k else 0) (n : ℕ) :
    (∑ γ ∈ Finset.piAntidiag Finset.univ n,
      multinomialProb p γ •
        (MvPolynomial.rename Sum.inl (mvGenFun h γ) *
          MvPolynomial.rename Sum.inr (mvGenFun h γ))) =
      (∑ k : ι, MvPolynomial.C (a k) * MvPolynomial.X (.inl k) * MvPolynomial.X (.inr k)) ^ n := by
  let F : ι → MvPolynomial (ι ⊕ ι) R := fun j ↦
    MvPolynomial.C (p j) *
      (∑ l : ι, MvPolynomial.C (h l j) * MvPolynomial.X (.inl l)) *
      (∑ k : ι, MvPolynomial.C (h k j) * MvPolynomial.X (.inr k))
  have hsum_F :
      ∑ j : ι, F j =
        ∑ k : ι, MvPolynomial.C (a k) * MvPolynomial.X (.inl k) * MvPolynomial.X (.inr k) := by
    have hexpand (j : ι) :
        F j = ∑ k : ι, ∑ l : ι,
          MvPolynomial.C (h l j * h k j * p j) * MvPolynomial.X (.inl l) *
            MvPolynomial.X (.inr k) := by
      simp only [F, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [map_mul]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, horth]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      simp [hlk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [← hsum_F, Finset.sum_pow_eq_sum_piAntidiag Finset.univ F n]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, multinomialProb_def, map_mul, map_natCast, map_prod]
  simp only [map_pow, mvGenFun_def, map_prod, map_pow, map_sum, map_mul, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq, MvPolynomial.rename_X, F]
  rw [mul_assoc, ← mul_assoc (∏ j : ι, MvPolynomial.C (p j) ^ γ j), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [mul_pow, mul_pow]

/-- **Diaconis–Griffiths multinomial orthogonality** over an arbitrary commutative ring $R$:
for any matrix $h : \iota \to \iota \to R$ and weights $p, a : \iota \to R$ satisfying
$\sum_{j \in \iota} h_{l, j} h_{k, j} p_j = \delta_{l, k} a_k$, and any $\alpha, \beta$ in the
discrete simplex `Finset.piAntidiag Finset.univ n`,
$$\sum_{\gamma \in \Delta_n(\iota)} \mathrm{multinomialProb}(p, \gamma)\,
  \mathrm{mvCoeff}(h, \alpha, \gamma)\, \mathrm{mvCoeff}(h, \beta, \gamma)
  = \delta_{\alpha, \beta} \binom{n}{\alpha} \prod_{k \in \iota} a_k^{\alpha_k}.$$ -/
theorem sum_multinomialProb_mul_mvCoeff {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (h : ι → ι → R) (p a : ι → R)
    (horth : ∀ l k : ι, ∑ j : ι, h l j * h k j * p j = if l = k then a k else 0)
    {n : ℕ} {α β : ι → ℕ}
    (hα : α ∈ Finset.piAntidiag Finset.univ n)
    (hβ : β ∈ Finset.piAntidiag Finset.univ n) :
    ∑ γ ∈ Finset.piAntidiag Finset.univ n,
      multinomialProb p γ * mvCoeff h α γ * mvCoeff h β γ =
        if α = β then (Nat.multinomial Finset.univ α : R) * ∏ k : ι, a k ^ α k else 0 := by
  have hgen := congrArg (fun P : MvPolynomial (ι ⊕ ι) R ↦ P.coeff (sumFinsupp α β))
    (sum_multinomialProb_smul_rename_mvGenFun h p a horth n)
  rw [MvPolynomial.coeff_sum] at hgen
  have hlhs :
      (∑ γ ∈ Finset.piAntidiag Finset.univ n,
        (multinomialProb p γ •
          (MvPolynomial.rename Sum.inl (mvGenFun h γ) *
            MvPolynomial.rename Sum.inr (mvGenFun h γ))).coeff (sumFinsupp α β)) =
      ∑ γ ∈ Finset.piAntidiag Finset.univ n,
        multinomialProb p γ * mvCoeff h α γ * mvCoeff h β γ := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul,
      coeff_rename_inl_mul_rename_inr, mvCoeff_def, mvCoeff_def, mul_assoc]
  rw [hlhs, Finset.sum_pow_eq_sum_piAntidiag Finset.univ _ n, MvPolynomial.coeff_sum] at hgen
  have hmon (δ : ι → ℕ) :
      ((Nat.multinomial Finset.univ δ : MvPolynomial (ι ⊕ ι) R) *
        ∏ k : ι, (MvPolynomial.C (a k) * MvPolynomial.X (.inl k) * MvPolynomial.X (.inr k)) ^
          δ k).coeff (sumFinsupp α β) =
      if sumFinsupp δ δ = sumFinsupp α β then
        (Nat.multinomial Finset.univ δ : R) * ∏ k : ι, a k ^ δ k
      else 0 := by
    have hmeq :
        (Nat.multinomial Finset.univ δ : MvPolynomial (ι ⊕ ι) R) *
          ∏ k : ι, (MvPolynomial.C (a k) * MvPolynomial.X (.inl k) * MvPolynomial.X (.inr k)) ^
            δ k =
          MvPolynomial.monomial (sumFinsupp δ δ)
            ((Nat.multinomial Finset.univ δ : R) * ∏ k : ι, a k ^ δ k) := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_natCast, map_prod,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
      simp only [sumFinsupp_apply_inl, sumFinsupp_apply_inr, map_pow]
      rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
      rw [mul_pow, mul_pow, mul_assoc]
    rw [hmeq, MvPolynomial.coeff_monomial]
  simp_rw [hmon] at hgen
  have hiff (δ : ι → ℕ) : sumFinsupp δ δ = sumFinsupp α β ↔ δ = α ∧ α = β := by
    constructor
    · intro hsum
      have hδα : δ = α := by
        ext l
        exact DFunLike.congr_fun hsum (.inl l)
      have hδβ : δ = β := by
        ext k
        exact DFunLike.congr_fun hsum (.inr k)
      exact ⟨hδα, hδα.symm.trans hδβ⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hgen]
  by_cases hαβ : α = β
  · subst hαβ
    rw [ite_eq_left rfl, Finset.sum_eq_single α]
    · simp
    · intro δ _ hδα
      rw [ite_eq_right]
      intro hsum
      exact hδα ((hiff δ).mp hsum).1
    · intro hnot
      exact absurd hβ hnot
  · rw [ite_eq_right hαβ]
    refine Finset.sum_eq_zero fun δ _ ↦ ?_
    rw [ite_eq_right]
    intro hsum
    exact hαβ ((hiff δ).mp hsum).2

/-- Diagonal squared-norm specialization of `Krawtchouk.sum_multinomialProb_mul_mvCoeff`. -/
theorem sum_multinomialProb_mul_mvCoeff_self {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (h : ι → ι → R) (p a : ι → R)
    (horth : ∀ l k : ι, ∑ j : ι, h l j * h k j * p j = if l = k then a k else 0)
    {n : ℕ} {α : ι → ℕ} (hα : α ∈ Finset.piAntidiag Finset.univ n) :
    ∑ γ ∈ Finset.piAntidiag Finset.univ n,
      multinomialProb p γ * mvCoeff h α γ * mvCoeff h α γ =
        (Nat.multinomial Finset.univ α : R) * ∏ k : ι, a k ^ α k := by
  simpa using sum_multinomialProb_mul_mvCoeff h p a horth hα hα

/-- Off-diagonal vanishing specialization of `Krawtchouk.sum_multinomialProb_mul_mvCoeff`. -/
theorem sum_multinomialProb_mul_mvCoeff_of_ne {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (h : ι → ι → R) (p a : ι → R)
    (horth : ∀ l k : ι, ∑ j : ι, h l j * h k j * p j = if l = k then a k else 0)
    {n : ℕ} {α β : ι → ℕ}
    (hα : α ∈ Finset.piAntidiag Finset.univ n)
    (hβ : β ∈ Finset.piAntidiag Finset.univ n) (hne : α ≠ β) :
    ∑ γ ∈ Finset.piAntidiag Finset.univ n,
      multinomialProb p γ * mvCoeff h α γ * mvCoeff h β γ = 0 := by
  simpa [hne] using sum_multinomialProb_mul_mvCoeff h p a horth hα hβ

end MultinomialOrthogonality

/-! ### Univariate Binary Specialization and Concrete Witnesses -/

section BinaryBridgeAndWitnesses

/-- The $2 \times 2$ binary character matrix $\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$
over $\mathbb{Z}$. -/
def finTwoSignMatrix : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![1, -1]]

/-- Definitional unfolding of `Krawtchouk.finTwoSignMatrix`. -/
theorem finTwoSignMatrix_def : finTwoSignMatrix = ![![1, 1], ![1, -1]] :=
  rfl

/-- Entry $(0, 0)$ of `Krawtchouk.finTwoSignMatrix`. -/
@[simp, grind =]
theorem finTwoSignMatrix_apply_zero_zero : finTwoSignMatrix 0 0 = 1 :=
  rfl

/-- Entry $(0, 1)$ of `Krawtchouk.finTwoSignMatrix`. -/
@[simp, grind =]
theorem finTwoSignMatrix_apply_zero_one : finTwoSignMatrix 0 1 = 1 :=
  rfl

/-- Entry $(1, 0)$ of `Krawtchouk.finTwoSignMatrix`. -/
@[simp, grind =]
theorem finTwoSignMatrix_apply_one_zero : finTwoSignMatrix 1 0 = 1 :=
  rfl

/-- Entry $(1, 1)$ of `Krawtchouk.finTwoSignMatrix`. -/
@[simp, grind =]
theorem finTwoSignMatrix_apply_one_one : finTwoSignMatrix 1 1 = -1 :=
  rfl

/-- **Univariate binary bridge**: for $\alpha = (n - j, j)$ and $\beta = (n - i, i)$ in
$\Delta_n(\mathrm{Fin}\, 2)$, the two-variable Krawtchouk coefficient for
`Krawtchouk.finTwoSignMatrix` equals the binary coding-theoretic Krawtchouk polynomial
`TauCeti.krawtchouk 2 n (α 1) (β 1)`. -/
theorem mvCoeff_finTwo_eq_tauCeti_two {n : ℕ} {α β : Fin 2 → ℕ}
    (hα : α 0 + α 1 = n) (hβ : β 0 + β 1 = n) :
    mvCoeff finTwoSignMatrix α β = TauCeti.krawtchouk 2 n (α 1) (β 1) := by
  let f : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ)) ![1, Polynomial.X]
  have hf_gen :
      f (mvGenFun finTwoSignMatrix β) =
        (1 + Polynomial.X) ^ (n - β 1) * (1 - Polynomial.X) ^ (β 1) := by
    simp only [f, mvGenFun_def, Fin.prod_univ_two, Fin.sum_univ_two,
      finTwoSignMatrix_apply_zero_zero, finTwoSignMatrix_apply_zero_one,
      finTwoSignMatrix_apply_one_zero, finTwoSignMatrix_apply_one_one,
      map_one, map_neg, one_mul, neg_one_mul, map_mul, map_pow, map_add,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hβ0 : β 0 = n - β 1 := by omega
    rw [hβ0, ← sub_eq_add_neg]
  have htau :
      (((1 + Polynomial.X) ^ (n - β 1) * (1 - Polynomial.X) ^ (β 1) : Polynomial ℤ)).coeff (α 1) =
        TauCeti.krawtchouk 2 n (α 1) (β 1) := by
    have hg := TauCeti.coeff_krawtchouk_generating 2 n (α 1) (β 1)
    have h2 : (2 : Polynomial ℤ) - 1 = 1 := by norm_num
    simpa only [Nat.cast_ofNat, h2, one_mul] using hg
  rw [← htau, ← hf_gen]
  have hf_mon (u : Fin 2 →₀ ℕ) (r : ℤ) :
      (f (MvPolynomial.monomial u r)).coeff (α 1) = if u 1 = α 1 then r else 0 := by
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      eq_intCast, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow]
    by_cases hu : u 1 = α 1
    · rw [hu]
      simp
    · have hne : α 1 ≠ u 1 := Ne.symm hu
      simp [hu, hne]
  have hf_sum :
      (f (mvGenFun finTwoSignMatrix β)).coeff (α 1) =
        ∑ u ∈ (mvGenFun finTwoSignMatrix β).support,
          if u 1 = α 1 then (mvGenFun finTwoSignMatrix β).coeff u else 0 := by
    conv_lhs => rw [MvPolynomial.as_sum (mvGenFun finTwoSignMatrix β)]
    rw [map_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun u _ ↦ hf_mon u _
  rw [hf_sum, mvCoeff_def]
  have hhom := isHomogeneous_mvGenFun finTwoSignMatrix β
  symm
  refine sum_support_ite_eq_coeff (mvGenFun finTwoSignMatrix β) (fun u ↦ u 1)
    (Finsupp.equivFunOnFinite.symm α) fun u hu hu1 ↦ ?_
  have hdeg : u 0 + u 1 = n := by
    have hw := hhom (MvPolynomial.mem_support_iff.mp hu)
    rw [Finsupp.weight_apply,
      Finsupp.sum_of_support_subset u (Finset.subset_univ _) (fun _ e ↦ e • (1 : Fin 2 → ℕ) _)
        (fun _ _ ↦ by simp)] at hw
    simp only [Pi.one_apply, smul_eq_mul, mul_one, Fin.sum_univ_two] at hw
    omega
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hu1
  have hu0 : u 0 = α 0 := by omega
  ext i
  fin_cases i
  · exact hu0
  · exact hu1

/-- Ring-general univariate binary bridge: over any commutative ring $R$, any $2 \times 2$
matrix $h : \mathrm{Fin}\, 2 \to \mathrm{Fin}\, 2 \to R$ with entries
$\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ satisfies
`mvCoeff h α β = (TauCeti.krawtchouk 2 n (α 1) (β 1) : R)` whenever $\alpha_0 + \alpha_1 = n$
and $\beta_0 + \beta_1 = n$. -/
theorem mvCoeff_finTwo_cast_eq_tauCeti_two {R : Type*} [CommRing R] (h : Fin 2 → Fin 2 → R)
    (h00 : h 0 0 = 1) (h01 : h 0 1 = 1) (h10 : h 1 0 = 1) (h11 : h 1 1 = -1)
    {n : ℕ} {α β : Fin 2 → ℕ} (hα : α 0 + α 1 = n) (hβ : β 0 + β 1 = n) :
    mvCoeff h α β = (TauCeti.krawtchouk 2 n (α 1) (β 1) : R) := by
  have heq : h = fun l j ↦ Int.castRingHom R (finTwoSignMatrix l j) := by
    ext l j
    fin_cases l <;> fin_cases j <;> simp [h00, h01, h10, h11]
  rw [heq, ← map_mvCoeff (Int.castRingHom R), mvCoeff_finTwo_eq_tauCeti_two hα hβ]
  rfl

/-- Concrete $3 \times 3$ rational orthogonal character matrix
$\begin{pmatrix} 1 & 1 & 1 \\ 1 & 0 & -1 \\ 1 & -1 & 1 \end{pmatrix}$ with first row $(1, 1, 1)$. -/
def finThreeOrthoMatrix : Fin 3 → Fin 3 → ℚ :=
  ![![1, 1, 1], ![1, 0, -1], ![1, -1, 1]]

/-- Concrete positive probability distribution $(\tfrac{1}{4}, \tfrac{1}{2}, \tfrac{1}{4})$
on $\mathrm{Fin}\, 3$ orthogonalizing `Krawtchouk.finThreeOrthoMatrix`. -/
def finThreeOrthoWeights : Fin 3 → ℚ :=
  ![1 / 4, 1 / 2, 1 / 4]

/-- Squared row norms $(1, \tfrac{1}{2}, 1)$ of `Krawtchouk.finThreeOrthoMatrix` under
`Krawtchouk.finThreeOrthoWeights`. -/
def finThreeOrthoNorms : Fin 3 → ℚ :=
  ![1, 1 / 2, 1]

private lemma finThreeOrthoMatrix_horth :
    ∀ l k : Fin 3,
      ∑ j : Fin 3, finThreeOrthoMatrix l j * finThreeOrthoMatrix k j * finThreeOrthoWeights j =
        if l = k then finThreeOrthoNorms k else 0 := by
  intro l k
  fin_cases l <;> fin_cases k <;>
    simp [Fin.sum_univ_three, finThreeOrthoMatrix, finThreeOrthoWeights, finThreeOrthoNorms] <;>
    norm_num

private lemma mvPoly_finThreeOrthoMatrix_zero_one_one (ξ : Fin 3 → ℚ) :
    mvPoly finThreeOrthoMatrix 0 ![0, 1, 1] ξ =
      ξ 0 * (ξ 0 - 1) - ξ 0 * ξ 1 + ξ 1 * ξ 2 - ξ 2 * (ξ 2 - 1) := by
  rw [mvPoly_def]
  let S_r := Fintype.piFinset (fun l : Fin 3 ↦
    if l = (0 : Fin 3) then ({0} : Finset (Fin 3 → ℕ))
    else Finset.piAntidiag Finset.univ ((![0, 1, 1] : Fin 3 → ℕ) l))
  have hS_r :
      S_r =
        Fintype.piFinset (fun l : Fin 3 ↦
          if l = (0 : Fin 3) then ({0} : Finset (Fin 3 → ℕ))
          else Finset.univ.image (fun j : Fin 3 ↦ (Pi.single j 1 : Fin 3 → ℕ))) := by
    refine congrArg Fintype.piFinset (funext fun l ↦ ?_)
    fin_cases l
    · rfl
    · dsimp only
      exact congrArg (if (1 : Fin 3) = 0 then {0} else ·) piAntidiag_univ_one
    · dsimp only
      exact congrArg (if (⟨2, by omega⟩ : Fin 3) = 0 then {0} else ·) piAntidiag_univ_one
  let pairToR : Fin 3 × Fin 3 → Fin 3 → Fin 3 → ℕ :=
    fun p ↦ ![0, Pi.single p.1 1, Pi.single p.2 1]
  have hsum :
      (∑ r ∈ S_r,
        ∏ j : Fin 3,
          algebraMap ℚ ℚ
            ((∏ l ∈ Finset.univ.erase (0 : Fin 3), ((r l j).factorial : ℚ))⁻¹) *
            (descPochhammer ℚ (∑ l ∈ Finset.univ.erase (0 : Fin 3), r l j)).eval (ξ j) *
            ∏ l ∈ Finset.univ.erase (0 : Fin 3), finThreeOrthoMatrix l j ^ r l j) =
      ∑ p : Fin 3 × Fin 3,
        ∏ j : Fin 3,
          ((∏ l ∈ Finset.univ.erase (0 : Fin 3), ((pairToR p l j).factorial : ℚ))⁻¹) *
            (descPochhammer ℚ (∑ l ∈ Finset.univ.erase (0 : Fin 3), pairToR p l j)).eval (ξ j) *
            ∏ l ∈ Finset.univ.erase (0 : Fin 3), finThreeOrthoMatrix l j ^ pairToR p l j := by
    rw [hS_r]
    symm
    refine Finset.sum_bij (fun p _ ↦ pairToR p) ?_ ?_ ?_ ?_
    · intro p _
      rw [Fintype.mem_piFinset]
      intro l
      fin_cases l
      · simp [pairToR]
      · rw [ite_eq_right (by decide)]
        exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩
      · rw [ite_eq_right (by decide)]
        exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩
    · intro p₁ _ p₂ _ heq
      have h1 : (Pi.single p₁.1 1 : Fin 3 → ℕ) = Pi.single p₂.1 1 := congrFun heq 1
      have h2 : (Pi.single p₁.2 1 : Fin 3 → ℕ) = Pi.single p₂.2 1 := congrFun heq 2
      have hp1 : p₁.1 = p₂.1 := by
        have hc := congrFun h1 p₁.1
        by_contra hne
        simp [Ne.symm hne] at hc
      have hp2 : p₁.2 = p₂.2 := by
        have hc := congrFun h2 p₁.2
        by_contra hne
        simp [Ne.symm hne] at hc
      exact Prod.ext hp1 hp2
    · intro r hr
      rw [Fintype.mem_piFinset] at hr
      have hr0 : r 0 = 0 := by
        have h := hr 0
        simpa using h
      have hr1 := hr 1
      rw [ite_eq_right (by decide), Finset.mem_image] at hr1
      obtain ⟨j₁, _, hj₁⟩ := hr1
      have hr2 := hr 2
      rw [ite_eq_right (by decide), Finset.mem_image] at hr2
      obtain ⟨j₂, _, hj₂⟩ := hr2
      refine ⟨(j₁, j₂), Finset.mem_univ _, ?_⟩
      ext l j
      fin_cases l
      · simp [pairToR, hr0]
      · simp [pairToR, hj₁]
      · simp [pairToR, hj₂]
    · intro p _
      simp
  rw [hsum]
  have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by
    ext l
    fin_cases l <;> simp
  have hdp2 (x : ℚ) : (descPochhammer ℚ 2).eval x = x * (x - 1) := by
    rw [descPochhammer_succ_eval, descPochhammer_one, Polynomial.eval_X, Nat.cast_one]
  rw [Fintype.sum_prod_type]
  simp only [herase, Fin.sum_univ_three, Fin.prod_univ_three,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    pairToR, finThreeOrthoMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, inv_one,
    descPochhammer_zero, descPochhammer_one, hdp2, Polynomial.eval_one, Polynomial.eval_X,
    pow_zero, pow_one, zero_add, add_zero]
  ring

/-- Concrete non-vacuity witness on $\mathrm{Fin}\, 3$ over $\mathbb{Q}$:
1. Stars-and-bars simplex cardinality $\lvert \Delta_2(\mathrm{Fin}\, 3) \rvert = 6$.
2. Nonzero diagonal multinomial orthogonality norm $1$ at $\alpha = (0, 1, 1)$ and vanishing
   off-diagonal pairing at $\alpha = (0, 1, 1) \ne (1, 1, 0) = \beta$.
3. Exact agreement of `mvPoly` with `mvCoeff` at $\xi = (1, 1, 0)$ (both equal $-1$) and
   non-integer rational evaluation `mvPoly ... ![2, 1 / 2, 0] = 1 ≠ 0`. -/
theorem exists_mvKrawtchouk_finThree_witness :
    (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 2).card = 6 ∧
      (∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 2,
        multinomialProb finThreeOrthoWeights γ *
          mvCoeff finThreeOrthoMatrix ![0, 1, 1] γ *
          mvCoeff finThreeOrthoMatrix ![0, 1, 1] γ) = 1 ∧
      (∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 2,
        multinomialProb finThreeOrthoWeights γ *
          mvCoeff finThreeOrthoMatrix ![0, 1, 1] γ *
          mvCoeff finThreeOrthoMatrix ![1, 1, 0] γ) = 0 ∧
      mvPoly finThreeOrthoMatrix 0 ![0, 1, 1] (fun j ↦ (![1, 1, 0] j : ℚ)) = -1 ∧
      mvCoeff finThreeOrthoMatrix ![0, 1, 1] ![1, 1, 0] = -1 ∧
      mvPoly finThreeOrthoMatrix 0 ![0, 1, 1] ![2, 1 / 2, 0] = 1 := by
  have hcard : (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 2).card = 6 := by
    rw [card_piAntidiag_univ]
    decide
  have hα_mem : (![0, 1, 1] : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ 2 := by
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
    simp [Fin.sum_univ_three]
  have hβ_mem : (![1, 1, 0] : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ 2 := by
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
    simp [Fin.sum_univ_three]
  have horth_diag :
      (∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 2,
        multinomialProb finThreeOrthoWeights γ *
          mvCoeff finThreeOrthoMatrix ![0, 1, 1] γ *
          mvCoeff finThreeOrthoMatrix ![0, 1, 1] γ) = 1 := by
    rw [sum_multinomialProb_mul_mvCoeff_self finThreeOrthoMatrix finThreeOrthoWeights
      finThreeOrthoNorms finThreeOrthoMatrix_horth hα_mem,
      Nat.multinomial_univ_three, Fin.prod_univ_three]
    simp [finThreeOrthoNorms]
  have horth_off :
      (∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 2,
        multinomialProb finThreeOrthoWeights γ *
          mvCoeff finThreeOrthoMatrix ![0, 1, 1] γ *
          mvCoeff finThreeOrthoMatrix ![1, 1, 0] γ) = 0 := by
    refine sum_multinomialProb_mul_mvCoeff_of_ne finThreeOrthoMatrix finThreeOrthoWeights
      finThreeOrthoNorms finThreeOrthoMatrix_horth hα_mem hβ_mem ?_
    intro heq
    have h0 := congrFun heq 0
    simp at h0
  have hpoly_int :
      mvPoly finThreeOrthoMatrix 0 ![0, 1, 1] (fun j ↦ (![1, 1, 0] j : ℚ)) = -1 := by
    rw [mvPoly_finThreeOrthoMatrix_zero_one_one]
    simp
  have hcoeff_int : mvCoeff finThreeOrthoMatrix ![0, 1, 1] ![1, 1, 0] = -1 := by
    rw [← mvPoly_natCast_eq_mvCoeff (i₀ := 0)
      (fun j ↦ by fin_cases j <;> simp [finThreeOrthoMatrix])
      (by simp [Fin.sum_univ_three])]
    exact hpoly_int
  have hpoly_frac : mvPoly finThreeOrthoMatrix 0 ![0, 1, 1] ![2, 1 / 2, 0] = 1 := by
    rw [mvPoly_finThreeOrthoMatrix_zero_one_one]
    simp
    norm_num
  exact ⟨hcard, horth_diag, horth_off, hpoly_int, hcoeff_int, hpoly_frac⟩

/-- Concrete sharpness witnesses:
1. Degree-sum boundary vanishing: `mvCoeff finThreeOrthoMatrix ![1, 1, 0] ![1, 0, 0] = 0` because
   $\sum_i \alpha_i = 2 \ne 1 = \sum_j \xi_j$, whereas `mvPoly` does not vanish identically
   (`mvPoly finThreeOrthoMatrix 0 ![0, 1, 1] ![2, 1 / 2, 0] = 1 ≠ 0`).
2. Necessity of row orthogonality in `sum_multinomialProb_mul_mvCoeff`: for non-orthogonal
   weights $p' = (\tfrac{1}{2}, \tfrac{1}{4}, \tfrac{1}{4})$ on $\mathrm{Fin}\, 3$, the degree-$1$
   off-diagonal pairing between $(1, 0, 0)$ and $(0, 0, 1)$ equals $\tfrac{1}{2} \ne 0$. -/
theorem exists_mvKrawtchouk_sharpness_witnesses :
    mvCoeff finThreeOrthoMatrix ![1, 1, 0] ![1, 0, 0] = 0 ∧
      mvPoly finThreeOrthoMatrix 0 ![0, 1, 1] ![2, 1 / 2, 0] ≠ 0 ∧
      (∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
        multinomialProb ![1 / 2, 1 / 4, 1 / 4] γ *
          mvCoeff finThreeOrthoMatrix ![1, 0, 0] γ *
          mvCoeff finThreeOrthoMatrix ![0, 0, 1] γ) = 1 / 2 := by
  have hvanish : mvCoeff finThreeOrthoMatrix ![1, 1, 0] ![1, 0, 0] = 0 :=
    mvCoeff_eq_zero_of_sum_ne finThreeOrthoMatrix (by simp [Fin.sum_univ_three])
  have hpoly_ne : mvPoly finThreeOrthoMatrix 0 ![0, 1, 1] ![2, 1 / 2, 0] ≠ 0 := by
    rw [exists_mvKrawtchouk_finThree_witness.2.2.2.2.2]
    exact one_ne_zero
  have hnonorth :
      (∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
        multinomialProb ![1 / 2, 1 / 4, 1 / 4] γ *
          mvCoeff finThreeOrthoMatrix ![1, 0, 0] γ *
          mvCoeff finThreeOrthoMatrix ![0, 0, 1] γ) = 1 / 2 := by
    rw [piAntidiag_univ_one, Finset.sum_image]
    · simp only [Fin.sum_univ_three]
      have hprob (j : Fin 3) :
          multinomialProb (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℚ) (Pi.single j 1) =
            (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℚ) j := by
        rw [multinomialProb_def, Nat.multinomial_single, Nat.cast_one, one_mul,
          Finset.prod_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hα0 : (![1, 0, 0] : Fin 3 → ℕ) = Pi.single 0 1 := by
        ext k; fin_cases k <;> simp
      have hα2 : (![0, 0, 1] : Fin 3 → ℕ) = Pi.single 2 1 := by
        ext k; fin_cases k <;> simp
      rw [hprob 0, hprob 1, hprob 2, hα0, hα2,
        mvCoeff_single_single, mvCoeff_single_single, mvCoeff_single_single,
        mvCoeff_single_single, mvCoeff_single_single, mvCoeff_single_single]
      simp [finThreeOrthoMatrix]
    · intro j₁ _ j₂ _ heq
      have h1 := congrFun heq j₁
      by_contra hne
      simp [Ne.symm hne] at h1
  exact ⟨hvanish, hpoly_ne, hnonorth⟩

end BinaryBridgeAndWitnesses

end Krawtchouk

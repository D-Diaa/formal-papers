module

public import PaperLib.Combinatorics.Additive.Kakeya.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The Polynomial Method for Finite-Field Kakeya and Rich-Line Sets

This module develops the multivariate polynomial method for affine lines, Kakeya sets, and
quantitative $(\delta, \gamma)$-rich Kakeya sets over finite fields, proved completely under
standard Lean axioms:

1. **Univariate polynomial restriction along affine lines** (`PaperLib.MvPolynomial.lineRestrict`):
   for `y, x : σ → R` over a commutative semiring `R`, the `R`-algebra homomorphism
   `f ↦ f(y + X • x)` from `MvPolynomial σ R` to `Polynomial R`, its evaluation law
   `PaperLib.MvPolynomial.eval_lineRestrict`, its total-degree upper bound
   `PaperLib.MvPolynomial.degree_lineRestrict_le`, and its top-degree coefficient identity
   `PaperLib.MvPolynomial.coeff_lineRestrict_of_totalDegree_le` extracting
   `eval x (homogeneousComponent d f)`.
2. **Schwartz–Zippel zero-locus bounds and vanishing interpolation**:
   arbitrary-index zero-set bounds (`PaperLib.MvPolynomial.ncard_zeroSet_le_totalDegree_mul_pow`),
   uniqueness below field size
   (`PaperLib.MvPolynomial.eq_zero_of_totalDegree_lt_card_of_eval_eq_zero`), and
   parameter-counting vanishing interpolation in bounded-degree and homogeneous polynomial spaces
   (`PaperLib.MvPolynomial.exists_ne_zero_totalDegree_le_eval_eq_zero`,
   `PaperLib.MvPolynomial.exists_ne_zero_isHomogeneous_eval_eq_zero`).
3. **Dvir and Dvir–Alon–Tao finite-field Kakeya theorems**:
   line-cone vanishing
   (`PaperLib.MvPolynomial.IsHomogeneous.eval_eq_zero_of_ncard_paramLine_inter`),
   the quantitative $(\delta, \gamma)$-rich Kakeya bound
   (`PaperLib.Set.IsRichKakeya.multichoose_le_ncard`), the sharp Dvir–Alon–Tao binomial bound
   `(q + |σ| - 1).choose |σ| ≤ K.ncard` (`PaperLib.Set.IsKakeya.choose_le_ncard`), its factorial
   power corollary (`PaperLib.Set.IsKakeya.inv_factorial_mul_pow_le_ncard`), and dimension-`1`
   equality sharpness (`PaperLib.Set.isKakeya_fin_one_iff`,
   `PaperLib.Set.ncard_of_isKakeya_fin_one`).

## Main declarations

- `PaperLib.MvPolynomial.lineRestrict`, `PaperLib.MvPolynomial.lineRestrict_def`,
  `PaperLib.MvPolynomial.lineRestrict_X`, `PaperLib.MvPolynomial.lineRestrict_C`,
  `PaperLib.MvPolynomial.eval_lineRestrict`, `PaperLib.MvPolynomial.degree_lineRestrict_le`,
  `PaperLib.MvPolynomial.coeff_lineRestrict_of_totalDegree_le`,
  `PaperLib.MvPolynomial.IsHomogeneous.coeff_lineRestrict`.
- `PaperLib.MvPolynomial.ncard_zeroSet_le_totalDegree_mul_pow`,
  `PaperLib.MvPolynomial.eq_zero_of_totalDegree_lt_card_of_eval_eq_zero`,
  `PaperLib.MvPolynomial.exists_ne_zero_totalDegree_le_eval_eq_zero_finset`,
  `PaperLib.MvPolynomial.exists_ne_zero_totalDegree_le_eval_eq_zero`,
  `PaperLib.MvPolynomial.exists_ne_zero_isHomogeneous_eval_eq_zero_finset`,
  `PaperLib.MvPolynomial.exists_ne_zero_isHomogeneous_eval_eq_zero`,
  `PaperLib.MvPolynomial.IsHomogeneous.eval_eq_zero_of_ncard_paramLine_inter`.
- `PaperLib.Set.IsKakeya.choose_le_ncard`, `PaperLib.Set.IsKakeya.inv_factorial_mul_pow_le_ncard`,
  `PaperLib.Set.IsRichKakeya.multichoose_le_ncard`, `PaperLib.Set.isKakeya_fin_one_iff`,
  `PaperLib.Set.ncard_of_isKakeya_fin_one`.

## References

- Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*, SIAM J. Comput. **42** (2013), 2305–2328,
  `doi:10.1137/100783704`.
- J. S. Ellenberg, R. Oberlin, and T. Tao, *The Kakeya set and maximal conjectures for algebraic
  varieties over finite fields*, Mathematika **56** (2010), 1–25,
  `doi:10.1112/s0025579309000400`.
- N. Alon, M. B. Nathanson, and I. Ruzsa, *The Polynomial Method and Restricted Sums of Congruence
  Classes*, J. Number Theory **56** (1996), 404–417, `doi:10.1006/jnth.1996.0029`.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511755149`.
- S. Jukna, *Extremal Combinatorics*, 2nd ed., Springer, 2011, `doi:10.1007/978-3-642-17364-6`.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Univariate polynomial restriction along parametrized affine lines -/

section LineRestrict

variable {R σ : Type*} [CommSemiring R]

/-- Univariate restriction of a multivariate polynomial `f ∈ R[X_i : i ∈ σ]` along the affine line
`t ↦ y + t • x`, substituting `X_i ↦ C (y i) + C (x i) * Polynomial.X`. -/
noncomputable def lineRestrict (y x : σ → R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun i ↦ Polynomial.C (y i) + Polynomial.C (x i) * Polynomial.X

/-- Explicit unfolding of `PaperLib.MvPolynomial.lineRestrict`. -/
theorem lineRestrict_def (y x : σ → R) :
    lineRestrict y x = aeval fun i ↦ Polynomial.C (y i) + Polynomial.C (x i) * Polynomial.X := by
  rfl

@[simp]
theorem lineRestrict_X (y x : σ → R) (i : σ) :
    lineRestrict y x (X i) = Polynomial.C (y i) + Polynomial.C (x i) * Polynomial.X := by
  simp [lineRestrict_def]

theorem lineRestrict_C (y x : σ → R) (c : R) :
    lineRestrict y x (C c) = Polynomial.C c := by
  simp [lineRestrict_def]

@[simp]
theorem eval_lineRestrict (y x : σ → R) (f : MvPolynomial σ R) (a : R) :
    Polynomial.eval a (lineRestrict y x f) = eval (y + a • x) f := by
  induction f using _root_.MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mul_comm (x i) a]

private lemma degree_linear_pow_and_coeff (b a : R) (k : ℕ) :
    ((Polynomial.C b + Polynomial.C a * Polynomial.X) ^ k).degree ≤ (k : WithBot ℕ) ∧
      ((Polynomial.C b + Polynomial.C a * Polynomial.X) ^ k).coeff k = a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hdeg, hcoeff⟩
    set P : Polynomial R := (Polynomial.C b + Polynomial.C a * Polynomial.X) ^ k
    have hlin_deg : (Polynomial.C b + Polynomial.C a * Polynomial.X).degree ≤ 1 := by
      refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.degree_C_le.trans (by decide)
      · exact Polynomial.degree_C_mul_X_le a
    refine ⟨?_, ?_⟩
    · rw [pow_succ]
      refine (Polynomial.degree_mul_le P _).trans ?_
      have hadd := add_le_add hdeg hlin_deg
      simpa [Nat.cast_add, Nat.cast_one] using hadd
    · rw [pow_succ, mul_add, Polynomial.coeff_add]
      have h1 : (P * Polynomial.C b).coeff (k + 1) = 0 := by
        apply Polynomial.coeff_eq_zero_of_degree_lt
        refine (Polynomial.degree_mul_le P (Polynomial.C b)).trans_lt ?_
        have hsum : P.degree + (Polynomial.C b).degree ≤ (k : WithBot ℕ) + 0 :=
          add_le_add hdeg Polynomial.degree_C_le
        rw [add_zero] at hsum
        exact hsum.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
      have h2 : (P * (Polynomial.C a * Polynomial.X)).coeff (k + 1) = a ^ (k + 1) := by
        rw [← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hcoeff, pow_succ]
      rw [h1, zero_add, h2]

private lemma degree_prod_and_coeff_sum {ι : Type*} (I : Finset ι)
    (g : ι → Polynomial R) (m : ι → ℕ)
    (hg : ∀ i ∈ I, (g i).degree ≤ (m i : WithBot ℕ)) :
    (∏ i ∈ I, g i).degree ≤ (∑ i ∈ I, m i : ℕ) ∧
      (∏ i ∈ I, g i).coeff (∑ i ∈ I, m i) = ∏ i ∈ I, (g i).coeff (m i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i₀ I hi₀ ih =>
    obtain ⟨hdegI, hcoeffI⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hdegi₀ : (g i₀).degree ≤ (m i₀ : WithBot ℕ) := hg i₀ (Finset.mem_insert_self i₀ I)
    rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀, Finset.prod_insert hi₀]
    refine ⟨?_, ?_⟩
    · refine (Polynomial.degree_mul_le _ _).trans ?_
      simpa [Nat.cast_add] using add_le_add hdegi₀ hdegI
    · rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_image]
      rw [Finset.sum_eq_single (m i₀, ∑ i ∈ I, m i)]
      · rw [hcoeffI]
      · intro pq hpq hne
        have hsum : pq.1 + pq.2 = m i₀ + ∑ i ∈ I, m i := Finset.mem_antidiagonal.mp
          (by rwa [← Finset.Nat.antidiagonal_eq_image] at hpq)
        by_cases h1 : m i₀ < pq.1
        · have hc0 : (g i₀).coeff pq.1 = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt (hdegi₀.trans_lt (WithBot.coe_lt_coe.mpr h1))
          rw [hc0, zero_mul]
        · have h2 : ∑ i ∈ I, m i < pq.2 := by
            have hpq_ne : pq.1 ≠ m i₀ ∨ pq.2 ≠ ∑ i ∈ I, m i := by
              by_contra hall
              push Not at hall
              exact hne (Prod.ext hall.1 hall.2)
            omega
          have hc0 : (∏ i ∈ I, g i).coeff pq.2 = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt (hdegI.trans_lt (WithBot.coe_lt_coe.mpr h2))
          rw [hc0, mul_zero]
      · intro hnotmem
        exfalso
        apply hnotmem
        rw [← Finset.Nat.antidiagonal_eq_image, Finset.mem_antidiagonal]

private lemma degree_lineRestrict_monomial_and_coeff (y x : σ → R) (s : σ →₀ ℕ) (c : R) :
    (lineRestrict y x (monomial s c)).degree ≤ (s.degree : WithBot ℕ) ∧
      (lineRestrict y x (monomial s c)).coeff s.degree = eval x (monomial s c) := by
  classical
  rw [lineRestrict_def, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
  have hprod := degree_prod_and_coeff_sum s.support
    (fun i ↦ (Polynomial.C (y i) + Polynomial.C (x i) * Polynomial.X) ^ s i) (fun i ↦ s i)
    (fun i _ ↦ (degree_linear_pow_and_coeff (y i) (x i) (s i)).1)
  have hdeg_eq : ∑ i ∈ s.support, s i = s.degree := rfl
  rw [hdeg_eq] at hprod
  refine ⟨?_, ?_⟩
  · refine (Polynomial.degree_mul_le _ _).trans ?_
    simpa using add_le_add Polynomial.degree_C_le hprod.1
  · rw [Polynomial.coeff_C_mul, hprod.2, eval_monomial, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ (degree_linear_pow_and_coeff (y i) (x i) (s i)).2

/-- The degree of the univariate line restriction `lineRestrict y x f` is at most
`f.totalDegree`. -/
theorem degree_lineRestrict_le (y x : σ → R) (f : MvPolynomial σ R) :
    (lineRestrict y x f).degree ≤ (f.totalDegree : WithBot ℕ) := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  exact (degree_lineRestrict_monomial_and_coeff y x s (f.coeff s)).1.trans
    (WithBot.coe_le_coe.mpr (le_totalDegree hs))

@[simp]
theorem coeff_lineRestrict_of_totalDegree_le (y x : σ → R) {d : ℕ} {f : MvPolynomial σ R}
    (hf : f.totalDegree ≤ d) :
    (lineRestrict y x f).coeff d = eval x (homogeneousComponent d f) := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  have hsum_coeff : (∑ s ∈ f.support, lineRestrict y x (monomial s (f.coeff s))).coeff d =
      ∑ s ∈ f.support, (lineRestrict y x (monomial s (f.coeff s))).coeff d := by simp
  rw [map_sum, hsum_coeff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s.degree ≤ d := (le_totalDegree hs).trans hf
  rcases hs_le.eq_or_lt with rfl | hslt
  · have hmem : monomial s (f.coeff s) ∈ homogeneousSubmodule σ R s.degree :=
      (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ rfl)
    rw [(degree_lineRestrict_monomial_and_coeff y x s (f.coeff s)).2,
      homogeneousComponent_of_mem hmem]
    simp
  · have h0 : (lineRestrict y x (monomial s (f.coeff s))).coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((degree_lineRestrict_monomial_and_coeff y x s (f.coeff s)).1.trans_lt
          (WithBot.coe_lt_coe.mpr hslt))
    have hhom0 : homogeneousComponent d (monomial s (f.coeff s)) = 0 := by
      ext m
      rw [coeff_homogeneousComponent, coeff_monomial]
      simp only [AddMonoidAlgebra.coeff_zero]
      split_ifs with hmd hms
      · subst hms; exact absurd hmd hslt.ne
      · rfl
      · rfl
    rw [h0, hhom0, map_zero]

/-- For a homogeneous polynomial `f` of degree `d`, the degree-`d` coefficient of
`lineRestrict y x f` is `eval x f`. -/
theorem IsHomogeneous.coeff_lineRestrict {y x : σ → R} {d : ℕ} {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) :
    (lineRestrict y x f).coeff d = eval x f := by
  have hdeg : f.totalDegree ≤ d := hf.totalDegree_le
  rw [coeff_lineRestrict_of_totalDegree_le y x hdeg,
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule d f).mpr hf)]
  simp

end LineRestrict

/-! ### 2. Affine Schwartz–Zippel zero-locus bounds and vanishing interpolation -/

section SchwartzZippelAndInterpolation

private lemma ncard_zeroSet_fin_le {L : Type*} [CommRing L] [IsDomain L] [Fintype L]
    {m : ℕ} {g : MvPolynomial (Fin m) L} (hg : g ≠ 0) :
    {w : Fin m → L | eval w g = 0}.ncard ≤ g.totalDegree * Fintype.card L ^ (m - 1) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [g.eq_C_of_isEmpty] at hg ⊢
    have hc : g.coeff 0 ≠ 0 := fun hc0 ↦ hg (by rw [hc0, map_zero])
    have hempty : {w : Fin 0 → L | eval w (C (g.coeff 0)) = 0} = ∅ := by
      ext w
      simp [hc]
    rw [hempty, _root_.Set.ncard_empty]
    exact Nat.zero_le _
  · have hq_pos : 0 < Fintype.card L := Fintype.card_pos
    have hpi : (Fintype.piFinset fun _ : Fin m ↦ (Finset.univ : Finset L)) = Finset.univ := by
      ext w
      simp
    have hsz := schwartz_zippel_totalDegree hg (Finset.univ : Finset L)
    rw [hpi, Finset.card_univ] at hsz
    have hcard : (Finset.univ.filter fun w : Fin m → L ↦ eval w g = 0).card =
        {w : Fin m → L | eval w g = 0}.ncard := by
      rw [← _root_.Set.ncard_coe_finset]
      congr 1
      ext w
      simp
    rw [hcard] at hsz
    have hq_rat : (0 : ℚ≥0) < (Fintype.card L : ℚ≥0) := Nat.cast_pos.mpr hq_pos
    have hqm_ne : ((Fintype.card L : ℚ≥0) ^ m) ≠ 0 := pow_ne_zero m hq_rat.ne'
    have hpow : (Fintype.card L : ℚ≥0) ^ m =
        (Fintype.card L : ℚ≥0) ^ (m - 1) * (Fintype.card L : ℚ≥0) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    have hmul := mul_le_mul_of_nonneg_right hsz (pow_nonneg hq_rat.le m)
    rw [div_mul_cancel₀ _ hqm_ne, hpow,
      div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hq_rat.ne'] at hmul
    exact_mod_cast hmul

/-- **Affine Schwartz–Zippel zero-locus bound.** Over a finite integral domain `L` and finite index
type `σ`, every nonzero polynomial `f ∈ L[X_i : i ∈ σ]` vanishes at at most
`f.totalDegree * Fintype.card L ^ (Fintype.card σ - 1)` points of `σ → L`. -/
theorem ncard_zeroSet_le_totalDegree_mul_pow {L σ : Type*} [CommRing L] [IsDomain L] [Fintype L]
    [Fintype σ] {f : MvPolynomial σ L} (hf : f ≠ 0) :
    {v : σ → L | eval v f = 0}.ncard ≤
      f.totalDegree * Fintype.card L ^ (Fintype.card σ - 1) := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin σ
  let g : MvPolynomial (Fin (Fintype.card σ)) L := rename e f
  have hg : g ≠ 0 := fun hg0 ↦ hf (rename_injective _ e.injective (hg0.trans (map_zero _).symm))
  have hdeg : g.totalDegree = f.totalDegree := totalDegree_renameEquiv e f
  have hcard_eq : {v : σ → L | eval v f = 0}.ncard =
      {w : Fin (Fintype.card σ) → L | eval w g = 0}.ncard := by
    rw [← _root_.Nat.card_coe_set_eq, ← _root_.Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun v ↦ ⟨v.1 ∘ e.symm, by
          have hv : eval v.1 f = 0 := v.2
          simpa [_root_.Set.mem_ofPred_eq, g, eval_rename, Function.comp_def] using hv⟩
        invFun := fun w ↦ ⟨w.1 ∘ e, by
          have hw : eval w.1 g = 0 := w.2
          simp only [g, eval_rename] at hw
          simpa [_root_.Set.mem_ofPred_eq, Function.comp_def] using hw⟩
        left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by simp)
        right_inv := fun w ↦ Subtype.ext (funext fun i ↦ by simp) }
  rw [hcard_eq, ← hdeg]
  exact ncard_zeroSet_fin_le hg

/-- Any polynomial `f ∈ L[X_i : i ∈ σ]` over a finite integral domain `L` of total degree strictly
smaller than `Fintype.card L` that vanishes identically on `σ → L` is the zero polynomial. -/
theorem eq_zero_of_totalDegree_lt_card_of_eval_eq_zero {L σ : Type*} [CommRing L] [IsDomain L]
    [Fintype L] [Finite σ] {f : MvPolynomial σ L} (hd : f.totalDegree < Fintype.card L)
    (h0 : ∀ v : σ → L, eval v f = 0) :
    f = 0 := by
  classical
  cases nonempty_fintype σ
  by_contra hf
  rcases isEmpty_or_nonempty σ with hEmpty | hNonempty
  · rw [f.eq_C_of_isEmpty] at hf h0
    have hc0 : f.coeff 0 = 0 := by simpa using h0 isEmptyElim
    exact hf (by rw [hc0, map_zero])
  · have hσ : 1 ≤ Fintype.card σ := Fintype.card_pos
    have hsz := ncard_zeroSet_le_totalDegree_mul_pow hf
    have huniv : {v : σ → L | eval v f = 0} = _root_.Set.univ := by
      ext v
      simp [h0 v]
    rw [huniv, _root_.Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun] at hsz
    have hpow_pos : 0 < Fintype.card L ^ (Fintype.card σ - 1) := pow_pos Fintype.card_pos _
    have hlt : f.totalDegree * Fintype.card L ^ (Fintype.card σ - 1) <
        Fintype.card L ^ Fintype.card σ := by
      calc
        f.totalDegree * Fintype.card L ^ (Fintype.card σ - 1) <
            Fintype.card L * Fintype.card L ^ (Fintype.card σ - 1) :=
          Nat.mul_lt_mul_of_pos_right hd hpow_pos
        _ = Fintype.card L ^ Fintype.card σ := by
          rw [← pow_succ', Nat.sub_add_cancel hσ]
    exact lt_irrefl _ (hsz.trans_lt hlt)

/-- **Bounded-degree vanishing interpolation (`Finset` form).** Over any field `F` and finite index
type `σ`, if a finite point set `K : Finset (σ → F)` satisfies
`K.card < (d + Fintype.card σ).choose (Fintype.card σ)`, there exists a nonzero polynomial
`P ∈ F[X_i : i ∈ σ]` of total degree `≤ d` vanishing at every point of `K`. -/
theorem exists_ne_zero_totalDegree_le_eval_eq_zero_finset {F σ : Type*} [Field F] [Fintype σ]
    {d : ℕ} {K : Finset (σ → F)}
    (hK : K.card < (d + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ P : MvPolynomial σ F, P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x ∈ K, eval x P = 0 := by
  let Φ : restrictTotalDegree σ F d →ₗ[F] (↥K → F) :=
    { toFun := fun p x ↦ eval x.1 p.1
      map_add' := fun p q ↦ funext fun x ↦ map_add (eval x.1) p.1 q.1
      map_smul' := fun c p ↦ funext fun x ↦ by simp [Algebra.smul_def] }
  have hlt : Module.finrank F (↥K → F) < Module.finrank F (restrictTotalDegree σ F d) := by
    rw [Module.finrank_pi F, Fintype.card_coe, TauCeti.finrank_restrictTotalDegree]
    exact hK
  have hker : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨p, hp_ker, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨p.1, fun hp0 ↦ hp_ne (Subtype.ext hp0), (mem_restrictTotalDegree σ d p.1).mp p.2, ?_⟩
  intro x hx
  exact congrFun (LinearMap.mem_ker.mp hp_ker) ⟨x, hx⟩

/-- **Bounded-degree vanishing interpolation (`Set` form over finite fields).** Over a finite field
`F` and finite index type `σ`, if `K : Set (σ → F)` has
`K.ncard < (d + Fintype.card σ).choose (Fintype.card σ)`, there exists a nonzero polynomial
`P ∈ F[X_i : i ∈ σ]` of total degree `≤ d` vanishing at every point of `K`. -/
theorem exists_ne_zero_totalDegree_le_eval_eq_zero {F σ : Type*} [Field F] [Finite F] [Fintype σ]
    {d : ℕ} {K : _root_.Set (σ → F)}
    (hK : K.ncard < (d + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ P : MvPolynomial σ F, P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x ∈ K, eval x P = 0 := by
  have hfin : K.Finite := _root_.Set.toFinite K
  have hcard : hfin.toFinset.card < (d + Fintype.card σ).choose (Fintype.card σ) := by
    rwa [← _root_.Set.ncard_eq_toFinset_card K hfin]
  obtain ⟨P, hP0, hPdeg, hPvan⟩ := exists_ne_zero_totalDegree_le_eval_eq_zero_finset hcard
  exact ⟨P, hP0, hPdeg, fun x hx ↦ hPvan x (hfin.mem_toFinset.mpr hx)⟩

/-- **Homogeneous vanishing interpolation (`Finset` form).** Over any field `F` and finite index
type `σ`, if `K : Finset (σ → F)` has `K.card < (Fintype.card σ).multichoose d`, there exists a
nonzero homogeneous degree-`d` polynomial `g ∈ F[X_i : i ∈ σ]` vanishing at every point of `K`. -/
theorem exists_ne_zero_isHomogeneous_eval_eq_zero_finset {F σ : Type*} [Field F] [Fintype σ]
    {d : ℕ} {K : Finset (σ → F)}
    (hK : K.card < (Fintype.card σ).multichoose d) :
    ∃ g : MvPolynomial σ F, g ≠ 0 ∧ g.IsHomogeneous d ∧ ∀ x ∈ K, eval x g = 0 := by
  let Φ : homogeneousSubmodule σ F d →ₗ[F] (↥K → F) :=
    { toFun := fun p x ↦ eval x.1 p.1
      map_add' := fun p q ↦ funext fun x ↦ map_add (eval x.1) p.1 q.1
      map_smul' := fun c p ↦ funext fun x ↦ by simp [Algebra.smul_def] }
  have hlt : Module.finrank F (↥K → F) < Module.finrank F (homogeneousSubmodule σ F d) := by
    rw [Module.finrank_pi F, Fintype.card_coe, TauCeti.finrank_homogeneousSubmodule_eq_multichoose]
    exact hK
  have hker : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨g, hg_ker, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨g.1, fun hg0 ↦ hg_ne (Subtype.ext hg0), g.2, ?_⟩
  intro x hx
  exact congrFun (LinearMap.mem_ker.mp hg_ker) ⟨x, hx⟩

/-- **Homogeneous vanishing interpolation (`Set` form over finite fields).** Over a finite field `F`
and finite index type `σ`, if `K : Set (σ → F)` has `K.ncard < (Fintype.card σ).multichoose d`,
there exists a nonzero homogeneous degree-`d` polynomial `g ∈ F[X_i : i ∈ σ]` vanishing at every
point of `K`. -/
theorem exists_ne_zero_isHomogeneous_eval_eq_zero {F σ : Type*} [Field F] [Finite F] [Fintype σ]
    {d : ℕ} {K : _root_.Set (σ → F)}
    (hK : K.ncard < (Fintype.card σ).multichoose d) :
    ∃ g : MvPolynomial σ F, g ≠ 0 ∧ g.IsHomogeneous d ∧ ∀ x ∈ K, eval x g = 0 := by
  have hfin : K.Finite := _root_.Set.toFinite K
  have hcard : hfin.toFinset.card < (Fintype.card σ).multichoose d := by
    rwa [← _root_.Set.ncard_eq_toFinset_card K hfin]
  obtain ⟨g, hg0, hghom, hgvan⟩ := exists_ne_zero_isHomogeneous_eval_eq_zero_finset hcard
  exact ⟨g, hg0, hghom, fun x hx ↦ hgvan x (hfin.mem_toFinset.mpr hx)⟩

/-- **Dvir's projective-cone / reciprocal-parameter line-vanishing lemma.** If `g ∈ F[X_i : i ∈ σ]`
is homogeneous of degree `d`, vanishes on `K ⊆ σ → F`, and some parametrized affine line
`L_{z, y}` over a finite field `F` meets `K` in at least `d + 2` points, then `eval y g = 0`. -/
theorem IsHomogeneous.eval_eq_zero_of_ncard_paramLine_inter {F σ : Type*} [Field F] [Finite F]
    {d : ℕ} {g : MvPolynomial σ F} (hg : g.IsHomogeneous d) {K : _root_.Set (σ → F)}
    (hvanish : ∀ x ∈ K, eval x g = 0) {z y : σ → F}
    (hinter : d + 2 ≤ (PaperLib.Set.paramLine F z y ∩ K).ncard) :
    eval y g = 0 := by
  classical
  cases nonempty_fintype F
  let A : _root_.Set F := {a : F | z + a • y ∈ K}
  have himg_sub : PaperLib.Set.paramLine F z y ∩ K ⊆ (fun a : F ↦ z + a • y) '' A := by
    rintro w ⟨hwL, hwK⟩
    obtain ⟨a, rfl⟩ := PaperLib.Set.mem_paramLine_iff.mp hwL
    exact ⟨a, hwK, rfl⟩
  have hfinI : ((fun a : F ↦ z + a • y) '' A).Finite := _root_.Set.toFinite _
  have hAcard : d + 2 ≤ A.ncard :=
    hinter.trans ((_root_.Set.ncard_le_ncard himg_sub hfinI).trans _root_.Set.ncard_image_le)
  have hA'card : d + 1 ≤ (A \ {0}).ncard := by
    by_cases h0 : (0 : F) ∈ A
    · have h := _root_.Set.ncard_sdiff_singleton_add_one h0
      omega
    · rw [_root_.Set.sdiff_singleton_eq_self h0]
      omega
  let B : Finset F := (Inv.inv '' (A \ {0})).toFinset
  have hBcard : d + 1 ≤ B.card := by
    rw [← _root_.Set.ncard_eq_toFinset_card',
      _root_.Set.ncard_image_of_injective (A \ {0}) inv_injective]
    exact hA'card
  set P : Polynomial F := lineRestrict y z g
  have hPdeg : P.degree ≤ (d : WithBot ℕ) :=
    (degree_lineRestrict_le y z g).trans (WithBot.coe_le_coe.mpr hg.totalDegree_le)
  have hProots : ∀ b ∈ B, Polynomial.eval b P = 0 := by
    intro b hb
    rcases _root_.Set.mem_toFinset.mp hb with ⟨a, ⟨haK, ha0⟩, rfl⟩
    have ha0' : a ≠ 0 := ha0
    rw [eval_lineRestrict]
    have hsmul : y + a⁻¹ • z = a⁻¹ • (z + a • y) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ha0', one_smul, add_comm]
    rw [hsmul, hg.eval_smul, hvanish (z + a • y) haK, mul_zero]
  have hP0 : P = 0 := by
    by_contra hPne
    have hsub_roots : B.val ≤ P.roots := by
      rw [Finset.val_le_iff_val_subset]
      intro b hb
      exact (Polynomial.mem_roots hPne).mpr (hProots b hb)
    have hcard_le : B.card ≤ P.natDegree :=
      (Multiset.card_le_card hsub_roots).trans (Polynomial.card_roots' P)
    have hnat_le : P.natDegree ≤ d := Polynomial.natDegree_le_iff_degree_le.mpr hPdeg
    omega
  have heval0 : Polynomial.eval 0 P = 0 := by simp [hP0]
  simpa [P, eval_lineRestrict] using heval0

end SchwartzZippelAndInterpolation

end PaperLib.MvPolynomial

namespace PaperLib.Set

open _root_.Set

/-! ### 3. Dvir and Dvir–Alon–Tao finite-field Kakeya theorems -/

section KakeyaBounds

private lemma pow_le_choose_mul_factorial (m k : ℕ) :
    (m + 1) ^ k ≤ (m + k).choose k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hchoose : (m + k + 1).choose (k + 1) * (k + 1) = (m + k + 1) * (m + k).choose k :=
      (Nat.add_one_mul_choose_eq (m + k) k).symm
    calc
      (m + 1) ^ (k + 1) = (m + 1) * (m + 1) ^ k := pow_succ' (m + 1) k
      _ ≤ (m + k + 1) * ((m + k).choose k * k.factorial) :=
        Nat.mul_le_mul (by omega) ih
      _ = ((m + k + 1).choose (k + 1) * (k + 1)) * k.factorial := by
        rw [hchoose, mul_assoc]
      _ = (m + (k + 1)).choose (k + 1) * (k + 1).factorial := by
        rw [Nat.factorial_succ, ← add_assoc, mul_assoc]

/-- **The Dvir–Alon–Tao Finite-Field Kakeya Theorem (exact binomial form).** Every Kakeya set
`K ⊆ F^σ` over a finite field `F` of cardinality `q = Fintype.card F` satisfies
`(q + Fintype.card σ - 1).choose (Fintype.card σ) ≤ K.ncard`. -/
theorem IsKakeya.choose_le_ncard {F σ : Type*} [Field F] [Fintype F] [Fintype σ]
    {K : Set (σ → F)} (hK : IsKakeya F K) :
    (Fintype.card F + Fintype.card σ - 1).choose (Fintype.card σ) ≤ K.ncard := by
  classical
  by_contra hlt
  push Not at hlt
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hsub : Fintype.card F - 1 + Fintype.card σ = Fintype.card F + Fintype.card σ - 1 := by
    omega
  rw [← hsub] at hlt
  obtain ⟨P, hPne, hPdeg, hPvan⟩ :=
    PaperLib.MvPolynomial.exists_ne_zero_totalDegree_le_eval_eq_zero hlt
  let m : ℕ := P.totalDegree
  rcases Nat.eq_zero_or_pos m with hm0 | _hmpos
  · obtain ⟨y₀, hy₀⟩ := hK.nonempty
    have hPconst : P = _root_.MvPolynomial.C (P.coeff 0) :=
      _root_.MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hm0
    have hc0 : P.coeff 0 = 0 := by
      have h := hPvan y₀ hy₀
      rwa [hPconst, _root_.MvPolynomial.eval_C] at h
    exact hPne (by rw [hPconst, hc0, map_zero])
  · let Pm : _root_.MvPolynomial σ F := _root_.MvPolynomial.homogeneousComponent m P
    have hPm_ne : Pm ≠ 0 := by
      have hsup_ne : P.support.Nonempty := _root_.MvPolynomial.support_nonempty.mpr hPne
      obtain ⟨s, hs, hsdeg⟩ := Finset.exists_mem_eq_sup P.support hsup_ne Finsupp.degree
      have hs_eq : s.degree = m := hsdeg.symm
      intro hPm0
      have hc : Pm.coeff s = 0 := by simp [hPm0]
      simp only [Pm, _root_.MvPolynomial.coeff_homogeneousComponent, hs_eq, ↓reduceIte] at hc
      exact (_root_.MvPolynomial.mem_support_iff.mp hs) hc
    have hPm_van : ∀ x : σ → F, _root_.MvPolynomial.eval x Pm = 0 := by
      intro x
      obtain ⟨y, hy⟩ := (isKakeya_def F).mp hK x
      set Q : Polynomial F := PaperLib.MvPolynomial.lineRestrict y x P
      have hQdeg : Q.degree ≤ (m : WithBot ℕ) :=
        PaperLib.MvPolynomial.degree_lineRestrict_le y x P
      have hQ0 : Q = 0 := by
        by_contra hQne
        have hroots : (Finset.univ : Finset F).val ≤ Q.roots := by
          rw [Finset.val_le_iff_val_subset]
          intro a _
          rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def,
            PaperLib.MvPolynomial.eval_lineRestrict]
          exact hPvan (y + a • x) (hy (add_smul_mem_paramLine F y x a))
        have hcard : Fintype.card F ≤ Q.natDegree :=
          (Multiset.card_le_card hroots).trans (Polynomial.card_roots' Q)
        have hnat : Q.natDegree ≤ m := Polynomial.natDegree_le_iff_degree_le.mpr hQdeg
        have : m ≤ Fintype.card F - 1 := hPdeg
        omega
      have hcoeff0 : Q.coeff m = 0 := by simp [hQ0]
      rwa [PaperLib.MvPolynomial.coeff_lineRestrict_of_totalDegree_le y x le_rfl] at hcoeff0
    have hPm_deg : Pm.totalDegree < Fintype.card F := by
      have hle : Pm.totalDegree ≤ m :=
        (_root_.MvPolynomial.homogeneousComponent_isHomogeneous m P).totalDegree_le
      omega
    exact hPm_ne
      (PaperLib.MvPolynomial.eq_zero_of_totalDegree_lt_card_of_eval_eq_zero hPm_deg hPm_van)

/-- **Factorial-constant lower bound for finite-field Kakeya sets.** Every Kakeya set `K ⊆ F^σ`
over a finite field `F` satisfies `(|σ|!)⁻¹ · |F|^{|σ|} ≤ |K|`. -/
theorem IsKakeya.inv_factorial_mul_pow_le_ncard {F σ : Type*} [Field F] [Fintype F] [Fintype σ]
    {K : Set (σ → F)} (hK : IsKakeya F K) :
    ((Fintype.card σ).factorial : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ Fintype.card σ ≤
      (K.ncard : ℝ) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hpow := pow_le_choose_mul_factorial (Fintype.card F - 1) (Fintype.card σ)
  have hsub1 : Fintype.card F - 1 + 1 = Fintype.card F := by omega
  have hsub2 : Fintype.card F - 1 + Fintype.card σ = Fintype.card F + Fintype.card σ - 1 := by
    omega
  rw [hsub1, hsub2] at hpow
  have hpow_real : (Fintype.card F : ℝ) ^ Fintype.card σ ≤
      ((Fintype.card F + Fintype.card σ - 1).choose (Fintype.card σ) : ℝ) *
        ((Fintype.card σ).factorial : ℝ) := by
    exact_mod_cast hpow
  have hfac_pos : (0 : ℝ) < ((Fintype.card σ).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdiv : ((Fintype.card σ).factorial : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ Fintype.card σ ≤
      ((Fintype.card F + Fintype.card σ - 1).choose (Fintype.card σ) : ℝ) := by
    rw [inv_mul_le_iff₀ hfac_pos, mul_comm]
    exact hpow_real
  exact hdiv.trans (Nat.cast_le.mpr hK.choose_le_ncard)

/-- **Dvir's quantitative $(\delta, \gamma)$-rich Kakeya lower bound.** Over a finite field `F`
and nonempty finite index type `σ`, if `K ⊆ F^σ` is a $(\delta, \gamma)$-rich Kakeya set and
`(d : ℝ) + 2 ≤ (Fintype.card F : ℝ) * min δ γ`, then `(Fintype.card σ).multichoose d ≤ K.ncard`. -/
theorem IsRichKakeya.multichoose_le_ncard {F σ : Type*} [Field F] [Fintype F] [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {δ γ : ℝ} {d : ℕ}
    (hd : (d : ℝ) + 2 ≤ (Fintype.card F : ℝ) * min δ γ)
    {K : Set (σ → F)} (hK : IsRichKakeya F δ γ K) :
    (Fintype.card σ).multichoose d ≤ K.ncard := by
  obtain ⟨L, hLcard, hL⟩ := (isRichKakeya_def F δ γ K).mp hK
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_gamma : (d : ℝ) + 2 ≤ γ * (Fintype.card F : ℝ) := by
    calc
      (d : ℝ) + 2 ≤ (Fintype.card F : ℝ) * min δ γ := hd
      _ ≤ (Fintype.card F : ℝ) * γ :=
        mul_le_mul_of_nonneg_left (min_le_right δ γ) hq_pos.le
      _ = γ * (Fintype.card F : ℝ) := mul_comm _ _
  have hd_delta : (d : ℝ) < δ * (Fintype.card F : ℝ) := by
    have hle : (d : ℝ) + 2 ≤ δ * (Fintype.card F : ℝ) := by
      calc
        (d : ℝ) + 2 ≤ (Fintype.card F : ℝ) * min δ γ := hd
        _ ≤ (Fintype.card F : ℝ) * δ :=
          mul_le_mul_of_nonneg_left (min_le_left δ γ) hq_pos.le
        _ = δ * (Fintype.card F : ℝ) := mul_comm _ _
    linarith
  by_contra hlt
  push Not at hlt
  obtain ⟨g, hgne, hghom, hgvan⟩ :=
    PaperLib.MvPolynomial.exists_ne_zero_isHomogeneous_eval_eq_zero hlt
  have hLzero : L ⊆ {y : σ → F | _root_.MvPolynomial.eval y g = 0} := by
    intro y hyL
    obtain ⟨z, hz⟩ := hL y hyL
    have hz_nat : d + 2 ≤ (paramLine F z y ∩ K).ncard := by
      exact_mod_cast hd_gamma.trans hz
    exact PaperLib.MvPolynomial.IsHomogeneous.eval_eq_zero_of_ncard_paramLine_inter
      hghom hgvan hz_nat
  have hdeg_le : g.totalDegree ≤ d := hghom.totalDegree_le
  have hsz : L.ncard ≤ d * Fintype.card F ^ (Fintype.card σ - 1) :=
    (_root_.Set.ncard_le_ncard hLzero (_root_.Set.toFinite _)).trans
      ((PaperLib.MvPolynomial.ncard_zeroSet_le_totalDegree_mul_pow hgne).trans
        (Nat.mul_le_mul_right _ hdeg_le))
  have hM : (Fintype.card (σ → F) : ℝ) =
      (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (Fintype.card σ - 1) := by
    have hσ : 1 ≤ Fintype.card σ := Fintype.card_pos
    rw [Fintype.card_fun, Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel hσ]
  have hsz_real : (L.ncard : ℝ) ≤
      (d : ℝ) * (Fintype.card F : ℝ) ^ (Fintype.card σ - 1) := by
    exact_mod_cast hsz
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (Fintype.card σ - 1) :=
    pow_pos hq_pos _
  have hcontra : δ * (Fintype.card (σ → F) : ℝ) < δ * (Fintype.card (σ → F) : ℝ) := by
    calc
      δ * (Fintype.card (σ → F) : ℝ) ≤ (L.ncard : ℝ) := hLcard
      _ ≤ (d : ℝ) * (Fintype.card F : ℝ) ^ (Fintype.card σ - 1) := hsz_real
      _ < (δ * (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ^ (Fintype.card σ - 1) :=
        mul_lt_mul_of_pos_right hd_delta hpow_pos
      _ = δ * (Fintype.card (σ → F) : ℝ) := by rw [hM, mul_assoc]
  exact lt_irrefl _ hcontra

/-- In dimension `1` over any division ring `D`, a subset `K ⊆ Fin 1 → D` is a Kakeya set if and
only if `K = Set.univ`. -/
@[simp]
theorem isKakeya_fin_one_iff {D : Type*} [DivisionRing D] {K : Set (Fin 1 → D)} :
    IsKakeya D K ↔ K = Set.univ := by
  constructor
  · intro hK
    ext v
    simp only [_root_.Set.mem_univ, iff_true]
    obtain ⟨y, hy⟩ := (isKakeya_def D).mp hK (fun _ ↦ 1)
    have hv : v = y + (v 0 - y 0) • (fun _ : Fin 1 ↦ (1 : D)) := by
      ext i
      fin_cases i
      simp
    rw [hv]
    exact hy (add_smul_mem_paramLine D y _ _)
  · rintro rfl
    exact isKakeya_univ D

/-- Sharpness of `PaperLib.Set.IsKakeya.choose_le_ncard` in dimension `1`: every Kakeya set in
`Fin 1 → F` attains the exact lower bound `(Fintype.card F + 1 - 1).choose 1 = Fintype.card F`. -/
theorem ncard_of_isKakeya_fin_one {F : Type*} [Field F] [Fintype F] {K : Set (Fin 1 → F)}
    (hK : IsKakeya F K) :
    K.ncard = (Fintype.card F + 1 - 1).choose 1 := by
  rw [isKakeya_fin_one_iff.mp hK, _root_.Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, pow_one, Nat.add_sub_cancel, Nat.choose_one_right]

end KakeyaBounds

end PaperLib.Set

module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Strongly Rayleigh Probability Distributions, External Fields, and Product Closure

A probability distribution $\mu$ on the finite power set $2^\iota$ (`PMF (Finset ι)`) is
*Strongly Rayleigh* (`PaperLib.ProbabilityTheory.IsStronglyRayleigh`) if its multivariate generating
polynomial $f_\mu(z) = \sum_{S \subseteq \iota} \mu(S) \prod_{i \in S} z_i$ is upper-half-plane
stable (`MvPolynomial.IsHalfPlaneStable`). Since $f_\mu$ has real nonnegative coefficients summing
to $1$, half-plane stability coincides with real stability in the sense of
Borcea--Brändén--Liggett (2009).

This module defines generating polynomials (`generatingPoly`), the `IsStronglyRayleigh` and
$k$-homogeneity (`IsHomogeneousDist`) predicates, single-coordinate marginals (`coordMarginal`), and
cylinder-event probabilities (`eventProb`), and proves closure of Strongly Rayleigh and
$k$-homogeneous distributions under deterministic point masses (`PMF.pure`), positive external
fields (`tiltPMF`), bijective coordinate reindexing (`IsStronglyRayleigh.map_equiv`), disjoint-union
independent products (`sumProdPMF`), and $t$-fold independent products (`piProdPMF`).

## Main declarations

* **Generating polynomial & predicates**: `PaperLib.ProbabilityTheory.IsHomogeneousDist`,
  `PaperLib.ProbabilityTheory.generatingPoly`, `PaperLib.ProbabilityTheory.eval_generatingPoly`,
  `PaperLib.ProbabilityTheory.coeff_generatingPoly`,
  `PaperLib.ProbabilityTheory.eval_one_generatingPoly`,
  `PaperLib.ProbabilityTheory.generatingPoly_ne_zero`,
  `PaperLib.ProbabilityTheory.degreeOf_generatingPoly_le_one`,
  `PaperLib.ProbabilityTheory.pderiv_generatingPoly`,
  `PaperLib.ProbabilityTheory.coordSpecialize_zero_generatingPoly`,
  `PaperLib.ProbabilityTheory.subsetSpecialize_one_generatingPoly`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh`,
  `PaperLib.ProbabilityTheory.isHomogeneous_generatingPoly_iff`,
  `PaperLib.ProbabilityTheory.isStronglyRayleigh_pure`,
  `PaperLib.ProbabilityTheory.isHomogeneousDist_pure`.
* **Marginals & cylinder events**: `PaperLib.ProbabilityTheory.coordMarginal`,
  `PaperLib.ProbabilityTheory.sum_marginal_eq_of_isHomogeneousDist`,
  `PaperLib.ProbabilityTheory.marginal_eq_eval_pderiv_one`,
  `PaperLib.ProbabilityTheory.eventProb`, `PaperLib.ProbabilityTheory.eventProb_singleton_empty`.
* **External fields & products**: `PaperLib.ProbabilityTheory.tiltPartition`,
  `PaperLib.ProbabilityTheory.tiltPMF`, `PaperLib.ProbabilityTheory.tiltPMF_apply`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.tiltPMF`,
  `PaperLib.ProbabilityTheory.IsHomogeneousDist.tiltPMF`,
  `PaperLib.ProbabilityTheory.sumProdPMF`,
  `PaperLib.ProbabilityTheory.generatingPoly_sumProdPMF`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.sumProd`,
  `PaperLib.ProbabilityTheory.IsHomogeneousDist.sumProd`,
  `PaperLib.ProbabilityTheory.piProdPMF`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.piProd`,
  `PaperLib.ProbabilityTheory.IsHomogeneousDist.piProd`,
  `PaperLib.ProbabilityTheory.marginal_piProdPMF`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.map_equiv`,
  `PaperLib.ProbabilityTheory.IsHomogeneousDist.map_equiv`,
  `PaperLib.ProbabilityTheory.marginal_map_equiv`.

## References

* J. Borcea, P. Brändén, and T. M. Liggett, *Negative dependence and the geometry of polynomials*,
  J. Amer. Math. Soc. (2009), DOI `10.1090/s0894-0347-08-00618-8`.
* R. Pemantle, *Towards a theory of negative dependence*, J. Math. Phys. (2000),
  DOI `10.1063/1.533200`.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  DOI `10.1017/9781316672815`.
* G. Grimmett, *The Random-Cluster Model*, Springer, Berlin (2004),
  DOI `10.1007/978-3-540-32891-9`.
-/

public section

open scoped BigOperators ENNReal
open MvPolynomial

namespace PaperLib.ProbabilityTheory

/-! ### Subset Indicator Multi-Indices and Multiaffine Monomials -/

private noncomputable def setExp {ι : Type*} (S : Finset ι) : ι →₀ ℕ :=
  Finsupp.indicator S (fun _ _ ↦ 1)

private lemma setExp_of_mem {ι : Type*} {S : Finset ι} {i : ι} (hi : i ∈ S) :
    setExp S i = 1 :=
  Finsupp.indicator_of_mem hi _

private lemma setExp_of_notMem {ι : Type*} {S : Finset ι} {i : ι} (hi : i ∉ S) :
    setExp S i = 0 :=
  Finsupp.indicator_of_notMem hi _

private lemma support_setExp {ι : Type*} (S : Finset ι) : (setExp S).support = S := by
  classical
  ext i
  by_cases hi : i ∈ S <;> simp [setExp, hi]

private lemma degree_setExp {ι : Type*} (S : Finset ι) : (setExp S).degree = S.card := by
  classical
  rw [Finsupp.degree_apply, support_setExp]
  have hcongr : ∑ x ∈ S, setExp S x = ∑ _x ∈ S, 1 :=
    Finset.sum_congr rfl fun x hx ↦ setExp_of_mem hx
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]

private lemma prod_X_eq_monomial_setExp {ι : Type*} (S : Finset ι) :
    (∏ i ∈ S, X i : MvPolynomial ι ℂ) = monomial (setExp S) 1 := by
  simpa [setExp] using (MvPolynomial.prod_X_pow (R := ℂ) (fun _ : ι ↦ 1) S)

private lemma degreeOf_prod_X_le_one {ι : Type*} (S : Finset ι) (j : ι) :
    (∏ i ∈ S, X i : MvPolynomial ι ℂ).degreeOf j ≤ 1 := by
  classical
  rw [prod_X_eq_monomial_setExp, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hm)
  by_cases hj : j ∈ S
  · simp [setExp_of_mem hj]
  · simp [setExp_of_notMem hj]

private lemma notMem_vars_prod_X {ι : Type*} {S : Finset ι} {i : ι} (hi : i ∉ S) :
    i ∉ (∏ j ∈ S, X j : MvPolynomial ι ℂ).vars := by
  rw [prod_X_eq_monomial_setExp, mem_vars_iff_mem_support]
  rintro ⟨_, hd, hdi⟩
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hd)
  exact hi (support_setExp S ▸ hdi)

private lemma pderiv_prod_X {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) :
    pderiv i (∏ j ∈ S, X j : MvPolynomial ι ℂ) =
      if i ∈ S then ∏ j ∈ S.erase i, X j else 0 := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, ← Finset.mul_prod_erase S _ hi, pderiv_mul, pderiv_X_self, one_mul,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_prod_X (Finset.notMem_erase i S)),
      mul_zero, add_zero]
  · rw [ite_eq_right hi, pderiv_eq_zero_of_notMem_vars (notMem_vars_prod_X hi)]

private lemma coordSpecialize_prod_X {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) (w : ℂ) :
    coordSpecialize i w (∏ j ∈ S, X j : MvPolynomial ι ℂ) =
      if i ∈ S then C w * ∏ j ∈ S.erase i, X j else ∏ j ∈ S, X j := by
  rw [map_prod]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, ← Finset.mul_prod_erase S _ hi, coordSpecialize_X_self]
    exact congrArg (C w * ·)
      (Finset.prod_congr rfl fun _ hj ↦ coordSpecialize_X_of_ne (Finset.ne_of_mem_erase hj) w)
  · rw [ite_eq_right hi]
    exact Finset.prod_congr rfl fun _ hj ↦
      coordSpecialize_X_of_ne (fun hji ↦ hi (by rwa [← hji])) w

/-! ### Generating Polynomial, Strongly Rayleigh Predicate, Marginals, and Events -/

section HomogeneityDef

/-- A probability distribution $\mu$ on `Finset ι` is *$k$-homogeneous* if every subset $S$ in the
support of $\mu$ has cardinality $k$. -/
def IsHomogeneousDist {ι : Type*} (μ : PMF (Finset ι)) (k : ℕ) : Prop :=
  ∀ S : Finset ι, μ S ≠ 0 → S.card = k

theorem isHomogeneousDist_def {ι : Type*} (μ : PMF (Finset ι)) (k : ℕ) :
    IsHomogeneousDist μ k = (∀ S : Finset ι, μ S ≠ 0 → S.card = k) := by rfl

@[grind =] theorem isHomogeneousDist_iff {ι : Type*} {μ : PMF (Finset ι)} {k : ℕ} :
    IsHomogeneousDist μ k ↔ ∀ S : Finset ι, μ S ≠ 0 → S.card = k := by rfl

/-- Any Dirac point mass `PMF.pure S` on `Finset ι` is `S.card`-homogeneous. -/
theorem isHomogeneousDist_pure {ι : Type*} (S : Finset ι) :
    IsHomogeneousDist (PMF.pure S) S.card := by
  intro T hT
  rw [PMF.pure_apply] at hT
  split_ifs at hT with hTS
  · rw [hTS]
  · exact absurd rfl hT

end HomogeneityDef

section GeneratingPoly

variable {ι : Type*} [Fintype ι]

/-- The multivariate generating polynomial
$f_\mu(z) = \sum_{S \subseteq \iota} \mu(S) \prod_{i \in S} z_i$ of `μ : PMF (Finset ι)`. -/
noncomputable def generatingPoly (μ : PMF (Finset ι)) : MvPolynomial ι ℂ :=
  ∑ S : Finset ι, C ((μ S).toReal : ℂ) * ∏ i ∈ S, X i

theorem generatingPoly_def (μ : PMF (Finset ι)) :
    generatingPoly μ = ∑ S : Finset ι, C ((μ S).toReal : ℂ) * ∏ i ∈ S, X i := by rfl

@[simp, grind =] theorem eval_generatingPoly (μ : PMF (Finset ι)) (z : ι → ℂ) :
    eval z (generatingPoly μ) = ∑ S : Finset ι, ((μ S).toReal : ℂ) * ∏ i ∈ S, z i := by
  simp [generatingPoly_def]

@[simp, grind =] theorem generatingPoly_pure (S : Finset ι) :
    generatingPoly (PMF.pure S) = ∏ i ∈ S, X i := by
  classical
  rw [generatingPoly_def, Finset.sum_eq_single S]
  · simp
  · intro T _ hne
    simp [PMF.pure_apply, hne]
  · simp

/-- Coefficient formula for `generatingPoly μ`: `coeff m (generatingPoly μ)` equals `(μ S).toReal`
when `m` is `{0, 1}`-valued with `S = m.support`, and `0` otherwise. -/
theorem coeff_generatingPoly (μ : PMF (Finset ι)) (m : ι →₀ ℕ) :
    (generatingPoly μ).coeff m =
      if ∀ i, m i ≤ 1 then ((μ m.support).toReal : ℂ) else 0 := by
  classical
  rw [generatingPoly_def, coeff_sum]
  have hterm : ∀ S : Finset ι,
      (C ((μ S).toReal : ℂ) * ∏ i ∈ S, X i).coeff m =
        if setExp S = m then ((μ S).toReal : ℂ) else 0 := fun S ↦ by
    rw [coeff_C_mul, prod_X_eq_monomial_setExp, coeff_monomial]
    split_ifs <;> simp
  simp_rw [hterm]
  split_ifs with hm
  · rw [Finset.sum_eq_single m.support]
    · have heq : setExp m.support = m := by
        ext i
        by_cases hi : i ∈ m.support
        · have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          have := hm i
          rw [setExp_of_mem hi]; omega
        · rw [setExp_of_notMem hi, Finsupp.notMem_support_iff.mp hi]
      rw [ite_eq_left heq]
    · exact fun _ _ hne ↦ ite_eq_right fun heq ↦ hne (by rw [← heq, support_setExp])
    · simp
  · refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right fun heq ↦ hm fun i ↦ ?_
    rw [← heq]
    by_cases hi : i ∈ S
    · simp [setExp_of_mem hi]
    · simp [setExp_of_notMem hi]

private lemma coeff_setExp_generatingPoly (μ : PMF (Finset ι)) (S : Finset ι) :
    (generatingPoly μ).coeff (setExp S) = ((μ S).toReal : ℂ) := by
  classical
  have hle : ∀ i, setExp S i ≤ 1 := fun i ↦ by
    by_cases hi : i ∈ S
    · simp [setExp_of_mem hi]
    · simp [setExp_of_notMem hi]
  rw [coeff_generatingPoly, ite_eq_left hle, support_setExp]

/-- Evaluating `generatingPoly μ` at the all-ones vector `1 : ι → ℂ` yields `1`. -/
@[grind =] theorem eval_one_generatingPoly (μ : PMF (Finset ι)) :
    eval (1 : ι → ℂ) (generatingPoly μ) = 1 := by
  rw [eval_generatingPoly]
  simp only [Pi.one_apply, Finset.prod_const_one, mul_one, ← Complex.ofReal_sum,
    PMF.sum_toReal_eq_one, Complex.ofReal_one]

/-- The generating polynomial of any `PMF (Finset ι)` is nonzero. -/
theorem generatingPoly_ne_zero (μ : PMF (Finset ι)) : generatingPoly μ ≠ 0 := fun h0 ↦ by
  have hev := congrArg (eval (1 : ι → ℂ)) h0
  rw [eval_one_generatingPoly, map_zero] at hev
  exact one_ne_zero hev

/-- Every generating polynomial is multiaffine (`degreeOf i ≤ 1` in each coordinate `i`). -/
theorem degreeOf_generatingPoly_le_one (μ : PMF (Finset ι)) (i : ι) :
    (generatingPoly μ).degreeOf i ≤ 1 := by
  classical
  rw [generatingPoly_def]
  exact (degreeOf_sum_le i _ _).trans (Finset.sup_le fun S _ ↦
    (degreeOf_mul_le i _ _).trans (by simpa [degreeOf_C] using degreeOf_prod_X_le_one S i))

/-- Partial derivative of `generatingPoly μ` with respect to coordinate `i`. -/
theorem pderiv_generatingPoly [DecidableEq ι] (μ : PMF (Finset ι)) (i : ι) :
    pderiv i (generatingPoly μ) =
      ∑ S : Finset ι with i ∈ S, C ((μ S).toReal : ℂ) * ∏ j ∈ S.erase i, X j := by
  rw [generatingPoly_def, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_prod_X, mul_ite, mul_zero]

/-- Specializing coordinate `i` to `0` in `generatingPoly μ` retains sets avoiding `i`. -/
theorem coordSpecialize_zero_generatingPoly [DecidableEq ι] (μ : PMF (Finset ι)) (i : ι) :
    coordSpecialize i 0 (generatingPoly μ) =
      ∑ S : Finset ι with i ∉ S, C ((μ S).toReal : ℂ) * ∏ j ∈ S, X j := by
  rw [generatingPoly_def, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hC :
      coordSpecialize i 0 (C ((μ S).toReal : ℂ) : MvPolynomial ι ℂ) = C ((μ S).toReal : ℂ) := by
    simp
  rw [map_mul, hC, coordSpecialize_prod_X]
  by_cases hi : i ∈ S <;> simp [hi]

/-- Specializing all coordinates in `R : Finset ι` to `1` in `generatingPoly μ` replaces `X^S` by
`X^{S \ R}`. -/
theorem subsetSpecialize_one_generatingPoly [DecidableEq ι] (μ : PMF (Finset ι)) (R : Finset ι) :
    subsetSpecialize R (fun _ ↦ (1 : ℂ)) (generatingPoly μ) =
      ∑ S : Finset ι, C ((μ S).toReal : ℂ) * ∏ j ∈ S \ R, X j := by
  apply MvPolynomial.funext
  intro z
  rw [eval_subsetSpecialize, eval_generatingPoly, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [map_mul, eval_C, map_prod, eval_X]
  congr 1
  conv_lhs => rw [← Finset.sdiff_union_inter S R]
  rw [Finset.prod_union (Finset.disjoint_sdiff_inter S R)]
  have h1 : (∏ x ∈ S ∩ R, (if x ∈ R then (1 : ℂ) else z x)) = 1 :=
    Finset.prod_eq_one fun x hx ↦ ite_eq_left (Finset.mem_inter.mp hx).2
  have h2 : (∏ x ∈ S \ R, (if x ∈ R then (1 : ℂ) else z x)) = ∏ j ∈ S \ R, z j :=
    Finset.prod_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_sdiff.mp hx).2
  rw [h1, h2, mul_one]

/-- Evaluating `pderiv i (generatingPoly μ)` at `z` sums over `S` containing `i`. -/
theorem eval_pderiv_generatingPoly [DecidableEq ι] (μ : PMF (Finset ι)) (i : ι) (z : ι → ℂ) :
    eval z (pderiv i (generatingPoly μ)) =
      ∑ S : Finset ι with i ∈ S, ((μ S).toReal : ℂ) * ∏ j ∈ S.erase i, z j := by
  rw [pderiv_generatingPoly, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Support characterization of `generatingPoly μ`. -/
theorem mem_support_generatingPoly_iff (μ : PMF (Finset ι)) (m : ι →₀ ℕ) :
    m ∈ (generatingPoly μ).support ↔ (∀ i, m i ≤ 1) ∧ μ m.support ≠ 0 := by
  rw [mem_support_iff, coeff_generatingPoly]
  split_ifs with hm <;> simp [hm, ENNReal.toReal_eq_zero_iff, μ.apply_ne_top]

/-- Indicator multi-index `Finsupp.indicator S (fun _ _ ↦ 1)` membership in
`(generatingPoly μ).support`. -/
theorem indicator_mem_support_generatingPoly_iff (μ : PMF (Finset ι)) (S : Finset ι) :
    Finsupp.indicator S (fun _ _ ↦ 1) ∈ (generatingPoly μ).support ↔ μ S ≠ 0 := by
  change setExp S ∈ (generatingPoly μ).support ↔ μ S ≠ 0
  rw [mem_support_iff, coeff_setExp_generatingPoly, ne_eq, Complex.ofReal_eq_zero,
    ENNReal.toReal_eq_zero_iff]
  simp [μ.apply_ne_top]

/-- A probability distribution $\mu$ on `Finset ι` is *Strongly Rayleigh* if `generatingPoly μ` is
upper-half-plane stable. -/
def IsStronglyRayleigh (μ : PMF (Finset ι)) : Prop := (generatingPoly μ).IsHalfPlaneStable

theorem isStronglyRayleigh_def (μ : PMF (Finset ι)) :
    IsStronglyRayleigh μ = (generatingPoly μ).IsHalfPlaneStable := by rfl

@[simp, grind =] theorem isStronglyRayleigh_iff {μ : PMF (Finset ι)} :
    IsStronglyRayleigh μ ↔ (generatingPoly μ).IsHalfPlaneStable := by rfl

/-- Unwrap `IsStronglyRayleigh` to `IsHalfPlaneStable` of `generatingPoly μ`. -/
theorem IsStronglyRayleigh.isHalfPlaneStable {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ) :
    (generatingPoly μ).IsHalfPlaneStable := hμ

/-- Every Dirac point mass `PMF.pure S` on `Finset ι` is Strongly Rayleigh. -/
theorem isStronglyRayleigh_pure (S : Finset ι) : IsStronglyRayleigh (PMF.pure S) := by
  rw [isStronglyRayleigh_iff, generatingPoly_pure, isHalfPlaneStable_iff_forall]
  intro z hz
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
    rw [eval_X] at h0
    exact (hz i).ne' (by simp [h0])

/-- The generating polynomial of a $k$-homogeneous distribution is homogeneous of degree $k$. -/
theorem isHomogeneous_generatingPoly_of_isHomogeneousDist {μ : PMF (Finset ι)} {k : ℕ}
    (h : IsHomogeneousDist μ k) : (generatingPoly μ).IsHomogeneous k := by
  intro m hm
  obtain ⟨hle, hμ⟩ := (mem_support_generatingPoly_iff μ m).mp (mem_support_iff.mpr hm)
  have hw : Finsupp.weight 1 m = m.degree :=
    DFunLike.congr_fun Finsupp.degree_eq_weight_one.symm m
  have heq : m = setExp m.support := by
    ext i
    by_cases hi : i ∈ m.support
    · have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have := hle i
      rw [setExp_of_mem hi]; omega
    · rw [setExp_of_notMem hi, Finsupp.notMem_support_iff.mp hi]
  rw [hw, heq, degree_setExp, h m.support hμ]

/-- `(generatingPoly μ).IsHomogeneous k` holds iff `IsHomogeneousDist μ k`. -/
theorem isHomogeneous_generatingPoly_iff {μ : PMF (Finset ι)} {k : ℕ} :
    (generatingPoly μ).IsHomogeneous k ↔ IsHomogeneousDist μ k := by
  refine ⟨fun hdeg S hS ↦ ?_, isHomogeneous_generatingPoly_of_isHomogeneousDist⟩
  have hc : (generatingPoly μ).coeff (setExp S) ≠ 0 := by
    rw [coeff_setExp_generatingPoly, ne_eq, Complex.ofReal_eq_zero, ENNReal.toReal_eq_zero_iff]
    exact not_or.mpr ⟨hS, μ.apply_ne_top S⟩
  have hw := hdeg hc
  have hdeg_eq : Finsupp.weight 1 (setExp S) = (setExp S).degree :=
    DFunLike.congr_fun Finsupp.degree_eq_weight_one.symm (setExp S)
  rwa [hdeg_eq, degree_setExp] at hw

end GeneratingPoly

section MarginalsAndEvents

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Marginal inclusion probability $\Pr_{S \sim \mu}[i \in S]$ of element `i : ι`. -/
noncomputable def coordMarginal (μ : PMF (Finset ι)) (i : ι) : ℝ :=
  ∑ S : Finset ι with i ∈ S, (μ S).toReal

theorem coordMarginal_def (μ : PMF (Finset ι)) (i : ι) :
    coordMarginal μ i = ∑ S : Finset ι with i ∈ S, (μ S).toReal := by rfl

@[simp, grind =] theorem marginal_pure (S : Finset ι) (i : ι) :
    coordMarginal (PMF.pure S) i = if i ∈ S then 1 else 0 := by
  rw [coordMarginal_def, Finset.sum_filter, Finset.sum_eq_single S]
  · simp
  · intro T _ hne
    simp [PMF.pure_apply, hne]
  · simp

theorem marginal_nonneg (μ : PMF (Finset ι)) (i : ι) : 0 ≤ coordMarginal μ i :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem marginal_le_one (μ : PMF (Finset ι)) (i : ι) : coordMarginal μ i ≤ 1 := by
  rw [coordMarginal_def, ← μ.sum_toReal_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ ENNReal.toReal_nonneg

theorem sum_notMem_eq_one_sub_marginal (μ : PMF (Finset ι)) (i : ι) :
    (∑ S : Finset ι with i ∉ S, (μ S).toReal) = 1 - coordMarginal μ i := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun S : Finset ι ↦ i ∈ S) (f := fun S ↦ (μ S).toReal)
  rw [μ.sum_toReal_eq_one, ← coordMarginal_def] at hsplit
  linarith

theorem marginal_eq_zero_iff (μ : PMF (Finset ι)) (i : ι) :
    coordMarginal μ i = 0 ↔ ∀ S : Finset ι, i ∈ S → μ S = 0 := by
  rw [coordMarginal_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  refine ⟨fun h S hi ↦ ?_, fun h S hS ↦ by rw [h S (Finset.mem_filter.mp hS).2]; simp⟩
  have h0 := h S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi⟩)
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (μ.apply_ne_top S)

theorem marginal_eq_one_iff (μ : PMF (Finset ι)) (i : ι) :
    coordMarginal μ i = 1 ↔ ∀ S : Finset ι, i ∉ S → μ S = 0 := by
  have hsub := sum_notMem_eq_one_sub_marginal μ i
  have hiff : (∑ S : Finset ι with i ∉ S, (μ S).toReal) = 0 ↔ coordMarginal μ i = 1 :=
    ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  rw [← hiff, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  refine ⟨fun h S hi ↦ ?_, fun h S hS ↦ by rw [h S (Finset.mem_filter.mp hS).2]; simp⟩
  have h0 := h S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi⟩)
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (μ.apply_ne_top S)

/-- For a $k$-homogeneous distribution $\mu$, the sum of all marginals equals $k$. -/
theorem sum_marginal_eq_of_isHomogeneousDist {μ : PMF (Finset ι)} {k : ℕ}
    (h : IsHomogeneousDist μ k) : ∑ i : ι, coordMarginal μ i = k := by
  simp_rw [coordMarginal_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hcard : ∀ S : Finset ι,
      (∑ i : ι, if i ∈ S then (μ S).toReal else 0) = (μ S).toReal * k := fun S ↦ by
    by_cases hS : μ S = 0
    · simp [hS]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_comm, h S hS]
  simp_rw [hcard, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]

/-- Evaluating `pderiv i (generatingPoly μ)` at `1` recovers `(coordMarginal μ i : ℂ)`. -/
theorem marginal_eq_eval_pderiv_one (μ : PMF (Finset ι)) (i : ι) :
    eval (1 : ι → ℂ) (pderiv i (generatingPoly μ)) = (coordMarginal μ i : ℂ) := by
  rw [eval_pderiv_generatingPoly, coordMarginal_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Cylinder-event probability $\Pr_{S \sim \mu}[A \subseteq S \wedge B \cap S = \emptyset]$. -/
noncomputable def eventProb (μ : PMF (Finset ι)) (A B : Finset ι) : ℝ :=
  ∑ S : Finset ι with A ⊆ S ∧ Disjoint B S, (μ S).toReal

theorem eventProb_def (μ : PMF (Finset ι)) (A B : Finset ι) :
    eventProb μ A B = ∑ S : Finset ι with A ⊆ S ∧ Disjoint B S, (μ S).toReal := by rfl

theorem eventProb_nonneg (μ : PMF (Finset ι)) (A B : Finset ι) : 0 ≤ eventProb μ A B :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem eventProb_le_one (μ : PMF (Finset ι)) (A B : Finset ι) : eventProb μ A B ≤ 1 := by
  rw [eventProb_def, ← μ.sum_toReal_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ ENNReal.toReal_nonneg

@[simp, grind =] theorem eventProb_empty_empty (μ : PMF (Finset ι)) : eventProb μ ∅ ∅ = 1 := by
  simp [eventProb_def]

@[simp, grind =] theorem eventProb_singleton_empty (μ : PMF (Finset ι)) (i : ι) :
    eventProb μ {i} ∅ = coordMarginal μ i := by simp [eventProb_def, coordMarginal_def]

@[simp, grind =] theorem eventProb_empty_singleton (μ : PMF (Finset ι)) (i : ι) :
    eventProb μ ∅ {i} = 1 - coordMarginal μ i := by
  rw [eventProb_def, ← sum_notMem_eq_one_sub_marginal]
  simp

theorem eventProb_eq_zero_of_not_disjoint (μ : PMF (Finset ι)) {A B : Finset ι}
    (h : ¬ Disjoint A B) : eventProb μ A B = 0 := by
  rw [eventProb_def]
  refine Finset.sum_eq_zero fun _ hS ↦ ?_
  obtain ⟨hAS, hBS⟩ := (Finset.mem_filter.mp hS).2
  exact absurd (hBS.symm.mono_left hAS) h

theorem exists_mem_of_eventProb_pos {μ : PMF (Finset ι)} {A B : Finset ι}
    (h : 0 < eventProb μ A B) : ∃ S : Finset ι, A ⊆ S ∧ Disjoint B S ∧ μ S ≠ 0 := by
  by_contra! hall
  rw [eventProb_def] at h
  have h0 : ∑ S : Finset ι with A ⊆ S ∧ Disjoint B S, (μ S).toReal = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      obtain ⟨hA, hB⟩ := (Finset.mem_filter.mp hS).2
      simp [hall S hA hB]
  linarith

theorem card_le_of_isHomogeneousDist_of_eventProb_pos {μ : PMF (Finset ι)} {k : ℕ}
    (hdeg : IsHomogeneousDist μ k) {A B : Finset ι} (hpos : 0 < eventProb μ A B) :
    A.card ≤ k := by
  obtain ⟨S, hAS, _, hμS⟩ := exists_mem_of_eventProb_pos hpos
  exact (Finset.card_le_card hAS).trans_eq (hdeg S hμS)

end MarginalsAndEvents

/-! ### Closure Under Positive External Fields (Exponential Tilts) -/

section ExternalField

variable {ι : Type*} [Fintype ι]

/-- Partition function $Z_\mu(w) = \sum_{S \subseteq \iota} \mu(S) \prod_{i \in S} w_i$. -/
noncomputable def tiltPartition (μ : PMF (Finset ι)) (w : ι → ℝ) : ℝ :=
  ∑ S : Finset ι, (μ S).toReal * ∏ i ∈ S, w i

theorem tiltPartition_def (μ : PMF (Finset ι)) (w : ι → ℝ) :
    tiltPartition μ w = ∑ S : Finset ι, (μ S).toReal * ∏ i ∈ S, w i := by rfl

@[simp, grind =] theorem tiltPartition_one (μ : PMF (Finset ι)) :
    tiltPartition μ (fun _ ↦ 1) = 1 := by simp [tiltPartition_def]

theorem eval_generatingPoly_ofReal (μ : PMF (Finset ι)) (w : ι → ℝ) :
    eval (fun i ↦ (w i : ℂ)) (generatingPoly μ) = (tiltPartition μ w : ℂ) := by
  rw [eval_generatingPoly, tiltPartition_def]
  push_cast
  rfl

theorem tiltPartition_pos (μ : PMF (Finset ι)) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    0 < tiltPartition μ w := by
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset ι, 0 < (μ S₀).toReal := by
    by_contra! hle
    have h0 : ∑ S : Finset ι, (μ S).toReal = 0 :=
      Finset.sum_eq_zero fun S _ ↦ le_antisymm (hle S) ENNReal.toReal_nonneg
    linarith [μ.sum_toReal_eq_one]
  rw [tiltPartition_def]
  exact Finset.sum_pos'
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ ↦ (hw i).le))
    ⟨S₀, Finset.mem_univ S₀, mul_pos hS₀ (Finset.prod_pos fun i _ ↦ hw i)⟩

/-- Total mass identity for external-field weights. -/
theorem tiltPMF_sum_eq_one (μ : PMF (Finset ι)) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    (∑ S : Finset ι, ENNReal.ofReal (((μ S).toReal * ∏ i ∈ S, w i) / tiltPartition μ w)) = 1 := by
  have hZ := tiltPartition_pos μ hw
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
    div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ ↦ (hw i).le)) hZ.le]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← tiltPartition_def, mul_inv_cancel₀ hZ.ne',
    ENNReal.ofReal_one]

/-- External-field (exponential tilt) distribution $\mu_w$ (`w i > 0`). -/
noncomputable def tiltPMF (μ : PMF (Finset ι)) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    PMF (Finset ι) :=
  PMF.ofFintype (fun S ↦ ENNReal.ofReal (((μ S).toReal * ∏ i ∈ S, w i) / tiltPartition μ w))
    (tiltPMF_sum_eq_one μ hw)

theorem tiltPMF_def (μ : PMF (Finset ι)) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    tiltPMF μ w hw = PMF.ofFintype
      (fun S ↦ ENNReal.ofReal (((μ S).toReal * ∏ i ∈ S, w i) / tiltPartition μ w))
      (tiltPMF_sum_eq_one μ hw) := by rfl

@[simp, grind =] theorem tiltPMF_apply (μ : PMF (Finset ι)) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (S : Finset ι) :
    tiltPMF μ w hw S =
      ENNReal.ofReal (((μ S).toReal * ∏ i ∈ S, w i) / tiltPartition μ w) := by
  rw [tiltPMF_def, PMF.ofFintype_apply]

@[grind =] theorem toReal_tiltPMF_apply (μ : PMF (Finset ι)) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (S : Finset ι) :
    (tiltPMF μ w hw S).toReal = ((μ S).toReal * ∏ i ∈ S, w i) / tiltPartition μ w := by
  rw [tiltPMF_apply, ENNReal.toReal_ofReal (div_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ ↦ (hw i).le))
    (tiltPartition_pos μ hw).le)]

theorem tiltPMF_apply_ne_zero_iff (μ : PMF (Finset ι)) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (S : Finset ι) : tiltPMF μ w hw S ≠ 0 ↔ μ S ≠ 0 := by
  have hZ : tiltPartition μ w ≠ 0 := (tiltPartition_pos μ hw).ne'
  have hprod : (∏ i ∈ S, w i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hw i).ne'
  have htr : (tiltPMF μ w hw S).toReal = 0 ↔ μ S = 0 := by
    rw [toReal_tiltPMF_apply, div_eq_zero_iff, mul_eq_zero]
    simp [hZ, hprod, ENNReal.toReal_eq_zero_iff, μ.apply_ne_top S]
  rw [ne_eq, ne_eq, ← htr, ENNReal.toReal_eq_zero_iff]
  simp

/-- Generating polynomial of `tiltPMF μ w hw` via `MvPolynomial.coordAffine w 0`. -/
theorem generatingPoly_tiltPMF (μ : PMF (Finset ι)) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    generatingPoly (tiltPMF μ w hw) =
      C ((tiltPartition μ w : ℂ))⁻¹ * coordAffine w 0 (generatingPoly μ) := by
  rw [generatingPoly_def, generatingPoly_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hC : coordAffine w 0 (C ((μ S).toReal : ℂ) : MvPolynomial ι ℂ) = C ((μ S).toReal : ℂ) := by
    simp
  rw [toReal_tiltPMF_apply, map_mul, hC, map_prod]
  simp only [coordAffine_X, Pi.zero_apply, map_zero, add_zero, Finset.prod_mul_distrib, ← map_prod]
  rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  push_cast
  ring

/-- Positive external-field tilting preserves the Strongly Rayleigh property. -/
theorem IsStronglyRayleigh.tiltPMF {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ)
    (w : ι → ℝ) (hw : ∀ i,
      0 < w i) : IsStronglyRayleigh (PaperLib.ProbabilityTheory.tiltPMF μ w hw) := by
  rw [isStronglyRayleigh_iff, generatingPoly_tiltPMF, isHalfPlaneStable_mul_iff,
    isHalfPlaneStable_C_iff]
  exact ⟨inv_ne_zero (Complex.ofReal_ne_zero.mpr (tiltPartition_pos μ hw).ne'),
    hμ.isHalfPlaneStable.coordAffine hw fun _ ↦ le_rfl⟩

/-- Positive external-field tilting preserves $k$-homogeneity. -/
theorem IsHomogeneousDist.tiltPMF {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsHomogeneousDist μ k)
    (w : ι → ℝ) (hw : ∀ i,
      0 < w i) : IsHomogeneousDist (PaperLib.ProbabilityTheory.tiltPMF μ w hw) k :=
  fun S hS ↦ hμ S ((tiltPMF_apply_ne_zero_iff μ w hw S).mp hS)

end ExternalField

/-! ### Coordinate Reindexing, Disjoint-Union Products, and $t$-Fold Products -/

section ProductsAndEquiv

/-- Bundled equivalence `Finset ι × Finset κ ≃ Finset (ι ⊕ κ)` via `Finset.disjSum`. -/
def finsetDisjSumEquiv (ι κ : Type*) : Finset ι × Finset κ ≃ Finset (ι ⊕ κ) where
  toFun p := p.1.disjSum p.2
  invFun U := (U.toLeft, U.toRight)
  left_inv _ := Prod.ext Finset.toLeft_disjSum Finset.toRight_disjSum
  right_inv _ := Finset.toLeft_disjSum_toRight

theorem finsetDisjSumEquiv_def (ι κ : Type*) :
    finsetDisjSumEquiv ι κ =
      { toFun := fun p ↦ p.1.disjSum p.2
        invFun := fun U ↦ (U.toLeft, U.toRight)
        left_inv := fun _ ↦ Prod.ext Finset.toLeft_disjSum Finset.toRight_disjSum
        right_inv := fun _ ↦ Finset.toLeft_disjSum_toRight } := by rfl

@[simp, grind =] theorem finsetDisjSumEquiv_apply {ι κ : Type*} (p : Finset ι × Finset κ) :
    finsetDisjSumEquiv ι κ p = p.1.disjSum p.2 := by rfl

@[simp, grind =] theorem finsetDisjSumEquiv_symm_apply {ι κ : Type*} (U : Finset (ι ⊕ κ)) :
    (finsetDisjSumEquiv ι κ).symm U = (U.toLeft, U.toRight) := by rfl

/-- Row embedding `i ↦ (r, i)` into `Fin t × ι`. -/
def rowEmb {ι : Type*} {t : ℕ} (r : Fin t) : ι ↪ Fin t × ι :=
  ⟨fun i ↦ (r, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩

theorem rowEmb_def {ι : Type*} {t : ℕ} (r : Fin t) :
    rowEmb r = ⟨fun i : ι ↦ (r, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by rfl

@[simp, grind =] theorem rowEmb_apply {ι : Type*} {t : ℕ} (r : Fin t) (i : ι) :
    rowEmb r i = (r, i) := by rfl

private lemma mem_map_rowEmb {ι : Type*} {t : ℕ} (r : Fin t) (A : Finset ι)
    (p : Fin t × ι) : p ∈ A.map (rowEmb r) ↔ p.1 = r ∧ p.2 ∈ A := by
  rcases p with ⟨r', i⟩
  simp only [Finset.mem_map, rowEmb_apply, Prod.mk.injEq]
  exact ⟨fun ⟨_j, hj, hr, hji⟩ ↦ ⟨hr.symm, hji ▸ hj⟩, fun ⟨hr, hi⟩ ↦ ⟨i, hi, hr.symm, rfl⟩⟩

/-- Slice fiber `{i : ι | (r, i) ∈ S}` of `S : Finset (Fin t × ι)` at row `r : Fin t`. -/
def prodSlice {ι : Type*} {t : ℕ} (r : Fin t) (S : Finset (Fin t × ι)) : Finset ι :=
  S.filterMap (fun p ↦ if p.1 = r then some p.2 else none) (by
    rintro ⟨r₁, _⟩ ⟨r₂, _⟩ _ h₁ h₂
    simp only [Option.mem_def] at h₁ h₂
    split_ifs at h₁ h₂ with hr₁ hr₂
    subst hr₁; subst hr₂; cases h₁; cases h₂; rfl)

theorem prodSlice_def {ι : Type*} {t : ℕ} (r : Fin t) (S : Finset (Fin t × ι)) :
    prodSlice r S = S.filterMap (fun p ↦ if p.1 = r then some p.2 else none) (by
      rintro ⟨r₁, _⟩ ⟨r₂, _⟩ _ h₁ h₂
      simp only [Option.mem_def] at h₁ h₂
      split_ifs at h₁ h₂ with hr₁ hr₂
      subst hr₁; subst hr₂; cases h₁; cases h₂; rfl) := by rfl

@[simp, grind =] theorem mem_prodSlice {ι : Type*} {t : ℕ} (r : Fin t) (S : Finset (Fin t × ι))
    (i : ι) : i ∈ prodSlice r S ↔ (r, i) ∈ S := by simp [prodSlice]

/-- Equivalence `(Fin t → Finset ι) ≃ Finset (Fin t × ι)` assembling $t$ row subsets. -/
def finFunFinsetEquiv (t : ℕ) (ι : Type*) [DecidableEq ι] :
    (Fin t → Finset ι) ≃ Finset (Fin t × ι) where
  toFun F := Finset.univ.biUnion fun r ↦ (F r).map (rowEmb r)
  invFun S r := prodSlice r S
  left_inv F := by
    funext r; ext i; simp
  right_inv S := by
    ext ⟨r, i⟩; simp

@[simp, grind =] theorem finFunFinsetEquiv_apply (t : ℕ) (ι : Type*) [DecidableEq ι]
    (F : Fin t → Finset ι) :
    finFunFinsetEquiv t ι F = Finset.univ.biUnion fun r ↦ (F r).map (rowEmb r) := by rfl

@[simp, grind =] theorem finFunFinsetEquiv_symm_apply (t : ℕ) (ι : Type*) [DecidableEq ι]
    (S : Finset (Fin t × ι)) (r : Fin t) :
    (finFunFinsetEquiv t ι).symm S r = prodSlice r S := by rfl

@[grind =] theorem prodSlice_finFunFinsetEquiv {ι : Type*} {t : ℕ} [DecidableEq ι]
    (F : Fin t → Finset ι) (r : Fin t) :
    prodSlice r (finFunFinsetEquiv t ι F) = F r :=
  congrFun ((finFunFinsetEquiv t ι).left_inv F) r

private lemma disjoint_map_rowEmb {ι : Type*} {t : ℕ} (F : Fin t → Finset ι) {r₁ r₂ : Fin t}
    (hne : r₁ ≠ r₂) : Disjoint ((F r₁).map (rowEmb r₁)) ((F r₂).map (rowEmb r₂)) := by
  rw [Finset.disjoint_left]
  intro p h₁ h₂
  rw [mem_map_rowEmb] at h₁ h₂
  exact hne (h₁.1.symm.trans h₂.1)

theorem card_eq_sum_card_prodSlice {ι : Type*} {t : ℕ} (S : Finset (Fin t × ι)) :
    S.card = ∑ r : Fin t, (prodSlice r S).card := by
  classical
  have hS : S = Finset.univ.biUnion (fun r : Fin t ↦ (prodSlice r S).map (rowEmb r)) := by
    ext ⟨r, i⟩; simp
  conv_lhs => rw [hS]
  rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_map_rowEmb (fun r ↦ prodSlice r S) hne)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _

section FintypeProducts

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Generating polynomial under bijective coordinate reindexing `e : ι ≃ κ`. -/
theorem generatingPoly_map_equiv (e : ι ≃ κ) (μ : PMF (Finset ι)) :
    generatingPoly (μ.map (Finset.map e.toEmbedding)) = rename e (generatingPoly μ) := by
  let E : Finset ι ≃ Finset κ :=
    ⟨Finset.map e.toEmbedding, Finset.map e.symm.toEmbedding,
      fun S ↦ by ext x; simp, fun T ↦ by ext y; simp⟩
  have hmap_apply : ∀ T : Finset κ,
      μ.map (Finset.map e.toEmbedding) T = μ (E.symm T) := fun T ↦ by
    rw [PMF.map_apply, tsum_eq_single (E.symm T)]
    · have hET : Finset.map e.toEmbedding (E.symm T) = T := E.apply_symm_apply T
      simp [hET]
    · intro S hne
      have hne' : T ≠ Finset.map e.toEmbedding S := fun hTS ↦
        hne ((E.symm_apply_eq.mpr (show T = E S from hTS)).symm)
      simp [hne']
  rw [generatingPoly_def, generatingPoly_def, map_sum, ← E.sum_comp]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have happ : μ.map (Finset.map e.toEmbedding) (Finset.map e.toEmbedding S) = μ S := by
    change μ.map (Finset.map e.toEmbedding) (E S) = μ S
    rw [hmap_apply (E S), E.symm_apply_apply]
  simp only [E, Equiv.coe_fn_mk, happ, map_mul, rename_C, map_prod, rename_X, Finset.prod_map]
  rfl

/-- Reindexing along `e : ι ≃ κ` preserves `IsStronglyRayleigh`. -/
theorem IsStronglyRayleigh.map_equiv {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ)
    (e : ι ≃ κ) : IsStronglyRayleigh (μ.map (Finset.map e.toEmbedding)) := by
  rw [isStronglyRayleigh_iff, generatingPoly_map_equiv]
  exact hμ.isHalfPlaneStable.rename e

/-- Reindexing along `e : ι' ≃ κ'` preserves `IsHomogeneousDist`. -/
theorem IsHomogeneousDist.map_equiv {ι' κ' : Type*} {μ : PMF (Finset ι')} {k : ℕ}
    (hμ : IsHomogeneousDist μ k) (e : ι' ≃ κ') :
    IsHomogeneousDist (μ.map (Finset.map e.toEmbedding)) k := by
  intro T hT
  have hmem : T ∈ (μ.map (Finset.map e.toEmbedding)).support := (PMF.mem_support_iff _ _).mpr hT
  rw [PMF.support_map] at hmem
  obtain ⟨S, hS, rfl⟩ := hmem
  rw [Finset.card_map, hμ S ((PMF.mem_support_iff _ _).mp hS)]

/-- Marginal inclusion probability transforms equivariantly under `e : ι ≃ κ`. -/
@[simp, grind =] theorem marginal_map_equiv [DecidableEq ι] [DecidableEq κ]
    (μ : PMF (Finset ι)) (e : ι ≃ κ) (a : ι) :
    coordMarginal (μ.map (Finset.map e.toEmbedding)) (e a) = coordMarginal μ a := by
  let E : Finset ι ≃ Finset κ :=
    ⟨Finset.map e.toEmbedding, Finset.map e.symm.toEmbedding,
      fun T ↦ by ext x; simp, fun S ↦ by ext x; simp⟩
  rw [coordMarginal_def, coordMarginal_def, Finset.sum_filter, Finset.sum_filter, ← E.sum_comp]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hmap : (μ.map (Finset.map e.toEmbedding)) (E T) = μ T := by
    rw [PMF.map_apply, tsum_eq_single T]
    · simp [E]
    · intro U hne
      have hne' : E T ≠ Finset.map e.toEmbedding U := fun hTU ↦ hne (E.injective hTU.symm)
      simp [hne']
  have hmem : e a ∈ E T ↔ a ∈ T := by simp [E]
  simp [hmap, hmem]

/-- Total mass identity for `sumProdPMF`. -/
theorem sumProdPMF_sum_eq_one (μ₁ : PMF (Finset ι)) (μ₂ : PMF (Finset κ)) :
    (∑ U : Finset (ι ⊕ κ), μ₁ U.toLeft * μ₂ U.toRight) = 1 := by
  rw [← (finsetDisjSumEquiv ι κ).sum_comp]
  simp only [finsetDisjSumEquiv_apply, Finset.toLeft_disjSum, Finset.toRight_disjSum,
    Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [(tsum_fintype _).symm.trans μ₁.tsum_coe, (tsum_fintype _).symm.trans μ₂.tsum_coe, mul_one]

/-- Independent disjoint-union product of `μ₁ : PMF (Finset ι)` and `μ₂ : PMF (Finset κ)`. -/
noncomputable def sumProdPMF (μ₁ : PMF (Finset ι)) (μ₂ : PMF (Finset κ)) :
    PMF (Finset (ι ⊕ κ)) :=
  PMF.ofFintype (fun U ↦ μ₁ U.toLeft * μ₂ U.toRight) (sumProdPMF_sum_eq_one μ₁ μ₂)

theorem sumProdPMF_def (μ₁ : PMF (Finset ι)) (μ₂ : PMF (Finset κ)) :
    sumProdPMF μ₁ μ₂ =
      PMF.ofFintype (fun U ↦ μ₁ U.toLeft * μ₂ U.toRight) (sumProdPMF_sum_eq_one μ₁ μ₂) := by rfl

@[simp, grind =] theorem sumProdPMF_apply (μ₁ : PMF (Finset ι)) (μ₂ : PMF (Finset κ))
    (U : Finset (ι ⊕ κ)) : sumProdPMF μ₁ μ₂ U = μ₁ U.toLeft * μ₂ U.toRight := by
  rw [sumProdPMF_def, PMF.ofFintype_apply]

@[grind =] theorem toReal_sumProdPMF_apply (μ₁ : PMF (Finset ι)) (μ₂ : PMF (Finset κ))
    (U : Finset (ι ⊕ κ)) :
    (sumProdPMF μ₁ μ₂ U).toReal = (μ₁ U.toLeft).toReal * (μ₂ U.toRight).toReal := by
  rw [sumProdPMF_apply, ENNReal.toReal_mul]

/-- Generating polynomial factorization for `sumProdPMF μ₁ μ₂`. -/
theorem generatingPoly_sumProdPMF (μ₁ : PMF (Finset ι)) (μ₂ : PMF (Finset κ)) :
    generatingPoly (sumProdPMF μ₁ μ₂) =
      rename Sum.inl (generatingPoly μ₁) * rename Sum.inr (generatingPoly μ₂) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_generatingPoly, map_mul, eval_rename, eval_rename, eval_generatingPoly,
    eval_generatingPoly, ← (finsetDisjSumEquiv ι κ).sum_comp]
  simp only [finsetDisjSumEquiv_apply, toReal_sumProdPMF_apply, Finset.toLeft_disjSum,
    Finset.toRight_disjSum, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hprod : (∏ x ∈ S.disjSum T, z x) = (∏ i ∈ S, z (Sum.inl i)) * ∏ j ∈ T, z (Sum.inr j) := by
    classical
    have hu : S.disjSum T = S.map Function.Embedding.inl ∪ T.map Function.Embedding.inr := by
      ext (a | b) <;> simp
    have hdisj : Disjoint (S.map Function.Embedding.inl) (T.map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]
      rintro (a | b) ha hb <;> simp at ha hb
    rw [hu, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    rfl
  rw [hprod]
  simp only [Function.comp_apply, Complex.ofReal_mul]
  ring

/-- Independent disjoint-union products preserve `IsStronglyRayleigh`. -/
theorem IsStronglyRayleigh.sumProd {μ₁ : PMF (Finset ι)} {μ₂ : PMF (Finset κ)}
    (h₁ : IsStronglyRayleigh μ₁) (h₂ : IsStronglyRayleigh μ₂) :
    IsStronglyRayleigh (sumProdPMF μ₁ μ₂) := by
  rw [isStronglyRayleigh_iff, generatingPoly_sumProdPMF, isHalfPlaneStable_mul_iff]
  exact ⟨h₁.isHalfPlaneStable.rename Sum.inl, h₂.isHalfPlaneStable.rename Sum.inr⟩

/-- Independent disjoint-union products add degrees of homogeneity. -/
theorem IsHomogeneousDist.sumProd {μ₁ : PMF (Finset ι)} {μ₂ : PMF (Finset κ)} {k₁ k₂ : ℕ}
    (h₁ : IsHomogeneousDist μ₁ k₁) (h₂ : IsHomogeneousDist μ₂ k₂) :
    IsHomogeneousDist (sumProdPMF μ₁ μ₂) (k₁ + k₂) := by
  intro U hU
  rw [sumProdPMF_apply, mul_ne_zero_iff] at hU
  rw [← Finset.card_toLeft_add_card_toRight (u := U), h₁ U.toLeft hU.1, h₂ U.toRight hU.2]

end FintypeProducts

section PiProd

variable {ι : Type*} [Fintype ι]

/-- Total mass identity for `piProdPMF`. -/
theorem piProdPMF_sum_eq_one (t : ℕ) (μ : PMF (Finset ι)) :
    (∑ S : Finset (Fin t × ι), ∏ r : Fin t, μ (prodSlice r S)) = 1 := by
  let _ : DecidableEq ι := Classical.decEq ι
  rw [← (finFunFinsetEquiv t ι).sum_comp]
  simp_rw [prodSlice_finFunFinsetEquiv, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ ↦ (tsum_fintype _).symm.trans μ.tsum_coe

/-- $t$-fold independent product distribution `piProdPMF t μ` on `Finset (Fin t × ι)`. -/
noncomputable def piProdPMF (t : ℕ) (μ : PMF (Finset ι)) : PMF (Finset (Fin t × ι)) :=
  PMF.ofFintype (fun S ↦ ∏ r : Fin t, μ (prodSlice r S)) (piProdPMF_sum_eq_one t μ)

theorem piProdPMF_def (t : ℕ) (μ : PMF (Finset ι)) :
    piProdPMF t μ =
      PMF.ofFintype (fun S ↦ ∏ r : Fin t, μ (prodSlice r S)) (piProdPMF_sum_eq_one t μ) := by rfl

@[simp, grind =] theorem piProdPMF_apply (t : ℕ) (μ : PMF (Finset ι)) (S : Finset (Fin t × ι)) :
    piProdPMF t μ S = ∏ r : Fin t, μ (prodSlice r S) := by
  rw [piProdPMF_def, PMF.ofFintype_apply]

@[grind =] theorem toReal_piProdPMF_apply (t : ℕ) (μ : PMF (Finset ι))
    (S : Finset (Fin t × ι)) :
    (piProdPMF t μ S).toReal = ∏ r : Fin t, (μ (prodSlice r S)).toReal := by
  rw [piProdPMF_apply, ENNReal.toReal_prod]

/-- Generating polynomial factorization for `piProdPMF t μ`. -/
theorem generatingPoly_piProdPMF (t : ℕ) (μ : PMF (Finset ι)) :
    generatingPoly (piProdPMF t μ) =
      ∏ r : Fin t, rename (fun i ↦ (r, i)) (generatingPoly μ) := by
  let _ : DecidableEq ι := Classical.decEq ι
  apply MvPolynomial.funext
  intro z
  rw [eval_generatingPoly, map_prod, ← (finFunFinsetEquiv t ι).sum_comp]
  simp_rw [toReal_piProdPMF_apply, prodSlice_finFunFinsetEquiv, eval_rename, eval_generatingPoly]
  have hprod_S : ∀ F : Fin t → Finset ι,
      (∏ p ∈ finFunFinsetEquiv t ι F, z p) = ∏ r : Fin t, ∏ i ∈ F r, z (r, i) := fun F ↦ by
    change (∏ p ∈ Finset.univ.biUnion (fun r : Fin t ↦ (F r).map (rowEmb r)), z p) = _
    rw [Finset.prod_biUnion (fun _ _ _ _ hne ↦ disjoint_map_rowEmb F hne)]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_map _ _ _
  simp_rw [hprod_S, Complex.ofReal_prod, ← Finset.prod_mul_distrib, Function.comp_apply]
  exact (Fintype.prod_sum fun r S ↦ ((μ S).toReal : ℂ) * ∏ i ∈ S, z (r, i)).symm

/-- Taking $t$ independent copies via `piProdPMF t μ` preserves `IsStronglyRayleigh`. -/
theorem IsStronglyRayleigh.piProd {μ : PMF (Finset ι)} (hμ : IsStronglyRayleigh μ) (t : ℕ) :
    IsStronglyRayleigh (piProdPMF t μ) := by
  rw [isStronglyRayleigh_iff, generatingPoly_piProdPMF]
  refine isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun r _ ↦
    (hμ.isHalfPlaneStable.rename (fun i ↦ (r, i))).eval_ne_zero hz

/-- Taking $t$ independent copies of a $k$-homogeneous distribution yields a
$(t \cdot k)$-homogeneous distribution. -/
theorem IsHomogeneousDist.piProd {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsHomogeneousDist μ k)
    (t : ℕ) : IsHomogeneousDist (piProdPMF t μ) (t * k) := by
  intro S hS
  rw [piProdPMF_apply, Finset.prod_ne_zero_iff] at hS
  rw [card_eq_sum_card_prodSlice]
  simp [show ∀ r : Fin t, (prodSlice r S).card = k from
    fun r ↦ hμ (prodSlice r S) (hS r (Finset.mem_univ r))]

/-- Pushing `piProdPMF t μ` forward along `prodSlice r` recovers `μ`. -/
@[simp, grind =] theorem map_prodSlice_piProdPMF {t : ℕ} (μ : PMF (Finset ι)) (r : Fin t) :
    (piProdPMF t μ).map (prodSlice r) = μ := by
  let _ : DecidableEq ι := Classical.decEq ι
  ext A
  rw [PMF.map_apply, tsum_fintype, ← (finFunFinsetEquiv t ι).sum_comp]
  simp_rw [piProdPMF_apply, prodSlice_finFunFinsetEquiv]
  let split := Equiv.piSplitAt r (fun _ : Fin t ↦ Finset ι)
  rw [← split.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single A]
  · have hterm : ∀ F' : {s : Fin t // s ≠ r} → Finset ι,
        (if A = split.symm (A, F') r then ∏ s : Fin t, μ (split.symm (A, F') s) else 0) =
          μ A * ∏ s : {s : Fin t // s ≠ r}, μ (F' s) := fun F' ↦ by
      have hself : split.symm (A, F') r = A := by simp [split, Equiv.piSplitAt_symm_apply]
      rw [ite_eq_left hself.symm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), hself]
      congr 1
      rw [Finset.prod_subtype (Finset.univ.erase r) (p := fun s ↦ s ≠ r) (by simp)]
      exact Finset.prod_congr rfl fun s _ ↦ by simp [split, Equiv.piSplitAt_symm_apply, s.2]
    simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum]
    have hprod_one : (∏ _s : {s : Fin t // s ≠ r}, ∑ x : Finset ι, μ x) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ (tsum_fintype _).symm.trans μ.tsum_coe
    rw [hprod_one, mul_one]
  · intro B _ hBA
    refine Finset.sum_eq_zero fun F' _ ↦ ?_
    have hself : split.symm (B, F') r = B := by simp [split, Equiv.piSplitAt_symm_apply]
    rw [hself, ite_eq_right hBA.symm]
  · simp

/-- Marginal of `(r, i)` under `piProdPMF t μ` equals `coordMarginal μ i`. -/
@[simp, grind =] theorem marginal_piProdPMF [DecidableEq ι] {t : ℕ} (μ : PMF (Finset ι))
    (p : Fin t × ι) : coordMarginal (piProdPMF t μ) p = coordMarginal μ p.2 := by
  rcases p with ⟨r, i⟩
  have h1 := marginal_eq_eval_pderiv_one (piProdPMF t μ) (r, i)
  rw [generatingPoly_piProdPMF, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    pderiv_mul] at h1
  have hnot_prod : pderiv (r, i)
      (∏ x ∈ Finset.univ.erase r, rename (fun j : ι ↦ (x, j)) (generatingPoly μ)) = 0 := by
    refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
    have hsub := vars_prod (s := Finset.univ.erase r)
      (f := fun x : Fin t ↦ rename (fun j : ι ↦ (x, j)) (generatingPoly μ))
    obtain ⟨s, hs, hms⟩ := Finset.mem_biUnion.mp (hsub hmem)
    obtain ⟨_, _, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hms)
    exact (Finset.ne_of_mem_erase hs) (Prod.mk.inj hj).1
  have hinj : Function.Injective (fun j : ι ↦ (r, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
  rw [hnot_prod, mul_zero, add_zero, pderiv_rename hinj, map_mul, eval_rename, map_prod] at h1
  have h1_prod : (∏ x ∈ Finset.univ.erase r,
      eval (1 : Fin t × ι → ℂ) (rename (fun j : ι ↦ (x, j)) (generatingPoly μ))) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ by
      rw [eval_rename]
      exact eval_one_generatingPoly μ
  have hcomp : ((1 : Fin t × ι → ℂ) ∘ fun j : ι ↦ (r, j)) = (1 : ι → ℂ) := rfl
  rw [h1_prod, mul_one, hcomp, marginal_eq_eval_pderiv_one] at h1
  exact Complex.ofReal_injective h1.symm

end PiProd

end ProductsAndEquiv

end PaperLib.ProbabilityTheory

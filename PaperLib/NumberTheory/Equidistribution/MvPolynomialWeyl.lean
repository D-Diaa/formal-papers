module

public import PaperLib.Dynamics.LatticeDensity.BoxFolnerDensity
public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Polynomial Zero-Locus Density, Linear Restrictions, and Simultaneous Weyl

This module develops multivariate polynomial equidistribution and lattice-density tools modulo
one over $\mathbb{Z}^d$ and the compact torus $(\mathbb{R}/\mathbb{Z})^\iota$:

- Quantitative Schwartz--Zippel bounds on integer boxes and symmetric cubes, proving that the zero
  locus of any nonzero multivariate polynomial has upper Banach density $0$ and its complement has
  uniform density $1$ (`Dynamics.upperBanachDensityZN_mvPolynomial_eq_zero`,
  `Dynamics.hasUniformDensity_mvPolynomial_ne_zero`).
- Degree preservation along generic integer lines $x \mapsto (a_1 x, \dots, a_d x)$ on a subset
  of uniform density $1$ (`Dynamics.hasUniformDensity_natDegree_linearRestriction`,
  `Dynamics.exists_hasUniformDensity_one_natDegree_linearRestriction`).
- Base-$B$ Kronecker polynomial substitution `MvPolynomial.kroneckerAlgHom`, preserving
  $\mathbb{Q}$-linear independence (`MvPolynomial.linearIndependent_kroneckerAlgHom`).
- Multidimensional Weyl's criterion on `UnitAddTorus`, simultaneous $1$-dimensional polynomial
  Weyl equidistribution, and simultaneous multivariate polynomial Diophantine approximation
  (`Real.isEquidistributedModOneTuple_iff_tendsto_stdExp`,
  `Real.exists_mvPolynomial_distInt_lt`).

## Main declarations

- `Dynamics.card_filter_boxWindow_mvPolynomial_eq_zero_le`,
  `Dynamics.cubeDensity_mvPolynomial_eq_zero_le`: quantitative Schwartz--Zippel bounds.
- `Dynamics.upperBanachDensityZN_mvPolynomial_eval_cast_eq_zero`,
  `Dynamics.upperBanachDensityZN_mvPolynomial_eq_zero`,
  `Dynamics.hasUniformDensity_mvPolynomial_eq_zero`,
  `Dynamics.hasUniformDensity_mvPolynomial_ne_zero`: zero-locus Banach and uniform densities.
- `Dynamics.hasUniformDensity_natDegree_linearRestriction`,
  `Dynamics.exists_hasUniformDensity_one_natDegree_linearRestriction`,
  `Dynamics.exists_intVec_natDegree_linearRestriction_of_pos`,
  `Dynamics.hasUniformDensity_natDegree_linearRestriction_forall`,
  `Dynamics.exists_intVec_natDegree_linearRestriction_forall`: generic degree preservation under
  linear restrictions $x \mapsto a x$.
- `MvPolynomial.kroneckerAlgHom`, `MvPolynomial.kroneckerAlgHom_eq_zero_of_totalDegree_lt`,
  `MvPolynomial.linearIndependent_kroneckerAlgHom`: Kronecker substitution and independence.
- `Real.IsEquidistributedModOneTuple`, `Real.isEquidistributedModOneTuple_iff_tendsto_stdExp`,
  `Real.isEquidistributedModOneTuple_polynomial_eval_iff`,
  `Real.exists_nat_distInt_lt_of_isEquidistributedModOneTuple`: multidimensional Weyl theory.
- `Real.exists_ratBasis_one_add`, `Real.isEquidistributedModOneTuple_mvPolynomial_kronecker`,
  `Real.exists_mvPolynomial_distInt_lt`,
  `Real.exists_mvPolynomial_distInt_lt_of_linearIndependent_with_rat`,
  `Real.exists_mvPolynomial_distInt_lt_of_ratSpan_dvd`: multivariate simultaneous Diophantine
  approximation under standard Lean axioms.
-/

@[expose] public section

namespace Dynamics

/-! ### Quantitative Schwartz--Zippel bounds and polynomial zero-locus density -/

private lemma schwartz_zippel_piFinset_totalDegree_cast
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [DecidableEq R]
    {d : ℕ} {p : MvPolynomial (Fin d) R} (hp : p ≠ 0)
    (T : Fin d → Finset ℤ) {L : ℕ} (hT : ∀ i : Fin d, L ≤ (T i).card) :
    (((Fintype.piFinset T).filter fun x ↦
        MvPolynomial.eval (fun i ↦ (x i : R)) p = 0).card : ℝ) * (L : ℝ) ≤
      (p.totalDegree : ℝ) * ((Fintype.piFinset T).card : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [CharP.cast_eq_zero, mul_zero]; positivity
  let S : Fin d → Finset R := fun i ↦ (T i).image (Int.cast : ℤ → R)
  have hS_card : ∀ i : Fin d, (S i).card = (T i).card := fun i ↦
    Finset.card_image_of_injective (T i) Int.cast_injective
  have hS_pos : ∀ i : Fin d, 0 < (S i).card := fun i ↦ by have := hT i; rw [hS_card i]; omega
  have hsz := MvPolynomial.schwartz_zippel_sup_sum hp S
  have hsup_le : (p.support.sup fun s ↦ ∑ i : Fin d, ((s i : ℚ≥0) / ((S i).card : ℚ≥0))) ≤
      ((p.totalDegree : ℚ≥0) / (L : ℚ≥0)) := by
    refine Finset.sup_le fun s hs ↦ ?_
    have hsum_le : (∑ i : Fin d, ((s i : ℚ≥0) / ((S i).card : ℚ≥0))) ≤
        ∑ i : Fin d, ((s i : ℚ≥0) / (L : ℚ≥0)) := Finset.sum_le_sum fun i _ ↦
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast (hS_card i ▸ hT i))
    refine hsum_le.trans ?_; rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hs :
      (∑ i : Fin d, s i) ≤ p.totalDegree)
  have hbound_q := hsz.trans hsup_le
  have hprod_pos : (0 : ℚ≥0) < ∏ i : Fin d, ((S i).card : ℚ≥0) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hS_pos i)
  have hcard_eq : ((Fintype.piFinset T).filter fun x ↦
        MvPolynomial.eval (fun i ↦ (x i : R)) p = 0).card =
      ((Fintype.piFinset S).filter fun y ↦ MvPolynomial.eval y p = 0).card := by
    refine Finset.card_bij (fun x _ i ↦ (x i : R)) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
      exact ⟨fun i ↦ Finset.mem_image_of_mem _ (hx.1 i), hx.2⟩
    · intro _ _ _ _ h; ext i; exact Int.cast_injective (congrFun h i)
    · intro y hy; rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
      choose x hxT hxy using fun i : Fin d ↦ Finset.mem_image.mp (hy.1 i)
      refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hxT, ?_⟩, funext hxy⟩
      simpa [hxy] using hy.2
  have hpi_card : (Fintype.piFinset T).card = ∏ i : Fin d, (S i).card := by
    rw [Fintype.card_piFinset]; exact Finset.prod_congr rfl fun i _ ↦ (hS_card i).symm
  rw [← hcard_eq] at hbound_q
  have hq : (((Fintype.piFinset T).filter fun x ↦
        MvPolynomial.eval (fun i ↦ (x i : R)) p = 0).card : ℚ≥0) * (L : ℚ≥0) ≤
      (p.totalDegree : ℚ≥0) * (∏ i : Fin d, ((S i).card : ℚ≥0)) := by
    simpa [mul_comm] using (div_le_div_iff₀ hprod_pos (Nat.cast_pos.mpr hL)).mp hbound_q
  have hr : (((Fintype.piFinset T).filter fun x ↦
        MvPolynomial.eval (fun i ↦ (x i : R)) p = 0).card : ℝ) * (L : ℝ) ≤
      (p.totalDegree : ℝ) * (∏ i : Fin d, ((S i).card : ℝ)) := by exact_mod_cast hq
  simpa [hpi_card] using hr

/-- Quantitative Schwartz--Zippel bound for the zero set of a nonzero multivariate integer
polynomial inside an arbitrary integer box `boxWindow M N`. -/
theorem card_filter_boxWindow_mvPolynomial_eq_zero_le
    {d : ℕ} {p : MvPolynomial (Fin d) ℤ} (hp : p ≠ 0) (M N : Fin d → ℤ) {L : ℕ}
    (hL : ∀ j : Fin d, L ≤ (N j - M j).toNat) :
    (((boxWindow M N).filter fun n ↦ MvPolynomial.eval n p = 0).card : ℝ) * (L : ℝ) ≤
      (p.totalDegree : ℝ) * ((boxWindow M N).card : ℝ) := by
  have hcard : ∀ j : Fin d, L ≤ (Finset.Icc (M j + 1) (N j)).card := fun j ↦ by
    rw [Int.card_Icc]; exact (hL j).trans_eq (by congr 1; omega)
  simpa [boxWindow_def] using schwartz_zippel_piFinset_totalDegree_cast hp
    (fun j ↦ Finset.Icc (M j + 1) (N j)) hcard

/-- Ratio form of the Schwartz--Zippel bound on an integer box `boxWindow M N` whose side lengths
are at least `L ≥ 1`. -/
theorem card_filter_boxWindow_div_mvPolynomial_eq_zero_le
    {d : ℕ} {p : MvPolynomial (Fin d) ℤ} (hp : p ≠ 0)
    {M N : Fin d → ℤ} (hMN : ∀ j : Fin d, M j < N j) {L : ℕ} (hLpos : 0 < L)
    (hL : ∀ j : Fin d, L ≤ (N j - M j).toNat) :
    (((boxWindow M N).filter fun n ↦ MvPolynomial.eval n p = 0).card : ℝ) /
      ((boxWindow M N).card : ℝ) ≤ (p.totalDegree : ℝ) / (L : ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (card_boxWindow_pos hMN)) (Nat.cast_pos.mpr hLpos)]
  exact card_filter_boxWindow_mvPolynomial_eq_zero_le hp M N hL

/-- Quantitative shifted cube-density bound for the integer zero locus of a nonzero polynomial over
any characteristic-zero integral domain. -/
theorem cubeDensity_mvPolynomial_eval_cast_eq_zero_le {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {d : ℕ} {p : MvPolynomial (Fin d) R} (hp : p ≠ 0) (k : ℕ) (a : Fin d → ℤ) :
    cubeDensity {n : Fin d → ℤ | MvPolynomial.eval (fun i ↦ (n i : R)) p = 0} k a ≤
      (p.totalDegree : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
  classical
  rw [cubeDensity_def]
  let T : Fin d → Finset ℤ := fun i ↦ Finset.Icc (-(k : ℤ) + a i) ((k : ℤ) + a i)
  have hT_card : ∀ i : Fin d, 2 * k + 1 ≤ (T i).card := fun i ↦ by
    dsimp only [T]; rw [Int.card_Icc]; omega
  have hsz := schwartz_zippel_piFinset_totalDegree_cast hp T hT_card
  have hfil : ((cubeWindow d k).filter fun x ↦
        x + a ∈ {n : Fin d → ℤ | MvPolynomial.eval (fun i ↦ (n i : R)) p = 0}).card =
      ((Fintype.piFinset T).filter fun y ↦ MvPolynomial.eval (fun i ↦ (y i : R)) p = 0).card := by
    refine Finset.card_bij (fun x _ ↦ x + a) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro x hx; rw [Finset.mem_filter, mem_cubeWindow_iff, Set.mem_ofPred_eq] at hx
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun i ↦ Finset.mem_Icc.mpr (by have := hx.1 i; dsimp only [Pi.add_apply]; omega), hx.2⟩
    · intro y hy; rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
      refine ⟨y - a, Finset.mem_filter.mpr ⟨mem_cubeWindow_iff.mpr fun i ↦ ?_, ?_⟩,
        sub_add_cancel y a⟩
      · have := Finset.mem_Icc.mp (hy.1 i); dsimp only [Pi.sub_apply]; omega
      · simpa [sub_add_cancel] using hy.2
  have hcube_card : (cubeWindow d k).card = (Fintype.piFinset T).card := by
    rw [card_cubeWindow, Fintype.card_piFinset, Finset.prod_congr rfl (g := fun _ ↦ 2 * k + 1)]
    · simp
    · intro i _; dsimp only [T]; rw [Int.card_Icc]; omega
  rw [div_le_div_iff₀ (card_cubeWindow_pos_real d k) (by positivity), hfil, hcube_card]; exact hsz

/-- Quantitative shifted cube-density bound for the zero locus of a nonzero multivariate integer
polynomial. -/
theorem cubeDensity_mvPolynomial_eq_zero_le {d : ℕ} {p : MvPolynomial (Fin d) ℤ} (hp : p ≠ 0)
    (k : ℕ) (a : Fin d → ℤ) :
    cubeDensity {n : Fin d → ℤ | MvPolynomial.eval n p = 0} k a ≤
      (p.totalDegree : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
  simpa using cubeDensity_mvPolynomial_eval_cast_eq_zero_le hp k a

private lemma tendsto_const_div_two_mul_add_one' (c : ℝ) (hc : 0 ≤ c) :
    Filter.Tendsto (fun n : ℕ ↦ c / ((2 * n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ by positivity) (fun n ↦ div_le_div_of_nonneg_left hc (by positivity)
    (by exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)))
    ((tendsto_const_div_atTop_nhds_zero_nat c).comp (Filter.tendsto_add_atTop_nat 1))

/-- For any characteristic-zero integral domain $R$ and any nonzero $p \in R[X_0, \dots, X_{d-1}]$,
the integer zero locus $\{n \in \mathbb{Z}^d \mid p(n) = 0\}$ has upper Banach density $0$. -/
theorem upperBanachDensityZN_mvPolynomial_eval_cast_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {d : ℕ} {p : MvPolynomial (Fin d) R} (hp : p ≠ 0) :
    upperBanachDensityZN {n : Fin d → ℤ | MvPolynomial.eval (fun i ↦ (n i : R)) p = 0} = 0 := by
  let E : Set (Fin d → ℤ) := {n : Fin d → ℤ | MvPolynomial.eval (fun i ↦ (n i : R)) p = 0}
  refine le_antisymm ((upperBanachDensityZN_le_iff E).mpr fun a ↦ ?_)
    (upperBanachDensityZN_nonneg E)
  have hlim : Filter.Tendsto (fun k ↦ cubeDensity E k (a k)) Filter.atTop (nhds 0) :=
    squeeze_zero (fun k ↦ cubeDensity_nonneg E k (a k))
      (fun k ↦ cubeDensity_mvPolynomial_eval_cast_eq_zero_le hp k (a k))
      (tendsto_const_div_two_mul_add_one' (p.totalDegree : ℝ) (Nat.cast_nonneg _))
  rw [seqUpperDensity_def, hlim.limsup_eq]

/-- For every nonzero $p \in \mathbb{Z}[X_0, \dots, X_{d-1}]$, the zero locus
$\{n \in \mathbb{Z}^d \mid p(n) = 0\}$ has upper Banach density $0$. -/
theorem upperBanachDensityZN_mvPolynomial_eq_zero {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp : p ≠ 0) :
    upperBanachDensityZN {n : Fin d → ℤ | MvPolynomial.eval n p = 0} = 0 := by
  simpa using upperBanachDensityZN_mvPolynomial_eval_cast_eq_zero hp

/-- For every non-constant $p \in \mathbb{Z}[X_0, \dots, X_{d-1}]$, the zero locus
$\{n \in \mathbb{Z}^d \mid p(n) = 0\}$ has upper Banach density $0$. -/
theorem upperBanachDensityZN_mvPolynomial_eq_zero_of_ne_C {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp : ∀ c : ℤ, p ≠ MvPolynomial.C c) :
    upperBanachDensityZN {n : Fin d → ℤ | MvPolynomial.eval n p = 0} = 0 :=
  upperBanachDensityZN_mvPolynomial_eq_zero (by simpa using hp 0)

/-- For every nonzero $p \in \mathbb{Z}[X_0, \dots, X_{d-1}]$, the zero locus
$\{n \in \mathbb{Z}^d \mid p(n) = 0\}$ has uniform density $0$. -/
theorem hasUniformDensity_mvPolynomial_eq_zero {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp : p ≠ 0) :
    HasUniformDensity {n : Fin d → ℤ | MvPolynomial.eval n p = 0} 0 :=
  hasUniformDensity_zero_iff_upperBanachDensityZN_eq_zero.mpr
    (upperBanachDensityZN_mvPolynomial_eq_zero hp)

/-- For every nonzero $p \in \mathbb{Z}[X_0, \dots, X_{d-1}]$, the nonzero locus
$\{n \in \mathbb{Z}^d \mid p(n) \neq 0\}$ has uniform density $1$. -/
theorem hasUniformDensity_mvPolynomial_ne_zero {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp : p ≠ 0) :
    HasUniformDensity {n : Fin d → ℤ | MvPolynomial.eval n p ≠ 0} 1 := by
  change HasUniformDensity ({n : Fin d → ℤ | MvPolynomial.eval n p = 0})ᶜ 1
  rw [hasUniformDensity_one_iff_upperBanachDensityZN_compl_eq_zero, compl_compl]
  exact upperBanachDensityZN_mvPolynomial_eq_zero hp

/-- For every non-constant $p \in \mathbb{Z}[X_0, \dots, X_{d-1}]$, the nonzero locus
$\{n \in \mathbb{Z}^d \mid p(n) \neq 0\}$ has uniform density $1$. -/
theorem hasUniformDensity_mvPolynomial_ne_zero_of_ne_C {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp : ∀ c : ℤ, p ≠ MvPolynomial.C c) :
    HasUniformDensity {n : Fin d → ℤ | MvPolynomial.eval n p ≠ 0} 1 :=
  hasUniformDensity_mvPolynomial_ne_zero (by simpa using hp 0)

end Dynamics

/-! ### Generic linear restrictions preserving polynomial total degree -/

namespace MvPolynomial

/-- Evaluating $x \mapsto p(a x)$ at $0$ recovers the constant term $p(0)$. -/
theorem eval_zero_aeval_C_mul_X {R : Type*} [CommRing R] {σ : Type*}
    (a : σ → R) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X) p).eval 0 =
      MvPolynomial.eval 0 p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma aeval_C_mul_X_monomial {R : Type*} [CommRing R] {σ : Type*}
    (a : σ → R) (s : σ →₀ ℕ) (c : R) :
    MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X) (MvPolynomial.monomial s c) =
      Polynomial.C (c * s.prod fun i e ↦ a i ^ e) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul,
    mul_one]
  have hprod : (s.prod fun i e ↦ (Polynomial.C (a i) * Polynomial.X) ^ e) =
      Polynomial.C (s.prod fun i e ↦ a i ^ e) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
    induction s using Finsupp.induction with
    | zero => simp
    | single_add i e s hi he ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; ring), Finsupp.prod_single_index (by simp),
        Finsupp.prod_add_index' (by simp) (by intros; ring), Finsupp.prod_single_index (by simp),
        Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index (by simp), ih]
      rw [mul_pow, ← map_pow, pow_add]; simp only [map_mul]; ring
  rw [hprod, map_mul]; ring

/-- The univariate restriction $x \mapsto p(a x)$ has degree at most `p.totalDegree`. -/
theorem natDegree_aeval_C_mul_X_le {R : Type*} [CommRing R] {σ : Type*}
    (a : σ → R) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X) p).natDegree ≤
      p.totalDegree := by
  nth_rw 1 [p.as_sum]; rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [aeval_C_mul_X_monomial]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.le_totalDegree hs)

/-- The coefficient of $X^{\deg p}$ in $x \mapsto p(a x)$ equals the evaluation at $a$ of the
top-degree homogeneous component of $p$. -/
theorem coeff_totalDegree_aeval_C_mul_X {R : Type*} [CommRing R] {σ : Type*}
    (a : σ → R) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X) p).coeff p.totalDegree =
      MvPolynomial.eval a (MvPolynomial.homogeneousComponent p.totalDegree p) := by
  classical
  have hcoeff :
      (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X) p).coeff p.totalDegree =
        (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X)
          (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s))).coeff p.totalDegree := by
    nth_rw 1 [p.as_sum]
  rw [hcoeff, map_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum]
  simp_rw [aeval_C_mul_X_monomial, Polynomial.coeff_C_mul_X_pow]
  have hdeg_eq : ∀ s : σ →₀ ℕ, (p.totalDegree = s.sum fun _ e ↦ e) ↔ s.degree = p.totalDegree :=
    fun s ↦ by rw [eq_comm]; rfl
  simp_rw [hdeg_eq]
  rw [← Finset.sum_filter (p := fun s : σ →₀ ℕ ↦ s.degree = p.totalDegree)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_filter] at hs; rw [MvPolynomial.eval_monomial]

/-- For every nonzero multivariate polynomial $p$, its homogeneous component of degree
`p.totalDegree` is nonzero. -/
private theorem homogeneousComponent_totalDegree_ne_zero {R : Type*} [CommSemiring R] {σ : Type*}
    {p : MvPolynomial σ R} (hp : p ≠ 0) :
    MvPolynomial.homogeneousComponent p.totalDegree p ≠ 0 := by
  have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨s, hs, hmax⟩ := p.support.exists_mem_eq_sup hsup fun m : σ →₀ ℕ ↦ m.sum fun _ e ↦ e
  have hdeg : s.degree = p.totalDegree := by
    change (s.sum fun _ e ↦ e) = p.support.sup fun m : σ →₀ ℕ ↦ m.sum fun _ e ↦ e
    exact hmax.symm
  intro hzero
  have hcoeff := congrArg (fun q : MvPolynomial σ R ↦ q.coeff s) hzero
  rw [MvPolynomial.coeff_homogeneousComponent, hdeg, AddMonoidAlgebra.coeff_zero] at hcoeff
  simp only [↓reduceIte] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hs) hcoeff

end MvPolynomial

namespace Dynamics

/-- For every $p \in \mathbb{Z}[X_0, \dots, X_{d-1}]$, the set of vectors $a \in \mathbb{Z}^d$ for
which the linear restriction $x \mapsto p(a x)$ preserves total degree has uniform density $1$. -/
theorem hasUniformDensity_natDegree_linearRestriction {d : ℕ} (p : MvPolynomial (Fin d) ℤ) :
    HasUniformDensity
      {a : Fin d → ℤ |
        (MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X) p).natDegree =
          p.totalDegree} 1 := by
  by_cases hp : p = 0
  · subst hp; simpa using hasUniformDensity_univ (G := Fin d → ℤ)
  have hu : MvPolynomial.homogeneousComponent p.totalDegree p ≠ 0 :=
    MvPolynomial.homogeneousComponent_totalDegree_ne_zero hp
  refine (hasUniformDensity_mvPolynomial_ne_zero hu).eq_one_of_subset fun a ha ↦ ?_
  rw [Set.mem_ofPred_eq] at ha ⊢
  refine le_antisymm (MvPolynomial.natDegree_aeval_C_mul_X_le a p)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rwa [MvPolynomial.coeff_totalDegree_aeval_C_mul_X]

/-- Degree preservation along generic integer lines (existence form): for every non-constant
$p \in \mathbb{Z}[X_0, \dots, X_{d-1}]$, there exists $E \subseteq \mathbb{Z}^d$ of uniform
density $1$ on which $x \mapsto p(a_0 x, \dots, a_{d-1} x)$ has degree equal to `p.totalDegree`.
-/
theorem exists_hasUniformDensity_one_natDegree_linearRestriction {d : ℕ}
    (p : MvPolynomial (Fin d) ℤ) (_hp : ∀ c : ℤ, p ≠ MvPolynomial.C c) :
    ∃ E : Set (Fin d → ℤ), HasUniformDensity E 1 ∧ ∀ a ∈ E,
      (MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X) p).natDegree =
        p.totalDegree :=
  ⟨_, hasUniformDensity_natDegree_linearRestriction p, fun _ ha ↦ ha⟩

private lemma pos_of_zero_lt_totalDegree {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp : 0 < p.totalDegree) : 0 < d := by
  by_contra hd; have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd; subst hd0
  rw [p.eq_C_of_isEmpty, MvPolynomial.totalDegree_C] at hp; exact lt_irrefl 0 hp

/-- For any non-constant polynomial $p \in \mathbb{Z}[X_0, \dots, X_{d-1}]$ ($0 < \deg p$),
there exists a nonzero $a \in \mathbb{Z}^d$ such that $x \mapsto p(a x)$ has degree `p.totalDegree`.
-/
theorem exists_intVec_natDegree_linearRestriction_of_pos {d : ℕ}
    {p : MvPolynomial (Fin d) ℤ} (hp : 0 < p.totalDegree) :
    ∃ a : Fin d → ℤ, a ≠ 0 ∧
      (MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X) p).natDegree =
        p.totalDegree := by
  have hd : 0 < d := pos_of_zero_lt_totalDegree hp
  let E : Set (Fin d → ℤ) :=
    {a : Fin d → ℤ |
      (MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X) p).natDegree =
        p.totalDegree}
  have hdiff : HasUniformDensity (E \ {(0 : Fin d → ℤ)}) 1 :=
    (hasUniformDensity_natDegree_linearRestriction p).sdiff_of_eq_zero
      (hasUniformDensity_zero_iff_upperBanachDensityZN_eq_zero.mpr
        (upperBanachDensityZN_singleton_zero hd))
  have hpos : 0 < upperBanachDensityZN (E \ {(0 : Fin d → ℤ)}) := by
    rw [hdiff.upperBanachDensityZN_eq]; exact zero_lt_one
  obtain ⟨a, haE, ha0⟩ := nonempty_of_upperBanachDensityZN_pos hpos
  exact ⟨a, by simpa using ha0, haE⟩

/-- For any finite family $p_0, \dots, p_{\ell-1} \in \mathbb{Z}[X_0, \dots, X_{d-1}]$, the set of
directions $a \in \mathbb{Z}^d$ preserving the total degrees of all $p_j$ and all pairwise
differences $p_j - p_i$ simultaneously has uniform density $1$. -/
theorem hasUniformDensity_natDegree_linearRestriction_forall {d ℓ : ℕ}
    (p : Fin ℓ → MvPolynomial (Fin d) ℤ) :
    HasUniformDensity
      {a : Fin d → ℤ |
        (∀ j : Fin ℓ,
          (MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X)
              (p j)).natDegree =
            (p j).totalDegree) ∧
        (∀ i j : Fin ℓ,
          (MvPolynomial.aeval (fun k : Fin d ↦ Polynomial.C (a k) * Polynomial.X)
              (p j - p i)).natDegree =
            (p j - p i).totalDegree)} 1 := by
  let E₁ : Fin ℓ → Set (Fin d → ℤ) := fun j ↦
    {a | (MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X)
        (p j)).natDegree = (p j).totalDegree}
  let E₂ : Fin ℓ × Fin ℓ → Set (Fin d → ℤ) := fun ij ↦
    {a | (MvPolynomial.aeval (fun k : Fin d ↦ Polynomial.C (a k) * Polynomial.X)
        (p ij.2 - p ij.1)).natDegree = (p ij.2 - p ij.1).totalDegree}
  have h1 := HasUniformDensity.biInter_eq_one Finset.univ E₁ fun j _ ↦
    hasUniformDensity_natDegree_linearRestriction (p j)
  have h2 := HasUniformDensity.biInter_eq_one Finset.univ E₂ fun ij _ ↦
    hasUniformDensity_natDegree_linearRestriction (p ij.2 - p ij.1)
  refine (h1.inter_of_eq_one_left h2).eq_one_of_subset fun a ha ↦ ?_
  simpa [Set.mem_inter_iff, Set.mem_iInter, E₁, E₂] using ha

/-- When $d \ge 1$, there exists a nonzero direction $a \in \mathbb{Z}^d$ simultaneously
preserving the total degrees of all $p_j$ and all pairwise differences $p_j - p_i$. -/
theorem exists_intVec_natDegree_linearRestriction_forall {d ℓ : ℕ} (hd : 0 < d)
    (p : Fin ℓ → MvPolynomial (Fin d) ℤ) :
    ∃ a : Fin d → ℤ, a ≠ 0 ∧
      (∀ j : Fin ℓ,
        (MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X)
            (p j)).natDegree =
          (p j).totalDegree) ∧
      (∀ i j : Fin ℓ,
        (MvPolynomial.aeval (fun k : Fin d ↦ Polynomial.C (a k) * Polynomial.X)
            (p j - p i)).natDegree =
          (p j - p i).totalDegree) := by
  let E :=
    {a : Fin d → ℤ |
      (∀ j : Fin ℓ,
        (MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X)
            (p j)).natDegree =
          (p j).totalDegree) ∧
      (∀ i j : Fin ℓ,
        (MvPolynomial.aeval (fun k : Fin d ↦ Polynomial.C (a k) * Polynomial.X)
            (p j - p i)).natDegree =
          (p j - p i).totalDegree)}
  have hdiff : HasUniformDensity (E \ {(0 : Fin d → ℤ)}) 1 :=
    (hasUniformDensity_natDegree_linearRestriction_forall p).sdiff_of_eq_zero
      (hasUniformDensity_zero_iff_upperBanachDensityZN_eq_zero.mpr
        (upperBanachDensityZN_singleton_zero hd))
  have hpos : 0 < upperBanachDensityZN (E \ {(0 : Fin d → ℤ)}) := by
    rw [hdiff.upperBanachDensityZN_eq]; exact zero_lt_one
  obtain ⟨a, haE, ha0⟩ := nonempty_of_upperBanachDensityZN_pos hpos
  exact ⟨a, by simpa using ha0, haE.1, haE.2⟩

end Dynamics

/-! ### Base-B Kronecker substitution and linear independence preservation -/

namespace MvPolynomial

private lemma base_eval_injOn (B : ℕ) :
    ∀ d : ℕ, Set.InjOn (fun m : Fin d → ℕ ↦ ∑ i : Fin d, m i * B ^ (i : ℕ))
      {m : Fin d → ℕ | ∀ i : Fin d, m i < B}
  | 0, m₁, _, m₂, _, _ => Subsingleton.elim m₁ m₂
  | d + 1, m₁, hm₁, m₂, hm₂, heq => by
    dsimp only at heq
    have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (hm₁ 0)
    have hsplit (m : Fin (d + 1) → ℕ) :
        ∑ i : Fin (d + 1), m i * B ^ (i : ℕ) =
          m 0 + B * ∑ i : Fin d, m i.succ * B ^ (i : ℕ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit m₁, hsplit m₂] at heq
    have hmod := congrArg (· % B) heq
    rw [add_comm (m₁ 0), add_comm (m₂ 0), Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (hm₁ 0), Nat.mod_eq_of_lt (hm₂ 0)] at hmod
    have hmul : B * ∑ i : Fin d, m₁ i.succ * B ^ (i : ℕ) =
        B * ∑ i : Fin d, m₂ i.succ * B ^ (i : ℕ) := by omega
    have htail := Nat.eq_of_mul_eq_mul_left hB hmul
    have hih := base_eval_injOn B d (fun i ↦ hm₁ i.succ) (fun i ↦ hm₂ i.succ) htail
    ext i
    refine Fin.cases hmod (fun j ↦ congrFun hih j) i

/-- The base-$B$ Kronecker substitution algebra homomorphism
$\varphi_B : R[X_0, \dots, X_{d-1}] \to_R R[t]$ sending $X_i \mapsto t^{B^i}$. -/
noncomputable def kroneckerAlgHom (R : Type*) [CommSemiring R] (d B : ℕ) :
    MvPolynomial (Fin d) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval fun i : Fin d ↦ Polynomial.X ^ (B ^ (i : ℕ))

/-- Definitional formula for `MvPolynomial.kroneckerAlgHom`. -/
theorem kroneckerAlgHom_def (R : Type*) [CommSemiring R] (d B : ℕ) :
    kroneckerAlgHom R d B =
      MvPolynomial.aeval fun i : Fin d ↦ Polynomial.X ^ (B ^ (i : ℕ)) :=
  rfl

/-- Image of a constant polynomial under `MvPolynomial.kroneckerAlgHom`. -/
@[grind =]
theorem kroneckerAlgHom_C {R : Type*} [CommSemiring R] (d B : ℕ) (c : R) :
    kroneckerAlgHom R d B (MvPolynomial.C c) = Polynomial.C c := by
  simp [kroneckerAlgHom_def]

/-- Image of the coordinate indeterminate $X_i$ under `MvPolynomial.kroneckerAlgHom`. -/
@[simp, grind =]
theorem kroneckerAlgHom_X {R : Type*} [CommSemiring R] (d B : ℕ) (i : Fin d) :
    kroneckerAlgHom R d B (MvPolynomial.X i) = Polynomial.X ^ (B ^ (i : ℕ)) := by
  simp [kroneckerAlgHom_def]

/-- Image of a monomial under `MvPolynomial.kroneckerAlgHom`. -/
theorem kroneckerAlgHom_monomial {R : Type*} [CommSemiring R] (d B : ℕ)
    (m : Fin d →₀ ℕ) (c : R) :
    kroneckerAlgHom R d B (MvPolynomial.monomial m c) =
      Polynomial.C c * Polynomial.X ^ (∑ i : Fin d, m i * B ^ (i : ℕ)) := by
  rw [kroneckerAlgHom_def, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
    Polynomial.smul_eq_C_mul, mul_one, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Evaluating the Kronecker image $\varphi_B(p)$ at $t$ equals evaluating $p$ at
$i \mapsto t^{B^i}$. -/
theorem kroneckerAlgHom_eval {R : Type*} [CommSemiring R] (d B : ℕ)
    (p : MvPolynomial (Fin d) R) (t : R) :
    (kroneckerAlgHom R d B p).eval t = MvPolynomial.eval (fun i : Fin d ↦ t ^ (B ^ (i : ℕ))) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, MvPolynomial.eval_mul, hp]; simp

/-- When $1 \le B$, evaluating $\varphi_B(p)$ at $0$ recovers $p(0)$. -/
theorem kroneckerAlgHom_eval_zero {R : Type*} [CommSemiring R] (d : ℕ) {B : ℕ} (hB : 1 ≤ B)
    (p : MvPolynomial (Fin d) R) :
    (kroneckerAlgHom R d B p).eval 0 = MvPolynomial.eval 0 p := by
  rw [kroneckerAlgHom_eval]
  have hzero : (fun i : Fin d ↦ (0 : R) ^ (B ^ (i : ℕ))) = 0 := by
    ext i; exact zero_pow (by have := Nat.one_le_pow i.1 B hB; omega)
  rw [hzero]

/-- Base-change compatibility of `MvPolynomial.kroneckerAlgHom` along `Int.castRingHom`. -/
theorem kroneckerAlgHom_map_intCast {R : Type*} [CommRing R] (d B : ℕ)
    (p : MvPolynomial (Fin d) ℤ) :
    Polynomial.map (Int.castRingHom R) (kroneckerAlgHom ℤ d B p) =
      kroneckerAlgHom R d B (MvPolynomial.map (Int.castRingHom R) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [Polynomial.map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, map_mul, map_mul, hp]; simp

/-- Injectivity of `MvPolynomial.kroneckerAlgHom R d B` on polynomials of total degree strictly
smaller than $B$. -/
theorem kroneckerAlgHom_eq_zero_of_totalDegree_lt {R : Type*} [CommSemiring R]
    {d B : ℕ} {p : MvPolynomial (Fin d) R} (hdeg : p.totalDegree < B)
    (h : kroneckerAlgHom R d B p = 0) : p = 0 := by
  classical
  ext m; rw [AddMonoidAlgebra.coeff_zero]
  by_cases hm : m ∈ p.support
  · exfalso
    have hlt : ∀ s ∈ p.support, ∀ i : Fin d, s i < B := fun s hs i ↦ by
      have h1 : s i ≤ ∑ j : Fin d, s j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h2 : (∑ j : Fin d, s j) ≤ p.totalDegree := by
        simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hs
      omega
    let k : ℕ := ∑ i : Fin d, m i * B ^ (i : ℕ)
    have hcoeff : (kroneckerAlgHom R d B p).coeff k = p.coeff m := by
      have hp_sum : kroneckerAlgHom R d B p =
          ∑ s ∈ p.support, kroneckerAlgHom R d B (MvPolynomial.monomial s (p.coeff s)) := by
        nth_rw 1 [p.as_sum]; exact map_sum _ _ _
      rw [hp_sum, Polynomial.finsetSum_coeff]
      simp_rw [kroneckerAlgHom_monomial, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single m]
      · simp [k]
      · intro s hs hne
        have heq_ne : (∑ i : Fin d, s i * B ^ (i : ℕ)) ≠ k := fun heq ↦ by
          apply hne; ext i; exact congrFun (base_eval_injOn B d (hlt s hs) (hlt m hm) heq) i
        exact ite_eq_right_iff.mpr fun hcon ↦ absurd hcon.symm heq_ne
      · intro hnot; exact absurd hm hnot
    rw [h, Polynomial.coeff_zero] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm
  · exact MvPolynomial.notMem_support_iff.mp hm

/-- Base-$B$ Kronecker substitution preserves $\mathbb{Q}$-linear independence whenever
`∀ j, (Q j).totalDegree < B`. -/
theorem linearIndependent_kroneckerAlgHom {d ℓ B : ℕ}
    {Q : Fin ℓ → MvPolynomial (Fin d) ℤ} (hdeg : ∀ j : Fin ℓ, (Q j).totalDegree < B)
    (hQ : LinearIndependent ℚ fun j : Fin ℓ ↦ MvPolynomial.map (Int.castRingHom ℚ) (Q j)) :
    LinearIndependent ℚ
      fun j : Fin ℓ ↦ Polynomial.map (Int.castRingHom ℚ) (kroneckerAlgHom ℤ d B (Q j)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact linearIndependent_empty_type
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hdeg ⟨0, hℓ⟩)
  rw [Fintype.linearIndependent_iff] at hQ ⊢
  intro c hc
  have hterm (j : Fin ℓ) :
      kroneckerAlgHom ℚ d B (c j • MvPolynomial.map (Int.castRingHom ℚ) (Q j)) =
        c j • Polynomial.map (Int.castRingHom ℚ) (kroneckerAlgHom ℤ d B (Q j)) := by
    rw [map_smul, kroneckerAlgHom_map_intCast]
  have hsum : kroneckerAlgHom ℚ d B
      (∑ j : Fin ℓ, c j • MvPolynomial.map (Int.castRingHom ℚ) (Q j)) = 0 := by
    rw [map_sum, Finset.sum_congr rfl fun j _ ↦ hterm j]; exact hc
  have hdeg_le : ∀ j ∈ (Finset.univ : Finset (Fin ℓ)),
      (c j • MvPolynomial.map (Int.castRingHom ℚ) (Q j)).totalDegree ≤ B - 1 := fun j _ ↦ by
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (Finset.sup_le fun m hm ↦ MvPolynomial.le_totalDegree
      (MvPolynomial.support_map_subset (Int.castRingHom ℚ) (Q j) hm)).trans ?_
    exact Nat.le_sub_one_of_lt (hdeg j)
  have hdeg_sum :
      (∑ j : Fin ℓ, c j • MvPolynomial.map (Int.castRingHom ℚ) (Q j)).totalDegree < B :=
    (MvPolynomial.totalDegree_finsetSum_le hdeg_le).trans_lt (Nat.sub_lt hB Nat.zero_lt_one)
  exact hQ c (kroneckerAlgHom_eq_zero_of_totalDegree_lt hdeg_sum hsum)

end MvPolynomial

/-! ### Multidimensional Weyl criterion and simultaneous Diophantine approximation -/

namespace Real

/-- Normalized Haar probability measure on the finite-dimensional torus `UnitAddTorus ι`. -/
noncomputable abbrev unitAddTorusHaar (ι : Type*) [Fintype ι] :
    MeasureTheory.Measure (UnitAddTorus ι) :=
  MeasureTheory.Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle

/-- Normalized Haar measure of the full torus `UnitAddTorus ι` is `1`. -/
theorem unitAddTorusHaar_univ (ι : Type*) [Fintype ι] :
    unitAddTorusHaar ι Set.univ = 1 :=
  MeasureTheory.measure_univ

/-- A sequence of $\iota$-tuples $s : \mathbb{N} \to \iota \to \mathbb{R}$ is
**equidistributed modulo $1$** on the torus $(\mathbb{R}/\mathbb{Z})^\iota$ if Cesàro averages
of every continuous observable $f \in C(\mathbb{T}^\iota, \mathbb{C})$ along
$n \mapsto (s_n(i) \bmod 1)_{i \in \iota}$ converge to its Haar integral. -/
def IsEquidistributedModOneTuple {ι : Type*} [Fintype ι] (s : ℕ → ι → ℝ) : Prop :=
  ∀ f : C(UnitAddTorus ι, ℂ),
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f fun i ↦ (s n i : UnitAddCircle))
      Filter.atTop (nhds (∫ t : UnitAddTorus ι, f t ∂unitAddTorusHaar ι))

/-- Definitional characterization of `Real.IsEquidistributedModOneTuple`. -/
@[simp, grind =]
theorem isEquidistributedModOneTuple_def {ι : Type*} [Fintype ι] (s : ℕ → ι → ℝ) :
    IsEquidistributedModOneTuple s ↔ ∀ f : C(UnitAddTorus ι, ℂ),
      Filter.Tendsto
        (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f fun i ↦ (s n i : UnitAddCircle))
        Filter.atTop (nhds (∫ t : UnitAddTorus ι, f t ∂unitAddTorusHaar ι)) :=
  Iff.rfl

private lemma fourier_unitAddCircle_coe (k : ℤ) (x : ℝ) :
    fourier k (x : UnitAddCircle) = CircleMethod.stdExp ((k : ℝ) * x) := by
  rw [fourier_coe_apply, CircleMethod.stdExp_def]
  congr 1; push_cast; simp only [div_one]; ring

private lemma mFourier_coe_eq_stdExp {ι : Type*} [Fintype ι] (h : ι → ℤ) (v : ι → ℝ) :
    UnitAddTorus.mFourier h (fun i ↦ (v i : UnitAddCircle)) =
      CircleMethod.stdExp (∑ i : ι, (h i : ℝ) * v i) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_unitAddCircle_coe]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp [CircleMethod.stdExp_zero]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, CircleMethod.stdExp_add, ih]

private lemma integral_fourier_unitAddCircle_eq_zero' {k : ℤ} (hk : k ≠ 0) :
    ∫ t : UnitAddCircle, fourier k t ∂AddCircle.haarAddCircle = 0 := by
  simpa [fourierCoeff, fourier_zero, neg_eq_zero, hk] using
    congr_fun (fourierCoeff_fourier (T := (1 : ℝ)) 0) (-k)

private lemma integral_mFourier_unitAddTorusHaar {ι : Type*} [Fintype ι] (h : ι → ℤ) :
    ∫ t : UnitAddTorus ι, UnitAddTorus.mFourier h t ∂unitAddTorusHaar ι =
      if h = 0 then 1 else 0 := by
  split_ifs with hh
  · subst hh; simp only [UnitAddTorus.mFourier_zero, ContinuousMap.coe_one]
    have hprob : MeasureTheory.IsProbabilityMeasure (unitAddTorusHaar ι) := inferInstance; simp
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hh
    have hprod := MeasureTheory.integral_fintype_prod_eq_prod (ι := ι)
      (E := fun _ ↦ UnitAddCircle) (μ := fun _ ↦ AddCircle.haarAddCircle)
      (fun i u ↦ fourier (h i) u)
    change ∫ t : ι → UnitAddCircle, (∏ i : ι, fourier (h i) (t i))
        ∂(MeasureTheory.Measure.pi fun _ ↦ AddCircle.haarAddCircle) = 0
    rw [hprod]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (integral_fourier_unitAddCircle_eq_zero' hi₀)

private lemma norm_cesaro_avg_sub_integral_le {ι : Type*} [Fintype ι] (s : ℕ → ι → ℝ)
    (g : C(UnitAddTorus ι, ℂ)) (N : ℕ) (hN : 1 ≤ N) :
    ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g fun i ↦ (s n i : UnitAddCircle)) -
        ∫ t : UnitAddTorus ι, g t ∂unitAddTorusHaar ι‖ ≤ ‖g‖ + ‖g‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hle : ‖∑ n ∈ Finset.Icc 1 N, g fun i ↦ (s n i : UnitAddCircle)‖ ≤ (N : ℝ) * ‖g‖ := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun n _ ↦ ContinuousMap.norm_coe_le_norm g _).trans_eq ?_)
      simp [Nat.card_Icc]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, g fun i ↦ (s n i : UnitAddCircle)‖
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖g‖) := by gcongr
      _ = ‖g‖ := by field_simp [hNpos.ne']
  · have hprob : MeasureTheory.IsProbabilityMeasure (unitAddTorusHaar ι) := inferInstance
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (MeasureTheory.integrable_const ‖g‖)
        (Filter.Eventually.of_forall fun t ↦ ContinuousMap.norm_coe_le_norm g t)).trans_eq ?_)
    simp

/-- Multidimensional Weyl criterion on `UnitAddTorus`: $s : \mathbb{N} \to \iota \to \mathbb{R}$
is equidistributed modulo $1$ on $\mathbb{T}^\iota$ if and only if for every nonzero frequency
$h : \iota \to \mathbb{Z}$, $\frac{1}{N}\sum_{n=1}^N e(\sum_i h_i s_n(i)) \to 0$. -/
theorem isEquidistributedModOneTuple_iff_tendsto_stdExp {ι : Type*} [Fintype ι]
    (s : ℕ → ι → ℝ) :
    IsEquidistributedModOneTuple s ↔
      ∀ h : ι → ℤ, h ≠ 0 →
        Filter.Tendsto
          (fun N : ℕ ↦
            (N : ℂ)⁻¹ *
              ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (∑ i : ι, (h i : ℝ) * s n i))
          Filter.atTop (nhds 0) := by
  constructor
  · intro hs h hh; have hlim := hs (UnitAddTorus.mFourier h)
    rw [integral_mFourier_unitAddTorusHaar, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hh] at hlim
    simpa only [mFourier_coe_eq_stdExp] using hlim
  · intro hweyl f
    have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))),
        Filter.Tendsto
          (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g fun i ↦ (s n i : UnitAddCircle))
          Filter.atTop (nhds (∫ t : UnitAddTorus ι, g t ∂unitAddTorusHaar ι)) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, rfl⟩ := hx; by_cases hh : h = 0
        · subst hh
          simp only [UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply,
            Finset.sum_const, Nat.card_Icc, Nat.add_one_sub_one, nsmul_eq_mul, mul_one]
          have hprob : MeasureTheory.IsProbabilityMeasure (unitAddTorusHaar ι) := inferInstance
          simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hN0]
        · rw [integral_mFourier_unitAddTorusHaar, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hh]
          simpa only [mFourier_coe_eq_stdExp] using hweyl h hh
      | zero => simp
      | add x y _ _ hx hy =>
        have hintx : MeasureTheory.Integrable x (unitAddTorusHaar ι) :=
          x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hinty : MeasureTheory.Integrable y (unitAddTorusHaar ι) :=
          y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simpa [Finset.sum_add_distrib, mul_add, MeasureTheory.integral_add hintx hinty]
          using hx.add hy
      | smul c x _ hx =>
        simpa [Finset.mul_sum, smul_eq_mul, mul_left_comm, MeasureTheory.integral_const_mul]
          using hx.const_mul c
    rw [Metric.tendsto_atTop]; intro ε hε
    have hmem : f ∈ closure (Submodule.span ℂ
        (Set.range (UnitAddTorus.mFourier (d := ι))) : Set C(UnitAddTorus ι, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]; trivial
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hspan g hg) (ε / 3) (by positivity)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNg := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [dist_eq_norm] at hfg hNg ⊢
    have hsplit :
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f fun i ↦ (s n i : UnitAddCircle)) -
          ∫ t : UnitAddTorus ι, f t ∂unitAddTorusHaar ι =
        (((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f - g) fun i ↦ (s n i : UnitAddCircle)) -
            ∫ t : UnitAddTorus ι, (f - g) t ∂unitAddTorusHaar ι) +
          (((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g fun i ↦ (s n i : UnitAddCircle)) -
            ∫ t : UnitAddTorus ι, g t ∂unitAddTorusHaar ι) := by
      have hintf : MeasureTheory.Integrable f (unitAddTorusHaar ι) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hintg : MeasureTheory.Integrable g (unitAddTorusHaar ι) :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [ContinuousMap.coe_sub, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub,
        MeasureTheory.integral_sub hintf hintg]
      ring
    rw [hsplit]
    have herr := norm_cesaro_avg_sub_integral_le s (f - g) N hN1
    have hdist : ‖f - g‖ < ε / 3 := by simpa [dist_eq_norm] using hfg
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖f - g‖ + ‖f - g‖) + ‖_‖ := add_le_add_left herr _
      _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
      _ = ε := by ring

/-- Simultaneous polynomial Weyl equidistribution theorem on `UnitAddTorus`: a finite tuple of
real polynomials $n \mapsto (P_i(n))_{i \in \iota}$ is equidistributed modulo $1$ on
$\mathbb{T}^\iota$ if and only if every nontrivial integer linear combination $\sum_i h_i P_i$ has
an irrational coefficient of degree $l \ge 1$. -/
theorem isEquidistributedModOneTuple_polynomial_eval_iff {ι : Type*} [Fintype ι]
    (P : ι → Polynomial ℝ) :
    IsEquidistributedModOneTuple (fun (n : ℕ) (i : ι) ↦ (P i).eval (n : ℝ)) ↔
      ∀ h : ι → ℤ, h ≠ 0 →
        ∃ l : ℕ, 1 ≤ l ∧ Irrational ((∑ i : ι, (h i : ℝ) • P i).coeff l) := by
  rw [isEquidistributedModOneTuple_iff_tendsto_stdExp]
  constructor
  · intro hweyl h hh
    have hpoly : IsEquidistributedModOne (fun n : ℕ ↦ (∑ i : ι, (h i : ℝ) • P i).eval (n : ℝ)) := by
      rw [isEquidistributedModOne_iff_tendsto_stdExp]; intro k hk
      have hk_ne : (fun i ↦ (k : ℤ) * h i) ≠ 0 := fun hz ↦ hh (funext fun i ↦
        (mul_eq_zero.mp (congrFun hz i)).resolve_left (by omega))
      refine (hweyl (fun i ↦ (k : ℤ) * h i) hk_ne).congr fun N ↦ ?_
      congr 2; ext n; congr 1
      simp_rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
        Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Int.cast_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    exact (isEquidistributedModOne_polynomial_eval_iff _).mp hpoly
  · intro hirr h hh
    have h1 := ((isEquidistributedModOne_polynomial_eval_iff _).mpr (hirr h hh)).tendsto_stdExp
      (h := 1) Nat.one_pos
    refine h1.congr fun N ↦ ?_; congr 2; ext n; congr 1
    simp_rw [Nat.cast_one, one_mul, ← Polynomial.coe_evalRingHom, map_sum,
      Polynomial.coe_evalRingHom, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

private lemma periodicRamp_continuous (δ : ℝ) :
    Continuous fun x : ℝ ↦ max (0 : ℝ) (1 - distInt x / δ) := by fun_prop

private lemma periodicRamp_periodic (δ : ℝ) :
    Function.Periodic (fun x : ℝ ↦ max (0 : ℝ) (1 - distInt x / δ)) 1 := by
  intro x; dsimp only; rw [show distInt (x + 1) = distInt x by simpa using distInt_add_intCast x 1]

private noncomputable def torusBump (δ : ℝ) : C(UnitAddCircle, ℝ) where
  toFun := Function.Periodic.lift (periodicRamp_periodic δ)
  continuous_toFun := continuous_coinduced_dom.mpr (periodicRamp_continuous δ)

private lemma torusBump_coe (δ x : ℝ) :
    torusBump δ (x : UnitAddCircle) = max (0 : ℝ) (1 - distInt x / δ) :=
  Function.Periodic.lift_coe (periodicRamp_periodic δ) x

private lemma torusBump_nonneg (δ : ℝ) (u : UnitAddCircle) : 0 ≤ torusBump δ u := by
  induction u using QuotientAddGroup.induction_on with
  | H x => rw [torusBump_coe]; exact le_max_left _ _

private lemma torusBump_le_one {δ : ℝ} (hδ : 0 < δ) (u : UnitAddCircle) : torusBump δ u ≤ 1 := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    rw [torusBump_coe]; refine max_le zero_le_one ?_
    have := div_nonneg (distInt_nonneg x) hδ.le; linarith

private lemma integral_torusBump_pos {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    0 < ∫ u : UnitAddCircle, torusBump δ u ∂AddCircle.haarAddCircle := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage (f := fun u : UnitAddCircle ↦ torusBump δ u) 0]
  simp only [torusBump_coe, zero_add]
  have hint : IntervalIntegrable (fun x : ℝ ↦ max (0 : ℝ) (1 - distInt x / δ))
      MeasureTheory.volume 0 1 := (periodicRamp_continuous δ).intervalIntegrable 0 1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := δ / 2) (c := (1 : ℝ))
    (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc_of_le (by linarith) (by linarith))))
    (hint.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le (by linarith) (by linarith)) Set.right_mem_uIcc))
  have h1 : δ / 4 ≤ ∫ x in (0 : ℝ)..(δ / 2), max (0 : ℝ) (1 - distInt x / δ) := by
    rw [show δ / 4 = ∫ _ in (0 : ℝ)..(δ / 2), (1 / 2 : ℝ) by
      simp [intervalIntegral.integral_const]; ring]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc_of_le (by linarith) (by linarith)))) fun x hx ↦ ?_
    have hd : distInt x ≤ δ / 2 := by
      have h0 := distInt_le_abs_sub_int x 0
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hx.1] at h0; exact h0.trans hx.2
    have hdiv : distInt x / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
    exact le_trans (by linarith) (le_max_right _ _)
  have h2 : 0 ≤ ∫ x in (δ / 2)..1, max (0 : ℝ) (1 - distInt x / δ) :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ le_max_left _ _
  linarith

private lemma prod_torusBump_nonneg_le_one {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (u : ι → UnitAddCircle) :
    0 ≤ (∏ i : ι, torusBump δ (u i)) ∧ (∏ i : ι, torusBump δ (u i)) ≤ 1 := by
  refine Finset.prod_induction (fun i ↦ torusBump δ (u i)) (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
    ?_ ⟨zero_le_one, le_rfl⟩ ?_
  · rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    exact ⟨mul_nonneg ha0 hb0, (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (one_mul 1)⟩
  · intro i _; exact ⟨torusBump_nonneg δ _, torusBump_le_one hδ _⟩

/-- Any sequence equidistributed modulo $1$ on `UnitAddTorus ι` hits every box neighborhood of $0$
infinitely often. -/
theorem infinite_distInt_lt_of_isEquidistributedModOneTuple {ι : Type*} [Fintype ι]
    {s : ℕ → ι → ℝ} (hs : IsEquidistributedModOneTuple s) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | 1 ≤ n ∧ ∀ i : ι, distInt (s n i) < ε}.Infinite := by
  let δ : ℝ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  let F : C(UnitAddTorus ι, ℂ) := ⟨fun t ↦ ((∏ i : ι, torusBump δ (t i) : ℝ) : ℂ), by fun_prop⟩
  have hlim := hs F
  have hI : 0 < (∫ t : UnitAddTorus ι, F t ∂unitAddTorusHaar ι).re := by
    have hF_eq : ∫ t : UnitAddTorus ι, F t ∂unitAddTorusHaar ι =
        ((∏ i : ι, ∫ u : UnitAddCircle, torusBump δ u ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
      dsimp only [F, ContinuousMap.coe_mk]; simp_rw [Complex.ofReal_prod]
      have hprod := MeasureTheory.integral_fintype_prod_eq_prod (ι := ι)
        (E := fun _ ↦ UnitAddCircle) (μ := fun _ ↦ AddCircle.haarAddCircle)
        (fun _ u ↦ (torusBump δ u : ℂ))
      change ∫ t : ι → UnitAddCircle, ∏ i : ι, (torusBump δ (t i) : ℂ)
          ∂(MeasureTheory.Measure.pi fun _ ↦ AddCircle.haarAddCircle) = _
      rw [hprod]; simp only [integral_complex_ofReal]
    rw [hF_eq, Complex.ofReal_re]; exact Finset.prod_pos fun _ _ ↦ integral_torusBump_pos hδ hδ1
  have hre : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i : ι, torusBump δ (s n i : UnitAddCircle))
      Filter.atTop (nhds (∫ t : UnitAddTorus ι, F t ∂unitAddTorusHaar ι).re) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp hlim).congr fun N ↦ ?_
    have heq : (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (fun i ↦ (s n i : UnitAddCircle)) =
        (((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i : ι, torusBump δ (s n i : UnitAddCircle) : ℝ) :
          ℂ) := by simp only [F, ContinuousMap.coe_mk]; push_cast; rfl
    change (((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (fun i ↦ (s n i : UnitAddCircle))).re) = _
    rw [heq, Complex.ofReal_re]
  by_contra hfin; rw [Set.not_infinite] at hfin
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n : ℕ, 1 ≤ n → (∀ i : ι, distInt (s n i) < ε) → n ≤ M :=
    ⟨hfin.toFinset.sup id, fun n hn1 hn ↦ Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨hn1, hn⟩)⟩
  have hle_zero : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i : ι, torusBump δ (s n i : UnitAddCircle) ≤
        (M : ℝ) / (N : ℝ) := fun N _ ↦ by
    have hsum_le :
        ∑ n ∈ Finset.Icc 1 N, ∏ i : ι, torusBump δ (s n i : UnitAddCircle) ≤ (M : ℝ) := by
      have hsub : (Finset.Icc 1 N).filter
            (fun n ↦ ∏ i : ι, torusBump δ (s n i : UnitAddCircle) ≠ 0) ⊆ Finset.Icc 1 M :=
        fun n hn ↦ by
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          refine Finset.mem_Icc.mpr ⟨hn.1.1, hM n hn.1.1 fun i ↦ ?_⟩
          have hi_ne : torusBump δ (s n i : UnitAddCircle) ≠ 0 := fun hz ↦
            hn.2 (Finset.prod_eq_zero (Finset.mem_univ i) hz)
          rw [torusBump_coe] at hi_ne; by_contra hge
          have hdiv : 1 ≤ distInt (s n i) / δ := (one_le_div hδ).mpr (by linarith)
          exact hi_ne (max_eq_left (by linarith))
      calc ∑ n ∈ Finset.Icc 1 N, ∏ i : ι, torusBump δ (s n i : UnitAddCircle)
        _ = ∑ n ∈ (Finset.Icc 1 N).filter
              (fun n ↦ ∏ i : ι, torusBump δ (s n i : UnitAddCircle) ≠ 0),
              ∏ i : ι, torusBump δ (s n i : UnitAddCircle) := by
            symm; exact Finset.sum_filter_of_ne fun n _ h ↦ h
        _ ≤ ∑ _n ∈ (Finset.Icc 1 N).filter
              (fun n ↦ ∏ i : ι, torusBump δ (s n i : UnitAddCircle) ≠ 0), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ ↦ (prod_torusBump_nonneg_le_one hδ _).2
        _ ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ zero_le_one)
        _ = (M : ℝ) := by simp [Nat.card_Icc]
    simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hle : (∫ t : UnitAddTorus ι, F t ∂unitAddTorusHaar ι).re ≤ 0 :=
    le_of_tendsto_of_tendsto' hre (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)) fun N ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · exact hle_zero N hN
  linarith

/-- Any sequence equidistributed modulo $1$ on `UnitAddTorus ι` enters every $\varepsilon$-box
around $0$ at least once with $1 \le n$. -/
theorem exists_nat_distInt_lt_of_isEquidistributedModOneTuple {ι : Type*} [Fintype ι]
    {s : ℕ → ι → ℝ} (hs : IsEquidistributedModOneTuple s) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ i : ι, distInt (s n i) < ε :=
  (infinite_distInt_lt_of_isEquidistributedModOneTuple hs hε).nonempty

/-! ### Rational linear independence criteria and multivariate polynomial Weyl approximation -/

private lemma exists_common_den_rat {ι : Type*} [Finite ι] (r : ι → ℚ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ i : ι, ∃ c : ℤ, (M : ℚ) * r i = c := by
  classical
  cases nonempty_fintype ι
  have hs : ∀ s : Finset ι, ∃ M : ℕ, 1 ≤ M ∧ ∀ i ∈ s, ∃ c : ℤ, (M : ℚ) * r i = c := by
    intro s; induction s using Finset.induction with
    | empty => exact ⟨1, le_rfl, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
    | @insert a s _ ih =>
      obtain ⟨M, hM, hMs⟩ := ih
      refine ⟨M * (r a).den, Nat.mul_pos hM (r a).pos, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · refine ⟨(M : ℤ) * (r i).num, ?_⟩; push_cast
        rw [mul_assoc, Rat.den_mul_eq_num]
      · obtain ⟨c, hc⟩ := hMs i his
        refine ⟨c * ((r a).den : ℤ), ?_⟩; push_cast
        calc ((M : ℚ) * ((r a).den : ℚ)) * r i = ((M : ℚ) * r i) * ((r a).den : ℚ) := by ring
          _ = (c : ℚ) * ((r a).den : ℚ) := by rw [hc]
  obtain ⟨M, hM, hMs⟩ := hs Finset.univ
  exact ⟨M, hM, fun i ↦ hMs i (Finset.mem_univ i)⟩

/-- A finite tuple $\alpha : \tau \to \mathbb{R}$ is $\mathbb{Q}$-linearly independent
together with $1$ if and only if every nonzero integer linear combination
$\sum_{s} c_s \alpha_s$ is irrational. -/
theorem linearIndependent_optionElim_one_iff_forall_irrational {τ : Type*} [Finite τ]
    (α : τ → ℝ) :
    LinearIndependent ℚ (fun x : Option τ ↦ Option.elim x (1 : ℝ) α) ↔
      ∀ c : τ → ℤ, c ≠ 0 → Irrational (∑ᶠ s : τ, (c s : ℝ) * α s) := by
  classical
  cases nonempty_fintype τ
  simp_rw [finsum_eq_sum_of_fintype]
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hα c hc hrat
    obtain ⟨q, hq⟩ := hrat
    let g : Option τ → ℚ := fun x ↦ Option.elim x (-q) fun s ↦ (c s : ℚ)
    have hsum : ∑ x : Option τ, g x • Option.elim x (1 : ℝ) α = 0 := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, g, Rat.smul_def, Rat.cast_neg,
        Rat.cast_intCast, mul_one]
      linarith
    apply hc; ext s
    have hs : g (some s) = 0 := hα g hsum (some s)
    dsimp only [g, Option.elim_some] at hs
    exact Int.cast_eq_zero.mp hs
  · intro hirr g hg
    obtain ⟨M, hM, hc⟩ := exists_common_den_rat g
    choose c hc_eq using hc
    have hsum_zero : ((c none : ℤ) : ℝ) + ∑ s : τ, ((c (some s) : ℤ) : ℝ) * α s = 0 := by
      have h0 : (M : ℝ) * ∑ x : Option τ, g x • Option.elim x (1 : ℝ) α = 0 := by rw [hg, mul_zero]
      rw [Fintype.sum_option, mul_add, Finset.mul_sum] at h0
      simp only [Option.elim_none, Option.elim_some, Rat.smul_def, mul_one] at h0
      have hnone : (M : ℝ) * (g none : ℝ) = ((c none : ℤ) : ℝ) := by exact_mod_cast hc_eq none
      have hsome : ∀ s : τ, (M : ℝ) * ((g (some s) : ℝ) * α s) = ((c (some s) : ℤ) : ℝ) * α s :=
        fun s ↦ by rw [← mul_assoc]; congr 1; exact_mod_cast hc_eq (some s)
      rw [hnone] at h0; simp_rw [hsome] at h0; exact h0
    have hc_some_zero : ∀ s : τ, c (some s) = 0 := by
      by_contra hne; push Not at hne
      have hc_ne : (fun s : τ ↦ c (some s)) ≠ 0 := fun hz ↦ by
        obtain ⟨s, hs⟩ := hne; exact hs (congrFun hz s)
      exact (hirr (fun s ↦ c (some s)) hc_ne) ⟨((-c none : ℤ) : ℚ), by push_cast; linarith⟩
    have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg_some : ∀ s : τ, g (some s) = 0 := fun s ↦
      (mul_eq_zero.mp (by rw [hc_eq (some s), hc_some_zero s, Int.cast_zero])).resolve_left hM0
    have hg_none : g none = 0 := by
      have hc0z : c none = 0 := by simpa [hc_some_zero] using hsum_zero
      exact (mul_eq_zero.mp (by rw [hc_eq none, hc0z, Int.cast_zero])).resolve_left hM0
    intro x; cases x with | none => exact hg_none | some s => exact hg_some s

/-- If $\alpha : \tau \to \mathbb{R}$ is $\mathbb{Q}$-linearly independent and
$\alpha_{s_0} \in \mathbb{Q}$, then $\{1\} \cup \{\alpha_s \mid s \neq s_0\}$ is also
$\mathbb{Q}$-linearly independent. -/
theorem linearIndependent_optionElim_one_of_linearIndependent_rat {τ : Type*} [Finite τ]
    {α : τ → ℝ} (hα : LinearIndependent ℚ α) {s₀ : τ} (hs₀ : ¬ Irrational (α s₀)) :
    LinearIndependent ℚ
      (fun x : Option {s : τ // s ≠ s₀} ↦ Option.elim x (1 : ℝ) fun s ↦ α s.1) := by
  classical
  cases nonempty_fintype τ
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) = α s₀ := by
    by_contra hnone; apply hs₀; rintro ⟨q, hq⟩; exact hnone ⟨q, hq⟩
  have hq0 : q ≠ 0 := fun hqz ↦ hα.ne_zero s₀ (by rw [← hq, hqz, Rat.cast_zero])
  rw [Fintype.linearIndependent_iff] at hα ⊢
  intro g hg
  let f : τ → ℚ := fun s ↦ if h : s = s₀ then g none * q⁻¹ else g (some ⟨s, h⟩)
  have hf_sum : ∑ s : τ, f s • α s = 0 := by
    rw [Fintype.sum_option] at hg
    simp only [Option.elim_none, Option.elim_some, Rat.smul_def, mul_one] at hg
    have hsplit : ∑ s : τ, f s • α s =
        f s₀ • α s₀ + ∑ s : {s : τ // s ≠ s₀}, f s.1 • α s.1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun s : τ ↦ f s • α s) (Finset.mem_univ s₀)]
      congr 1
      refine Finset.sum_bij (fun s hs ↦ ⟨s, (Finset.mem_erase.mp hs).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun s _ ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsplit]
    have h1 : f s₀ • α s₀ = (g none : ℝ) := by
      have hf0 : f s₀ = g none * q⁻¹ := by simp [f]
      rw [hf0, Rat.smul_def, Rat.cast_mul, Rat.cast_inv, ← hq]
      have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq0
      field_simp [hqR]
    have h2 : ∑ s : {s : τ // s ≠ s₀}, f s.1 • α s.1 =
        ∑ s : {s : τ // s ≠ s₀}, (g (some s) : ℝ) * α s.1 :=
      Finset.sum_congr rfl fun s _ ↦ by simp [f, s.2, Rat.smul_def]
    rw [h1, h2]; exact hg
  have hf := hα f hf_sum
  intro x; cases x with
  | none =>
    have hs : g none * q⁻¹ = 0 := by simpa [f] using hf s₀
    exact (mul_eq_zero.mp hs).resolve_right (inv_ne_zero hq0)
  | some s => simpa [f, s.2] using hf s.1

/-- Every finite real tuple $\alpha : \mathrm{Fin}\,t \to \mathbb{R}$ lies in the
$\mathbb{Q}$-linear span of $1$ together with a finite $\mathbb{Q}$-linearly independent
family $\gamma : \mathrm{Fin}\,k \to \mathbb{R}$ such that $\{1\} \cup \mathrm{range}(\gamma)$
is $\mathbb{Q}$-linearly independent, with an explicit common integer denominator $M \ge 1$. -/
theorem exists_ratBasis_one_add :
    ∀ {t : ℕ} (α : Fin t → ℝ),
      ∃ (k : ℕ) (γ : Fin k → ℝ) (M : ℕ) (c₀ : Fin t → ℤ) (c : Fin t → Fin k → ℤ),
        LinearIndependent ℚ (fun x : Option (Fin k) ↦ Option.elim x (1 : ℝ) γ) ∧ 1 ≤ M ∧
          ∀ s : Fin t, (M : ℝ) * α s = (c₀ s : ℝ) + ∑ u : Fin k, (c s u : ℝ) * γ u
  | 0, _ => ⟨0, Fin.elim0, 1, Fin.elim0, Fin.elim0, by
      rw [Fintype.linearIndependent_iff]; intro g hg x
      rw [Fintype.sum_option] at hg
      cases x with | none => simpa [Rat.smul_def] using hg | some s => exact s.elim0,
    le_rfl, fun s ↦ s.elim0⟩
  | t + 1, α => by
    obtain ⟨k, γ, M, c₀, c, hγ, hM, hrep⟩ := exists_ratBasis_one_add (Fin.tail α)
    by_cases hmem :
        α 0 ∈ Submodule.span ℚ (Set.range fun x : Option (Fin k) ↦ Option.elim x (1 : ℝ) γ)
    · rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨r, hr⟩ := hmem
      obtain ⟨D, hD, hd⟩ := exists_common_den_rat r
      choose d hd_eq using hd
      let c₀' : Fin (t + 1) → ℤ := Fin.cons (M * d none) (fun i ↦ D * c₀ i)
      let c' : Fin (t + 1) → Fin k → ℤ := Fin.cons (fun u ↦ M * d (some u)) (fun i u ↦ D * c i u)
      refine ⟨k, γ, M * D, c₀', c', hγ, Nat.mul_pos hM hD, fun s ↦ ?_⟩
      refine Fin.cases ?_ (fun i ↦ ?_) s
      · have h0 : (D : ℝ) * α 0 =
            ((d none : ℤ) : ℝ) + ∑ u : Fin k, ((d (some u) : ℤ) : ℝ) * γ u := by
          rw [← hr, Fintype.sum_option, mul_add, Finset.mul_sum]
          simp only [Option.elim_none, Option.elim_some, Rat.smul_def, mul_one]
          have hn : (D : ℝ) * (r none : ℝ) = ((d none : ℤ) : ℝ) := by exact_mod_cast hd_eq none
          have hs : ∀ u : Fin k, (D : ℝ) * ((r (some u) : ℝ) * γ u) =
              ((d (some u) : ℤ) : ℝ) * γ u := fun u ↦ by
            rw [← mul_assoc]; congr 1; exact_mod_cast hd_eq (some u)
          rw [hn]; simp_rw [hs]
        calc ((M * D : ℕ) : ℝ) * α 0 = (M : ℝ) * ((D : ℝ) * α 0) := by push_cast; ring
          _ = (M : ℝ) * (((d none : ℤ) : ℝ) + ∑ u : Fin k, ((d (some u) : ℤ) : ℝ) * γ u) := by
              rw [h0]
          _ = (c₀' 0 : ℝ) + ∑ u : Fin k, (c' 0 u : ℝ) * γ u := by
              simp only [c₀', c', Fin.cons_zero, Int.cast_mul, Int.cast_natCast, mul_add,
                Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun u _ ↦ by ring
      · have hi := hrep i; dsimp only [Fin.tail] at hi
        calc ((M * D : ℕ) : ℝ) * α i.succ = (D : ℝ) * ((M : ℝ) * α i.succ) := by
              push_cast; ring
          _ = (D : ℝ) * ((c₀ i : ℝ) + ∑ u : Fin k, (c i u : ℝ) * γ u) := by rw [hi]
          _ = (c₀' i.succ : ℝ) + ∑ u : Fin k, (c' i.succ u : ℝ) * γ u := by
              simp only [c₀', c', Fin.cons_succ, Int.cast_mul, Int.cast_natCast, mul_add,
                Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun u _ ↦ by ring
    · let γ' : Fin (k + 1) → ℝ := Fin.cons (α 0) γ
      have hγ' :
          LinearIndependent ℚ (fun x : Option (Fin (k + 1)) ↦ Option.elim x (1 : ℝ) γ') := by
        rw [Fintype.linearIndependent_iff] at hγ ⊢
        intro g hg
        have hg0 : g (some 0) = 0 := by
          by_contra hgne; apply hmem
          rw [Submodule.mem_span_range_iff_exists_fun]
          have hsum' := hg
          rw [Fintype.sum_option, Fin.sum_univ_succ] at hsum'
          simp only [Option.elim_none, Option.elim_some, γ', Fin.cons_zero, Fin.cons_succ,
            Rat.smul_def, mul_one] at hsum'
          let r : Option (Fin k) → ℚ := fun x ↦
            Option.elim x (-(g none / g (some 0))) fun u ↦ -(g (some u.succ) / g (some 0))
          refine ⟨r, ?_⟩
          rw [Fintype.sum_option]
          simp only [Option.elim_none, Option.elim_some, r, Rat.smul_def, Rat.cast_neg,
            Rat.cast_div, mul_one]
          have hg0R : (g (some 0) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hgne
          apply mul_left_cancel₀ hg0R
          rw [mul_add, Finset.mul_sum]
          have hterm : ∀ u : Fin k,
              (g (some 0) : ℝ) * (-((g (some u.succ) : ℝ) / (g (some 0) : ℝ)) * γ u) =
                -((g (some u.succ) : ℝ) * γ u) := fun u ↦ by field_simp [hg0R]
          have h0 : (g (some 0) : ℝ) * (-((g none : ℝ) / (g (some 0) : ℝ))) = -(g none : ℝ) := by
            field_simp [hg0R]
          rw [h0]; simp_rw [hterm]; rw [Finset.sum_neg_distrib]; linarith
        have hg_tail : ∑ x : Option (Fin k),
            Option.elim x (g none) (fun u ↦ g (some u.succ)) • Option.elim x (1 : ℝ) γ = 0 := by
          rw [Fintype.sum_option]; rw [Fintype.sum_option, Fin.sum_univ_succ] at hg
          simp only [Option.elim_none, Option.elim_some, γ', Fin.cons_zero, Fin.cons_succ,
            hg0, zero_smul, zero_add] at hg ⊢
          exact hg
        have hzero := hγ _ hg_tail
        intro x; cases x with
        | none => exact hzero none
        | some s => exact Fin.cases hg0 (fun u ↦ hzero (some u)) s
      refine ⟨k + 1, γ', M, Fin.cons 0 c₀,
        Fin.cons (Fin.cons M (fun _ ↦ 0)) (fun i ↦ Fin.cons 0 (c i)), hγ', hM, fun s ↦ ?_⟩
      refine Fin.cases (by simp [γ', Fin.sum_univ_succ]) (fun i ↦ ?_) s
      have hi := hrep i; dsimp only [Fin.tail] at hi; simpa [γ', Fin.sum_univ_succ] using hi

private lemma intCast_eval_intPoly {R : Type*} [CommRing R] (p : Polynomial ℤ) (z : ℤ) :
    ((p.eval z : ℤ) : R) = p.eval₂ (Int.castRingHom R) (z : R) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add, Polynomial.eval₂_add, Int.cast_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.eval₂_monomial, Int.cast_mul, Int.cast_pow,
      Int.coe_castRingHom]

/-- Multidimensional Weyl equidistribution along the Kronecker curve
$n \mapsto (n, n^B, \dots, n^{B^{d-1}})$: if
$Q_0, \dots, Q_{\ell-1} \in \mathbb{Z}[X_0, \dots, X_{d-1}]$
have $\mathbb{Q}$-linearly independent non-constant parts $Q_j - Q_j(0)$ and
$\{1\} \cup \mathrm{range}(\alpha)$ is $\mathbb{Q}$-linearly independent, then
$n \mapsto (Q_j(n, n^B, \dots, n^{B^{d-1}}) \alpha_s)_{j, s}$ is equidistributed modulo $1$
on $\mathbb{T}^{\ell \times \tau}$ for $B = 1 + \max_j \deg Q_j$. -/
theorem isEquidistributedModOneTuple_mvPolynomial_kronecker {d ℓ : ℕ} {τ : Type*} [Fintype τ]
    {Q : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hQ : LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (Q j - MvPolynomial.C (MvPolynomial.eval 0 (Q j))))
    {α : τ → ℝ} (hα : LinearIndependent ℚ fun x : Option τ ↦ Option.elim x (1 : ℝ) α) :
    let B : ℕ := 1 + Finset.univ.sup fun j : Fin ℓ ↦ (Q j).totalDegree
    IsEquidistributedModOneTuple fun (n : ℕ) (p : Fin ℓ × τ) ↦
      (MvPolynomial.eval (fun i : Fin d ↦ (n : ℤ) ^ (B ^ (i : ℕ))) (Q p.1) : ℝ) * α p.2 := by
  classical
  intro B
  let P : Fin ℓ × τ → Polynomial ℝ := fun p ↦
    Polynomial.C (α p.2) *
      Polynomial.map (Int.castRingHom ℝ) (MvPolynomial.kroneckerAlgHom ℤ d B (Q p.1))
  have hseq : (fun (n : ℕ) (p : Fin ℓ × τ) ↦
        (MvPolynomial.eval (fun i : Fin d ↦ (n : ℤ) ^ (B ^ (i : ℕ))) (Q p.1) : ℝ) * α p.2) =
      fun (n : ℕ) (p : Fin ℓ × τ) ↦ (P p).eval (n : ℝ) := by
    ext n p; dsimp only [P]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← MvPolynomial.kroneckerAlgHom_eval d B (Q p.1) (n : ℤ),
      ← Int.cast_natCast (R := ℝ) n, ← intCast_eval_intPoly, mul_comm]
  rw [hseq, isEquidistributedModOneTuple_polynomial_eval_iff]
  intro h hh
  let q : Fin ℓ → MvPolynomial (Fin d) ℤ := fun j ↦
    Q j - MvPolynomial.C (MvPolynomial.eval 0 (Q j))
  have hB_pos : 1 ≤ B := le_self_add
  have hdeg_q : ∀ j : Fin ℓ, (q j).totalDegree < B := fun j ↦ by
    have hq_le : (q j).totalDegree ≤ (Q j).totalDegree :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le le_rfl (by
        rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
    have hsup : (Q j).totalDegree ≤ Finset.univ.sup (fun k : Fin ℓ ↦ (Q k).totalDegree) :=
      Finset.le_sup (f := fun k : Fin ℓ ↦ (Q k).totalDegree) (Finset.mem_univ j)
    dsimp only [B]; omega
  have hkronecker_indep : LinearIndependent ℚ fun j : Fin ℓ ↦
      Polynomial.map (Int.castRingHom ℚ) (MvPolynomial.kroneckerAlgHom ℤ d B (q j)) :=
    MvPolynomial.linearIndependent_kroneckerAlgHom hdeg_q hQ
  have hirr := (linearIndependent_optionElim_one_iff_forall_irrational α).mp hα
  simp_rw [finsum_eq_sum_of_fintype] at hirr
  by_contra hno; push Not at hno
  have hcoeff_zero : ∀ (s : τ) (l : ℕ), 1 ≤ l →
      (∑ j : Fin ℓ, (h (j, s) : ℚ) •
        Polynomial.map (Int.castRingHom ℚ) (MvPolynomial.kroneckerAlgHom ℤ d B (q j))).coeff l =
        0 := by
    intro s₀ l hl; by_contra hnz
    let c : τ → ℤ := fun s ↦
      ∑ j : Fin ℓ, h (j, s) * (MvPolynomial.kroneckerAlgHom ℤ d B (q j)).coeff l
    have hcl_eq : (∑ p : Fin ℓ × τ, (h p : ℝ) • P p).coeff l =
        ∑ s : τ, (c s : ℝ) * α s := by
      rw [Polynomial.finsetSum_coeff]
      simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, P, Polynomial.coeff_C_mul,
        Polynomial.coeff_map, Int.coe_castRingHom]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hterm : ∀ j : Fin ℓ, (h (j, s) : ℝ) * (α s *
          ((MvPolynomial.kroneckerAlgHom ℤ d B (Q j)).coeff l : ℝ)) =
          ((h (j, s) * (MvPolynomial.kroneckerAlgHom ℤ d B (q j)).coeff l : ℤ) : ℝ) * α s :=
        fun j ↦ by
          have hc' : (MvPolynomial.kroneckerAlgHom ℤ d B (Q j)).coeff l =
              (MvPolynomial.kroneckerAlgHom ℤ d B (q j)).coeff l := by
            have : MvPolynomial.kroneckerAlgHom ℤ d B (Q j) =
                MvPolynomial.kroneckerAlgHom ℤ d B (q j) +
                  Polynomial.C (MvPolynomial.eval 0 (Q j)) := by
              simp [q, MvPolynomial.kroneckerAlgHom_def]
            rw [this, Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega),
              add_zero]
          rw [hc']; push_cast; ring
      simp_rw [hterm, ← Finset.sum_mul]; dsimp only [c]; push_cast; rfl
    have hc_ne : c ≠ 0 := by
      intro hcz; apply hnz
      have hc0 : c s₀ = 0 := congrFun hcz s₀
      rw [Polynomial.finsetSum_coeff]
      simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_map,
        Int.coe_castRingHom]
      have hcast : (∑ j : Fin ℓ, (h (j, s₀) : ℚ) *
          ((MvPolynomial.kroneckerAlgHom ℤ d B (q j)).coeff l : ℚ)) = ((c s₀ : ℤ) : ℚ) := by
        dsimp only [c]; push_cast; rfl
      rw [hcast, hc0, Int.cast_zero]
    exact (hno l hl) (hcl_eq ▸ hirr c hc_ne)
  have hcoeff_all : ∀ s : τ,
      ∑ j : Fin ℓ, (h (j, s) : ℚ) •
        Polynomial.map (Int.castRingHom ℚ) (MvPolynomial.kroneckerAlgHom ℤ d B (q j)) = 0 := by
    intro s; ext l; rw [Polynomial.coeff_zero]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_map, ← Int.cast_zero (R := ℚ), ← intCast_eval_intPoly,
        MvPolynomial.kroneckerAlgHom_eval_zero d hB_pos (q j)]
      have h0 : MvPolynomial.eval 0 (q j) = 0 := by simp [q]
      rw [h0, Int.cast_zero, mul_zero]
    · exact hcoeff_zero s l hl
  rw [Fintype.linearIndependent_iff] at hkronecker_indep
  apply hh; ext p
  exact Int.cast_eq_zero.mp (hkronecker_indep _ (hcoeff_all p.2) p.1)

/-- Simultaneous multivariate polynomial Diophantine approximation: if
$Q_0, \dots, Q_{\ell-1} \in \mathbb{Z}[X_0, \dots, X_{d-1}]$ have $\mathbb{Q}$-linearly
independent non-constant parts $Q_j - Q_j(0)$ and $\{1\} \cup \mathrm{range}(\alpha)$ is
$\mathbb{Q}$-linearly independent, then for every $\varepsilon > 0$ there exists
$n \in \mathbb{Z}^d$ with $\|Q_j(n) \alpha_s\| < \varepsilon$ for all $j, s$. -/
theorem exists_mvPolynomial_distInt_lt {d ℓ : ℕ} {τ : Type*} [Finite τ]
    {Q : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hQ : LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (Q j - MvPolynomial.C (MvPolynomial.eval 0 (Q j))))
    {α : τ → ℝ} (hα : LinearIndependent ℚ fun x : Option τ ↦ Option.elim x (1 : ℝ) α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : Fin d → ℤ, ∀ (j : Fin ℓ) (s : τ),
      distInt ((MvPolynomial.eval n (Q j) : ℝ) * α s) < ε := by
  classical
  cases nonempty_fintype τ
  let B : ℕ := 1 + Finset.univ.sup fun j : Fin ℓ ↦ (Q j).totalDegree
  have hweyl := isEquidistributedModOneTuple_mvPolynomial_kronecker hQ hα
  obtain ⟨m, _, hm⟩ := exists_nat_distInt_lt_of_isEquidistributedModOneTuple hweyl hε
  exact ⟨fun i : Fin d ↦ (m : ℤ) ^ (B ^ (i : ℕ)), fun j s ↦ hm (j, s)⟩

/-- Simultaneous multivariate polynomial Diophantine approximation when
$\alpha : \tau \to \mathbb{R}$ is $\mathbb{Q}$-linearly independent and
$\alpha_{s_0} \in \mathbb{Q}$ is rational. -/
theorem exists_mvPolynomial_distInt_lt_of_linearIndependent_with_rat {d ℓ : ℕ} {τ : Type*}
    [Finite τ] {Q : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hQ : LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (Q j - MvPolynomial.C (MvPolynomial.eval 0 (Q j))))
    {α : τ → ℝ} (hα : LinearIndependent ℚ α) {s₀ : τ} (hs₀ : ¬ Irrational (α s₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : Fin d → ℤ, ∀ (j : Fin ℓ) (s : τ), s ≠ s₀ →
      distInt ((MvPolynomial.eval n (Q j) : ℝ) * α s) < ε := by
  have hα' := linearIndependent_optionElim_one_of_linearIndependent_rat hα hs₀
  obtain ⟨n, hn⟩ := exists_mvPolynomial_distInt_lt hQ hα' hε
  exact ⟨n, fun j s hs ↦ hn j ⟨s, hs⟩⟩

private lemma distInt_intCast_mul_le' (m : ℤ) (x : ℝ) :
    distInt ((m : ℝ) * x) ≤ |(m : ℝ)| * distInt x := by
  obtain ⟨k, hk⟩ := exists_int_distInt_eq x
  refine (distInt_le_abs_sub_int ((m : ℝ) * x) (m * k)).trans_eq ?_
  push_cast; rw [← mul_sub, abs_mul, ← hk]

/-- Simultaneous multivariate polynomial Diophantine approximation over an arbitrary real tuple
$\alpha : \mathrm{Fin}\,t \to \mathbb{R}$ once the integer polynomials $Q_j$ are everywhere
divisible by the common rational-span denominator $M \ge 1$ from `exists_ratBasis_one_add`. -/
theorem exists_mvPolynomial_distInt_lt_of_ratSpan_dvd {d ℓ t k M : ℕ}
    {Q : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hQ : LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (Q j - MvPolynomial.C (MvPolynomial.eval 0 (Q j))))
    {α : Fin t → ℝ} {γ : Fin k → ℝ}
    (hγ : LinearIndependent ℚ fun x : Option (Fin k) ↦ Option.elim x (1 : ℝ) γ)
    (hM : 1 ≤ M) (c₀ : Fin t → ℤ) (c : Fin t → Fin k → ℤ)
    (hrep : ∀ s : Fin t, (M : ℝ) * α s = (c₀ s : ℝ) + ∑ u : Fin k, (c s u : ℝ) * γ u)
    (hdvd : ∀ (j : Fin ℓ) (n : Fin d → ℤ), (M : ℤ) ∣ MvPolynomial.eval n (Q j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : Fin d → ℤ, ∀ (j : Fin ℓ) (s : Fin t),
      distInt ((MvPolynomial.eval n (Q j) : ℝ) * α s) < ε := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let γ' : Fin k → ℝ := fun u ↦ γ u / (M : ℝ)
  have hγ' : LinearIndependent ℚ fun x : Option (Fin k) ↦ Option.elim x (1 : ℝ) γ' := by
    rw [Fintype.linearIndependent_iff] at hγ ⊢
    intro g hg
    have hg' : ∑ x : Option (Fin k),
        Option.elim x (g none) (fun u ↦ g (some u) / (M : ℚ)) • Option.elim x (1 : ℝ) γ = 0 := by
      rw [Fintype.sum_option] at hg ⊢
      simp only [Option.elim_none, Option.elim_some, Rat.smul_def, Rat.cast_div, Rat.cast_natCast,
        mul_one] at hg ⊢
      refine hg.symm ▸ congrArg ((g none : ℝ) + ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
      dsimp only [γ']; ring
    have hzero := hγ _ hg'
    intro x; cases x with
    | none => exact hzero none
    | some u =>
      have hu := hzero (some u); dsimp only [Option.elim_some] at hu
      exact (div_eq_zero_iff.mp hu).resolve_right (Nat.cast_ne_zero.mpr (by omega))
  let C : ℝ := 1 + ∑ s : Fin t, ∑ u : Fin k, |(c s u : ℝ)|
  have hC : 0 < C := by positivity
  obtain ⟨n, hn⟩ := exists_mvPolynomial_distInt_lt hQ hγ' (div_pos hε hC)
  refine ⟨n, fun j s ↦ ?_⟩
  obtain ⟨m, hm⟩ := hdvd j n
  have hmul : (MvPolynomial.eval n (Q j) : ℝ) * α s =
      ((m * c₀ s : ℤ) : ℝ) +
        ∑ u : Fin k, (c s u : ℝ) * ((MvPolynomial.eval n (Q j) : ℝ) * γ' u) := by
    rw [hm]; push_cast
    calc ((M : ℝ) * (m : ℝ)) * α s = (m : ℝ) * ((M : ℝ) * α s) := by ring
      _ = (m : ℝ) * ((c₀ s : ℝ) + ∑ u : Fin k, (c s u : ℝ) * γ u) := by rw [hrep s]
      _ = (m : ℝ) * (c₀ s : ℝ) +
          ∑ u : Fin k, (c s u : ℝ) * (((M : ℝ) * (m : ℝ)) * γ' u) := by
          rw [mul_add, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun u _ ↦ by dsimp only [γ']; field_simp [hM0]
  rw [hmul, add_comm ((m * c₀ s : ℤ) : ℝ), distInt_add_intCast]
  have hbound : ∀ S : Finset (Fin k),
      distInt (∑ u ∈ S, (c s u : ℝ) * ((MvPolynomial.eval n (Q j) : ℝ) * γ' u)) ≤
        ∑ u ∈ S, |(c s u : ℝ)| * distInt ((MvPolynomial.eval n (Q j) : ℝ) * γ' u) := by
    intro S; induction S using Finset.cons_induction with
    | empty => simp [distInt_zero]
    | cons u S hu ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (distInt_add_le _ _).trans (add_le_add (distInt_intCast_mul_le' (c s u) _) ih)
  refine (hbound Finset.univ).trans_lt ?_
  have hsum_lt : ∑ u : Fin k, |(c s u : ℝ)| * distInt ((MvPolynomial.eval n (Q j) : ℝ) * γ' u) ≤
      (∑ u : Fin k, |(c s u : ℝ)|) * (ε / C) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hn j u).le (abs_nonneg _)
  have hsum_le_C : ∑ u : Fin k, |(c s u : ℝ)| < C := by
    have hle : ∑ u : Fin k, |(c s u : ℝ)| ≤ ∑ r : Fin t, ∑ u : Fin k, |(c r u : ℝ)| :=
      Finset.single_le_sum (f := fun r : Fin t ↦ ∑ u : Fin k, |(c r u : ℝ)|)
        (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
    dsimp only [C]; linarith
  calc ∑ u : Fin k, |(c s u : ℝ)| * distInt ((MvPolynomial.eval n (Q j) : ℝ) * γ' u)
    _ ≤ (∑ u : Fin k, |(c s u : ℝ)|) * (ε / C) := hsum_lt
    _ < C * (ε / C) := mul_lt_mul_of_pos_right hsum_le_C (div_pos hε hC)
    _ = ε := by field_simp [hC.ne']

/-! ### Benchmark evaluations and sharpness witnesses -/

/-- Benchmark: the integer zero set $\{n \in \mathbb{Z}^2 \mid n_0^2 - n_1 = 0\}$ has upper
Banach density $0$ and its complement has uniform density $1$. -/
theorem upperBanachDensityZN_sq_sub_eq_zero :
    Dynamics.upperBanachDensityZN {n : Fin 2 → ℤ | n 0 ^ 2 - n 1 = 0} = 0 ∧
      Dynamics.HasUniformDensity {n : Fin 2 → ℤ | n 0 ^ 2 - n 1 ≠ 0} 1 := by
  let p : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
  have hp : p ≠ 0 := fun h0 ↦ by
    have hval := congrArg (MvPolynomial.eval ![0, 1]) h0; simp [p] at hval
  have hev : ∀ n : Fin 2 → ℤ, MvPolynomial.eval n p = n 0 ^ 2 - n 1 := fun n ↦ by simp [p]
  simp_rw [← hev]
  exact ⟨Dynamics.upperBanachDensityZN_mvPolynomial_eq_zero hp,
    Dynamics.hasUniformDensity_mvPolynomial_ne_zero hp⟩

/-- Sharpness witness: the zero polynomial $p = 0 \in \mathbb{Z}[X_0, X_1]$ has zero locus
$\mathbb{Z}^2$ of upper Banach density $1 \neq 0$. -/
theorem upperBanachDensityZN_zero_polynomial_eq_one :
    Dynamics.upperBanachDensityZN
      {n : Fin 2 → ℤ | MvPolynomial.eval n (0 : MvPolynomial (Fin 2) ℤ) = 0} = 1 := by
  simp

/-- Sharpness witness for simultaneous Diophantine approximation: the pair
$\alpha = (\sqrt{2}, \frac{1}{2} - \sqrt{2})$ is $\mathbb{Q}$-linearly independent and consists
of irrational numbers, yet $1, \sqrt{2}, \frac{1}{2} - \sqrt{2}$ are $\mathbb{Q}$-linearly
dependent and no $n \in \mathbb{Z}$ satisfies both $\|(2n+1)\sqrt{2}\| < \frac{1}{4}$ and
$\|(2n+1)(\frac{1}{2} - \sqrt{2})\| < \frac{1}{4}$. -/
theorem sharpness_linearIndependent_without_one :
    let α : Fin 2 → ℝ := ![Real.sqrt 2, 1 / 2 - Real.sqrt 2]
    let Q : Fin 1 → MvPolynomial (Fin 1) ℤ := ![2 * MvPolynomial.X 0 + 1]
    LinearIndependent ℚ α ∧ (∀ s : Fin 2, Irrational (α s)) ∧
      ¬ LinearIndependent ℚ (fun x : Option (Fin 2) ↦ Option.elim x (1 : ℝ) α) ∧
      ¬ ∃ n : Fin 1 → ℤ, ∀ (j : Fin 1) (s : Fin 2),
          distInt ((MvPolynomial.eval n (Q j) : ℝ) * α s) < 1 / 4 := by
  intro α Q
  have hsqrt2 : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have hα_indep : LinearIndependent ℚ α := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def] at hc
    have hc_eq : ((c 0 : ℝ) - (c 1 : ℝ)) * Real.sqrt 2 = -((c 1 : ℝ) / 2) := by linarith
    have hc01 : c 0 - c 1 = 0 := by
      by_contra hne
      have hneR : (c 0 : ℝ) - (c 1 : ℝ) ≠ 0 := by
        exact_mod_cast (sub_ne_zero.mpr (fun h ↦ hne (sub_eq_zero.mpr h)))
      exact hsqrt2 ⟨-(c 1 / 2) / (c 0 - c 1), by push_cast; field_simp [hneR]; linarith⟩
    have hc1 : c 1 = 0 := by
      have h0 : -((c 1 : ℝ) / 2) = 0 := by
        have hc01R : (c 0 : ℝ) - (c 1 : ℝ) = 0 := by exact_mod_cast hc01
        rw [← hc_eq, hc01R, zero_mul]
      have h1R : (c 1 : ℝ) = 0 := by linarith
      exact Rat.cast_eq_zero.mp h1R
    have hc0 : c 0 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  have hα_irr : ∀ s : Fin 2, Irrational (α s) := by
    intro s; fin_cases s
    · exact hsqrt2
    · rintro ⟨q, hq⟩
      have hq' : (q : ℝ) = 1 / 2 - Real.sqrt 2 := hq
      exact hsqrt2 ⟨(1 / 2 : ℚ) - q, by push_cast; linarith⟩
  have hnot_one : ¬ LinearIndependent ℚ (fun x : Option (Fin 2) ↦ Option.elim x (1 : ℝ) α) := by
    intro h; rw [Fintype.linearIndependent_iff] at h
    let g : Option (Fin 2) → ℚ := fun x ↦ Option.elim x (1 / 2) fun _ ↦ -1
    have hsum : ∑ x : Option (Fin 2), g x • Option.elim x (1 : ℝ) α = 0 := by
      rw [Fintype.sum_option, Fin.sum_univ_two]; simp [g, α, Rat.smul_def]; ring
    have hg := h g hsum none; norm_num [g] at hg
  have hno_approx : ¬ ∃ n : Fin 1 → ℤ, ∀ (j : Fin 1) (s : Fin 2),
      distInt ((MvPolynomial.eval n (Q j) : ℝ) * α s) < 1 / 4 := by
    rintro ⟨n, hn⟩
    have hadd : distInt ((MvPolynomial.eval n (Q 0) : ℝ) * α 0 +
        (MvPolynomial.eval n (Q 0) : ℝ) * α 1) < 1 / 2 :=
      (distInt_add_le _ _).trans_lt (by linarith [hn 0 0, hn 0 1])
    have hev : MvPolynomial.eval n (Q 0) = 2 * n 0 + 1 := by simp [Q]
    have hsum_eq : (MvPolynomial.eval n (Q 0) : ℝ) * α 0 +
        (MvPolynomial.eval n (Q 0) : ℝ) * α 1 = (n 0 : ℝ) + 1 / 2 := by
      rw [hev]; simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [hsum_eq, add_comm (n 0 : ℝ), distInt_add_intCast] at hadd
    have hhalf : distInt (1 / 2 : ℝ) = 1 / 2 := by
      refine le_antisymm (distInt_le_half _) ?_
      obtain ⟨m, hm⟩ := exists_int_distInt_eq (1 / 2 : ℝ)
      rw [hm]
      rcases le_or_gt m 0 with hm0 | hm1
      · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
        exact (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 - (m : ℝ)).trans (le_abs_self _)
      · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        exact (by linarith : (1 / 2 : ℝ) ≤ -(1 / 2 - (m : ℝ))).trans (neg_le_abs _)
    linarith
  exact ⟨hα_indep, hα_irr, hnot_one, hno_approx⟩

end Real



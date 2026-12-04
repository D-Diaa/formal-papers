module

public import PaperLib.LinearAlgebra.TensorProduct.TensorRank.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.KrullDimension.FiniteType

import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Geometric Rank of Tensors

Geometric rank $\mathrm{GR}(T)$ of finite-support $d$-tensors $T \in (F^\infty)^{\otimes d}$
($d \ge 2$) over a field $F$, defined over the algebraic closure $\overline{F}$ as the codimension
of the multilinear slice variety cut out by the polynomials $T(x_1, \dots, x_{d-1}, e_u) = 0$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.TensorRank.GeometricRankVar`, `PaperLib.TensorRank.geometricRankPoly`,
  `PaperLib.TensorRank.geometricRankIdeal`, `PaperLib.TensorRank.geometricRankBox`,
  `PaperLib.TensorRank.geometricRank`
- `PaperLib.TensorRank.geometricRankBox_eq_height`,
  `PaperLib.TensorRank.geometricRankBox_eq_of_support_lt`
- `PaperLib.TensorRank.geometricRank_zero`, `PaperLib.TensorRank.geometricRank_eq_zero_iff`,
  `PaperLib.TensorRank.geometricRank_add_le`, `PaperLib.TensorRank.geometricRank_restrict_le`,
  `PaperLib.TensorRank.geometricRank_slice_le_one`,
  `PaperLib.TensorRank.geometricRank_restrict_lipschitz`
- `PaperLib.TensorRank.geometricRank_diagFinTensor_two`

## References

* S. Kopparty, G. Moshkovitz, and J. Zuiddam, *Geometric rank of tensors and subrank of
  matrix multiplication*, 35th Computational Complexity Conference (CCC 2020), LIPIcs 169
  (2020), 35:1–35:21, doi:10.4230/lipics.ccc.2020.35.
* J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics,
  vol. 128, American Mathematical Society, 2011, doi:10.1090/gsm/128.

## Tags

geometric rank, tensor rank, Krull dimension, ideal height, algebraic closure
-/

public section
noncomputable section

namespace PaperLib.TensorRank

open scoped TensorProduct

/-! ### Ambient Variables and Multilinear Slice Polynomials -/

section Polynomials

/-- Variable index set $\Sigma_{i \in \mathrm{Fin}(d-1)} \mathrm{Fin}(n_i)$ for the multilinear
slice equations of a $d$-tensor on box $n : \mathrm{Fin}\ d \to \mathbb{N}$. -/
abbrev GeometricRankVar (d : ℕ) (n : Fin d → ℕ) : Type :=
  Σ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩)

private def boxTuple {d : ℕ} (_hd : 2 ≤ d) (n : Fin d → ℕ)
    (x : ∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩))
    (u : Fin (n ⟨d - 1, by omega⟩)) : Fin d → ℕ :=
  fun j ↦ if h : j.1 < d - 1 then (x ⟨j.1, h⟩).1 else u.1

private lemma boxTuple_lt {d : ℕ} (hd : 2 ≤ d) (n : Fin d → ℕ)
    (x : ∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩))
    (u : Fin (n ⟨d - 1, by omega⟩)) (j : Fin d) :
    boxTuple hd n x u j < n j := by
  by_cases h : j.1 < d - 1
  · simp only [boxTuple, h, ↓reduceDIte]
    exact (x ⟨j.1, h⟩).2
  · obtain ⟨jv, hjlt⟩ := j
    have hjv : jv = d - 1 := by dsimp only at h; omega
    subst hjv
    simp only [boxTuple, lt_irrefl, ↓reduceDIte]
    exact u.2

private lemma boxTuple_init {d : ℕ} (hd : 2 ≤ d) (n : Fin d → ℕ)
    (x : ∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩))
    (u : Fin (n ⟨d - 1, by omega⟩)) (i : Fin (d - 1)) :
    boxTuple hd n x u ⟨i.1, by omega⟩ = (x i).1 := by
  simp [boxTuple, i.2]

private lemma boxTuple_last {d : ℕ} (hd : 2 ≤ d) (n : Fin d → ℕ)
    (x : ∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩))
    (u : Fin (n ⟨d - 1, by omega⟩)) :
    boxTuple hd n x u ⟨d - 1, by omega⟩ = u.1 := by
  simp [boxTuple]

private lemma exists_boxTuple_eq {d : ℕ} (hd : 2 ≤ d) (n : Fin d → ℕ)
    {p : Fin d → ℕ} (hp : ∀ j, p j < n j) :
    ∃ (x : ∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩))
      (u : Fin (n ⟨d - 1, by omega⟩)), boxTuple hd n x u = p := by
  refine ⟨fun i ↦ ⟨p ⟨i.1, by omega⟩, hp _⟩, ⟨p ⟨d - 1, by omega⟩, hp _⟩, funext fun j ↦ ?_⟩
  by_cases h : j.1 < d - 1
  · simp [boxTuple, h]
  · obtain ⟨jv, hjlt⟩ := j
    have hjv : jv = d - 1 := by dsimp only at h; omega
    subst hjv
    simp [boxTuple]

/-- Multilinear slice polynomial $T(x_1, \dots, x_{d-1}, e_u)$ over $\overline{F}$ associated
with index $u \in \mathrm{Fin}(n_{d-1})$. -/
def geometricRankPoly {d : ℕ} (_hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) (u : Fin (n ⟨d - 1, by omega⟩)) :
    MvPolynomial (GeometricRankVar d n) (AlgebraicClosure F) :=
  ∑ x : (∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩)),
    MvPolynomial.C (algebraMap F (AlgebraicClosure F)
      (T (fun j ↦ if h : j.1 < d - 1 then (x ⟨j.1, h⟩).1 else u.1))) *
      ∏ i : Fin (d - 1), MvPolynomial.X ⟨i, x i⟩

/-- Definitional unfolding of `PaperLib.TensorRank.geometricRankPoly`. -/
lemma geometricRankPoly_def {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) (u : Fin (n ⟨d - 1, by omega⟩)) :
    geometricRankPoly hd T n u =
      ∑ x : (∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩)),
        MvPolynomial.C (algebraMap F (AlgebraicClosure F)
          (T (fun j ↦ if h : j.1 < d - 1 then (x ⟨j.1, h⟩).1 else u.1))) *
          ∏ i : Fin (d - 1), MvPolynomial.X ⟨i, x i⟩ := by
  rfl

private lemma geometricRankPoly_eq_sum_boxTuple {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) (u : Fin (n ⟨d - 1, by omega⟩)) :
    geometricRankPoly hd T n u =
      ∑ x : (∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩)),
        MvPolynomial.C (algebraMap F (AlgebraicClosure F) (T (boxTuple hd n x u))) *
          ∏ i : Fin (d - 1), MvPolynomial.X ⟨i, x i⟩ := by
  rfl

/-- Evaluation of `PaperLib.TensorRank.geometricRankPoly` at a point $v$. -/
@[simp]
lemma eval_geometricRankPoly {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) (u : Fin (n ⟨d - 1, by omega⟩))
    (v : GeometricRankVar d n → AlgebraicClosure F) :
    MvPolynomial.eval v (geometricRankPoly hd T n u) =
      ∑ x : (∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩)),
        algebraMap F (AlgebraicClosure F)
          (T (fun j ↦ if h : j.1 < d - 1 then (x ⟨j.1, h⟩).1 else u.1)) *
          ∏ i : Fin (d - 1), v ⟨i, x i⟩ := by
  rw [geometricRankPoly_def, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  simp

private lemma prod_X_isHomogeneous {ι K : Type*} [CommSemiring K] {κ : Type*}
    (s : Finset κ) (g : κ → ι) :
    (∏ i ∈ s, (MvPolynomial.X (g i) : MvPolynomial ι K)).IsHomogeneous s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.isHomogeneous_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (MvPolynomial.isHomogeneous_X (R := K) (g a)).mul ih

/-- Every multilinear slice polynomial `geometricRankPoly hd T n u` is homogeneous of degree
$d - 1$. -/
lemma geometricRankPoly_isHomogeneous {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) (u : Fin (n ⟨d - 1, by omega⟩)) :
    (geometricRankPoly hd T n u).IsHomogeneous (d - 1) := by
  rw [geometricRankPoly_eq_sum_boxTuple]
  refine MvPolynomial.IsHomogeneous.sum _ _ (d - 1) fun x _ ↦ ?_
  have hProd : (∏ i : Fin (d - 1),
      (MvPolynomial.X ⟨i, x i⟩ :
        MvPolynomial (GeometricRankVar d n) (AlgebraicClosure F))).IsHomogeneous (d - 1) := by
    simpa using prod_X_isHomogeneous (K := AlgebraicClosure F) Finset.univ
      (fun i : Fin (d - 1) ↦ (⟨i, x i⟩ : GeometricRankVar d n))
  simpa using (MvPolynomial.isHomogeneous_C (σ := GeometricRankVar d n)
    (algebraMap F (AlgebraicClosure F) (T (boxTuple hd n x u)))).mul hProd

lemma eval_zero_geometricRankPoly {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) (u : Fin (n ⟨d - 1, by omega⟩)) :
    MvPolynomial.eval (0 : GeometricRankVar d n → AlgebraicClosure F)
      (geometricRankPoly hd T n u) = 0 := by
  rw [eval_geometricRankPoly]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hProd : (∏ _i : Fin (d - 1), (0 : AlgebraicClosure F)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  simp [hProd]

@[simp]
lemma geometricRankPoly_zero {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (n : Fin d → ℕ) (u : Fin (n ⟨d - 1, by omega⟩)) :
    geometricRankPoly hd (0 : FinTensor d F) n u = 0 := by
  simp [geometricRankPoly]

lemma geometricRankPoly_add {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T S : FinTensor d F) (n : Fin d → ℕ) (u : Fin (n ⟨d - 1, by omega⟩)) :
    geometricRankPoly hd (T + S) n u =
      geometricRankPoly hd T n u + geometricRankPoly hd S n u := by
  simp only [geometricRankPoly, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma prod_X_eq_monomial {ι K : Type*} [CommSemiring K] {κ : Type*}
    (s : Finset κ) (g : κ → ι) :
    (∏ i ∈ s, (MvPolynomial.X (g i) : MvPolynomial ι K)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (g i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      show (MvPolynomial.X (g a) : MvPolynomial ι K) =
        MvPolynomial.monomial (Finsupp.single (g a) 1) 1 by simp [MvPolynomial.monomial_eq],
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma geometricRankPoly_ne_zero_of_ne_zero {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    {T : FinTensor d F} {n : Fin d → ℕ}
    (x₀ : ∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩))
    (u : Fin (n ⟨d - 1, by omega⟩)) (hT : T (boxTuple hd n x₀ u) ≠ 0) :
    geometricRankPoly hd T n u ≠ 0 := by
  intro hZero
  let m₀ : GeometricRankVar d n →₀ ℕ := ∑ i : Fin (d - 1), Finsupp.single ⟨i, x₀ i⟩ 1
  have hCoeff : (geometricRankPoly hd T n u).coeff m₀ = 0 := by
    rw [hZero]
    rfl
  have hSum : (geometricRankPoly hd T n u).coeff m₀ =
      algebraMap F (AlgebraicClosure F) (T (boxTuple hd n x₀ u)) := by
    rw [geometricRankPoly_eq_sum_boxTuple, MvPolynomial.coeff_sum]
    have hTerm : ∀ x : (∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩)),
        (MvPolynomial.C (algebraMap F (AlgebraicClosure F) (T (boxTuple hd n x u))) *
          ∏ i : Fin (d - 1),
            (MvPolynomial.X (⟨i, x i⟩ : GeometricRankVar d n))).coeff m₀ =
        if x = x₀ then algebraMap F (AlgebraicClosure F) (T (boxTuple hd n x u)) else 0 := by
      intro x
      rw [prod_X_eq_monomial Finset.univ (fun i ↦ (⟨i, x i⟩ : GeometricRankVar d n)),
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      by_cases hx : x = x₀
      · subst hx
        simp [m₀]
      · have hne : (∑ i : Fin (d - 1), Finsupp.single (⟨i, x i⟩ : GeometricRankVar d n) 1) ≠
            m₀ := by
          intro hEq
          apply hx
          ext i
          have hEval := DFunLike.congr_fun hEq ⟨i, x₀ i⟩
          dsimp only [m₀] at hEval
          rw [finsupp_sum_apply, finsupp_sum_apply] at hEval
          simp only [Finsupp.single_apply] at hEval
          have hRHS : (∑ j : Fin (d - 1),
              if (⟨j, x₀ j⟩ : GeometricRankVar d n) = ⟨i, x₀ i⟩ then (1 : ℕ) else 0) = 1 := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj
              simp [hj]
            · intro hi
              exact absurd (Finset.mem_univ i) hi
          rw [hRHS] at hEval
          by_contra hxi
          have hLHS : (∑ j : Fin (d - 1),
              if (⟨j, x j⟩ : GeometricRankVar d n) = ⟨i, x₀ i⟩ then (1 : ℕ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hj : j = i
            · subst hj
              have hneSigma : (⟨j, x j⟩ : GeometricRankVar d n) ≠ ⟨j, x₀ j⟩ :=
                fun hS ↦ hxi (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hS).2))
              simp [hneSigma]
            · simp [hj]
          omega
        simp [hx, hne]
    simp_rw [hTerm]
    simp
  rw [hSum] at hCoeff
  exact hT ((algebraMap F (AlgebraicClosure F)).injective (by simpa using hCoeff))

/-- Ideal in $\overline{F}[\mathrm{GeometricRankVar}\ d\ n]$ generated by all multilinear slice
polynomials `geometricRankPoly hd T n u`. -/
def geometricRankIdeal {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) :
    Ideal (MvPolynomial (GeometricRankVar d n) (AlgebraicClosure F)) :=
  Ideal.span (Set.range (geometricRankPoly hd T n))

/-- Definitional unfolding of `PaperLib.TensorRank.geometricRankIdeal`. -/
lemma geometricRankIdeal_def {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) :
    geometricRankIdeal hd T n = Ideal.span (Set.range (geometricRankPoly hd T n)) := by
  rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `geometricRankIdeal hd T n` is a homogeneous ideal with respect to the standard polynomial
degree grading. -/
lemma geometricRankIdeal_isHomogeneous {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) :
    (geometricRankIdeal hd T n).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (GeometricRankVar d n) (AlgebraicClosure F)) := by
  rw [Ideal.IsHomogeneous.iff_exists]
  let S : Set (SetLike.homogeneousSubmonoid
      (MvPolynomial.homogeneousSubmodule (GeometricRankVar d n) (AlgebraicClosure F))) :=
    Set.range fun u ↦ ⟨geometricRankPoly hd T n u,
      ⟨d - 1, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (geometricRankPoly_isHomogeneous hd T n u)⟩⟩
  refine ⟨S, ?_⟩
  rw [geometricRankIdeal_def]
  congr 1
  ext f
  simp [S]

/-- Every multilinear slice polynomial vanishes at the origin, so `geometricRankIdeal hd T n` is
contained in the maximal ideal at the origin. -/
lemma geometricRankIdeal_le_ker_eval_zero {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) :
    geometricRankIdeal hd T n ≤
      RingHom.ker (MvPolynomial.eval (0 : GeometricRankVar d n → AlgebraicClosure F)) := by
  rw [geometricRankIdeal_def, Ideal.span_le]
  rintro _ ⟨u, rfl⟩
  exact eval_zero_geometricRankPoly hd T n u

/-- `geometricRankIdeal hd T n` is always a proper ideal. -/
lemma geometricRankIdeal_ne_top {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) :
    geometricRankIdeal hd T n ≠ ⊤ := by
  intro hTop
  have h1 : (1 : MvPolynomial (GeometricRankVar d n) (AlgebraicClosure F)) ∈
      RingHom.ker (MvPolynomial.eval (0 : GeometricRankVar d n → AlgebraicClosure F)) :=
    geometricRankIdeal_le_ker_eval_zero hd T n (hTop ▸ Submodule.mem_top)
  simp at h1

@[simp]
lemma geometricRankIdeal_zero {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] (n : Fin d → ℕ) :
    geometricRankIdeal hd (0 : FinTensor d F) n = ⊥ := by
  rw [geometricRankIdeal_def, eq_bot_iff, Ideal.span_le]
  rintro _ ⟨u, rfl⟩
  simp

lemma geometricRankIdeal_add_le {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T S : FinTensor d F) (n : Fin d → ℕ) :
    geometricRankIdeal hd (T + S) n ≤ geometricRankIdeal hd T n ⊔ geometricRankIdeal hd S n := by
  rw [geometricRankIdeal_def, Ideal.span_le]
  rintro _ ⟨u, rfl⟩
  rw [geometricRankPoly_add]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨u, rfl⟩))
    (Ideal.mem_sup_right (Ideal.subset_span ⟨u, rfl⟩))

end Polynomials

/-! ### Commutative Algebra and Krull Dimension Helpers -/

section CommAlgHelpers

private lemma ker_eval_isMaximal {ι K : Type*} [Field K] (v : ι → K) :
    (RingHom.ker (MvPolynomial.eval v)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval v)
    fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma le_ker_eval_zero_of_isHomogeneous_of_isPrime {ι K : Type*} [Field K]
    {P : Ideal (MvPolynomial ι K)}
    (hHom : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) [hP : P.IsPrime] :
    P ≤ RingHom.ker (MvPolynomial.eval (0 : ι → K)) := by
  intro f hf
  rw [RingHom.mem_ker, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  by_contra hc
  have h0 : MvPolynomial.homogeneousComponent 0 f ∈ P :=
    MvPolynomial.homogeneousComponent_mem_of_mem hHom hf 0
  rw [MvPolynomial.homogeneousComponent_zero] at h0
  have hUnit : IsUnit (MvPolynomial.C (f.coeff 0) : MvPolynomial ι K) :=
    (IsUnit.mk0 (f.coeff 0) hc).map MvPolynomial.C
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h0 hUnit)

private lemma exists_nat_eq_ringKrullDim_quotient {ι K : Type*} [Field K] [Finite ι]
    {I : Ideal (MvPolynomial ι K)} (hI : I ≠ ⊤) :
    ∃ dim : ℕ, dim ≤ Nat.card ι ∧
      ringKrullDim (MvPolynomial ι K ⧸ I) = (dim : WithBot ℕ∞) := by
  have : Nontrivial (MvPolynomial ι K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : FiniteRingKrullDim (MvPolynomial ι K ⧸ I) :=
    TauCeti.finiteRingKrullDim_of_finiteType K (MvPolynomial ι K ⧸ I)
  have hbot : ringKrullDim (MvPolynomial ι K ⧸ I) ≠ ⊥ := ringKrullDim_ne_bot
  have htop : ringKrullDim (MvPolynomial ι K ⧸ I) ≠ ⊤ := ringKrullDim_ne_top
  have hle : ringKrullDim (MvPolynomial ι K ⧸ I) ≤ ringKrullDim (MvPolynomial ι K) :=
    ringKrullDim_quotient_le I
  lift ringKrullDim (MvPolynomial ι K ⧸ I) to ℕ∞ using hbot with d
  lift d to ℕ using by simpa using htop
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at hle
  exact ⟨d, by exact_mod_cast hle, rfl⟩

private lemma exists_mem_minimalPrimes_ringKrullDim_quotient_eq {R : Type*} [CommRing R]
    {I : Ideal R} {d₀ : ℕ} (hdim : ringKrullDim (R ⧸ I) = (d₀ : WithBot ℕ∞)) :
    ∃ P ∈ I.minimalPrimes, ringKrullDim (R ⧸ P) = (d₀ : WithBot ℕ∞) := by
  have hex : ∃ l : LTSeries (PrimeSpectrum (R ⧸ I)), l.length = d₀ := by
    by_contra hNone
    push Not at hNone
    have hlt : ∀ l : LTSeries (PrimeSpectrum (R ⧸ I)), l.length < d₀ := fun l ↦ by
      have hle : (l.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) :=
        Order.LTSeries.length_le_krullDim l
      rw [hdim] at hle
      have hleNat : l.length ≤ d₀ := by exact_mod_cast hle
      exact lt_of_le_of_ne hleNat (hNone l)
    have hdpos : 0 < d₀ := by
      have hnt : Nontrivial (R ⧸ I) :=
        zero_le_ringKrullDim_iff_nontrivial.mp (by rw [hdim]; exact Nat.cast_nonneg d₀)
      obtain ⟨m, hm⟩ := Ideal.exists_maximal (R ⧸ I)
      exact hlt (RelSeries.singleton _ ⟨m, hm.isPrime⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
    have hSup : ringKrullDim (R ⧸ I) ≤ (k : WithBot ℕ∞) := by
      refine iSup_le fun l ↦ ?_
      have hlk : l.length ≤ k := Nat.lt_succ_iff.mp (hlt l)
      exact_mod_cast hlk
    rw [hdim] at hSup
    have : k + 1 ≤ k := by exact_mod_cast hSup
    omega
  obtain ⟨l, hl⟩ := hex
  let l₁ := l.map (PrimeSpectrum.comap (Ideal.Quotient.mk I))
    (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  have hIl₁ : I ≤ l₁.head.asIdeal := by
    simpa [l₁, PrimeSpectrum.comap_asIdeal, Ideal.mk_ker] using
      Ideal.ker_le_comap (Ideal.Quotient.mk I) (K := l.head.asIdeal)
  obtain ⟨P, hP, hPl₁⟩ := Ideal.exists_minimalPrimes_le hIl₁
  refine ⟨P, hP, le_antisymm ?_ ?_⟩
  · have hSurj : Function.Surjective (Ideal.Quotient.factor hP.le) :=
      Ideal.Quotient.factor_surjective hP.le
    exact (ringKrullDim_le_of_surjective _ hSurj).trans_eq hdim
  · have _hPprime : P.IsPrime := hP.1.1
    let e := P.primeSpectrumQuotientOrderIsoZeroLocus
    have hmem : ∀ i, l₁ i ∈ PrimeSpectrum.zeroLocus (P : Set R) := fun i ↦ by
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      exact hPl₁.trans (l₁.monotone (Fin.zero_le i))
    let l₂ : LTSeries (PrimeSpectrum (R ⧸ P)) :=
      { length := l₁.length
        toFun := fun i ↦ e.symm ⟨l₁ i, hmem i⟩
        step := fun i ↦
          e.symm.strictMono (Subtype.mk_lt_mk.mpr (l₁.strictMono (Fin.castSucc_lt_succ (i := i)))) }
    have hl₂ : l₂.length = d₀ := by simpa [l₂, l₁] using hl
    have hle : (l₂.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) :=
      Order.LTSeries.length_le_krullDim l₂
    rw [hl₂] at hle
    exact hle

private lemma height_add_ringKrullDim_quotient_mvPolynomial {ι K : Type*} [Field K] [Finite ι]
    {I : Ideal (MvPolynomial ι K)} (hI : I ≠ ⊤) :
    (I.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial ι K ⧸ I) = Nat.card ι := by
  obtain ⟨d₀, -, hd₀⟩ := exists_nat_eq_ringKrullDim_quotient hI
  obtain ⟨P₀, hP₀, hdimP₀⟩ := exists_mem_minimalPrimes_ringKrullDim_quotient_eq hd₀
  have hP₀prime : P₀.IsPrime := hP₀.1.1
  have hForm₀ := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P₀
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at hForm₀
  have hI_le : I.height ≤ P₀.height := Ideal.height_mono hP₀.le
  have hI_lt_top : I.height ≠ ⊤ := by
    have hle1 : (I.height : WithBot ℕ∞) ≤ (P₀.height : WithBot ℕ∞) := by exact_mod_cast hI_le
    have hle2 : (P₀.height : WithBot ℕ∞) ≤ Nat.card ι := by
      rw [← hForm₀, hdimP₀]
      exact le_add_of_nonneg_right (by exact_mod_cast Nat.zero_le d₀)
    have hle3 : (I.height : WithBot ℕ∞) ≤ Nat.card ι := hle1.trans hle2
    intro hTop
    rw [hTop] at hle3
    exact absurd hle3 (by norm_cast)
  set h₀ : ℕ := I.height.toNat
  have hh₀ : (h₀ : ℕ∞) = I.height := ENat.natCast_toNat hI_lt_top
  rw [← hh₀] at hI_le
  have hexP₁ : ∃ P₁ ∈ I.minimalPrimes, P₁.height = (h₀ : ℕ∞) := by
    by_contra hNone
    push Not at hNone
    have hSucc : (h₀ + 1 : ℕ∞) ≤ (h₀ : ℕ∞) := by
      nth_rw 2 [hh₀]
      rw [Ideal.height_eq_inf_minimalPrimes]
      refine le_iInf₂ fun P hP ↦ ?_
      have hle : (h₀ : ℕ∞) ≤ P.height := hh₀ ▸ Ideal.height_mono hP.le
      rcases eq_or_ne P.height ⊤ with hPtop | hPtop
      · simp [hPtop]
      · have hp : (P.height.toNat : ℕ∞) = P.height := ENat.natCast_toNat hPtop
        have hne : P.height.toNat ≠ h₀ := fun h ↦ hNone P hP (hp ▸ congrArg Nat.cast h)
        have hleNat : h₀ ≤ P.height.toNat := by rw [← hp] at hle; exact_mod_cast hle
        rw [← hp]
        exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hleNat (Ne.symm hne))
    have : h₀ + 1 ≤ h₀ := by exact_mod_cast hSucc
    omega
  obtain ⟨P₁, hP₁, hhtP₁⟩ := hexP₁
  have hP₁prime : P₁.IsPrime := hP₁.1.1
  have hForm₁ := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P₁
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at hForm₁
  have hUpper : (I.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial ι K ⧸ I) ≤
      (P₀.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial ι K ⧸ P₀) := by
    rw [← hh₀, hd₀, hdimP₀]
    exact add_le_add (WithBot.coe_le_coe.mpr hI_le) le_rfl
  have hLower : (P₁.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial ι K ⧸ P₁) ≤
      (I.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial ι K ⧸ I) := by
    rw [hhtP₁, ← hh₀]
    exact add_le_add le_rfl
      (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hP₁.le))
  exact le_antisymm (hUpper.trans_eq hForm₀) (hForm₁.symm.trans_le hLower)

private def ringEquivQuotientMap {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) : (R ⧸ I) ≃+* (S ⧸ I.map (e : R →+* S)) where
  toFun := Ideal.quotientMap (I.map (e : R →+* S)) (e : R →+* S) Ideal.le_comap_map
  invFun := Ideal.quotientMap I (e.symm : S →+* R) (by
    intro x hx
    rw [Ideal.mem_comap]
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective).mp hx
    rw [RingHom.coe_coe] at hyx ⊢
    rw [← hyx, RingEquiv.symm_apply_apply]
    exact hy)
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H a => simp
  right_inv y := by
    induction y using Submodule.Quotient.induction_on with
    | H b => simp
  map_mul' := map_mul _
  map_add' := map_add _

private def mvPolySumEquivTensor (K S₁ S₂ : Type*) [CommSemiring K] :
    MvPolynomial (S₁ ⊕ S₂) K ≃ₐ[K] MvPolynomial S₂ K ⊗[K] MvPolynomial S₁ K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Sum.elim
      (fun a ↦ (1 : MvPolynomial S₂ K) ⊗ₜ[K] MvPolynomial.X a)
      (fun b ↦ MvPolynomial.X b ⊗ₜ[K] (1 : MvPolynomial S₁ K))))
    (Algebra.TensorProduct.lift
      (MvPolynomial.rename Sum.inr)
      (MvPolynomial.rename Sum.inl)
      (fun _ _ ↦ Commute.all _ _))
    (by
      apply Algebra.TensorProduct.ext
      · refine MvPolynomial.algHom_ext fun b ↦ ?_
        simp
      · refine MvPolynomial.algHom_ext fun a ↦ ?_
        simp)
    (by
      refine MvPolynomial.algHom_ext fun x ↦ ?_
      rcases x with a | b <;> simp)

private lemma mvPolySumEquivTensor_rename_inl (K S₁ S₂ : Type*) [CommSemiring K]
    (p : MvPolynomial S₁ K) :
    mvPolySumEquivTensor K S₁ S₂ (MvPolynomial.rename Sum.inl p) =
      Algebra.TensorProduct.includeRight p := by
  let f₁ : MvPolynomial S₁ K →ₐ[K] MvPolynomial S₂ K ⊗[K] MvPolynomial S₁ K :=
    (mvPolySumEquivTensor K S₁ S₂).toAlgHom.comp (MvPolynomial.rename Sum.inl)
  let f₂ : MvPolynomial S₁ K →ₐ[K] MvPolynomial S₂ K ⊗[K] MvPolynomial S₁ K :=
    Algebra.TensorProduct.includeRight
  have hf : f₁ = f₂ := MvPolynomial.algHom_ext fun a ↦ by
    simp [f₁, f₂, mvPolySumEquivTensor]
  exact DFunLike.congr_fun hf p

private lemma ringKrullDim_quotient_eq_add_of_equiv_sum {K ι₁ ι₂ D : Type*} [Field K]
    [Finite ι₁] [Finite D] (e : ι₂ ≃ ι₁ ⊕ D)
    (I₁ : Ideal (MvPolynomial ι₁ K)) (I₂ : Ideal (MvPolynomial ι₂ K))
    (hMap : I₂.map (MvPolynomial.rename e : MvPolynomial ι₂ K →ₐ[K] MvPolynomial (ι₁ ⊕ D) K) =
      I₁.map (MvPolynomial.rename Sum.inl : MvPolynomial ι₁ K →ₐ[K] MvPolynomial (ι₁ ⊕ D) K)) :
    ringKrullDim (MvPolynomial ι₂ K ⧸ I₂) =
      Nat.card D + ringKrullDim (MvPolynomial ι₁ K ⧸ I₁) := by
  let Φ : MvPolynomial ι₂ K ≃ₐ[K] MvPolynomial D K ⊗[K] MvPolynomial ι₁ K :=
    (MvPolynomial.renameEquiv K e).trans (mvPolySumEquivTensor K ι₁ D)
  have hΦMap : I₂.map (Φ : MvPolynomial ι₂ K →+* MvPolynomial D K ⊗[K] MvPolynomial ι₁ K) =
      I₁.map Algebra.TensorProduct.includeRight := by
    have h1 : (Φ : MvPolynomial ι₂ K →+* MvPolynomial D K ⊗[K] MvPolynomial ι₁ K) =
        (mvPolySumEquivTensor K ι₁ D :
          MvPolynomial (ι₁ ⊕ D) K →+* MvPolynomial D K ⊗[K] MvPolynomial ι₁ K).comp
          (MvPolynomial.rename e : MvPolynomial ι₂ K →ₐ[K] MvPolynomial (ι₁ ⊕ D) K) := rfl
    rw [h1, ← Ideal.map_map]
    have hMap' : Ideal.map
        ((MvPolynomial.rename e : MvPolynomial ι₂ K →ₐ[K] MvPolynomial (ι₁ ⊕ D) K) :
          MvPolynomial ι₂ K →+* MvPolynomial (ι₁ ⊕ D) K) I₂ =
        Ideal.map
        ((MvPolynomial.rename Sum.inl : MvPolynomial ι₁ K →ₐ[K] MvPolynomial (ι₁ ⊕ D) K) :
          MvPolynomial ι₁ K →+* MvPolynomial (ι₁ ⊕ D) K) I₁ := hMap
    rw [hMap', Ideal.map_map]
    have hpt : ∀ p : MvPolynomial ι₁ K,
        ((mvPolySumEquivTensor K ι₁ D :
            MvPolynomial (ι₁ ⊕ D) K →+* MvPolynomial D K ⊗[K] MvPolynomial ι₁ K).comp
          ((MvPolynomial.rename Sum.inl :
            MvPolynomial ι₁ K →ₐ[K] MvPolynomial (ι₁ ⊕ D) K) :
            MvPolynomial ι₁ K →+* MvPolynomial (ι₁ ⊕ D) K)) p =
        (Algebra.TensorProduct.includeRight :
          MvPolynomial ι₁ K →ₐ[K] MvPolynomial D K ⊗[K] MvPolynomial ι₁ K) p :=
      fun p ↦ mvPolySumEquivTensor_rename_inl K ι₁ D p
    refine le_antisymm ?_ ?_
    · refine Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_
      rw [Ideal.mem_comap, hpt p]
      exact Ideal.mem_map_of_mem _ hp
    · refine Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_
      rw [Ideal.mem_comap, ← hpt p]
      exact Ideal.mem_map_of_mem _ hp
  let eq1 := (ringEquivQuotientMap Φ.toRingEquiv I₂).trans (Ideal.quotEquivOfEq hΦMap)
  let eq2 := (Algebra.TensorProduct.tensorQuotientEquiv (R := K) K (MvPolynomial ι₁ K)
    (MvPolynomial D K) I₁).symm.toRingEquiv
  have hDim1 : ringKrullDim (MvPolynomial ι₂ K ⧸ I₂) =
      ringKrullDim ((MvPolynomial D K ⊗[K] MvPolynomial ι₁ K) ⧸
        I₁.map (Algebra.TensorProduct.includeRight :
          MvPolynomial ι₁ K →ₐ[K] MvPolynomial D K ⊗[K] MvPolynomial ι₁ K)) :=
    ringKrullDim_eq_of_ringEquiv eq1
  have hDim2 : ringKrullDim ((MvPolynomial D K ⊗[K] MvPolynomial ι₁ K) ⧸
        I₁.map (Algebra.TensorProduct.includeRight :
          MvPolynomial ι₁ K →ₐ[K] MvPolynomial D K ⊗[K] MvPolynomial ι₁ K)) =
      ringKrullDim (MvPolynomial D K ⊗[K] (MvPolynomial ι₁ K ⧸ I₁)) :=
    @ringKrullDim_eq_of_ringEquiv _ _ _ _ eq2
  have : Algebra.FiniteType K (MvPolynomial ι₁ K ⧸ I₁) := Algebra.FiniteType.quotient K I₁
  have hTensor : ringKrullDim (MvPolynomial D K ⊗[K] (MvPolynomial ι₁ K ⧸ I₁)) =
      ringKrullDim (MvPolynomial D K) + ringKrullDim (MvPolynomial ι₁ K ⧸ I₁) :=
    TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType
      (MvPolynomial D K) (MvPolynomial ι₁ K ⧸ I₁)
  rw [hDim1, hDim2, hTensor,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]

end CommAlgHelpers

/-! ### Box Geometric Rank, Height Formula, and Box Independence -/

section GeometricRankDef

/-- Box-bounded geometric rank of a finite-support $d$-tensor $T$ ($d \ge 2$) on box $n$:
codimension $|\mathrm{GeometricRankVar}\ d\ n| - \dim(\overline{F}[\mathrm{GeometricRankVar}\ d\ n]
\mathbin{\!/\!} I(T, n))$. -/
def geometricRankBox {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) : ℕ :=
  Fintype.card (GeometricRankVar d n) -
    ENat.toNat (WithBot.unbotD 0 (ringKrullDim
      (MvPolynomial (GeometricRankVar d n) (AlgebraicClosure F) ⧸ geometricRankIdeal hd T n)))

/-- Definitional unfolding of `PaperLib.TensorRank.geometricRankBox`. -/
lemma geometricRankBox_def {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) :
    geometricRankBox hd T n =
      Fintype.card (GeometricRankVar d n) -
        ENat.toNat (WithBot.unbotD 0 (ringKrullDim
          (MvPolynomial (GeometricRankVar d n) (AlgebraicClosure F) ⧸
            geometricRankIdeal hd T n))) := by
  rfl

/-- The quotient $\overline{F}[\mathrm{GeometricRankVar}\ d\ n] \mathbin{\!/\!} I(T, n)$ has
finite natural-number Krull dimension `dim ≤ Fintype.card (GeometricRankVar d n)` with
`geometricRankBox hd T n = Fintype.card (GeometricRankVar d n) - dim`. -/
lemma ringKrullDim_quotient_geometricRankIdeal {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) :
    ∃ dim : ℕ, dim ≤ Fintype.card (GeometricRankVar d n) ∧
      ringKrullDim
        (MvPolynomial (GeometricRankVar d n) (AlgebraicClosure F) ⧸ geometricRankIdeal hd T n) =
        (dim : WithBot ℕ∞) ∧
      geometricRankBox hd T n = Fintype.card (GeometricRankVar d n) - dim := by
  obtain ⟨dim, hle, hdim⟩ :=
    exists_nat_eq_ringKrullDim_quotient (geometricRankIdeal_ne_top hd T n)
  rw [Nat.card_eq_fintype_card] at hle
  refine ⟨dim, hle, hdim, ?_⟩
  rw [geometricRankBox_def, hdim]
  rfl

lemma geometricRankBox_le_card {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) :
    geometricRankBox hd T n ≤ Fintype.card (GeometricRankVar d n) := by
  rw [geometricRankBox_def]
  exact Nat.sub_le _ _

/-- Height-codimension identity: `geometricRankBox hd T n` equals the height of the ideal
`geometricRankIdeal hd T n`. -/
theorem geometricRankBox_eq_height {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (n : Fin d → ℕ) :
    geometricRankBox hd T n = (geometricRankIdeal hd T n).height.toNat := by
  obtain ⟨dim, hle, hdim, hbox⟩ := ringKrullDim_quotient_geometricRankIdeal hd T n
  have hForm := height_add_ringKrullDim_quotient_mvPolynomial (geometricRankIdeal_ne_top hd T n)
  rw [Nat.card_eq_fintype_card, hdim] at hForm
  have hhtLe := Ideal.height_le_ringKrullDim_of_ne_top (geometricRankIdeal_ne_top hd T n)
  have hhtTop : (geometricRankIdeal hd T n).height ≠ ⊤ := by
    intro hTop
    rw [hTop] at hhtLe
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add] at hhtLe
    exact absurd hhtLe (by norm_cast)
  set h₀ : ℕ := (geometricRankIdeal hd T n).height.toNat
  have hh₀ : (h₀ : ℕ∞) = (geometricRankIdeal hd T n).height := ENat.natCast_toNat hhtTop
  rw [← hh₀] at hForm
  have hSum : h₀ + dim = Fintype.card (GeometricRankVar d n) := by exact_mod_cast hForm
  rw [hbox]
  omega

private lemma rename_geometricRankPoly_eq_of_le {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) {n m : Fin d → ℕ}
    (hn : ∀ p ∈ T.support, ∀ i, p i < n i) (hnm : ∀ i, n i ≤ m i)
    {D : Type*} (e : GeometricRankVar d m ≃ GeometricRankVar d n ⊕ D)
    (he : ∀ (i : Fin (d - 1)) (a : Fin (n ⟨i.1, by omega⟩)),
      e ⟨i, ⟨a.1, lt_of_lt_of_le a.2 (hnm _)⟩⟩ = Sum.inl ⟨i, a⟩)
    (u₁ : Fin (n ⟨d - 1, by omega⟩)) (u₂ : Fin (m ⟨d - 1, by omega⟩)) (hu : u₂.1 = u₁.1) :
    MvPolynomial.rename e (geometricRankPoly hd T m u₂) =
      MvPolynomial.rename Sum.inl (geometricRankPoly hd T n u₁) := by
  classical
  simp only [geometricRankPoly_eq_sum_boxTuple, map_sum, map_mul, MvPolynomial.rename_C,
    map_prod, MvPolynomial.rename_X]
  let P : (∀ i : Fin (d - 1), Fin (m ⟨i.1, by omega⟩)) → Prop :=
    fun x₂ ↦ ∀ i : Fin (d - 1), (x₂ i).1 < n ⟨i.1, by omega⟩
  have hFilt :
      (∑ x₂ ∈ (Finset.univ : Finset (∀ i : Fin (d - 1), Fin (m ⟨i.1, by omega⟩))),
        MvPolynomial.C (algebraMap F (AlgebraicClosure F) (T (boxTuple hd m x₂ u₂))) *
          ∏ i : Fin (d - 1), MvPolynomial.X (e ⟨i, x₂ i⟩)) =
      ∑ x₂ ∈ Finset.univ.filter P,
        MvPolynomial.C (algebraMap F (AlgebraicClosure F) (T (boxTuple hd m x₂ u₂))) *
          ∏ i : Fin (d - 1), MvPolynomial.X (e ⟨i, x₂ i⟩) := by
    rw [← Finset.sum_filter_of_ne (p := P)]
    intro x₂ _ hx₂ i
    by_contra hNot
    have hNotMem : boxTuple hd m x₂ u₂ ∉ T.support := fun hSup ↦ by
      have hlt := hn _ hSup ⟨i.1, by omega⟩
      rw [boxTuple_init] at hlt
      omega
    exact hx₂ (by rw [Finsupp.notMem_support_iff.mp hNotMem, map_zero, MvPolynomial.C_0, zero_mul])
  rw [hFilt]
  refine Finset.sum_bij
    (fun x₂ hx₂ i ↦ ⟨(x₂ i).1, (Finset.mem_filter.mp hx₂).2 i⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₂ hx₂ x₂' hx₂' h ↦ funext fun i ↦
      Fin.ext (Fin.mk.inj (congrFun h i)))
    (fun x₁ _ ↦ ⟨fun i ↦ ⟨(x₁ i).1, lt_of_lt_of_le (x₁ i).2 (hnm _)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (x₁ i).2⟩,
      funext fun _ ↦ Fin.ext rfl⟩)
    (fun x₂ hx₂ ↦ ?_)
  have hx₂' := (Finset.mem_filter.mp hx₂).2
  have hBox : boxTuple hd m x₂ u₂ =
      boxTuple hd n (fun i ↦ ⟨(x₂ i).1, hx₂' i⟩) u₁ := by
    ext j
    by_cases hj : j.1 < d - 1
    · simp [boxTuple, hj]
    · simp [boxTuple, hj, hu]
  rw [hBox]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hSub : x₂ i = ⟨(x₂ i).1, lt_of_lt_of_le (hx₂' i) (hnm _)⟩ := Fin.ext rfl
  nth_rw 1 [hSub]
  rw [he i ⟨(x₂ i).1, hx₂' i⟩]

private lemma geometricRankBox_eq_of_support_lt_of_le {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) {n m : Fin d → ℕ}
    (hn : ∀ p ∈ T.support, ∀ i, p i < n i) (hnm : ∀ i, n i ≤ m i) :
    geometricRankBox hd T n = geometricRankBox hd T m := by
  let ι₁ := GeometricRankVar d n
  let ι₂ := GeometricRankVar d m
  let D := Σ i : Fin (d - 1), Fin (m ⟨i.1, by omega⟩ - n ⟨i.1, by omega⟩)
  let e : ι₂ ≃ ι₁ ⊕ D :=
    { toFun := fun ⟨i, a⟩ ↦
        if ha : a.1 < n ⟨i.1, by omega⟩ then Sum.inl ⟨i, ⟨a.1, ha⟩⟩
        else Sum.inr ⟨i, ⟨a.1 - n ⟨i.1, by omega⟩, by have := hnm ⟨i.1, by omega⟩; omega⟩⟩
      invFun := fun
        | Sum.inl ⟨i, a⟩ => ⟨i, ⟨a.1, lt_of_lt_of_le a.2 (hnm _)⟩⟩
        | Sum.inr ⟨i, b⟩ => ⟨i, ⟨n ⟨i.1, by omega⟩ + b.1, by have := b.2; omega⟩⟩
      left_inv := fun ⟨i, a⟩ ↦ by
        by_cases ha : a.1 < n ⟨i.1, by omega⟩
        · simp [ha]
        · simp only [ha, ↓reduceDIte]
          ext
          · rfl
          · exact heq_of_eq (Fin.ext (by dsimp only; omega))
      right_inv := fun
        | Sum.inl ⟨i, a⟩ => by simp [a.2]
        | Sum.inr ⟨i, b⟩ => by
          have hnot : ¬ (n ⟨i.1, by omega⟩ + b.1 < n ⟨i.1, by omega⟩) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1
          ext
          · rfl
          · exact heq_of_eq (Fin.ext (by dsimp only; omega)) }
  have he : ∀ (i : Fin (d - 1)) (a : Fin (n ⟨i.1, by omega⟩)),
      e ⟨i, ⟨a.1, lt_of_lt_of_le a.2 (hnm _)⟩⟩ = Sum.inl ⟨i, a⟩ := fun i a ↦ by
    simp [e, a.2]
  let K := AlgebraicClosure F
  have hMap : (geometricRankIdeal hd T m).map
      (MvPolynomial.rename e : MvPolynomial ι₂ K →ₐ[K] MvPolynomial (ι₁ ⊕ D) K) =
      (geometricRankIdeal hd T n).map
      (MvPolynomial.rename Sum.inl : MvPolynomial ι₁ K →ₐ[K] MvPolynomial (ι₁ ⊕ D) K) := by
    rw [geometricRankIdeal_def, geometricRankIdeal_def, Ideal.map_span, Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨u₂, rfl⟩, rfl⟩
      by_cases hu₂ : u₂.1 < n ⟨d - 1, by omega⟩
      · let u₁ : Fin (n ⟨d - 1, by omega⟩) := ⟨u₂.1, hu₂⟩
        rw [rename_geometricRankPoly_eq_of_le hd T hn hnm e he u₁ u₂ rfl]
        exact Ideal.subset_span ⟨geometricRankPoly hd T n u₁, ⟨u₁, rfl⟩, rfl⟩
      · have hZero : geometricRankPoly hd T m u₂ = 0 := by
          rw [geometricRankPoly_eq_sum_boxTuple]
          refine Finset.sum_eq_zero fun x₂ _ ↦ ?_
          have hNotMem : boxTuple hd m x₂ u₂ ∉ T.support := fun hSup ↦
            hu₂ (by simpa [boxTuple_last] using hn _ hSup ⟨d - 1, by omega⟩)
          rw [Finsupp.notMem_support_iff.mp hNotMem, map_zero, MvPolynomial.C_0, zero_mul]
        rw [hZero, map_zero]
        exact Ideal.zero_mem _
    · rintro _ ⟨_, ⟨u₁, rfl⟩, rfl⟩
      let u₂ : Fin (m ⟨d - 1, by omega⟩) := ⟨u₁.1, lt_of_lt_of_le u₁.2 (hnm _)⟩
      rw [← rename_geometricRankPoly_eq_of_le hd T hn hnm e he u₁ u₂ rfl]
      exact Ideal.subset_span ⟨geometricRankPoly hd T m u₂, ⟨u₂, rfl⟩, rfl⟩
  have hDimEq := ringKrullDim_quotient_eq_add_of_equiv_sum e
    (geometricRankIdeal hd T n) (geometricRankIdeal hd T m) hMap
  obtain ⟨dim₁, hle₁, hdim₁, hbox₁⟩ := ringKrullDim_quotient_geometricRankIdeal hd T n
  obtain ⟨dim₂, hle₂, hdim₂, hbox₂⟩ := ringKrullDim_quotient_geometricRankIdeal hd T m
  rw [hdim₁, hdim₂, Nat.card_eq_fintype_card] at hDimEq
  have hdimNat : dim₂ = Fintype.card D + dim₁ := by exact_mod_cast hDimEq
  have hCard : Fintype.card ι₂ = Fintype.card ι₁ + Fintype.card D := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  rw [hbox₁, hbox₂]
  change Fintype.card ι₁ - dim₁ = Fintype.card ι₂ - dim₂
  omega

/-- Box-size independence: for any $d \ge 2$ and any two boxes $n, m : \mathrm{Fin}\ d \to
\mathbb{N}$ strictly containing the support of $T$, `geometricRankBox hd T n =
geometricRankBox hd T m`. -/
theorem geometricRankBox_eq_of_support_lt {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) {n m : Fin d → ℕ}
    (hn : ∀ p ∈ T.support, ∀ i, p i < n i) (hm : ∀ p ∈ T.support, ∀ i, p i < m i) :
    geometricRankBox hd T n = geometricRankBox hd T m := by
  let nm : Fin d → ℕ := fun i ↦ max (n i) (m i)
  have h1 : geometricRankBox hd T n = geometricRankBox hd T nm :=
    geometricRankBox_eq_of_support_lt_of_le hd T hn fun i ↦ le_max_left (n i) (m i)
  have h2 : geometricRankBox hd T m = geometricRankBox hd T nm :=
    geometricRankBox_eq_of_support_lt_of_le hd T hm fun i ↦ le_max_right (n i) (m i)
  exact h1.trans h2.symm

/-- Geometric rank $\mathrm{GR}(T) \in \mathbb{N}$ of a finite-support $d$-tensor $T$ over a
field $F$ (defined for $d \ge 2$, and $0$ for $d < 2$). -/
def geometricRank {d : ℕ} {F : Type*} [Field F] (T : FinTensor d F) : ℕ :=
  if h : 2 ≤ d then geometricRankBox h T (boxBound T) else 0

/-- Definitional unfolding of `PaperLib.TensorRank.geometricRank`. -/
lemma geometricRank_def {d : ℕ} {F : Type*} [Field F] (T : FinTensor d F) :
    geometricRank T = if h : 2 ≤ d then geometricRankBox h T (boxBound T) else 0 := by
  rfl

/-- For $d \ge 2$, `geometricRank T` equals `geometricRankBox hd T n` for any box $n$ strictly
containing `T.support`. -/
theorem geometricRank_eq_geometricRankBox {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) {n : Fin d → ℕ} (hn : ∀ p ∈ T.support, ∀ i, p i < n i) :
    geometricRank T = geometricRankBox hd T n := by
  rw [geometricRank_def, dite_eq_left hd]
  exact geometricRankBox_eq_of_support_lt hd T (fun p hp i ↦ lt_boxBound_of_mem_support hp i) hn

end GeometricRankDef

/-! ### Natural Properties of Geometric Rank and Diagonal Tensor Witnesses -/

section NaturalProperties

/-- The geometric rank of the zero tensor is $0$. -/
@[simp, grind =]
theorem geometricRank_zero {d : ℕ} {F : Type*} [Field F] :
    geometricRank (0 : FinTensor d F) = 0 := by
  by_cases hd : 2 ≤ d
  · rw [geometricRank_def, dite_eq_left hd, geometricRankBox_eq_height]
    simp
  · rw [geometricRank_def, dite_eq_right hd]

/-- Every nonzero $d$-tensor ($d \ge 2$) has geometric rank at least $1$. -/
theorem one_le_geometricRank_of_ne_zero {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    {T : FinTensor d F} (hT : T ≠ 0) : 1 ≤ geometricRank T := by
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hT
  have hTp : T p ≠ 0 := Finsupp.mem_support_iff.mp hp
  let n := boxBound T
  obtain ⟨x₀, u, rfl⟩ := exists_boxTuple_eq hd n (fun j ↦ lt_boxBound_of_mem_support hp j)
  have hf : geometricRankPoly hd T n u ≠ 0 := geometricRankPoly_ne_zero_of_ne_zero hd x₀ u hTp
  have hNZD := mem_nonZeroDivisors_of_ne_zero hf
  have hSucc := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hNZD
  have hSpanLe : Ideal.span {geometricRankPoly hd T n u} ≤ geometricRankIdeal hd T n :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨u, rfl⟩))
  have hQuotLe :
      ringKrullDim
        (MvPolynomial (GeometricRankVar d n) (AlgebraicClosure F) ⧸ geometricRankIdeal hd T n) ≤
      ringKrullDim
        (MvPolynomial (GeometricRankVar d n) (AlgebraicClosure F) ⧸
          Ideal.span {geometricRankPoly hd T n u}) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hSpanLe)
  have hLe := (add_le_add hQuotLe le_rfl).trans hSucc
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card] at hLe
  obtain ⟨dim, _, hdim, hbox⟩ := ringKrullDim_quotient_geometricRankIdeal hd T n
  rw [hdim] at hLe
  have hdimNat : dim + 1 ≤ Fintype.card (GeometricRankVar d n) := by exact_mod_cast hLe
  rw [geometricRank_def, dite_eq_left hd, hbox]
  omega

/-- For $d \ge 2$, `geometricRank T = 0` if and only if `T = 0`. -/
@[simp]
theorem geometricRank_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) : geometricRank T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    have h1 := one_le_geometricRank_of_ne_zero hd hne
    omega
  · rintro rfl
    exact geometricRank_zero

private lemma ringKrullDim_quotient_le_sup_span_add_encard {K ι : Type*} [Field K] [Finite ι]
    {p : Ideal (MvPolynomial ι K)} [p.IsPrime]
    (hp_m₀ : p ≤ RingHom.ker (MvPolynomial.eval (0 : ι → K)))
    (s : Set (MvPolynomial ι K)) (hs_m₀ : s ⊆ RingHom.ker (MvPolynomial.eval (0 : ι → K))) :
    ringKrullDim (MvPolynomial ι K ⧸ p) ≤
      ringKrullDim (MvPolynomial ι K ⧸ (p ⊔ Ideal.span s)) + s.encard := by
  let A := MvPolynomial ι K
  let B := A ⧸ p
  have : IsDomain B := (Ideal.Quotient.isDomain_iff_prime p).mpr inferInstance
  have : Algebra.FiniteType K B := Algebra.FiniteType.quotient K p
  let ev : B →ₐ[K] K := Ideal.Quotient.liftₐ p (MvPolynomial.aeval (0 : ι → K)) fun f hf ↦ by
    simpa [RingHom.mem_ker] using hp_m₀ hf
  let M₀ : Ideal B := RingHom.ker ev.toRingHom
  have hM₀Max : M₀.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev.toRingHom fun c ↦
      ⟨algebraMap K B c, AlgHom.commutes ev c⟩
  have hM₀Ht : (M₀.height : WithBot ℕ∞) = ringKrullDim B :=
    TauCeti.height_eq_ringKrullDim_of_isMaximal K M₀
  let s' : Set B := Ideal.Quotient.mk p '' s
  have hs' : s' ⊆ M₀ := by
    rintro _ ⟨f, hf, rfl⟩
    change Ideal.Quotient.lift p (MvPolynomial.aeval (0 : ι → K)).toRingHom
      (fun g hg ↦ by simpa [RingHom.mem_ker] using hp_m₀ hg) (Ideal.Quotient.mk p f) = 0
    rw [Ideal.Quotient.lift_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def]
    exact hs_m₀ hf
  have hKrull := Ideal.height_le_ringKrullDim_quotient_add_encard s' hs'
  have hSpanMap : Ideal.span s' = (Ideal.span s).map (Ideal.Quotient.mk p) := by
    rw [Ideal.map_span]
  have hQuotEq : ringKrullDim (B ⧸ Ideal.span s') = ringKrullDim (A ⧸ (p ⊔ Ideal.span s)) := by
    rw [hSpanMap]
    exact ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup p (Ideal.span s))
  rw [hM₀Ht, hQuotEq] at hKrull
  have hCard : (s'.encard : WithBot ℕ∞) ≤ s.encard :=
    WithBot.coe_le_coe.mpr (Set.encard_image_le _ _)
  exact hKrull.trans (add_le_add le_rfl hCard)

/-- **Sub-additivity of geometric rank** (Kopparty–Moshkovitz–Zuiddam, Lemma 4.4): for $d \ge 2$
and any $T, S \in (F^\infty)^{\otimes d}$, $\mathrm{GR}(T + S) \le \mathrm{GR}(T) +
  \mathrm{GR}(S)$. -/
theorem geometricRank_add_le {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T S : FinTensor d F) :
    geometricRank (T + S) ≤ geometricRank T + geometricRank S := by
  let n : Fin d → ℕ := fun i ↦ max (boxBound (T + S) i) (max (boxBound T i) (boxBound S i))
  have hnTS : ∀ p ∈ (T + S).support, ∀ i, p i < n i := fun p hp i ↦
    lt_of_lt_of_le (lt_boxBound_of_mem_support hp i) (le_max_left _ _)
  have hnT : ∀ p ∈ T.support, ∀ i, p i < n i := fun p hp i ↦
    lt_of_lt_of_le (lt_boxBound_of_mem_support hp i)
      ((le_max_left _ _).trans (le_max_right _ _))
  have hnS : ∀ p ∈ S.support, ∀ i, p i < n i := fun p hp i ↦
    lt_of_lt_of_le (lt_boxBound_of_mem_support hp i)
      ((le_max_right _ _).trans (le_max_right _ _))
  rw [geometricRank_eq_geometricRankBox hd (T + S) hnTS,
    geometricRank_eq_geometricRankBox hd T hnT,
    geometricRank_eq_geometricRankBox hd S hnS]
  let ι := GeometricRankVar d n
  let K := AlgebraicClosure F
  let A := MvPolynomial ι K
  let N := Fintype.card ι
  obtain ⟨d_T, hd_T_le, hd_T, hbox_T⟩ := ringKrullDim_quotient_geometricRankIdeal hd T n
  obtain ⟨d_S, hd_S_le, hd_S, hbox_S⟩ := ringKrullDim_quotient_geometricRankIdeal hd S n
  obtain ⟨d_TS, hd_TS_le, hd_TS, hbox_TS⟩ :=
    ringKrullDim_quotient_geometricRankIdeal hd (T + S) n
  obtain ⟨p, hp, hdim_p⟩ := exists_mem_minimalPrimes_ringKrullDim_quotient_eq hd_T
  obtain ⟨q, hq, hdim_q⟩ := exists_mem_minimalPrimes_ringKrullDim_quotient_eq hd_S
  have hp_prime : p.IsPrime := hp.1.1
  have hq_prime : q.IsPrime := hq.1.1
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule ι K) := MvPolynomial.gradedAlgebra
  have hp_hom := Ideal.IsHomogeneous.isHomogeneous_of_mem_minimalPrimes
    (geometricRankIdeal_isHomogeneous hd T n) hp
  have hq_hom := Ideal.IsHomogeneous.isHomogeneous_of_mem_minimalPrimes
    (geometricRankIdeal_isHomogeneous hd S n) hq
  have hp_m₀ := le_ker_eval_zero_of_isHomogeneous_of_isPrime hp_hom
  have hq_m₀ := le_ker_eval_zero_of_isHomogeneous_of_isPrime hq_hom
  let B₁ := A ⧸ p
  let B₂ := A ⧸ q
  have : IsDomain B₁ := (Ideal.Quotient.isDomain_iff_prime p).mpr hp_prime
  have : IsDomain B₂ := (Ideal.Quotient.isDomain_iff_prime q).mpr hq_prime
  have : Algebra.FiniteType K B₁ := Algebra.FiniteType.quotient K p
  have : Algebra.FiniteType K B₂ := Algebra.FiniteType.quotient K q
  have : IsNoetherianRing B₁ := Algebra.FiniteType.isNoetherianRing K B₁
  have : IsDomain (B₁ ⊗[K] B₂) := TauCeti.isDomain_tensorProduct_of_isAlgClosed B₁ B₂
  let surjTensor : MvPolynomial (ι ⊕ ι) K →ₐ[K] B₁ ⊗[K] B₂ :=
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K p) (Ideal.Quotient.mkₐ K q)).comp
      (mvPolySumEquivTensor K ι ι).toAlgHom
  have hSurjTensor : Function.Surjective surjTensor :=
    (Algebra.TensorProduct.map_surjective (Ideal.Quotient.mkₐ K p) (Ideal.Quotient.mkₐ K q)
      (Ideal.Quotient.mkₐ_surjective K p) (Ideal.Quotient.mkₐ_surjective K q)).comp
      (mvPolySumEquivTensor K ι ι).surjective
  have : Algebra.FiniteType K (B₁ ⊗[K] B₂) :=
    Algebra.FiniteType.of_surjective surjTensor hSurjTensor
  have : IsNoetherianRing (B₁ ⊗[K] B₂) := Algebra.FiniteType.isNoetherianRing K (B₁ ⊗[K] B₂)
  have hdimTensor : ringKrullDim (B₁ ⊗[K] B₂) = ringKrullDim B₁ + ringKrullDim B₂ :=
    TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType B₁ B₂
  rw [hdim_p, hdim_q] at hdimTensor
  let ev₁ : B₁ →ₐ[K] K := Ideal.Quotient.liftₐ p (MvPolynomial.aeval (0 : ι → K)) fun f hf ↦ by
    simpa [RingHom.mem_ker] using hp_m₀ hf
  let ev₂ : B₂ →ₐ[K] K := Ideal.Quotient.liftₐ q (MvPolynomial.aeval (0 : ι → K)) fun f hf ↦ by
    simpa [RingHom.mem_ker] using hq_m₀ hf
  let ev₁₂ : B₁ ⊗[K] B₂ →ₐ[K] K :=
    (Algebra.TensorProduct.lid K K).toAlgHom.comp (Algebra.TensorProduct.map ev₁ ev₂)
  let M₀₀ : Ideal (B₁ ⊗[K] B₂) := RingHom.ker ev₁₂.toRingHom
  have hM₀₀Max : M₀₀.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev₁₂.toRingHom fun c ↦
      ⟨algebraMap K (B₁ ⊗[K] B₂) c, AlgHom.commutes ev₁₂ c⟩
  have hM₀₀Ht : (M₀₀.height : WithBot ℕ∞) = ringKrullDim (B₁ ⊗[K] B₂) :=
    TauCeti.height_eq_ringKrullDim_of_isMaximal K M₀₀
  let gen : ι → B₁ ⊗[K] B₂ := fun a ↦
    Ideal.Quotient.mk p (MvPolynomial.X a) ⊗ₜ[K] (1 : B₂) -
      (1 : B₁) ⊗ₜ[K] Ideal.Quotient.mk q (MvPolynomial.X a)
  have hGenMem : Set.range gen ⊆ M₀₀ := by
    rintro _ ⟨a, rfl⟩
    change ev₁₂ (gen a) = 0
    have h1 : ev₁ (Ideal.Quotient.mk p (MvPolynomial.X a)) = 0 := MvPolynomial.aeval_X (0 : ι → K) a
    have h2 : ev₂ (Ideal.Quotient.mk q (MvPolynomial.X a)) = 0 := MvPolynomial.aeval_X (0 : ι → K) a
    simp [gen, ev₁₂, h1, h2]
  let J_Δ : Ideal (B₁ ⊗[K] B₂) := Ideal.span (Set.range gen)
  have hKrull := Ideal.height_le_ringKrullDim_quotient_add_encard (Set.range gen) hGenMem
  have hCardGen : ((Set.range gen).encard : WithBot ℕ∞) ≤ N := by
    refine WithBot.coe_le_coe.mpr ?_
    rw [← Set.image_univ]
    exact (Set.encard_image_le gen Set.univ).trans (by simp [N])
  let ψ : A →ₐ[K] (B₁ ⊗[K] B₂) ⧸ J_Δ :=
    MvPolynomial.aeval fun a : ι ↦
      Ideal.Quotient.mk J_Δ (Ideal.Quotient.mk p (MvPolynomial.X a) ⊗ₜ[K] (1 : B₂))
  have hψ_left : ψ =
      (Ideal.Quotient.mkₐ K J_Δ).comp
        (Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ K p)) :=
    MvPolynomial.algHom_ext fun _ ↦ by simp [ψ]; rfl
  have hψ_right : ψ =
      (Ideal.Quotient.mkₐ K J_Δ).comp
        ((Algebra.TensorProduct.includeRight : B₂ →ₐ[K] B₁ ⊗[K] B₂).comp
          (Ideal.Quotient.mkₐ K q)) := by
    refine MvPolynomial.algHom_ext fun a ↦ ?_
    simp only [ψ, MvPolynomial.aeval_X, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Algebra.TensorProduct.includeRight_apply]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨a, rfl⟩)
  have hKerψ : p ⊔ q ≤ RingHom.ker ψ.toRingHom := by
    refine sup_le (fun f hf ↦ ?_) (fun g hg ↦ ?_)
    · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ_left]
      change Ideal.Quotient.mk J_Δ ((Ideal.Quotient.mk p f) ⊗ₜ[K] (1 : B₂)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, TensorProduct.zero_tmul, map_zero]
    · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ_right]
      change Ideal.Quotient.mk J_Δ ((1 : B₁) ⊗ₜ[K] (Ideal.Quotient.mk q g)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg, TensorProduct.tmul_zero, map_zero]
  have hSurjψ : Function.Surjective ψ := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      induction w using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b₁
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b₂
        refine ⟨f * g, ?_⟩
        rw [map_mul]
        have hf : ψ f = Ideal.Quotient.mk J_Δ (Ideal.Quotient.mk p f ⊗ₜ[K] (1 : B₂)) := by
          rw [hψ_left]
          rfl
        have hg : ψ g = Ideal.Quotient.mk J_Δ ((1 : B₁) ⊗ₜ[K] Ideal.Quotient.mk q g) := by
          rw [hψ_right]
          rfl
        rw [hf, hg]
        rw [← RingHom.map_mul (Ideal.Quotient.mk J_Δ)]
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rfl
      | add w₁ w₂ hw₁ hw₂ =>
        obtain ⟨f₁, hf₁⟩ := hw₁
        obtain ⟨f₂, hf₂⟩ := hw₂
        exact ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂]; rfl⟩
  let φ : A ⧸ (p ⊔ q) →+* (B₁ ⊗[K] B₂) ⧸ J_Δ :=
    Ideal.Quotient.lift (p ⊔ q) ψ.toRingHom hKerψ
  have hSurjφ : Function.Surjective φ :=
    Ideal.Quotient.lift_surjective_of_surjective (p ⊔ q) hKerψ hSurjψ
  have hDimLe1 : ringKrullDim ((B₁ ⊗[K] B₂) ⧸ J_Δ) ≤ ringKrullDim (A ⧸ (p ⊔ q)) :=
    ringKrullDim_le_of_surjective φ hSurjφ
  have hIdealLe : geometricRankIdeal hd (T + S) n ≤ p ⊔ q :=
    (geometricRankIdeal_add_le hd T S n).trans
      (sup_le (hp.1.2.trans le_sup_left) (hq.1.2.trans le_sup_right))
  have hDimLe2 : ringKrullDim (A ⧸ (p ⊔ q)) ≤ ringKrullDim (A ⧸ geometricRankIdeal hd (T + S) n) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIdealLe)
  have hChain : ((d_T : WithBot ℕ∞) + d_S) ≤ (d_TS : WithBot ℕ∞) + N := by
    calc (d_T : WithBot ℕ∞) + d_S
      _ = ringKrullDim (B₁ ⊗[K] B₂) := hdimTensor.symm
      _ = (M₀₀.height : WithBot ℕ∞) := hM₀₀Ht.symm
      _ ≤ ringKrullDim ((B₁ ⊗[K] B₂) ⧸ J_Δ) + (Set.range gen).encard := hKrull
      _ ≤ ringKrullDim (A ⧸ geometricRankIdeal hd (T + S) n) + N :=
        add_le_add (hDimLe1.trans hDimLe2) hCardGen
      _ = (d_TS : WithBot ℕ∞) + N := by rw [hd_TS]
  have hNat : d_T + d_S ≤ d_TS + N := by exact_mod_cast hChain
  rw [hbox_TS, hbox_T, hbox_S]
  dsimp only [N, ι] at hNat ⊢
  omega

/-- **Monotonicity of geometric rank under coordinate restrictions** (Kopparty–Moshkovitz–Zuiddam,
Lemma 4.2): for $d \ge 2$ and any coordinate subsets $I_i \subseteq \mathbb{N}$,
$\mathrm{GR}(T|_{I_1 \times \cdots \times I_d}) \le \mathrm{GR}(T)$. -/
theorem geometricRank_restrict_le {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (I : Fin d → Set ℕ) :
    geometricRank (restrict T I) ≤ geometricRank T := by
  classical
  let n : Fin d → ℕ := fun i ↦ max (boxBound T i) (boxBound (restrict T I) i)
  have hnT : ∀ p ∈ T.support, ∀ i, p i < n i := fun p hp i ↦
    lt_of_lt_of_le (lt_boxBound_of_mem_support hp i) (le_max_left _ _)
  have hnR : ∀ p ∈ (restrict T I).support, ∀ i, p i < n i := fun p hp i ↦
    lt_of_lt_of_le (lt_boxBound_of_mem_support hp i) (le_max_right _ _)
  rw [geometricRank_eq_geometricRankBox hd (restrict T I) hnR,
    geometricRank_eq_geometricRankBox hd T hnT]
  let ι := GeometricRankVar d n
  let K := AlgebraicClosure F
  let A := MvPolynomial ι K
  obtain ⟨d_T, hd_T_le, hd_T, hbox_T⟩ := ringKrullDim_quotient_geometricRankIdeal hd T n
  obtain ⟨d_R, hd_R_le, hd_R, hbox_R⟩ :=
    ringKrullDim_quotient_geometricRankIdeal hd (restrict T I) n
  let D : Finset ι := Finset.univ.filter (fun v : ι ↦ v.2.1 ∉ I ⟨v.1.1, by omega⟩)
  let ι₀ := {v : ι // v ∉ D}
  let A₀ := MvPolynomial ι₀ K
  let e : ι ≃ ι₀ ⊕ D :=
    { toFun := fun v ↦ if hv : v ∈ D then Sum.inr ⟨v, hv⟩ else Sum.inl ⟨v, hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ D <;> simp [hv]
      right_inv := fun
        | Sum.inl ⟨v, hv⟩ => by simp [hv]
        | Sum.inr ⟨v, hv⟩ => by simp [hv] }
  let poly₀ : Fin (n ⟨d - 1, by omega⟩) → A₀ := fun u ↦
    ∑ x : (∀ i : Fin (d - 1), Fin (n ⟨i.1, by omega⟩)),
      MvPolynomial.C (algebraMap F K (restrict T I (boxTuple hd n x u))) *
        ∏ i : Fin (d - 1), if h : ⟨i, x i⟩ ∈ D then 0 else MvPolynomial.X ⟨⟨i, x i⟩, h⟩
  let I₀ : Ideal A₀ := Ideal.span (Set.range poly₀)
  have hRenamePoly₀ : ∀ u,
      MvPolynomial.rename (Subtype.val : ι₀ → ι) (poly₀ u) =
        geometricRankPoly hd (restrict T I) n u := by
    intro u
    rw [geometricRankPoly_eq_sum_boxTuple]
    simp only [poly₀, map_sum, map_mul, MvPolynomial.rename_C, map_prod]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxAll : ∀ i : Fin (d - 1), (x i).1 ∈ I ⟨i.1, by omega⟩
    · congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hNotD : (⟨i, x i⟩ : ι) ∉ D := by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        exact hxAll i
      simp [hNotD]
    · push Not at hxAll
      obtain ⟨i₀, hi₀⟩ := hxAll
      have hNotAll : ¬ ∀ j : Fin d, boxTuple hd n x u j ∈ I j := fun hAll ↦
        hi₀ (by simpa [boxTuple_init] using hAll ⟨i₀.1, by omega⟩)
      have hResZero : restrict T I (boxTuple hd n x u) = 0 := by
        rw [restrict_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hNotAll)]
      simp [hResZero]
  have hMapEq :
      (geometricRankIdeal hd (restrict T I) n).map
        (MvPolynomial.rename e : A →ₐ[K] MvPolynomial (ι₀ ⊕ D) K) =
      I₀.map (MvPolynomial.rename Sum.inl : A₀ →ₐ[K] MvPolynomial (ι₀ ⊕ D) K) := by
    rw [geometricRankIdeal_def, Ideal.map_span, Ideal.map_span]
    have hComp : (MvPolynomial.rename Sum.inl : A₀ →ₐ[K] MvPolynomial (ι₀ ⊕ D) K) =
        (MvPolynomial.rename e : A →ₐ[K] MvPolynomial (ι₀ ⊕ D) K).comp
          (MvPolynomial.rename (Subtype.val : ι₀ → ι)) := by
      refine MvPolynomial.algHom_ext fun v₀ ↦ ?_
      simp [e, v₀.2]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [← hRenamePoly₀ u, ← AlgHom.comp_apply, ← hComp]
      exact Ideal.subset_span ⟨poly₀ u, ⟨u, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [hComp, AlgHom.comp_apply, hRenamePoly₀ u]
      exact Ideal.subset_span ⟨geometricRankPoly hd (restrict T I) n u, ⟨u, rfl⟩, rfl⟩
  have hDimSplit := ringKrullDim_quotient_eq_add_of_equiv_sum e
    I₀ (geometricRankIdeal hd (restrict T I) n) hMapEq
  let genD : D → A := fun v ↦ MvPolynomial.X v.1
  let J_D : Ideal A := Ideal.span (Set.range genD)
  have hResIdealLe :
      geometricRankIdeal hd (restrict T I) n ≤ geometricRankIdeal hd T n ⊔ J_D := by
    rw [geometricRankIdeal_def, Ideal.span_le]
    rintro _ ⟨u, rfl⟩
    by_cases hu : u.1 ∈ I ⟨d - 1, by omega⟩
    · have hDiff : geometricRankPoly hd T n u - geometricRankPoly hd (restrict T I) n u ∈ J_D := by
        rw [geometricRankPoly_eq_sum_boxTuple, geometricRankPoly_eq_sum_boxTuple,
          ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem J_D fun x _ ↦ ?_
        rw [← sub_mul]
        by_cases hxAll : ∀ i : Fin (d - 1), (x i).1 ∈ I ⟨i.1, by omega⟩
        · have hAll : ∀ j : Fin d, boxTuple hd n x u j ∈ I j := fun j ↦ by
            by_cases hj : j.1 < d - 1
            · simp only [boxTuple, hj, ↓reduceDIte]
              exact hxAll ⟨j.1, hj⟩
            · obtain ⟨jv, hjlt⟩ := j
              have hjv : jv = d - 1 := by dsimp only at hj; omega
              subst hjv
              simp only [boxTuple, lt_irrefl, ↓reduceDIte]
              exact hu
          have hEq : restrict T I (boxTuple hd n x u) = T (boxTuple hd n x u) := by
            rw [restrict_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hAll h)]
          simp [hEq]
        · push Not at hxAll
          obtain ⟨i₀, hi₀⟩ := hxAll
          have hi₀D : (⟨i₀, x i₀⟩ : ι) ∈ D := by
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hi₀
          have hXMem : MvPolynomial.X (⟨i₀, x i₀⟩ : ι) ∈ J_D :=
            Ideal.subset_span ⟨⟨⟨i₀, x i₀⟩, hi₀D⟩, rfl⟩
          have hProdMem : (∏ i : Fin (d - 1), (MvPolynomial.X ⟨i, x i⟩ : A)) ∈ J_D := by
            rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (MvPolynomial.X ⟨i, x i⟩ : A))
              (Finset.mem_univ i₀)]
            exact Ideal.mul_mem_right _ J_D hXMem
          exact Ideal.mul_mem_left J_D _ hProdMem
      have hSub : geometricRankPoly hd (restrict T I) n u =
          geometricRankPoly hd T n u -
            (geometricRankPoly hd T n u - geometricRankPoly hd (restrict T I) n u) := by
        ring
      rw [hSub]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨u, rfl⟩))
        (Ideal.mem_sup_right hDiff)
    · have hZero : geometricRankPoly hd (restrict T I) n u = 0 := by
        rw [geometricRankPoly_eq_sum_boxTuple]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hNotAll : ¬ ∀ j : Fin d, boxTuple hd n x u j ∈ I j := fun hAll ↦
          hu (by simpa [boxTuple_last] using hAll ⟨d - 1, by omega⟩)
        have hResZero : restrict T I (boxTuple hd n x u) = 0 := by
          rw [restrict_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hNotAll)]
        rw [hResZero, map_zero, MvPolynomial.C_0, zero_mul]
      rw [hZero]
      exact Ideal.zero_mem _
  let J_tot := geometricRankIdeal hd (restrict T I) n ⊔ J_D
  let π : A₀ →ₐ[K] A ⧸ J_tot :=
    MvPolynomial.aeval fun v₀ : ι₀ ↦ Ideal.Quotient.mk J_tot (MvPolynomial.X v₀.1)
  have hπ_eq : ∀ f : A₀,
      π f = Ideal.Quotient.mk J_tot (MvPolynomial.rename (Subtype.val : ι₀ → ι) f) := by
    let f₁ : A₀ →ₐ[K] A ⧸ J_tot := π
    let f₂ : A₀ →ₐ[K] A ⧸ J_tot :=
      (Ideal.Quotient.mkₐ K J_tot).comp (MvPolynomial.rename (Subtype.val : ι₀ → ι))
    have hf : f₁ = f₂ := MvPolynomial.algHom_ext fun v₀ ↦ by simp [f₁, f₂, π]
    exact DFunLike.congr_fun hf
  have hKerπ : I₀ ≤ RingHom.ker π.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨u, rfl⟩
    change π (poly₀ u) = 0
    rw [hπ_eq (poly₀ u), hRenamePoly₀ u, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨u, rfl⟩)
  have hSurjπ : Function.Surjective π := by
    have hMemRange : ∀ f : A, Ideal.Quotient.mkₐ K J_tot f ∈ π.range := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c =>
        refine ⟨MvPolynomial.C c, ?_⟩
        change π (algebraMap K A₀ c) = Ideal.Quotient.mkₐ K J_tot (algebraMap K A c)
        rw [AlgHom.commutes, AlgHom.commutes]
      | add f g hf hg =>
        rw [map_add]
        exact Subalgebra.add_mem _ hf hg
      | mul_X f v hf =>
        rw [map_mul]
        refine Subalgebra.mul_mem _ hf ?_
        by_cases hv : v ∈ D
        · refine ⟨0, ?_⟩
          rw [map_zero]
          symm
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨⟨v, hv⟩, rfl⟩)
        · refine ⟨MvPolynomial.X ⟨v, hv⟩, ?_⟩
          change π (MvPolynomial.X ⟨v, hv⟩) = Ideal.Quotient.mk J_tot (MvPolynomial.X v)
          rw [MvPolynomial.aeval_X]
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hMemRange f
  let φ : A₀ ⧸ I₀ →+* A ⧸ J_tot := Ideal.Quotient.lift I₀ π.toRingHom hKerπ
  have hDimA₀ : ringKrullDim (A ⧸ J_tot) ≤ ringKrullDim (A₀ ⧸ I₀) :=
    ringKrullDim_le_of_surjective φ
      (Ideal.Quotient.lift_surjective_of_surjective I₀ hKerπ hSurjπ)
  obtain ⟨p, hp, hdim_p⟩ := exists_mem_minimalPrimes_ringKrullDim_quotient_eq hd_T
  have hp_prime : p.IsPrime := hp.1.1
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule ι K) := MvPolynomial.gradedAlgebra
  have hp_hom := Ideal.IsHomogeneous.isHomogeneous_of_mem_minimalPrimes
    (geometricRankIdeal_isHomogeneous hd T n) hp
  have hp_m₀ := le_ker_eval_zero_of_isHomogeneous_of_isPrime hp_hom
  have hGenD_m₀ : Set.range genD ⊆ RingHom.ker (MvPolynomial.eval (0 : ι → K)) := by
    rintro _ ⟨v, rfl⟩
    change MvPolynomial.eval (0 : ι → K) (genD v) = 0
    simp [genD]
  have hHeightBound := ringKrullDim_quotient_le_sup_span_add_encard hp_m₀ (Set.range genD) hGenD_m₀
  have hSupLe : J_tot ≤ p ⊔ J_D :=
    sup_le (hResIdealLe.trans (sup_le (hp.1.2.trans le_sup_left) le_sup_right)) le_sup_right
  have hDimSupLe : ringKrullDim (A ⧸ (p ⊔ J_D)) ≤ ringKrullDim (A ⧸ J_tot) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hSupLe)
  have hCardD : ((Set.range genD).encard : WithBot ℕ∞) ≤ Nat.card D := by
    refine WithBot.coe_le_coe.mpr ?_
    rw [← Set.image_univ]
    exact (Set.encard_image_le genD Set.univ).trans (by simp)
  have hChain : (d_T : WithBot ℕ∞) ≤ d_R := by
    calc (d_T : WithBot ℕ∞)
      _ = ringKrullDim (A ⧸ p) := hdim_p.symm
      _ ≤ ringKrullDim (A ⧸ (p ⊔ J_D)) + (Set.range genD).encard := hHeightBound
      _ ≤ ringKrullDim (A₀ ⧸ I₀) + Nat.card D :=
        add_le_add (hDimSupLe.trans hDimA₀) hCardD
      _ = Nat.card D + ringKrullDim (A₀ ⧸ I₀) := add_comm _ _
      _ = ringKrullDim (A ⧸ geometricRankIdeal hd (restrict T I) n) := hDimSplit.symm
      _ = d_R := hd_R
  have hNat : d_T ≤ d_R := by exact_mod_cast hChain
  rw [hbox_R, hbox_T]
  omega

/-- **Slice rank bound**: for $d \ge 2$, every mode slice `slice T i u` has geometric rank at
most $1$. -/
theorem geometricRank_slice_le_one {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (i : Fin d) (u : ℕ) :
    geometricRank (slice T i u) ≤ 1 := by
  let n : Fin d → ℕ := fun j ↦ max (boxBound (slice T i u) j) (u + 1)
  have hn : ∀ p ∈ (slice T i u).support, ∀ j, p j < n j := fun p hp j ↦
    lt_of_lt_of_le (lt_boxBound_of_mem_support hp j) (le_max_left _ _)
  have huLt : u < n i := lt_of_lt_of_le (Nat.lt_succ_self u) (le_max_right _ _)
  rw [geometricRank_eq_geometricRankBox hd (slice T i u) hn]
  let ι := GeometricRankVar d n
  let K := AlgebraicClosure F
  let A := MvPolynomial ι K
  let m₀ : Ideal A := RingHom.ker (MvPolynomial.eval (0 : ι → K))
  have hm₀Max : m₀.IsMaximal := ker_eval_isMaximal (0 : ι → K)
  have hm₀Ht : m₀.height = Fintype.card ι := by
    rw [MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_eq_fintype_card]
  obtain ⟨dim, _, hdim, hbox⟩ := ringKrullDim_quotient_geometricRankIdeal hd (slice T i u) n
  have hSingle : ∃ g : A, geometricRankIdeal hd (slice T i u) n ≤ Ideal.span {g} ∧ g ∈ m₀ := by
    by_cases hi : i.1 < d - 1
    · let i' : Fin (d - 1) := ⟨i.1, hi⟩
      have huLt' : u < n ⟨i'.1, by omega⟩ := huLt
      let u₀ : Fin (n ⟨i'.1, by omega⟩) := ⟨u, huLt'⟩
      refine ⟨MvPolynomial.X ⟨i', u₀⟩, ?_,
        by rw [RingHom.mem_ker, MvPolynomial.eval_X, Pi.zero_apply]⟩
      rw [geometricRankIdeal_def, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      rw [geometricRankPoly_eq_sum_boxTuple]
      refine Ideal.sum_mem _ fun x _ ↦ ?_
      by_cases hx : x i' = u₀
      · have hXMem : (MvPolynomial.X ⟨i', x i'⟩ : A) ∈ Ideal.span {MvPolynomial.X ⟨i', u₀⟩} := by
          rw [hx]
          exact Ideal.subset_span (Set.mem_singleton _)
        have hProdMem : (∏ j : Fin (d - 1), (MvPolynomial.X ⟨j, x j⟩ : A)) ∈
            Ideal.span {MvPolynomial.X ⟨i', u₀⟩} := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (MvPolynomial.X ⟨j, x j⟩ : A))
            (Finset.mem_univ i')]
          exact Ideal.mul_mem_right _ _ hXMem
        exact Ideal.mul_mem_left _ _ hProdMem
      · have hne : (boxTuple hd n x v) i ≠ u := by
          have hiEq : i = ⟨i'.1, by omega⟩ := Fin.ext rfl
          rw [hiEq, boxTuple_init]
          exact fun hVal ↦ hx (Fin.ext hVal)
        have hSliceZero : slice T i u (boxTuple hd n x v) = 0 := by
          rw [slice_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        rw [hSliceZero, map_zero, MvPolynomial.C_0, zero_mul]
        exact Ideal.zero_mem _
    · obtain ⟨iv, hilt⟩ := i
      have hiv : iv = d - 1 := by dsimp only at hi; omega
      subst hiv
      let u₀ : Fin (n ⟨d - 1, by omega⟩) := ⟨u, huLt⟩
      refine ⟨geometricRankPoly hd (slice T ⟨d - 1, hilt⟩ u) n u₀, ?_,
        eval_zero_geometricRankPoly hd (slice T ⟨d - 1, hilt⟩ u) n u₀⟩
      rw [geometricRankIdeal_def, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      by_cases hv : v = u₀
      · subst hv
        exact Ideal.subset_span (Set.mem_singleton _)
      · have hZero : geometricRankPoly hd (slice T ⟨d - 1, hilt⟩ u) n v = 0 := by
          rw [geometricRankPoly_eq_sum_boxTuple]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hne : (boxTuple hd n x v) ⟨d - 1, hilt⟩ ≠ u := by
            have hEq : (⟨d - 1, hilt⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext rfl
            rw [hEq, boxTuple_last]
            exact fun hVal ↦ hv (Fin.ext hVal)
          have hSliceZero : slice T ⟨d - 1, hilt⟩ u (boxTuple hd n x v) = 0 := by
            rw [slice_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          rw [hSliceZero, map_zero, MvPolynomial.C_0, zero_mul]
        rw [hZero]
        exact Ideal.zero_mem _
  obtain ⟨g, hgLe, hgm₀⟩ := hSingle
  have hKrull := Ideal.height_le_ringKrullDim_quotient_add_one hgm₀
  have hQuotLe : ringKrullDim (A ⧸ Ideal.span {g}) ≤
      ringKrullDim (A ⧸ geometricRankIdeal hd (slice T i u) n) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hgLe)
  have hCardLe : (m₀.height : WithBot ℕ∞) ≤ (dim : WithBot ℕ∞) + 1 := by
    rw [← hdim]
    exact hKrull.trans (add_le_add hQuotLe le_rfl)
  rw [hm₀Ht] at hCardLe
  have hNat : Fintype.card ι ≤ dim + 1 := by exact_mod_cast hCardLe
  rw [hbox]
  dsimp only [ι] at hNat
  omega

/-- **Restriction Lipschitz property** for geometric rank ($d \ge 2$): for any finite subsets
$I_i \subseteq J_i \subset \mathbb{N}$,
$\mathrm{GR}(T|_{J_1 \times \cdots \times J_d}) \le
\mathrm{GR}(T|_{I_1 \times \cdots \times I_d}) + \sum_{i=1}^d |J_i \setminus I_i|$. -/
theorem geometricRank_restrict_lipschitz {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (T : FinTensor d F) (I J : Fin d → Finset ℕ) (hIJ : ∀ i, I i ⊆ J i) :
    (geometricRank (restrict T (fun i ↦ (J i : Set ℕ))) : ℝ) ≤
      (geometricRank (restrict T (fun i ↦ (I i : Set ℕ))) : ℝ) +
        ∑ i : Fin d, ((J i \ I i).card : ℝ) :=
  restrict_lipschitz_of_subadd_of_slice_le_one (fun X ↦ (geometricRank X : ℝ))
    (fun X Y ↦ by exact_mod_cast geometricRank_add_le hd X Y)
    (fun X i u ↦ by exact_mod_cast geometricRank_slice_le_one hd X i u) T I J hIJ

/-- For any field $F$ and $n \in \mathbb{N}$, the $2$-dimensional diagonal tensor
`diagFinTensor 2 n F` has geometric rank $n$. -/
theorem geometricRank_diagFinTensor_two {F : Type*} [Field F] (n : ℕ) :
    geometricRank (diagFinTensor 2 n F) = n := by
  have hd : 2 ≤ 2 := le_rfl
  let box : Fin 2 → ℕ := fun _ ↦ n
  have hSup : ∀ p ∈ (diagFinTensor 2 n F).support, ∀ i : Fin 2, p i < box i := fun p hp i ↦ by
    by_contra hNot
    have hZero : diagFinTensor 2 n F p = 0 := by
      rw [diagFinTensor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd (h.1 i) hNot)]
    exact absurd hZero (Finsupp.mem_support_iff.mp hp)
  rw [geometricRank_eq_geometricRankBox hd (diagFinTensor 2 n F) hSup, geometricRankBox_def]
  let ι := GeometricRankVar 2 box
  let K := AlgebraicClosure F
  let I := geometricRankIdeal hd (diagFinTensor 2 n F) box
  have hIdealEq : I = RingHom.ker (MvPolynomial.eval (0 : ι → K)) := by
    refine le_antisymm (geometricRankIdeal_le_ker_eval_zero hd (diagFinTensor 2 n F) box) ?_
    have hXMem : ∀ v : ι, MvPolynomial.X v ∈ I := by
      intro v
      obtain ⟨v₁, v₂⟩ := v
      have hv₁ : v₁ = ⟨0, by omega⟩ := Fin.ext (by have := v₁.isLt; omega)
      subst hv₁
      let u : Fin (box ⟨1, by omega⟩) := ⟨v₂.1, v₂.2⟩
      have hPolyEq : geometricRankPoly hd (diagFinTensor 2 n F) box u =
          MvPolynomial.X (⟨⟨0, by omega⟩, v₂⟩ : ι) := by
        rw [geometricRankPoly_eq_sum_boxTuple]
        let x₀ : ∀ i : Fin (2 - 1), Fin (box ⟨i.1, by omega⟩) := fun _ ↦ ⟨u.1, u.2⟩
        rw [Finset.sum_eq_single x₀]
        · have hDiag : diagFinTensor 2 n F (boxTuple hd box x₀ u) = 1 := by
            rw [diagFinTensor_apply]
            refine ite_eq_left_iff.mpr (fun hNot ↦ absurd ⟨boxTuple_lt hd box x₀ u,
              fun i j ↦ ?_⟩ hNot)
            fin_cases i <;> fin_cases j <;> rfl
          rw [hDiag, map_one, MvPolynomial.C_1, one_mul, Fin.prod_univ_one]
          rfl
        · intro x _ hx
          have hx0 : (x ⟨0, by omega⟩).1 ≠ u.1 := by
            intro hVal
            apply hx
            ext i
            have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
            subst hi
            exact hVal
          have hDiag : diagFinTensor 2 n F (boxTuple hd box x u) = 0 := by
            rw [diagFinTensor_apply]
            refine ite_eq_right_iff.mpr (fun h ↦ absurd (h.2 0 1) ?_)
            have h0 : boxTuple hd box x u 0 = (x ⟨0, by omega⟩).1 := rfl
            have h1 : boxTuple hd box x u 1 = u.1 := rfl
            rw [h0, h1]
            exact hx0
          rw [hDiag, map_zero, MvPolynomial.C_0, zero_mul]
        · intro hAbs
          exact absurd (Finset.mem_univ x₀) hAbs
      rw [← hPolyEq]
      exact Ideal.subset_span ⟨u, rfl⟩
    intro f hf
    rw [RingHom.mem_ker] at hf
    let g₁ : MvPolynomial ι K →+* MvPolynomial ι K ⧸ I := Ideal.Quotient.mk I
    let g₂ : MvPolynomial ι K →+* MvPolynomial ι K ⧸ I :=
      (Ideal.Quotient.mk I).comp (MvPolynomial.C.comp (MvPolynomial.eval (0 : ι → K)))
    have hg : g₁ = g₂ := MvPolynomial.ringHom_ext (fun c ↦ by simp [g₁, g₂]) fun v ↦ by
      simp only [g₁, g₂, RingHom.comp_apply, MvPolynomial.eval_X, Pi.zero_apply, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hXMem v)
    have hgf := DFunLike.congr_fun hg f
    simp only [g₁, g₂, RingHom.comp_apply, hf, map_zero] at hgf
    exact Ideal.Quotient.eq_zero_iff_mem.mp hgf
  have hMax : I.IsMaximal := hIdealEq ▸ ker_eval_isMaximal (0 : ι → K)
  let _ : Field (MvPolynomial ι K ⧸ I) := Ideal.Quotient.field I
  have hDimZero : ringKrullDim (MvPolynomial ι K ⧸ I) = 0 :=
    @ringKrullDim_eq_zero_of_field (MvPolynomial ι K ⧸ I) (Ideal.Quotient.field I)
  have hCard : Fintype.card ι = n := by simp [ι, box]
  rw [show geometricRankIdeal hd (diagFinTensor 2 n F) box = I from rfl, hDimZero, hCard]
  simp

/-- Non-degenerate witness: the $2 \times 2$ identity matrix over $\mathbb{Q}$ has geometric
rank $2$. -/
theorem geometricRank_diagFinTensor_two_two_rat :
    geometricRank (diagFinTensor 2 2 ℚ) = 2 :=
  geometricRank_diagFinTensor_two 2

/-- Non-degenerate witness: slicing the $2 \times 2$ identity matrix over $\mathbb{Q}$ drops its
geometric rank to $1$. -/
theorem geometricRank_slice_diagFinTensor_two_two_rat :
    geometricRank (slice (diagFinTensor 2 2 ℚ) 0 0) = 1 := by
  have hle : geometricRank (slice (diagFinTensor 2 2 ℚ) 0 0) ≤ 1 :=
    geometricRank_slice_le_one (by omega) (diagFinTensor 2 2 ℚ) 0 0
  have hne : slice (diagFinTensor 2 2 ℚ) 0 0 ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h ![0, 0]
    simp [slice_apply, diagFinTensor_apply] at h0
  have hge : 1 ≤ geometricRank (slice (diagFinTensor 2 2 ℚ) 0 0) :=
    one_le_geometricRank_of_ne_zero (by omega) hne
  omega

end NaturalProperties

end PaperLib.TensorRank

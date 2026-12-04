/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictSupport

/-!
# Multivariate Taylor Polynomial Jets, Zero-Constant Polynomial Spaces, and Norms

This module develops finite-dimensional polynomial spaces of bounded degree with vanishing constant
term, non-criticality via gradients and Fréchet derivatives at the origin, $\ell^\infty$ and
$\ell^2$ coefficient norms with norm equivalence, directional multilinear evaluations along
multiplicity tuples, and multivariate Taylor polynomial jets $\mathrm{T}_{x_0}(h, r, n)$ on
Euclidean space.

## Main declarations

* **Zero-constant polynomial spaces**: `MvPolynomial.zeroConstPolySubmodule`,
  `MvPolynomial.zeroConstPolySubmodule_def`, `MvPolynomial.mem_zeroConstPolySubmodule_iff`,
  `MvPolynomial.finrank_zeroConstPolySubmodule`, `MvPolynomial.zeroConstNonCritical`,
  `MvPolynomial.zeroConstNonCritical_def`, `MvPolynomial.mem_zeroConstNonCritical_iff`,
  `MvPolynomial.mem_zeroConstNonCritical_iff_fderiv`,
  `MvPolynomial.mem_zeroConstNonCritical_iff_gradient`,
  `MvPolynomial.mem_zeroConstNonCritical_iff_orderAt`.
* **Coefficient norms**: `MvPolynomial.coeffInfNorm`, `MvPolynomial.coeffInfNorm_def`,
  `MvPolynomial.coeffInfNorm_le_iff`, `MvPolynomial.coeffL2Norm`, `MvPolynomial.coeffL2Norm_def`,
  `MvPolynomial.coeffInfNorm_le_coeffL2Norm`,
  `MvPolynomial.coeffL2Norm_le_of_mem_restrictTotalDegree`,
  `MvPolynomial.coeffL2Norm_le_of_mem_zeroConstPolySubmodule`.
* **Directional multilinear evaluations**: `ContDiff.multiplicityVec`,
  `ContDiff.multiplicityVec_def`, `ContDiff.multiplicityVec_apply`,
  `ContDiff.symmMultilinearEval`, `ContDiff.symmMultilinearEval_def`,
  `ContDiff.symmMultilinearEval_eq_iteratedFDerivAlong`.
* **Multivariate Taylor polynomial jets**: `ContDiff.multiIndexIteratedPartial`,
  `ContDiff.multiIndexIteratedPartial_def`, `ContDiff.taylorPolyAt`, `ContDiff.taylorPolyAt_def`,
  `ContDiff.coeff_taylorPolyAt`, `ContDiff.taylorPolyAt_mem_zeroConstPolySubmodule`,
  `ContDiff.taylorPolyAt_mem_zeroConstNonCritical_iff`, `ContDiff.taylorPolyAt_eval_eq_self`,
  `ContDiff.taylorPolyAt_restrict_subspace`,
  `ContDiff.symmMultilinearEval_eq_factorial_mul_coeff_taylorPolyAt`.
* **Positive and negative witnesses** under standard Lean axioms.
-/

public section

noncomputable section

open Filter InnerProductSpace Set
open scoped ContDiff Gradient Nat NNReal RealInnerProductSpace Topology

/-! ### 1. Zero-Constant Polynomial Spaces and Non-Criticality -/

namespace MvPolynomial

section ZeroConstPoly

/-- The `R`-submodule of multivariate polynomials in `MvPolynomial σ R` of total degree at most `r`
with vanishing constant term (`coeff 0 = 0`). -/
def zeroConstPolySubmodule (σ R : Type*) [CommSemiring R] (r : ℕ) :
    Submodule R (MvPolynomial σ R) :=
  restrictTotalDegree σ R r ⊓ LinearMap.ker (aeval (0 : σ → R)).toLinearMap

/-- Definitional characterization of `MvPolynomial.zeroConstPolySubmodule`. -/
theorem zeroConstPolySubmodule_def (σ R : Type*) [CommSemiring R] (r : ℕ) :
    zeroConstPolySubmodule σ R r =
      restrictTotalDegree σ R r ⊓ LinearMap.ker (aeval (0 : σ → R)).toLinearMap := by rfl

private lemma aeval_zero_eq_coeff_zero {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) :
    aeval (0 : σ → R) p = p.coeff 0 := by
  rw [aeval_def, Algebra.algebraMap_self, eval₂_id, eval_zero, constantCoeff_eq]

/-- Membership in `zeroConstPolySubmodule σ R r` means `totalDegree ≤ r` and `coeff 0 = 0`. -/
@[simp]
theorem mem_zeroConstPolySubmodule_iff {σ R : Type*} [CommSemiring R] {r : ℕ}
    {p : MvPolynomial σ R} :
    p ∈ zeroConstPolySubmodule σ R r ↔ p.totalDegree ≤ r ∧ p.coeff 0 = 0 := by
  rw [zeroConstPolySubmodule_def, Submodule.mem_inf, mem_restrictTotalDegree, LinearMap.mem_ker,
    AlgHom.toLinearMap_apply, aeval_zero_eq_coeff_zero]

/-- `zeroConstPolySubmodule σ R r` equals the submodule supported on nonzero exponents of degree at
most `r`. -/
theorem zeroConstPolySubmodule_eq_restrictSupport (σ R : Type*) [CommSemiring R] (r : ℕ) :
    zeroConstPolySubmodule σ R r =
      restrictSupport R {s : σ →₀ ℕ | s ≠ 0 ∧ s.degree ≤ r} := by
  classical
  ext p
  rw [mem_zeroConstPolySubmodule_iff, mem_restrictSupport_iff, Set.subset_def]
  constructor
  · rintro ⟨hdeg, h0⟩ s hs
    exact ⟨fun hsz ↦ notMem_support_iff.mpr h0 (hsz ▸ hs), le_trans (Finset.le_sup hs) hdeg⟩
  · intro hs
    refine ⟨Finset.sup_le fun s hsp ↦ (hs s hsp).2, ?_⟩
    by_contra hne
    exact (hs 0 (mem_support_iff.mpr hne)).1 rfl

@[simp]
theorem zeroConstPolySubmodule_zero (σ R : Type*) [CommSemiring R] :
    zeroConstPolySubmodule σ R 0 = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [mem_zeroConstPolySubmodule_iff] at hp
  have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp.1)
  have h0 : p.coeff 0 = 0 := hp.2
  rw [hC] at h0 ⊢
  simp only [coeff_C, ite_true] at h0
  simp [h0]

section ImplicitVars

variable {σ R : Type*} [CommSemiring R]

/-- Characterization of `zeroConstPolySubmodule` via `MvPolynomial.constantCoeff`. -/
theorem mem_zeroConstPolySubmodule_iff_constantCoeff {r : ℕ} {p : MvPolynomial σ R} :
    p ∈ zeroConstPolySubmodule σ R r ↔ p.totalDegree ≤ r ∧ p.constantCoeff = 0 := by
  simp only [mem_zeroConstPolySubmodule_iff, constantCoeff_eq]

/-- Monotonicity of `zeroConstPolySubmodule` in the degree bound `r`. -/
theorem zeroConstPolySubmodule_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    zeroConstPolySubmodule σ R r₁ ≤ zeroConstPolySubmodule σ R r₂ := fun _ hp ↦ by
  rw [mem_zeroConstPolySubmodule_iff] at hp ⊢
  exact ⟨hp.1.trans h, hp.2⟩

theorem monomial_mem_zeroConstPolySubmodule {s : σ →₀ ℕ} {r : ℕ} (hs0 : s ≠ 0)
    (hsr : s.degree ≤ r) (a : R) :
    monomial s a ∈ zeroConstPolySubmodule σ R r := by
  classical
  rw [mem_zeroConstPolySubmodule_iff]
  exact ⟨(totalDegree_monomial_le s a).trans hsr, by simp [coeff_monomial, hs0]⟩

theorem X_mem_zeroConstPolySubmodule_iff [Nontrivial R] {i : σ} {r : ℕ} :
    (X i : MvPolynomial σ R) ∈ zeroConstPolySubmodule σ R r ↔ 1 ≤ r := by
  classical
  simp [mem_zeroConstPolySubmodule_iff, totalDegree_X, coeff_X]

instance instModuleFiniteZeroConstPolySubmodule [Finite σ] (r : ℕ) :
    Module.Finite R (zeroConstPolySubmodule σ R r) := by
  classical
  rw [zeroConstPolySubmodule_eq_restrictSupport]
  have hfinSet : ({s : σ →₀ ℕ | s ≠ 0 ∧ s.degree ≤ r}).Finite := by
    refine ((Set.Finite.pi' fun _ ↦ Set.finite_le_nat r).preimage
      DFunLike.coe_injective.injOn).subset fun s hs i ↦ ?_
    by_cases hsi : s i = 0
    · simp [hsi]
    · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hsi)).trans hs.2
  have : Finite {s : σ →₀ ℕ | s ≠ 0 ∧ s.degree ≤ r} := hfinSet.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport R _)

end ImplicitVars

private lemma finsupp_degree_eq_zero_iff {σ : Type*} (s : σ →₀ ℕ) : s.degree = 0 ↔ s = 0 := by
  refine ⟨fun hd ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hsi
  have hpos : 0 < s.degree := lt_of_lt_of_le (Nat.pos_of_ne_zero hsi)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hsi))
  omega

private lemma mem_Icc_biUnion_finsuppAntidiag_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (r : ℕ) (s : σ →₀ ℕ) :
    s ∈ (Finset.Icc 1 r).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·) ↔
      s ≠ 0 ∧ s.degree ≤ r := by
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_finsuppAntidiag',
    Finset.subset_univ, and_true]
  refine ⟨fun ⟨k, hk, hsum⟩ ↦ ⟨fun hsz ↦ by subst hsz; simp at hsum; omega, ?_⟩,
    fun ⟨hs0, hsr⟩ ↦ ⟨s.degree, ⟨?_, hsr⟩, rfl⟩⟩
  · change s.degree = k at hsum; omega
  · have hne0 : s.degree ≠ 0 := mt (finsupp_degree_eq_zero_iff s).mp hs0; omega

private lemma card_Icc_biUnion_finsuppAntidiag {σ : Type*} [Fintype σ] [DecidableEq σ] (r : ℕ) :
    ((Finset.Icc 1 r).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)).card =
      (r + Fintype.card σ).choose (Fintype.card σ) - 1 := by
  rw [Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
    have hsum := Nat.sum_range_multichoose r (Fintype.card σ)
    have hico : Finset.Ico (0 + 1) (r + 1) = Finset.Icc 1 r := by ext k; simp
    have hsplit : ∑ k ∈ Finset.range (r + 1), (Fintype.card σ).multichoose k =
        1 + ∑ k ∈ Finset.Icc 1 r, (Fintype.card σ).multichoose k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ r : 0 < r + 1),
        Nat.multichoose_zero_right, hico]
    omega
  · intro k _ l _ hkl
    refine Finset.disjoint_left.2 fun s hk hl ↦ hkl ?_
    rw [Finset.mem_finsuppAntidiag'] at hk hl
    exact hk.1.symm.trans hl.1

/-- Dimension formula for the zero-constant bounded-degree polynomial space. -/
theorem finrank_zeroConstPolySubmodule (σ R : Type*) [Fintype σ] [CommSemiring R]
    [StrongRankCondition R] (r : ℕ) :
    Module.finrank R (zeroConstPolySubmodule σ R r) =
      (r + Fintype.card σ).choose (Fintype.card σ) - 1 := by
  classical
  rw [zeroConstPolySubmodule_eq_restrictSupport,
    Module.finrank_eq_nat_card_basis (basisRestrictSupport R _)]
  have hset : {s : σ →₀ ℕ | s ≠ 0 ∧ s.degree ≤ r} =
      ↑((Finset.Icc 1 r).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)) := by
    ext s; simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_Icc_biUnion_finsuppAntidiag_iff]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_Icc_biUnion_finsuppAntidiag]

end ZeroConstPoly

section NonCritical

/-- The set $\mathcal{P}^\star(r, n)$ of real polynomials in `n` variables of total degree at most
`r`, with vanishing constant term and nonvanishing linear part at the origin. -/
def zeroConstNonCritical (n r : ℕ) : Set (MvPolynomial (Fin n) ℝ) :=
  {Q | Q ∈ zeroConstPolySubmodule (Fin n) ℝ r ∧ ∃ i : Fin n, Q.coeff (Finsupp.single i 1) ≠ 0}

/-- Definitional characterization of `MvPolynomial.zeroConstNonCritical`. -/
theorem zeroConstNonCritical_def (n r : ℕ) :
    zeroConstNonCritical n r =
      {Q | Q ∈ zeroConstPolySubmodule (Fin n) ℝ r ∧
        ∃ i : Fin n, Q.coeff (Finsupp.single i 1) ≠ 0} := by rfl

/-- Membership in `zeroConstNonCritical n r` unpacked into degree, constant, and linear terms. -/
@[simp]
theorem mem_zeroConstNonCritical_iff (n r : ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    Q ∈ zeroConstNonCritical n r ↔
      Q.totalDegree ≤ r ∧ Q.coeff 0 = 0 ∧ ∃ i : Fin n, Q.coeff (Finsupp.single i 1) ≠ 0 := by
  rw [zeroConstNonCritical_def, Set.mem_ofPred_eq, mem_zeroConstPolySubmodule_iff, and_assoc]

/-- Monotonicity of `zeroConstNonCritical` in the degree bound `r`. -/
theorem zeroConstNonCritical_mono {n r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    zeroConstNonCritical n r₁ ⊆ zeroConstNonCritical n r₂ := fun _ hQ ↦ by
  rw [zeroConstNonCritical_def, Set.mem_ofPred_eq] at hQ ⊢
  exact ⟨zeroConstPolySubmodule_mono h hQ.1, hQ.2⟩

private lemma eval_zero_pderiv_eq_coeff_single {σ : Type*} (Q : MvPolynomial σ ℝ) (i : σ) :
    eval (0 : σ → ℝ) (pderiv i Q) = Q.coeff (Finsupp.single i 1) := by
  rw [eval_zero, constantCoeff_eq, coeff_pderiv]; simp

/-- The Fréchet derivative of `fun x : Fin n → ℝ ↦ eval x Q` at `0` is nonzero iff `Q` has a
nonzero degree-`1` coefficient. -/
theorem fderiv_eval_zero_ne_zero_iff (n : ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    fderiv ℝ (fun x : Fin n → ℝ ↦ eval x Q) 0 ≠ 0 ↔
      ∃ i : Fin n, Q.coeff (Finsupp.single i 1) ≠ 0 := by
  rw [(Q.hasFDerivAt_eval (0 : Fin n → ℝ)).fderiv]
  constructor
  · intro hne; by_contra hzero; push Not at hzero; apply hne; ext v
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [eval_zero_pderiv_eq_coeff_single, hzero j, zero_mul]
  · rintro ⟨i, hi⟩ heq; apply hi
    have h0 := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) heq
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h0
    rwa [eval_zero_pderiv_eq_coeff_single] at h0

/-- The Euclidean gradient of `fun x : EuclideanSpace ℝ (Fin n) ↦ eval x.ofLp Q` at `0` is
nonzero iff `Q` has a nonzero degree-`1` coefficient. -/
theorem gradient_eval_zero_ne_zero_iff (n : ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    ∇ (fun x : EuclideanSpace ℝ (Fin n) ↦ eval x.ofLp Q) 0 ≠ 0 ↔
      ∃ i : Fin n, Q.coeff (Finsupp.single i 1) ≠ 0 := by
  rw [ne_eq, TauCeti.gradient_eq_zero_iff]
  constructor
  · intro hne; by_contra hzero; push Not at hzero; apply hne; ext v
    rw [MvPolynomial.fderiv_eval_euclidean_apply Q 0 v, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hev : eval (0 : EuclideanSpace ℝ (Fin n)) (pderiv i Q) = Q.coeff (Finsupp.single i 1) := by
      simpa using eval_zero_pderiv_eq_coeff_single Q i
    rw [hev, hzero i, zero_mul]
  · rintro ⟨i, hi⟩ heq; apply hi
    have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single i 1)) heq
    rw [MvPolynomial.fderiv_eval_euclidean_single, zero_apply] at h0
    have hev : eval (0 : EuclideanSpace ℝ (Fin n)) (pderiv i Q) = Q.coeff (Finsupp.single i 1) := by
      simpa using eval_zero_pderiv_eq_coeff_single Q i
    rwa [hev] at h0

/-- Equivalence between `zeroConstNonCritical` and nonvanishing Fréchet derivative at `0`. -/
theorem mem_zeroConstNonCritical_iff_fderiv (n r : ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    Q ∈ zeroConstNonCritical n r ↔
      Q ∈ zeroConstPolySubmodule (Fin n) ℝ r ∧
        fderiv ℝ (fun x : Fin n → ℝ ↦ eval x Q) 0 ≠ 0 := by
  rw [zeroConstNonCritical_def, Set.mem_ofPred_eq, fderiv_eval_zero_ne_zero_iff]

/-- Equivalence between `zeroConstNonCritical` and nonvanishing Euclidean gradient at `0`. -/
theorem mem_zeroConstNonCritical_iff_gradient (n r : ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    Q ∈ zeroConstNonCritical n r ↔
      Q ∈ zeroConstPolySubmodule (Fin n) ℝ r ∧
        ∇ (fun x : EuclideanSpace ℝ (Fin n) ↦ eval x.ofLp Q) 0 ≠ 0 := by
  rw [zeroConstNonCritical_def, Set.mem_ofPred_eq, gradient_eval_zero_ne_zero_iff]

private lemma degree_eq_one_iff_exists_single {σ : Type*} (d : σ →₀ ℕ) :
    d.degree = 1 ↔ ∃ i : σ, d = Finsupp.single i 1 := by
  classical
  refine ⟨fun hd ↦ ?_, by rintro ⟨i, rfl⟩; simp⟩
  have hne : d ≠ 0 := fun hz ↦ by subst hz; simp at hd
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hdi : d i = 1 := le_antisymm (hd ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
  by_cases hij : j = i
  · subst hij; simp [hdi]
  · simp only [Finsupp.single_eq_of_ne hij]
    by_contra hne0
    have hj : j ∈ d.support := Finsupp.mem_support_iff.mpr hne0
    have hsum2 : d i + d j ≤ d.degree := calc
      d i + d j = ∑ x ∈ ({i, j} : Finset σ), d x := by rw [Finset.sum_pair (Ne.symm hij)]
      _ ≤ d.degree := Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨hi, by simp [hj]⟩)
    have hjpos : 1 ≤ d j := Nat.pos_of_ne_zero hne0; omega

/-- Equivalence between `zeroConstNonCritical n r` and having `totalDegree ≤ r` and
`orderAt 0 = 1`. -/
theorem mem_zeroConstNonCritical_iff_orderAt (n r : ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    Q ∈ zeroConstNonCritical n r ↔ Q.totalDegree ≤ r ∧ Q.orderAt 0 = 1 := by
  rw [mem_zeroConstNonCritical_iff, ← Nat.cast_one (R := ℕ∞), orderAt_eq_coe_iff]
  simp only [taylor_zero, Nat.lt_one_iff]
  constructor
  · rintro ⟨hdeg, h0, i, hi⟩
    refine ⟨hdeg, ⟨Finsupp.single i 1, hi, by simp⟩, fun d hd ↦ ?_⟩
    rw [(finsupp_degree_eq_zero_iff d).mp hd]; exact h0
  · rintro ⟨hdeg, ⟨d, hdnz, hd1⟩, hlt⟩
    obtain ⟨i, rfl⟩ := (degree_eq_one_iff_exists_single d).mp hd1
    exact ⟨hdeg, hlt 0 (by simp), i, hdnz⟩

end NonCritical

/-! ### 2. Coefficient $\ell^\infty$ and $\ell^2$ Norms on Multivariate Polynomials -/

section Norms

/-- The $\ell^\infty$ coefficient norm of a real multivariate polynomial. -/
def coeffInfNorm {σ : Type*} (p : MvPolynomial σ ℝ) : ℝ :=
  ((p.support.sup fun m ↦ ‖p.coeff m‖₊ : ℝ≥0) : ℝ)

/-- Definitional characterization of `MvPolynomial.coeffInfNorm`. -/
theorem coeffInfNorm_def {σ : Type*} (p : MvPolynomial σ ℝ) :
    coeffInfNorm p = ((p.support.sup fun m ↦ ‖p.coeff m‖₊ : ℝ≥0) : ℝ) := by rfl

theorem coeffInfNorm_nonneg {σ : Type*} (p : MvPolynomial σ ℝ) : 0 ≤ coeffInfNorm p := by
  rw [coeffInfNorm_def]; exact NNReal.coe_nonneg _

theorem abs_coeff_le_coeffInfNorm {σ : Type*} (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    |p.coeff m| ≤ coeffInfNorm p := by
  by_cases hm : m ∈ p.support
  · rw [coeffInfNorm_def]
    exact_mod_cast (Finset.le_sup (f := fun m ↦ ‖p.coeff m‖₊) hm)
  · rw [notMem_support_iff.mp hm, abs_zero]; exact coeffInfNorm_nonneg p

theorem coeffInfNorm_le_iff {σ : Type*} {p : MvPolynomial σ ℝ} {c : ℝ} :
    coeffInfNorm p ≤ c ↔ 0 ≤ c ∧ ∀ m : σ →₀ ℕ, |p.coeff m| ≤ c := by
  refine ⟨fun h ↦ ⟨(coeffInfNorm_nonneg p).trans h, fun m ↦
    (abs_coeff_le_coeffInfNorm p m).trans h⟩, fun ⟨hc, hm⟩ ↦ ?_⟩
  rw [coeffInfNorm_def]
  have hnn : (p.support.sup fun m ↦ ‖p.coeff m‖₊) ≤ Real.toNNReal c :=
    Finset.sup_le fun m _ ↦ NNReal.coe_le_coe.mp (by
      rw [coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal c hc]
      exact hm m)
  calc ((p.support.sup fun m ↦ ‖p.coeff m‖₊ : ℝ≥0) : ℝ)
      ≤ ((Real.toNNReal c : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hnn
    _ = c := Real.coe_toNNReal c hc

theorem coeffInfNorm_le_iff_of_nonneg {σ : Type*} {p : MvPolynomial σ ℝ} {c : ℝ} (hc : 0 ≤ c) :
    coeffInfNorm p ≤ c ↔ ∀ m ∈ p.support, |p.coeff m| ≤ c := by
  rw [coeffInfNorm_le_iff]
  refine ⟨fun h m _ ↦ h.2 m, fun h ↦ ⟨hc, fun m ↦ ?_⟩⟩
  by_cases hm : m ∈ p.support
  · exact h m hm
  · rw [notMem_support_iff.mp hm, abs_zero]; exact hc

@[simp]
theorem coeffInfNorm_zero {σ : Type*} : coeffInfNorm (0 : MvPolynomial σ ℝ) = 0 := by
  simp [coeffInfNorm_def]

@[simp]
theorem coeffInfNorm_neg {σ : Type*} (p : MvPolynomial σ ℝ) :
    coeffInfNorm (-p) = coeffInfNorm p := by
  simp [coeffInfNorm_def]

@[simp]
theorem coeffInfNorm_monomial {σ : Type*} (s : σ →₀ ℕ) (a : ℝ) :
    coeffInfNorm (monomial s a) = |a| := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  · rw [coeffInfNorm_def, support_monomial, ite_eq_right ha, Finset.sup_singleton,
      coe_nnNorm, Real.norm_eq_abs, coeff_monomial, ite_eq_left rfl]

theorem coeffInfNorm_add_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    coeffInfNorm (p + q) ≤ coeffInfNorm p + coeffInfNorm q := by
  rw [coeffInfNorm_le_iff]
  refine ⟨add_nonneg (coeffInfNorm_nonneg p) (coeffInfNorm_nonneg q), fun m ↦ ?_⟩
  have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  rw [hadd]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_coeff_le_coeffInfNorm p m) (abs_coeff_le_coeffInfNorm q m))

theorem coeffInfNorm_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    coeffInfNorm (p - q) ≤ coeffInfNorm p + coeffInfNorm q := by
  rw [sub_eq_add_neg]; simpa only [coeffInfNorm_neg] using coeffInfNorm_add_le p (-q)

@[simp]
theorem coeffInfNorm_smul {σ : Type*} (c : ℝ) (p : MvPolynomial σ ℝ) :
    coeffInfNorm (c • p) = |c| * coeffInfNorm p := by
  apply le_antisymm
  · rw [coeffInfNorm_le_iff]
    refine ⟨mul_nonneg (abs_nonneg c) (coeffInfNorm_nonneg p), fun m ↦ ?_⟩
    rw [coeff_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_coeff_le_coeffInfNorm p m) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, coeffInfNorm_le_iff]
      refine ⟨div_nonneg (coeffInfNorm_nonneg _) hpos.le, fun m ↦ ?_⟩
      rw [le_div_iff₀' hpos, ← abs_mul, ← smul_eq_mul, ← coeff_smul]
      exact abs_coeff_le_coeffInfNorm (c • p) m

@[simp]
theorem coeffInfNorm_eq_zero_iff {σ : Type*} (p : MvPolynomial σ ℝ) :
    coeffInfNorm p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ext _ _ fun m ↦ ?_, fun h ↦ h ▸ coeffInfNorm_zero⟩
  have hm : |p.coeff m| ≤ 0 := h ▸ abs_coeff_le_coeffInfNorm p m
  simp [abs_nonpos_iff.mp hm]

theorem coeffInfNorm_pos_iff {σ : Type*} (p : MvPolynomial σ ℝ) :
    0 < coeffInfNorm p ↔ p ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, coeffInfNorm_eq_zero_iff]; simp [coeffInfNorm_nonneg p]

/-- The Euclidean $\ell^2$ coefficient norm of a real multivariate polynomial. -/
def coeffL2Norm {σ : Type*} (p : MvPolynomial σ ℝ) : ℝ :=
  Real.sqrt (∑ m ∈ p.support, p.coeff m ^ 2)

/-- Definitional characterization of `MvPolynomial.coeffL2Norm`. -/
theorem coeffL2Norm_def {σ : Type*} (p : MvPolynomial σ ℝ) :
    coeffL2Norm p = Real.sqrt (∑ m ∈ p.support, p.coeff m ^ 2) := by rfl

theorem coeffL2Norm_nonneg {σ : Type*} (p : MvPolynomial σ ℝ) : 0 ≤ coeffL2Norm p := by
  rw [coeffL2Norm_def]; exact Real.sqrt_nonneg _

theorem coeffL2Norm_sq {σ : Type*} (p : MvPolynomial σ ℝ) :
    coeffL2Norm p ^ 2 = ∑ m ∈ p.support, p.coeff m ^ 2 := by
  rw [coeffL2Norm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

theorem abs_coeff_le_coeffL2Norm {σ : Type*} (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    |p.coeff m| ≤ coeffL2Norm p := by
  by_cases hm : m ∈ p.support
  · rw [← Real.sqrt_sq_eq_abs, coeffL2Norm_def]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hm)
  · rw [notMem_support_iff.mp hm, abs_zero]; exact coeffL2Norm_nonneg p

@[simp]
theorem coeffL2Norm_zero {σ : Type*} : coeffL2Norm (0 : MvPolynomial σ ℝ) = 0 := by
  simp [coeffL2Norm_def]

@[simp]
theorem coeffL2Norm_neg {σ : Type*} (p : MvPolynomial σ ℝ) :
    coeffL2Norm (-p) = coeffL2Norm p := by simp [coeffL2Norm_def]

@[simp]
theorem coeffL2Norm_smul {σ : Type*} (c : ℝ) (p : MvPolynomial σ ℝ) :
    coeffL2Norm (c • p) = |c| * coeffL2Norm p := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (c • p).support = p.support := by ext m; simp [hc]
    rw [coeffL2Norm_def, hsupp]
    simp_rw [coeff_smul, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, coeffL2Norm_def]

@[simp]
theorem coeffL2Norm_monomial {σ : Type*} (s : σ →₀ ℕ) (a : ℝ) :
    coeffL2Norm (monomial s a) = |a| := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  · rw [coeffL2Norm_def, support_monomial, ite_eq_right ha, Finset.sum_singleton]
    simp [Real.sqrt_sq_eq_abs]

private lemma coeffL2Norm_eq_norm_toLp {σ : Type*} (p : MvPolynomial σ ℝ)
    {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) :
    coeffL2Norm p = ‖WithLp.toLp 2 (fun m : S ↦ p.coeff m.1)‖ := by
  have hsum : ∑ m ∈ p.support, p.coeff m ^ 2 = ∑ m ∈ S, p.coeff m ^ 2 :=
    Finset.sum_subset hS fun m _ hm ↦ by simp [notMem_support_iff.mp hm]
  rw [coeffL2Norm_def, hsum, EuclideanSpace.norm_eq]
  congr 1; rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

theorem coeffL2Norm_add_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    coeffL2Norm (p + q) ≤ coeffL2Norm p + coeffL2Norm q := by
  classical
  let S := p.support ∪ q.support
  have h1 := coeffL2Norm_eq_norm_toLp (p + q) (S := S) support_add
  have h2 := coeffL2Norm_eq_norm_toLp p (S := S) Finset.subset_union_left
  have h3 := coeffL2Norm_eq_norm_toLp q (S := S) Finset.subset_union_right
  have hvec : (WithLp.toLp 2 fun m : S ↦ (p + q).coeff m.1) =
      (WithLp.toLp 2 fun m : S ↦ p.coeff m.1) + (WithLp.toLp 2 fun m : S ↦ q.coeff m.1) := by
    ext m; simp
  rw [h1, h2, h3, hvec]
  exact norm_add_le _ _

@[simp]
theorem coeffL2Norm_eq_zero_iff {σ : Type*} (p : MvPolynomial σ ℝ) :
    coeffL2Norm p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ext _ _ fun m ↦ ?_, fun h ↦ h ▸ coeffL2Norm_zero⟩
  have hm : |p.coeff m| ≤ 0 := h ▸ abs_coeff_le_coeffL2Norm p m
  simp [abs_nonpos_iff.mp hm]

/-- Lower norm-equivalence bound: `coeffInfNorm p ≤ coeffL2Norm p`. -/
theorem coeffInfNorm_le_coeffL2Norm {σ : Type*} (p : MvPolynomial σ ℝ) :
    coeffInfNorm p ≤ coeffL2Norm p :=
  coeffInfNorm_le_iff.mpr ⟨coeffL2Norm_nonneg p, abs_coeff_le_coeffL2Norm p⟩

/-- Upper norm-equivalence bound in terms of the support cardinality. -/
theorem coeffL2Norm_le_sqrt_card_mul_coeffInfNorm {σ : Type*} (p : MvPolynomial σ ℝ) :
    coeffL2Norm p ≤ Real.sqrt (p.support.card : ℝ) * coeffInfNorm p := by
  rw [coeffL2Norm_def, ← Real.sqrt_sq (coeffInfNorm_nonneg p),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ m ∈ p.support, p.coeff m ^ 2
      ≤ ∑ _m ∈ p.support, coeffInfNorm p ^ 2 := Finset.sum_le_sum fun m _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coeff_le_coeffInfNorm p m) 2
    _ = (p.support.card : ℝ) * coeffInfNorm p ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Uniform norm equivalence between `coeffL2Norm` and `coeffInfNorm` on `restrictTotalDegree`. -/
theorem coeffL2Norm_le_of_mem_restrictTotalDegree {σ : Type*} [Fintype σ] {r : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p ∈ restrictTotalDegree σ ℝ r) :
    coeffL2Norm p ≤
      Real.sqrt (((r + Fintype.card σ).choose (Fintype.card σ) : ℕ) : ℝ) * coeffInfNorm p := by
  classical
  have hsub : p.support ⊆
      (Finset.range (r + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·) := by
    intro s hs
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag',
      Finset.subset_univ, and_true]
    exact ⟨s.degree, Nat.lt_succ_of_le (le_trans (Finset.le_sup hs)
      ((mem_restrictTotalDegree σ r p).mp hp)), rfl⟩
  have hcard : p.support.card ≤ (r + Fintype.card σ).choose (Fintype.card σ) := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_biUnion]
    · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
      exact (Nat.sum_range_multichoose r (Fintype.card σ)).le
    · intro k _ l _ hkl
      refine Finset.disjoint_left.2 fun s hk hl ↦ hkl ?_
      rw [Finset.mem_finsuppAntidiag'] at hk hl; exact hk.1.symm.trans hl.1
  exact (coeffL2Norm_le_sqrt_card_mul_coeffInfNorm p).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hcard))
      (coeffInfNorm_nonneg p))

/-- Uniform norm equivalence on `zeroConstPolySubmodule`. -/
theorem coeffL2Norm_le_of_mem_zeroConstPolySubmodule {σ : Type*} [Fintype σ] {r : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p ∈ zeroConstPolySubmodule σ ℝ r) :
    coeffL2Norm p ≤
      Real.sqrt ((((r + Fintype.card σ).choose (Fintype.card σ) - 1 : ℕ) : ℝ)) *
        coeffInfNorm p := by
  classical
  rw [mem_zeroConstPolySubmodule_iff] at hp
  have hsub : p.support ⊆
      (Finset.Icc 1 r).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·) := by
    intro s hs
    rw [mem_Icc_biUnion_finsuppAntidiag_iff]
    exact ⟨fun hsz ↦ notMem_support_iff.mpr hp.2 (hsz ▸ hs), le_trans (Finset.le_sup hs) hp.1⟩
  have hcard := (Finset.card_le_card hsub).trans (card_Icc_biUnion_finsuppAntidiag r).le
  exact (coeffL2Norm_le_sqrt_card_mul_coeffInfNorm p).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hcard))
      (coeffInfNorm_nonneg p))

end Norms

end MvPolynomial

/-! ### 3. Directional Multilinear Differentials and Multiplicity Tuples -/

namespace ContDiff

section MultiplicityVec

/-- The tuple of length `∑ j, μ j` repeating `u j` with multiplicity `μ j` in order of `j`. -/
def multiplicityVec {E : Type*} {m : ℕ} (μ : Fin m → ℕ) (u : Fin m → E) :
    Fin (∑ j, μ j) → E :=
  fun k ↦ u (finSigmaFinEquiv.symm k).1

/-- Definitional characterization of `ContDiff.multiplicityVec`. -/
theorem multiplicityVec_def {E : Type*} {m : ℕ} (μ : Fin m → ℕ) (u : Fin m → E) :
    multiplicityVec μ u = fun k ↦ u (finSigmaFinEquiv.symm k).1 := by rfl

@[simp]
theorem multiplicityVec_apply {E : Type*} {m : ℕ} (μ : Fin m → ℕ) (u : Fin m → E)
    (k : Fin (∑ j, μ j)) :
    multiplicityVec μ u k = u (finSigmaFinEquiv.symm k).1 := by rfl

theorem multiplicityVec_finSigmaFinEquiv {E : Type*} {m : ℕ} (μ : Fin m → ℕ) (u : Fin m → E)
    (p : (j : Fin m) × Fin (μ j)) :
    multiplicityVec μ u (finSigmaFinEquiv p) = u p.1 := by simp

theorem multiplicityVec_comp {E F : Type*} {m : ℕ} (f : E → F) (μ : Fin m → ℕ) (u : Fin m → E) :
    f ∘ multiplicityVec μ u = multiplicityVec μ (f ∘ u) := by rfl

theorem multiplicityVec_const {E : Type*} {m : ℕ} (μ : Fin m → ℕ) (v : E) :
    multiplicityVec μ (fun _ ↦ v) = fun _ ↦ v := by rfl

/-- On a 1-element family, `multiplicityVec` is the constant vector `u 0`. -/
theorem multiplicityVec_fin_one {E : Type*} (μ : Fin 1 → ℕ) (u : Fin 1 → E)
    (k : Fin (∑ j, μ j)) :
    multiplicityVec μ u k = u 0 := by
  rw [multiplicityVec_apply, Subsingleton.elim (finSigmaFinEquiv.symm k).1 0]

/-- On a 2-element family, indices `< μ 0` map to `u 0`. -/
theorem multiplicityVec_fin_two_of_lt {E : Type*} (μ : Fin 2 → ℕ) (u : Fin 2 → E)
    {k : Fin (∑ j, μ j)} (hk : (k : ℕ) < μ 0) :
    multiplicityVec μ u k = u 0 := by
  rw [multiplicityVec_apply]
  cases hpair : finSigmaFinEquiv.symm k with
  | mk j a =>
    have hval : (finSigmaFinEquiv ⟨j, a⟩ : ℕ) = (k : ℕ) := by
      rw [← hpair, finSigmaFinEquiv.apply_symm_apply]
    fin_cases j
    · rfl
    · simp [finSigmaFinEquiv_apply] at hval; omega

/-- On a 2-element family, indices `≥ μ 0` map to `u 1`. -/
theorem multiplicityVec_fin_two_of_le {E : Type*} (μ : Fin 2 → ℕ) (u : Fin 2 → E)
    {k : Fin (∑ j, μ j)} (hk : μ 0 ≤ (k : ℕ)) :
    multiplicityVec μ u k = u 1 := by
  rw [multiplicityVec_apply]
  cases hpair : finSigmaFinEquiv.symm k with
  | mk j a =>
    have hval : (finSigmaFinEquiv ⟨j, a⟩ : ℕ) = (k : ℕ) := by
      rw [← hpair, finSigmaFinEquiv.apply_symm_apply]
    fin_cases j
    · simp [finSigmaFinEquiv_apply] at hval
      have ha : (a : ℕ) < μ 0 := a.2; omega
    · rfl

/-- When `μ = Pi.single j d`, every entry of `multiplicityVec μ u` equals `u j`. -/
theorem multiplicityVec_single {E : Type*} {m : ℕ} (j : Fin m) (d : ℕ) (u : Fin m → E)
    (k : Fin (∑ i, (Pi.single j d : Fin m → ℕ) i)) :
    multiplicityVec (Pi.single j d) u k = u j := by
  rw [multiplicityVec_apply]
  obtain ⟨⟨i, hi⟩, a⟩ := finSigmaFinEquiv.symm k
  have ha : (a : ℕ) < (Pi.single j d : Fin m → ℕ) ⟨i, hi⟩ := a.2
  have hij : (⟨i, hi⟩ : Fin m) = j := by
    by_contra hne
    have h0 : (Pi.single j d : Fin m → ℕ) ⟨i, hi⟩ = 0 := by simp [hne]
    exact absurd (lt_of_lt_of_eq ha h0) (Nat.not_lt_zero _)
  exact congrArg u hij

end MultiplicityVec

section SymmMultilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetric multilinear differential evaluation
$D^{|\mu|} h(x_0)[u_1^{\mu_1}, \dots, u_m^{\mu_m}]$. -/
def symmMultilinearEval (h : E → ℝ) (x₀ : E) {m : ℕ} (μ : Fin m → ℕ) (u : Fin m → E) : ℝ :=
  iteratedFDeriv ℝ (∑ j, μ j) h x₀ (multiplicityVec μ u)

/-- Definitional characterization of `ContDiff.symmMultilinearEval`. -/
theorem symmMultilinearEval_def (h : E → ℝ) (x₀ : E) {m : ℕ} (μ : Fin m → ℕ) (u : Fin m → E) :
    symmMultilinearEval h x₀ μ u =
      iteratedFDeriv ℝ (∑ j, μ j) h x₀ (multiplicityVec μ u) := by rfl

private lemma iteratedFDeriv_cast_eq {h : E → ℝ} {x₀ : E} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (v₁ : Fin k₁ → E) (v₂ : Fin k₂ → E) (hv : ∀ i : Fin k₁, v₁ i = v₂ (Fin.cast hk i)) :
    iteratedFDeriv ℝ k₁ h x₀ v₁ = iteratedFDeriv ℝ k₂ h x₀ v₂ := by
  subst hk; congr 1; ext i; exact hv i

@[simp]
theorem symmMultilinearEval_zero_multiplicity (h : E → ℝ) (x₀ : E) {m : ℕ} (u : Fin m → E) :
    symmMultilinearEval h x₀ (0 : Fin m → ℕ) u = h x₀ := by
  rw [symmMultilinearEval_def]
  have hsum : (∑ j : Fin m, (0 : Fin m → ℕ) j) = 0 := Finset.sum_const_zero
  rw [iteratedFDeriv_cast_eq hsum _ Fin.elim0 (fun i ↦ Fin.elim0 (Fin.cast hsum i))]; simp

@[simp]
theorem symmMultilinearEval_zero_fun (x₀ : E) {m : ℕ} (μ : Fin m → ℕ) (u : Fin m → E) :
    symmMultilinearEval (0 : E → ℝ) x₀ μ u = 0 := by simp [symmMultilinearEval_def]

@[simp]
theorem symmMultilinearEval_neg (h : E → ℝ) (x₀ : E) {m : ℕ} (μ : Fin m → ℕ) (u : Fin m → E) :
    symmMultilinearEval (-h) x₀ μ u = -symmMultilinearEval h x₀ μ u := by
  simp [symmMultilinearEval_def, iteratedFDeriv_neg_apply]

theorem symmMultilinearEval_const (c : ℝ) (x₀ : E) {m : ℕ} {μ : Fin m → ℕ}
    (hμ : ∑ j, μ j ≠ 0) (u : Fin m → E) :
    symmMultilinearEval (fun _ ↦ c) x₀ μ u = 0 := by
  rw [symmMultilinearEval_def, iteratedFDeriv_const_of_ne hμ]; simp

theorem symmMultilinearEval_single_one (h : E → ℝ) (x₀ : E) {m : ℕ} (j : Fin m)
    (u : Fin m → E) :
    symmMultilinearEval h x₀ (Pi.single j 1) u = fderiv ℝ h x₀ (u j) := by
  rw [symmMultilinearEval_def]
  have hsum : ∑ i : Fin m, (Pi.single j 1 : Fin m → ℕ) i = 1 := by simp
  rw [iteratedFDeriv_cast_eq hsum _ (fun _ ↦ u j) (fun i ↦ multiplicityVec_single j 1 u i)]
  simp [iteratedFDeriv_one_apply]

theorem symmMultilinearEval_fin_one (h : E → ℝ) (x₀ : E) (μ : Fin 1 → ℕ) (u : Fin 1 → E) :
    symmMultilinearEval h x₀ μ u = iteratedFDeriv ℝ (μ 0) h x₀ (fun _ ↦ u 0) := by
  rw [symmMultilinearEval_def]
  exact iteratedFDeriv_cast_eq (Fin.sum_univ_one μ) _ _ (fun i ↦ multiplicityVec_fin_one μ u i)

theorem symmMultilinearEval_add {h₁ h₂ : E → ℝ} {x₀ : E} {m : ℕ} {μ : Fin m → ℕ}
    (hh₁ : ContDiffAt ℝ (∑ j, μ j : ℕ) h₁ x₀) (hh₂ : ContDiffAt ℝ (∑ j, μ j : ℕ) h₂ x₀)
    (u : Fin m → E) :
    symmMultilinearEval (h₁ + h₂) x₀ μ u =
      symmMultilinearEval h₁ x₀ μ u + symmMultilinearEval h₂ x₀ μ u := by
  rw [symmMultilinearEval_def, symmMultilinearEval_def, symmMultilinearEval_def,
    iteratedFDeriv_add_apply hh₁ hh₂, add_apply]

theorem symmMultilinearEval_smul (c : ℝ) {h : E → ℝ} {x₀ : E} {m : ℕ} {μ : Fin m → ℕ}
    (hh : ContDiffAt ℝ (∑ j, μ j : ℕ) h x₀) (u : Fin m → E) :
    symmMultilinearEval (c • h) x₀ μ u = c * symmMultilinearEval h x₀ μ u := by
  rw [symmMultilinearEval_def, symmMultilinearEval_def, iteratedFDeriv_const_smul_apply hh,
    smul_apply, smul_eq_mul]

/-- Characterization of `symmMultilinearEval` via `TauCeti.iteratedFDerivAlong`. -/
theorem symmMultilinearEval_eq_iteratedFDerivAlong {h : E → ℝ} {x₀ : E} {m : ℕ} {μ : Fin m → ℕ}
    (hh : ContDiff ℝ (∑ j, μ j : ℕ) h) (u : Fin m → E) :
    symmMultilinearEval h x₀ μ u =
      TauCeti.iteratedFDerivAlong ℝ (List.ofFn (multiplicityVec μ u)) h x₀ := by
  rw [symmMultilinearEval_def, TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hh]

private lemma iteratedFDeriv_comp_continuousAffineMap_at {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {h : E → ℝ} {k : ℕ} (aff : G →ᴬ[ℝ] E) {z₀ : G}
    (hh : ContDiffAt ℝ k h (aff z₀)) :
    iteratedFDeriv ℝ k (h ∘ aff) z₀ =
      (iteratedFDeriv ℝ k h (aff z₀)).compContinuousLinearMap fun _ ↦ aff.contLinear := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hh.contDiffOn (m := k) le_rfl (by simp)
  obtain ⟨V, hVU, hVopen, hzV⟩ := mem_nhds_iff.mp hU_mem
  have hpre_open : IsOpen (aff ⁻¹' V) := hVopen.preimage aff.continuous
  have hft := ((hU_cd.mono hVU).ftaylorSeriesWithin hVopen.uniqueDiffOn).comp_continuousAffineMap
    aff
  have hW_eq := hft.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hpre_open.uniqueDiffOn hzV
  rw [← iteratedFDerivWithin_of_isOpen k hpre_open hzV,
    ← iteratedFDerivWithin_of_isOpen k hVopen hzV]
  exact hW_eq.symm

end SymmMultilinear

/-! ### 4. Multivariate Taylor Polynomial Jets -/

section TaylorPolyJet

/-- Multi-index partial derivative $\partial^\alpha h(x_0)$ on `EuclideanSpace ℝ (Fin n)`. -/
def multiIndexIteratedPartial (n : ℕ) (α : Fin n →₀ ℕ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  symmMultilinearEval h x₀ α (fun i ↦ EuclideanSpace.single i 1)

/-- Definitional characterization of `ContDiff.multiIndexIteratedPartial`. -/
theorem multiIndexIteratedPartial_def (n : ℕ) (α : Fin n →₀ ℕ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    multiIndexIteratedPartial n α h x₀ =
      symmMultilinearEval h x₀ α (fun i ↦ EuclideanSpace.single i 1) := by rfl

@[simp]
theorem multiIndexIteratedPartial_zero_index (n : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    multiIndexIteratedPartial n 0 h x₀ = h x₀ := by
  rw [multiIndexIteratedPartial_def]; exact symmMultilinearEval_zero_multiplicity h x₀ _

@[simp]
theorem multiIndexIteratedPartial_zero_fun (n : ℕ) (α : Fin n →₀ ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    multiIndexIteratedPartial n α 0 x₀ = 0 := by
  rw [multiIndexIteratedPartial_def, symmMultilinearEval_zero_fun]

@[simp]
theorem multiIndexIteratedPartial_neg (n : ℕ) (α : Fin n →₀ ℕ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    multiIndexIteratedPartial n α (-h) x₀ = -multiIndexIteratedPartial n α h x₀ := by
  rw [multiIndexIteratedPartial_def, symmMultilinearEval_neg, multiIndexIteratedPartial_def]

@[simp]
theorem multiIndexIteratedPartial_single_one (n : ℕ) (i : Fin n)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    multiIndexIteratedPartial n (Finsupp.single i 1) h x₀ =
      fderiv ℝ h x₀ (EuclideanSpace.single i 1) := by
  rw [multiIndexIteratedPartial_def]
  have hfn : (⇑(Finsupp.single i 1 : Fin n →₀ ℕ) : Fin n → ℕ) = Pi.single i 1 := by
    ext j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [hfn]; exact symmMultilinearEval_single_one h x₀ i _

theorem multiIndexIteratedPartial_const (n : ℕ) {α : Fin n →₀ ℕ} (hα : α ≠ 0) (c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    multiIndexIteratedPartial n α (fun _ ↦ c) x₀ = 0 := by
  rw [multiIndexIteratedPartial_def]
  exact symmMultilinearEval_const c x₀ (fun hsum ↦ hα (Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero
    (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))) _

theorem multiIndexIteratedPartial_add (n : ℕ) (α : Fin n →₀ ℕ)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hh₁ : ContDiffAt ℝ α.degree h₁ x₀) (hh₂ : ContDiffAt ℝ α.degree h₂ x₀) :
    multiIndexIteratedPartial n α (h₁ + h₂) x₀ =
      multiIndexIteratedPartial n α h₁ x₀ + multiIndexIteratedPartial n α h₂ x₀ := by
  rw [multiIndexIteratedPartial_def]
  have hh₁' : ContDiffAt ℝ (∑ i, α i : ℕ) h₁ x₀ := by rwa [← Finsupp.degree_eq_sum]
  have hh₂' : ContDiffAt ℝ (∑ i, α i : ℕ) h₂ x₀ := by rwa [← Finsupp.degree_eq_sum]
  exact symmMultilinearEval_add hh₁' hh₂' _

theorem multiIndexIteratedPartial_smul (n : ℕ) (α : Fin n →₀ ℕ) (c : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hh : ContDiffAt ℝ α.degree h x₀) :
    multiIndexIteratedPartial n α (c • h) x₀ = c * multiIndexIteratedPartial n α h x₀ := by
  rw [multiIndexIteratedPartial_def]
  have hh' : ContDiffAt ℝ (∑ i, α i : ℕ) h x₀ := by rwa [← Finsupp.degree_eq_sum]
  exact symmMultilinearEval_smul c hh' _

private lemma perm_list_ofFn_multiplicityVec_idx {m : ℕ} (μ : Fin m → ℕ) :
    (List.ofFn fun k : Fin (∑ j, μ j) ↦ (finSigmaFinEquiv.symm k).1).Perm
      ((List.finRange m).flatMap fun j ↦ List.replicate (μ j) j) := by
  rw [List.perm_iff_count]
  intro i
  rw [List.count_ofFn, List.count_flatMap, Finset.card_filter]
  have h1 : ∑ k : Fin (∑ j, μ j),
      (if (finSigmaFinEquiv.symm k).1 = i then 1 else 0) = μ i := by
    calc ∑ k : Fin (∑ j, μ j), (if (finSigmaFinEquiv.symm k).1 = i then 1 else 0)
        = ∑ p : (j : Fin m) × Fin (μ j), (if p.1 = i then 1 else 0) :=
          Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun _ ↦ rfl
      _ = ∑ j : Fin m, ∑ _a : Fin (μ j), (if j = i then 1 else 0) := Fintype.sum_sigma _
      _ = μ i := by simp
  have h2 : ((List.finRange m).map (List.count i ∘ fun j ↦ List.replicate (μ j) j)).sum =
      μ i := by
    change (List.map (fun j ↦ List.count i (List.replicate (μ j) j)) (List.finRange m)).sum = _
    rw [← Fin.sum_univ_def]
    simp [List.count_replicate, Finset.sum_ite_eq']
  exact h1.trans h2.symm

private lemma iteratedFDerivAlong_map_single_eval {n : ℕ} (is : List (Fin n))
    (Q : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.iteratedFDerivAlong ℝ (is.map fun i ↦ EuclideanSpace.single i 1)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp Q) x =
      MvPolynomial.eval x.ofLp (is.foldr (fun i p ↦ MvPolynomial.pderiv i p) Q) := by
  induction is generalizing x with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, TauCeti.iteratedFDerivAlong_cons_apply]
    have hfun : TauCeti.iteratedFDerivAlong ℝ (is.map fun j ↦ EuclideanSpace.single j 1)
        (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp Q) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp
          (is.foldr (fun j p ↦ MvPolynomial.pderiv j p) Q) := funext ih
    rw [hfun, MvPolynomial.fderiv_eval_euclidean_single]; rfl

private lemma coeff_foldr_pderiv_replicate {n : ℕ} (k : ℕ) (i : Fin n)
    (P : MvPolynomial (Fin n) ℝ) (β : Fin n →₀ ℕ) :
    ((List.replicate k i).foldr (fun j p ↦ MvPolynomial.pderiv j p) P).coeff β =
      ((Nat.descFactorial (β i + k) k : ℕ) : ℝ) * P.coeff (β + Finsupp.single i k) := by
  induction k generalizing β with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldr_cons, MvPolynomial.coeff_pderiv, ih]
    have h1 : (β + Finsupp.single i (1 : ℕ)) i + k = β i + k + 1 := by simp; omega
    have h2 : β + Finsupp.single i (1 : ℕ) + Finsupp.single i k =
        β + Finsupp.single i (k + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 k]
    have hnat : ((β + Finsupp.single i (1 : ℕ)) i + k).descFactorial k * (β i + 1) =
        (β i + (k + 1)).descFactorial (k + 1) := by
      rw [h1, ← add_assoc, Nat.descFactorial_succ]
      have hsub : β i + k + 1 - k = β i + 1 := by omega
      rw [hsub, mul_comm]
    have hnatR : (((β + Finsupp.single i (1 : ℕ)) i + k).descFactorial k : ℝ) *
        ((β i : ℝ) + 1) = ((β i + (k + 1)).descFactorial (k + 1) : ℝ) := by
      exact_mod_cast hnat
    rw [h2, mul_assoc, mul_comm (P.coeff _), ← mul_assoc, hnatR]

private lemma coeff_foldr_pderiv_flatMap_replicate {n : ℕ} (α : Fin n →₀ ℕ)
    (ls : List (Fin n)) (hls : ls.Nodup) (P : MvPolynomial (Fin n) ℝ) (β : Fin n →₀ ℕ)
    (hβ : ∀ i ∈ ls, β i = 0) :
    ((ls.flatMap fun i ↦ List.replicate (α i) i).foldr
        (fun j p ↦ MvPolynomial.pderiv j p) P).coeff β =
      (∏ i ∈ ls.toFinset, ((α i)! : ℝ)) *
        P.coeff (β + ∑ i ∈ ls.toFinset, Finsupp.single i (α i)) := by
  induction ls generalizing β with
  | nil => simp
  | cons i ls ih =>
    rw [List.nodup_cons] at hls
    rw [List.flatMap_cons, List.foldr_append, coeff_foldr_pderiv_replicate,
      hβ i List.mem_cons_self, zero_add, Nat.descFactorial_self,
      ih hls.2 (β + Finsupp.single i (α i))]
    · have hi_mem : i ∉ ls.toFinset := List.mem_toFinset.not.mpr hls.1
      rw [List.toFinset_cons, Finset.prod_insert hi_mem, Finset.sum_insert hi_mem, mul_assoc,
        add_assoc]
    · intro j hj
      have hji : j ≠ i := fun h ↦ hls.1 (h ▸ hj)
      simp [hβ j (List.mem_cons_of_mem i hj), Finsupp.single_eq_of_ne hji]

/-- Multi-index partial derivative at `0` of a multivariate polynomial equals the factorial
multiple of its coefficient. -/
theorem multiIndexIteratedPartial_eval_mvPolynomial (n : ℕ) (α : Fin n →₀ ℕ)
    (Q : MvPolynomial (Fin n) ℝ) :
    multiIndexIteratedPartial n α (fun x ↦ MvPolynomial.eval x.ofLp Q) 0 =
      (∏ i : Fin n, ((α i)! : ℝ)) * Q.coeff α := by
  have hQ_an : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x.ofLp Q)
      Set.univ :=
    AnalyticOnNhd.eval_continuousLinearMap (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap Q
  have hQ_cd : ContDiff ℝ (∑ i, α i : ℕ)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x.ofLp Q) :=
    (hQ_an.contDiff (n := ω)).of_le le_top
  rw [multiIndexIteratedPartial_def, symmMultilinearEval_eq_iteratedFDerivAlong hQ_cd]
  have hmap : List.ofFn (multiplicityVec (⇑α) fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) =
      (List.ofFn fun k : Fin (∑ i, α i) ↦ (finSigmaFinEquiv.symm k).1).map
        fun i ↦ EuclideanSpace.single i (1 : ℝ) := by rw [List.map_ofFn]; rfl
  have hperm :
      (List.ofFn (multiplicityVec (⇑α) fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))).Perm
        (((List.finRange n).flatMap fun i ↦ List.replicate (α i) i).map
          fun i ↦ EuclideanSpace.single i (1 : ℝ)) := by
    rw [hmap]; exact (perm_list_ofFn_multiplicityVec_idx α).map _
  rw [hperm.iteratedFDerivAlong_eq (hQ_an.contDiff (n := ω)) le_top,
    iteratedFDerivAlong_map_single_eval]
  change MvPolynomial.eval (0 : Fin n → ℝ) _ = _
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
    coeff_foldr_pderiv_flatMap_replicate α (List.finRange n) (List.nodup_finRange n) Q 0
      (fun _ _ ↦ rfl)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [hfin, zero_add, Finsupp.univ_sum_single α]

/-- The order-`r` multivariate Taylor polynomial jet $\mathrm{T}_{x_0}(h, r, n)$ in
`MvPolynomial (Fin n) ℝ`. -/
def taylorPolyAt (n r : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ (Finset.Icc 1 r).biUnion ((Finset.univ : Finset (Fin n)).finsuppAntidiag ·),
    MvPolynomial.monomial α ((∏ i, ((α i)! : ℝ))⁻¹ * multiIndexIteratedPartial n α h x₀)

/-- Definitional characterization of `ContDiff.taylorPolyAt`. -/
theorem taylorPolyAt_def (n r : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    taylorPolyAt n r h x₀ =
      ∑ α ∈ (Finset.Icc 1 r).biUnion ((Finset.univ : Finset (Fin n)).finsuppAntidiag ·),
        MvPolynomial.monomial α
          ((∏ i, ((α i)! : ℝ))⁻¹ * multiIndexIteratedPartial n α h x₀) := by rfl

/-- Coefficient extraction formula for `ContDiff.taylorPolyAt`. -/
@[simp]
theorem coeff_taylorPolyAt (n r : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : Fin n →₀ ℕ) :
    (taylorPolyAt n r h x₀).coeff α =
      if 1 ≤ α.degree ∧ α.degree ≤ r then
        (∏ i, ((α i)! : ℝ))⁻¹ * multiIndexIteratedPartial n α h x₀
      else 0 := by
  rw [taylorPolyAt_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hmem : α ∈ (Finset.Icc 1 r).biUnion ((Finset.univ : Finset (Fin n)).finsuppAntidiag ·) ↔
      1 ≤ α.degree ∧ α.degree ≤ r := by
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_finsuppAntidiag',
      Finset.subset_univ, and_true]
    exact ⟨fun ⟨k, hk, hsum⟩ ↦ (show α.degree = k from hsum) ▸ hk,
      fun hdeg ↦ ⟨α.degree, hdeg, rfl⟩⟩
  by_cases hα : 1 ≤ α.degree ∧ α.degree ≤ r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα h), Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [hβα]
    · intro hnot; exact absurd (hmem.mpr hα) hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]
    exact Finset.sum_eq_zero fun β hβ ↦ by
      have hne : β ≠ α := fun heq ↦ hα (hmem.mp (heq ▸ hβ)); simp [hne]

@[simp]
theorem taylorPolyAt_zero_deg (n : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    taylorPolyAt n 0 h x₀ = 0 := by
  ext α
  have hz : (0 : MvPolynomial (Fin n) ℝ).coeff α = 0 := by simp
  rw [coeff_taylorPolyAt, hz, ite_eq_right_iff]
  intro hα; exfalso; have h1 := hα.1; have h2 := hα.2; omega

@[simp]
theorem taylorPolyAt_zero_fun (n r : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    taylorPolyAt n r 0 x₀ = 0 := by ext α; simp

@[simp]
theorem taylorPolyAt_neg (n r : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    taylorPolyAt n r (-h) x₀ = -taylorPolyAt n r h x₀ := by
  ext α
  simp only [coeff_taylorPolyAt, MvPolynomial.coeff_neg, multiIndexIteratedPartial_neg, mul_neg]
  split_ifs <;> simp

theorem taylorPolyAt_const (n r : ℕ) (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    taylorPolyAt n r (fun _ ↦ c) x₀ = 0 := by
  ext α
  have hz : (0 : MvPolynomial (Fin n) ℝ).coeff α = 0 := by simp
  rw [coeff_taylorPolyAt, hz]
  split_ifs with hα
  · have hne : α ≠ 0 := by rintro rfl; simp at hα
    rw [multiIndexIteratedPartial_const n hne c x₀, mul_zero]
  · rfl

theorem taylorPolyAt_add (n r : ℕ) {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hh₁ : ContDiffAt ℝ r h₁ x₀)
    (hh₂ : ContDiffAt ℝ r h₂ x₀) :
    taylorPolyAt n r (h₁ + h₂) x₀ = taylorPolyAt n r h₁ x₀ + taylorPolyAt n r h₂ x₀ := by
  ext α
  have hadd : (taylorPolyAt n r h₁ x₀ + taylorPolyAt n r h₂ x₀).coeff α =
      (taylorPolyAt n r h₁ x₀).coeff α + (taylorPolyAt n r h₂ x₀).coeff α := by simp
  rw [coeff_taylorPolyAt, hadd, coeff_taylorPolyAt, coeff_taylorPolyAt]
  split_ifs with hα
  · rw [multiIndexIteratedPartial_add n α (hh₁.of_le (by exact_mod_cast hα.2))
      (hh₂.of_le (by exact_mod_cast hα.2)), mul_add]
  · simp

theorem taylorPolyAt_smul (n r : ℕ) (c : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hh : ContDiffAt ℝ r h x₀) :
    taylorPolyAt n r (c • h) x₀ = c • taylorPolyAt n r h x₀ := by
  ext α
  simp only [coeff_taylorPolyAt, MvPolynomial.coeff_smul, smul_eq_mul]
  split_ifs with hα
  · rw [multiIndexIteratedPartial_smul n α c (hh.of_le (by exact_mod_cast hα.2))]; ring
  · simp

/-- `taylorPolyAt n r h x₀` always lies in `MvPolynomial.zeroConstPolySubmodule (Fin n) ℝ r`. -/
theorem taylorPolyAt_mem_zeroConstPolySubmodule (n r : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    taylorPolyAt n r h x₀ ∈ MvPolynomial.zeroConstPolySubmodule (Fin n) ℝ r := by
  rw [MvPolynomial.mem_zeroConstPolySubmodule_iff]
  refine ⟨Finset.sup_le fun α hα ↦ ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, coeff_taylorPolyAt] at hα
  by_contra hlt
  exact hα (ite_eq_right_iff.mpr fun hdeg ↦ False.elim (hlt hdeg.2))

/-- Each linear coefficient of `taylorPolyAt n r h x₀` (for `1 ≤ r`) is the directional Fréchet
derivative along the corresponding coordinate basis vector. -/
theorem coeff_taylorPolyAt_linear {n r : ℕ} (hr : 1 ≤ r) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (taylorPolyAt n r h x₀).coeff (Finsupp.single i 1) =
      fderiv ℝ h x₀ (EuclideanSpace.single i 1) := by
  rw [coeff_taylorPolyAt]
  have hdeg : (Finsupp.single i 1 : Fin n →₀ ℕ).degree = 1 := by simp
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hdeg.ge, hdeg.le.trans hr⟩ hnot),
    multiIndexIteratedPartial_single_one]
  have hprod : ∏ j : Fin n, (((Finsupp.single i 1 : Fin n →₀ ℕ) j)! : ℝ) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [Finsupp.single_eq_of_ne hj]
  rw [hprod, inv_one, one_mul]

/-- For `1 ≤ r`, `taylorPolyAt n r h x₀` is non-critical iff `fderiv ℝ h x₀ ≠ 0`. -/
theorem taylorPolyAt_mem_zeroConstNonCritical_iff {n r : ℕ} (hr : 1 ≤ r)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    taylorPolyAt n r h x₀ ∈ MvPolynomial.zeroConstNonCritical n r ↔ fderiv ℝ h x₀ ≠ 0 := by
  rw [MvPolynomial.zeroConstNonCritical_def, Set.mem_ofPred_eq,
    and_iff_right (taylorPolyAt_mem_zeroConstPolySubmodule n r h x₀)]
  simp only [coeff_taylorPolyAt_linear hr h x₀]
  refine ⟨fun ⟨i, hi⟩ heq ↦ hi (by simp [heq]), fun hne ↦ ?_⟩
  by_contra hzero; push Not at hzero; apply hne; ext v
  have hv : v = ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.inner_single_left] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v).symm
  rw [hv, map_sum, zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hzero i, smul_zero]

/-- For `1 ≤ r`, `taylorPolyAt n r h x₀` is non-critical iff `∇ h x₀ ≠ 0`. -/
theorem taylorPolyAt_mem_zeroConstNonCritical_iff_gradient {n r : ℕ} (hr : 1 ≤ r)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    taylorPolyAt n r h x₀ ∈ MvPolynomial.zeroConstNonCritical n r ↔ ∇ h x₀ ≠ 0 := by
  simp only [taylorPolyAt_mem_zeroConstNonCritical_iff hr, ne_eq, TauCeti.gradient_eq_zero_iff]

/-- Every polynomial `Q ∈ zeroConstPolySubmodule (Fin n) ℝ r` is reproduced exactly by
`taylorPolyAt n r (fun x ↦ MvPolynomial.eval x.ofLp Q) 0`. -/
theorem taylorPolyAt_eval_eq_self {n r : ℕ} {Q : MvPolynomial (Fin n) ℝ}
    (hQ : Q ∈ MvPolynomial.zeroConstPolySubmodule (Fin n) ℝ r) :
    taylorPolyAt n r (fun x ↦ MvPolynomial.eval x.ofLp Q) 0 = Q := by
  rw [MvPolynomial.mem_zeroConstPolySubmodule_iff] at hQ
  ext α
  rw [coeff_taylorPolyAt, multiIndexIteratedPartial_eval_mvPolynomial]
  by_cases hα : 1 ≤ α.degree ∧ α.degree ≤ r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα h), ← mul_assoc]
    have hne : (∏ i : Fin n, ((α i)! : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [inv_mul_cancel₀ hne, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]
    symm; by_contra hnz
    have hmem : α ∈ Q.support := MvPolynomial.mem_support_iff.mpr hnz
    have hle : α.degree ≤ r := le_trans (Finset.le_sup hmem) hQ.1
    have hge : 1 ≤ α.degree := by
      by_contra hlt
      have hα0 : α = 0 := by
        ext i; by_contra hsi
        have hpos : 0 < α.degree := lt_of_lt_of_le (Nat.pos_of_ne_zero hsi)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hsi))
        omega
      exact hnz (hα0 ▸ hQ.2)
    exact hα ⟨hge, hle⟩

/-- Restricting `h` to the affine subspace `y ↦ x₀ + ∑ j, y.ofLp j • u j` identifies its
Taylor polynomial coefficients with the normalized symmetric multilinear derivatives of `h`. -/
theorem taylorPolyAt_restrict_subspace {m n r : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin m → EuclideanSpace ℝ (Fin n))
    (μ : Fin m → ℕ) (hμ1 : 1 ≤ ∑ j, μ j) (hμr : ∑ j, μ j ≤ r)
    (hh : ContDiffAt ℝ (∑ j, μ j : ℕ) h x₀) :
    (taylorPolyAt m r (fun y ↦ h (x₀ + ∑ j, y.ofLp j • u j)) 0).coeff
        (Finsupp.equivFunOnFinite.symm μ) =
      (∏ j, ((μ j)! : ℝ))⁻¹ * symmMultilinearEval h x₀ μ u := by
  let α : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  have hα_apply : ∀ j, α j = μ j := fun j ↦
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply μ) j
  have hα_deg : α.degree = ∑ j, μ j := by
    rw [Finsupp.degree_eq_sum]; exact Finset.sum_congr rfl fun j _ ↦ hα_apply j
  rw [coeff_taylorPolyAt,
    ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hα_deg ▸ hμ1, hα_deg ▸ hμr⟩ hnot)]
  have hprod : ∏ j, ((α j)! : ℝ) = ∏ j, ((μ j)! : ℝ) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [hα_apply j]
  rw [hprod]; congr 1
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ j : Fin m, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).smulRight (u j)
  let aff : EuclideanSpace ℝ (Fin m) →ᴬ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousAffineMap.mk (AffineMap.const ℝ _ x₀ + L.toAffineMap)
      (continuous_const.add L.continuous)
  have haff_apply : ∀ y, aff y = x₀ + ∑ j, y.ofLp j • u j := fun y ↦ by simp [aff, L]
  have haff_zero : aff 0 = x₀ := by simp [haff_apply]
  have haff_lin : aff.contLinear = L := by ext v; simp [aff, L]
  have hL_single : ∀ j : Fin m, L (EuclideanSpace.single j (1 : ℝ)) = u j := fun j ↦ by
    simp [L, sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.single_apply]
  have hcomp : (fun y ↦ h (x₀ + ∑ j, y.ofLp j • u j)) = h ∘ aff := funext fun y ↦ by
    rw [Function.comp_apply, haff_apply]
  rw [multiIndexIteratedPartial_def, symmMultilinearEval_def, hcomp]
  have hsum_eq : ∑ j, α j = ∑ j, μ j := Finset.sum_congr rfl fun j _ ↦ hα_apply j
  have hh_α : ContDiffAt ℝ (∑ j, α j : ℕ) h (aff 0) := by rwa [haff_zero, hsum_eq]
  have hiter := iteratedFDeriv_comp_continuousAffineMap_at aff hh_α
  rw [haff_zero, haff_lin] at hiter
  rw [hiter, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine iteratedFDeriv_cast_eq hsum_eq _ _ fun k ↦ ?_
  rw [multiplicityVec_apply, multiplicityVec_apply]
  cases hp : finSigmaFinEquiv.symm k with
  | mk j a =>
    have hp_eq : finSigmaFinEquiv.symm (Fin.cast hsum_eq k) =
        ⟨j, Fin.cast (hα_apply j) a⟩ := by
      apply finSigmaFinEquiv.injective
      rw [finSigmaFinEquiv.apply_symm_apply]
      ext
      simp only [Fin.val_cast, finSigmaFinEquiv_apply]
      have hk : (k : ℕ) = (finSigmaFinEquiv ⟨j, a⟩ : ℕ) := by
        rw [← hp, finSigmaFinEquiv.apply_symm_apply]
      rw [hk, finSigmaFinEquiv_apply]
      exact congrArg (· + (a : ℕ)) (Finset.sum_congr rfl fun l _ ↦ hα_apply _)
    rw [hp_eq]; exact hL_single j

/-- Cleared-denominator form of `taylorPolyAt_restrict_subspace`. -/
theorem symmMultilinearEval_eq_factorial_mul_coeff_taylorPolyAt {m n r : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin m → EuclideanSpace ℝ (Fin n)) (μ : Fin m → ℕ)
    (hμ1 : 1 ≤ ∑ j, μ j) (hμr : ∑ j, μ j ≤ r) (hh : ContDiffAt ℝ (∑ j, μ j : ℕ) h x₀) :
    symmMultilinearEval h x₀ μ u =
      (∏ j, ((μ j)! : ℝ)) *
        (taylorPolyAt m r (fun y ↦ h (x₀ + ∑ j, y.ofLp j • u j)) 0).coeff
          (Finsupp.equivFunOnFinite.symm μ) := by
  rw [taylorPolyAt_restrict_subspace h x₀ u μ hμ1 hμr hh, ← mul_assoc]
  have hne : (∏ j : Fin m, ((μ j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_inv_cancel₀ hne, one_mul]

end TaylorPolyJet

end ContDiff

/-! ### 5. Positive and Negative Witnesses -/

namespace MvPolynomial

section Witnesses

/-- Positive witness: `X 0 + (X 1) ^ 2` lies in `zeroConstNonCritical 2 2`. -/
theorem X_add_X_sq_mem_zeroConstNonCritical :
    (X 0 + (X 1) ^ 2 : MvPolynomial (Fin 2) ℝ) ∈ zeroConstNonCritical 2 2 := by
  rw [mem_zeroConstNonCritical_iff]
  refine ⟨(totalDegree_add _ _).trans (max_le (by simp [totalDegree_X])
    ((totalDegree_pow _ _).trans (by simp [totalDegree_X]))),
    by rw [← constantCoeff_eq]; simp, ⟨0, ?_⟩⟩
  have hadd : (X 0 + (X 1) ^ 2 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1) =
      (X 0 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1) +
        ((X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).coeff (Finsupp.single 0 1) := by simp
  have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 1 := fun h ↦ by
    simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  rw [hadd, X_pow_eq_monomial, coeff_monomial, ite_eq_right hne, add_zero, coeff_X_same]
  norm_num

/-- Negative witness: `(X 1) ^ 2` has vanishing linear part at `0`. -/
theorem X_sq_not_mem_zeroConstNonCritical :
    ((X 1) ^ 2 : MvPolynomial (Fin 2) ℝ) ∉ zeroConstNonCritical 2 2 := by
  rw [mem_zeroConstNonCritical_iff]
  rintro ⟨_, _, i, hi⟩
  apply hi
  rw [X_pow_eq_monomial, coeff_monomial]
  split_ifs with h
  · have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; fin_cases i <;> simp at h1
  · rfl

/-- Negative witness: `C 1 + X 0` has nonzero constant term. -/
theorem C_add_X_not_mem_zeroConstNonCritical :
    (C 1 + X 0 : MvPolynomial (Fin 2) ℝ) ∉ zeroConstNonCritical 2 2 := by
  rw [mem_zeroConstNonCritical_iff]
  rintro ⟨_, h0, _⟩
  rw [← constantCoeff_eq] at h0; simp at h0

/-- Negative witness: `(X 0) ^ 3` exceeds degree `2`. -/
theorem X_cube_not_mem_zeroConstNonCritical :
    ((X 0) ^ 3 : MvPolynomial (Fin 2) ℝ) ∉ zeroConstNonCritical 2 2 := by
  rw [mem_zeroConstNonCritical_iff]
  rintro ⟨hdeg, _⟩
  rw [X_pow_eq_monomial, totalDegree_monomial (Finsupp.single 0 3) (one_ne_zero (α := ℝ))] at hdeg
  simp at hdeg

/-- Strict norm-separation witness: `coeffInfNorm (X 0 + X 1) < coeffL2Norm (X 0 + X 1)`. -/
theorem coeffInfNorm_lt_coeffL2Norm_witness :
    coeffInfNorm (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) <
      coeffL2Norm (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) := by
  have h1 : coeffInfNorm (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) = 1 := by
    apply le_antisymm
    · rw [coeffInfNorm_le_iff]
      refine ⟨by norm_num, fun m ↦ ?_⟩
      have hadd : (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).coeff m =
          (X 0 : MvPolynomial (Fin 2) ℝ).coeff m + (X 1 : MvPolynomial (Fin 2) ℝ).coeff m := by
        simp
      rw [hadd, coeff_X, coeff_X]
      by_cases h0 : Finsupp.single (0 : Fin 2) 1 = m <;>
        by_cases h1' : Finsupp.single (1 : Fin 2) 1 = m
      · have heq := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) (h0.trans h1'.symm); simp at heq
      · simp [h0, h1']
      · simp [h0, h1']
      · simp [h0, h1']
    · calc (1 : ℝ) = |(X 0 + X 1 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1)| := by
            have hadd : (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1) =
                (X 0 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1) +
                  (X 1 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1) := by simp
            rw [hadd, coeff_X, coeff_X]; simp [Finsupp.single_eq_single_iff]
        _ ≤ coeffInfNorm (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) := abs_coeff_le_coeffInfNorm _ _
  have h2sq : coeffL2Norm (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) ^ 2 = 2 := by
    rw [coeffL2Norm_sq]
    have hsupp : (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).support =
        {Finsupp.single 0 1, Finsupp.single 1 1} := by
      ext m
      simp only [mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
      have hadd : (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).coeff m =
          (X 0 : MvPolynomial (Fin 2) ℝ).coeff m + (X 1 : MvPolynomial (Fin 2) ℝ).coeff m := by
        simp
      rw [hadd, coeff_X, coeff_X]
      constructor
      · intro h
        by_cases h0 : Finsupp.single (0 : Fin 2) 1 = m
        · exact Or.inl h0.symm
        · by_cases h1' : Finsupp.single (1 : Fin 2) 1 = m
          · exact Or.inr h1'.symm
          · simp [h0, h1'] at h
      · rintro (rfl | rfl) <;> simp [Finsupp.single_eq_single_iff]
    have hne : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := fun h ↦ by
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at h0
    rw [hsupp, Finset.sum_pair hne]
    simp [coeff_X, Finsupp.single_eq_single_iff]
    norm_num
  have h2 : 1 < coeffL2Norm (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) := by
    nlinarith [coeffL2Norm_nonneg (X 0 + X 1 : MvPolynomial (Fin 2) ℝ)]
  linarith

end Witnesses

end MvPolynomial

namespace ContDiff

section Witnesses

/-- Positive witness: `taylorPolyAt` recovers `X 0 + (X 1)^2 + (X 0)^3` at `0`. -/
theorem taylorPolyAt_cubic_recovery_witness :
    taylorPolyAt 2 3 (fun x ↦ MvPolynomial.eval x.ofLp
        (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 3)) 0 =
      (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 3 :
        MvPolynomial (Fin 2) ℝ) := by
  refine taylorPolyAt_eval_eq_self ?_
  rw [MvPolynomial.mem_zeroConstPolySubmodule_iff]
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp [MvPolynomial.totalDegree_X])
      ((MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X]))))
    ((MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X]))),
    by rw [← MvPolynomial.constantCoeff_eq]; simp⟩

/-- Negative witness: degree-`2` jet truncation annihilates `(X 0)^3`. -/
theorem taylorPolyAt_cubic_truncation_not_mem_witness :
    taylorPolyAt 2 2 (fun x ↦ MvPolynomial.eval x.ofLp ((MvPolynomial.X 0) ^ 3)) 0 ∉
      MvPolynomial.zeroConstNonCritical 2 2 := by
  have hz : taylorPolyAt 2 2 (fun x ↦ MvPolynomial.eval x.ofLp ((MvPolynomial.X 0) ^ 3)) 0 = 0 := by
    ext α
    have hz0 : (0 : MvPolynomial (Fin 2) ℝ).coeff α = 0 := by simp
    rw [coeff_taylorPolyAt, multiIndexIteratedPartial_eval_mvPolynomial, hz0]
    split_ifs with hα
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; simp at hα
      · simp
    · rfl
  rw [hz, MvPolynomial.mem_zeroConstNonCritical_iff]
  rintro ⟨_, _, i, hi⟩; exact hi (by simp)

/-- Positive directional multilinear witness on `X 0 * (X 1)^2` with multiplicity `![1, 2]`. -/
theorem symmMultilinearEval_cubic_witness :
    symmMultilinearEval
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          MvPolynomial.eval x.ofLp (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2))
        0 ![1, 2] (fun i ↦ EuclideanSpace.single i 1) = 2 := by
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2
  have hQ_mem : Q ∈ MvPolynomial.zeroConstPolySubmodule (Fin 2) ℝ 3 := by
    rw [MvPolynomial.mem_zeroConstPolySubmodule_iff]
    refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_,
      by rw [← MvPolynomial.constantCoeff_eq]; simp [Q]⟩
    have h1 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
      simp [MvPolynomial.totalDegree_X]
    have h2 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    omega
  have hQ_cd : ContDiffAt ℝ (∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j : ℕ)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval x.ofLp Q) 0 :=
    ((AnalyticOnNhd.eval_continuousLinearMap (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
      Q).contDiff (n := ω)).contDiffAt.of_le le_top
  have heq := symmMultilinearEval_eq_factorial_mul_coeff_taylorPolyAt (r := 3)
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval x.ofLp Q) 0
    (fun i ↦ EuclideanSpace.single i 1) ![1, 2] (by simp) (by simp) hQ_cd
  have hzero : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      MvPolynomial.eval
        (0 + ∑ j : Fin 2, y.ofLp j • EuclideanSpace.single j (1 : ℝ)).ofLp Q) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp Q := by
    funext y
    have hy : (0 + ∑ j : Fin 2, y.ofLp j • EuclideanSpace.single j (1 : ℝ)) = y := by
      rw [zero_add]
      simpa [EuclideanSpace.inner_single_left] using
        (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr' y
    rw [hy]
  rw [hzero, taylorPolyAt_eval_eq_self hQ_mem] at heq
  rw [heq]
  have hα : Finsupp.equivFunOnFinite.symm (![1, 2] : Fin 2 → ℕ) =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext j
    have hj := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (![1, 2] : Fin 2 → ℕ)) j
    fin_cases j <;> simp_all
  rw [hα]
  have hQ_coeff : Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) = 1 := by
    simp [Q, MvPolynomial.X_pow_eq_monomial]
  rw [hQ_coeff, mul_one, Fin.prod_univ_two]; norm_num

end Witnesses

end ContDiff

end

end

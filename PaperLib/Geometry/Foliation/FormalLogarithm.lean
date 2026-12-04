module

public import PaperLib.Geometry.Foliation.FormalExponential

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Formal Logarithm Map on Congruence Subgroups of Formal Automorphisms

This module constructs the formal logarithm map `MvPowerSeries.CoordAuto.formalLog` from
`CoordAuto.congruenceSubgroup σ ℝ 1` to `FormalVectorField.vanishingLieSubalgebra σ ℝ 2 (by omega)`
via the nilpotent Mercator polynomial on finite-dimensional total-degree truncations of
`(φ⁻¹)* - id`, and establishes:

- coefficientwise Mercator series expansion (`CoordAuto.formalLog_apply`,
  `CoordAuto.formalLog_apply_coeff`),
- vanishing on the identity (`CoordAuto.formalLog_one`),
- two-sided inverse correspondence with `MvPowerSeries.formalExp`
  (`CoordAuto.formalExp_formalLog`, `CoordAuto.formalLog_formalExp`),
- preservation of higher-order congruence filtrations (`CoordAuto.formalLog_mem_vanishing`),
- diffeological smoothness (`CoordAuto.dSmooth_formalLog`),
- the canonical bijection `formalExpCongruenceEquiv` between `vanishingLieSubalgebra σ ℝ k hk` and
  `CoordAuto.congruenceSubgroup σ ℝ (k - 1)` for `k ≥ 2`, and
- explicit quadratic-order non-triviality witnesses (`sq_pderiv_mem_vanishing_two`,
  `formalExp_sq_pderiv_mem_congruenceSubgroup`, `formalExp_sq_pderiv_ne_one`,
  `formalLog_formalExp_sq_pderiv`).

All definitions and theorems are universe-polymorphic (`Type*`) and rely solely on standard Lean
axioms.

## Main declarations

- `MvPowerSeries.CoordAuto.formalLog`: constructive formal logarithm map on
  `CoordAuto.congruenceSubgroup σ ℝ 1`.
- `MvPowerSeries.CoordAuto.formalLog_apply`, `MvPowerSeries.CoordAuto.formalLog_apply_coeff`:
  coefficientwise nilpotent logarithm expansion of `CoordAuto.formalLog φ`.
- `MvPowerSeries.CoordAuto.formalLog_one`: `CoordAuto.formalLog 1 = 0`.
- `MvPowerSeries.CoordAuto.formalExp_formalLog`, `MvPowerSeries.CoordAuto.formalLog_formalExp`:
  two-sided inverse identities between `formalExp` and `CoordAuto.formalLog`.
- `MvPowerSeries.CoordAuto.formalLog_mem_vanishing`: `CoordAuto.formalLog φ` vanishes to order at
  least `k` whenever `φ ∈ congruenceSubgroup σ ℝ (k - 1)` for `k ≥ 2`.
- `MvPowerSeries.CoordAuto.dSmooth_formalLog`: diffeological smoothness of `CoordAuto.formalLog`.
- `MvPowerSeries.formalExpCongruenceEquiv`, `MvPowerSeries.formalExpCongruenceEquiv_apply`,
  `MvPowerSeries.formalExpCongruenceEquiv_symm_apply`: canonical equivalence between formal vector
  fields vanishing to order `k ≥ 2` and the `(k - 1)`-th congruence subgroup.
-/

public section

open scoped ContDiff

namespace MvPowerSeries

/-! ### 1. Nilpotent logarithm on truncated substitution operators -/

section NilpLog

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x : E) : (A * B) x = A (B x) := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private lemma clm_one_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    (1 : E →L[ℝ] E) x = x := rfl

private noncomputable def nilpLog {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (m : ℕ) (N : 𝔸) : 𝔸 :=
  ∑ j ∈ Finset.Icc 1 m, (((-1 : ℝ) ^ (j - 1)) / (j : ℝ)) • N ^ j

private lemma exp_eq_sum_of_pow_eq_zero {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {m : ℕ} {A : 𝔸} (hA : A ^ (m + 1) = 0) :
    NormedSpace.exp A = ∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ • A ^ k := by
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).unique
    (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hk))
  rw [pow_add, hA, zero_mul, smul_zero]

private noncomputable def evalNilp {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {m : ℕ} {N : 𝔸}
    (hN : N ^ (m + 1) = 0) : PowerSeries ℝ →ₐ[ℝ] 𝔸 where
  toFun p := ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k p • N ^ k
  map_one' := by
    rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [PowerSeries.coeff_one, hk])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h)]; simp
  map_mul' p q := by
    have hpow0 : ∀ k, m + 1 ≤ k → N ^ k = 0 := fun k hk ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [pow_add, hN, zero_mul]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
    have hL : ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (p * q) • N ^ k =
        ∑ z ∈ (Finset.range (m + 1)).sigma Finset.antidiagonal,
          (PowerSeries.coeff z.2.1 p * PowerSeries.coeff z.2.2 q) • N ^ (z.2.1 + z.2.2) := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [PowerSeries.coeff_mul, Finset.sum_smul]
        exact Finset.sum_congr rfl fun ab hab ↦ by rw [Finset.mem_antidiagonal.mp hab]
    rw [hL, ← Finset.sum_product']
    have hfilt : ∑ xy ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)),
        (PowerSeries.coeff xy.1 p * PowerSeries.coeff xy.2 q) • N ^ (xy.1 + xy.2) =
        ∑ xy ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
          (fun xy ↦ xy.1 + xy.2 < m + 1),
          (PowerSeries.coeff xy.1 p * PowerSeries.coeff xy.2 q) • N ^ (xy.1 + xy.2) :=
      (Finset.sum_filter_of_ne fun xy _ hne ↦ by
        by_contra hlt; exact hne (by rw [hpow0 _ (not_lt.mp hlt), smul_zero])).symm
    rw [hfilt]
    refine Finset.sum_nbij' (fun z ↦ z.2) (fun xy ↦ ⟨xy.1 + xy.2, xy⟩)
      (fun z hz ↦ ?_) (fun xy hxy ↦ ?_) (fun z hz ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hz
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]; exact ⟨hxy.2, rfl⟩
    · rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hz; exact Sigma.ext hz.2 (by simp)
  map_zero' := by simp
  map_add' p q := by simp only [map_add, add_smul, Finset.sum_add_distrib]
  commutes' r := by
    rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [PowerSeries.coeff_C, hk])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h)]
    simp [Algebra.algebraMap_eq_smul_one]

private lemma evalNilp_pow_eq_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {m : ℕ} {N : 𝔸}
    (hN : N ^ (m + 1) = 0) {q : PowerSeries ℝ} (hq0 : PowerSeries.constantCoeff q = 0) :
    (evalNilp hN q) ^ (m + 1) = 0 := by
  have hfac : ∃ r : 𝔸, evalNilp hN q = N * r ∧ Commute N r := by
    refine ⟨∑ k ∈ Finset.Icc 1 m, PowerSeries.coeff k q • N ^ (k - 1), ?_,
      Commute.sum_right _ _ _ fun k _ ↦ (Commute.pow_right rfl _).smul_right _⟩
    change ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k q • N ^ k = _
    rw [Finset.sum_range_succ', pow_zero, PowerSeries.coeff_zero_eq_constantCoeff, hq0,
      zero_smul, add_zero, Finset.mul_sum]
    refine Finset.sum_nbij (fun r ↦ r + 1)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hr⟩)
      Nat.succ_injective.injOn
      (fun k hk ↦ ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by
        have h' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk); omega)),
        Nat.sub_add_cancel (Finset.mem_Icc.mp (Finset.mem_coe.mp hk)).1⟩) fun r _ ↦ ?_
    rw [Nat.add_sub_cancel, mul_smul_comm, ← pow_succ']
  rcases hfac with ⟨r, hr, hcr⟩; rw [hr, hcr.mul_pow, hN, zero_mul]

private lemma evalNilp_subst {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {m : ℕ} {N : 𝔸}
    (hN : N ^ (m + 1) = 0) (p : PowerSeries ℝ) {q : PowerSeries ℝ}
    (hsub : PowerSeries.HasSubst q) (hq0 : PowerSeries.constantCoeff q = 0) :
    evalNilp hN (p.subst q) = evalNilp (evalNilp_pow_eq_zero hN hq0) p := by
  have hcoeff_pow_zero : ∀ d k : ℕ, k < d → PowerSeries.coeff k (q ^ d) = 0 := fun d ↦ by
    induction d with
    | zero => intro k hk; omega
    | succ d ih =>
      intro k hk; rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases hb : ab.2 = 0
      · rw [hb, PowerSeries.coeff_zero_eq_constantCoeff, hq0, mul_zero]
      · rw [ih ab.1 (by omega), zero_mul]
  have hcoeff_sub : ∀ k ∈ Finset.range (m + 1), PowerSeries.coeff k (p.subst q) =
      ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff d p * PowerSeries.coeff k (q ^ d) :=
    fun k hk ↦ by
      rw [PowerSeries.coeff_subst' hsub p k,
        finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1))]
      · exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
      · intro d hd; rw [Function.mem_support] at hd; rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        exact hd (by rw [hcoeff_pow_zero d k (by rw [Finset.mem_range] at hk; omega), smul_zero])
  change ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (p.subst q) • N ^ k =
    ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff d p • (evalNilp hN q) ^ d
  calc ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (p.subst q) • N ^ k
      = ∑ k ∈ Finset.range (m + 1),
          (∑ d ∈ Finset.range (m + 1), PowerSeries.coeff d p * PowerSeries.coeff k (q ^ d)) •
            N ^ k := Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff_sub k hk]
    _ = ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff d p • evalNilp hN (q ^ d) := by
        simp only [Finset.sum_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        change _ = PowerSeries.coeff d p •
          ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (q ^ d) • N ^ k
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul]
    _ = ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff d p • (evalNilp hN q) ^ d :=
        Finset.sum_congr rfl fun d _ ↦ by rw [map_pow]

private lemma evalNilp_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {m : ℕ} {A : 𝔸} (hA : A ^ (m + 1) = 0) :
    evalNilp hA (PowerSeries.exp ℝ) = NormedSpace.exp A := by
  rw [exp_eq_sum_of_pow_eq_zero hA]
  change ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (PowerSeries.exp ℝ) • A ^ k = _
  exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.coeff_exp]; simp

private lemma evalNilp_log {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {m : ℕ} {N : 𝔸}
    (hN : N ^ (m + 1) = 0) : evalNilp hN (PowerSeries.log ℝ) = nilpLog m N := by
  change ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (PowerSeries.log ℝ) • N ^ k = _
  rw [Finset.sum_range_succ', PowerSeries.coeff_log, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    zero_smul, add_zero]
  refine Finset.sum_nbij (fun r ↦ r + 1)
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hr⟩)
    Nat.succ_injective.injOn
    (fun j hj ↦ ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by
      have h' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj); omega)),
      Nat.sub_add_cancel (Finset.mem_Icc.mp (Finset.mem_coe.mp hj)).1⟩) fun r _ ↦ ?_
  rw [PowerSeries.coeff_log, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r),
    Nat.add_sub_cancel]; simp [pow_add]

private lemma evalNilp_X {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {m : ℕ} {N : 𝔸}
    (hN : N ^ (m + 1) = 0) : evalNilp hN (PowerSeries.X : PowerSeries ℝ) = N := by
  cases m with
  | zero =>
    rw [pow_one] at hN
    change ∑ k ∈ Finset.range 1, PowerSeries.coeff k PowerSeries.X • N ^ k = N; simp [hN]
  | succ m =>
    change ∑ k ∈ Finset.range (m + 2), PowerSeries.coeff k PowerSeries.X • N ^ k = N
    rw [Finset.sum_eq_single 1 (fun k _ hk ↦ by simp [PowerSeries.coeff_X, hk])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp

private lemma exp_nilpLog {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {m : ℕ} {N : 𝔸} (hN : N ^ (m + 1) = 0) : NormedSpace.exp (nilpLog m N) = 1 + N := by
  have hsub := evalNilp_subst hN (PowerSeries.exp ℝ) PowerSeries.HasSubst.log
    (PowerSeries.constantCoeff_log (A := ℝ))
  rw [PowerSeries.subst_exp_log, map_add, map_one, evalNilp_X, evalNilp_exp] at hsub
  simpa only [evalNilp_log] using hsub.symm

private lemma nilpLog_exp_sub_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {m : ℕ} {A : 𝔸} (hA : A ^ (m + 1) = 0) :
    nilpLog m (NormedSpace.exp A - 1) = A := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_exp, map_one, sub_self]
  have hsub := evalNilp_subst hA (PowerSeries.log ℝ) PowerSeries.HasSubst.exp_sub_one h0
  rw [PowerSeries.subst_log_exp_sub_one, evalNilp_X, evalNilp_log] at hsub
  simpa only [map_sub, map_one, evalNilp_exp] using hsub.symm

private noncomputable def truncSubst {σ : Type*} [Finite σ] (m : ℕ) (φ : CoordAuto σ ℝ) :
    let _ := truncIdxFintype σ m
    TruncPoly σ m →L[ℝ] TruncPoly σ m :=
  truncAlgEquiv m φ⁻¹

private lemma truncSubst_truncMap {σ : Type*} [Finite σ] (m : ℕ) (φ : CoordAuto σ ℝ)
    (f : MvPowerSeries σ ℝ) :
    truncSubst m φ (truncMap m f) = truncMap m (CoordAuto.substAlgEquiv φ f) := by
  rw [truncSubst, truncAlgEquiv_truncMap, CoordAuto.algEquivHom_def,
    CoordAuto.substAlgEquiv_symm, inv_inv]

private lemma truncSubst_pow_mul_poly {σ : Type*} [Finite σ] (m : ℕ) (φ : CoordAuto σ ℝ)
    (n : ℕ) (v w : TruncPoly σ m) :
    let _ := truncIdxFintype σ m
    ((truncSubst m φ) ^ n) (truncMul m v w) =
      truncMul m (((truncSubst m φ) ^ n) v) (((truncSubst m φ) ^ n) w) := by
  let _ := truncIdxFintype σ m
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, clm_mul_apply, clm_mul_apply, ih]
    rw [truncMul_def, truncSubst_truncMap, map_mul, truncMap_mul, ← truncSubst_truncMap,
      ← truncSubst_truncMap, truncMap_truncLift, truncMap_truncLift]

private lemma substAlgEquiv_sub_mem_varsIdeal_pow_all {σ : Type*} [Finite σ] {k : ℕ} (hk : 2 ≤ k)
    {φ : CoordAuto σ ℝ} (hφ : φ ∈ CoordAuto.congruenceSubgroup σ ℝ (k - 1))
    (f : MvPowerSeries σ ℝ) :
    CoordAuto.substAlgEquiv φ f - f ∈ varsIdeal σ ℝ ^ k := by
  have hX : ∀ i : σ, CoordAuto.substAlgEquiv φ (X i) - X i ∈ varsIdeal σ ℝ ^ k := fun i ↦ by
    rw [mem_varsIdeal_pow_iff]; intro d hd
    rw [map_sub, CoordAuto.substAlgEquiv_apply,
      subst_X (hasSubst_of_constantCoeff_zero φ.constantCoeff_apply)]
    have hcoeff := congr_arg (fun F ↦ coeff d (F i))
      ((CoordAuto.mem_congruenceSubgroup_iff_of_pos (by omega)).mp hφ)
    rw [coeff_truncTotalFamily, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : d.degree ≤ k - 1) h]
      at hcoeff
    rw [hcoeff, sub_self]
  have hsplit : ∀ (a₁ a₂ b₁ b₂ : MvPowerSeries σ ℝ),
      a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := fun _ _ _ _ ↦ by ring
  have hprod : ∀ e : σ →₀ ℕ,
      CoordAuto.substAlgEquiv φ (monomial e (1 : ℝ)) - monomial e (1 : ℝ) ∈ varsIdeal σ ℝ ^ k := by
    intro e
    classical
    rw [monomial_one_eq_finsuppProd_X, Finsupp.prod]
    induction e.support using Finset.induction_on with
    | empty => rw [Finset.prod_empty, map_one, sub_self]; exact (varsIdeal σ ℝ ^ k).zero_mem
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, map_mul, hsplit]
      refine (varsIdeal σ ℝ ^ k).add_mem ((varsIdeal σ ℝ ^ k).mul_mem_right _ ?_)
        ((varsIdeal σ ℝ ^ k).mul_mem_left _ ih)
      induction (e a) with
      | zero => rw [pow_zero, map_one, sub_self]; exact (varsIdeal σ ℝ ^ k).zero_mem
      | succ r ihr =>
        rw [pow_succ, map_mul, hsplit]
        exact (varsIdeal σ ℝ ^ k).add_mem ((varsIdeal σ ℝ ^ k).mul_mem_right _ ihr)
          ((varsIdeal σ ℝ ^ k).mul_mem_left _ (hX a))
  let _ := truncIdxFintype σ k
  have hrem := Ideal.pow_le_pow_right (Nat.le_succ k) (sub_truncLift_truncMap_mem k f)
  have hrem_sub : CoordAuto.substAlgEquiv φ (f - truncLift k (truncMap k f)) -
      (f - truncLift k (truncMap k f)) ∈ varsIdeal σ ℝ ^ k := by
    refine (varsIdeal σ ℝ ^ k).sub_mem ?_ hrem
    rw [show CoordAuto.substAlgEquiv φ = CoordAuto.algEquivHom φ⁻¹ by
      rw [CoordAuto.algEquivHom_def, CoordAuto.substAlgEquiv_symm, inv_inv]]
    exact CoordAuto.algEquivHom_mem_varsIdeal_pow φ⁻¹ hrem
  have hpoly : CoordAuto.substAlgEquiv φ (truncLift k (truncMap k f)) -
      truncLift k (truncMap k f) ∈ varsIdeal σ ℝ ^ k := by
    change CoordAuto.substAlgEquiv φ (∑ e : TruncIdx σ k, monomial e.1 (coeff e.1 f)) -
      ∑ e : TruncIdx σ k, monomial e.1 (coeff e.1 f) ∈ varsIdeal σ ℝ ^ k
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    rw [show monomial e.1 (coeff e.1 f) = coeff e.1 f • monomial e.1 (1 : ℝ) by
      rw [← map_smul, smul_eq_mul, mul_one], map_smul, ← smul_sub, smul_eq_C_mul]
    exact (varsIdeal σ ℝ ^ k).mul_mem_left _ (hprod e.1)
  have heq : CoordAuto.substAlgEquiv φ f - f =
      (CoordAuto.substAlgEquiv φ (truncLift k (truncMap k f)) - truncLift k (truncMap k f)) +
      (CoordAuto.substAlgEquiv φ (f - truncLift k (truncMap k f)) -
        (f - truncLift k (truncMap k f))) := by rw [map_sub]; ring
  rw [heq]; exact (varsIdeal σ ℝ ^ k).add_mem hpoly hrem_sub

private lemma substAlgEquiv_sub_mem_varsIdeal_pow {σ : Type*} [Finite σ] {k r : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) {φ : CoordAuto σ ℝ}
    (hφ : φ ∈ CoordAuto.congruenceSubgroup σ ℝ (k - 1)) {f : MvPowerSeries σ ℝ}
    (hf : f ∈ varsIdeal σ ℝ ^ r) :
    CoordAuto.substAlgEquiv φ f - f ∈ varsIdeal σ ℝ ^ (r + k - 1) := by
  induction r generalizing f with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; simpa only [Nat.reduceAdd, Nat.add_sub_cancel_left] using
        substAlgEquiv_sub_mem_varsIdeal_pow_all hk hφ f
    · rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [map_mul, show ∀ x₁ x₂ y₁ y₂ : MvPowerSeries σ ℝ,
            x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) from fun _ _ _ _ ↦ by ring]
        refine (varsIdeal σ ℝ ^ (r + 1 + k - 1)).add_mem ?_ ?_
        · have h2 : CoordAuto.substAlgEquiv φ b ∈ varsIdeal σ ℝ ^ 1 := by
            rw [show CoordAuto.substAlgEquiv φ = CoordAuto.algEquivHom φ⁻¹ by
              rw [CoordAuto.algEquivHom_def, CoordAuto.substAlgEquiv_symm, inv_inv]]
            exact CoordAuto.algEquivHom_mem_varsIdeal_pow φ⁻¹ (by simpa only [pow_one] using hb)
          have hmul := Submodule.mul_mem_mul (ih (Nat.one_le_iff_ne_zero.mpr hr0) ha) h2
          rwa [← pow_add, show r + k - 1 + 1 = r + 1 + k - 1 by omega] at hmul
        · have hmul := Submodule.mul_mem_mul ha (substAlgEquiv_sub_mem_varsIdeal_pow_all hk hφ b)
          rw [← pow_add] at hmul
          exact Ideal.pow_le_pow_right (by omega : r + 1 + k - 1 ≤ r + k) hmul
      · rw [map_add, show ∀ a b c d : MvPowerSeries σ ℝ,
            a + b - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by ring]
        exact (varsIdeal σ ℝ ^ (r + 1 + k - 1)).add_mem hx hy

private lemma truncSubst_sub_one_pow_eq_zero {σ : Type*} [Finite σ] (m : ℕ)
    {φ : CoordAuto σ ℝ} (hφ : φ ∈ CoordAuto.congruenceSubgroup σ ℝ 1) :
    let _ := truncIdxFintype σ m
    (truncSubst m φ - 1) ^ (m + 1) = 0 := by
  let _ := truncIdxFintype σ m
  let Δ : Module.End ℝ (MvPowerSeries σ ℝ) := (CoordAuto.substAlgEquiv φ).toLinearMap - LinearMap.id
  have hiter : ∀ (j : ℕ) (f : MvPowerSeries σ ℝ),
      (((truncSubst m φ - 1) ^ (j + 1)) (truncMap m f)) = truncMap m ((Δ ^ (j + 1)) f) ∧
      (Δ ^ (j + 1)) f ∈ varsIdeal σ ℝ ^ (j + 2) := fun j ↦ by
    induction j with
    | zero =>
      intro f
      simp only [Nat.zero_add, pow_one]
      refine ⟨?_, ?_⟩
      · rw [sub_apply, clm_one_apply, truncSubst_truncMap, LinearMap.sub_apply, LinearMap.id_apply,
          AlgEquiv.toLinearMap_apply, map_sub]
      · exact substAlgEquiv_sub_mem_varsIdeal_pow_all le_rfl hφ f
    | succ j ih =>
      intro f; obtain ⟨h1, h2⟩ := ih f
      refine ⟨?_, ?_⟩
      · rw [pow_succ', clm_mul_apply, h1, sub_apply, clm_one_apply, truncSubst_truncMap, ← map_sub]
        symm; rw [pow_succ' Δ, mul_apply_eq_comp]; rfl
      · rw [pow_succ' Δ, mul_apply_eq_comp]
        change CoordAuto.substAlgEquiv φ ((Δ ^ (j + 1)) f) - (Δ ^ (j + 1)) f ∈ _
        simpa only [show j + 2 + 2 - 1 = j + 1 + 2 by omega] using
          substAlgEquiv_sub_mem_varsIdeal_pow le_rfl (by omega : 1 ≤ j + 2) hφ h2
  ext v d; rw [← truncMap_truncLift m v]
  obtain ⟨h1, h2⟩ := hiter m (truncLift m v)
  rw [h1, truncMap_eq_zero_of_mem (Ideal.pow_le_pow_right (by omega : m + 1 ≤ m + 2) h2)]; rfl

private lemma truncProj_nilpLog_truncSubst {σ : Type*} [Finite σ] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    {φ : CoordAuto σ ℝ} (hφ : φ ∈ CoordAuto.congruenceSubgroup σ ℝ 1) (v : TruncPoly σ m₂) :
    let _ := truncIdxFintype σ m₁; let _ := truncIdxFintype σ m₂
    truncProj h (nilpLog m₂ (truncSubst m₂ φ - 1) v) =
      nilpLog m₁ (truncSubst m₁ φ - 1) (truncProj h v) := by
  let _ := truncIdxFintype σ m₁; let _ := truncIdxFintype σ m₂
  have hinter : (truncProj h).comp (truncSubst m₂ φ - 1) =
      (truncSubst m₁ φ - 1).comp (truncProj h) := by
    ext w d
    have hw : w = truncMap m₂ (truncLift m₂ w) := (truncMap_truncLift m₂ w).symm
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    simp only [sub_apply, clm_one_apply, map_sub, truncSubst_truncMap]
    change coeff d.1 (CoordAuto.substAlgEquiv φ (truncLift m₂ w)) - _ =
      truncSubst m₁ φ (truncMap m₁ (truncLift m₂ w)) d - _
    rw [truncSubst_truncMap]; rfl
  have hpow : ∀ j : ℕ, truncProj h (((truncSubst m₂ φ - 1) ^ j) v) =
      ((truncSubst m₁ φ - 1) ^ j) (truncProj h v) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', clm_mul_apply, ← ContinuousLinearMap.comp_apply, hinter,
        ContinuousLinearMap.comp_apply, ih, pow_succ', clm_mul_apply]
  simp only [nilpLog, sum_apply, smul_apply, map_sum, map_smul, hpow]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right h) fun j hj1 hj2 ↦ ?_).symm
  rw [Finset.mem_Icc] at hj1 hj2
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m₁ + 1 ≤ j)
  rw [pow_add, truncSubst_sub_one_pow_eq_zero m₁ hφ, zero_mul, zero_apply, smul_zero]

private lemma nilpLog_truncSubst_leibniz {σ : Type*} [Finite σ] (m : ℕ)
    {φ : CoordAuto σ ℝ} (hφ : φ ∈ CoordAuto.congruenceSubgroup σ ℝ 1) (v w : TruncPoly σ m) :
    let _ := truncIdxFintype σ m
    nilpLog m (truncSubst m φ - 1) (truncMul m v w) =
      truncMul m (nilpLog m (truncSubst m φ - 1) v) w +
        truncMul m v (nilpLog m (truncSubst m φ - 1) w) := by
  let _ := truncIdxFintype σ m
  let N := truncSubst m φ - 1; let L := nilpLog m N
  have hN : N ^ (m + 1) = 0 := truncSubst_sub_one_pow_eq_zero m hφ
  have hLpow : L ^ (m + 1) = 0 := by
    have hfac : ∃ q, L = N * q ∧ Commute N q :=
      ⟨∑ j ∈ Finset.Icc 1 m, (((-1 : ℝ) ^ (j - 1)) / (j : ℝ)) • N ^ (j - 1),
        by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
            rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1],
        Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right rfl _).smul_right _⟩
    rcases hfac with ⟨q, hq, hcq⟩; rw [hq, hcq.mul_pow, hN, zero_mul]
  have hexpL : NormedSpace.exp L = truncSubst m φ := by
    simpa only [N, add_sub_cancel] using exp_nilpLog hN
  have hexp_mul_all : ∀ t : ℝ, NormedSpace.exp (t • L) (truncMul m v w) =
      truncMul m (NormedSpace.exp (t • L) v) (NormedSpace.exp (t • L) w) := by
    have hcoord : ∀ d : TruncIdx σ m, ∀ t : ℝ, NormedSpace.exp (t • L) (truncMul m v w) d =
        truncMul m (NormedSpace.exp (t • L) v) (NormedSpace.exp (t • L) w) d := fun d ↦ by
      let P : Polynomial ℝ :=
        (∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((k.factorial : ℝ)⁻¹ * ((L ^ k) (truncMul m v w) d)) * Polynomial.X ^ k) -
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          Polynomial.C ((a.factorial : ℝ)⁻¹ * (b.factorial : ℝ)⁻¹ *
            (truncMul m ((L ^ a) v) ((L ^ b) w) d)) * Polynomial.X ^ (a + b)
      have heval : ∀ t : ℝ, P.eval t = NormedSpace.exp (t • L) (truncMul m v w) d -
          truncMul m (NormedSpace.exp (t • L) v) (NormedSpace.exp (t • L) w) d := fun t ↦ by
        have hEsum : NormedSpace.exp (t • L) =
            ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℝ)⁻¹ * t ^ k) • L ^ k := by
          rw [exp_eq_sum_of_pow_eq_zero (by rw [smul_pow, hLpow, smul_zero])]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_pow, smul_smul]
        rw [hEsum]; change (Polynomial.evalRingHom t) P = _
        simp only [P, map_sub, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
        congr 1
        · simp only [sum_apply, smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        · change _ = (truncMulBilin m
              ((∑ k ∈ Finset.range (m + 1), ((k.factorial : ℝ)⁻¹ * t ^ k) • L ^ k) v)
              ((∑ k ∈ Finset.range (m + 1), ((k.factorial : ℝ)⁻¹ * t ^ k) • L ^ k) w)) d
          simp only [sum_apply, smul_apply]
          rw [map_sum (truncMulBilin m), sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_smul, smul_apply, Pi.smul_apply, map_sum, Finset.sum_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by
            rw [map_smul, Pi.smul_apply, smul_eq_mul, pow_add]
            change _ = (a.factorial : ℝ)⁻¹ * t ^ a *
              ((b.factorial : ℝ)⁻¹ * t ^ b * truncMul m ((L ^ a) v) ((L ^ b) w) d)
            ring
      have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
        ((Set.infinite_range_of_injective Nat.cast_injective).mono fun _ hx ↦ by
          rcases hx with ⟨n, rfl⟩
          change P.IsRoot (n : ℝ)
          rw [Polynomial.IsRoot.def, heval]
          have hE : NormedSpace.exp ((n : ℝ) • L) = (truncSubst m φ) ^ n := by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Nat.cast_succ, NormedSpace.exp_add_smul, one_smul, ih, hexpL, pow_succ]
          rw [hE, truncSubst_pow_mul_poly, sub_self])
      intro t; have h0 :=
        heval t; rw [hP0, Polynomial.eval_zero] at h0; exact (sub_eq_zero.mp h0.symm)
    exact fun t ↦ funext fun d ↦ hcoord d t
  have hd_u (x : TruncPoly σ m) :=
    (ContinuousLinearMap.apply ℝ (TruncPoly σ m) x).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const' L 0)
  have hdL := hd_u (truncMul m v w)
  have hdR := ((truncMulBilin m).hasFDerivAt.comp_hasDerivAt 0 (hd_u v)).clm_apply (hd_u w)
  have hfun : (⇑(ContinuousLinearMap.apply ℝ (TruncPoly σ m) (truncMul m v w)) ∘
      fun t : ℝ ↦ NormedSpace.exp (t • L)) =
      fun t : ℝ ↦ truncMulBilin m
        ((⇑(ContinuousLinearMap.apply ℝ (TruncPoly σ m) v) ∘ fun t : ℝ ↦ NormedSpace.exp (t • L)) t)
        ((⇑(ContinuousLinearMap.apply ℝ (TruncPoly σ m) w) ∘ fun t : ℝ ↦ NormedSpace.exp (t • L)) t)
          :=
    funext hexp_mul_all
  have hu := (hfun ▸ hdL).unique hdR
  change L (truncMul m v w) = truncMulBilin m (L v) w + truncMulBilin m v (L w)
  simpa only [Function.comp_apply, ContinuousLinearMap.apply_apply, zero_smul,
    NormedSpace.exp_zero, mul_one, clm_one_apply] using hu

private noncomputable def formalLogFun {σ : Type*} [Finite σ] (φ : CoordAuto σ ℝ)
    (f : MvPowerSeries σ ℝ) : MvPowerSeries σ ℝ :=
  fun d ↦
    let _ := truncIdxFintype σ d.degree
    (nilpLog d.degree (truncSubst d.degree φ - 1) (truncMap d.degree f)) ⟨d, le_rfl⟩

private lemma truncMap_formalLogFun {σ : Type*} [Finite σ] {φ : CoordAuto σ ℝ}
    (hφ : φ ∈ CoordAuto.congruenceSubgroup σ ℝ 1) (m : ℕ) (f : MvPowerSeries σ ℝ) :
    let _ := truncIdxFintype σ m
    truncMap m (formalLogFun φ f) = nilpLog m (truncSubst m φ - 1) (truncMap m f) := by
  let _ := truncIdxFintype σ m; ext d
  exact (congr_fun (truncProj_nilpLog_truncSubst d.2 hφ (truncMap m f)) ⟨d.1, le_rfl⟩).symm

private noncomputable def formalLogDeriv {σ : Type*} [Finite σ]
    (φ : CoordAuto.congruenceSubgroup σ ℝ 1) : FormalVectorField σ ℝ where
  toFun := formalLogFun φ.1
  map_add' f g := by
    ext d; let _ := truncIdxFintype σ d.degree
    have h1 := congr_fun (truncMap_formalLogFun φ.2 d.degree (f + g)) ⟨d, le_rfl⟩
    rw [map_add, map_add, Pi.add_apply, ← truncMap_formalLogFun φ.2,
      ← truncMap_formalLogFun φ.2] at h1; exact h1
  map_smul' r f := by
    ext d; let _ := truncIdxFintype σ d.degree
    have h1 := congr_fun (truncMap_formalLogFun φ.2 d.degree (r • f)) ⟨d, le_rfl⟩
    rw [map_smul, map_smul, Pi.smul_apply, ← truncMap_formalLogFun φ.2] at h1; exact h1
  map_one_eq_zero' := by
    ext d; let _ := truncIdxFintype σ d.degree
    have hN1 : (truncSubst d.degree φ.1 - 1) (truncMap d.degree 1) = 0 := by
      rw [sub_apply, clm_one_apply, truncSubst_truncMap, map_one, sub_self]
    have h1 := congr_fun (truncMap_formalLogFun φ.2 d.degree 1) ⟨d, le_rfl⟩
    change coeff d (formalLogFun φ.1 1) = 0
    change coeff d (formalLogFun φ.1 1) = _ at h1
    rw [h1, nilpLog, sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1)
    rw [smul_apply, Pi.smul_apply, pow_succ, clm_mul_apply, hN1, map_zero, Pi.zero_apply, smul_zero]
  leibniz' f g := by
    ext d; let _ := truncIdxFintype σ d.degree
    have h1 := congr_fun (truncMap_formalLogFun φ.2 d.degree (f * g)) ⟨d, le_rfl⟩
    rw [truncMap_mul, nilpLog_truncSubst_leibniz d.degree φ.2, ← truncMap_formalLogFun φ.2,
      ← truncMap_formalLogFun φ.2, ← truncMap_mul, ← truncMap_mul, ← map_add] at h1
    change coeff d (formalLogFun φ.1 (f * g)) =
      coeff d (f * formalLogFun φ.1 g + g * formalLogFun φ.1 f)
    change coeff d (formalLogFun φ.1 (f * g)) =
      coeff d (formalLogFun φ.1 f * g + f * formalLogFun φ.1 g) at h1
    rw [h1, map_add, map_add, add_comm, mul_comm (formalLogFun φ.1 f) g]

private lemma formalLogDeriv_mem_vanishing {σ : Type*} [Finite σ] {k : ℕ} (hk : 2 ≤ k)
    {φ : CoordAuto.congruenceSubgroup σ ℝ 1}
    (hφ : φ.1 ∈ CoordAuto.congruenceSubgroup σ ℝ (k - 1)) :
    formalLogDeriv φ ∈ FormalVectorField.vanishingSubmodule σ ℝ k := by
  rw [FormalVectorField.mem_vanishingSubmodule_iff]; intro i d hd
  let _ := truncIdxFintype σ d.degree
  have h1 : (truncSubst d.degree φ.1 - 1) (truncMap d.degree (X i)) = 0 := by
    rw [sub_apply, clm_one_apply, truncSubst_truncMap, ← map_sub]
    exact truncMap_eq_zero_of_mem (Ideal.pow_le_pow_right (by omega : d.degree + 1 ≤ k)
      (substAlgEquiv_sub_mem_varsIdeal_pow_all hk hφ (X i)))
  have htr := congr_fun (truncMap_formalLogFun φ.2 d.degree (X i)) ⟨d, le_rfl⟩
  change coeff d (formalLogFun φ.1 (X i)) = 0
  change coeff d (formalLogFun φ.1 (X i)) = _ at htr
  rw [htr, nilpLog, sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1)
  rw [smul_apply, Pi.smul_apply, pow_succ, clm_mul_apply, h1, map_zero, Pi.zero_apply, smul_zero]

private lemma truncSubst_formalExp {σ : Type*} [Fintype σ] (m : ℕ)
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl) :
    let _ := truncIdxFintype σ m
    truncSubst m (CoordAuto.formalExp D) = NormedSpace.exp (truncDeriv m D.1) := by
  let _ := truncIdxFintype σ m
  have hD := (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2
  have hinter : ∀ (m₁ m₂ : ℕ) (h : m₁ ≤ m₂) (v : TruncPoly σ m₂),
      let _ := truncIdxFintype σ m₁; let _ := truncIdxFintype σ m₂
      truncProj h (NormedSpace.exp (truncDeriv m₂ D.1) v) =
        NormedSpace.exp (truncDeriv m₁ D.1) (truncProj h v) := fun m₁ m₂ h v ↦ by
    let _ := truncIdxFintype σ m₁; let _ := truncIdxFintype σ m₂
    have hc : (truncProj h).comp (truncDeriv m₂ D.1) = (truncDeriv m₁ D.1).comp (truncProj h) := by
      ext w e
      have hw : w = truncMap m₂ (truncLift m₂ w) := (truncMap_truncLift m₂ w).symm
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      conv_lhs => rw [hw]
      conv_rhs => rw [hw]
      rw [truncDeriv_truncMap m₂ hD]; exact congr_fun (truncDeriv_truncMap m₁ hD _).symm e
    exact congr_fun (congr_arg DFunLike.coe
      (clm_comp_exp_eq_exp_comp (truncProj h) (truncDeriv m₂ D.1) (truncDeriv m₁ D.1) hc)) v
  ext v d
  have hv : v = truncMap m (truncLift m v) := (truncMap_truncLift m v).symm
  conv_lhs => rw [hv]
  rw [truncSubst_truncMap]
  change coeff d.1 (CoordAuto.substAlgEquiv (CoordAuto.formalExp D) (truncLift m v)) = _
  rw [CoordAuto.substAlgEquiv_formalExp]
  have hp : truncProj d.2 (truncMap m (truncLift m v)) = truncMap d.1.degree (truncLift m v) := rfl
  have heq := congr_fun (hinter d.1.degree m d.2 (truncMap m (truncLift m v))) ⟨d.1, le_rfl⟩
  rw [hp, ← hv] at heq
  exact heq.symm

end NilpLog

/-! ### 2. Public formal logarithm API, congruence equivalence, and quadratic witness -/

section FormalLog

namespace CoordAuto

/-- The constructive formal logarithm map on `CoordAuto.congruenceSubgroup σ ℝ 1`, sending each
formal coordinate automorphism tangent to the identity to its infinitesimal generator vanishing to
order at least `2`. -/
noncomputable def formalLog {σ : Type*} [Fintype σ]
    (φ : CoordAuto.congruenceSubgroup σ ℝ 1) :
    FormalVectorField.vanishingLieSubalgebra σ ℝ 2 (by omega) :=
  ⟨formalLogDeriv φ,
    (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
      (formalLogDeriv_mem_vanishing (by omega) φ.2)⟩

/-- Coefficientwise Mercator series formula for `(formalLog φ).1 f`. -/
@[simp]
theorem formalLog_apply {σ : Type*} [Fintype σ]
    (φ : CoordAuto.congruenceSubgroup σ ℝ 1) (f : MvPowerSeries σ ℝ) (d : σ →₀ ℕ) :
    coeff d ((formalLog φ).1 f) =
      ∑ j ∈ Finset.Icc 1 d.degree,
        (((-1 : ℝ) ^ (j - 1)) / (j : ℝ)) *
          coeff d ((((CoordAuto.substAlgEquiv φ.1).toLinearMap - LinearMap.id :
            MvPowerSeries σ ℝ →ₗ[ℝ] MvPowerSeries σ ℝ) ^ j) f) := by
  let m := d.degree; let _ := truncIdxFintype σ m
  let Δ : MvPowerSeries σ ℝ →ₗ[ℝ] MvPowerSeries σ ℝ :=
    (CoordAuto.substAlgEquiv φ.1).toLinearMap - LinearMap.id
  have hpow : ∀ j : ℕ, ((truncSubst m φ.1 - 1) ^ j) (truncMap m f) = truncMap m ((Δ ^ j) f) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', clm_mul_apply, ih, sub_apply, clm_one_apply, truncSubst_truncMap, ← map_sub,
        pow_succ']; rfl
  have h1 := congr_fun (truncMap_formalLogFun φ.2 m f) ⟨d, le_rfl⟩
  change coeff d ((formalLog φ).1 f) =
    nilpLog m (truncSubst m φ.1 - 1) (truncMap m f) ⟨d, le_rfl⟩ at h1
  rw [h1, nilpLog, sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, Pi.smul_apply, hpow j, smul_eq_mul]; rfl

/-- Coefficientwise Mercator series formula for the `i`-th component `(formalLog φ).1 (X i)`. -/
theorem formalLog_apply_coeff {σ : Type*} [Fintype σ]
    (φ : CoordAuto.congruenceSubgroup σ ℝ 1) (i : σ) (d : σ →₀ ℕ) :
    coeff d ((formalLog φ).1 (X i)) =
      ∑ j ∈ Finset.Icc 1 d.degree,
        (((-1 : ℝ) ^ (j - 1)) / (j : ℝ)) *
          coeff d ((((CoordAuto.substAlgEquiv φ.1).toLinearMap - LinearMap.id :
            MvPowerSeries σ ℝ →ₗ[ℝ] MvPowerSeries σ ℝ) ^ j) (X i)) :=
  formalLog_apply φ (X i) d

/-- The formal logarithm of the identity automorphism is zero. -/
@[simp]
theorem formalLog_one {σ : Type*} [Fintype σ] :
    formalLog (1 : CoordAuto.congruenceSubgroup σ ℝ 1) = 0 := by
  refine Subtype.ext (Derivation.ext fun f ↦ ?_); ext d
  let _ := truncIdxFintype σ d.degree
  have h1 := congr_fun (truncMap_formalLogFun (1 : CoordAuto.congruenceSubgroup σ ℝ 1).2 d.degree f)
    ⟨d, le_rfl⟩
  have hsub1 : truncSubst d.degree (1 : CoordAuto σ ℝ) = 1 := by
    rw [truncSubst, inv_one, truncAlgEquiv_one]
  change coeff d (formalLogFun (1 : CoordAuto σ ℝ) f) = 0
  change coeff d (formalLogFun (1 : CoordAuto σ ℝ) f) = _ at h1
  rw [OneMemClass.coe_one] at h1
  rw [h1, hsub1, sub_self, nilpLog, sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [smul_apply, Pi.smul_apply, zero_pow (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1),
      zero_apply, Pi.zero_apply, smul_zero]

/-- `formalExp` is a left inverse to `CoordAuto.formalLog` on `CoordAuto.congruenceSubgroup σ ℝ 1`.
-/
theorem formalExp_formalLog {σ : Type*} [Fintype σ]
    (φ : CoordAuto.congruenceSubgroup σ ℝ 1) :
    formalExp ⟨(formalLog φ).1, (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
      (FormalVectorField.vanishingSubmodule_antitone (by omega : 1 ≤ 2)
        ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp (formalLog φ).2))⟩ = φ.1 := by
  have hL1 : (formalLog φ).1 ∈ FormalVectorField.vanishingSubmodule σ ℝ 1 :=
    FormalVectorField.vanishingSubmodule_antitone (by omega : 1 ≤ 2)
      ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp (formalLog φ).2)
  refine DFunLike.ext _ _ fun i ↦ ?_; ext d
  let _ := truncIdxFintype σ d.degree
  have hD : truncDeriv d.degree (formalLog φ).1 =
      nilpLog d.degree (truncSubst d.degree φ.1 - 1) := by
    ext v e
    have hv : v = truncMap d.degree (truncLift d.degree v) := (truncMap_truncLift d.degree v).symm
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    rw [truncDeriv_truncMap d.degree hL1]
    exact congr_fun (truncMap_formalLogFun φ.2 d.degree (truncLift d.degree v)) e
  rw [formalExp_apply_coeff, hD]
  dsimp only
  rw [exp_nilpLog (truncSubst_sub_one_pow_eq_zero d.degree φ.2),
    add_sub_cancel, truncSubst_truncMap, CoordAuto.substAlgEquiv_apply,
    subst_X (hasSubst_of_constantCoeff_zero φ.1.constantCoeff_apply)]; rfl

/-- `CoordAuto.formalLog` is a left inverse to `formalExp` on vector fields vanishing to order at
least `2`. -/
theorem formalLog_formalExp {σ : Type*} [Fintype σ]
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 2 (by omega)) :
    formalLog ⟨formalExp ⟨D.1, (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
        (FormalVectorField.vanishingSubmodule_antitone (by omega : 1 ≤ 2)
          ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2))⟩,
      formalExp_mem_congruenceSubgroup (by omega : 2 ≤ 2)
        ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2)⟩ = D := by
  have hD2 := (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2
  have hD1 := FormalVectorField.vanishingSubmodule_antitone (by omega : 1 ≤ 2) hD2
  let D1 : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl :=
    ⟨D.1, (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr hD1⟩
  refine Subtype.ext (Derivation.ext fun f ↦ ?_); ext d
  let _ := truncIdxFintype σ d.degree
  have hA_pow : (truncDeriv d.degree D.1) ^ (d.degree + 1) = 0 := by
    have hiter : ∀ (j : ℕ) (g : MvPowerSeries σ ℝ),
        ((truncDeriv d.degree D.1) ^ (j + 1)) (truncMap d.degree g) =
          truncMap d.degree (((D.1.toLinearMap) ^ (j + 1)) g) ∧
        (((D.1.toLinearMap) ^ (j + 1)) g) ∈ varsIdeal σ ℝ ^ (j + 2) := fun j ↦ by
      induction j with
      | zero =>
        intro g
        simp only [Nat.zero_add, pow_one]
        refine ⟨truncDeriv_truncMap d.degree hD1 g, ?_⟩
        have hg1 : g - C (constantCoeff g) ∈ varsIdeal σ ℝ ^ 1 := by
          rw [mem_varsIdeal_pow_iff]; intro e he
          rw [(Finsupp.degree_eq_zero_iff e).mp (Nat.lt_one_iff.mp he)]
          simp [coeff_zero_eq_constantCoeff]
        have hDg : D.1 g = D.1 (g - C (constantCoeff g)) := by
          rw [map_sub, show C (constantCoeff g) =
            algebraMap ℝ (MvPowerSeries σ ℝ) (constantCoeff g) from rfl,
            Derivation.map_algebraMap, sub_zero]
        change D.1 g ∈ varsIdeal σ ℝ ^ 2
        rw [hDg]
        exact FormalVectorField.vanishingSubmodule_apply_mem_varsIdeal_pow hD2 hg1
      | succ j ih =>
        intro g; obtain ⟨h1, h2⟩ := ih g
        refine ⟨?_, ?_⟩
        · rw [pow_succ', clm_mul_apply, h1, truncDeriv_truncMap d.degree hD1,
            pow_succ' D.1.toLinearMap (j + 1)]; rfl
        · rw [pow_succ' D.1.toLinearMap (j + 1)]
          change D.1 ((D.1.toLinearMap ^ (j + 1)) g) ∈ _
          simpa only [show j + 2 + 2 - 1 = j + 1 + 2 by omega] using
            FormalVectorField.vanishingSubmodule_apply_mem_varsIdeal_pow hD2 h2
    ext v e; rw [← truncMap_truncLift d.degree v]
    obtain ⟨h1, h2⟩ := hiter d.degree (truncLift d.degree v)
    rw [h1, truncMap_eq_zero_of_mem (Ideal.pow_le_pow_right (by omega : d.degree + 1 ≤ d.degree + 2)
      h2)]; rfl
  have h1 := congr_fun (truncMap_formalLogFun
    (formalExp_mem_congruenceSubgroup (D := D1) (by omega : 2 ≤ 2) hD2) d.degree f) ⟨d, le_rfl⟩
  rw [truncSubst_formalExp, nilpLog_exp_sub_one hA_pow, truncDeriv_truncMap d.degree hD1] at h1
  exact h1

/-- If `φ` lies in the `(k - 1)`-th congruence subgroup (`k ≥ 2`), then `CoordAuto.formalLog φ`
vanishes to order at least `k`. -/
theorem formalLog_mem_vanishing {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {φ : CoordAuto.congruenceSubgroup σ ℝ 1}
    (hφ : φ.1 ∈ CoordAuto.congruenceSubgroup σ ℝ (k - 1)) :
    (formalLog φ).1 ∈ FormalVectorField.vanishingSubmodule σ ℝ k :=
  formalLogDeriv_mem_vanishing hk hφ

/-- The formal logarithm map is diffeologically smooth. -/
theorem dSmooth_formalLog {σ : Type*} [Fintype σ] :
    @Diffeology.DSmooth _ _ _ (FormalVectorField.vanishingDiffeology σ 2 (by omega))
      (formalLog (σ := σ)) := by
  classical
  let _ : DiffeologicalSpace (FormalVectorField.vanishingLieSubalgebra σ ℝ 2 (by omega)) :=
    FormalVectorField.vanishingDiffeology σ 2 (by omega)
  rw [Diffeology.dSmooth_iff]; intro n p hp
  rw [TauCeti.Diffeology.isPlot_subtype_iff, CoordAuto.isPlot_iff] at hp
  rw [FormalVectorField.isPlot_vanishingDiffeology_iff]; intro i d
  let m := d.degree; let _ := truncIdxFintype σ m
  have hsubst : ContDiff ℝ ∞ (fun u ↦ truncSubst m (p u).1) := by
    rw [contDiff_clm_apply_iff]; intro v; rw [contDiff_pi]; intro e
    rw [show (fun u ↦ truncSubst m (p u).1 v e) =
        fun u ↦ coeff e.1 (substComp (fun _ : σ ↦ truncLift m v)
          ((p u).1 : σ → MvPowerSeries σ ℝ) i)
      from funext fun u ↦ by
        conv_lhs => rw [← truncMap_truncLift m v]
        rw [truncSubst_truncMap, CoordAuto.substAlgEquiv_apply, substComp_apply]; rfl]
    exact CoordAuto.contDiff_coeff_substComp (fun _ _ ↦ contDiff_const) hp
      (fun u j ↦ (p u).1.constantCoeff_apply j) i e.1
  let evalCLM : (TruncPoly σ m →L[ℝ] TruncPoly σ m) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj ⟨d, le_rfl⟩).comp
      (ContinuousLinearMap.apply ℝ (TruncPoly σ m) (truncMap m (X i)))
  simp only [Function.comp_apply]
  rw [show (fun u ↦ coeff d ((formalLog (p u)).1 (X i))) =
      fun u ↦ evalCLM (nilpLog m (truncSubst m (p u).1 - 1)) from funext fun u ↦
    congr_fun (truncMap_formalLogFun (p u).2 m (X i)) ⟨d, le_rfl⟩]
  exact evalCLM.contDiff.comp
    (ContDiff.sum fun j _ ↦ ((hsubst.sub contDiff_const).pow j).const_smul _)

end CoordAuto

/-- Canonical bijection between formal vector fields vanishing to order at least `k ≥ 2` and the
`(k - 1)`-th congruence subgroup of `CoordAuto σ ℝ`, induced by `formalExp` and
`CoordAuto.formalLog`. -/
@[expose]
noncomputable def formalExpCongruenceEquiv (σ : Type*) [Fintype σ] (k : ℕ) (hk : 2 ≤ k) :
    FormalVectorField.vanishingLieSubalgebra σ ℝ k (by omega) ≃
      CoordAuto.congruenceSubgroup σ ℝ (k - 1) where
  toFun D :=
    ⟨CoordAuto.formalExp ⟨D.1, (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
        (FormalVectorField.vanishingSubmodule_antitone (by omega : 1 ≤ k)
          ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2))⟩,
      CoordAuto.formalExp_mem_congruenceSubgroup hk
        ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2)⟩
  invFun φ :=
    ⟨(CoordAuto.formalLog
        ⟨φ.1, CoordAuto.congruenceSubgroup_antitone σ ℝ (by omega : 1 ≤ k - 1) φ.2⟩).1,
      (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
        (CoordAuto.formalLog_mem_vanishing (φ := ⟨φ.1,
          CoordAuto.congruenceSubgroup_antitone σ ℝ (by omega : 1 ≤ k - 1) φ.2⟩) hk φ.2)⟩
  left_inv D := by
    ext : 1
    exact congr_arg
      (fun E : FormalVectorField.vanishingLieSubalgebra σ ℝ 2 (by omega) ↦
        (E : FormalVectorField σ ℝ))
      (CoordAuto.formalLog_formalExp
        ⟨D.1, (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
          (FormalVectorField.vanishingSubmodule_antitone (by omega : 2 ≤ k)
            ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2))⟩)
  right_inv φ := by
    ext : 1
    exact CoordAuto.formalExp_formalLog
      ⟨φ.1, CoordAuto.congruenceSubgroup_antitone σ ℝ (by omega : 1 ≤ k - 1) φ.2⟩

/-- Evaluation formula for `formalExpCongruenceEquiv`. -/
@[simp]
theorem formalExpCongruenceEquiv_apply (σ : Type*) [Fintype σ] (k : ℕ) (hk : 2 ≤ k)
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ k (by omega)) :
    (formalExpCongruenceEquiv σ k hk D : CoordAuto σ ℝ) =
      CoordAuto.formalExp ⟨D.1, (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
        (FormalVectorField.vanishingSubmodule_antitone (by omega : 1 ≤ k)
          ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2))⟩ := rfl

/-- Inverse evaluation formula for `formalExpCongruenceEquiv`. -/
@[simp]
theorem formalExpCongruenceEquiv_symm_apply (σ : Type*) [Fintype σ] (k : ℕ) (hk : 2 ≤ k)
    (φ : CoordAuto.congruenceSubgroup σ ℝ (k - 1)) :
    ((formalExpCongruenceEquiv σ k hk).symm φ : FormalVectorField σ ℝ) =
      (CoordAuto.formalLog
        ⟨φ.1, CoordAuto.congruenceSubgroup_antitone σ ℝ (by omega : 1 ≤ k - 1) φ.2⟩).1 :=
  rfl

/-- The one-variable formal vector field `X₀² ∂₀` vanishes to order at least `2`. -/
theorem sq_pderiv_mem_vanishing_two :
    ((X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 • pderiv (0 : Fin 1)) ∈
      FormalVectorField.vanishingSubmodule (Fin 1) ℝ 2 := by
  rw [FormalVectorField.mem_vanishingSubmodule_iff]; intro i d hd; fin_cases i
  have hsq : (X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 =
      monomial (Finsupp.single (0 : Fin 1) 2) (1 : ℝ) := by
    rw [pow_two]; change monomial _ _ * monomial _ _ = _
    rw [monomial_mul_monomial, mul_one, ← Finsupp.single_add]
  change coeff d (((X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 • pderiv (0 : Fin 1)) (X (0 : Fin 1))) = 0
  simp only [_root_.smul_apply, pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one, hsq,
    coeff_monomial]
  split_ifs with h
  · exfalso; rw [h, Finsupp.degree_single] at hd; exact lt_irrefl 2 hd
  · rfl

/-- The formal exponential of `X₀² ∂₀` on `Fin 1` lies in
`CoordAuto.congruenceSubgroup (Fin 1) ℝ 1`. -/
theorem formalExp_sq_pderiv_mem_congruenceSubgroup :
    CoordAuto.formalExp ⟨(X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 • pderiv (0 : Fin 1),
      (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
        (FormalVectorField.vanishingSubmodule_antitone (by omega : 1 ≤ 2)
          sq_pderiv_mem_vanishing_two)⟩ ∈ CoordAuto.congruenceSubgroup (Fin 1) ℝ 1 :=
  CoordAuto.formalExp_mem_congruenceSubgroup (by omega : 2 ≤ 2) sq_pderiv_mem_vanishing_two

/-- The formal exponential of `X₀² ∂₀` on `Fin 1` is nontrivial. -/
theorem formalExp_sq_pderiv_ne_one :
    CoordAuto.formalExp ⟨(X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 • pderiv (0 : Fin 1),
      (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
        (FormalVectorField.vanishingSubmodule_antitone (by omega : 1 ≤ 2)
          sq_pderiv_mem_vanishing_two)⟩ ≠ 1 := by
  intro h
  let D2 : FormalVectorField.vanishingLieSubalgebra (Fin 1) ℝ 2 (by omega) :=
    ⟨(X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 • pderiv (0 : Fin 1),
      (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr sq_pderiv_mem_vanishing_two⟩
  have hlog := CoordAuto.formalLog_formalExp D2
  have hsub : (⟨CoordAuto.formalExp ⟨D2.1,
    (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
        (FormalVectorField.vanishingSubmodule_antitone (by omega : 1 ≤ 2)
          ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D2.2))⟩,
      CoordAuto.formalExp_mem_congruenceSubgroup (by omega : 2 ≤ 2)
        ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D2.2)⟩ :
      CoordAuto.congruenceSubgroup (Fin 1) ℝ 1) = 1 := Subtype.ext h
  rw [hsub, CoordAuto.formalLog_one] at hlog
  have h0 := congr_arg (fun D : FormalVectorField.vanishingLieSubalgebra (Fin 1) ℝ 2 (by omega) ↦
    coeff (Finsupp.single (0 : Fin 1) 2) (D.1 (X 0))) hlog
  have hsq : (X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 =
      monomial (Finsupp.single (0 : Fin 1) 2) (1 : ℝ) := by
    rw [pow_two]; change monomial _ _ * monomial _ _ = _
    rw [monomial_mul_monomial, mul_one, ← Finsupp.single_add]
  simp [D2, hsq] at h0

/-- Applying `CoordAuto.formalLog` to `formalExp (X₀² ∂₀)` recovers `X₀² ∂₀`. -/
theorem formalLog_formalExp_sq_pderiv :
    CoordAuto.formalLog
      ⟨CoordAuto.formalExp ⟨(X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 • pderiv (0 : Fin 1),
          (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
            (FormalVectorField.vanishingSubmodule_antitone (by omega : 1 ≤ 2)
              sq_pderiv_mem_vanishing_two)⟩,
        formalExp_sq_pderiv_mem_congruenceSubgroup⟩ =
      ⟨(X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 • pderiv (0 : Fin 1),
        (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr sq_pderiv_mem_vanishing_two⟩ :=
  CoordAuto.formalLog_formalExp ⟨(X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 • pderiv (0 : Fin 1),
    (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr sq_pderiv_mem_vanishing_two⟩

end FormalLog

end MvPowerSeries

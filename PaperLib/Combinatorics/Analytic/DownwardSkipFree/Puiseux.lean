module

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Analytic.DownwardSkipFree.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic
public import TauCeti.RingTheory.PowerSeries.Rescale
public import TauCeti.RingTheory.PowerSeries.SubstInv

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Bounded-Increment DSF Puiseux Factorization and Catalan Witness

This module develops the bounded-increment Puiseux factorization of the downward skip-free (DSF)
walk kernel $1 - s P(u)$ over `TauCeti.puiseuxField K` for an algebraically closed field $K$ of
characteristic $0$, proves the symmetric-power identity for the large Puiseux roots, and exhibits
the concrete Catalan specialization $p_{-1} = p_1 = 1$.

## Main declarations

- `Combinatorics.dsfLargeAuxPoly`, `Combinatorics.dsfLargeParam`,
  `Combinatorics.isUnit_coeff_one_dsfLargeParam`, `Combinatorics.dsfLargeInvSeries`,
  `Combinatorics.dsfSmallRoot`, `Combinatorics.dsfLargeInvBranch`,
  `Combinatorics.dsfLargeRoot`, `Combinatorics.dsfKernelLaurent`,
  `Combinatorics.dsfKernelPoly`.
- `Combinatorics.dsfLargeRoot_satisfies_kernel`, `Combinatorics.dsfSmallRoot_satisfies_kernel`,
  `Combinatorics.dsfKernelLaurent_eq_prod`, `Combinatorics.one_sub_sum_archSeries_eq_prod`,
  `Combinatorics.coeff_sum_largeRoot_inv_pow`, `Combinatorics.exists_dsfPuiseuxRoots`.
- `Combinatorics.dsfCatalanWeights`, `Combinatorics.dsfExcursionSeries_catalan`,
  `Combinatorics.coeff_dsfExcursionSeries_catalan`.
-/

@[expose] public section

open scoped Finset LaurentPolynomial LaurentSeries PowerSeries
open PowerSeries (C X coeff constantCoeff HasSubst)

namespace Combinatorics

/-! ### Bounded-increment Puiseux factorization -/

section PuiseuxFactorization

open TauCeti (puiseuxField)
open TauCeti.puiseuxField (levelEmbedding)

/-- The auxiliary polynomial $\sum_{j=1}^{d+1} (p_{d-j} / p_d) X^j \in K[X]$ inside
$(1 + \cdots)^{-1/d}$. -/
noncomputable def dsfLargeAuxPoly {K : Type*} [Field K] (p : ℤ → K) (d : ℕ) : Polynomial K :=
  ∑ j ∈ Finset.Icc 1 (d + 1), Polynomial.C (p ((d : ℤ) - j) / p d) * Polynomial.X ^ j

/-- The formal reparametrization $\sigma(V) = V \bigl(1 + \sum_{j=1}^{d+1} \frac{p_{d-j}}{p_d}
V^j\bigr)^{-1/d} \in K\llbracket X \rrbracket$. -/
noncomputable def dsfLargeParam {K : Type*} [Field K] [Algebra ℚ K] (p : ℤ → K) (d : ℕ) :
    K⟦X⟧ :=
  X * PowerSeries.oneAddPow (-(d : K)⁻¹) (dsfLargeAuxPoly p d : K⟦X⟧)

/-- The linear coefficient of `dsfLargeParam p d` is `1`, hence a unit. -/
theorem isUnit_coeff_one_dsfLargeParam {K : Type*} [Field K] [Algebra ℚ K]
    (p : ℤ → K) (d : ℕ) : IsUnit (coeff 1 (dsfLargeParam p d)) := by
  have haux0 : constantCoeff (dsfLargeAuxPoly p d : K⟦X⟧) = 0 := by
    simp [dsfLargeAuxPoly]
  rw [dsfLargeParam, PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_oneAddPow _ haux0]
  exact isUnit_one

/-- The compositional inverse series $V(\sigma) \in K\llbracket X \rrbracket$ of $\sigma(V)$. -/
noncomputable def dsfLargeInvSeries {K : Type*} [Field K] [Algebra ℚ K] (p : ℤ → K) (d : ℕ) :
    K⟦X⟧ :=
  (dsfLargeParam p d).substInvOfIsUnit (isUnit_coeff_one_dsfLargeParam p d)

/-- The small root $U_0(s) = U(s)$ embedded at level $1$ in `TauCeti.puiseuxField K`. -/
noncomputable def dsfSmallRoot {K : Type*} [Field K] (p : ℤ → K) : puiseuxField K :=
  levelEmbedding K 1 (dsfExcursionSeries p : K⸨X⸩)

/-- A large-root branch $V(\omega (p_d s)^{1/d}) \in K\llbracket X \rrbracket$ in the uniformizer
$s^{1/d}$, where $\omega \in K$ is a $d$-th root of unity and $r^d = p_d$. -/
noncomputable def dsfLargeInvBranch {K : Type*} [Field K] [Algebra ℚ K] (p : ℤ → K) (d : ℕ)
    (ω r : K) : K⟦X⟧ :=
  PowerSeries.rescale (ω * r) (dsfLargeInvSeries p d)

/-- The $i$-th large root $U_i(s) = V(\omega r s^{1/d})^{-1}$ in `TauCeti.puiseuxField K`. -/
noncomputable def dsfLargeRoot {K : Type*} [Field K] [Algebra ℚ K] (p : ℤ → K) (d : ℕ+)
    (ω r : K) : puiseuxField K :=
  (levelEmbedding K d (dsfLargeInvBranch p d ω r : K⸨X⸩))⁻¹

/-- The kernel Laurent polynomial $1 - s P(u) \in K\llbracket s \rrbracket[u, u^{-1}]$, viewed in
`(puiseuxField K)[T;T⁻¹]`. -/
noncomputable def dsfKernelLaurent {K : Type*} [Field K] (p : ℤ → K) (d : ℕ) :
    (puiseuxField K)[T;T⁻¹] :=
  1 - ∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ),
    LaurentPolynomial.C (TauCeti.puiseuxField.single K 1 (p j)) * LaurentPolynomial.T j

private lemma oneAddPow_pow_nat {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) {F : A⟦X⟧}
    (hF : HasSubst F) (m : ℕ) :
    PowerSeries.oneAddPow a F ^ m = PowerSeries.oneAddPow ((m : A) * a) F := by
  induction m with
  | zero => simp [hF]
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, PowerSeries.oneAddPow_add _ _ hF]

private lemma dsfLargeParam_const_and_coeff_one {K : Type*} [Field K] [Algebra ℚ K]
    (p : ℤ → K) (d : ℕ) :
    constantCoeff (dsfLargeParam p d) = 0 ∧ coeff 1 (dsfLargeParam p d) = 1 := by
  have haux0 : constantCoeff (dsfLargeAuxPoly p d : K⟦X⟧) = 0 := by simp [dsfLargeAuxPoly]
  refine ⟨by simp [dsfLargeParam], ?_⟩
  rw [dsfLargeParam, PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_oneAddPow _ haux0]

private lemma dsfLargeParam_pow_eq {K : Type*} [Field K] [CharZero K] (p : ℤ → K) {d : ℕ}
    (hd : 1 ≤ d) :
    dsfLargeParam p d ^ d * (1 + (dsfLargeAuxPoly p d : K⟦X⟧)) = X ^ d := by
  have haux0 : constantCoeff (dsfLargeAuxPoly p d : K⟦X⟧) = 0 := by simp [dsfLargeAuxPoly]
  have haux_sub : HasSubst (dsfLargeAuxPoly p d : K⟦X⟧) := .of_constantCoeff_zero' haux0
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dsfLargeParam, mul_pow, oneAddPow_pow_nat _ haux_sub d, mul_assoc,
    ← PowerSeries.oneAddPow_one (A := K) haux_sub, ← PowerSeries.oneAddPow_add _ 1 haux_sub,
    mul_neg, mul_inv_cancel₀ hdK, neg_add_cancel, PowerSeries.oneAddPow_zero haux_sub, mul_one]

private lemma dsfLargeInvSeries_poly_eq {K : Type*} [Field K] [CharZero K] (p : ℤ → K) {d : ℕ}
    (hd : 1 ≤ d) (hpd : p d ≠ 0) :
    X ^ d * ∑ j ∈ Finset.range (d + 2), C (p ((d : ℤ) - j)) * dsfLargeInvSeries p d ^ j =
      C (p d) * (dsfLargeInvSeries p d) ^ d := by
  have hP0 := (dsfLargeParam_const_and_coeff_one p d).1
  have hP1 := isUnit_coeff_one_dsfLargeParam p d
  have hV_sub : HasSubst (dsfLargeInvSeries p d) := .substInvOfIsUnit _ hP1
  have hcomp := congrArg (PowerSeries.subst (dsfLargeInvSeries p d)) (dsfLargeParam_pow_eq p hd)
  rw [PowerSeries.subst_mul hV_sub, PowerSeries.subst_pow hV_sub,
    show (dsfLargeParam p d).subst (dsfLargeInvSeries p d) = X from
      (dsfLargeParam p d).subst_substInvOfIsUnit_right hP0 hP1,
    PowerSeries.subst_pow hV_sub, PowerSeries.subst_X hV_sub, PowerSeries.subst_add hV_sub,
    ← PowerSeries.coe_substAlgHom hV_sub, map_one, PowerSeries.coe_substAlgHom] at hcomp
  have hsub_aux : (dsfLargeAuxPoly p d : K⟦X⟧).subst (dsfLargeInvSeries p d) =
      ∑ j ∈ Finset.Icc 1 (d + 1), C (p ((d : ℤ) - j) / p d) * dsfLargeInvSeries p d ^ j := by
    rw [dsfLargeAuxPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
      ← PowerSeries.coe_substAlgHom hV_sub, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_C, PowerSeries.subst_X hV_sub]
    rfl
  rw [hsub_aux] at hcomp
  have hmul := congrArg (C (p d) * ·) hcomp
  rw [mul_left_comm, mul_add, mul_one, Finset.mul_sum] at hmul
  have hsum : C (p d) + ∑ j ∈ Finset.Icc 1 (d + 1),
      C (p d) * (C (p ((d : ℤ) - j) / p d) * dsfLargeInvSeries p d ^ j) =
      ∑ j ∈ Finset.range (d + 2), C (p ((d : ℤ) - j)) * dsfLargeInvSeries p d ^ j := by
    have hrange : Finset.range (d + 2) = insert 0 (Finset.Icc 1 (d + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), pow_zero, mul_one, Int.ofNat_zero, sub_zero]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hpd]
  rw [hsum] at hmul; exact hmul

private lemma dsfLargeInvSeries_const_and_coeff_one {K : Type*} [Field K] [Algebra ℚ K]
    (p : ℤ → K) {d : ℕ} :
    constantCoeff (dsfLargeInvSeries p d) = 0 ∧ coeff 1 (dsfLargeInvSeries p d) = 1 := by
  refine ⟨PowerSeries.constantCoeff_substInvOfIsUnit _ _, ?_⟩
  rw [dsfLargeInvSeries, PowerSeries.coeff_one_substInvOfIsUnit, Units.val_inv_eq_inv_val,
    IsUnit.unit_spec, (dsfLargeParam_const_and_coeff_one p d).2, inv_one]

private lemma constantCoeff_dsfLargeInvBranch {K : Type*} [Field K] [Algebra ℚ K]
    (p : ℤ → K) (d : ℕ) (ω r : K) :
    constantCoeff (dsfLargeInvBranch p d ω r) = 0 := by
  rw [dsfLargeInvBranch, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (dsfLargeInvSeries_const_and_coeff_one p).1, mul_zero]

private lemma coeff_one_dsfLargeInvBranch {K : Type*} [Field K] [Algebra ℚ K]
    (p : ℤ → K) (d : ℕ) (ω r : K) :
    coeff 1 (dsfLargeInvBranch p d ω r) = ω * r := by
  rw [dsfLargeInvBranch, PowerSeries.coeff_rescale,
    (dsfLargeInvSeries_const_and_coeff_one p).2, mul_one, pow_one]

private lemma dsfLargeInvBranch_ne_zero {K : Type*} [Field K] [Algebra ℚ K] (p : ℤ → K) (d : ℕ+)
    {ω r : K} (hω : ω ^ (d : ℕ) = 1) (hr : r ^ (d : ℕ) = p d) (hpd : p d ≠ 0) :
    (dsfLargeInvBranch p d ω r : K⸨X⸩) ≠ 0 := by
  intro h0
  have hc : coeff 1 (dsfLargeInvBranch p d ω r) = 0 := by
    have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff (1 : ℕ)) h0
    rwa [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at h
  rw [coeff_one_dsfLargeInvBranch] at hc
  have hω0 : ω ≠ 0 := fun h ↦ one_ne_zero (by rw [← hω, h, zero_pow d.ne_zero])
  have hr0 : r ≠ 0 := fun h ↦ hpd (by rw [← hr, h, zero_pow d.ne_zero])
  exact mul_ne_zero hω0 hr0 hc

private lemma dsfLargeRoot_ne_zero {K : Type*} [Field K] [Algebra ℚ K] (p : ℤ → K) (d : ℕ+)
    {ω r : K} (hω : ω ^ (d : ℕ) = 1) (hr : r ^ (d : ℕ) = p d) (hpd : p d ≠ 0) :
    dsfLargeRoot p d ω r ≠ 0 :=
  inv_ne_zero ((map_ne_zero_iff _ (levelEmbedding K d).injective).mpr
    (dsfLargeInvBranch_ne_zero p d hω hr hpd))

private lemma dsfSmallRoot_ne_zero {K : Type*} [Field K] (p : ℤ → K) (hpm1 : p (-1) ≠ 0) :
    dsfSmallRoot p ≠ 0 := by
  refine (map_ne_zero_iff _ (levelEmbedding K 1).injective).mpr fun h0 ↦ hpm1 ?_
  have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff (1 : ℕ)) h0
  rwa [HahnSeries.ofPowerSeries_apply_coeff, coeff_one_dsfExcursionSeries,
    HahnSeries.coeff_zero] at h

/-- Each large root `dsfLargeRoot p d ω r` satisfies the kernel equation $1 = s P(U_i(s))$ in
`TauCeti.puiseuxField K` whenever `ω ^ d = 1` and `r ^ d = p d ≠ 0`. -/
theorem dsfLargeRoot_satisfies_kernel {K : Type*} [Field K] [CharZero K] (p : ℤ → K) (d : ℕ+)
    {ω r : K} (hω : ω ^ (d : ℕ) = 1) (hr : r ^ (d : ℕ) = p d) (hpd : p d ≠ 0) :
    1 - ∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ),
      TauCeti.puiseuxField.single K 1 (p j) * dsfLargeRoot p d ω r ^ j = 0 := by
  have hU0 := dsfLargeRoot_ne_zero p d hω hr hpd
  let U := dsfLargeRoot p d ω r
  have hV_poly : (C (ω * r) * X) ^ (d : ℕ) *
      ∑ j ∈ Finset.range (d + 2), C (p ((d : ℤ) - j)) * dsfLargeInvBranch p d ω r ^ j =
      C (p d) * (dsfLargeInvBranch p d ω r) ^ (d : ℕ) := by
    have h := congrArg (PowerSeries.rescale (ω * r)) (dsfLargeInvSeries_poly_eq p d.pos hpd)
    simpa only [dsfLargeInvBranch, map_mul, map_pow, map_sum, PowerSeries.rescale_X,
      PowerSeries.rescale_C] using h
  have hLHS_pow : (C (ω * r) * X) ^ (d : ℕ) = C (p d) * X ^ (d : ℕ) := by
    rw [mul_pow, ← map_pow C, mul_pow, hω, one_mul, hr]
  rw [hLHS_pow] at hV_poly
  have hV_laurent := congrArg (HahnSeries.ofPowerSeries ℤ K) hV_poly
  simp only [map_mul, map_pow, map_sum, HahnSeries.ofPowerSeries_C] at hV_laurent
  have hmap := congrArg (levelEmbedding K d) hV_laurent
  have hX_map : levelEmbedding K d ((HahnSeries.ofPowerSeries ℤ K (X : K⟦X⟧)) ^ (d : ℕ)) =
      TauCeti.puiseuxField.single K 1 1 := by
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one,
      TauCeti.puiseuxField.levelEmbedding_single_self]
  have hUinv : levelEmbedding K d (HahnSeries.ofPowerSeries ℤ K (dsfLargeInvBranch p d ω r)) =
      U⁻¹ := by
    dsimp only [U]; rw [dsfLargeRoot, inv_inv]
  have hC_map : ∀ c : K, levelEmbedding K d (HahnSeries.C c : K⸨X⸩) =
      algebraMap K (puiseuxField K) c := fun c ↦ by
    rw [← LaurentSeries.algebraMap_apply, AlgHom.commutes]
  rw [map_mul, map_mul, hC_map, hX_map, map_sum, map_mul, hC_map, map_pow, hUinv,
    mul_assoc (algebraMap K (puiseuxField K) (p d))] at hmap
  have hpdP0 : algebraMap K (puiseuxField K) (p d) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (puiseuxField K)).injective).mpr hpd
  have hcancel := mul_left_cancel₀ hpdP0 hmap
  have hinv_pow : ∀ m : ℕ, U⁻¹ ^ m = U ^ (-(m : ℤ)) := fun m ↦ by
    rw [inv_pow, zpow_neg, zpow_natCast]
  have hterm : ∀ j ∈ Finset.range (d + 2),
      levelEmbedding K d ((HahnSeries.C (p ((d : ℤ) - j)) : K⸨X⸩) *
        (HahnSeries.ofPowerSeries ℤ K (dsfLargeInvBranch p d ω r)) ^ j) =
      algebraMap K (puiseuxField K) (p ((d : ℤ) - j)) * U ^ (-(j : ℤ)) := fun j _ ↦ by
    rw [map_mul, hC_map, map_pow, hUinv, hinv_pow]
  rw [Finset.sum_congr rfl hterm, hinv_pow] at hcancel
  have hmul := congrArg (· * U ^ (d : ℤ)) hcancel
  rw [← zpow_add₀ hU0, neg_add_cancel, zpow_zero, mul_assoc, Finset.sum_mul] at hmul
  have hreidx : ∑ j ∈ Finset.range (d + 2),
      algebraMap K (puiseuxField K) (p ((d : ℤ) - j)) * U ^ (-(j : ℤ)) * U ^ (d : ℤ) =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ),
        algebraMap K (puiseuxField K) (p j) * U ^ j := by
    refine Finset.sum_bij (fun j _ ↦ (d : ℤ) - (j : ℤ))
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
      (fun j₁ _ j₂ _ heq ↦ by omega)
      (fun j hj ↦ ⟨(d - j).toNat, Finset.mem_range.mpr
        (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun j _ ↦ by
        rw [mul_assoc, ← zpow_add₀ hU0, show -(j : ℤ) + (d : ℤ) = (d : ℤ) - j by omega])
  rw [hreidx] at hmul
  have hsum : TauCeti.puiseuxField.single K 1 1 *
      ∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ),
        algebraMap K (puiseuxField K) (p j) * U ^ j =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ),
        TauCeti.puiseuxField.single K 1 (p j) * U ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, mul_comm (TauCeti.puiseuxField.single K 1 1),
        TauCeti.puiseuxField.algebraMap_mul_single, mul_one]
  rw [hsum] at hmul; exact sub_eq_zero.mpr hmul.symm

/-- The small root `dsfSmallRoot p` satisfies the kernel equation $1 = s P(U_0(s))$ in
`TauCeti.puiseuxField K` whenever `p (-1) ≠ 0` and `p j = 0` for all `j > d`. -/
theorem dsfSmallRoot_satisfies_kernel {K : Type*} [Field K] (p : ℤ → K) (d : ℕ)
    (hpm1 : p (-1) ≠ 0) (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) :
    1 - ∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ),
      TauCeti.puiseuxField.single K 1 (p j) * dsfSmallRoot p ^ j = 0 := by
  have hU0 := dsfSmallRoot_ne_zero p hpm1
  have hU_eq := dsfExcursionSeries_eq p
  have htrunc : (dsfShiftSeries p).subst (dsfExcursionSeries p) =
      ∑ k ∈ Finset.range (d + 2), C (p ((k : ℤ) - 1)) * dsfExcursionSeries p ^ k := by
    ext n
    rw [PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_dsfExcursionSeries p) n, map_sum]
    simp_rw [coeff_dsfShiftSeries, smul_eq_mul, PowerSeries.coeff_C_mul]
    have hs1 : ∑ k ∈ Finset.range (n + 1), p ((k : ℤ) - 1) * coeff n (dsfExcursionSeries p ^ k) =
        ∑ k ∈ Finset.range (n + 1) ∪ Finset.range (d + 2),
          p ((k : ℤ) - 1) * coeff n (dsfExcursionSeries p ^ k) := by
      refine Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ ?_
      simp only [Finset.mem_range, not_lt] at hk
      have hdvd : (X : K⟦X⟧) ^ k ∣ dsfExcursionSeries p ^ k :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (constantCoeff_dsfExcursionSeries p)) k
      rw [PowerSeries.X_pow_dvd_iff.mp hdvd n (by omega), mul_zero]
    have hs2 : ∑ k ∈ Finset.range (d + 2), p ((k : ℤ) - 1) * coeff n (dsfExcursionSeries p ^ k) =
        ∑ k ∈ Finset.range (n + 1) ∪ Finset.range (d + 2),
          p ((k : ℤ) - 1) * coeff n (dsfExcursionSeries p ^ k) := by
      refine Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ ?_
      simp only [Finset.mem_range, not_lt] at hk
      rw [hbd ((k : ℤ) - 1) (by omega), zero_mul]
    exact hs1.trans hs2.symm
  rw [htrunc, Finset.mul_sum] at hU_eq
  have hL := congrArg ((levelEmbedding K 1 : K⸨X⸩ →+* puiseuxField K).comp
    (HahnSeries.ofPowerSeries ℤ K)) hU_eq
  simp only [RingHom.comp_apply, map_sum, map_mul, map_pow, HahnSeries.ofPowerSeries_X,
    HahnSeries.ofPowerSeries_C, ← LaurentSeries.algebraMap_apply] at hL
  have hC : ∀ c : K, ((levelEmbedding K 1 : K⸨X⸩ →+* puiseuxField K)
      (algebraMap K K⸨X⸩ c)) = algebraMap K (puiseuxField K) c :=
    fun c ↦ (levelEmbedding K 1).commutes c
  simp_rw [hC] at hL
  change dsfSmallRoot p = ∑ k ∈ Finset.range (d + 2),
      levelEmbedding K 1 (HahnSeries.single (1 : ℤ) (1 : K)) *
        (algebraMap K (puiseuxField K) (p ((k : ℤ) - 1)) * dsfSmallRoot p ^ k) at hL
  rw [show levelEmbedding K 1 (HahnSeries.single (1 : ℤ) (1 : K)) =
    TauCeti.puiseuxField.single K 1 1 from TauCeti.puiseuxField.levelEmbedding_single_self 1] at hL
  have hmul := congrArg (· * (dsfSmallRoot p)⁻¹) hL
  rw [mul_inv_cancel₀ hU0, Finset.sum_mul] at hmul
  have hreidx : ∑ k ∈ Finset.range (d + 2),
      TauCeti.puiseuxField.single K 1 1 *
        (algebraMap K (puiseuxField K) (p ((k : ℤ) - 1)) * dsfSmallRoot p ^ k) *
          (dsfSmallRoot p)⁻¹ =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ),
        TauCeti.puiseuxField.single K 1 (p j) * dsfSmallRoot p ^ j := by
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun k₁ _ k₂ _ heq ↦ by omega)
      (fun j hj ↦ ⟨(j + 1).toNat, Finset.mem_range.mpr
        (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun k _ ↦ by
        rw [← mul_assoc (TauCeti.puiseuxField.single K 1 1),
          mul_comm (TauCeti.puiseuxField.single K 1 1),
          TauCeti.puiseuxField.algebraMap_mul_single, mul_one, mul_assoc,
          ← zpow_natCast (dsfSmallRoot p) k, ← zpow_neg_one, ← zpow_add₀ hU0]
        congr 2)
  rw [hreidx] at hmul; exact sub_eq_zero.mpr hmul

private lemma dsfSmallRoot_coeff_neg_div {K : Type*} [Field K] (p : ℤ → K) (d : ℕ+) :
    (dsfSmallRoot p : HahnSeries ℚ K).coeff ((-1 : ℚ) / (d : ℕ)) = 0 := by
  rw [dsfSmallRoot, TauCeti.puiseuxField.coe_levelEmbedding]
  by_cases hd : (d : ℕ) = 1
  · have hq : (-1 : ℚ) / (d : ℕ) = ((-1 : ℤ) : ℚ) / (1 : ℕ+) := by simp [hd]
    rw [hq, LaurentSeries.coeff_ramifiedEmbedding_intCast_div, PowerSeries.coeff_coe]
    simp
  · have hden : ((-1 : ℚ) / (d : ℕ)).den = (d : ℕ) := by
      rw [neg_div, Rat.neg_den, one_div, Rat.inv_natCast_den_of_pos d.pos]
    exact LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd 1 _ fun hdvd ↦
      hd (Nat.dvd_one.mp (hden ▸ hdvd))

private lemma dsfLargeRoot_coeff_neg_div {K : Type*} [Field K] [Algebra ℚ K] (p : ℤ → K)
    (d : ℕ+) {ω r : K} (hω : ω ^ (d : ℕ) = 1) (hr : r ^ (d : ℕ) = p d) (hpd : p d ≠ 0) :
    (dsfLargeRoot p d ω r : HahnSeries ℚ K).coeff ((-1 : ℚ) / (d : ℕ)) = (ω * r)⁻¹ := by
  let V := dsfLargeInvBranch p d ω r
  let W : K⟦X⟧ := PowerSeries.mk fun n ↦ coeff (n + 1) V
  have hV : V = X * W := by
    ext n; rcases n with _ | n
    · simp [V, constantCoeff_dsfLargeInvBranch]
    · simp [W]
  have hW0 : constantCoeff W = ω * r := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      coeff_one_dsfLargeInvBranch]
  have hω0 : ω ≠ 0 := fun h ↦ one_ne_zero (by rw [← hω, h, zero_pow d.ne_zero])
  have hr0 : r ≠ 0 := fun h ↦ hpd (by rw [← hr, h, zero_pow d.ne_zero])
  let u : Kˣ := Units.mk0 (ω * r) (mul_ne_zero hω0 hr0)
  have hWinv : (W : K⸨X⸩) * (PowerSeries.invOfUnit W u : K⸨X⸩) = 1 := by
    rw [← PowerSeries.coe_mul, PowerSeries.mul_invOfUnit W u hW0, PowerSeries.coe_one]
  have hmul : (V : K⸨X⸩) *
      (HahnSeries.single (-1 : ℤ) 1 * (PowerSeries.invOfUnit W u : K⸨X⸩)) = 1 := by
    rw [hV, PowerSeries.coe_mul, PowerSeries.coe_X]
    calc (HahnSeries.single 1 1 * (W : K⸨X⸩)) *
          (HahnSeries.single (-1 : ℤ) 1 * (PowerSeries.invOfUnit W u : K⸨X⸩))
        = (HahnSeries.single 1 1 * HahnSeries.single (-1 : ℤ) 1) *
            ((W : K⸨X⸩) * (PowerSeries.invOfUnit W u : K⸨X⸩)) := by ring
      _ = 1 := by simp [HahnSeries.single_mul_single, hWinv]
  have hinv_laurent : (V : K⸨X⸩)⁻¹ =
      HahnSeries.single (-1 : ℤ) 1 * (PowerSeries.invOfUnit W u : K⸨X⸩) :=
    inv_eq_of_mul_eq_one_right hmul
  rw [dsfLargeRoot, IntermediateField.coe_inv, TauCeti.puiseuxField.coe_levelEmbedding,
    ← map_inv₀]
  change (LaurentSeries.ramifiedEmbedding K d (V : K⸨X⸩)⁻¹).coeff ((-1 : ℚ) / (d : ℕ)) = _
  rw [hinv_laurent, show (-1 : ℚ) / (d : ℕ) = ((-1 : ℤ) : ℚ) / (d : ℕ) by norm_num,
    LaurentSeries.coeff_ramifiedEmbedding_intCast_div, HahnSeries.coeff_single_mul, one_mul,
    sub_neg_eq_add, neg_add_cancel, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_invOfUnit]
  rfl

/-- The kernel polynomial $u - s \sum_{k=0}^{d+1} p_{k-1} u^k \in \mathrm{puiseuxField}(K)[u]$. -/
noncomputable def dsfKernelPoly {K : Type*} [Field K] (p : ℤ → K) (d : ℕ) :
    Polynomial (puiseuxField K) :=
  Polynomial.X - ∑ k ∈ Finset.range (d + 2),
    Polynomial.C (TauCeti.puiseuxField.single K 1 (p ((k : ℤ) - 1))) * Polynomial.X ^ k

private lemma toLaurent_dsfKernelPoly_mul_T {K : Type*} [Field K] (p : ℤ → K) (d : ℕ) :
    Polynomial.toLaurent (dsfKernelPoly p d) * LaurentPolynomial.T (-1) = dsfKernelLaurent p d := by
  rw [dsfKernelPoly, dsfKernelLaurent, map_sub, Polynomial.toLaurent_X, map_sum, sub_mul,
    ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, Finset.sum_mul]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun k₁ _ k₂ _ heq ↦ by omega)
    (fun j hj ↦ ⟨(j + 1).toNat, Finset.mem_range.mpr
      (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun k _ ↦ by
      rw [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
        LaurentPolynomial.mul_T_assoc]; simp [sub_eq_add_neg])

private lemma eval_dsfKernelPoly_eq {K : Type*} [Field K] (p : ℤ → K) (d : ℕ)
    {u : puiseuxField K} (hu : u ≠ 0) :
    (dsfKernelPoly p d).eval u = u * (1 - ∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ),
      TauCeti.puiseuxField.single K 1 (p j) * u ^ j) := by
  have hev := congrArg (LaurentPolynomial.eval₂ (RingHom.id _) (Units.mk0 u hu))
    (toLaurent_dsfKernelPoly_mul_T p d)
  rw [map_mul, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T,
    show Polynomial.eval₂ (RingHom.id (puiseuxField K)) (Units.mk0 u hu : puiseuxField K)
      (dsfKernelPoly p d) = (dsfKernelPoly p d).eval u from rfl, zpow_neg_one,
    Units.val_inv_eq_inv_val, Units.val_mk0, dsfKernelLaurent, map_sub, map_one, map_sum] at hev
  have hsum : (∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ),
      LaurentPolynomial.eval₂ (RingHom.id _) (Units.mk0 u hu)
        (LaurentPolynomial.C (TauCeti.puiseuxField.single K 1 (p j)) * LaurentPolynomial.T j)) =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ), TauCeti.puiseuxField.single K 1 (p j) * u ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum] at hev
  exact (mul_inv_eq_iff_eq_mul₀ hu).mp hev |>.trans (mul_comm _ _)

private lemma dsfKernelPoly_degree_and_leading {K : Type*} [Field K] (p : ℤ → K) (d : ℕ+)
    (hpd : p d ≠ 0) :
    (dsfKernelPoly p d).natDegree = d + 1 ∧
      (dsfKernelPoly p d).leadingCoeff = -TauCeti.puiseuxField.single K 1 (p d) := by
  have hcoeff : ∀ m : ℕ, (dsfKernelPoly p d).coeff m =
      (if m = 1 then (1 : puiseuxField K) else 0) -
        (if m < d + 2 then TauCeti.puiseuxField.single K 1 (p ((m : ℤ) - 1)) else 0) :=
    fun m ↦ by
      rw [dsfKernelPoly, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      have hs : (∑ x ∈ Finset.range (d + 2),
          if m = x then TauCeti.puiseuxField.single K 1 (p ((x : ℤ) - 1)) else 0) =
          if m < d + 2 then TauCeti.puiseuxField.single K 1 (p ((m : ℤ) - 1)) else 0 := by
        by_cases hm : m < d + 2
        · rw [ite_eq_left hm, Finset.sum_eq_single m]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
        · rw [ite_eq_right hm, Finset.sum_eq_zero]
          intro x hx; have hxlt := Finset.mem_range.mp hx
          simp [show m ≠ x by omega]
      simp only [hs, eq_comm (a := 1) (b := m)]
  have hdeg_le : (dsfKernelPoly p d).natDegree ≤ d + 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [hcoeff]; have : m ≠ 1 := by omega
    have : ¬ m < d + 2 := by omega
    simp [*]
  have hlead_ne : (dsfKernelPoly p d).coeff (d + 1) ≠ 0 := by
    rw [hcoeff, ite_eq_right (by have := d.pos; omega), ite_eq_left (by omega), zero_sub,
      neg_ne_zero, ne_eq, TauCeti.puiseuxField.single_eq_zero_iff]
    simpa [Nat.cast_add_one] using hpd
  have hdeg : (dsfKernelPoly p d).natDegree = d + 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hlead_ne)
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff, ite_eq_right (by have := d.pos; omega),
    ite_eq_left (by omega), zero_sub]
  simp

private lemma prod_X_sub_C_split {K : Type*} [Field K] [CharZero K]
    (p : ℤ → K) (d : ℕ+) (hpd : p d ≠ 0) (hpm1 : p (-1) ≠ 0)
    (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) {ζ r : K} (hζ : IsPrimitiveRoot ζ d)
    (hr : r ^ (d : ℕ) = p d) :
    dsfKernelPoly p d =
      Polynomial.C (-TauCeti.puiseuxField.single K 1 (p d)) *
        (Polynomial.X - Polynomial.C (dsfSmallRoot p)) *
        ∏ i : Fin d, (Polynomial.X - Polynomial.C (dsfLargeRoot p d (ζ ^ i.1) r)) := by
  classical
  let U0 := dsfSmallRoot p
  let Ui : Fin d → puiseuxField K := fun i ↦ dsfLargeRoot p d (ζ ^ i.1) r
  have hω_pow : ∀ i : Fin d, (ζ ^ i.1) ^ (d : ℕ) = 1 := fun i ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hroots_U0 : (dsfKernelPoly p d).IsRoot U0 := by
    rw [Polynomial.IsRoot, eval_dsfKernelPoly_eq p d (dsfSmallRoot_ne_zero p hpm1),
      dsfSmallRoot_satisfies_kernel p d hpm1 hbd, mul_zero]
  have hroots_Ui : ∀ i : Fin d, (dsfKernelPoly p d).IsRoot (Ui i) := fun i ↦ by
    rw [Polynomial.IsRoot, eval_dsfKernelPoly_eq p d (dsfLargeRoot_ne_zero p d (hω_pow i) hr hpd),
      dsfLargeRoot_satisfies_kernel p d (hω_pow i) hr hpd, mul_zero]
  have hne_0i : ∀ i : Fin d, Ui i ≠ U0 := fun i heq ↦ by
    have hc := congrArg
      (fun x : puiseuxField K ↦ (x : HahnSeries ℚ K).coeff ((-1 : ℚ) / (d : ℕ))) heq
    rw [dsfLargeRoot_coeff_neg_div p d (hω_pow i) hr hpd, dsfSmallRoot_coeff_neg_div p d] at hc
    have hr0 : r ≠ 0 := fun h ↦ hpd (by rw [← hr, h, zero_pow d.ne_zero])
    exact inv_ne_zero (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero d.ne_zero)) hr0) hc
  have hinj_Ui : Function.Injective Ui := fun i₁ i₂ heq ↦ by
    have hc := congrArg
      (fun x : puiseuxField K ↦ (x : HahnSeries ℚ K).coeff ((-1 : ℚ) / (d : ℕ))) heq
    rw [dsfLargeRoot_coeff_neg_div p d (hω_pow i₁) hr hpd,
      dsfLargeRoot_coeff_neg_div p d (hω_pow i₂) hr hpd] at hc
    have hr0 : r ≠ 0 := fun h ↦ hpd (by rw [← hr, h, zero_pow d.ne_zero])
    exact Fin.ext (hζ.pow_inj i₁.isLt i₂.isLt (mul_right_cancel₀ hr0 (inv_injective hc)))
  let S : Finset (puiseuxField K) := insert U0 (Finset.univ.image Ui)
  have hS_sub : S.val ⊆ (dsfKernelPoly p d).roots := by
    intro x hx; rw [Finset.mem_val, Finset.mem_insert, Finset.mem_image] at hx
    have hne0 : dsfKernelPoly p d ≠ 0 := fun h0 ↦ by
      have hlc := (dsfKernelPoly_degree_and_leading p d hpd).2
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      exact (neg_ne_zero.mpr (mt TauCeti.puiseuxField.single_eq_zero_iff.mp hpd)) hlc.symm
    rw [Polynomial.mem_roots hne0]
    rcases hx with rfl | ⟨i, _, rfl⟩
    · exact hroots_U0
    · exact hroots_Ui i
  have hS_le : S.val ≤ (dsfKernelPoly p d).roots := (Multiset.le_iff_subset S.nodup).mpr hS_sub
  have hS_card : S.val.card = (d : ℕ) + 1 := by
    rw [Finset.card_val, Finset.card_insert_of_notMem (by simp [hne_0i]),
      Finset.card_image_of_injective _ hinj_Ui, Finset.card_fin, add_comm]
  have hcard : (dsfKernelPoly p d).roots.card ≤ S.val.card := by
    rw [hS_card, ← (dsfKernelPoly_degree_and_leading p d hpd).1]
    exact Polynomial.card_roots' (dsfKernelPoly p d)
  have hroots_eq : S.val = (dsfKernelPoly p d).roots :=
    Multiset.eq_of_le_of_card_le hS_le hcard
  have hsplits : (dsfKernelPoly p d).Splits := by
    rw [Polynomial.splits_iff_card_roots, ← hroots_eq, hS_card,
      (dsfKernelPoly_degree_and_leading p d hpd).1]
  have hfac := hsplits.eq_prod_roots
  rw [← hroots_eq, (dsfKernelPoly_degree_and_leading p d hpd).2] at hfac
  have hprod_S : (S.val.map (fun x ↦ Polynomial.X - Polynomial.C x)).prod =
      (Polynomial.X - Polynomial.C U0) * ∏ i : Fin d, (Polynomial.X - Polynomial.C (Ui i)) := by
    rw [show S = insert U0 (Finset.univ.image Ui) from rfl, Finset.insert_val_of_notMem
      (by simp [hne_0i]), Multiset.map_cons, Multiset.prod_cons]
    congr 1
    change (∏ x ∈ Finset.image Ui Finset.univ, (Polynomial.X - Polynomial.C x)) = _
    exact Finset.prod_image (fun a _ b _ hab ↦ hinj_Ui hab)
  rw [hprod_S, ← mul_assoc] at hfac; exact hfac

/-- **Bounded-increment kernel splitting (`eq:Pfactnew`).** Over a field $K$
of characteristic $0$ with a primitive $d$-th root $\zeta$ and $r^d = p_d$, if $d \ge 1$,
$p_d \ne 0$, $p_{-1} \ne 0$, and $p_j = 0$ for all $j > d$, then in
$\mathrm{puiseuxField}(K)[u, u^{-1}]$,
$$1 - s P(u) = \frac{p_{-1} s}{U_0(s)} \bigl(1 - U_0(s) u^{-1}\bigr)
  \prod_{i=0}^{d-1} \bigl(1 - U_i(s)^{-1} u\bigr).$$ -/
theorem dsfKernelLaurent_eq_prod {K : Type*} [Field K] [CharZero K]
    (p : ℤ → K) (d : ℕ+) (hpd : p d ≠ 0) (hpm1 : p (-1) ≠ 0)
    (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) {ζ r : K} (hζ : IsPrimitiveRoot ζ d)
    (hr : r ^ (d : ℕ) = p d) :
    dsfKernelLaurent p d =
      LaurentPolynomial.C (TauCeti.puiseuxField.single K 1 (p (-1)) * (dsfSmallRoot p)⁻¹) *
        (1 - LaurentPolynomial.C (dsfSmallRoot p) * LaurentPolynomial.T (-1)) *
        ∏ i : Fin d,
          (1 - LaurentPolynomial.C (dsfLargeRoot p d (ζ ^ i.1) r)⁻¹ * LaurentPolynomial.T 1) := by
  have hsplit := congrArg (· * LaurentPolynomial.T (-1))
    (congrArg Polynomial.toLaurent (prod_X_sub_C_split p d hpd hpm1 hbd hζ hr))
  rw [toLaurent_dsfKernelPoly_mul_T] at hsplit
  have hU0 := dsfSmallRoot_ne_zero p hpm1
  have hUi : ∀ i : Fin d, dsfLargeRoot p d (ζ ^ i.1) r ≠ 0 := fun i ↦ by
    have hω : (ζ ^ i.1) ^ (d : ℕ) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    exact dsfLargeRoot_ne_zero p d hω hr hpd
  have hconst_prod : TauCeti.puiseuxField.single K 1 (p d) *
      ((-1 : puiseuxField K) * dsfSmallRoot p *
        ∏ i : Fin d, (-dsfLargeRoot p d (ζ ^ i.1) r)) =
      TauCeti.puiseuxField.single K 1 (p (-1)) := by
    have hev0 := congrArg (fun q : Polynomial (puiseuxField K) ↦ q.eval 0)
      (prod_X_sub_C_split p d hpd hpm1 hbd hζ hr)
    have hlhs0 : (dsfKernelPoly p d).eval 0 = -TauCeti.puiseuxField.single K 1 (p (-1)) := by
      rw [dsfKernelPoly, Polynomial.eval_sub, Polynomial.eval_X, ← Polynomial.coe_evalRingHom,
        map_sum, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hmem
    rw [hlhs0, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub, Polynomial.eval_prod] at hev0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at hev0
    linear_combination hev0
  have hlin0 : (LaurentPolynomial.T 1 - LaurentPolynomial.C (dsfSmallRoot p) :
      (puiseuxField K)[T;T⁻¹]) * LaurentPolynomial.T (-1) =
      1 - LaurentPolynomial.C (dsfSmallRoot p) * LaurentPolynomial.T (-1) := by
    rw [sub_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hlin_i : ∀ i : Fin d,
      (LaurentPolynomial.T 1 - LaurentPolynomial.C (dsfLargeRoot p d (ζ ^ i.1) r) :
        (puiseuxField K)[T;T⁻¹]) =
        LaurentPolynomial.C (-dsfLargeRoot p d (ζ ^ i.1) r) *
          (1 - LaurentPolynomial.C (dsfLargeRoot p d (ζ ^ i.1) r)⁻¹ * LaurentPolynomial.T 1) := by
    intro i
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul LaurentPolynomial.C, neg_mul,
      mul_inv_cancel₀ (hUi i), map_neg, map_neg, map_one]
    ring
  rw [map_mul, map_mul, Polynomial.toLaurent_C, map_sub, Polynomial.toLaurent_X,
    Polynomial.toLaurent_C, map_prod] at hsplit
  simp only [map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, hlin_i,
    Finset.prod_mul_distrib] at hsplit
  have hprodC : (∏ i : Fin d, LaurentPolynomial.C (-dsfLargeRoot p d (ζ ^ i.1) r)) =
      LaurentPolynomial.C (∏ i : Fin d, (-dsfLargeRoot p d (ζ ^ i.1) r)) := (map_prod _ _ _).symm
  rw [hprodC] at hsplit
  have hc : (-TauCeti.puiseuxField.single K 1 (p d)) *
      (∏ i : Fin d, (-dsfLargeRoot p d (ζ ^ i.1) r)) =
      TauCeti.puiseuxField.single K 1 (p d) *
        ((-1 : puiseuxField K) * dsfSmallRoot p *
          ∏ i : Fin d, (-dsfLargeRoot p d (ζ ^ i.1) r)) * (dsfSmallRoot p)⁻¹ := by
    calc _ = (-TauCeti.puiseuxField.single K 1 (p d)) * (dsfSmallRoot p * (dsfSmallRoot p)⁻¹) *
          ∏ i : Fin d, (-dsfLargeRoot p d (ζ ^ i.1) r) := by rw [mul_inv_cancel₀ hU0, mul_one]
      _ = _ := by ring
  rw [show LaurentPolynomial.C (-TauCeti.puiseuxField.single K 1 (p d)) *
        (LaurentPolynomial.T 1 - LaurentPolynomial.C (dsfSmallRoot p)) *
        (LaurentPolynomial.C (∏ i : Fin d, (-dsfLargeRoot p d (ζ ^ i.1) r)) *
          ∏ i : Fin d,
            (1 - LaurentPolynomial.C (dsfLargeRoot p d (ζ ^ i.1) r)⁻¹ * LaurentPolynomial.T 1)) *
        LaurentPolynomial.T (-1) =
      LaurentPolynomial.C ((-TauCeti.puiseuxField.single K 1 (p d)) *
          ∏ i : Fin d, (-dsfLargeRoot p d (ζ ^ i.1) r)) *
        ((LaurentPolynomial.T 1 - LaurentPolynomial.C (dsfSmallRoot p)) *
          LaurentPolynomial.T (-1)) *
        ∏ i : Fin d,
          (1 - LaurentPolynomial.C (dsfLargeRoot p d (ζ ^ i.1) r)⁻¹ * LaurentPolynomial.T 1) by
        rw [map_mul]; ring,
    hc, hconst_prod, hlin0] at hsplit
  exact hsplit

private noncomputable def seriesToPuiseux {K : Type*} [Field K] : K⟦X⟧ →+* puiseuxField K :=
  (levelEmbedding K 1 : K⸨X⸩ →+* puiseuxField K).comp (HahnSeries.ofPowerSeries ℤ K)

private lemma seriesToPuiseux_X_mul_C {K : Type*} [Field K] (a : K) :
    seriesToPuiseux (X * C a) = TauCeti.puiseuxField.single K 1 a := by
  rw [map_mul, seriesToPuiseux, RingHom.comp_apply, HahnSeries.ofPowerSeries_X,
    RingHom.comp_apply, HahnSeries.ofPowerSeries_C, ← LaurentSeries.algebraMap_apply]
  change levelEmbedding K 1 (HahnSeries.single ((1 : ℕ+) : ℤ) (1 : K)) *
      levelEmbedding K 1 (algebraMap K K⸨X⸩ a) =
    TauCeti.puiseuxField.single K 1 a
  rw [TauCeti.puiseuxField.levelEmbedding_single_self 1, AlgHom.commutes, mul_comm,
    TauCeti.puiseuxField.algebraMap_mul_single, mul_one]

private lemma wienerHopf_arch_lhs_series {K : Type*} [Field K] (p : ℤ → K) (d : ℕ+)
    (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) (m : ℤ) :
    PowerSeries.mk (fun n ↦
      (coeff n ((archZeroSeries p).map (HahnSeries.C : K →+* _) *
        ((1 : (HahnSeries ℤ K)⟦X⟧) - X * C (dsfLaurent p)))).coeff m) =
      (if m = 0 then archZeroSeries p else 0) -
        (if -1 ≤ m ∧ m ≤ (d : ℤ) then archZeroSeries p * (X * C (p m)) else 0) := by
  ext n
  rw [PowerSeries.coeff_mk, mul_sub, mul_one, map_sub, HahnSeries.coeff_sub,
    PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single,
    PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  have hterm : ∀ ij : ℕ × ℕ,
      (coeff ij.1 ((archZeroSeries p).map (HahnSeries.C : K →+* _)) *
        coeff ij.2 (X * C (dsfLaurent p))).coeff m =
        if -1 ≤ m ∧ m ≤ (d : ℤ) then
          coeff ij.1 (archZeroSeries p) * coeff ij.2 (X * C (p m))
        else 0 := fun ij ↦ by
    have hX1 : coeff ij.2 (X * C (dsfLaurent p)) = if ij.2 = 1 then dsfLaurent p else 0 := by
      rcases ij.2 with _ | _ | k
      · simp
      · simp
      · rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_X, ite_eq_right (by omega), zero_mul]; rfl
    have hX2 : coeff ij.2 (X * C (p m)) = if ij.2 = 1 then p m else 0 := by
      rcases ij.2 with _ | _ | k
      · simp
      · simp
      · rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_X, ite_eq_right (by omega), zero_mul]; rfl
    rw [PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hX1]
    by_cases hm : -1 ≤ m ∧ m ≤ (d : ℤ)
    · rw [ite_eq_left hm, hX2]
      by_cases hj : ij.2 = 1
      · rw [ite_eq_left hj, ite_eq_left hj, coeff_dsfLaurent, ite_eq_left hm.1]
      · simp [hj]
    · rw [ite_eq_right hm]
      by_cases hj : ij.2 = 1
      · rw [ite_eq_left hj, coeff_dsfLaurent]
        by_cases hm1 : -1 ≤ m
        · rw [ite_eq_left hm1, hbd m (by omega), mul_zero]
        · rw [ite_eq_right hm1, mul_zero]
      · simp [hj]
  simp_rw [hterm]
  by_cases hm0 : m = 0 <;> by_cases hbdm : -1 ≤ m ∧ m ≤ (d : ℤ) <;>
    simp [hm0, hbdm, PowerSeries.coeff_mul]

private lemma wienerHopf_arch_rhs_series {K : Type*} [Field K] (p : ℤ → K) (d : ℕ+)
    (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) (m : ℤ) :
    PowerSeries.mk (fun n ↦ (coeff n ((1 - dsfExcursionBivar p) *
      (1 - dsfPosArchBivar p))).coeff m) =
      (if m = 0 then 1 else 0) -
        (if 1 ≤ m ∧ m ≤ (d : ℤ) then archSeries p m.toNat else 0) -
        (if m = -1 then dsfExcursionSeries p else 0) +
        (if 0 ≤ m ∧ m ≤ (d : ℤ) - 1 then
          dsfExcursionSeries p * archSeries p (m + 1).toNat else 0) := by
  ext n
  rw [show (1 - dsfExcursionBivar p) * (1 - dsfPosArchBivar p) =
      1 - dsfExcursionBivar p - dsfPosArchBivar p +
        dsfExcursionBivar p * dsfPosArchBivar p by ring,
    PowerSeries.coeff_mk]
  simp only [map_sub, map_add, HahnSeries.coeff_sub, HahnSeries.coeff_add,
    coeff_dsfExcursionBivar, coeff_dsfExcursionBivar_mul_dsfPosArchBivar, coeff_dsfPosArchBivar]
  have h1 : ((coeff n (1 : (HahnSeries ℤ K)⟦X⟧)).coeff m) =
      coeff n (if m = 0 then (1 : K⟦X⟧) else 0) := by
    cases n <;> by_cases hm0 : m = 0 <;> simp [hm0, HahnSeries.coeff_one]
  have h2 : (if m = -1 then coeff n (dsfExcursionSeries p) else 0) =
      coeff n (if m = -1 then dsfExcursionSeries p else 0) := by split_ifs <;> simp
  have h3 : (if 0 ≤ m then coeff n (if m.toNat = 0 then 0 else archSeries p m.toNat) else 0) =
      coeff n (if 1 ≤ m ∧ m ≤ (d : ℤ) then archSeries p m.toNat else 0) := by
    by_cases hm : 1 ≤ m ∧ m ≤ (d : ℤ)
    · rw [ite_eq_left hm, ite_eq_left (by omega : 0 ≤ m), ite_eq_right (by omega : m.toNat ≠ 0)]
    · rw [ite_eq_right hm, map_zero]; split_ifs with h0 hnat
      · rfl
      · rw [archSeries_eq_zero_of_lt p d hbd (by omega), map_zero]
      · rfl
  have h4 : (if 0 ≤ m + 1 then coeff n (dsfExcursionSeries p *
        (if (m + 1).toNat = 0 then 0 else archSeries p (m + 1).toNat)) else 0) =
      coeff n (if 0 ≤ m ∧ m ≤ (d : ℤ) - 1 then
        dsfExcursionSeries p * archSeries p (m + 1).toNat else 0) := by
    by_cases hm : 0 ≤ m ∧ m ≤ (d : ℤ) - 1
    · rw [ite_eq_left hm, ite_eq_left (by omega : 0 ≤ m + 1),
        ite_eq_right (by omega : (m + 1).toNat ≠ 0)]
    · rw [ite_eq_right hm, map_zero]; split_ifs with h0 hnat
      · simp
      · rw [archSeries_eq_zero_of_lt p d hbd (by omega), mul_zero, map_zero]
      · rfl
  rw [h1, h2, h3, h4]
  ring

private lemma wienerHopf_arch_to_laurent {K : Type*} [Field K] (p : ℤ → K) (d : ℕ+)
    (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) :
    LaurentPolynomial.C (seriesToPuiseux (archZeroSeries p)) * dsfKernelLaurent p d =
      (1 - LaurentPolynomial.C (dsfSmallRoot p) * LaurentPolynomial.T (-1)) *
        (1 - ∑ h ∈ Finset.Icc 1 (d : ℕ),
          LaurentPolynomial.C (seriesToPuiseux (archSeries p h)) *
            LaurentPolynomial.T (h : ℤ)) := by
  let S_L : (puiseuxField K)[T;T⁻¹] :=
    LaurentPolynomial.C (seriesToPuiseux (archZeroSeries p)) * dsfKernelLaurent p d
  let S_R : (puiseuxField K)[T;T⁻¹] :=
    (1 - LaurentPolynomial.C (dsfSmallRoot p) * LaurentPolynomial.T (-1)) *
      (1 - ∑ h ∈ Finset.Icc 1 (d : ℕ),
        LaurentPolynomial.C (seriesToPuiseux (archSeries p h)) * LaurentPolynomial.T (h : ℤ))
  change S_L = S_R
  ext m
  have hwh_m := congrArg (fun F : (HahnSeries ℤ K)⟦X⟧ ↦
    seriesToPuiseux (PowerSeries.mk fun n ↦ (coeff n F).coeff m)) (wienerHopf_arch p)
  rw [wienerHopf_arch_lhs_series p d hbd m, wienerHopf_arch_rhs_series p d hbd m] at hwh_m
  have hS_L : S_L.coeff m = seriesToPuiseux ((if m = 0 then archZeroSeries p else 0) -
      (if -1 ≤ m ∧ m ≤ (d : ℤ) then archZeroSeries p * (X * C (p m)) else 0)) := by
    simp only [S_L, dsfKernelLaurent, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    have h1 : (LaurentPolynomial.C (seriesToPuiseux (archZeroSeries p))).coeff m =
        seriesToPuiseux (if m = 0 then archZeroSeries p else 0) := by
      by_cases hm : m = 0 <;> simp [hm]
    have h2 : (∑ j ∈ Finset.Icc (-1 : ℤ) (d : ℤ),
        (LaurentPolynomial.C (seriesToPuiseux (archZeroSeries p)) *
          (LaurentPolynomial.C (TauCeti.puiseuxField.single K 1 (p j)) *
            LaurentPolynomial.T j)).coeff m) =
        seriesToPuiseux
          (if -1 ≤ m ∧ m ≤ (d : ℤ) then archZeroSeries p * (X * C (p m)) else 0) := by
      simp_rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hm : -1 ≤ m ∧ m ≤ (d : ℤ)
      · rw [ite_eq_left hm, Finset.sum_eq_single m]
        · rw [ite_eq_left rfl, ← seriesToPuiseux_X_mul_C]
          simp only [map_mul, mul_assoc]
        · intro j _ hj; simp [hj]
        · intro hmem; exact absurd (Finset.mem_Icc.mpr hm) hmem
      · rw [ite_eq_right hm, map_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp [show j ≠ m from fun h ↦ hm (h ▸ Finset.mem_Icc.mp hj)]
    rw [map_sub, h1, h2]
  have hS_R : S_R.coeff m = seriesToPuiseux ((if m = 0 then 1 else 0) -
      (if 1 ≤ m ∧ m ≤ (d : ℤ) then archSeries p m.toNat else 0) -
      (if m = -1 then dsfExcursionSeries p else 0) +
      (if 0 ≤ m ∧ m ≤ (d : ℤ) - 1 then
        dsfExcursionSeries p * archSeries p (m + 1).toNat else 0)) := by
    let F : (puiseuxField K)[T;T⁻¹] := ∑ h ∈ Finset.Icc 1 (d : ℕ),
      LaurentPolynomial.C (seriesToPuiseux (archSeries p h)) * LaurentPolynomial.T (h : ℤ)
    have hF_coeff : ∀ k : ℤ, F.coeff k =
        if 1 ≤ k ∧ k ≤ (d : ℤ) then seriesToPuiseux (archSeries p k.toNat) else 0 := fun k ↦ by
      simp only [F, AddMonoidAlgebra.coeff_sum, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single]
      rw [Finset.sum_apply']
      simp_rw [Finsupp.single_apply]
      by_cases hk : 1 ≤ k ∧ k ≤ (d : ℤ)
      · rw [ite_eq_left hk, Finset.sum_eq_single k.toNat]
        · simp [show (k.toNat : ℤ) = k by omega]
        · intro h _ hne; exact ite_eq_right (by omega)
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun h hh ↦ ?_
        exact ite_eq_right fun heq ↦ hk ⟨by have := (Finset.mem_Icc.mp hh).1; omega,
          by have := (Finset.mem_Icc.mp hh).2; omega⟩
    have hmul_F : (LaurentPolynomial.C (dsfSmallRoot p) * LaurentPolynomial.T (-1) * F).coeff m =
        if 0 ≤ m ∧ m ≤ (d : ℤ) - 1 then
          dsfSmallRoot p * seriesToPuiseux (archSeries p (m + 1).toNat) else 0 := by
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply,
        neg_neg, add_comm 1 m, hF_coeff (m + 1)]
      by_cases hm : 0 ≤ m ∧ m ≤ (d : ℤ) - 1
      · rw [ite_eq_left hm, ite_eq_left (by omega : 1 ≤ m + 1 ∧ m + 1 ≤ (d : ℤ))]
      · rw [ite_eq_right hm, ite_eq_right (by omega : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ (d : ℤ))), mul_zero]
    rw [show S_R = 1 - F - LaurentPolynomial.C (dsfSmallRoot p) * LaurentPolynomial.T (-1) +
        LaurentPolynomial.C (dsfSmallRoot p) * LaurentPolynomial.T (-1) * F by simp [S_R, F]; ring]
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sub,
      Finsupp.add_apply, Finsupp.sub_apply, Finsupp.sub_apply, hmul_F,
      show (1 : (puiseuxField K)[T;T⁻¹]).coeff m = if m = 0 then 1 else 0 by
        rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply],
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      hF_coeff, map_add, map_sub, map_sub]
    have hs1 : seriesToPuiseux (if m = 0 then (1 : K⟦X⟧) else 0) = if m = 0 then 1 else 0 := by
      split_ifs <;> simp
    have hs2 : seriesToPuiseux (if 1 ≤ m ∧ m ≤ (d : ℤ) then archSeries p m.toNat else 0) =
        if 1 ≤ m ∧ m ≤ (d : ℤ) then seriesToPuiseux (archSeries p m.toNat) else 0 := by
      split_ifs <;> simp
    have hs3 : seriesToPuiseux (if m = -1 then dsfExcursionSeries p else 0) =
        if m = -1 then dsfSmallRoot p else 0 := by
      split_ifs <;> simp [dsfSmallRoot, seriesToPuiseux]
    have hs4 : seriesToPuiseux (if 0 ≤ m ∧ m ≤ (d : ℤ) - 1 then
          dsfExcursionSeries p * archSeries p (m + 1).toNat else 0) =
        if 0 ≤ m ∧ m ≤ (d : ℤ) - 1 then
          dsfSmallRoot p * seriesToPuiseux (archSeries p (m + 1).toNat) else 0 := by
      split_ifs <;> simp [map_mul, dsfSmallRoot, seriesToPuiseux]
    simp only [hs1, hs2, hs3, hs4, eq_comm (a := (-1 : ℤ)) (b := m)]
  rw [hS_L, hS_R, hwh_m]

/-- **Arch-factor splitting (`1 - ∑_{h=1}^d A_h^≥(s) u^h = ∏_{i=0}^{d-1} (1 - U_i(s)^{-1} u)`).**
For bounded increments `p j = 0` (`j > d`), the positive-tilt arch polynomial in
`(puiseuxField K)[X]` factors linearly over the inverses of the `d` large Puiseux roots. -/
theorem one_sub_sum_archSeries_eq_prod {K : Type*} [Field K] [CharZero K]
    (p : ℤ → K) (d : ℕ+) (hpd : p d ≠ 0) (hpm1 : p (-1) ≠ 0)
    (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) {ζ r : K} (hζ : IsPrimitiveRoot ζ d)
    (hr : r ^ (d : ℕ) = p d) :
    (1 - ∑ h ∈ Finset.Icc 1 (d : ℕ),
        Polynomial.C (levelEmbedding K 1 (archSeries p h : K⸨X⸩)) * Polynomial.X ^ h) =
      ∏ i : Fin d, (1 - Polynomial.C (dsfLargeRoot p d (ζ ^ i.1) r)⁻¹ * Polynomial.X) := by
  have h1 := wienerHopf_arch_to_laurent p d hbd
  have hU_eq : seriesToPuiseux (archZeroSeries p) *
      (TauCeti.puiseuxField.single K 1 (p (-1)) * (dsfSmallRoot p)⁻¹) = 1 := by
    have hU := congrArg seriesToPuiseux (dsfExcursionSeries_eq_X_mul_archZero p)
    have hU0 := dsfSmallRoot_ne_zero p hpm1
    rw [map_mul, seriesToPuiseux_X_mul_C] at hU
    change dsfSmallRoot p =
      TauCeti.puiseuxField.single K 1 (p (-1)) * seriesToPuiseux (archZeroSeries p) at hU
    have hmul := congrArg (· * (dsfSmallRoot p)⁻¹) hU
    rw [mul_inv_cancel₀ hU0] at hmul; linear_combination -hmul
  have hcancel1 : (1 - LaurentPolynomial.C (dsfSmallRoot p) * LaurentPolynomial.T (-1)) *
      (1 - ∑ h ∈ Finset.Icc 1 (d : ℕ),
        LaurentPolynomial.C (seriesToPuiseux (archSeries p h)) * LaurentPolynomial.T (h : ℤ)) =
      (1 - LaurentPolynomial.C (dsfSmallRoot p) * LaurentPolynomial.T (-1)) *
        ∏ i : Fin d,
          (1 - LaurentPolynomial.C (dsfLargeRoot p d (ζ ^ i.1) r)⁻¹ * LaurentPolynomial.T 1) := by
    rw [← h1, dsfKernelLaurent_eq_prod p d hpd hpm1 hbd hζ hr,
      ← mul_assoc (LaurentPolynomial.C (seriesToPuiseux (archZeroSeries p))),
      ← mul_assoc (LaurentPolynomial.C (seriesToPuiseux (archZeroSeries p))),
      ← map_mul, hU_eq, map_one, one_mul]
  have hnz : (1 - LaurentPolynomial.C (dsfSmallRoot p) * LaurentPolynomial.T (-1) :
      (puiseuxField K)[T;T⁻¹]) ≠ 0 := by
    intro h0; have hc := congrArg (fun f : (puiseuxField K)[T;T⁻¹] ↦ f.coeff 0) h0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← map_one LaurentPolynomial.C,
      LaurentPolynomial.C_apply, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single] at hc
    simp at hc
  have hcancel2 := mul_left_cancel₀ hnz hcancel1
  refine Polynomial.toLaurent_injective ?_
  simpa only [map_sub, map_one, map_sum, map_mul, Polynomial.toLaurent_C,
    Polynomial.toLaurent_X_pow, map_prod, Polynomial.toLaurent_X, seriesToPuiseux,
    RingHom.comp_apply, AlgHom.coe_toRingHom] using hcancel2

private noncomputable def bivarSeriesToHahn {K : Type*} [CommRing K] :
    (K⟦X⟧)⟦X⟧ →+* (HahnSeries ℤ K)⟦X⟧ where
  toFun F := ofNatPowerSeries (fun m ↦ coeff m F)
  map_zero' := by ext n h; simp
  map_one' := by
    ext n h; rw [coeff_ofNatPowerSeries]
    rcases n with _ | n
    · by_cases h0 : h = 0
      · subst h0; simp
      · by_cases hh : 0 ≤ h
        · have hne : h.toNat ≠ 0 := by omega
          simp [hh, h0, hne]
        · simp [hh, h0]
    · by_cases hh : 0 ≤ h
      · by_cases hn : h.toNat = 0 <;> simp [hh, hn]
      · simp [hh]
  map_add' F G := by
    ext n h
    simp only [coeff_ofNatPowerSeries, map_add, HahnSeries.coeff_add]
    split_ifs <;> simp
  map_mul' F G := by
    ext n h; rw [coeff_ofNatPowerSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      HahnSeries.coeff_sum]
    simp_rw [HahnSeries.coeff_mul, coeff_ofNatPowerSeries]
    by_cases hh : 0 ≤ h
    · rw [ite_eq_left hh, map_sum]
      have hsub_inner : ∀ ij : ℕ × ℕ,
          (Finset.antidiagonal (coeff ij.1 (ofNatPowerSeries fun m ↦ coeff m F)).isPWO_support
            (coeff ij.2 (ofNatPowerSeries fun m ↦ coeff m G)).isPWO_support h) ⊆
            (Finset.HasAntidiagonal.antidiagonal h.toNat).image
              (fun ab : ℕ × ℕ ↦ ((ab.1 : ℤ), (ab.2 : ℤ))) := fun ij ⟨a, b⟩ hab ↦ by
        rcases Finset.mem_antidiagonal.mp hab with ⟨ha, hb, hsum⟩
        have ha0 : 0 ≤ a := by
          by_contra hlt; exact ha (by rw [coeff_ofNatPowerSeries, ite_eq_right hlt])
        have hb0 : 0 ≤ b := by
          by_contra hlt; exact hb (by rw [coeff_ofNatPowerSeries, ite_eq_right hlt])
        exact Finset.mem_image.mpr ⟨(a.toNat, b.toNat),
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega),
          Prod.ext (by omega) (by omega)⟩
      have hinner : ∀ ij : ℕ × ℕ,
          (∑ x ∈ Finset.antidiagonal
              (coeff ij.1 (ofNatPowerSeries fun m ↦ coeff m F)).isPWO_support
              (coeff ij.2 (ofNatPowerSeries fun m ↦ coeff m G)).isPWO_support h,
            (if 0 ≤ x.1 then coeff ij.1 (coeff x.1.toNat F) else 0) *
              (if 0 ≤ x.2 then coeff ij.2 (coeff x.2.toNat G) else 0)) =
            ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal h.toNat,
              coeff ij.1 (coeff ab.1 F) * coeff ij.2 (coeff ab.2 G) := fun ⟨i, j⟩ ↦ by
        rw [Finset.sum_subset (hsub_inner (i, j)) fun x hxS hx ↦ by
            simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, not_and_or,
              not_not] at hx
            rcases hx with ha | hb | hsum
            · rw [coeff_ofNatPowerSeries] at ha; rw [ha, zero_mul]
            · rw [coeff_ofNatPowerSeries] at hb; rw [hb, mul_zero]
            · rcases Finset.mem_image.mp hxS with ⟨ab, hab, rfl⟩
              exact absurd (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega) hsum,
          Finset.sum_image fun _ _ _ _ heq ↦
            Prod.ext (Int.ofNat.inj (congrArg Prod.fst heq))
              (Int.ofNat.inj (congrArg Prod.snd heq))]
        exact Finset.sum_congr rfl fun ab _ ↦ by simp
      simp_rw [hinner, PowerSeries.coeff_mul]
      rw [Finset.sum_comm]
    · rw [ite_eq_right hh]
      refine (Finset.sum_eq_zero fun ij _ ↦ Finset.sum_eq_zero fun x hx ↦ ?_).symm
      have hsum : x.1 + x.2 = h := (Finset.mem_antidiagonal.mp hx).2.2
      by_cases hx1 : 0 ≤ x.1
      · rw [ite_eq_right (by omega : ¬ 0 ≤ x.2), mul_zero]
      · rw [ite_eq_right hx1, zero_mul]

private lemma coeff_neg_logOf_posArchBivar_trunc {K : Type*} [Field K] [Algebra ℚ K]
    (p : ℤ → K) (d : ℕ+) (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) {h : ℕ} (hh : 1 ≤ h) :
    coeff h (-PowerSeries.logOf ((1 : (K⟦X⟧)⟦X⟧) -
        ∑ k ∈ Finset.Icc 1 (d : ℕ), C (archSeries p k) * X ^ k)) =
      PowerSeries.mk fun ℓ' ↦ (ℓ' : ℚ)⁻¹ • dsfCoeff p ℓ' (h : ℤ) := by
  let F : (K⟦X⟧)⟦X⟧ := ∑ k ∈ Finset.Icc 1 (d : ℕ), C (archSeries p k) * X ^ k
  let F1 : (K⟦X⟧)⟦X⟧ := 1 - F
  change coeff h (-PowerSeries.logOf F1) = _
  have hpos : bivarSeriesToHahn F1 = 1 - dsfPosArchBivar p := by
    ext n m
    dsimp only [F1, F]
    rw [map_sub, map_one, map_sum, map_sub, map_sub,
      HahnSeries.coeff_sub, HahnSeries.coeff_sub]
    congr 1
    rw [bivarSeriesToHahn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      map_sum, HahnSeries.coeff_sum]
    simp_rw [coeff_ofNatPowerSeries]
    rw [coeff_dsfPosArchBivar]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hm : 0 ≤ m
    · simp_rw [ite_eq_left hm]
      by_cases hmd : 1 ≤ m ∧ m ≤ (d : ℤ)
      · rw [ite_eq_right (by omega : m.toNat ≠ 0), Finset.sum_eq_single m.toNat]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
      · by_cases hm0 : m = 0
        · subst hm0
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have := (Finset.mem_Icc.mp hx).1
          rw [ite_eq_right (by omega), mul_zero, map_zero]
        · rw [ite_eq_right (by omega : m.toNat ≠ 0),
            archSeries_eq_zero_of_lt p d hbd (by omega), map_zero]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have := Finset.mem_Icc.mp hk
          rw [ite_eq_right (by omega : m.toNat ≠ k), mul_zero, map_zero]
    · simp [hm]
  have hlog_bivar : bivarSeriesToHahn (-PowerSeries.logOf F1) =
      -PowerSeries.logOf (1 - dsfPosArchBivar p) := by
    have hF1_eq : F1 = 1 - F := rfl
    have hF0 : constantCoeff F = 0 := by
      simp only [F, map_sum, map_mul, PowerSeries.constantCoeff_C, map_pow,
        PowerSeries.constantCoeff_X]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [zero_pow hk0, mul_zero]
    have hG0 : ∀ k, constantCoeff (coeff k F) = 0 := fun k ↦ by
      simp only [F, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      split_ifs
      · rw [mul_one]; exact constantCoeff_archSeries_of_pos p (Finset.mem_Icc.mp hm).1
      · simp
    have hXdvd : ∀ k, (X : K⟦X⟧) ∣ coeff k F := fun k ↦ PowerSeries.X_dvd_iff.mpr (hG0 k)
    have hXdvd_pow : ∀ m k, (X : K⟦X⟧) ^ m ∣ coeff k (F ^ m) := by
      intro m; induction m with
      | zero => intro k; simp
      | succ m ih =>
        intro k; rw [pow_succ F m, PowerSeries.coeff_mul, pow_succ (X : K⟦X⟧) m]
        exact Finset.dvd_sum fun ab _ ↦ mul_dvd_mul (ih ab.1) (hXdvd ab.2)
    have hFbivar : bivarSeriesToHahn F = dsfPosArchBivar p := by
      have h := congrArg (1 - ·) hpos
      simpa only [F1, map_sub, map_one, sub_sub_cancel] using h
    ext n z
    rw [bivarSeriesToHahn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      coeff_ofNatPowerSeries]
    by_cases hz : 0 ≤ z
    · rw [ite_eq_left hz]
      have hLHS_z : coeff z.toNat (-PowerSeries.logOf F1) =
          ∑ m ∈ Finset.Icc 1 z.toNat, algebraMap ℚ K⟦X⟧ (m : ℚ)⁻¹ * coeff z.toNat (F ^ m) :=
        hF1_eq ▸ coeff_neg_logOf_one_sub hF0 z.toNat
      have hRHS_z : coeff n (-PowerSeries.logOf (1 - dsfPosArchBivar p)) =
          ∑ m ∈ Finset.Icc 1 n,
            algebraMap ℚ (HahnSeries ℤ K) (m : ℚ)⁻¹ * coeff n (dsfPosArchBivar p ^ m) :=
        coeff_neg_logOf_one_sub (constantCoeff_dsfPosArchBivar p) n
      rw [hLHS_z, hRHS_z, HahnSeries.coeff_sum]
      simp_rw [hahn_coeff_algebraMap_mul]
      have hterm_L : (∑ m ∈ Finset.Icc 1 z.toNat,
          algebraMap ℚ K⟦X⟧ (m : ℚ)⁻¹ * coeff z.toNat (F ^ m)).coeff n =
          ∑ m ∈ Finset.Icc 1 z.toNat, (m : ℚ)⁻¹ • (coeff z.toNat (F ^ m)).coeff n := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [← Algebra.smul_def, PowerSeries.coeff_smul]
      have hterm_R : ∀ m : ℕ, (coeff n (dsfPosArchBivar p ^ m)).coeff z =
          (coeff z.toNat (F ^ m)).coeff n := fun m ↦ by
        rw [← hFbivar, ← map_pow bivarSeriesToHahn F m, bivarSeriesToHahn,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_ofNatPowerSeries,
          ite_eq_left hz]
      simp_rw [hterm_L, hterm_R]
      have hsubset : ∀ s t : Finset ℕ, s ⊆ t →
          (∀ m ∈ t, m ∉ s → (m : ℚ)⁻¹ • (coeff z.toNat (F ^ m)).coeff n = 0) →
          ∑ m ∈ s, (m : ℚ)⁻¹ • (coeff z.toNat (F ^ m)).coeff n =
            ∑ m ∈ t, (m : ℚ)⁻¹ • (coeff z.toNat (F ^ m)).coeff n :=
        fun s t hst h0 ↦ Finset.sum_subset hst h0
      have hL_ext := hsubset (Finset.Icc 1 z.toNat) (Finset.Icc 1 z.toNat ∪ Finset.Icc 1 n)
        Finset.subset_union_left fun m hm hm' ↦ by
          simp only [Finset.mem_union, Finset.mem_Icc, not_and, not_le] at hm hm'
          have hmz : z.toNat < m := by rcases hm with h1 | h2 <;> [omega; exact hm' h2.1]
          have hpow0 : coeff z.toNat (F ^ m) = 0 :=
            PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd
              (PowerSeries.X_dvd_iff.mpr hF0) m) z.toNat hmz
          rw [hpow0, map_zero, Algebra.smul_def, mul_zero]
      have hR_ext := hsubset (Finset.Icc 1 n) (Finset.Icc 1 z.toNat ∪ Finset.Icc 1 n)
        Finset.subset_union_right fun m hm hm' ↦ by
          simp only [Finset.mem_union, Finset.mem_Icc, not_and, not_le] at hm hm'
          have hmn : n < m := by rcases hm with h1 | h2 <;> [exact hm' h1.1; omega]
          rw [PowerSeries.X_pow_dvd_iff.mp (hXdvd_pow m z.toNat) n hmn,
            Algebra.smul_def, mul_zero]
      exact hL_ext.trans hR_ext.symm
    · rw [ite_eq_right hz]
      exact (coeff_neg_logOf_one_sub_dsfPosArchBivar_of_le_zero p n (by omega)).symm
  have hcoeff_log := congrArg (fun G : (HahnSeries ℤ K)⟦X⟧ ↦
      PowerSeries.mk fun n ↦ (coeff n G).coeff (h : ℤ)) hlog_bivar
  have hcoeff_eq : coeff h (-PowerSeries.logOf F1) =
      PowerSeries.mk fun n ↦ (coeff n (-PowerSeries.logOf (1 - dsfPosArchBivar p))).coeff
        (h : ℤ) := by
    ext n
    have hn := congrArg (fun G : K⟦X⟧ ↦ coeff n G) hcoeff_log
    simpa [bivarSeriesToHahn, coeff_ofNatPowerSeries] using hn
  rw [hcoeff_eq]
  ext ℓ'
  have h2 := congrArg (fun G : (HahnSeries ℤ K)⟦X⟧ ↦ (coeff ℓ' G).coeff (h : ℤ))
    (ofNatPowerSeries_div_dsfCoeff_eq_neg_logOf p)
  have hne : h ≠ 0 := by omega
  rw [coeff_ofNatPowerSeries, ite_eq_left (Int.natCast_nonneg h), Int.toNat_natCast,
    ite_eq_right hne, PowerSeries.coeff_mk] at h2
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact h2.symm

/-- **Logarithmic large-root symmetric-power identity (`eq:logseriesbis`).** For every $h \ge 1$
and $\ell \ge 1$, $[s^\ell] \sum_{i=0}^{d-1} U_i(s)^{-h} = \frac{h}{\ell} P_{\ell, h}$. -/
theorem coeff_sum_largeRoot_inv_pow {K : Type*} [Field K] [CharZero K]
    (p : ℤ → K) (d : ℕ+) (hpd : p d ≠ 0) (hpm1 : p (-1) ≠ 0)
    (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) {ζ r : K} (hζ : IsPrimitiveRoot ζ d)
    (hr : r ^ (d : ℕ) = p d) {h ℓ : ℕ} (hh : 1 ≤ h) (hℓ : 1 ≤ ℓ) :
    (∑ i : Fin d, dsfLargeRoot p d (ζ ^ i.1) r ^ (-(h : ℤ)) : HahnSeries ℚ K).coeff (ℓ : ℚ) =
      ((h : K) / (ℓ : K)) * dsfCoeff p ℓ (h : ℤ) := by
  have hprod_puis := one_sub_sum_archSeries_eq_prod p d hpd hpm1 hbd hζ hr
  let V : Fin d → K⟦X⟧ := fun i ↦ dsfLargeInvBranch p d (ζ ^ i.1) r
  have harch_exp : ∀ k : ℕ, levelEmbedding K 1 (archSeries p k : K⸨X⸩) =
      levelEmbedding K d
        ((PowerSeries.expand (d : ℕ) d.ne_zero (archSeries p k) : K⟦X⟧) : K⸨X⸩) := by
    intro k
    rw [← LaurentSeries.expand_coe, TauCeti.puiseuxField.levelEmbedding_expand_self,
      TauCeti.puiseuxField.algebraMap_laurentSeries_apply]
  have hV_exp : ∀ i : Fin d, (dsfLargeRoot p d (ζ ^ i.1) r)⁻¹ =
      levelEmbedding K d (V i : K⸨X⸩) := fun i ↦ by
    change ((levelEmbedding K d (V i : K⸨X⸩))⁻¹)⁻¹ = _; rw [inv_inv]
  simp_rw [harch_exp, hV_exp] at hprod_puis
  have hinj_alg : Function.Injective
      (Polynomial.mapRingHom (RingHom.comp (levelEmbedding K d : K⸨X⸩ →+* puiseuxField K)
        (HahnSeries.ofPowerSeries ℤ K))) :=
    Polynomial.map_injective _ ((levelEmbedding K d).injective.comp
      (HahnSeries.ofPowerSeries_injective))
  have hprod_ps : (1 - ∑ k ∈ Finset.Icc 1 (d : ℕ),
      Polynomial.C (PowerSeries.expand (d : ℕ) d.ne_zero (archSeries p k)) * Polynomial.X ^ k) =
      ∏ i : Fin d, (1 - Polynomial.C (V i) * Polynomial.X) := by
    apply hinj_alg
    change Polynomial.map _ _ = Polynomial.map _ _
    simpa only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_C, Polynomial.map_X,
      RingHom.comp_apply, AlgHom.coe_toRingHom] using hprod_puis
  have hprod_bivar : (1 - ∑ k ∈ Finset.Icc 1 (d : ℕ),
      C (PowerSeries.expand (d : ℕ) d.ne_zero (archSeries p k)) * X ^ k : (K⟦X⟧)⟦X⟧) =
      ∏ i : Fin d, (1 - C (V i) * X : (K⟦X⟧)⟦X⟧) := by
    have hc := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K⟦X⟧)) hprod_ps
    simpa only [map_sub, map_one, map_sum, map_mul, map_pow, map_prod,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using hc
  have hlog := congrArg (fun F ↦ -PowerSeries.logOf F) hprod_bivar
  have hlog_prod : ∀ (s : Finset (Fin d)) (f : Fin d → (K⟦X⟧)⟦X⟧),
      (∀ i ∈ s, constantCoeff (f i) = 1) →
      PowerSeries.logOf (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.logOf (f i) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha1 : constantCoeff (f a) = 1 := hf a (Finset.mem_insert_self a s)
      have hs1 : constantCoeff (∏ i ∈ s, f i) = 1 := by
        rw [map_prod]; exact Finset.prod_eq_one fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.logOf_mul ha1 hs1,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  have hlogR : -PowerSeries.logOf (∏ i : Fin d, (1 - C (V i) * X : (K⟦X⟧)⟦X⟧)) =
      ∑ i : Fin d, PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (V i ^ k) := by
    rw [hlog_prod Finset.univ _ fun i _ ↦ by simp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.logOf_one_sub_C_mul_X (V i)]
    ext k; simp
  have hmapL : (1 - ∑ k ∈ Finset.Icc 1 (d : ℕ),
      C (PowerSeries.expand (d : ℕ) d.ne_zero (archSeries p k)) * X ^ k : (K⟦X⟧)⟦X⟧) =
      ((1 : (K⟦X⟧)⟦X⟧) - ∑ k ∈ Finset.Icc 1 (d : ℕ),
        C (archSeries p k) * X ^ k).map (PowerSeries.expand (d : ℕ) d.ne_zero).toRingHom := by
    simp [map_sub, map_one, map_sum, map_mul, map_pow, PowerSeries.map_X]
  let F1 : (K⟦X⟧)⟦X⟧ := 1 - ∑ k ∈ Finset.Icc 1 (d : ℕ), C (archSeries p k) * X ^ k
  have hF1 : constantCoeff F1 = 1 := by
    simp only [F1, map_sub, map_one, map_sum, map_mul, PowerSeries.constantCoeff_C, map_pow,
      PowerSeries.constantCoeff_X]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero], sub_zero]
  have hlog_map : PowerSeries.logOf
      (F1.map (PowerSeries.expand (d : ℕ) d.ne_zero).toRingHom) =
      (PowerSeries.logOf F1).map (PowerSeries.expand (d : ℕ) d.ne_zero).toRingHom := by
    have hsub : HasSubst (F1 - 1) := .of_constantCoeff_zero' (by simp [hF1])
    conv_lhs =>
      rw [PowerSeries.logOf_eq,
        show F1.map (PowerSeries.expand (d : ℕ) d.ne_zero).toRingHom - 1 =
          (F1 - 1).map (PowerSeries.expand (d : ℕ) d.ne_zero).toRingHom by simp,
        ← PowerSeries.map_log (PowerSeries.expand (d : ℕ) d.ne_zero).toRingHom]
    rw [PowerSeries.logOf_eq, PowerSeries.map, PowerSeries.map_subst hsub]
    rfl
  rw [hlogR, hmapL, hlog_map] at hlog
  have hlogL_coeff : coeff h (-PowerSeries.logOf F1) =
      PowerSeries.mk fun ℓ' ↦ (ℓ' : ℚ)⁻¹ • dsfCoeff p ℓ' (h : ℤ) :=
    coeff_neg_logOf_posArchBivar_trunc p d hbd hh
  have hlog' := congrArg (fun G : (K⟦X⟧)⟦X⟧ ↦ coeff (d * ℓ) (coeff h G)) hlog
  have hL_side : coeff (d * ℓ) (coeff h (-(PowerSeries.logOf F1).map
      (PowerSeries.expand (d : ℕ) d.ne_zero).toRingHom)) =
      (ℓ : K)⁻¹ * dsfCoeff p ℓ (h : ℤ) := by
    rw [← map_neg, PowerSeries.coeff_map]
    change coeff (d * ℓ)
      (PowerSeries.expand (d : ℕ) d.ne_zero (coeff h (-PowerSeries.logOf F1))) = _
    rw [hlogL_coeff, PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk, Algebra.smul_def,
      map_inv₀, map_natCast]
  have hR_side : coeff (d * ℓ)
      (coeff h (∑ i : Fin d, PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • V i ^ k)) =
      (h : K)⁻¹ * (∑ i : Fin d, V i ^ h).coeff (d * ℓ) := by
    simp only [map_sum, PowerSeries.coeff_mk, PowerSeries.coeff_smul]
    simp_rw [Algebra.smul_def, map_inv₀, map_natCast, ← Finset.mul_sum]
  have h_eq : (ℓ : K)⁻¹ * dsfCoeff p ℓ (h : ℤ) =
      (h : K)⁻¹ * (∑ i : Fin d, V i ^ h).coeff (d * ℓ) := by
    simpa only [hL_side, hR_side] using hlog'
  have hLHS : (∑ i : Fin d, (dsfLargeRoot p d (ζ ^ i.1) r : HahnSeries ℚ K) ^ (-(h : ℤ))).coeff
      (ℓ : ℚ) = (∑ i : Fin d, V i ^ h).coeff (d * ℓ) := by
    have hpow : ∀ i : Fin d,
        (dsfLargeRoot p d (ζ ^ i.1) r : HahnSeries ℚ K) ^ (-(h : ℤ)) =
          LaurentSeries.ramifiedEmbedding K d ((V i ^ h : K⟦X⟧) : K⸨X⸩) := fun i ↦ by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← IntermediateField.coe_inv, hV_exp i,
        TauCeti.puiseuxField.coe_levelEmbedding, ← map_pow, ← map_pow]
    have hsum_hahn : (∑ i : Fin d, (dsfLargeRoot p d (ζ ^ i.1) r : HahnSeries ℚ K) ^ (-(h : ℤ))) =
        LaurentSeries.ramifiedEmbedding K d ((∑ i : Fin d, V i ^ h : K⟦X⟧) : K⸨X⸩) := by
      simp_rw [hpow, ← map_sum]
    rw [hsum_hahn, show (ℓ : ℚ) = (((d * ℓ : ℕ) : ℤ) : ℚ) / (d : ℕ) by
        push_cast; rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr d.ne_zero)],
      LaurentSeries.coeff_ramifiedEmbedding_intCast_div, HahnSeries.ofPowerSeries_apply_coeff]
  rw [hLHS]
  have hhK : (h : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓK : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (∑ i : Fin d, V i ^ h).coeff (d * ℓ)
      = (h : K) * ((h : K)⁻¹ * (∑ i : Fin d, V i ^ h).coeff (d * ℓ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hhK, one_mul]
    _ = (h : K) * ((ℓ : K)⁻¹ * dsfCoeff p ℓ (h : ℤ)) := by rw [← h_eq]
    _ = ((h : K) / (ℓ : K)) * dsfCoeff p ℓ (h : ℤ) := by field_simp [hℓK]

/-- Existence of a primitive `d`-th root of unity and `d`-th root of `p d` over an algebraically
closed field $K$ of characteristic $0$, bundling all bounded-increment Puiseux roots. -/
theorem exists_dsfPuiseuxRoots {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (p : ℤ → K) (d : ℕ+) (hpd : p d ≠ 0) (hpm1 : p (-1) ≠ 0)
    (hbd : ∀ j : ℤ, (d : ℤ) < j → p j = 0) :
    ∃ (ζ r : K), IsPrimitiveRoot ζ d ∧ r ^ (d : ℕ) = p d ∧
      (∀ {h ℓ : ℕ}, 1 ≤ h → 1 ≤ ℓ →
        (∑ i : Fin d, dsfLargeRoot p d (ζ ^ i.1) r ^ (-(h : ℤ)) : HahnSeries ℚ K).coeff
          (ℓ : ℚ) = ((h : K) / (ℓ : K)) * dsfCoeff p ℓ (h : ℤ)) := by
  have : NeZero ((d : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr d.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := (IsSepClosed.hasEnoughRootsOfUnity K d).prim
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (p d) d.pos
  exact ⟨ζ, r, hζ, hr, fun hh hℓ ↦
    coeff_sum_largeRoot_inv_pow p d hpd hpm1 hbd hζ hr hh hℓ⟩

end PuiseuxFactorization

/-! ### Concrete Catalan witness (`p_{-1} = p_1 = 1`) -/

section CatalanWitness

/-- Step weights for simple symmetric Dyck-type DSF walks (`p (-1) = p 1 = 1`, all other steps
`0`). -/
def dsfCatalanWeights (R : Type*) [Zero R] [One R] (j : ℤ) : R :=
  if j = -1 ∨ j = 1 then 1 else 0

/-- **Catalan witness.** For $p_{-1} = p_1 = 1$ (and all other $p_j = 0$) over any commutative
ring $R$ (including any `[Nontrivial R]`), $U(s) = s \cdot C(s^2)$ where $C$ is the Catalan
generating series `PowerSeries.catalanSeries`. -/
theorem dsfExcursionSeries_catalan (R : Type*) [CommRing R] :
    dsfExcursionSeries (dsfCatalanWeights R) =
      X * (PowerSeries.catalanSeries.map (Nat.castRingHom R)).subst (X ^ 2) := by
  have hshift : dsfShiftSeries (dsfCatalanWeights R) = 1 + X ^ 2 := by
    ext k; rcases k with _ | _ | _ | k
    · simp [dsfCatalanWeights]
    · simp [dsfCatalanWeights]
    · simp [dsfCatalanWeights]
    · simp [dsfCatalanWeights]; omega
  have hcat : (PowerSeries.catalanSeries.map (Nat.castRingHom R)) ^ 2 * X + 1 =
      PowerSeries.catalanSeries.map (Nat.castRingHom R) := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom R))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa only [map_add, map_mul, map_pow, PowerSeries.map_X, map_one] using h
  have hcat_sub := congrArg (PowerSeries.subst (X ^ 2 : R⟦X⟧)) hcat
  have hX2 : HasSubst (X ^ 2 : R⟦X⟧) := .X_pow (by decide)
  rw [PowerSeries.subst_add hX2, PowerSeries.subst_mul hX2, PowerSeries.subst_pow hX2,
    PowerSeries.subst_X hX2, ← PowerSeries.coe_substAlgHom hX2, map_one,
    PowerSeries.coe_substAlgHom] at hcat_sub
  set C2 : R⟦X⟧ := (PowerSeries.catalanSeries.map (Nat.castRingHom R)).subst (X ^ 2)
  have hXC2 : constantCoeff (X * C2) = 0 := by simp
  have hsub : HasSubst (X * C2) := .of_constantCoeff_zero' hXC2
  symm
  refine (eq_dsfExcursionSeries_iff (dsfCatalanWeights R)).mpr ⟨hXC2, ?_⟩
  rw [hshift, PowerSeries.subst_add hsub, ← PowerSeries.coe_substAlgHom hsub, map_one,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_pow hsub, PowerSeries.subst_X hsub]
  calc X * C2 = X * (C2 ^ 2 * X ^ 2 + 1) := by rw [hcat_sub]
    _ = X * (1 + (X * C2) ^ 2) := by ring

/-- Explicit Catalan coefficients of `dsfExcursionSeries (dsfCatalanWeights R)`: odd coefficients
are `_root_.catalan (n / 2)` and even coefficients vanish. -/
@[simp] theorem coeff_dsfExcursionSeries_catalan (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (dsfExcursionSeries (dsfCatalanWeights R)) =
      if Even n then 0 else (_root_.catalan (n / 2) : R) := by
  rw [dsfExcursionSeries_catalan]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_subst_eq_sum_range _ (by simp) n]
    simp_rw [PowerSeries.coeff_map, PowerSeries.catalanSeries_coeff, eq_natCast, smul_eq_mul,
      ← pow_mul, PowerSeries.coeff_X_pow]
    by_cases hn : Even (n + 1)
    · rw [ite_eq_left hn]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : n ≠ 2 * k := by rcases hn with ⟨m, hm⟩; omega
      rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right hn]
      obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by
        have hodd : (n + 1) % 2 = 1 := Nat.not_even_iff_odd.mp hn |> Nat.odd_iff.mp
        omega⟩
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left hm, show (n + 1) / 2 = m by omega, mul_one]
      · intro k _ hk; rw [ite_eq_right (by omega : n ≠ 2 * k), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

end CatalanWitness

end Combinatorics

module

public import PaperLib.RingTheory.MvFormalGroup.Logarithm
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# $p$-Adic Approximation of Formal Logarithms and Wiles's Graded Valuation Estimate

This module develops the $p$-adic approximation of the formal logarithm of a commutative
multivariate formal group law via rescaled multiplication-by-$p^k$ maps
`L_k(X) = p^{-k} [p^k]_F(X)`, building on `PaperLib.RingTheory.MvFormalGroup.Logarithm`:

- **Rescaled multiplication-by-$p^k$ series** (`MvFormalGroup.rescaledPPowSeries`,
  `MvFormalGroup.additive_nsmulSeries`,
  `MvFormalGroup.nsmulSeries_eq_substComp_expSeries_logSeries`):
  for any commutative formal group law `F` over a commutative `ℚ`-algebra `K`,
  `[n]_F = E_F(n * L_F)` and `originJacobian (F.rescaledPPowSeries p k) = 1`.
- **Mixed-characteristic convergence** (`MvFormalGroup.coeff_rescaledPPowSeries_sub_logSeries_mem`,
  `MvFormalGroup.eq_coeff_logSeries_of_p_adic_limit`): for any commutative formal group law `F`
  over a commutative ring `R` equipped with a ring homomorphism `ι : R →+* K` into a commutative
  `ℚ`-algebra `K` whose denominators are cleared by powers of `p`, the coefficients of
  `(F.map ι).rescaledPPowSeries p k - (F.map ι).logSeries` tend `p`-adically to `0` (`O(p^{k - N})`
  in `ι(R)`), uniquely characterizing `L_F` when `ι` is injective and `R` is `p`-adically separated.
- **$p$-adic convergence and Wiles's graded valuation Cauchy estimate**
  (`MvFormalGroup.tendsto_coeff_rescaledPPowSeries`,
  `MvFormalGroup.eq_coeff_logSeries_of_padic_limit`,
  `MvFormalGroup.gradedVal`, `MvFormalGroup.wiles_le_addValuation_coeff_nsmulSeries_p_pow`,
  `MvFormalGroup.wiles_le_gradedVal_nsmulSeries_p_pow`,
  `MvFormalGroup.wiles_le_addValuation_coeff_rescaledPPowSeries_sub`,
  `MvFormalGroup.wiles_le_gradedVal_rescaledPPowSeries_sub`,
  `MvFormalGroup.wiles_le_addValuation_coeff_logSeries_sub_rescaledPPowSeries`,
  `MvFormalGroup.wiles_le_gradedVal_logSeries_sub_rescaledPPowSeries`,
  `MvFormalGroup.wiles_le_addValuation_coeff_logSeries`):
  coefficientwise metric convergence in `ℚ_[p]`, `val([p^k]_F) ≥ k + 1`, `val(L_m - L_n) ≥ n + 1`,
  `val(L_F - L_n) ≥ n + 1`, and `v_p(coeff_d(L_F)) ≥ 1 - |d|`.
-/

public section

open Filter Topology MvPowerSeries

namespace MvFormalGroup

/-! ### Rescaled multiplication-by-`p^k` series and formal exponential splitting -/

section RescaledPPow

variable {σ R K : Type*}

/-- The rescaled multiplication-by-`p^k` series `L_k(X) = p^{-k} [p^k]_F(X)` of a formal group
law `F` over a commutative `ℚ`-algebra `K`. -/
noncomputable def rescaledPPowSeries [CommRing K] [Algebra ℚ K] [DecidableEq σ]
    (F : MvFormalGroup σ K) (p k : ℕ) : σ → MvPowerSeries σ K :=
  fun i ↦ C (algebraMap ℚ K ((p : ℚ)⁻¹ ^ k)) * F.nsmulSeries (p ^ k) i

/-- Definitional formula for `MvFormalGroup.rescaledPPowSeries`. -/
theorem rescaledPPowSeries_def [CommRing K] [Algebra ℚ K] [DecidableEq σ]
    (F : MvFormalGroup σ K) (p k : ℕ) :
    F.rescaledPPowSeries p k =
      fun i ↦ C (algebraMap ℚ K ((p : ℚ)⁻¹ ^ k)) * F.nsmulSeries (p ^ k) i := by rfl

@[simp, grind =] theorem rescaledPPowSeries_apply [CommRing K] [Algebra ℚ K] [DecidableEq σ]
    (F : MvFormalGroup σ K) (p k : ℕ) (i : σ) :
    F.rescaledPPowSeries p k i =
      C (algebraMap ℚ K ((p : ℚ)⁻¹ ^ k)) * F.nsmulSeries (p ^ k) i := by rfl

/-- Every component of `F.rescaledPPowSeries p k` has zero constant coefficient. -/
theorem constantCoeff_rescaledPPowSeries [CommRing K] [Algebra ℚ K]
    [Finite σ] [DecidableEq σ] (F : MvFormalGroup σ K) (p k : ℕ) (i : σ) :
    constantCoeff (F.rescaledPPowSeries p k i) = 0 := by
  simp [rescaledPPowSeries_apply, F.constantCoeff_nsmulSeries (p ^ k) i]

@[simp] theorem rescaledPPowSeries_zero [CommRing K] [Algebra ℚ K]
    [Finite σ] [DecidableEq σ] (F : MvFormalGroup σ K) (p : ℕ) :
    F.rescaledPPowSeries p 0 = X := by
  funext i
  simp [rescaledPPowSeries_apply]

@[simp] theorem originJacobian_rescaledPPowSeries [CommRing K] [Algebra ℚ K]
    [Finite σ] [DecidableEq σ] (F : MvFormalGroup σ K) {p : ℕ} (hp : p ≠ 0) (k : ℕ) :
    originJacobian (F.rescaledPPowSeries p k) = 1 := by
  ext i j
  rw [originJacobian_eq_coeff_single, rescaledPPowSeries_apply, coeff_C_mul,
    ← originJacobian_eq_coeff_single, F.originJacobian_nsmulSeries, Matrix.smul_apply,
    smul_eq_mul, Nat.cast_pow, Matrix.one_apply]
  split_ifs with hij
  · rw [mul_one, ← map_natCast (algebraMap ℚ K), ← map_pow, ← map_mul, ← mul_pow,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp), one_pow, map_one]
  · rw [mul_zero, mul_zero]

/-- On `additive σ R`, multiplication by `n : ℕ` is scalar multiplication by `n`:
`(additive σ R).nsmulSeries n i = C (n : R) * X i`. -/
@[simp] theorem additive_nsmulSeries [CommRing R] [Finite σ] [DecidableEq σ] (n : ℕ) (i : σ) :
    (additive σ R).nsmulSeries n i = C (n : R) * X i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nsmulSeries_succ, additive_evalPair (fun _ ↦ constantCoeff_X _)
      ((additive σ R).constantCoeff_nsmulSeries n), Pi.add_apply, ih, Nat.cast_succ, map_add,
      map_one, add_mul, one_mul, add_comm]

/-- Over a commutative `ℚ`-algebra `K`, `[n]_F = E_F(n * L_F)` for every commutative formal group
law `F` and every `n : ℕ`. -/
theorem nsmulSeries_eq_substComp_expSeries_logSeries [CommRing K] [Algebra ℚ K]
    [Fintype σ] [DecidableEq σ] (F : MvFormalGroup σ K) [F.IsComm] (n : ℕ) :
    F.nsmulSeries n = substComp F.expSeries (fun i ↦ C (n : K) * F.logSeries i) := by
  have hlog : substComp F.logSeries (F.nsmulSeries n) = fun i ↦ C (n : K) * F.logSeries i := by
    have hhom := F.logIso.toHom.substComp_nsmulSeries n
    rw [logIso_toHom_toSeries] at hhom
    rw [hhom]
    funext i
    rw [substComp_apply, additive_nsmulSeries,
      subst_mul (hasSubst_of_constantCoeff_zero F.constantCoeff_logSeries),
      subst_C, subst_X (hasSubst_of_constantCoeff_zero F.constantCoeff_logSeries)]
  rw [← hlog, ← substComp_assoc F.expSeries F.constantCoeff_logSeries
    (F.constantCoeff_nsmulSeries n), substComp_expSeries_logSeries,
    X_substComp (F.constantCoeff_nsmulSeries n)]

end RescaledPPow

/-! ### General mixed-characteristic convergence -/

section MixedCharConvergence

private lemma algebraMap_inv_pow_mul_natCast_pow {K : Type*} [CommRing K] [Algebra ℚ K]
    {p : ℕ} (hp : p ≠ 0) (k m : ℕ) (hm : 1 ≤ m) :
    algebraMap ℚ K ((p : ℚ)⁻¹ ^ k) * (p : K) ^ (k * m) = (p : K) ^ (k * (m - 1)) := by
  have hpow : k * m = k + k * (m - 1) := by
    calc k * m = k * (1 + (m - 1)) := by congr 1; omega
      _ = k + k * (m - 1) := by ring
  rw [hpow, pow_add, ← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_pow, ← map_mul,
    ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp), one_pow, map_one, one_mul]

private lemma prod_C_mul_pow' {σ α K : Type*} [CommRing K] (c : K) (g : α → MvPowerSeries σ K)
    (e : α →₀ ℕ) :
    (e.prod fun j k ↦ (C c * g j) ^ k) =
      C (c ^ e.degree) * e.prod (fun j k ↦ g j ^ k) := by
  classical
  induction e using Finsupp.induction with
  | zero => simp
  | single_add a b e ha hb ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp only [Finsupp.prod_single_index, pow_zero]
    rw [ih, mul_pow, ← map_pow, map_add, Finsupp.degree_single, pow_add, map_mul]
    ring

private lemma degree_ge_two_of_mem_support_truncTotal {σ R : Type*} [CommRing R] [Finite σ]
    {H : MvPowerSeries σ R} (hH0 : constantCoeff H = 0)
    (hH1 : ∀ j, coeff (Finsupp.single j 1) H = 0) (k : ℕ)
    {e : σ →₀ ℕ} (he : e ∈ (H.truncTotal k).support) :
    2 ≤ e.degree := by
  rw [MvPolynomial.mem_support_iff] at he
  by_contra hlt
  have hle1 : e.degree ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp h0
    subst he0
    apply he
    rw [coeff_truncTotal_eq_ite]
    split_ifs with hk
    · rw [coeff_zero_eq_constantCoeff_apply, hH0]
    · rfl
  · obtain ⟨j, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one e).mpr h1
    apply he
    rw [coeff_truncTotal_eq_ite]
    split_ifs with hk
    · exact hH1 j
    · rfl

private lemma coeff_subst_truncTotal_eq_sum {σ R : Type*} [CommRing R] [Finite σ]
    (H : MvPowerSeries σ R) {g : σ → MvPowerSeries σ R} (hg0 : ∀ j, constantCoeff (g j) = 0)
    (d : σ →₀ ℕ) :
    let P := H.truncTotal (d.degree + 1)
    coeff d (subst g H) =
      ∑ e ∈ P.support, P.coeff e * coeff d (e.prod fun j m ↦ g j ^ m) := by
  classical
  intro P
  have hsub := congrArg (fun q : MvPolynomial σ R ↦ q.coeff d)
    (truncTotal_subst_eq_truncTotal_truncTotal_subst (f := H) (k := d.degree + 1) hg0)
  rw [MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_self d.degree),
    MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_self d.degree)] at hsub
  have haeval : MvPolynomial.aeval g P =
      ∑ e ∈ P.support, C (P.coeff e) * e.prod (fun j m ↦ g j ^ m) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, ← MvPowerSeries.c_eq_algebraMap]
  rw [hsub, subst_coe, haeval, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [coeff_C_mul]

private lemma coeff_rescaledPPowSeries_sub_logSeries_eq_sum {σ K : Type*} [CommRing K]
    [Algebra ℚ K] [Fintype σ] [DecidableEq σ] (F : MvFormalGroup σ K) [F.IsComm]
    {p : ℕ} (hp : p ≠ 0) (i : σ) (d : σ →₀ ℕ) (k : ℕ) :
    let H := F.expSeries i - X i
    let P := H.truncTotal (d.degree + 1)
    (∀ e ∈ P.support, 2 ≤ e.degree) ∧
    coeff d (F.rescaledPPowSeries p k i - F.logSeries i) =
      ∑ e ∈ P.support, (p : K) ^ (k * (e.degree - 1)) *
        (P.coeff e * coeff d (e.prod fun j m ↦ F.logSeries j ^ m)) := by
  classical
  intro H P
  have hH0 : constantCoeff H = 0 := by simp [H]
  have hH1 : ∀ j, coeff (Finsupp.single j 1) H = 0 := fun j ↦ by
    simp only [H, map_sub, ← originJacobian_eq_coeff_single, originJacobian_expSeries,
      originJacobian_X, Matrix.one_apply, sub_self]
  refine ⟨fun e he ↦ degree_ge_two_of_mem_support_truncTotal hH0 hH1 _ he, ?_⟩
  let a : σ → MvPowerSeries σ K := fun j ↦ C ((p : K) ^ k) * F.logSeries j
  have ha0 : ∀ j, constantCoeff (a j) = 0 := fun j ↦ by simp [a]
  have ha_s : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hsplit : F.expSeries i = X i + H := by simp [H]
  have ha_eq : (fun j ↦ C (((p ^ k : ℕ) : K)) * F.logSeries j) = a := by
    funext j; simp only [a, Nat.cast_pow]
  have hnsmul : coeff d (F.nsmulSeries (p ^ k) i) = coeff d (a i) + coeff d (subst a H) := by
    rw [F.nsmulSeries_eq_substComp_expSeries_logSeries (p ^ k), substComp_apply, ha_eq, hsplit,
      subst_add ha_s, subst_X ha_s, map_add]
  have hlin : algebraMap ℚ K ((p : ℚ)⁻¹ ^ k) * coeff d (a i) = coeff d (F.logSeries i) := by
    rw [coeff_C_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_pow, ← map_mul,
      ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp : (p : ℚ) ≠ 0), one_pow, map_one,
      one_mul]
  rw [map_sub, rescaledPPowSeries_apply, coeff_C_mul, hnsmul, mul_add, hlin, add_sub_cancel_left,
    coeff_subst_truncTotal_eq_sum H ha0 d, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he2 : 2 ≤ e.degree := degree_ge_two_of_mem_support_truncTotal hH0 hH1 _ he
  have hprod : (e.prod fun j m ↦ a j ^ m) =
      C ((p : K) ^ (k * e.degree)) * e.prod fun j m ↦ F.logSeries j ^ m := by
    simp only [a, prod_C_mul_pow', ← pow_mul]
  rw [hprod, coeff_C_mul]
  calc algebraMap ℚ K ((p : ℚ)⁻¹ ^ k) *
        (P.coeff e * ((p : K) ^ (k * e.degree) * coeff d (e.prod fun j m ↦ F.logSeries j ^ m)))
      = (algebraMap ℚ K ((p : ℚ)⁻¹ ^ k) * (p : K) ^ (k * e.degree)) *
          (P.coeff e * coeff d (e.prod fun j m ↦ F.logSeries j ^ m)) := by ring
    _ = (p : K) ^ (k * (e.degree - 1)) *
          (P.coeff e * coeff d (e.prod fun j m ↦ F.logSeries j ^ m)) := by
        rw [algebraMap_inv_pow_mul_natCast_pow hp k e.degree (by omega)]

/-- **Mixed-characteristic `p`-adic convergence rate**: for any commutative formal group law `F`
over a commutative ring `R`, any homomorphism `ι : R →+* K` into a commutative `ℚ`-algebra `K`
whose denominators are cleared by powers of a prime `p`, and any `(i, d)`, there exists `N : ℕ`
such that `coeff d ((F.map ι).rescaledPPowSeries p k i - (F.map ι).logSeries i) ∈ p ^ m * ι(R)`
whenever `k ≥ m + N`. -/
theorem coeff_rescaledPPowSeries_sub_logSeries_mem {σ R K : Type*} [CommRing R] [CommRing K]
    [Algebra ℚ K] [Fintype σ] [DecidableEq σ] (F : MvFormalGroup σ R) [F.IsComm]
    (ι : R →+* K) {p : ℕ} (hp : p.Prime)
    (hdiv : ∀ x : K, ∃ n : ℕ, (p : K) ^ n * x ∈ Set.range ι)
    (i : σ) (d : σ →₀ ℕ) :
    ∃ N : ℕ, ∀ m k : ℕ, m + N ≤ k →
      ∃ r : R, coeff d ((F.map ι).rescaledPPowSeries p k i - (F.map ι).logSeries i) =
        (p : K) ^ m * ι r := by
  classical
  let FK := F.map ι
  let P := (FK.expSeries i - X i).truncTotal (d.degree + 1)
  have hterm_N : ∀ e ∈ P.support, ∃ Ne : ℕ, ∃ re : R,
      (p : K) ^ Ne * (P.coeff e * coeff d (e.prod fun j t ↦ FK.logSeries j ^ t)) = ι re := by
    intro e _
    obtain ⟨Ne, re, hre⟩ := hdiv (P.coeff e * coeff d (e.prod fun j t ↦ FK.logSeries j ^ t))
    exact ⟨Ne, re, hre.symm⟩
  choose NeFun reFun hreFun using fun e : {e // e ∈ P.support} ↦ hterm_N e.1 e.2
  let N := P.support.attach.sup NeFun
  refine ⟨N, fun m k hk ↦ ?_⟩
  obtain ⟨hP2, hsum⟩ := coeff_rescaledPPowSeries_sub_logSeries_eq_sum FK hp.ne_zero i d k
  rw [hsum]
  have hsumm : ∀ e : {e // e ∈ P.support}, ∃ r : R,
      (p : K) ^ (k * (e.1.degree - 1)) *
        (P.coeff e.1 * coeff d (e.1.prod fun j t ↦ FK.logSeries j ^ t)) =
      (p : K) ^ m * ι r := fun e ↦ by
    have hdeg1 : 1 ≤ e.1.degree - 1 := Nat.le_sub_of_add_le (hP2 e.1 e.2)
    have hk_le : m + NeFun e ≤ k * (e.1.degree - 1) := by
      have hNe : NeFun e ≤ N := Finset.le_sup (Finset.mem_attach _ e)
      calc m + NeFun e ≤ m + N := Nat.add_le_add_left hNe m
        _ ≤ k := hk
        _ = k * 1 := (mul_one k).symm
        _ ≤ k * (e.1.degree - 1) := Nat.mul_le_mul_left k hdeg1
    let t := k * (e.1.degree - 1) - (m + NeFun e)
    have hexp : k * (e.1.degree - 1) = m + (t + NeFun e) := by omega
    refine ⟨(p : R) ^ t * reFun e, ?_⟩
    calc (p : K) ^ (k * (e.1.degree - 1)) *
          (P.coeff e.1 * coeff d (e.1.prod fun j t ↦ FK.logSeries j ^ t))
        = (p : K) ^ m * ((p : K) ^ t *
            ((p : K) ^ NeFun e *
              (P.coeff e.1 * coeff d (e.1.prod fun j t ↦ FK.logSeries j ^ t)))) := by
          rw [hexp, pow_add, pow_add]; ring
      _ = (p : K) ^ m * ι ((p : R) ^ t * reFun e) := by
          rw [hreFun e, map_mul, map_pow, map_natCast]
  choose rSub hrSub using hsumm
  refine ⟨∑ e ∈ P.support.attach, rSub e, ?_⟩
  rw [← Finset.sum_attach P.support, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ hrSub e

/-- **Uniqueness of the `p`-adic coefficient limit**: if `R` is `p`-adically separated and
`ι : R →+* K` is an injective homomorphism clearing denominators by powers of `p`, any element
`y : K` to which `coeff d ((F.map ι).rescaledPPowSeries p k i)` converges `p`-adically must equal
`coeff d ((F.map ι).logSeries i)`. -/
theorem eq_coeff_logSeries_of_p_adic_limit {σ R K : Type*} [CommRing R] [CommRing K]
    [Algebra ℚ K] [Fintype σ] [DecidableEq σ] (F : MvFormalGroup σ R) [F.IsComm]
    (ι : R →+* K) {p : ℕ} (hp : p.Prime)
    (hι : Function.Injective ι)
    (hdiv : ∀ x : K, ∃ n : ℕ, (p : K) ^ n * x ∈ Set.range ι)
    (hsep : ∀ r : R, (∀ m : ℕ, ∃ q : R, r = p ^ m * q) → r = 0)
    (i : σ) (d : σ →₀ ℕ) (y : K)
    (hy : ∀ m : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ r : R, coeff d ((F.map ι).rescaledPPowSeries p k i) - y = (p : K) ^ m * ι r) :
    y = coeff d ((F.map ι).logSeries i) := by
  let FK := F.map ι
  obtain ⟨N, hN⟩ := F.coeff_rescaledPPowSeries_sub_logSeries_mem ι hp hdiv i d
  have hall : ∀ m : ℕ, ∃ r : R, coeff d (FK.logSeries i) - y = (p : K) ^ m * ι r := fun m ↦ by
    obtain ⟨k₀, hk₀⟩ := hy m
    let k := max k₀ (m + N)
    obtain ⟨r₁, hr₁⟩ := hN m k (le_max_right _ _)
    obtain ⟨r₂, hr₂⟩ := hk₀ k (le_max_left _ _)
    refine ⟨r₂ - r₁, ?_⟩
    have hdiff : coeff d (FK.logSeries i) - y =
        (coeff d (FK.rescaledPPowSeries p k i) - y) -
          coeff d (FK.rescaledPPowSeries p k i - FK.logSeries i) := by
      rw [map_sub]; ring
    rw [hdiff, hr₁, hr₂, map_sub, mul_sub]
  obtain ⟨r₀, hr₀⟩ := hall 0
  rw [pow_zero, one_mul] at hr₀
  have hr₀_zero : r₀ = 0 := hsep r₀ fun m ↦ by
    obtain ⟨rm, hrm⟩ := hall m
    refine ⟨rm, hι ?_⟩
    rw [← hr₀, hrm, map_mul, map_pow, map_natCast]
  have hzero : coeff d (FK.logSeries i) - y = 0 := by
    rw [hr₀, hr₀_zero, map_zero]
  exact (sub_eq_zero.mp hzero).symm

end MixedCharConvergence

/-! ### $p$-Adic convergence over `ℤ_[p] → ℚ_[p]` -/

section PadicConvergence

variable {σ : Type*}

private lemma padic_pow_mul_mem_range_coe {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    ∃ n : ℕ, (p : ℚ_[p]) ^ n * x ∈ Set.range (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) := by
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt (p := p) (ε := (‖x‖ + 1)⁻¹) (by positivity)
  refine ⟨n, ?_⟩
  have hnorm : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow]
    by_cases hx : x = 0
    · simp [hx]
    · have hlt : (p : ℝ) ^ (-n : ℤ) < ‖x‖⁻¹ := lt_of_lt_of_le hn (by
        rw [inv_le_inv₀ (by positivity) (norm_pos_iff.mpr hx)]; linarith)
      have hmul_lt : (p : ℝ) ^ (-n : ℤ) * ‖x‖ < 1 := calc
        (p : ℝ) ^ (-n : ℤ) * ‖x‖ < ‖x‖⁻¹ * ‖x‖ := mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hx)
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
      exact hmul_lt.le
  have hmem : (p : ℚ_[p]) ^ n * x ∈ PadicInt.subring p :=
    (PadicInt.mem_subring_iff (p := p)).mpr hnorm
  exact ⟨(⟨(p : ℚ_[p]) ^ n * x, hmem⟩ : ℤ_[p]), rfl⟩

/-- Coefficientwise metric convergence in `ℚ_[p]`: for any commutative formal group law `F`
over `ℤ_[p]`, the sequence `coeff d ((F.map PadicInt.Coe.ringHom).rescaledPPowSeries p k i)`
converges in `ℚ_[p]` to `coeff d ((F.map PadicInt.Coe.ringHom).logSeries i)`. -/
theorem tendsto_coeff_rescaledPPowSeries [Fintype σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) [F.IsComm]
    (i : σ) (d : σ →₀ ℕ) :
    Tendsto (fun k ↦ coeff d ((F.map PadicInt.Coe.ringHom).rescaledPPowSeries p k i)) atTop
      (𝓝 (coeff d ((F.map PadicInt.Coe.ringHom).logSeries i))) := by
  obtain ⟨N, hN⟩ := F.coeff_rescaledPPowSeries_sub_logSeries_mem PadicInt.Coe.ringHom
    Fact.out (padic_pow_mul_mem_range_coe (p := p)) i d
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt (p := p) hε
  refine ⟨m + N, fun k hk ↦ ?_⟩
  obtain ⟨r, hr⟩ := hN m k hk
  rw [dist_eq_norm, ← map_sub, hr, norm_mul, Padic.norm_p_pow, PadicInt.Coe.ringHom_apply,
    PadicInt.norm_coe]
  calc (p : ℝ) ^ (-m : ℤ) * ‖r‖ ≤ (p : ℝ) ^ (-m : ℤ) * 1 :=
        mul_le_mul_of_nonneg_left r.norm_le_one (zpow_nonneg (Nat.cast_nonneg p) _)
    _ = (p : ℝ) ^ (-m : ℤ) := mul_one _
    _ < ε := hm

/-- Uniqueness of the `ℚ_[p]` coefficientwise limit of `rescaledPPowSeries`. -/
theorem eq_coeff_logSeries_of_padic_limit [Fintype σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) [F.IsComm]
    (i : σ) (d : σ →₀ ℕ) (y : ℚ_[p])
    (hy : Tendsto (fun k ↦ coeff d ((F.map PadicInt.Coe.ringHom).rescaledPPowSeries p k i))
      atTop (𝓝 y)) :
    y = coeff d ((F.map PadicInt.Coe.ringHom).logSeries i) :=
  tendsto_nhds_unique hy (F.tendsto_coeff_rescaledPPowSeries i d)

end PadicConvergence

/-! ### Wiles's graded valuation Cauchy estimate over `ℤ_[p]` -/

section WilesEstimate

variable {σ : Type*}

/-- The **graded `p`-adic valuation** of a formal power series `f : MvPowerSeries σ ℚ_[p]`,
defined as `⨅ d : σ →₀ ℕ, Padic.addValuation (coeff d f) + d.degree` in `WithTop ℤ`.

Note that `WithTop ℤ` is only conditionally complete (lacking `⊥`), so this infimum is meaningful
when the monomial graded valuations `Padic.addValuation (coeff d f) + d.degree` are bounded below
(see `le_gradedVal_of_forall_le` and `gradedVal_le_of_bddBelow`); otherwise `ciInf` returns a
default junk value. -/
noncomputable def gradedVal {p : ℕ} [Fact p.Prime] (f : MvPowerSeries σ ℚ_[p]) : WithTop ℤ :=
  ⨅ d : σ →₀ ℕ, Padic.addValuation (coeff d f) + ((d.degree : ℤ) : WithTop ℤ)

/-- Definitional formula for `MvFormalGroup.gradedVal`. -/
theorem gradedVal_def {p : ℕ} [Fact p.Prime] (f : MvPowerSeries σ ℚ_[p]) :
    gradedVal f =
      ⨅ d : σ →₀ ℕ, Padic.addValuation (coeff d f) + ((d.degree : ℤ) : WithTop ℤ) := by rfl

/-- If every monomial of `f` has `Padic.addValuation (coeff d f) + d.degree ≥ v`, then
`v ≤ gradedVal f`. -/
theorem le_gradedVal_of_forall_le {p : ℕ} [Fact p.Prime] {f : MvPowerSeries σ ℚ_[p]}
    {v : WithTop ℤ}
    (h : ∀ d : σ →₀ ℕ, v ≤ Padic.addValuation (coeff d f) + ((d.degree : ℤ) : WithTop ℤ)) :
    v ≤ gradedVal f :=
  le_ciInf h

/-- If the graded valuations of monomials of `f` are bounded below, then `gradedVal f` bounds
every monomial from below. -/
theorem gradedVal_le_of_bddBelow {p : ℕ} [Fact p.Prime] {f : MvPowerSeries σ ℚ_[p]}
    (hbdd : BddBelow (Set.range fun d : σ →₀ ℕ ↦
      Padic.addValuation (coeff d f) + ((d.degree : ℤ) : WithTop ℤ)))
    (d : σ →₀ ℕ) :
    gradedVal f ≤ Padic.addValuation (coeff d f) + ((d.degree : ℤ) : WithTop ℤ) :=
  ciInf_le hbdd d

private lemma coe_le_addValuation_iff_norm_le {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (z : ℤ) :
    ((z : ℤ) : WithTop ℤ) ≤ Padic.addValuation x ↔ ‖x‖ ≤ (p : ℝ) ^ (-z) := by
  by_cases hx : x = 0
  · subst hx
    simp [zpow_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ)), (Padic.addValuation).map_zero]
  · rw [Padic.addValuation.apply hx, WithTop.coe_le_coe, Padic.norm_eq_zpow_neg_valuation hx,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt), neg_le_neg_iff]

private lemma addValuation_coe_padicInt {p : ℕ} [Fact p.Prime] (r : ℤ_[p]) :
    (0 : WithTop ℤ) ≤ Padic.addValuation (r : ℚ_[p]) :=
  (coe_le_addValuation_iff_norm_le (r : ℚ_[p]) 0).mpr (by
    rw [neg_zero, zpow_zero, PadicInt.norm_coe]
    exact r.norm_le_one)

private lemma addValuation_p_eq_one {p : ℕ} [Fact p.Prime] :
    Padic.addValuation (p : ℚ_[p]) = (1 : WithTop ℤ) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [Padic.addValuation.apply hp0, Padic.valuation_p, WithTop.coe_one]

private lemma addValuation_p_inv_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Padic.addValuation ((p : ℚ_[p])⁻¹ ^ k) = ((-k : ℤ) : WithTop ℤ) := by
  have hp0 : (p : ℚ_[p]) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [inv_pow, Padic.addValuation.apply (inv_ne_zero hp0), Padic.valuation_inv,
    Padic.valuation_pow, Padic.valuation_p, mul_one]

private lemma graded_mono_add {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} {n : ℕ} {v : WithTop ℤ}
    (hx : v ≤ Padic.addValuation x + ((n : ℤ) : WithTop ℤ))
    (hy : v ≤ Padic.addValuation y + ((n : ℤ) : WithTop ℤ)) :
    v ≤ Padic.addValuation (x + y) + ((n : ℤ) : WithTop ℤ) := by
  have hmin : min (Padic.addValuation x) (Padic.addValuation y) ≤ Padic.addValuation (x + y) :=
    Padic.AddValuation.map_add x y
  rcases le_total (Padic.addValuation x) (Padic.addValuation y) with hxy | hyx
  · rw [min_eq_left hxy] at hmin
    exact hx.trans (add_le_add_left hmin _)
  · rw [min_eq_right hyx] at hmin
    exact hy.trans (add_le_add_left hmin _)

private lemma graded_mono_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ_[p]) (n : ℕ) (v : WithTop ℤ)
    (hf : ∀ i ∈ s, v ≤ Padic.addValuation (f i) + ((n : ℤ) : WithTop ℤ)) :
    v ≤ Padic.addValuation (∑ i ∈ s, f i) + ((n : ℤ) : WithTop ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => simp [(Padic.addValuation).map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact graded_mono_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma graded_mul_le {p : ℕ} [Fact p.Prime]
    {f g : MvPowerSeries σ ℚ_[p]} {a b : ℤ}
    (hf : ∀ d : σ →₀ ℕ, ((a : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d f) + ((d.degree : ℤ) : WithTop ℤ))
    (hg : ∀ d : σ →₀ ℕ, ((b : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d g) + ((d.degree : ℤ) : WithTop ℤ))
    (d : σ →₀ ℕ) :
    ((a + b : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d (f * g)) + ((d.degree : ℤ) : WithTop ℤ) := by
  classical
  rw [coeff_mul]
  refine graded_mono_sum _ _ d.degree _ fun uv huv ↦ ?_
  rcases Finset.mem_antidiagonal.mp huv with hadd
  have hdeg : (d.degree : ℤ) = (uv.1.degree : ℤ) + (uv.2.degree : ℤ) := by
    rw [← hadd, map_add, Nat.cast_add]
  rw [(Padic.addValuation).map_mul, hdeg, WithTop.coe_add, WithTop.coe_add]
  have hsum := add_le_add (hf uv.1) (hg uv.2)
  have heq : (Padic.addValuation (coeff uv.1 f) + ((uv.1.degree : ℤ) : WithTop ℤ)) +
      (Padic.addValuation (coeff uv.2 g) + ((uv.2.degree : ℤ) : WithTop ℤ)) =
      Padic.addValuation (coeff uv.1 f) + Padic.addValuation (coeff uv.2 g) +
        (((uv.1.degree : ℤ) : WithTop ℤ) + ((uv.2.degree : ℤ) : WithTop ℤ)) := by
    simp only [add_assoc, add_left_comm]
  rwa [← heq]

private lemma graded_prod_pow {p : ℕ} [Fact p.Prime]
    {g : σ → MvPowerSeries σ ℚ_[p]} {M : ℤ}
    (hg : ∀ j d, ((M : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d (g j)) + ((d.degree : ℤ) : WithTop ℤ))
    (e : σ →₀ ℕ) (d : σ →₀ ℕ) :
    (((e.degree : ℤ) * M : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d (e.prod fun j m ↦ g j ^ m)) + ((d.degree : ℤ) : WithTop ℤ) := by
  classical
  induction e using Finsupp.induction generalizing d with
  | zero =>
    simp only [map_zero, Nat.cast_zero, zero_mul, Finsupp.prod_zero_index, coeff_one]
    split_ifs with hd
    · subst hd; simp [(Padic.addValuation).map_one]
    · simp [(Padic.addValuation).map_zero]
  | single_add a b e ha hb ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp only [Finsupp.prod_single_index, pow_zero]
    rw [map_add, Finsupp.degree_single, Nat.cast_add, add_mul]
    have hpow : ∀ (k : ℕ) (d' : σ →₀ ℕ), (((k : ℤ) * M : ℤ) : WithTop ℤ) ≤
        Padic.addValuation (coeff d' (g a ^ k)) + ((d'.degree : ℤ) : WithTop ℤ) := by
      intro k
      induction k with
      | zero =>
        intro d'
        simp only [Nat.cast_zero, zero_mul, pow_zero, coeff_one]
        split_ifs with hd'
        · subst hd'; simp [(Padic.addValuation).map_one]
        · simp [(Padic.addValuation).map_zero]
      | succ k ihk =>
        intro d'
        rw [pow_succ', Nat.cast_succ, add_one_mul, add_comm ((k : ℤ) * M) M]
        exact graded_mul_le (hg a) ihk d'
    exact graded_mul_le (hpow b) ih d

private lemma graded_subst_of_order_two {p : ℕ} [Fact p.Prime] [Finite σ]
    (H : MvPowerSeries σ ℤ_[p]) (hH0 : constantCoeff H = 0)
    (hH1 : ∀ j, coeff (Finsupp.single j 1) H = 0)
    {g : σ → MvPowerSeries σ ℚ_[p]} (hg₀ : ∀ j, constantCoeff (g j) = 0)
    {M : ℤ} (hM : 1 ≤ M)
    (hg : ∀ j d, ((M : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d (g j)) + ((d.degree : ℤ) : WithTop ℤ))
    (d : σ →₀ ℕ) :
    (((2 * M : ℤ) : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d (subst g (MvPowerSeries.map PadicInt.Coe.ringHom H))) +
        ((d.degree : ℤ) : WithTop ℤ) := by
  classical
  let HQ := MvPowerSeries.map PadicInt.Coe.ringHom H
  let P := HQ.truncTotal (d.degree + 1)
  have hHQ0 : constantCoeff HQ = 0 := by simp [HQ, hH0]
  have hHQ1 : ∀ j, coeff (Finsupp.single j 1) HQ = 0 := fun j ↦ by simp [HQ, hH1 j]
  rw [coeff_subst_truncTotal_eq_sum HQ hg₀ d]
  refine graded_mono_sum _ _ d.degree _ fun e he ↦ ?_
  have he2 : 2 ≤ e.degree := degree_ge_two_of_mem_support_truncTotal hHQ0 hHQ1 _ he
  rw [(Padic.addValuation).map_mul]
  have hPmem : ∃ r : ℤ_[p], P.coeff e = (r : ℚ_[p]) := by
    by_cases hlt : e.degree < d.degree + 1
    · exact ⟨coeff e H, by simp [P, HQ, MvPowerSeries.coeff_truncTotal HQ hlt]⟩
    · exact ⟨0, by
        dsimp [P]
        rw [MvPowerSeries.coeff_truncTotal_eq_zero HQ (by omega)]⟩
  obtain ⟨r, hr⟩ := hPmem
  have hr0 : (0 : WithTop ℤ) ≤ Padic.addValuation (P.coeff e) := by
    rw [hr]; exact addValuation_coe_padicInt r
  have hprod_le := graded_prod_pow hg e d
  have h2M : ((2 * M : ℤ) : WithTop ℤ) ≤ (((e.degree : ℤ) * M : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_le_coe]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he2) (by omega)
  have hadd : (((e.degree : ℤ) * M : ℤ) : WithTop ℤ) ≤
      (Padic.addValuation (P.coeff e) + Padic.addValuation (coeff d (e.prod fun j m ↦ g j ^ m))) +
        ((d.degree : ℤ) : WithTop ℤ) := by
    calc (((e.degree : ℤ) * M : ℤ) : WithTop ℤ)
        ≤ Padic.addValuation (coeff d (e.prod fun j m ↦ g j ^ m)) +
            ((d.degree : ℤ) : WithTop ℤ) := hprod_le
      _ = 0 + (Padic.addValuation (coeff d (e.prod fun j m ↦ g j ^ m)) +
            ((d.degree : ℤ) : WithTop ℤ)) := (zero_add _).symm
      _ ≤ Padic.addValuation (P.coeff e) +
            (Padic.addValuation (coeff d (e.prod fun j m ↦ g j ^ m)) +
              ((d.degree : ℤ) : WithTop ℤ)) := add_le_add hr0 le_rfl
      _ = (Padic.addValuation (P.coeff e) +
            Padic.addValuation (coeff d (e.prod fun j m ↦ g j ^ m))) +
            ((d.degree : ℤ) : WithTop ℤ) := (add_assoc _ _ _).symm
  exact h2M.trans hadd

private noncomputable def pSeriesRem [DecidableEq σ] {p : ℕ} [Fact p.Prime]
    (F : MvFormalGroup σ ℤ_[p]) (i : σ) : MvPowerSeries σ ℤ_[p] :=
  F.nsmulSeries p i - C (p : ℤ_[p]) * X i

private lemma coeff_pSeriesRem_zero [Finite σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) (i : σ) :
    constantCoeff (pSeriesRem F i) = 0 := by
  simp [pSeriesRem, F.constantCoeff_nsmulSeries p i]

private lemma coeff_pSeriesRem_single [Finite σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) (i j : σ) :
    coeff (Finsupp.single j 1) (pSeriesRem F i) = 0 := by
  simp only [pSeriesRem, map_sub, coeff_C_mul, coeff_X, ← originJacobian_eq_coeff_single,
    originJacobian_nsmulSeries, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h ↦
      hij ((Finsupp.single_left_inj Nat.one_ne_zero).mp h).symm
    simp [hij, hne]

private lemma nsmulSeries_p_pow_succ [Finite σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) (k : ℕ) (i : σ) :
    (F.map PadicInt.Coe.ringHom).nsmulSeries (p ^ (k + 1)) i =
      C (p : ℚ_[p]) * (F.map PadicInt.Coe.ringHom).nsmulSeries (p ^ k) i +
        subst ((F.map PadicInt.Coe.ringHom).nsmulSeries (p ^ k))
          (MvPowerSeries.map PadicInt.Coe.ringHom (pSeriesRem F i)) := by
  let FK := F.map PadicInt.Coe.ringHom
  have hdecomp : FK.nsmulSeries p i =
      C (p : ℚ_[p]) * X i + MvPowerSeries.map PadicInt.Coe.ringHom (pSeriesRem F i) := by
    rw [← map_nsmulSeries, pSeriesRem, map_sub, map_mul, map_C,
      map_natCast (PadicInt.Coe.ringHom), map_X, add_sub_cancel]
  have hmul : FK.nsmulSeries (p ^ (k + 1)) i =
      subst (FK.nsmulSeries (p ^ k)) (FK.nsmulSeries p i) := by
    rw [pow_succ', ← FK.nsmulSeries_mul p (p ^ k), substComp_apply]
  have hs : HasSubst (FK.nsmulSeries (p ^ k)) :=
    hasSubst_of_constantCoeff_zero (FK.constantCoeff_nsmulSeries (p ^ k))
  rw [hmul, hdecomp, subst_add hs, subst_mul hs, subst_C, subst_X hs]

/-- **Wiles's graded estimate for `[p^k]_F`**: for every formal group law `F` over `ℤ_[p]`,
`k : ℕ`, `i : σ`, and `d : σ →₀ ℕ`,
`k + 1 ≤ Padic.addValuation (coeff d ([p^k]_{F ⊗ ℚ_[p]} i)) + d.degree`. -/
theorem wiles_le_addValuation_coeff_nsmulSeries_p_pow [Finite σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p])
    (k : ℕ) (i : σ) (d : σ →₀ ℕ) :
    ((k + 1 : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d ((F.map PadicInt.Coe.ringHom).nsmulSeries (p ^ k) i)) +
        ((d.degree : ℤ) : WithTop ℤ) := by
  let FK := F.map PadicInt.Coe.ringHom
  induction k generalizing i d with
  | zero =>
    rw [pow_zero, FK.nsmulSeries_one, coeff_X]
    split_ifs with hd
    · subst hd; simp [(Padic.addValuation).map_one]
    · simp [(Padic.addValuation).map_zero]
  | succ k ih =>
    rw [nsmulSeries_p_pow_succ, map_add, coeff_C_mul]
    refine graded_mono_add ?_ ?_
    · rw [(Padic.addValuation).map_mul, addValuation_p_eq_one, add_assoc]
      have h1 : (((k + 1 : ℕ) + 1 : ℤ) : WithTop ℤ) =
          (1 : WithTop ℤ) + ((k + 1 : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_inj]
        omega
      rw [h1]
      exact add_le_add le_rfl (ih i d)
    · have h2k : (((k + 1 : ℕ) + 1 : ℤ) : WithTop ℤ) ≤
          ((2 * (k + 1 : ℤ) : ℤ) : WithTop ℤ) := by
        rw [WithTop.coe_le_coe]; omega
      exact h2k.trans (graded_subst_of_order_two (pSeriesRem F i)
        (coeff_pSeriesRem_zero F i) (coeff_pSeriesRem_single F i)
        (FK.constantCoeff_nsmulSeries (p ^ k)) (by omega) (fun j d' ↦ ih j d') d)

/-- **Wiles's graded valuation bound for `[p^k]_F`**: `k + 1 ≤ gradedVal ([p^k]_{F ⊗ ℚ_[p]} i)`. -/
theorem wiles_le_gradedVal_nsmulSeries_p_pow [Finite σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) (k : ℕ) (i : σ) :
    ((k + 1 : ℤ) : WithTop ℤ) ≤
      gradedVal ((F.map PadicInt.Coe.ringHom).nsmulSeries (p ^ k) i) :=
  le_gradedVal_of_forall_le (F.wiles_le_addValuation_coeff_nsmulSeries_p_pow k i)

private lemma rescaledPPowSeries_coe_eq {σ : Type*} [Finite σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) (k : ℕ) (i : σ) :
    (F.map PadicInt.Coe.ringHom).rescaledPPowSeries p k i =
      C ((p : ℚ_[p])⁻¹ ^ k) * (F.map PadicInt.Coe.ringHom).nsmulSeries (p ^ k) i := by
  rw [rescaledPPowSeries_apply]
  congr 2
  rw [map_pow, map_inv₀, map_natCast]

private lemma wiles_step_rescaled {σ : Type*} [Finite σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) (k : ℕ) (i : σ) (d : σ →₀ ℕ) :
    ((k + 1 : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d ((F.map PadicInt.Coe.ringHom).rescaledPPowSeries p (k + 1) i -
        (F.map PadicInt.Coe.ringHom).rescaledPPowSeries p k i)) +
        ((d.degree : ℤ) : WithTop ℤ) := by
  let FK := F.map PadicInt.Coe.ringHom
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdiff : FK.rescaledPPowSeries p (k + 1) i - FK.rescaledPPowSeries p k i =
      C ((p : ℚ_[p])⁻¹ ^ (k + 1)) *
        subst (FK.nsmulSeries (p ^ k))
          (MvPowerSeries.map PadicInt.Coe.ringHom (pSeriesRem F i)) := by
    rw [rescaledPPowSeries_coe_eq, rescaledPPowSeries_coe_eq, nsmulSeries_p_pow_succ, mul_add,
      ← mul_assoc, ← map_mul, pow_succ, inv_mul_cancel_right₀ hp0, add_sub_cancel_left]
  rw [hdiff, coeff_C_mul, (Padic.addValuation).map_mul, addValuation_p_inv_pow (k + 1), add_assoc]
  have hsub := graded_subst_of_order_two (pSeriesRem F i) (coeff_pSeriesRem_zero F i)
    (coeff_pSeriesRem_single F i) (FK.constantCoeff_nsmulSeries (p ^ k)) (by omega)
    (fun j d' ↦ F.wiles_le_addValuation_coeff_nsmulSeries_p_pow k j d') d
  have hle : ((k + 1 : ℤ) : WithTop ℤ) ≤
      (((-(k + 1 : ℕ) : ℤ) : WithTop ℤ) + ((2 * (k + 1 : ℤ) : ℤ) : WithTop ℤ)) := by
    rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
  exact hle.trans (add_le_add le_rfl hsub)

private lemma sum_Ico_sub_eq {α : Type*} [AddCommGroup α] (f : ℕ → α) {n m : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, (f (k + 1) - f k) = f m - f n := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih, add_comm, sub_add_sub_cancel]

/-- **Wiles's graded Cauchy estimate (coefficientwise)**: for `n ≤ m`,
`n + 1 ≤ Padic.addValuation (coeff d (L_m - L_n)) + d.degree`. -/
theorem wiles_le_addValuation_coeff_rescaledPPowSeries_sub [Finite σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p])
    {n m : ℕ} (hnm : n ≤ m) (i : σ) (d : σ →₀ ℕ) :
    ((n + 1 : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d ((F.map PadicInt.Coe.ringHom).rescaledPPowSeries p m i -
        (F.map PadicInt.Coe.ringHom).rescaledPPowSeries p n i)) +
        ((d.degree : ℤ) : WithTop ℤ) := by
  let FK := F.map PadicInt.Coe.ringHom
  have htel : FK.rescaledPPowSeries p m i - FK.rescaledPPowSeries p n i =
      ∑ k ∈ Finset.Ico n m,
        (FK.rescaledPPowSeries p (k + 1) i - FK.rescaledPPowSeries p k i) :=
    (sum_Ico_sub_eq (fun k ↦ FK.rescaledPPowSeries p k i) hnm).symm
  rw [htel, map_sum]
  refine graded_mono_sum _ _ d.degree _ fun k hk ↦ ?_
  have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
  have hle : ((n + 1 : ℤ) : WithTop ℤ) ≤ ((k + 1 : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_le_coe]; omega
  exact hle.trans (wiles_step_rescaled F k i d)

/-- **Wiles's graded Cauchy estimate**: for `n ≤ m`, `n + 1 ≤ gradedVal (L_m - L_n)`. -/
theorem wiles_le_gradedVal_rescaledPPowSeries_sub [Finite σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) {n m : ℕ} (hnm : n ≤ m) (i : σ) :
    ((n + 1 : ℤ) : WithTop ℤ) ≤
      gradedVal ((F.map PadicInt.Coe.ringHom).rescaledPPowSeries p m i -
        (F.map PadicInt.Coe.ringHom).rescaledPPowSeries p n i) :=
  le_gradedVal_of_forall_le (F.wiles_le_addValuation_coeff_rescaledPPowSeries_sub hnm i)

private lemma coe_sub_le_iff_le_add_coe (a b : ℤ) (x : WithTop ℤ) :
    ((a - b : ℤ) : WithTop ℤ) ≤ x ↔ ((a : ℤ) : WithTop ℤ) ≤ x + ((b : ℤ) : WithTop ℤ) := by
  cases x with
  | top => simp
  | coe y => simp only [← WithTop.coe_add, WithTop.coe_le_coe]; omega

/-- **Wiles's limit estimate (coefficientwise)**: for every commutative formal group law `F` over
`ℤ_[p]`, `n : ℕ`, `i : σ`, and `d : σ →₀ ℕ`,
`n + 1 ≤ Padic.addValuation (coeff d (L_F - L_n)) + d.degree`. -/
theorem wiles_le_addValuation_coeff_logSeries_sub_rescaledPPowSeries [Fintype σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) [F.IsComm]
    (n : ℕ) (i : σ) (d : σ →₀ ℕ) :
    ((n + 1 : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (coeff d ((F.map PadicInt.Coe.ringHom).logSeries i -
        (F.map PadicInt.Coe.ringHom).rescaledPPowSeries p n i)) +
        ((d.degree : ℤ) : WithTop ℤ) := by
  let FK := F.map PadicInt.Coe.ringHom
  let c₀ := coeff d (FK.rescaledPPowSeries p n i)
  let r : ℝ := (p : ℝ) ^ (-((n + 1 : ℤ) - (d.degree : ℤ)))
  have hmem_ball : ∀ᶠ m in atTop,
      coeff d (FK.rescaledPPowSeries p m i) ∈ Metric.closedBall c₀ r := by
    rw [eventually_atTop]
    refine ⟨n, fun m hm ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub, ← coe_le_addValuation_iff_norm_le]
    exact (coe_sub_le_iff_le_add_coe _ _ _).mpr
      (F.wiles_le_addValuation_coeff_rescaledPPowSeries_sub hm i d)
  have hlim_seq : Tendsto (fun m ↦ coeff d (FK.rescaledPPowSeries p m i)) atTop
      (𝓝 (coeff d (FK.logSeries i))) := F.tendsto_coeff_rescaledPPowSeries i d
  have hclosed := Metric.isClosed_closedBall (x := c₀) (ε := r)
  have hlim_ball : coeff d (FK.logSeries i) ∈ Metric.closedBall c₀ r :=
    hclosed.mem_of_tendsto hlim_seq hmem_ball
  rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub,
    ← coe_le_addValuation_iff_norm_le] at hlim_ball
  exact (coe_sub_le_iff_le_add_coe _ _ _).mp hlim_ball

/-- **Wiles's limit graded valuation bound**: `n + 1 ≤ gradedVal (L_F - L_n)`. -/
theorem wiles_le_gradedVal_logSeries_sub_rescaledPPowSeries [Fintype σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) [F.IsComm] (n : ℕ) (i : σ) :
    ((n + 1 : ℤ) : WithTop ℤ) ≤
      gradedVal ((F.map PadicInt.Coe.ringHom).logSeries i -
        (F.map PadicInt.Coe.ringHom).rescaledPPowSeries p n i) :=
  le_gradedVal_of_forall_le
    (F.wiles_le_addValuation_coeff_logSeries_sub_rescaledPPowSeries n i)

/-- **Wiles's coefficient valuation bound for the formal logarithm**: for every commutative formal
group law `F` over `ℤ_[p]`, `i : σ`, and `d : σ →₀ ℕ`,
`1 ≤ Padic.addValuation (coeff d ((F.map PadicInt.Coe.ringHom).logSeries i)) + d.degree`
(equivalently, `v_p(coeff_d(L_F)) ≥ 1 - |d|`). -/
theorem wiles_le_addValuation_coeff_logSeries [Fintype σ] [DecidableEq σ]
    {p : ℕ} [Fact p.Prime] (F : MvFormalGroup σ ℤ_[p]) [F.IsComm]
    (i : σ) (d : σ →₀ ℕ) :
    (1 : WithTop ℤ) ≤
      Padic.addValuation (coeff d ((F.map PadicInt.Coe.ringHom).logSeries i)) +
        ((d.degree : ℤ) : WithTop ℤ) := by
  let FK := F.map PadicInt.Coe.ringHom
  have hsplit : FK.logSeries i =
      (FK.logSeries i - FK.rescaledPPowSeries p 0 i) + FK.rescaledPPowSeries p 0 i := by ring
  have h0 : (1 : WithTop ℤ) ≤
      Padic.addValuation (coeff d (FK.rescaledPPowSeries p 0 i)) +
        ((d.degree : ℤ) : WithTop ℤ) := by
    rw [rescaledPPowSeries_zero, coeff_X]
    split_ifs with hd
    · subst hd; simp [(Padic.addValuation).map_one]
    · simp [(Padic.addValuation).map_zero]
  have hdiff := F.wiles_le_addValuation_coeff_logSeries_sub_rescaledPPowSeries 0 i d
  rw [Nat.cast_zero, zero_add] at hdiff
  rw [hsplit, map_add]
  exact graded_mono_add hdiff h0

end WilesEstimate

end MvFormalGroup

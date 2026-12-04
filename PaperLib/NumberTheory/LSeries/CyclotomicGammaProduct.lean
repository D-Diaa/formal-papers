module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Algebra.Polynomial.HomogeneousPartialFraction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Cyclotomic Infinite Product and Gamma Factorization

Properties, Gamma-product factorization, and partial fraction expansion of the canonical
infinite product
$$\Phi_m(z) = \prod_{n=1}^{\infty} \frac{n^m}{n^m - z^m}$$
associated to the $m$-th roots of unity $\omega_m = e^{2\pi i / m}$ for integers $m \ge 2$.

## Main declarations

- `Complex.phiProd`, `Complex.phiProd_def`, `Complex.phiProd_zero`: the infinite product
  $\Phi_m(z)$ and its evaluation $\Phi_m(0) = 1$.
- `Complex.phiResidue`, `Complex.phiResidue_def`, `Complex.norm_phiResidue_le_one`:
  limiting partial fraction residue $\lambda_n$ and its uniform bound $\|\lambda_n\| \le 1$.
- `Complex.hasProd_phiProd_eq_prod_Gamma`, `Complex.phiProd_eq_prod_Gamma`:
  infinite product factorization $\Phi_m(z) = \prod_{j=0}^{m-1} \Gamma(1 - \omega_m^j z)$.
- `Complex.hasSum_phiProd_sub_one`, `Complex.phiProd_eq_one_add_tsum`:
  partial fraction expansion
  $$\Phi_m(z) = 1 + \sum_{n=1}^\infty
    \frac{m (-1)^n \prod_{j=1}^{m-1} \Gamma(1 - \omega_m^j n)}{n!} \frac{z^m}{z^m - n^m}.$$
-/

namespace Complex

open scoped BigOperators Topology
open Complex Filter Finset

public section

/-- The infinite product $\Phi_m(z) = \prod_{n=1}^{\infty} \frac{n^m}{n^m - z^m}$,
indexed over `n : ℕ` via $n + 1$. -/
noncomputable def phiProd (m : ℕ) (z : ℂ) : ℂ :=
  ∏' n : ℕ, ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m))

/-- Definitional unfolding of `Complex.phiProd`. -/
theorem phiProd_def (m : ℕ) (z : ℂ) :
    phiProd m z = ∏' n : ℕ, ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) := by
  rfl

/-- Evaluation $\Phi_m(0) = 1$ for every $m \ge 1$. -/
@[simp]
theorem phiProd_zero {m : ℕ} (hm : 1 ≤ m) : phiProd m 0 = 1 := by
  rw [phiProd_def]
  have h : (fun n : ℕ ↦ ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - (0 : ℂ) ^ m))) = fun _ ↦ 1 := by
    ext n
    rw [zero_pow (by omega : m ≠ 0), sub_zero]
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact div_self (pow_ne_zero m hne)
  rw [h, tprod_one]

/-- Limiting partial fraction residue
$$\lambda_n = \frac{(-1)^{n+1}}{(n+1)!} \prod_{j=1}^{m-1} \Gamma(1 - \omega_m^j (n + 1)),$$
where $\omega_m = e^{2\pi i / m}$. -/
noncomputable def phiResidue (m n : ℕ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) *
    ∏ j ∈ Finset.Ico 1 m,
      Complex.Gamma (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * (n + 1 : ℂ))

/-- Definitional unfolding of `Complex.phiResidue`. -/
theorem phiResidue_def (m n : ℕ) :
    phiResidue m n =
      (-1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) *
        ∏ j ∈ Finset.Ico 1 m,
          Complex.Gamma
            (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * (n + 1 : ℂ)) := by
  rfl

private noncomputable def omegaRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

private lemma norm_omegaRoot (m : ℕ) : ‖omegaRoot m‖ = 1 := by
  dsimp only [omegaRoot]
  have hre : (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)).re = 0 := by
    have : 2 * (Real.pi : ℂ) * Complex.I / (m : ℂ) =
        (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma omegaRoot_pow_self {m : ℕ} (hm : m ≠ 0) : omegaRoot m ^ m = 1 := by
  dsimp only [omegaRoot]
  rw [← Complex.exp_nat_mul]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmul : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hm']
  rw [hmul, Complex.exp_two_pi_mul_I]

private lemma isPrimitiveRoot_omegaRoot {m : ℕ} (hm : m ≠ 0) :
    IsPrimitiveRoot (omegaRoot m) m :=
  Complex.isPrimitiveRoot_exp m hm

private lemma omegaRoot_pow_inj {m i j : ℕ} (hi : i < m) (hj : j < m)
    (h : omegaRoot m ^ i = omegaRoot m ^ j) : i = j := by
  exact (isPrimitiveRoot_omegaRoot (Nat.ne_zero_of_lt hi)).injOn_pow
    (by simpa using Finset.mem_range.mpr hi)
    (by simpa using Finset.mem_range.mpr hj) h

private lemma omegaRoot_pow_ne_one {m j : ℕ} (hj0 : 0 < j) (hjm : j < m) :
    omegaRoot m ^ j ≠ 1 := by
  intro h
  have := omegaRoot_pow_inj hjm (Nat.lt_trans hj0 hjm) (by simpa using h)
  omega

private lemma sum_omegaRoot_pow {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range m, omegaRoot m ^ j = 0 :=
  (isPrimitiveRoot_omegaRoot (by omega : m ≠ 0)).geom_sum_eq_zero (by omega)

private lemma X_pow_sub_one_eq_prod_omegaRoot {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.X : Polynomial ℂ) ^ m - 1 =
      ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (omegaRoot m ^ j)) := by
  set p : Polynomial ℂ := (Polynomial.X : Polynomial ℂ) ^ m - 1
  set q : Polynomial ℂ := ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (omegaRoot m ^ j))
  have hpmonic : p.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hqmonic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦
    Polynomial.monic_X_sub_C _
  have hpdeg : p.natDegree = m := by
    simpa [p, map_one] using Polynomial.natDegree_X_pow_sub_C (n := m) (a := (1 : ℂ))
  have hqdeg : q.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hlt : (p - q).natDegree < m := by
    have hlead : p.coeff m = q.coeff m := by
      calc p.coeff m = p.coeff p.natDegree := by rw [hpdeg]
        _ = 1 := hpmonic.coeff_natDegree
        _ = q.coeff q.natDegree := hqmonic.coeff_natDegree.symm
        _ = q.coeff m := by rw [hqdeg]
    have hle : (p - q).natDegree ≤ m := by
      calc (p - q).natDegree ≤ max p.natDegree q.natDegree := Polynomial.natDegree_sub_le p q
        _ = m := by rw [hpdeg, hqdeg, max_self]
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hcoeff : (p - q).coeff m = 0 := by rw [Polynomial.coeff_sub, hlead, sub_self]
    have hlc : (p - q).leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hcoeff]
    exact hsub_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
  let s : Finset ℂ := (Finset.range m).image (fun j ↦ omegaRoot m ^ j)
  have hcard : s.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact omegaRoot_pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have hroots : ∀ r ∈ s, (p - q).IsRoot r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    rw [Polynomial.IsRoot, Polynomial.eval_sub]
    have hp0 : p.eval (omegaRoot m ^ j) = 0 := by
      simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, omegaRoot_pow_self (by omega), one_pow, sub_self]
    have hq0 : q.eval (omegaRoot m ^ j) = 0 := by
      simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero hj (sub_self _)
    rw [hp0, hq0, sub_zero]
  have hsub_card : s.card ≤ (p - q).roots.toFinset.card := by
    refine Finset.card_le_card fun r hr ↦ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne]
    exact hroots r hr
  have hle_deg : (p - q).roots.toFinset.card ≤ (p - q).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p - q))
  omega

private lemma prod_sub_omegaRoot_pow {m : ℕ} (hm : 1 ≤ m) (x y : ℂ) :
    ∏ j ∈ Finset.range m, (x - omegaRoot m ^ j * y) = x ^ m - y ^ m := by
  by_cases hy : y = 0
  · subst hy
    simp [Finset.prod_const, Finset.card_range, zero_pow (by omega : m ≠ 0)]
  · have hpoly := X_pow_sub_one_eq_prod_omegaRoot hm
    have heval := congrArg (Polynomial.eval (x / y)) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have hmul : y ^ m * ((x / y) ^ m - 1) =
        y ^ m * ∏ j ∈ Finset.range m, (x / y - omegaRoot m ^ j) := congrArg (y ^ m * ·) heval
    have hlhs : y ^ m * ((x / y) ^ m - 1) = x ^ m - y ^ m := by
      rw [mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero m hy), mul_one]
    have hrhs : y ^ m * ∏ j ∈ Finset.range m, (x / y - omegaRoot m ^ j) =
        ∏ j ∈ Finset.range m, (x - omegaRoot m ^ j * y) := by
      have hy_prod : y ^ m = ∏ _j ∈ Finset.range m, y := by
        simp [Finset.prod_const, Finset.card_range]
      rw [hy_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      field_simp [hy]
    rw [← hlhs, hmul, hrhs]

private lemma summable_one_div_nat_add_one_pow {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ m)) := by
  have h : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ m)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun n : ℕ ↦
    (1 : ℝ) / ((n : ℝ) ^ m)) 1).mpr h

private lemma nat_add_one_pow_ge_sq {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ m :=
  pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n + 1 : ℝ)) hm

private lemma summable_norm_div_pow_sub {m : ℕ} (hm : 2 ≤ m) (w : ℂ) :
    Summable (fun n : ℕ ↦ ‖w / ((n + 1 : ℂ) ^ m - w)‖) := by
  have hsum2 := (summable_one_div_nat_add_one_pow (m := 2) le_rfl).mul_left (2 * ‖w‖)
  refine hsum2.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ‖w‖)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
  have hsq : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
  have hm_ge : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ m := nat_add_one_pow_ge_sq hm n
  have h2w : 2 * ‖w‖ ≤ (n + 1 : ℝ) ^ m := by
    have hN : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hden_ge : (1 / 2 : ℝ) * (n + 1 : ℝ) ^ 2 ≤ ‖(n + 1 : ℂ) ^ m - w‖ := by
    have htri : (n + 1 : ℝ) ^ m - ‖w‖ ≤ ‖(n + 1 : ℂ) ^ m - w‖ := by
      have h1 := norm_sub_norm_le ((n + 1 : ℂ) ^ m) w
      have hcast : ‖(n + 1 : ℂ) ^ m‖ = (n + 1 : ℝ) ^ m := by
        rw [norm_pow, show (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg (by positivity)]
        push_cast; rfl
      linarith
    linarith
  have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) * (n + 1 : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_div]
  calc ‖w‖ / ‖(n + 1 : ℂ) ^ m - w‖ ≤ ‖w‖ / ((1 / 2 : ℝ) * (n + 1 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (norm_nonneg w) hden_pos hden_ge
    _ = 2 * ‖w‖ * (1 / (n + 1 : ℝ) ^ 2) := by
      have : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
      field_simp [this.ne']

private lemma multipliable_phiProd_terms {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ∀ n : ℕ, z ^ m ≠ (n + 1 : ℂ) ^ m) :
    Multipliable (fun n : ℕ ↦ (n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) := by
  have hsum : Summable (fun n : ℕ ↦ z ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) :=
    (summable_norm_div_pow_sub hm (z ^ m)).of_norm
  have hmult := Complex.multipliable_one_add_of_summable hsum
  refine hmult.congr fun n ↦ ?_
  have hne : (n + 1 : ℂ) ^ m - z ^ m ≠ 0 := sub_ne_zero.mpr (hz n).symm
  field_simp [hne]; ring

private lemma tendsto_finset_prod_complex {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {b : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_GammaSeq_omegaRoot {m : ℕ} (hm : 2 ≤ m) (z : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∏ j ∈ Finset.range m, Complex.GammaSeq (1 - omegaRoot m ^ j * z) N =
      ((N : ℂ) ^ m / ((N + 1 : ℂ) ^ m - z ^ m)) *
        ∏ n ∈ Finset.range N, ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Complex.GammaSeq, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hcpow : ∏ j ∈ Finset.range m, (N : ℂ) ^ (1 - omegaRoot m ^ j * z) = (N : ℂ) ^ m := by
    have h1 : ∀ j ∈ Finset.range m,
        (N : ℂ) ^ (1 - omegaRoot m ^ j * z) =
          Complex.exp (Complex.log (N : ℂ) * (1 - omegaRoot m ^ j * z)) :=
      fun j _ ↦ Complex.cpow_def_of_ne_zero hN0 _
    rw [Finset.prod_congr rfl h1, ← Complex.exp_sum]
    have hsum : ∑ j ∈ Finset.range m, Complex.log (N : ℂ) * (1 - omegaRoot m ^ j * z) =
        (m : ℂ) * Complex.log (N : ℂ) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, ← Finset.sum_mul, sum_omegaRoot_pow hm, zero_mul, sub_zero,
        mul_comm]
    rw [hsum, Complex.exp_nat_mul, Complex.exp_log hN0]
  have hfact : ∏ _j ∈ Finset.range m, (N.factorial : ℂ) =
      ∏ n ∈ Finset.range N, (n + 1 : ℂ) ^ m := by
    rw [Finset.prod_const, Finset.card_range, Finset.prod_pow]
    congr 1
    rw [← Finset.prod_range_add_one_eq_factorial N]
    push_cast; rfl
  have hden : ∏ j ∈ Finset.range m, ∏ k ∈ Finset.range (N + 1), (1 - omegaRoot m ^ j * z + k) =
      ((N + 1 : ℂ) ^ m - z ^ m) * ∏ n ∈ Finset.range N, ((n + 1 : ℂ) ^ m - z ^ m) := by
    rw [Finset.prod_comm]
    have hinner : ∀ k ∈ Finset.range (N + 1),
        ∏ j ∈ Finset.range m, (1 - omegaRoot m ^ j * z + (k : ℂ)) = (k + 1 : ℂ) ^ m - z ^ m := by
      intro k _
      calc ∏ j ∈ Finset.range m, (1 - omegaRoot m ^ j * z + (k : ℂ))
            = ∏ j ∈ Finset.range m, ((k + 1 : ℂ) - omegaRoot m ^ j * z) :=
          Finset.prod_congr rfl fun j _ ↦ by ring
        _ = (k + 1 : ℂ) ^ m - z ^ m := prod_sub_omegaRoot_pow (by omega) _ _
    rw [Finset.prod_congr rfl hinner, Finset.prod_range_succ, mul_comm]
  rw [hcpow, hfact, hden, div_mul_div_comm]

private lemma tendsto_prefactor_GammaSeq {m : ℕ} (hm : 2 ≤ m) (z : ℂ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ) ^ m / ((N + 1 : ℂ) ^ m - z ^ m)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℂ) / (N : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℂ) + 1 / (N : ℂ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hinv
  have hpow : Tendsto (fun N : ℕ ↦ ((1 : ℂ) + 1 / (N : ℂ)) ^ m) atTop (𝓝 1) := by
    simpa using h1.pow m
  have hzpow : Tendsto (fun N : ℕ ↦ z ^ m / (N : ℂ) ^ m) atTop (𝓝 0) := by
    have hinvp : Tendsto (fun N : ℕ ↦ ((1 : ℂ) / (N : ℂ)) ^ m) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : m ≠ 0)] using hinv.pow m
    have := hinvp.const_mul (z ^ m)
    rw [mul_zero] at this
    refine this.congr fun N ↦ ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv]
  have hsub : Tendsto (fun N : ℕ ↦ ((1 : ℂ) + 1 / (N : ℂ)) ^ m - z ^ m / (N : ℂ) ^ m)
      atTop (𝓝 1) := by simpa using hpow.sub hzpow
  have hdiv : Tendsto (fun N : ℕ ↦ (1 : ℂ) / (((1 : ℂ) + 1 / (N : ℂ)) ^ m - z ^ m / (N : ℂ) ^ m))
      atTop (𝓝 1) := by simpa [one_div] using hsub.inv₀ one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ((1 : ℂ) + 1 / (N : ℂ)) ^ m - z ^ m / (N : ℂ) ^ m =
      ((N + 1 : ℂ) ^ m - z ^ m) / (N : ℂ) ^ m := by
    have hadd : (1 : ℂ) + 1 / (N : ℂ) = (N + 1 : ℂ) / (N : ℂ) := by field_simp [hN0]
    rw [hadd, div_pow, sub_div]
  rw [hrew, one_div_div]

/-- `HasProd` Gamma-product representation of $\Phi_m(z)$: for $m \ge 2$ and
$z^m \notin \{1^m, 2^m, \dots\}$, the infinite product $\Phi_m(z)$ converges to
$\prod_{j=0}^{m-1} \Gamma(1 - \omega_m^j z)$, where $\omega_m = e^{2\pi i / m}$. -/
theorem hasProd_phiProd_eq_prod_Gamma {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ∀ n : ℕ, z ^ m ≠ (n + 1 : ℂ) ^ m) :
    HasProd (fun n : ℕ ↦ (n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m))
      (∏ j ∈ Finset.range m,
        Complex.Gamma (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * z)) := by
  change HasProd (fun n : ℕ ↦ (n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m))
    (∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m ^ j * z))
  rw [(multipliable_phiProd_terms hm hz).hasProd_iff_tendsto_nat]
  have hGamma :
      Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range m, Complex.GammaSeq (1 - omegaRoot m ^ j * z) N)
        atTop (𝓝 (∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m ^ j * z))) :=
    tendsto_finset_prod_complex _ fun j _ ↦ Complex.GammaSeq_tendsto_Gamma _
  have hmul :
      Tendsto (fun N : ℕ ↦ ((N : ℂ) ^ m / ((N + 1 : ℂ) ^ m - z ^ m)) *
          ∏ n ∈ Finset.range N, ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)))
        atTop (𝓝 (∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m ^ j * z))) := by
    refine hGamma.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact prod_GammaSeq_omegaRoot hm z hN
  have hinv := (tendsto_prefactor_GammaSeq hm z).inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hprod := hinv.mul hmul
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℂ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  have hden0 : (N + 1 : ℂ) ^ m - z ^ m ≠ 0 := sub_ne_zero.mpr (hz N).symm
  exact inv_mul_cancel_left₀ (div_ne_zero hN0 hden0) _

/-- Gamma-product representation of $\Phi_m(z)$: for $m \ge 2$ and
$z^m \notin \{1^m, 2^m, \dots\}$,
$$\Phi_m(z) = \prod_{j=0}^{m-1} \Gamma(1 - \omega_m^j z),$$
where $\omega_m = e^{2\pi i / m}$. -/
theorem phiProd_eq_prod_Gamma {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ∀ n : ℕ, z ^ m ≠ (n + 1 : ℂ) ^ m) :
    phiProd m z =
      ∏ j ∈ Finset.range m,
        Complex.Gamma (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * z) := by
  rw [phiProd_def]
  exact (hasProd_phiProd_eq_prod_Gamma hm hz).tprod_eq

private noncomputable def phiLambdaTrunc (m N n : ℕ) : ℂ :=
  -(1 / (m : ℂ)) *
    ∏ s ∈ (Finset.range N).erase n, ((s + 1 : ℂ) ^ m / ((s + 1 : ℂ) ^ m - (n + 1 : ℂ) ^ m))

private lemma phiProd_trunc_eq_one_add_sum {m : ℕ} (hm : 2 ≤ m) (N : ℕ) {z : ℂ}
    (hz : ∀ n < N, z ^ m ≠ (n + 1 : ℂ) ^ m) :
    ∏ n ∈ Finset.range N, ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) =
      1 + ∑ n ∈ Finset.range N,
        (m : ℂ) * phiLambdaTrunc m N n * (z ^ m / (z ^ m - (n + 1 : ℂ) ^ m)) := by
  by_cases hz0 : z ^ m = 0
  · rw [hz0]
    simp only [sub_zero, zero_div, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.prod_eq_one fun n _ ↦
      div_self (pow_ne_zero m (by exact_mod_cast Nat.succ_ne_zero n))
  · let a : Fin (N + 1) → ℂ := Fin.cases 0 (fun i : Fin N ↦ ((i : ℕ) + 1 : ℂ) ^ m)
    have ha : Function.Injective a := by
      intro i j
      refine Fin.cases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i
      · refine Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j hij
        simp only [a, Fin.cases_zero, Fin.cases_succ] at hij
        exact absurd hij.symm (pow_ne_zero m (by exact_mod_cast Nat.succ_ne_zero j'))
      · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j hij
        · simp only [a, Fin.cases_zero, Fin.cases_succ] at hij
          exact absurd hij (pow_ne_zero m (by exact_mod_cast Nat.succ_ne_zero i'))
        · simp only [a, Fin.cases_succ] at hij
          have hnat : ((i' : ℕ) + 1) ^ m = ((j' : ℕ) + 1) ^ m := by exact_mod_cast hij
          have hsucc : (i' : ℕ) + 1 = (j' : ℕ) + 1 :=
            Nat.pow_left_injective (by omega : m ≠ 0) hnat
          exact congrArg Fin.succ (Fin.ext (by omega))
    have hx : ∀ i : Fin (N + 1), a i + (-z ^ m) ≠ 0 := by
      intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simpa [a] using hz0
      · simpa [a, ← sub_eq_add_neg] using sub_ne_zero.mpr (hz i'.1 i'.2).symm
    have hpfd := Polynomial.prod_add_inv_eq_sum_div (Nat.succ_pos N) ha hx
    set P : ℂ := ∏ n ∈ Finset.range N, (n + 1 : ℂ) ^ m
    have hP : P ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun n _ ↦ pow_ne_zero m (by exact_mod_cast Nat.succ_ne_zero n)
    have hmul := congrArg ((-z ^ m * P) * ·) hpfd
    have hlhs : (-z ^ m * P) * ∏ i : Fin (N + 1), (a i + -z ^ m)⁻¹ =
        ∏ n ∈ Finset.range N, ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) := by
      rw [Fin.prod_univ_succ]
      simp only [a, Fin.cases_zero, Fin.cases_succ, zero_sub, ← sub_eq_add_neg]
      rw [Fin.prod_univ_eq_prod_range (fun n ↦ ((n + 1 : ℂ) ^ m - z ^ m)⁻¹) N]
      calc (-z ^ m * P) * ((-z ^ m)⁻¹ * ∏ n ∈ Finset.range N, ((n + 1 : ℂ) ^ m - z ^ m)⁻¹)
            = ((-z ^ m) * (-z ^ m)⁻¹) *
                (P * ∏ n ∈ Finset.range N, ((n + 1 : ℂ) ^ m - z ^ m)⁻¹) := by ring
        _ = ∏ n ∈ Finset.range N, ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) := by
          rw [mul_inv_cancel₀ (neg_ne_zero.mpr hz0), one_mul, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun n _ ↦ (div_eq_mul_inv _ _).symm
    have h0 : (-z ^ m * P) * (Polynomial.homogeneousPartialFractionCoeff a 0 / (a 0 + -z ^ m)) =
        1 := by
      have hp0 : Polynomial.homogeneousPartialFractionCoeff a 0 = P⁻¹ := by
        rw [Polynomial.homogeneousPartialFractionCoeff_def]
        have her : (Finset.univ : Finset (Fin (N + 1))).erase 0 =
            Finset.univ.map ⟨Fin.succ, Fin.succ_injective N⟩ := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          refine Fin.cases (by simp) (fun i' ↦ by simp) i
        rw [her, Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk, a, Fin.cases_succ, Fin.cases_zero, sub_zero]
        rw [Fin.prod_univ_eq_prod_range (fun n ↦ ((n + 1 : ℂ) ^ m)⁻¹) N, Finset.prod_inv_distrib]
      simp only [hp0, a, Fin.cases_zero, zero_add]
      field_simp [hz0, hP]
    have hsucc_term : ∀ i : Fin N,
        (-z ^ m * P) *
          (Polynomial.homogeneousPartialFractionCoeff a i.succ / (a i.succ + -z ^ m)) =
          (m : ℂ) * phiLambdaTrunc m N i.1 * (z ^ m / (z ^ m - (i.1 + 1 : ℂ) ^ m)) := by
      intro i
      have her : (Finset.univ : Finset (Fin (N + 1))).erase i.succ =
          insert 0 (((Finset.univ : Finset (Fin N)).erase i).map
            ⟨Fin.succ, Fin.succ_injective N⟩) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        refine Fin.cases (by simp [eq_comm, Fin.succ_ne_zero]) (fun k' ↦ ?_) k
        simp [Fin.succ_inj]
      have h0_not : (0 : Fin (N + 1)) ∉ ((Finset.univ : Finset (Fin N)).erase i).map
          ⟨Fin.succ, Fin.succ_injective N⟩ := by simp
      have hpc : Polynomial.homogeneousPartialFractionCoeff a i.succ = -((i.1 + 1 : ℂ) ^ m)⁻¹ *
          ∏ s ∈ (Finset.range N).erase i.1, ((s + 1 : ℂ) ^ m - (i.1 + 1 : ℂ) ^ m)⁻¹ := by
        rw [Polynomial.homogeneousPartialFractionCoeff_def, her, Finset.prod_insert h0_not,
          Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk, a, Fin.cases_zero, Fin.cases_succ, zero_sub,
          inv_neg]
        congr 1
        refine Finset.prod_bij (fun (j : Fin N) _ ↦ (j : ℕ))
          (fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h), Finset.mem_range.mpr j.2⟩)
          (fun j₁ _ j₂ _ h ↦ Fin.ext h)
          (fun s hs ↦ ⟨⟨s, Finset.mem_range.mp (Finset.mem_of_mem_erase hs)⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hs) (congrArg Fin.val h),
              Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have hPsplit : P = (i.1 + 1 : ℂ) ^ m * ∏ s ∈ (Finset.range N).erase i.1, (s + 1 : ℂ) ^ m :=
        (Finset.mul_prod_erase (Finset.range N) (fun s ↦ (s + 1 : ℂ) ^ m)
          (Finset.mem_range.mpr i.2)).symm
      have hi0 : (i.1 + 1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast Nat.succ_ne_zero i.1)
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hden : (i.1 + 1 : ℂ) ^ m - z ^ m ≠ 0 := sub_ne_zero.mpr (hz i.1 i.2).symm
      have hden' : z ^ m - (i.1 + 1 : ℂ) ^ m ≠ 0 := sub_ne_zero.mpr (hz i.1 i.2)
      have hprod_eq : (∏ s ∈ (Finset.range N).erase i.1, (s + 1 : ℂ) ^ m) *
          (∏ s ∈ (Finset.range N).erase i.1, ((s + 1 : ℂ) ^ m - (i.1 + 1 : ℂ) ^ m)⁻¹) =
          ∏ s ∈ (Finset.range N).erase i.1,
            ((s + 1 : ℂ) ^ m / ((s + 1 : ℂ) ^ m - (i.1 + 1 : ℂ) ^ m)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ ↦ (div_eq_mul_inv _ _).symm
      rw [hpc, hPsplit, phiLambdaTrunc]
      simp only [a, Fin.cases_succ, ← sub_eq_add_neg]
      calc (-z ^ m * ((i.1 + 1 : ℂ) ^ m * ∏ s ∈ (Finset.range N).erase i.1, (s + 1 : ℂ) ^ m)) *
            (-((i.1 + 1 : ℂ) ^ m)⁻¹ *
              (∏ s ∈ (Finset.range N).erase i.1, ((s + 1 : ℂ) ^ m - (i.1 + 1 : ℂ) ^ m)⁻¹) /
                ((i.1 + 1 : ℂ) ^ m - z ^ m))
            = (∏ s ∈ (Finset.range N).erase i.1, (s + 1 : ℂ) ^ m) *
                (∏ s ∈ (Finset.range N).erase i.1, ((s + 1 : ℂ) ^ m - (i.1 + 1 : ℂ) ^ m)⁻¹) *
                (((i.1 + 1 : ℂ) ^ m * ((i.1 + 1 : ℂ) ^ m)⁻¹) *
                  (z ^ m / ((i.1 + 1 : ℂ) ^ m - z ^ m))) := by ring
        _ = (∏ s ∈ (Finset.range N).erase i.1,
              ((s + 1 : ℂ) ^ m / ((s + 1 : ℂ) ^ m - (i.1 + 1 : ℂ) ^ m))) *
              (-(z ^ m / (z ^ m - (i.1 + 1 : ℂ) ^ m))) := by
          rw [hprod_eq, mul_inv_cancel₀ hi0, one_mul]
          congr 1; field_simp [hden, hden']; ring
        _ = (m : ℂ) * (-(1 / (m : ℂ)) *
              ∏ s ∈ (Finset.range N).erase i.1,
                ((s + 1 : ℂ) ^ m / ((s + 1 : ℂ) ^ m - (i.1 + 1 : ℂ) ^ m))) *
              (z ^ m / (z ^ m - (i.1 + 1 : ℂ) ^ m)) := by field_simp [hm0]
    rw [hlhs, Finset.mul_sum, Fin.sum_univ_succ, h0] at hmul
    rw [hmul]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦
      (m : ℂ) * phiLambdaTrunc m N n * (z ^ m / (z ^ m - (n + 1 : ℂ) ^ m))) N]
    exact Finset.sum_congr rfl fun i _ ↦ hsucc_term i

private lemma abs_pow_div_sub_le_sq {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    |a ^ m / (a ^ m - b ^ m)| ≤ |a ^ 2 / (a ^ 2 - b ^ 2)| := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have ht0 : 0 < a / b := div_pos ha hb
    have ht1 : a / b < 1 := (div_lt_one hb).mpr hlt
    have htm : (a / b) ^ m ≤ (a / b) ^ 2 := pow_le_pow_of_le_one ht0.le ht1.le hm
    have hbm : a ^ m < b ^ m := pow_lt_pow_left₀ hlt ha.le (by omega)
    have hb2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hlt ha.le two_ne_zero
    have hlhs : |a ^ m / (a ^ m - b ^ m)| = (a / b) ^ m / (1 - (a / b) ^ m) := by
      rw [abs_div, abs_of_pos (pow_pos ha m), abs_of_neg (sub_neg.mpr hbm), neg_sub, div_pow]
      field_simp [(pow_pos hb m).ne']
    have hrhs : |a ^ 2 / (a ^ 2 - b ^ 2)| = (a / b) ^ 2 / (1 - (a / b) ^ 2) := by
      rw [abs_div, abs_of_pos (pow_pos ha 2), abs_of_neg (sub_neg.mpr hb2), neg_sub, div_pow]
      field_simp [(pow_pos hb 2).ne']
    rw [hlhs, hrhs]
    exact div_le_div₀ (by positivity) htm (sub_pos.mpr (pow_lt_one₀ ht0.le ht1 two_ne_zero))
      (by linarith)
  · have hu0 : 0 < b / a := div_pos hb ha
    have hu1 : b / a < 1 := (div_lt_one ha).mpr hgt
    have hum : (b / a) ^ m ≤ (b / a) ^ 2 := pow_le_pow_of_le_one hu0.le hu1.le hm
    have ham : b ^ m < a ^ m := pow_lt_pow_left₀ hgt hb.le (by omega)
    have ha2 : b ^ 2 < a ^ 2 := pow_lt_pow_left₀ hgt hb.le two_ne_zero
    have hlhs : |a ^ m / (a ^ m - b ^ m)| = 1 / (1 - (b / a) ^ m) := by
      rw [abs_div, abs_of_pos (pow_pos ha m), abs_of_pos (sub_pos.mpr ham), div_pow]
      field_simp [(pow_pos ha m).ne']
    have hrhs : |a ^ 2 / (a ^ 2 - b ^ 2)| = 1 / (1 - (b / a) ^ 2) := by
      rw [abs_div, abs_of_pos (pow_pos ha 2), abs_of_pos (sub_pos.mpr ha2), div_pow]
      field_simp [(pow_pos ha 2).ne']
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr (pow_lt_one₀ hu0.le hu1 two_ne_zero))
      (by linarith)

private lemma factorial_sq_le_mul_factorial (N k : ℕ) (hk : k ≤ N) :
    N.factorial ^ 2 ≤ (N - k).factorial * (N + k).factorial := by
  induction k with
  | zero => simp [sq]
  | succ k ih =>
    have hk' : k ≤ N := by omega
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    have hfac1 : (N - k).factorial = (N - k) * (N - (k + 1)).factorial := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    have hfac2 : (N + (k + 1)).factorial = (N + k + 1) * (N + k).factorial := by
      rw [show N + (k + 1) = (N + k) + 1 by omega, Nat.factorial_succ]
    calc N.factorial ^ 2 ≤ (N - k).factorial * (N + k).factorial := ih hk'
      _ = (N - k) * ((N - (k + 1)).factorial * (N + k).factorial) := by rw [hfac1]; ring
      _ ≤ (N + k + 1) * ((N - (k + 1)).factorial * (N + k).factorial) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = (N - (k + 1)).factorial * (N + (k + 1)).factorial := by rw [hfac2]; ring

private lemma prod_range_add_mul_factorial (a k : ℕ) :
    (∏ s ∈ Finset.range k, (a + 1 + s)) * a.factorial = (a + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_comm _ (a + 1 + k), mul_assoc, ih,
      show a + (k + 1) = (a + k) + 1 by omega, Nat.factorial_succ]
    ring

private lemma abs_phiLambdaTrunc_two_eq (n N : ℕ) (hN : n < N) :
    (1 / 2 : ℝ) * ∏ s ∈ (Finset.range N).erase n,
        |(s + 1 : ℝ) ^ 2 / ((s + 1 : ℝ) ^ 2 - (n + 1 : ℝ) ^ 2)| =
      ((N.factorial : ℝ) ^ 2) /
        (((N - (n + 1)).factorial : ℝ) * ((N + (n + 1)).factorial : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hN)
  induction d with
  | zero =>
    rw [add_zero]
    have her : (Finset.range (n + 1)).erase n = Finset.range n := by
      ext s; simp only [Finset.mem_erase, Finset.mem_range]; omega
    rw [her, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hterm : ∀ s ∈ Finset.range n,
        |(s + 1 : ℝ) ^ 2 / ((s + 1 : ℝ) ^ 2 - (n + 1 : ℝ) ^ 2)| =
          ((s + 1 : ℝ) ^ 2) / (((n - s : ℕ) : ℝ) * ((n + 2 + s : ℕ) : ℝ)) := by
      intro s hs
      have hsn : s < n := Finset.mem_range.mp hs
      have hlt : (s + 1 : ℝ) ^ 2 < (n + 1 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (by exact_mod_cast Nat.succ_lt_succ hsn) (by positivity) two_ne_zero
      rw [abs_div, abs_of_pos (by positivity), abs_of_neg (sub_neg.mpr hlt), neg_sub]
      congr 1; rw [Nat.cast_sub hsn.le]; push_cast; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow]
    have hp1 : ∏ s ∈ Finset.range n, (s + 1 : ℝ) = (n.factorial : ℝ) := by
      rw [← Finset.prod_range_add_one_eq_factorial n]; push_cast; rfl
    have hp2 : ∏ s ∈ Finset.range n, ((n - s : ℕ) : ℝ) = (n.factorial : ℝ) := by
      have hnat : ∏ s ∈ Finset.range n, (n - s) = n.factorial := by
        rw [← Finset.prod_range_reflect (fun s ↦ n - s) n]
        have hcon : ∀ s ∈ Finset.range n, n - (n - 1 - s) = s + 1 := fun s hs ↦ by
          have := Finset.mem_range.mp hs; omega
        rw [Finset.prod_congr rfl hcon, Finset.prod_range_add_one_eq_factorial]
      exact_mod_cast hnat
    have hp3 : (∏ s ∈ Finset.range n, ((n + 2 + s : ℕ) : ℝ)) * ((n + 1).factorial : ℝ) =
        ((2 * n + 1).factorial : ℝ) := by
      have hnat := prod_range_add_mul_factorial (n + 1) n
      have heq : (n + 1) + n = 2 * n + 1 := by omega
      rw [heq] at hnat; exact_mod_cast hnat
    rw [hp1, hp2]
    have h2n2 : ((n + 1 + (n + 1)).factorial : ℝ) =
        (2 * (n + 1 : ℝ)) * ((2 * n + 1).factorial : ℝ) := by
      have hnat : (n + 1 + (n + 1)).factorial = (2 * (n + 1)) * (2 * n + 1).factorial := by
        rw [show n + 1 + (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ]; ring
      exact_mod_cast hnat
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1f : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have h2nf : ((2 * n + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n + 1))
    have hp3_ne : ∏ s ∈ Finset.range n, ((n + 2 + s : ℕ) : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ by positivity
    have hsuccf : ((n + 1).factorial : ℝ) = ((n + 1 : ℝ)) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    rw [h2n2]; field_simp [hnf, hn1f, h2nf, hp3_ne]; nlinarith [hp3, hsuccf]
  | succ d ih =>
    set M : ℕ := n + 1 + d
    have hM_gt : n < M := by omega
    have hstep : (Finset.range (M + 1)).erase n = insert M ((Finset.range M).erase n) := by
      ext s; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
    have hM_not : M ∉ (Finset.range M).erase n := by simp
    have hM_pos : (n + 1 : ℝ) ^ 2 < (M + 1 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by exact_mod_cast Nat.succ_lt_succ hM_gt) (by positivity) two_ne_zero
    rw [show n + 1 + (d + 1) = M + 1 by omega, hstep, Finset.prod_insert hM_not,
      ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, ih (by omega)]
    rw [abs_div, abs_of_pos (by positivity), abs_of_pos (sub_pos.mpr hM_pos)]
    have hfac1 : ((M + 1).factorial : ℝ) = (M + 1 : ℝ) * (M.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ M
    have hfac2 : ((M + 1 - (n + 1)).factorial : ℝ) =
        ((M - n : ℕ) : ℝ) * ((M - (n + 1)).factorial : ℝ) := by
      have hnat : (M + 1 - (n + 1)).factorial = (M - n) * (M - (n + 1)).factorial := by
        rw [show M + 1 - (n + 1) = (M - (n + 1)) + 1 by omega, Nat.factorial_succ]
        have : (M - (n + 1)) + 1 = M - n := by omega
        rw [this]
      exact_mod_cast hnat
    have hfac3 : ((M + 1 + (n + 1)).factorial : ℝ) =
        (M + n + 2 : ℝ) * ((M + (n + 1)).factorial : ℝ) := by
      have hnat : (M + 1 + (n + 1)).factorial = (M + n + 2) * (M + (n + 1)).factorial := by
        rw [show M + 1 + (n + 1) = (M + (n + 1)) + 1 by omega, Nat.factorial_succ]; ring
      exact_mod_cast hnat
    have hdiff : (M + 1 : ℝ) ^ 2 - (n + 1 : ℝ) ^ 2 = ((M - n : ℕ) : ℝ) * (M + n + 2 : ℝ) := by
      rw [Nat.cast_sub hM_gt.le]; ring
    have h1 : ((M - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (M + n + 2 : ℝ) ≠ 0 := by positivity
    have h3 : ((M - (n + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : ((M + (n + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac1, hfac2, hfac3, hdiff]; field_simp [h1, h2, h3, h4]

private lemma norm_phiLambdaTrunc_le_one {m : ℕ} (hm : 2 ≤ m) {N n : ℕ} (hn : n < N) :
    ‖phiLambdaTrunc m N n‖ ≤ 1 := by
  rw [phiLambdaTrunc, norm_mul, norm_neg, norm_div, norm_one,
    show (m : ℂ) = ((m : ℝ) : ℂ) by rfl, Complex.norm_of_nonneg (by positivity), norm_prod]
  have hterm : ∀ s ∈ (Finset.range N).erase n,
      ‖(s + 1 : ℂ) ^ m / ((s + 1 : ℂ) ^ m - (n + 1 : ℂ) ^ m)‖ ≤
        |(s + 1 : ℝ) ^ 2 / ((s + 1 : ℝ) ^ 2 - (n + 1 : ℝ) ^ 2)| := by
    intro s hs
    have hsn : s ≠ n := Finset.ne_of_mem_erase hs
    have hcast : (s + 1 : ℂ) ^ m / ((s + 1 : ℂ) ^ m - (n + 1 : ℂ) ^ m) =
        (((s + 1 : ℝ) ^ m / ((s + 1 : ℝ) ^ m - (n + 1 : ℝ) ^ m) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact abs_pow_div_sub_le_sq hm (by positivity) (by positivity) (by exact_mod_cast by omega)
  have h1 : (1 / (m : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm)
  have h2 : ∏ s ∈ (Finset.range N).erase n,
        ‖(s + 1 : ℂ) ^ m / ((s + 1 : ℂ) ^ m - (n + 1 : ℂ) ^ m)‖ ≤
      ∏ s ∈ (Finset.range N).erase n,
        |(s + 1 : ℝ) ^ 2 / ((s + 1 : ℝ) ^ 2 - (n + 1 : ℝ) ^ 2)| :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm
  calc (1 / (m : ℝ)) * ∏ s ∈ (Finset.range N).erase n,
          ‖(s + 1 : ℂ) ^ m / ((s + 1 : ℂ) ^ m - (n + 1 : ℂ) ^ m)‖
        ≤ (1 / 2 : ℝ) * ∏ s ∈ (Finset.range N).erase n,
            |(s + 1 : ℝ) ^ 2 / ((s + 1 : ℝ) ^ 2 - (n + 1 : ℝ) ^ 2)| :=
      mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = ((N.factorial : ℝ) ^ 2) /
          (((N - (n + 1)).factorial : ℝ) * ((N + (n + 1)).factorial : ℝ)) :=
      abs_phiLambdaTrunc_two_eq n N hn
    _ ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast factorial_sq_le_mul_factorial N (n + 1) (Nat.succ_le_of_lt hn)

private lemma one_sub_omegaRoot_mul_nat_ne_neg_nat {m j : ℕ} (hj0 : 1 ≤ j) (hjm : j < m)
    (n k : ℕ) :
    1 - omegaRoot m ^ j * (n + 1 : ℂ) ≠ -(k : ℂ) := by
  intro h
  have heq : omegaRoot m ^ j * (n + 1 : ℂ) = (k + 1 : ℂ) := by linear_combination -h
  have hnorm := congrArg norm heq
  simp only [norm_mul, norm_pow, norm_omegaRoot, one_pow, one_mul] at hnorm
  have hkn : (n + 1 : ℝ) = (k + 1 : ℝ) := by
    rw [show (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      show (k + 1 : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity)] at hnorm
    push_cast at hnorm; exact hnorm
  have hknC : (n + 1 : ℂ) = (k + 1 : ℂ) := by exact_mod_cast hkn
  rw [← hknC] at heq
  have hn0 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact omegaRoot_pow_ne_one (by omega) hjm (mul_right_cancel₀ hn0 (by simpa using heq))

private lemma tendsto_sub_mul_Gamma_one_sub (n : ℕ) :
    Tendsto (fun z : ℂ ↦ ((n + 1 : ℂ) - z) * Complex.Gamma (1 - z))
      (𝓝[≠] (n + 1 : ℂ)) (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  have hderiv := (Complex.hasDerivAt_inv_Gamma_neg_nat n).tendsto_slope_zero
  have hinv_lim : Tendsto (fun s : ℂ ↦ ((s - -(n : ℂ)) * Complex.Gamma s)⁻¹)
      (𝓝[≠] (-(n : ℂ))) (𝓝 ((-1 : ℂ) ^ n * (n.factorial : ℂ))) := by
    have hcomp : Tendsto (fun s : ℂ ↦ s - -(n : ℂ)) (𝓝[≠] (-(n : ℂ))) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun s : ℂ ↦ s - -(n : ℂ)) (-(n : ℂ)) := by fun_prop
        have hval : -(n : ℂ) - -(n : ℂ) = 0 := sub_self _
        rw [← hval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_ne_zero.mpr hs
    refine (hderiv.comp hcomp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [Function.comp_def, smul_eq_mul, add_sub_cancel, Complex.Gamma_neg_nat_eq_zero,
      inv_zero, sub_zero, mul_inv_rev, mul_comm]
  have hne : (-1 : ℂ) ^ n * (n.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hlim : Tendsto (fun s : ℂ ↦ (s - -(n : ℂ)) * Complex.Gamma s)
      (𝓝[≠] (-(n : ℂ))) (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
    have h := hinv_lim.inv₀ hne
    have hval : ((-1 : ℂ) ^ n * (n.factorial : ℂ))⁻¹ = (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
      rw [mul_inv, ← inv_pow, inv_neg, inv_one, div_eq_mul_inv]
    rw [hval] at h; exact h.congr fun s ↦ inv_inv _
  have hmap : Tendsto (fun z : ℂ ↦ (1 : ℂ) - z) (𝓝[≠] (n + 1 : ℂ)) (𝓝[≠] (-(n : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun z : ℂ ↦ (1 : ℂ) - z) (n + 1 : ℂ) := by fun_prop
      have hval : (1 : ℂ) - (n + 1 : ℂ) = -(n : ℂ) := by ring
      rw [← hval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz h
      apply hz; change (1 : ℂ) - z = -(n : ℂ) at h; change z = (n + 1 : ℂ); linear_combination -h
  refine (hlim.comp hmap).congr fun z ↦ ?_
  simp only [Function.comp_def]; congr 1; ring

private lemma tendsto_phiLambdaTrunc {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ phiLambdaTrunc m N n) atTop (𝓝 (phiResidue m n)) := by
  let h : ℂ → ℕ → ℂ := fun z s ↦ if s = n then 0 else z ^ m / ((s + 1 : ℂ) ^ m - z ^ m)
  let g : ℂ → ℕ → ℂ := fun z s ↦ 1 + h z s
  let bound : ℕ → ℝ := fun s ↦
    if s = n then 0
    else if s < n then ((n : ℝ) + 5 / 4) ^ m / (((n : ℝ) + 3 / 4) ^ m - (n : ℝ) ^ m)
    else ((n : ℝ) + 5 / 4) ^ m / ((s + 1 : ℝ) ^ m - ((n : ℝ) + 5 / 4) ^ m)
  have hbound_sum : Summable bound := by
    have hbase := summable_norm_div_pow_sub hm ((((n : ℝ) + 5 / 4) ^ m : ℝ) : ℂ)
    refine hbase.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    refine Filter.eventually_atTop.mpr ⟨n + 1, fun s hs ↦ ?_⟩
    have hne : s ≠ n := by omega
    have hnotlt : ¬ s < n := by omega
    simp only [bound, hne, hnotlt, ↓reduceIte]
    have hgt : ((n : ℝ) + 5 / 4) ^ m < (s + 1 : ℝ) ^ m :=
      pow_lt_pow_left₀ (by
        have : (n : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
        linarith) (by positivity) (by omega)
    have hpos : 0 ≤ ((n : ℝ) + 5 / 4) ^ m / ((s + 1 : ℝ) ^ m - ((n : ℝ) + 5 / 4) ^ m) :=
      div_nonneg (by positivity) (sub_pos.mpr hgt).le
    rw [Real.norm_of_nonneg hpos, norm_div, Complex.norm_of_nonneg (by positivity)]
    have hcast : (s + 1 : ℂ) ^ m - ((((n : ℝ) + 5 / 4) ^ m : ℝ) : ℂ) =
        (((s + 1 : ℝ) ^ m - ((n : ℝ) + 5 / 4) ^ m : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_of_nonneg (sub_pos.mpr hgt).le]
  have hball_mem : Metric.ball (n + 1 : ℂ) (1 / 4) ∈ 𝓝[≠] (n + 1 : ℂ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num))
  have hball_bounds : ∀ z ∈ Metric.ball (n + 1 : ℂ) (1 / 4),
      (n : ℝ) + 3 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ (n : ℝ) + 5 / 4 := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hnorm_n : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
      rw [show (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by positivity)]
      push_cast; rfl
    have h1 := norm_sub_norm_le (n + 1 : ℂ) z
    have h2 := norm_sub_norm_le z (n + 1 : ℂ)
    rw [norm_sub_rev] at h1
    constructor <;> linarith
  have hbound_ev : ∀ᶠ z in 𝓝[≠] (n + 1 : ℂ), ∀ s : ℕ, ‖h z s‖ ≤ bound s := by
    filter_upwards [hball_mem] with z hz s
    obtain ⟨hlo, hhi⟩ := hball_bounds z hz
    simp only [h, bound]
    split_ifs with h1 h2
    · simp
    · have hsle : (s + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h2
      have hden_pos : 0 < ((n : ℝ) + 3 / 4) ^ m - (n : ℝ) ^ m :=
        sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega))
      have hden_ge : ((n : ℝ) + 3 / 4) ^ m - (n : ℝ) ^ m ≤ ‖(s + 1 : ℂ) ^ m - z ^ m‖ := by
        have htri := norm_sub_norm_le (z ^ m) ((s + 1 : ℂ) ^ m)
        have hsnorm : ‖(s + 1 : ℂ) ^ m‖ = (s + 1 : ℝ) ^ m := by
          rw [norm_pow, show (s + 1 : ℂ) = (((s + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_of_nonneg (by positivity)]
          push_cast; rfl
        rw [norm_sub_rev, norm_pow, hsnorm] at htri
        have hzm : ((n : ℝ) + 3 / 4) ^ m ≤ ‖z‖ ^ m := pow_le_pow_left₀ (by positivity) hlo m
        have hsm : (s + 1 : ℝ) ^ m ≤ (n : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hsle m
        linarith
      rw [norm_div, norm_pow]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg z) hhi m) hden_pos hden_ge
    · have hsgt : (n : ℝ) + 2 ≤ (s + 1 : ℝ) := by
        have : n + 1 ≤ s := by omega
        have : (n : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast this
        linarith
      have hden_pos : 0 < (s + 1 : ℝ) ^ m - ((n : ℝ) + 5 / 4) ^ m :=
        sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega))
      have hden_ge : (s + 1 : ℝ) ^ m - ((n : ℝ) + 5 / 4) ^ m ≤ ‖(s + 1 : ℂ) ^ m - z ^ m‖ := by
        have htri := norm_sub_norm_le ((s + 1 : ℂ) ^ m) (z ^ m)
        rw [norm_pow, norm_pow,
          show (s + 1 : ℂ) = (((s + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg (by positivity)] at htri
        have hzm : ‖z‖ ^ m ≤ ((n : ℝ) + 5 / 4) ^ m := pow_le_pow_left₀ (norm_nonneg z) hhi m
        push_cast at htri; linarith
      rw [norm_div, norm_pow]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg z) hhi m) hden_pos hden_ge
  have hpt : ∀ s : ℕ, Tendsto (fun z ↦ h z s) (𝓝[≠] (n + 1 : ℂ)) (𝓝 (h (n + 1 : ℂ) s)) := by
    intro s
    by_cases hs : s = n
    · simp only [h, hs, ↓reduceIte]; exact tendsto_const_nhds
    · simp only [h, hs, ↓reduceIte]
      have hne : (s + 1 : ℂ) ^ m - (n + 1 : ℂ) ^ m ≠ 0 := by
        intro heq
        have hnat : (s + 1) ^ m = (n + 1) ^ m := by exact_mod_cast sub_eq_zero.mp heq
        have := Nat.pow_left_injective (by omega : m ≠ 0) hnat; omega
      have hc : ContinuousAt (fun z : ℂ ↦ z ^ m / ((s + 1 : ℂ) ^ m - z ^ m)) (n + 1 : ℂ) :=
        (continuousAt_id.pow m).div (continuousAt_const.sub (continuousAt_id.pow m)) hne
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have htprod_lim :
      Tendsto (fun z ↦ ∏' s : ℕ, g z s) (𝓝[≠] (n + 1 : ℂ)) (𝓝 (∏' s : ℕ, g (n + 1 : ℂ) s)) :=
    tendsto_tprod_one_add_of_dominated_convergence hbound_sum hpt hbound_ev
  have hmult_n : Multipliable (g (n + 1 : ℂ)) := by
    have hsum_h : Summable (h (n + 1 : ℂ)) := by
      refine (summable_norm_div_pow_sub hm ((n + 1 : ℂ) ^ m)).of_norm_bounded fun s ↦ ?_
      simp only [h]; split_ifs with hsn
      · rw [norm_zero]; exact norm_nonneg _
      · exact le_rfl
    exact Complex.multipliable_one_add_of_summable hsum_h
  have htrunc_lim : Tendsto (fun N : ℕ ↦ phiLambdaTrunc m N n) atTop
      (𝓝 (-(1 / (m : ℂ)) * ∏' s : ℕ, g (n + 1 : ℂ) s)) := by
    have hprod_nat := hmult_n.hasProd.tendsto_prod_nat.const_mul (-(1 / (m : ℂ)))
    refine hprod_nat.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
    rw [phiLambdaTrunc]; congr 1
    have hn_mem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_succ_le hN)
    rw [← Finset.mul_prod_erase (Finset.range N) (g (n + 1 : ℂ)) hn_mem]
    have hgn : g (n + 1 : ℂ) n = 1 := by simp [g, h]
    rw [hgn, one_mul]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hsn : s ≠ n := Finset.ne_of_mem_erase hs
    have hden : (s + 1 : ℂ) ^ m - (n + 1 : ℂ) ^ m ≠ 0 := by
      intro heq
      have hnat : (s + 1) ^ m = (n + 1) ^ m := by exact_mod_cast sub_eq_zero.mp heq
      have := Nat.pow_left_injective (by omega : m ≠ 0) hnat; omega
    simp only [g, h, hsn, ↓reduceIte]; field_simp [hden]; ring
  have hfactor : ∀ z : ℂ,
      (n + 1 : ℂ) ^ m - z ^ m =
        ((n + 1 : ℂ) - z) * ∑ k ∈ Finset.range m, (n + 1 : ℂ) ^ k * z ^ (m - 1 - k) := fun z ↦ by
    rw [mul_comm, geom_sum₂_mul (n + 1 : ℂ) z m]
  have hsum_lim :
      Tendsto (fun z : ℂ ↦ ∑ k ∈ Finset.range m, (n + 1 : ℂ) ^ k * z ^ (m - 1 - k))
        (𝓝[≠] (n + 1 : ℂ)) (𝓝 ((m : ℂ) * (n + 1 : ℂ) ^ (m - 1))) := by
    have hc : Continuous (fun z : ℂ ↦ ∑ k ∈ Finset.range m, (n + 1 : ℂ) ^ k * z ^ (m - 1 - k)) := by
      fun_prop
    have hval : ∑ k ∈ Finset.range m, (n + 1 : ℂ) ^ k * (n + 1 : ℂ) ^ (m - 1 - k) =
        (m : ℂ) * (n + 1 : ℂ) ^ (m - 1) := by
      have hcon : ∀ k ∈ Finset.range m,
          (n + 1 : ℂ) ^ k * (n + 1 : ℂ) ^ (m - 1 - k) = (n + 1 : ℂ) ^ (m - 1) := by
        intro k hk
        rw [← pow_add, show k + (m - 1 - k) = m - 1 by have := Finset.mem_range.mp hk; omega]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hval]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_ne_ev : ∀ᶠ z in 𝓝[≠] (n + 1 : ℂ),
      ∑ k ∈ Finset.range m, (n + 1 : ℂ) ^ k * z ^ (m - 1 - k) ≠ 0 := by
    have hne0 : (m : ℂ) * (n + 1 : ℂ) ^ (m - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n))
    exact hsum_lim.eventually_ne hne0
  have hgamma_prod_lim :
      Tendsto (fun z : ℂ ↦ ∏ j ∈ Finset.Ico 1 m, Complex.Gamma (1 - omegaRoot m ^ j * z))
        (𝓝[≠] (n + 1 : ℂ))
        (𝓝 (∏ j ∈ Finset.Ico 1 m, Complex.Gamma (1 - omegaRoot m ^ j * (n + 1 : ℂ)))) := by
    refine tendsto_finset_prod_complex _ fun j hj ↦ ?_
    obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
    have ha := Complex.analyticAt_Gamma (one_sub_omegaRoot_mul_nat_ne_neg_nat hj1 hjm n)
    have hlin : ContinuousAt (fun z : ℂ ↦ 1 - omegaRoot m ^ j * z) (n + 1 : ℂ) := by fun_prop
    exact ha.continuousAt.tendsto.comp (hlin.tendsto.mono_left nhdsWithin_le_nhds)
  have hrhs_lim :
      Tendsto (fun z : ℂ ↦
          -((n + 1 : ℂ) ^ m - z ^ m) / ((m : ℂ) * (n + 1 : ℂ) ^ m) *
            ∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m ^ j * z))
        (𝓝[≠] (n + 1 : ℂ)) (𝓝 (phiResidue m n)) := by
    have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hpiece1 :
        Tendsto (fun z : ℂ ↦
            -(∑ k ∈ Finset.range m, (n + 1 : ℂ) ^ k * z ^ (m - 1 - k)) /
              ((m : ℂ) * (n + 1 : ℂ) ^ m))
          (𝓝[≠] (n + 1 : ℂ)) (𝓝 (-1 / (n + 1 : ℂ))) := by
      have h := (hsum_lim.neg).div_const ((m : ℂ) * (n + 1 : ℂ) ^ m)
      have hval : -((m : ℂ) * (n + 1 : ℂ) ^ (m - 1)) / ((m : ℂ) * (n + 1 : ℂ) ^ m) =
          -1 / (n + 1 : ℂ) := by
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn0 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hpow : (n + 1 : ℂ) ^ m = (n + 1 : ℂ) * (n + 1 : ℂ) ^ (m - 1) := by
          rw [← pow_succ', show m - 1 + 1 = m by omega]
        rw [hpow]
        have hpm : (n + 1 : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hn0
        field_simp [hm0, hn0, hpm]
      rwa [hval] at h
    have hprod_all := (hpiece1.mul (tendsto_sub_mul_Gamma_one_sub n)).mul hgamma_prod_lim
    have hval_lim : (-1 / (n + 1 : ℂ)) * ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
        ∏ j ∈ Finset.Ico 1 m, Complex.Gamma (1 - omegaRoot m ^ j * (n + 1 : ℂ)) =
        phiResidue m n := by
      rw [phiResidue_def]
      change (-1 / (n + 1 : ℂ)) * ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
        ∏ j ∈ Finset.Ico 1 m, Complex.Gamma (1 - omegaRoot m ^ j * (n + 1 : ℂ)) =
        (-1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) *
          ∏ j ∈ Finset.Ico 1 m, Complex.Gamma (1 - omegaRoot m ^ j * (n + 1 : ℂ))
      congr 1
      have hfac : ((n + 1).factorial : ℂ) = (n + 1 : ℂ) * (n.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ n
      rw [hfac, pow_succ', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [hval_lim] at hprod_all
    refine hprod_all.congr fun z ↦ ?_
    conv_rhs => rw [hsplit, Finset.prod_insert (by simp), pow_zero, one_mul]
    rw [hfactor z]; ring
  have heq_ev : ∀ᶠ z in 𝓝[≠] (n + 1 : ℂ),
      -(1 / (m : ℂ)) * ∏' s : ℕ, g z s =
        -((n + 1 : ℂ) ^ m - z ^ m) / ((m : ℂ) * (n + 1 : ℂ) ^ m) *
          ∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m ^ j * z) := by
    filter_upwards [hball_mem, hsum_ne_ev, self_mem_nhdsWithin] with z hzball hsum_ne hz_ne
    obtain ⟨hlo, hhi⟩ := hball_bounds z hzball
    have hz_all : ∀ s : ℕ, z ^ m ≠ (s + 1 : ℂ) ^ m := fun s ↦ by
      by_cases hsn : s = n
      · subst s; intro heq
        have hzero : (n + 1 : ℂ) ^ m - z ^ m = 0 := sub_eq_zero.mpr heq.symm
        rw [hfactor z] at hzero
        rcases mul_eq_zero.mp hzero with h1 | h2
        · exact hz_ne (sub_eq_zero.mp h1).symm
        · exact hsum_ne h2
      · intro heq
        have hnorm := congrArg norm heq
        rw [norm_pow, norm_pow,
          show (s + 1 : ℂ) = (((s + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg (by positivity)] at hnorm
        have hnorm' : ‖z‖ = (s + 1 : ℝ) := by
          have := (pow_left_inj₀ (norm_nonneg z) (by positivity) (by omega : m ≠ 0)).mp hnorm
          push_cast at this; exact this
        rcases lt_or_gt_of_ne hsn with hlt | hgt
        · have : (s + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        · have : (n : ℝ) + 2 ≤ (s + 1 : ℝ) := by
            have : n + 1 ≤ s := by omega
            have : (n : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast this
            linarith
          linarith
    have hphi := hasProd_phiProd_eq_prod_Gamma hm hz_all
    change HasProd (fun s : ℕ ↦ (s + 1 : ℂ) ^ m / ((s + 1 : ℂ) ^ m - z ^ m))
      (∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m ^ j * z)) at hphi
    have hmult_gz : Multipliable (g z) := by
      have hsum_hz : Summable (h z) := by
        refine (summable_norm_div_pow_sub hm (z ^ m)).of_norm_bounded fun s ↦ ?_
        simp only [h]; split_ifs with hsn
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl
      exact Complex.multipliable_one_add_of_summable hsum_hz
    have hsingle : HasProd (fun s : ℕ ↦
        if s = n then (n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m) else 1)
        ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) := hasProd_ite_eq n _
    have hprod_mul := hsingle.mul hmult_gz.hasProd
    have hprod_eq : (fun s : ℕ ↦ (s + 1 : ℂ) ^ m / ((s + 1 : ℂ) ^ m - z ^ m)) =
        (fun s : ℕ ↦ (if s = n then (n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m) else 1) *
          g z s) := by
      ext s; by_cases hsn : s = n
      · subst s; simp [g, h]
      · have hden : (s + 1 : ℂ) ^ m - z ^ m ≠ 0 := sub_ne_zero.mpr (hz_all s).symm
        simp only [hsn, ↓reduceIte, one_mul, g, h]; field_simp [hden]; ring
    have hphi_split :
        ∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m ^ j * z) =
          ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) * ∏' s : ℕ, g z s :=
      hphi.unique (hprod_eq ▸ hprod_mul)
    rw [hphi_split]
    have hn0 : (n + 1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast Nat.succ_ne_zero n)
    have hden : (n + 1 : ℂ) ^ m - z ^ m ≠ 0 := sub_ne_zero.mpr (hz_all n).symm
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0, hden, hm0]
  have hid : -(1 / (m : ℂ)) * ∏' s : ℕ, g (n + 1 : ℂ) s = phiResidue m n :=
    tendsto_nhds_unique ((htprod_lim.const_mul (-(1 / (m : ℂ)))).congr' heq_ev) hrhs_lim
  rwa [hid] at htrunc_lim

/-- Uniform bound $\|\lambda_n\| \le 1$ on the partial fraction residues of $\Phi_m(z)$ for all
$m \ge 2$ and $n \in \mathbb{N}$. -/
theorem norm_phiResidue_le_one {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ‖phiResidue m n‖ ≤ 1 := by
  refine le_of_tendsto (tendsto_phiLambdaTrunc hm n).norm ?_
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
  exact norm_phiLambdaTrunc_le_one hm (by omega)

/-- `HasSum` partial fraction expansion of $\Phi_m(z) - 1$: for $m \ge 2$ and
$z^m \notin \{1^m, 2^m, \dots\}$,
$$\sum_{n=1}^{\infty} \frac{m (-1)^n \prod_{j=1}^{m-1} \Gamma(1 - \omega_m^j n)}{n!}
  \frac{z^m}{z^m - n^m} = \Phi_m(z) - 1,$$
where $\omega_m = e^{2\pi i / m}$. -/
theorem hasSum_phiProd_sub_one {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ∀ n : ℕ, z ^ m ≠ (n + 1 : ℂ) ^ m) :
    HasSum
      (fun n : ℕ ↦ (m : ℂ) * (-1 : ℂ) ^ (n + 1) *
        (∏ j ∈ Finset.Ico 1 m,
          Complex.Gamma
            (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * (n + 1 : ℂ))) /
          ((n + 1).factorial : ℂ) * (z ^ m / (z ^ m - (n + 1 : ℂ) ^ m)))
      (phiProd m z - 1) := by
  let F : ℕ → ℕ → ℂ := fun N n ↦
    if n < N then (m : ℂ) * phiLambdaTrunc m N n * (z ^ m / (z ^ m - (n + 1 : ℂ) ^ m)) else 0
  let G : ℕ → ℂ := fun n ↦ (m : ℂ) * phiResidue m n * (z ^ m / (z ^ m - (n + 1 : ℂ) ^ m))
  let bound : ℕ → ℝ := fun n ↦ (m : ℝ) * ‖z ^ m / ((n + 1 : ℂ) ^ m - z ^ m)‖
  have hbound_sum : Summable bound := (summable_norm_div_pow_sub hm (z ^ m)).mul_left (m : ℝ)
  have hpt : ∀ n : ℕ, Tendsto (fun N ↦ F N n) atTop (𝓝 (G n)) := fun n ↦ by
    have hlim := ((tendsto_phiLambdaTrunc hm n).const_mul (m : ℂ)).mul_const
      (z ^ m / (z ^ m - (n + 1 : ℂ) ^ m))
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
    simp [F, show n < N by omega]
  have hbd : ∀ᶠ N in atTop, ∀ n : ℕ, ‖F N n‖ ≤ bound n :=
    Filter.Eventually.of_forall fun N n ↦ by
      simp only [F, bound]; split_ifs with hlt
      · rw [norm_mul, norm_mul, show (m : ℂ) = ((m : ℝ) : ℂ) by rfl,
          Complex.norm_of_nonneg (by positivity), norm_div, norm_div, norm_sub_rev]
        have hlam := norm_phiLambdaTrunc_le_one hm hlt
        calc (m : ℝ) * ‖phiLambdaTrunc m N n‖ * (‖z ^ m‖ / ‖(n + 1 : ℂ) ^ m - z ^ m‖)
              ≤ (m : ℝ) * 1 * (‖z ^ m‖ / ‖(n + 1 : ℂ) ^ m - z ^ m‖) := by gcongr
          _ = (m : ℝ) * (‖z ^ m‖ / ‖(n + 1 : ℂ) ^ m - z ^ m‖) := by ring
      · rw [norm_zero]; positivity
  have htannery := tendsto_tsum_of_dominated_convergence hbound_sum hpt hbd
  have htsum_F : ∀ N : ℕ, ∑' n : ℕ, F N n =
      (∏ n ∈ Finset.range N, ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m))) - 1 := fun N ↦ by
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by
      simp only [F, Finset.mem_range.not.mp hn, ↓reduceIte])]
    have hsum_eq : ∑ n ∈ Finset.range N, F N n =
        ∑ n ∈ Finset.range N,
          (m : ℂ) * phiLambdaTrunc m N n * (z ^ m / (z ^ m - (n + 1 : ℂ) ^ m)) :=
      Finset.sum_congr rfl fun n hn ↦ by simp [F, Finset.mem_range.mp hn]
    rw [hsum_eq, phiProd_trunc_eq_one_add_sum hm N (fun n _ ↦ hz n), add_sub_cancel_left]
  have hphi_lim : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, F N n) atTop (𝓝 (phiProd m z - 1)) := by
    simp_rw [htsum_F]
    have hp := (hasProd_phiProd_eq_prod_Gamma hm hz).tendsto_prod_nat.sub_const 1
    rwa [← phiProd_eq_prod_Gamma hm hz] at hp
  have hsum_G : Summable G := by
    refine hbound_sum.of_norm_bounded fun n ↦ ?_
    simp only [G, bound]
    rw [norm_mul, norm_mul, show (m : ℂ) = ((m : ℝ) : ℂ) by rfl,
      Complex.norm_of_nonneg (by positivity), norm_div, norm_div, norm_sub_rev]
    calc (m : ℝ) * ‖phiResidue m n‖ * (‖z ^ m‖ / ‖(n + 1 : ℂ) ^ m - z ^ m‖)
          ≤ (m : ℝ) * 1 * (‖z ^ m‖ / ‖(n + 1 : ℂ) ^ m - z ^ m‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_phiResidue_le_one hm n) (by positivity))
          (by positivity)
      _ = (m : ℝ) * (‖z ^ m‖ / ‖(n + 1 : ℂ) ^ m - z ^ m‖) := by ring
  have heq : ∑' n : ℕ, G n = phiProd m z - 1 := tendsto_nhds_unique htannery hphi_lim
  have hG_eq : G = fun n : ℕ ↦ (m : ℂ) * (-1 : ℂ) ^ (n + 1) *
      (∏ j ∈ Finset.Ico 1 m,
        Complex.Gamma
          (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * (n + 1 : ℂ))) /
        ((n + 1).factorial : ℂ) * (z ^ m / (z ^ m - (n + 1 : ℂ) ^ m)) := by
    ext n; simp only [G, phiResidue_def]; ring
  rw [← hG_eq, ← heq]; exact hsum_G.hasSum

/-- Partial fraction expansion of $\Phi_m(z)$: for $m \ge 2$ and
$z^m \notin \{1^m, 2^m, \dots\}$,
$$\Phi_m(z) = 1 + \sum_{n=1}^{\infty}
  \frac{m (-1)^n \prod_{j=1}^{m-1} \Gamma(1 - \omega_m^j n)}{n!} \frac{z^m}{z^m - n^m},$$
where $\omega_m = e^{2\pi i / m}$. -/
theorem phiProd_eq_one_add_tsum {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ∀ n : ℕ, z ^ m ≠ (n + 1 : ℂ) ^ m) :
    phiProd m z = 1 + ∑' n : ℕ, (m : ℂ) * (-1 : ℂ) ^ (n + 1) *
      (∏ j ∈ Finset.Ico 1 m,
        Complex.Gamma
          (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * (n + 1 : ℂ))) /
        ((n + 1).factorial : ℂ) * (z ^ m / (z ^ m - (n + 1 : ℂ) ^ m)) := by
  rw [(hasSum_phiProd_sub_one hm hz).tsum_eq, add_sub_cancel]

end

end Complex

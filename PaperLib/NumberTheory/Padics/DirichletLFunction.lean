module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import PaperLib.NumberTheory.Padics.TeichmullerCharacter
public import PaperLib.NumberTheory.Padics.TeichmullerPower
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# The Kubota–Leopoldt $p$-adic $L$-function

This module establishes the `p`-adic norm bounds for Bernoulli numbers via the von Staudt–Clausen
theorem, Raabe's multiplication theorem for Bernoulli polynomials, integer powers of the
Teichmüller Dirichlet character, and the Kubota–Leopoldt `p`-adic `L`-function `L_p(s, χ)` on
the open disc `‖s‖ < q p^(-1/(p-1))` in `ℂ_[p]` via Washington's explicit series (Theorem 5.11).

## Main definitions

* `PadicComplex.teichmullerPow`: integer powers `ω^k` of the Teichmüller Dirichlet character.
* `PadicComplex.padicLFunctionNumer`: the analytic numerator `(s - 1) L_p(s, χ)` at level `F`.
* `PadicComplex.padicLFunctionAt`: Washington's explicit formula for `L_p(s, χ)` at level `F`.
* `PadicComplex.padicLFunction`: the canonical `p`-adic `L`-function `L_p(s, χ)`.
* `PadicComplex.padicZetaBranch`: the `p`-adic zeta branch `ζ_{p, i}(s) = L_p(s, ω^{1 - i})`.

## Main results

* `PadicComplex.norm_bernoulli_le`: `‖(bernoulli j : ℂ_[p])‖ ≤ p` for all `j : ℕ`.
* `PadicComplex.norm_bernoulli_even_eq_prime`, `PadicComplex.norm_bernoulli_even_le_one`:
  sharp von Staudt–Clausen norm characterization for even Bernoulli numbers `B_{2k}`.
* `PadicComplex.bernoulli_mul_eq`: Raabe's multiplication theorem for Bernoulli polynomials.
* `PadicComplex.padicLFunction_eq_at`: independence of the auxiliary modulus `F` (Washington
  Theorem 5.11).
* `PadicComplex.padicLFunction_one_sub_natCast_succ`: interpolation at negative integers `1 - n`.
* `PadicComplex.padicLFunction_eq_zero_of_odd`: `L_p(s, χ) = 0` for odd Dirichlet characters `χ`.
-/

@[expose] public section

namespace PadicComplex

open scoped BigOperators Topology
open Filter

variable {p : ℕ}

/-! ### Private `p`-adic norm helpers -/

private theorem norm_intCast_le_one_aux [Fact p.Prime] (m : ℤ) :
    ‖(m : ℂ_[p])‖ ≤ 1 := by
  have hcast : (m : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (m : ℚ_[p]) := by rw [map_intCast]
  rw [hcast, norm_algebraMap']
  exact Padic.norm_int_le_one m

private theorem norm_natCast_le_one_aux [Fact p.Prime] (n : ℕ) :
    ‖(n : ℂ_[p])‖ ≤ 1 := by
  simpa using norm_intCast_le_one_aux (p := p) (n : ℤ)

private theorem norm_natCast_eq_one_of_not_dvd [hp : Fact p.Prime] {n : ℕ} (hn : ¬ p ∣ n) :
    ‖(n : ℂ_[p])‖ = 1 := by
  have hne : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have hcast : (n : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (n : ℚ_[p]) := by rw [map_natCast]
  rw [hcast, norm_algebraMap', Padic.norm_natCast_eq_zpow hne]
  have hv : padicValNat p n = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hn
  simp [hv]

private theorem norm_finset_sum_le_of_forall_le [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℂ_[p]) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private theorem norm_sub_le_max_aux [Fact p.Prime] (x y : ℂ_[p]) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private theorem norm_sub_eq_of_lt [Fact p.Prime] {x y : ℂ_[p]} (h : ‖y‖ < ‖x‖) :
    ‖x - y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (norm_sub_le_max_aux x y).trans (max_le le_rfl h.le)
  · have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
      simpa [sub_add_cancel] using IsUltrametricDist.norm_add_le_max (x - y) y
    rcases le_max_iff.mp h1 with hle | hle
    · exact hle
    · linarith

/-! ### Bernoulli number `p`-adic norm bounds -/

/-- For a prime `p` and `k ≥ 1`, if `(p - 1) ∣ 2 * k`, then `‖(bernoulli (2 * k) : ℂ_[p])‖ = p`. -/
theorem norm_bernoulli_even_eq_prime [hp : Fact p.Prime] {k : ℕ} (hk : 0 < k)
    (hpk : p - 1 ∣ 2 * k) :
    ‖(bernoulli (2 * k) : ℂ_[p])‖ = (p : ℝ) := by
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen k
  set S : Finset ℕ := (Finset.range (2 * k + 2)).filter fun r ↦ r.Prime ∧ (r - 1) ∣ 2 * k
  have hp_mem : p ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp.out, hpk⟩
    have hle : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hpk
    omega
  have hm_cast : (bernoulli (2 * k) : ℂ_[p]) +
      ∑ r ∈ S, (1 : ℂ_[p]) / (r : ℂ_[p]) = (m : ℂ_[p]) := by
    have h1 := congrArg (Rat.cast (K := ℂ_[p])) hm
    simpa [S] using h1.symm
  have hsplit : ∑ r ∈ S, (1 : ℂ_[p]) / (r : ℂ_[p]) =
      (1 : ℂ_[p]) / (p : ℂ_[p]) + ∑ r ∈ S.erase p, (1 : ℂ_[p]) / (r : ℂ_[p]) :=
    (Finset.add_sum_erase S (fun r ↦ (1 : ℂ_[p]) / (r : ℂ_[p])) hp_mem).symm
  have hB : (bernoulli (2 * k) : ℂ_[p]) =
      -((1 : ℂ_[p]) / (p : ℂ_[p])) -
        (∑ r ∈ S.erase p, (1 : ℂ_[p]) / (r : ℂ_[p]) - (m : ℂ_[p])) := by
    rw [hsplit] at hm_cast
    linear_combination hm_cast
  have hnp : ‖-((1 : ℂ_[p]) / (p : ℂ_[p]))‖ = (p : ℝ) := by
    rw [norm_neg, norm_div, norm_one, PadicComplex.norm_p, one_div, inv_inv]
  have hrest : ‖∑ r ∈ S.erase p, (1 : ℂ_[p]) / (r : ℂ_[p]) - (m : ℂ_[p])‖ ≤ 1 := by
    refine (norm_sub_le_max_aux _ _).trans (max_le ?_ (norm_intCast_le_one_aux m))
    refine norm_finset_sum_le_of_forall_le _ _ zero_le_one fun r hr ↦ ?_
    have hrne : r ≠ p := (Finset.mem_erase.mp hr).1
    have hrp : r.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2.1
    have hndvd : ¬ p ∣ r := fun hdvd ↦ hrne ((hrp.eq_one_or_self_of_dvd p hdvd).resolve_left
      hp.out.ne_one).symm
    rw [norm_div, norm_one, norm_natCast_eq_one_of_not_dvd hndvd, div_one]
  have hlt : ‖∑ r ∈ S.erase p, (1 : ℂ_[p]) / (r : ℂ_[p]) - (m : ℂ_[p])‖ <
      ‖-((1 : ℂ_[p]) / (p : ℂ_[p]))‖ := by
    rw [hnp]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    linarith
  rw [hB, norm_sub_eq_of_lt hlt, hnp]

/-- For a prime `p` and `k : ℕ`, if `¬ (p - 1) ∣ 2 * k`, then
`‖(bernoulli (2 * k) : ℂ_[p])‖ ≤ 1`. -/
theorem norm_bernoulli_even_le_one [hp : Fact p.Prime] {k : ℕ}
    (hpk : ¬ (p - 1) ∣ 2 * k) :
    ‖(bernoulli (2 * k) : ℂ_[p])‖ ≤ 1 := by
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen k
  set S : Finset ℕ := (Finset.range (2 * k + 2)).filter fun r ↦ r.Prime ∧ (r - 1) ∣ 2 * k
  have hm_cast : (bernoulli (2 * k) : ℂ_[p]) +
      ∑ r ∈ S, (1 : ℂ_[p]) / (r : ℂ_[p]) = (m : ℂ_[p]) := by
    have h1 := congrArg (Rat.cast (K := ℂ_[p])) hm
    simpa [S] using h1.symm
  have hB : (bernoulli (2 * k) : ℂ_[p]) = (m : ℂ_[p]) - ∑ r ∈ S, (1 : ℂ_[p]) / (r : ℂ_[p]) := by
    linear_combination hm_cast
  rw [hB]
  refine (norm_sub_le_max_aux _ _).trans (max_le (norm_intCast_le_one_aux m) ?_)
  refine norm_finset_sum_le_of_forall_le _ _ zero_le_one fun r hr ↦ ?_
  have hrp : r.Prime := (Finset.mem_filter.mp hr).2.1
  have hrdvd : r - 1 ∣ 2 * k := (Finset.mem_filter.mp hr).2.2
  have hrne : r ≠ p := by rintro rfl; exact hpk hrdvd
  have hndvd : ¬ p ∣ r := fun hdvd ↦ hrne ((hrp.eq_one_or_self_of_dvd p hdvd).resolve_left
    hp.out.ne_one).symm
  rw [norm_div, norm_one, norm_natCast_eq_one_of_not_dvd hndvd, div_one]

/-- Every Bernoulli number satisfies `‖(bernoulli j : ℂ_[p])‖ ≤ p` in `ℂ_[p]`. -/
theorem norm_bernoulli_le [hp : Fact p.Prime] (j : ℕ) :
    ‖(bernoulli j : ℂ_[p])‖ ≤ (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  rcases j with _ | _ | j
  · rw [bernoulli_zero, Rat.cast_one, norm_one]
    exact hp1
  · rw [bernoulli_one]
    simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, norm_div, norm_neg,
      norm_one]
    by_cases hp2 : p = 2
    · subst hp2
      rw [show (2 : ℂ_[2]) = ((2 : ℕ) : ℂ_[2]) by norm_num, PadicComplex.norm_p, one_div, inv_inv]
    · have hndvd : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left
        hp.out.ne_one)
      rw [show (2 : ℂ_[p]) = ((2 : ℕ) : ℂ_[p]) by norm_num,
        norm_natCast_eq_one_of_not_dvd hndvd, div_one]
      exact hp1
  · rcases Nat.even_or_odd (j + 2) with ⟨k, hk⟩ | hodd
    · have hk2 : j + 2 = 2 * k := by omega
      have hkpos : 0 < k := by omega
      rw [hk2]
      by_cases hpk : p - 1 ∣ 2 * k
      · exact (norm_bernoulli_even_eq_prime hkpos hpk).le
      · exact (norm_bernoulli_even_le_one hpk).trans hp1
    · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp only [Rat.cast_zero, norm_zero]
      positivity

/-! ### Raabe's multiplication theorem for Bernoulli polynomials -/

private noncomputable def raabeDiffPoly (m n : ℕ) : Polynomial ℚ :=
  Polynomial.C ((m : ℚ) ^ n) *
      (∑ r ∈ Finset.range m,
        (Polynomial.bernoulli n).comp
          (Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (r : ℚ)))) -
    Polynomial.C (m : ℚ) * Polynomial.bernoulli n

private theorem derivative_raabeDiffPoly {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Polynomial.derivative (raabeDiffPoly m (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) * raabeDiffPoly m n := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold raabeDiffPoly
  rw [map_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    map_sum, Polynomial.derivative_bernoulli_add_one]
  have hC : ((n : Polynomial ℚ) + 1) = Polynomial.C ((n + 1 : ℕ) : ℚ) := by simp
  have hterm : ∀ r ∈ Finset.range m,
      Polynomial.derivative ((Polynomial.bernoulli (n + 1)).comp
        (Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (r : ℚ)))) =
      Polynomial.C ((m : ℚ)⁻¹) * Polynomial.C ((n + 1 : ℕ) : ℚ) *
        (Polynomial.bernoulli n).comp
          (Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (r : ℚ))) := by
    intro r _
    rw [Polynomial.derivative_comp, Polynomial.derivative_bernoulli_add_one, hC,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      map_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one,
      Polynomial.mul_comp, Polynomial.C_comp]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hC]
  have hpow : Polynomial.C ((m : ℚ) ^ (n + 1)) * Polynomial.C ((m : ℚ)⁻¹) =
      Polynomial.C ((m : ℚ) ^ n) := by
    rw [← map_mul, pow_succ, mul_assoc, mul_inv_cancel₀ hm0, mul_one]
  calc Polynomial.C ((m : ℚ) ^ (n + 1)) *
          (Polynomial.C ((m : ℚ)⁻¹) * Polynomial.C ((n + 1 : ℕ) : ℚ) *
            ∑ r ∈ Finset.range m, (Polynomial.bernoulli n).comp
              (Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (r : ℚ)))) -
        Polynomial.C (m : ℚ) * (Polynomial.C ((n + 1 : ℕ) : ℚ) * Polynomial.bernoulli n)
      = Polynomial.C ((n + 1 : ℕ) : ℚ) *
          ((Polynomial.C ((m : ℚ) ^ (n + 1)) * Polynomial.C ((m : ℚ)⁻¹)) *
            ∑ r ∈ Finset.range m, (Polynomial.bernoulli n).comp
              (Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (r : ℚ)))) -
        Polynomial.C ((n + 1 : ℕ) : ℚ) * (Polynomial.C (m : ℚ) * Polynomial.bernoulli n) := by
          ring
    _ = Polynomial.C ((n + 1 : ℕ) : ℚ) *
          (Polynomial.C ((m : ℚ) ^ n) *
            ∑ r ∈ Finset.range m, (Polynomial.bernoulli n).comp
              (Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (r : ℚ))) -
            Polynomial.C (m : ℚ) * Polynomial.bernoulli n) := by
          rw [hpow]; ring

private theorem raabeDiffPoly_eval_one_sub_zero {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 2 ≤ k) :
    (raabeDiffPoly m k).eval 1 - (raabeDiffPoly m k).eval 0 = 0 := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hB : (Polynomial.bernoulli k).eval 1 = (Polynomial.bernoulli k).eval 0 := by
    rw [Polynomial.bernoulli_eval_one, Polynomial.bernoulli_eval_zero,
      bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  have htele :
      (∑ r ∈ Finset.range m, (Polynomial.bernoulli k).eval ((m : ℚ)⁻¹ * (1 + (r : ℚ)))) -
        (∑ r ∈ Finset.range m, (Polynomial.bernoulli k).eval ((m : ℚ)⁻¹ * (0 + (r : ℚ)))) = 0 := by
    have hshift :
        (∑ r ∈ Finset.range m, (Polynomial.bernoulli k).eval ((m : ℚ)⁻¹ * (1 + (r : ℚ)))) =
        ∑ r ∈ Finset.range m, (Polynomial.bernoulli k).eval ((m : ℚ)⁻¹ * ((r + 1 : ℕ) : ℚ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1; push_cast; ring
    have hzero :
        (∑ r ∈ Finset.range m, (Polynomial.bernoulli k).eval ((m : ℚ)⁻¹ * (0 + (r : ℚ)))) =
        ∑ r ∈ Finset.range m, (Polynomial.bernoulli k).eval ((m : ℚ)⁻¹ * (r : ℚ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1; ring
    rw [hshift, hzero, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun r : ℕ ↦ (Polynomial.bernoulli k).eval ((m : ℚ)⁻¹ * (r : ℚ))) m]
    rw [inv_mul_cancel₀ hm0, Nat.cast_zero, mul_zero, hB, sub_self]
  unfold raabeDiffPoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  linear_combination (m : ℚ) ^ k * htele - (m : ℚ) * hB

private theorem raabeDiffPoly_eq_zero {m : ℕ} (hm : 0 < m) (n : ℕ) :
    raabeDiffPoly m n = 0 := by
  induction n with
  | zero =>
    unfold raabeDiffPoly
    simp [Polynomial.bernoulli_zero]
  | succ n ih =>
    have hd : Polynomial.derivative (raabeDiffPoly m (n + 1)) = 0 := by
      rw [derivative_raabeDiffPoly hm n, ih, mul_zero]
    set c : ℚ := (raabeDiffPoly m (n + 1)).coeff 0
    have hconst : raabeDiffPoly m (n + 1) = Polynomial.C c :=
      Polynomial.eq_C_of_derivative_eq_zero hd
    have hd2 : Polynomial.derivative (raabeDiffPoly m (n + 2) -
        Polynomial.C (((n + 2 : ℕ) : ℚ) * c) * Polynomial.X) = 0 := by
      rw [map_sub, derivative_raabeDiffPoly hm (n + 1), hconst,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one, ← map_mul, sub_self]
    have hconst2 := Polynomial.eq_C_of_derivative_eq_zero hd2
    have hev1 := congrArg (Polynomial.eval 1) hconst2
    have hev0 := congrArg (Polynomial.eval 0) hconst2
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one, mul_zero, sub_zero] at hev1 hev0
    have hdiff := raabeDiffPoly_eval_one_sub_zero hm (k := n + 2) (by omega)
    have hc0 : ((n + 2 : ℕ) : ℚ) * c = 0 := by linarith
    have hne : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hc : c = 0 := (mul_eq_zero.mp hc0).resolve_left hne
    rw [hconst, hc, map_zero]

/-- **Raabe's multiplication theorem** for Bernoulli polynomials: for any `n : ℕ`, `m > 0`, and
`x : ℚ`, `m^n ∑_{r=0}^{m-1} B_n((x + r) / m) = m * B_n(x)`. -/
theorem bernoulli_mul_eq (n m : ℕ) (hm : 0 < m) (x : ℚ) :
    (m : ℚ) ^ n * ∑ r ∈ Finset.range m, (Polynomial.bernoulli n).eval ((x + (r : ℚ)) / m) =
      (m : ℚ) * (Polynomial.bernoulli n).eval x := by
  have hev := congrArg (Polynomial.eval x) (raabeDiffPoly_eq_zero hm n)
  unfold raabeDiffPoly at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_zero,
    sub_eq_zero] at hev
  simpa only [div_eq_inv_mul] using hev

/-! ### Integer powers of the Teichmüller Dirichlet character -/

/-- Integer power `ω^k` of the Teichmüller Dirichlet character of modulus
`teichmullerConductor p`. Since `ω` has order `φ(q)` (`p - 1` for odd `p`, `2` for `p = 2`),
this reduces `k` modulo `φ(q)`. -/
noncomputable def teichmullerPow (p : ℕ) [Fact p.Prime] (k : ℤ) :
    DirichletCharacter ℂ_[p] (teichmullerConductor p) :=
  (teichmullerDirichletChar p) ^ (Int.toNat (k % (Nat.totient (teichmullerConductor p) : ℤ)))

theorem teichmullerPow_def [Fact p.Prime] (k : ℤ) :
    teichmullerPow p k =
      (teichmullerDirichletChar p) ^
        (Int.toNat (k % (Nat.totient (teichmullerConductor p) : ℤ))) := by
  rfl

private theorem totient_teichmullerConductor_pos [hp : Fact p.Prime] :
    0 < Nat.totient (teichmullerConductor p) :=
  Nat.totient_pos.mpr teichmullerConductor_pos

private theorem teichmullerDirichletChar_pow_totient [hp : Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p))) ^
      Nat.totient (teichmullerConductor p) = 1 := by
  have : NeZero (teichmullerConductor p) := ⟨teichmullerConductor_ne_zero⟩
  have hcop : Nat.Coprime a.natAbs (teichmullerConductor p) := by
    by_cases hp2 : p = 2
    · subst hp2
      rw [teichmullerConductor_two]
      have h2 : ¬ 2 ∣ a.natAbs := fun h ↦ ha (Int.natCast_dvd.mpr h)
      exact (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm).pow_right 2
    · rw [teichmullerConductor_of_ne_two hp2]
      have hp' : ¬ p ∣ a.natAbs := fun h ↦ ha (Int.natCast_dvd.mpr h)
      exact ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hp').symm
  have hu : IsUnit (a : ZMod (teichmullerConductor p)) := by
    have hunit : IsUnit ((a.natAbs : ℕ) : ZMod (teichmullerConductor p)) :=
      (ZMod.isUnit_iff_coprime a.natAbs (teichmullerConductor p)).mpr hcop
    cases Int.natAbs_eq a with
    | inl h =>
      have : (a : ZMod (teichmullerConductor p)) = (a.natAbs : ZMod (teichmullerConductor p)) := by
        simpa using congrArg (Int.cast (R := ZMod (teichmullerConductor p))) h
      rwa [this]
    | inr h =>
      have : (a : ZMod (teichmullerConductor p)) = -(a.natAbs : ZMod (teichmullerConductor p)) := by
        simpa using congrArg (Int.cast (R := ZMod (teichmullerConductor p))) h
      rw [this]
      exact hunit.neg
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq, ← map_pow, ← Units.val_pow_eq_pow_val]
  have hcard : Fintype.card (ZMod (teichmullerConductor p))ˣ =
      Nat.totient (teichmullerConductor p) := ZMod.card_units_eq_totient (teichmullerConductor p)
  rw [← hcard, pow_card_eq_one, Units.val_one, map_one]

/-- On integers `a` not divisible by `p`, `(ω^k)(a) = (ω(a))^k` in `ℂ_[p]`. -/
theorem teichmullerPow_apply_intCast [hp : Fact p.Prime] (k : ℤ) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    teichmullerPow p k (a : ZMod (teichmullerConductor p)) =
      (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p))) ^ k := by
  set φ : ℕ := Nat.totient (teichmullerConductor p)
  have hφ_pos : (0 : ℤ) < (φ : ℤ) := Nat.cast_pos.mpr totient_teichmullerConductor_pos
  set r : ℤ := k % (φ : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg k hφ_pos.ne'
  set d : ℤ := k / (φ : ℤ)
  have hdiv : k = (φ : ℤ) * d + r := by
    have := Int.emod_add_mul_ediv k (φ : ℤ)
    linarith
  have hω_ne : teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)) ≠ 0 :=
    teichmullerDirichletChar_ne_zero ha
  have hu : IsUnit (a : ZMod (teichmullerConductor p)) := by
    by_contra hnu
    exact hω_ne (MulChar.map_nonunit _ hnu)
  have hω_pow : (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p))) ^ φ = 1 :=
    teichmullerDirichletChar_pow_totient ha
  have hpow_apply : ∀ n : ℕ,
      ((teichmullerDirichletChar p) ^ n) (a : ZMod (teichmullerConductor p)) =
        (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p))) ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, MulChar.one_apply hu]
    | succ n ih => rw [pow_succ, pow_succ, MulChar.mul_apply, ih]
  rw [teichmullerPow_def, hpow_apply]
  have hrt : ((Int.toNat r : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  rw [← zpow_natCast, hrt, hdiv, zpow_add₀ hω_ne, zpow_mul, zpow_natCast, hω_pow, one_zpow, one_mul]

/-- The power `ω^k` of the Teichmüller character is even if and only if `k` is even. -/
@[simp]
theorem teichmullerPow_even_iff [hp : Fact p.Prime] (k : ℤ) :
    (teichmullerPow p k).Even ↔ Even k := by
  rw [DirichletCharacter.Even]
  have hndvd : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := by simpa using h.neg_right
    have h2 : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact hp.out.not_dvd_one h2
  have hval : teichmullerPow p k (-1 : ZMod (teichmullerConductor p)) = (-1 : ℂ_[p]) ^ k := by
    have h1 := teichmullerPow_apply_intCast k hndvd
    rw [Int.cast_neg, Int.cast_one] at h1
    rw [h1, teichmullerDirichletChar_odd]
  rw [hval]
  constructor
  · intro h
    rcases Int.even_or_odd k with he | ho
    · exact he
    · rw [ho.neg_one_zpow] at h
      exfalso
      have : (2 : ℂ_[p]) = 0 := by linear_combination -h
      exact two_ne_zero this
  · intro he
    exact he.neg_one_zpow

/-- The power `ω^k` of the Teichmüller character is odd if and only if `k` is odd. -/
@[simp]
theorem teichmullerPow_odd_iff [hp : Fact p.Prime] (k : ℤ) :
    (teichmullerPow p k).Odd ↔ Odd k := by
  rw [DirichletCharacter.Odd]
  have hndvd : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := by simpa using h.neg_right
    have h2 : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact hp.out.not_dvd_one h2
  have hval : teichmullerPow p k (-1 : ZMod (teichmullerConductor p)) = (-1 : ℂ_[p]) ^ k := by
    have h1 := teichmullerPow_apply_intCast k hndvd
    rw [Int.cast_neg, Int.cast_one] at h1
    rw [h1, teichmullerDirichletChar_odd]
  rw [hval]
  constructor
  · intro h
    rcases Int.even_or_odd k with he | ho
    · rw [he.neg_one_zpow] at h
      exfalso
      have : (2 : ℂ_[p]) = 0 := by linear_combination h
      exact two_ne_zero this
    · exact ho
  · intro ho
    exact ho.neg_one_zpow

/-- The zeroth power `ω^0` of the Teichmüller character is the trivial character `1`. -/
@[simp]
theorem teichmullerPow_zero [Fact p.Prime] : teichmullerPow p 0 = 1 := by
  simp [teichmullerPow]

/-! ### Identity theorem and power-series expansion of binomial sums -/

/-- Elementary `p`-adic identity theorem: if `c : ℕ → ℂ_[p]` is summable and
`∑' n, c n * (p^m)^n = 0` for all `m ≥ 1`, then `c n = 0` for all `n`. -/
theorem coeff_eq_zero_of_tsum_prime_pow_eq_zero [hp : Fact p.Prime] {c : ℕ → ℂ_[p]}
    (hc : Summable c)
    (hvan : ∀ m : ℕ, 1 ≤ m → (∑' n : ℕ, c n * ((p : ℂ_[p]) ^ m) ^ n) = 0) :
    ∀ n : ℕ, c n = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ ‖c n‖) atTop (𝓝 0) := by
    have hc' := hc
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop] at hc'
    exact tendsto_zero_iff_norm_tendsto_zero.mp hc'
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  set M : ℝ := 1 + ∑ k ∈ Finset.range N, ‖c k‖
  have hM0 : 0 ≤ M := by positivity
  have hM : ∀ k : ℕ, ‖c k‖ ≤ M := by
    intro k
    by_cases hk : k < N
    · have hle := Finset.single_le_sum (fun m _ ↦ norm_nonneg (c m)) (Finset.mem_range.mpr hk)
      linarith
    · have hlt := hN k (not_lt.mp hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
      have hsum0 : 0 ≤ ∑ m ∈ Finset.range N, ‖c m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  have hsum_pm : ∀ m : ℕ, 1 ≤ m → Summable fun n : ℕ ↦ c n * ((p : ℂ_[p]) ^ m) ^ n := by
    intro m _
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    rw [norm_mul, norm_pow, norm_pow, PadicComplex.norm_p]
    have hpinv : ((p : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
    have hpow : (((p : ℝ)⁻¹) ^ m) ^ n ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) hpinv)
    nlinarith [norm_nonneg (c n)]
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hle_all : ∀ m : ℕ, 1 ≤ m → ‖c n‖ ≤ ((p : ℝ)⁻¹) ^ m * M := by
      intro m hm
      have hsum := hsum_pm m hm
      have h0 := hvan m hm
      rw [← hsum.sum_add_tsum_nat_add (n + 1)] at h0
      have hfin : ∑ k ∈ Finset.range (n + 1), c k * ((p : ℂ_[p]) ^ m) ^ k =
          c n * ((p : ℂ_[p]) ^ m) ^ n := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
          rw [ih k (Finset.mem_range.mp hk), zero_mul]), zero_add]
      rw [hfin] at h0
      have htail : (∑' k : ℕ, c (k + (n + 1)) * ((p : ℂ_[p]) ^ m) ^ (k + (n + 1))) =
          ((p : ℂ_[p]) ^ m) ^ n * ((p : ℂ_[p]) ^ m *
            ∑' k : ℕ, c (k + (n + 1)) * ((p : ℂ_[p]) ^ m) ^ k) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [pow_add, pow_add, pow_one]
        ring
      rw [htail] at h0
      have hpm_ne : ((p : ℂ_[p]) ^ m) ^ n ≠ 0 := by
        apply pow_ne_zero
        apply pow_ne_zero
        exact Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hfac : ((p : ℂ_[p]) ^ m) ^ n *
          (c n + (p : ℂ_[p]) ^ m * ∑' k : ℕ, c (k + (n + 1)) * ((p : ℂ_[p]) ^ m) ^ k) = 0 := by
        linear_combination h0
      have hcn : c n = -((p : ℂ_[p]) ^ m *
          ∑' k : ℕ, c (k + (n + 1)) * ((p : ℂ_[p]) ^ m) ^ k) := by
        have := (mul_eq_zero.mp hfac).resolve_left hpm_ne
        linear_combination this
      rw [hcn, norm_neg, norm_mul, norm_pow, PadicComplex.norm_p]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hM0 fun k ↦ ?_
      rw [norm_mul, norm_pow, norm_pow, PadicComplex.norm_p]
      have hpinv : ((p : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
      have hpow : (((p : ℝ)⁻¹) ^ m) ^ k ≤ 1 :=
        pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) hpinv)
      have hck : ‖c (k + (n + 1))‖ ≤ M := hM _
      nlinarith [norm_nonneg (c (k + (n + 1)))]
    have hnorm0 : ‖c n‖ ≤ 0 := by
      have hlim_rhs : Tendsto (fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m * M) atTop (𝓝 0) := by
        have hlt1 : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).mul_const M
      exact ge_of_tendsto hlim_rhs (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ hle_all m hm⟩)
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))

private noncomputable def padicBinomPoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((k.factorial : ℚ)⁻¹) *
    ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ))

private theorem padicBinom_eq_sum_coeff [Fact p.Prime] (t : ℂ_[p]) (k : ℕ) :
    padicBinom t k =
      ∑ m ∈ Finset.range (k + 1), ((padicBinomPoly k).coeff m : ℂ_[p]) * t ^ m := by
  have hdeg : (padicBinomPoly k).natDegree < k + 1 := by
    refine Nat.lt_succ_of_le ?_
    unfold padicBinomPoly
    refine (Polynomial.natDegree_C_mul_le ((k.factorial : ℚ)⁻¹) _).trans ?_
    refine (Polynomial.natDegree_prod_le (Finset.range k)
      (fun i : ℕ ↦ Polynomial.X - Polynomial.C (i : ℚ))).trans ?_
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one, le_refl]
  set φ : Polynomial ℚ →+* ℂ_[p] := Polynomial.eval₂RingHom (Rat.castHom ℂ_[p]) t
  have h1 : φ (padicBinomPoly k) = padicBinom t k := by
    unfold padicBinomPoly
    rw [padicBinom_def, map_mul, map_prod, div_eq_inv_mul]
    simp only [φ, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Rat.coe_castHom, Rat.cast_inv, Rat.cast_natCast]
  have h2 : φ (padicBinomPoly k) =
      ∑ m ∈ Finset.range (k + 1), ((padicBinomPoly k).coeff m : ℂ_[p]) * t ^ m := by
    conv_lhs => rw [Polynomial.as_sum_range' (padicBinomPoly k) (k + 1) hdeg]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [φ, Polynomial.eval₂_monomial]
  exact h1.symm.trans h2

private theorem norm_coeff_padicBinomPoly_le [Fact p.Prime] (k m : ℕ) :
    ‖((padicBinomPoly k).coeff m : ℂ_[p])‖ ≤ ‖((k.factorial : ℂ_[p])⁻¹)‖ := by
  set P : Polynomial ℤ := ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ))
  have hmap : P.map (Int.castRingHom ℚ) =
      ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ)) := by
    simp [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]
  have hcoeff : (padicBinomPoly k).coeff m = (k.factorial : ℚ)⁻¹ * ((P.coeff m : ℤ) : ℚ) := by
    unfold padicBinomPoly
    rw [← hmap, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    simp
  rw [hcoeff, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast, norm_mul]
  have hint : ‖((P.coeff m : ℤ) : ℂ_[p])‖ ≤ 1 := norm_intCast_le_one_aux (p := p) _
  have h0 : 0 ≤ ‖((k.factorial : ℂ_[p])⁻¹)‖ := norm_nonneg _
  nlinarith

private theorem norm_inv_factorial_le_rpow_all [hp : Fact p.Prime] (k : ℕ) :
    ‖((k.factorial : ℂ_[p])⁻¹)‖ ≤ (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine (norm_inv_factorial_le_rpow hk).trans ?_
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
    have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      linarith
    refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
    exact div_le_div_of_nonneg_right (by linarith) hp_sub.le

/-- The decay ratio `p^(1 / (p - 1)) / q < 1` controlling coefficients of `p`-adic power series
on the open disc `‖t‖ < padicPowerRadius p`. -/
noncomputable def padicBaseRatio (p : ℕ) : ℝ :=
  (p : ℝ) ^ (1 / ((p : ℝ) - 1)) / (teichmullerConductor p : ℝ)

/-- Unfolding lemma for `padicBaseRatio`. -/
theorem padicBaseRatio_def (p : ℕ) :
    padicBaseRatio p = (p : ℝ) ^ (1 / ((p : ℝ) - 1)) / (teichmullerConductor p : ℝ) := rfl

/-- The decay ratio `padicBaseRatio p` is nonnegative. -/
theorem padicBaseRatio_nonneg : 0 ≤ padicBaseRatio p := by
  unfold padicBaseRatio
  positivity

/-- The decay ratio `padicBaseRatio p` is strictly less than `1` for every prime `p`. -/
theorem padicBaseRatio_lt_one [hp : Fact p.Prime] : padicBaseRatio p < 1 := by
  have h1 : 1 < padicPowerRadius p := one_lt_padicPowerRadius
  rw [padicPowerRadius_def] at h1
  unfold padicBaseRatio
  have hq : (0 : ℝ) < (teichmullerConductor p : ℝ) := Nat.cast_pos.mpr teichmullerConductor_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  rw [div_lt_one hq]
  have h1' : (teichmullerConductor p : ℝ) * ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))⁻¹ > 1 := by
    simpa [Real.rpow_neg hp_pos.le, neg_div] using h1
  have hrpow_pos : 0 < (p : ℝ) ^ (1 / ((p : ℝ) - 1)) := Real.rpow_pos_of_pos hp_pos _
  have := mul_lt_mul_of_pos_right h1' hrpow_pos
  rw [mul_assoc, inv_mul_cancel₀ hrpow_pos.ne', mul_one, one_mul] at this
  exact this

/-- Expands `∑' k, padicBinom t k * w k` as a convergent power series `∑' m, a m * t ^ m` on
`‖t‖ < padicPowerRadius p`, whenever `‖w k‖ ≤ C * q^(-k)`. -/
theorem exists_powerSeries_of_padicBinom_tsum [hp : Fact p.Prime] {w : ℕ → ℂ_[p]}
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ k : ℕ, ‖w k‖ ≤ C * ((teichmullerConductor p : ℝ)⁻¹) ^ k) :
    ∃ a : ℕ → ℂ_[p],
      (∀ m : ℕ, ‖a m‖ ≤ C * (padicBaseRatio p) ^ m) ∧
      ∀ t : ℂ_[p], ‖t‖ < padicPowerRadius p →
        (∑' k : ℕ, padicBinom t k * w k) = ∑' m : ℕ, a m * t ^ m := by
  set r : ℝ := padicBaseRatio p
  have hr0 : 0 ≤ r := padicBaseRatio_nonneg (p := p)
  have hr1 : r < 1 := padicBaseRatio_lt_one (p := p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hq_pos : (0 : ℝ) < (teichmullerConductor p : ℝ) := Nat.cast_pos.mpr teichmullerConductor_pos
  have hcoeff_bd : ∀ k m : ℕ,
      ‖((padicBinomPoly k).coeff m : ℂ_[p]) * w k‖ ≤ C * r ^ k := by
    intro k m
    rw [norm_mul]
    have h1 := (norm_coeff_padicBinomPoly_le (p := p) k m).trans
      (norm_inv_factorial_le_rpow_all (p := p) k)
    have h2 := hw k
    calc ‖((padicBinomPoly k).coeff m : ℂ_[p])‖ * ‖w k‖
        ≤ (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) * (C * ((teichmullerConductor p : ℝ)⁻¹) ^ k) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C * (((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ k * ((teichmullerConductor p : ℝ)⁻¹) ^ k) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) k, ← Real.rpow_mul hp_pos.le]
          ring_nf
      _ = C * r ^ k := by
          rw [← mul_pow, show (p : ℝ) ^ (1 / ((p : ℝ) - 1)) * (teichmullerConductor p : ℝ)⁻¹ = r by
            simp [r, padicBaseRatio, div_eq_mul_inv]]
  refine ⟨fun m ↦ ∑' k : ℕ, if m ≤ k then ((padicBinomPoly k).coeff m : ℂ_[p]) * w k else 0,
    fun m ↦ ?_, fun t ht ↦ ?_⟩
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k ↦ ?_
    split_ifs with hmk
    · exact (hcoeff_bd k m).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hmk) hC)
    · rw [norm_zero]; positivity
  · set ρ : ℝ := max ‖t‖ 1 * r
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ1 : ρ < 1 := by
      have hmax := max_norm_mul_rpow_div_conductor_lt_one ht
      simpa [ρ, r, padicBaseRatio, mul_div_assoc] using hmax
    set u : ℕ × ℕ → ℂ_[p] := fun km ↦
      if km.2 ≤ km.1 then ((padicBinomPoly km.1).coeff km.2 : ℂ_[p]) * w km.1 * t ^ km.2 else 0
    have hu_bd : ∀ km : ℕ × ℕ, ‖u km‖ ≤ C * ρ ^ km.1 := by
      rintro ⟨k, m⟩
      dsimp only [u]
      split_ifs with hmk
      · rw [norm_mul, norm_pow]
        have htm : ‖t‖ ^ m ≤ (max ‖t‖ 1) ^ k :=
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) m).trans
            (pow_le_pow_right₀ (le_max_right _ _) hmk)
        calc ‖((padicBinomPoly k).coeff m : ℂ_[p]) * w k‖ * ‖t‖ ^ m
            ≤ (C * r ^ k) * (max ‖t‖ 1) ^ k :=
              mul_le_mul (hcoeff_bd k m) htm (by positivity) (by positivity)
          _ = C * ρ ^ k := by rw [mul_assoc, ← mul_pow, mul_comm r (max ‖t‖ 1)]
      · rw [norm_zero]; positivity
    have hsu : Summable u := by
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
        tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      have hlim : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim ε hε
      rw [Filter.eventually_cofinite]
      refine ((Finset.range K ×ˢ Finset.range K : Finset (ℕ × ℕ)).finite_toSet).subset
        fun km hkm ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      by_contra hnot
      apply hkm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      by_cases hmk : km.2 ≤ km.1
      · have hkK : K ≤ km.1 := by omega
        have hlt := hK km.1 hkK
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        exact (hu_bd km).trans_lt hlt
      · have hu0 : u km = 0 := by
          rcases km with ⟨k, m⟩
          dsimp only [u]
          exact ite_eq_right fun h ↦ (hmk h).elim
        rw [hu0, norm_zero]
        exact hε
    have h1 : (∑' km : ℕ × ℕ, u km) = ∑' k : ℕ, padicBinom t k * w k := by
      rw [hsu.tsum_prod]
      refine tsum_congr fun k ↦ ?_
      have hfin : ∀ m : ℕ, m ∉ Finset.range (k + 1) → u (k, m) = 0 := by
        intro m hm
        rw [Finset.mem_range] at hm
        dsimp only [u]
        exact ite_eq_right fun h ↦ by omega
      rw [tsum_eq_sum hfin, padicBinom_eq_sum_coeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp only [u]
      rw [ite_eq_left hmk]
      ring
    have h2 : (∑' km : ℕ × ℕ, u km) =
        ∑' m : ℕ, (∑' k : ℕ, if m ≤ k then ((padicBinomPoly k).coeff m : ℂ_[p]) * w k else 0) *
          t ^ m := by
      have hswap : (∑' km : ℕ × ℕ, u km) = ∑' m : ℕ, ∑' k : ℕ, u (k, m) := by
        rw [← (Equiv.prodComm ℕ ℕ).tsum_eq u]
        exact (hsu.comp_injective (Equiv.prodComm ℕ ℕ).injective).tsum_prod
      rw [hswap]
      refine tsum_congr fun m ↦ ?_
      rw [← tsum_mul_right]
      refine tsum_congr fun k ↦ ?_
      dsimp only [u]
      split_ifs <;> simp
    exact h1.symm.trans h2

/-- Cauchy product of two `p`-adic power series with geometric coefficient bounds `C * r^m`. -/
theorem exists_powerSeries_mul [hp : Fact p.Prime] {a b : ℕ → ℂ_[p]} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ C₁ * (padicBaseRatio p) ^ m)
    (hb : ∀ m : ℕ, ‖b m‖ ≤ C₂ * (padicBaseRatio p) ^ m) :
    ∃ c : ℕ → ℂ_[p],
      (∀ n : ℕ, ‖c n‖ ≤ (C₁ * C₂) * (padicBaseRatio p) ^ n) ∧
      ∀ t : ℂ_[p], ‖t‖ < padicPowerRadius p →
        (∑' i : ℕ, a i * t ^ i) * (∑' j : ℕ, b j * t ^ j) = ∑' n : ℕ, c n * t ^ n := by
  set r : ℝ := padicBaseRatio p
  have hr0 : 0 ≤ r := padicBaseRatio_nonneg
  have hr1 : r < 1 := padicBaseRatio_lt_one
  refine ⟨fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i), fun n ↦ ?_, fun t ht ↦ ?_⟩
  · refine norm_finset_sum_le_of_forall_le _ _ (by positivity) fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul]
    calc ‖a i‖ * ‖b (n - i)‖
        ≤ (C₁ * r ^ i) * (C₂ * r ^ (n - i)) :=
          mul_le_mul (ha i) (hb (n - i)) (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (r ^ i * r ^ (n - i)) := by ring
      _ = (C₁ * C₂) * r ^ n := by rw [← pow_add, Nat.add_sub_of_le hin]
  · set ρ : ℝ := max ‖t‖ 1 * r
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ1 : ρ < 1 := by
      have hmax := max_norm_mul_rpow_div_conductor_lt_one ht
      simpa [ρ, r, padicBaseRatio, mul_div_assoc] using hmax
    have hsum_a : Summable fun i : ℕ ↦ a i * t ^ i := by
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
        tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C₁)
      rw [norm_mul, norm_pow]
      have ht_le : ‖t‖ ^ i ≤ (max ‖t‖ 1) ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) i
      calc ‖a i‖ * ‖t‖ ^ i ≤ (C₁ * r ^ i) * (max ‖t‖ 1) ^ i :=
            mul_le_mul (ha i) ht_le (by positivity) (by positivity)
        _ = C₁ * ρ ^ i := by rw [mul_assoc, ← mul_pow, mul_comm r]
    have hsum_b : Summable fun j : ℕ ↦ b j * t ^ j := by
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
        tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C₂)
      rw [norm_mul, norm_pow]
      have ht_le : ‖t‖ ^ j ≤ (max ‖t‖ 1) ^ j := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) j
      calc ‖b j‖ * ‖t‖ ^ j ≤ (C₂ * r ^ j) * (max ‖t‖ 1) ^ j :=
            mul_le_mul (hb j) ht_le (by positivity) (by positivity)
        _ = C₂ * ρ ^ j := by rw [mul_assoc, ← mul_pow, mul_comm r]
    set g : ℕ × ℕ → ℂ_[p] := fun ij ↦ (a ij.1 * t ^ ij.1) * (b ij.2 * t ^ ij.2)
    have hsg : Summable g := by
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
        tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      have hlim : Tendsto (fun n : ℕ ↦ (C₁ * C₂) * ρ ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (C₁ * C₂)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
      rw [Filter.eventually_cofinite]
      refine ((Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)).finite_toSet).subset
        fun ij hij ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      by_contra hnot
      apply hij
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hsum_ge : N ≤ ij.1 + ij.2 := by omega
      have hlt := hN (ij.1 + ij.2) hsum_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have hbd : ‖g ij‖ ≤ (C₁ * C₂) * ρ ^ (ij.1 + ij.2) := by
        dsimp only [g]
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
        have h1 : ‖a ij.1‖ * ‖t‖ ^ ij.1 ≤ C₁ * ρ ^ ij.1 := by
          have := pow_le_pow_left₀ (norm_nonneg t) (le_max_left _ 1) ij.1
          calc ‖a ij.1‖ * ‖t‖ ^ ij.1 ≤ (C₁ * r ^ ij.1) * (max ‖t‖ 1) ^ ij.1 :=
                mul_le_mul (ha ij.1) this (by positivity) (by positivity)
            _ = C₁ * ρ ^ ij.1 := by rw [mul_assoc, ← mul_pow, mul_comm r]
        have h2 : ‖b ij.2‖ * ‖t‖ ^ ij.2 ≤ C₂ * ρ ^ ij.2 := by
          have := pow_le_pow_left₀ (norm_nonneg t) (le_max_left _ 1) ij.2
          calc ‖b ij.2‖ * ‖t‖ ^ ij.2 ≤ (C₂ * r ^ ij.2) * (max ‖t‖ 1) ^ ij.2 :=
                mul_le_mul (hb ij.2) this (by positivity) (by positivity)
            _ = C₂ * ρ ^ ij.2 := by rw [mul_assoc, ← mul_pow, mul_comm r]
        calc (‖a ij.1‖ * ‖t‖ ^ ij.1) * (‖b ij.2‖ * ‖t‖ ^ ij.2)
            ≤ (C₁ * ρ ^ ij.1) * (C₂ * ρ ^ ij.2) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (C₁ * C₂) * ρ ^ (ij.1 + ij.2) := by rw [pow_add]; ring
      exact hbd.trans_lt hlt
    have hprod : (∑' i : ℕ, a i * t ^ i) * (∑' j : ℕ, b j * t ^ j) = ∑' ij : ℕ × ℕ, g ij := by
      rw [hsg.tsum_prod]
      have : ∀ i : ℕ, (∑' j : ℕ, g (i, j)) = (a i * t ^ i) * ∑' j : ℕ, b j * t ^ j := fun i ↦ by
        simpa [g] using (tsum_mul_left (a := a i * t ^ i) (f := fun j ↦ b j * t ^ j))
      simp_rw [this, tsum_mul_right]
    rw [hprod]
    set h : ℕ × ℕ → ℂ_[p] := fun ni ↦ if ni.2 ≤ ni.1 then g (ni.2, ni.1 - ni.2) else 0
    have hsh : Summable h := by
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
        tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      have hlim : Tendsto (fun n : ℕ ↦ (C₁ * C₂) * ρ ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (C₁ * C₂)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
      rw [Filter.eventually_cofinite]
      refine ((Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)).finite_toSet).subset
        fun ni hni ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      by_contra hnot
      apply hni
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      by_cases hin : ni.2 ≤ ni.1
      · have hnN : N ≤ ni.1 := by omega
        have hlt := hN ni.1 hnN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        have hbd : ‖h ni‖ ≤ (C₁ * C₂) * ρ ^ ni.1 := by
          rcases ni with ⟨n, i⟩
          dsimp only [h]
          rw [ite_eq_left hin]
          dsimp only [g]
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
          have h1 : ‖a i‖ * ‖t‖ ^ i ≤ C₁ * ρ ^ i := by
            have := pow_le_pow_left₀ (norm_nonneg t) (le_max_left _ 1) i
            calc ‖a i‖ * ‖t‖ ^ i ≤ (C₁ * r ^ i) * (max ‖t‖ 1) ^ i :=
                  mul_le_mul (ha i) this (by positivity) (by positivity)
              _ = C₁ * ρ ^ i := by rw [mul_assoc, ← mul_pow, mul_comm r]
          have h2 : ‖b (n - i)‖ * ‖t‖ ^ (n - i) ≤ C₂ * ρ ^ (n - i) := by
            have := pow_le_pow_left₀ (norm_nonneg t) (le_max_left _ 1) (n - i)
            calc ‖b (n - i)‖ * ‖t‖ ^ (n - i) ≤ (C₂ * r ^ (n - i)) * (max ‖t‖ 1) ^ (n - i) :=
                  mul_le_mul (hb (n - i)) this (by positivity) (by positivity)
              _ = C₂ * ρ ^ (n - i) := by rw [mul_assoc, ← mul_pow, mul_comm r]
          calc (‖a i‖ * ‖t‖ ^ i) * (‖b (n - i)‖ * ‖t‖ ^ (n - i))
              ≤ (C₁ * ρ ^ i) * (C₂ * ρ ^ (n - i)) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (C₁ * C₂) * (ρ ^ i * ρ ^ (n - i)) := by ring
            _ = (C₁ * C₂) * ρ ^ n := by rw [← pow_add, Nat.add_sub_of_le hin]
        exact hbd.trans_lt hlt
      · have hh0 : h ni = 0 := by
          rcases ni with ⟨n, i⟩
          dsimp only [h]
          exact ite_eq_right fun h' ↦ (hin h').elim
        rw [hh0, norm_zero]
        exact hε
    have hdiag : (∑' ij : ℕ × ℕ, g ij) = ∑' ni : ℕ × ℕ, h ni := by
      have hinj : Function.Injective (fun ij : ℕ × ℕ ↦ (ij.1 + ij.2, ij.1)) := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      rw [← tsum_eq_tsum_of_ne_zero_bij (i := fun x : Function.support g ↦ (x.1.1 + x.1.2, x.1.1))]
      · intro x y hxy
        exact Subtype.ext (hinj hxy)
      · rintro ⟨n, i⟩ hni
        simp only [Function.mem_support, ne_eq] at hni
        have hin : i ≤ n := by
          by_contra hlt
          apply hni
          dsimp only [h]
          exact ite_eq_right hlt
        have hg_ne : g (i, n - i) ≠ 0 := by
          intro h0
          apply hni
          dsimp only [h]
          rw [ite_eq_left hin]
          exact h0
        refine ⟨⟨(i, n - i), hg_ne⟩, ?_⟩
        simp [Nat.add_sub_of_le hin]
      · rintro ⟨⟨i, j⟩, _⟩
        dsimp only [h]
        rw [ite_eq_left (Nat.le_add_right i j), Nat.add_sub_cancel_left]
    rw [hdiag, hsh.tsum_prod]
    refine tsum_congr fun n ↦ ?_
    have hfin : ∀ i : ℕ, i ∉ Finset.range (n + 1) → h (n, i) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      dsimp only [h]
      exact ite_eq_right fun h' ↦ by omega
    rw [tsum_eq_sum hfin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp only [h, g]
    rw [ite_eq_left hin]
    have hpow : t ^ i * t ^ (n - i) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hin]
    linear_combination a i * b (n - i) * hpow

/-! ### Washington's explicit formula and the Kubota–Leopoldt `p`-adic `L`-function -/

/-- Summability of the inner Bernoulli series in Washington's formula for `L_p(s, χ)`. -/
theorem summable_padicLFunction_term [hp : Fact p.Prime] {a F : ℕ}
    (hF : teichmullerConductor p ∣ F) (ha : ¬ p ∣ a) {t : ℂ_[p]}
    (ht : ‖t‖ < padicPowerRadius p) :
    Summable fun j : ℕ ↦
      padicBinom t j * ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j * (bernoulli j : ℂ_[p]) := by
  have hna : ‖(a : ℂ_[p])‖ = 1 := norm_natCast_eq_one_of_not_dvd ha
  have hnF : ‖(F : ℂ_[p])‖ ≤ (teichmullerConductor p : ℝ)⁻¹ := by
    obtain ⟨k, rfl⟩ := hF
    rw [Nat.cast_mul, norm_mul, norm_teichmullerConductor]
    have hk : ‖(k : ℂ_[p])‖ ≤ 1 := norm_natCast_le_one_aux (p := p) k
    have hq0 : (0 : ℝ) ≤ (teichmullerConductor p : ℝ)⁻¹ := by positivity
    nlinarith
  have hdiv : ‖(F : ℂ_[p]) / (a : ℂ_[p])‖ ≤ (teichmullerConductor p : ℝ)⁻¹ := by
    rwa [norm_div, hna, div_one]
  have hbase := summable_oneAddPow_term hdiv ht
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero] at hbase ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (by simpa using hbase.mul_const (p : ℝ))
  rw [norm_mul]
  simpa only [norm_mul, norm_pow, norm_div] using
    mul_le_mul_of_nonneg_left (norm_bernoulli_le (p := p) j)
      (norm_nonneg (padicBinom t j * ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j))

/-- The analytic numerator `F⁻¹ ∑_{a=1, p ∤ a}^F χ(a) ⟨a⟩^t ∑_{j=0}^∞ C(t, j) (F/a)^j B_j`
appearing in Washington's Theorem 5.11 (where `t = 1 - s`). -/
noncomputable def padicLFunctionNumer (p : ℕ) [Fact p.Prime] {f : ℕ}
    (χ : DirichletCharacter ℂ_[p] f) (F : ℕ) (t : ℂ_[p]) : ℂ_[p] :=
  (1 / (F : ℂ_[p])) *
    ∑ a ∈ (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a),
      χ (a : ZMod f) * diamondPow p a t *
        ∑' j : ℕ, padicBinom t j * ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j * (bernoulli j : ℂ_[p])

theorem padicLFunctionNumer_def [Fact p.Prime] {f : ℕ} (χ : DirichletCharacter ℂ_[p] f)
    (F : ℕ) (t : ℂ_[p]) :
    padicLFunctionNumer p χ F t =
      (1 / (F : ℂ_[p])) *
        ∑ a ∈ (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a),
          χ (a : ZMod f) * diamondPow p a t *
            ∑' j : ℕ, padicBinom t j * ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j * (bernoulli j : ℂ_[p]) := by
  rfl

/-- Evaluation of `padicLFunctionNumer` at a positive integer `t = n + 1` in terms of Bernoulli
polynomials `B_{n+1}(a / F)`. -/
theorem padicLFunctionNumer_natCast_succ [hp : Fact p.Prime] {f : ℕ}
    (χ : DirichletCharacter ℂ_[p] f) {F : ℕ} (hF0 : F ≠ 0) (n : ℕ) :
    padicLFunctionNumer p χ F ((n + 1 : ℕ) : ℂ_[p]) =
      ((F : ℂ_[p]) ^ n) *
        ∑ a ∈ (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a),
          χ (a : ZMod f) *
            (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (n + 1) *
            (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p]) := by
  have hF_ne : (F : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hF0
  rw [padicLFunctionNumer_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hpa : ¬ p ∣ a := (Finset.mem_filter.mp ha).2
  have hpa_int : ¬ (p : ℤ) ∣ (a : ℤ) := fun h ↦ hpa (Int.natCast_dvd_natCast.mp h)
  have ha0 : (a : ℂ_[p]) ≠ 0 := by
    have : a ≠ 0 := by rintro rfl; exact hpa (dvd_zero _)
    exact Nat.cast_ne_zero.mpr this
  have hfin : ∀ j : ℕ, j ∉ Finset.range (n + 2) →
      padicBinom ((n + 1 : ℕ) : ℂ_[p]) j * ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j *
        (bernoulli j : ℂ_[p]) = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [padicBinom_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
  rw [tsum_eq_sum hfin]
  have hbern :
      (∑ j ∈ Finset.range (n + 2),
        padicBinom ((n + 1 : ℕ) : ℂ_[p]) j * ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j *
          (bernoulli j : ℂ_[p])) =
      ((F : ℂ_[p]) / (a : ℂ_[p])) ^ (n + 1) *
        (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p]) := by
    rw [Polynomial.bernoulli_def, ← Finset.sum_range_reflect, Polynomial.eval_finsetSum,
      Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : n + 1 + 1 - 1 - j = n + 1 - j := by omega
    rw [hsub1, Polynomial.eval_monomial, padicBinom_natCast, Nat.choose_symm hj_le]
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_div]
    have hpow : ((F : ℂ_[p]) / (a : ℂ_[p])) ^ (n + 1) *
        ((a : ℂ_[p]) / (F : ℂ_[p])) ^ j = ((F : ℂ_[p]) / (a : ℂ_[p])) ^ (n + 1 - j) := by
      have h1 : ((F : ℂ_[p]) / (a : ℂ_[p])) ^ (n + 1) =
          ((F : ℂ_[p]) / (a : ℂ_[p])) ^ (n + 1 - j) * ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      rw [h1, mul_assoc, ← mul_pow, div_mul_div_cancel₀ ha0, div_self hF_ne, one_pow, mul_one]
    linear_combination -((n + 1).choose j : ℂ_[p]) * (bernoulli (n + 1 - j) : ℂ_[p]) * hpow
  rw [hbern, diamondPow_natCast hpa_int, diamondBracket_of_not_dvd hpa_int, Int.cast_natCast,
    Int.cast_natCast]
  have hdiv :
      ((a : ℂ_[p]) / teichmullerDirichletChar p (a : ZMod (teichmullerConductor p))) ^ (n + 1) *
        ((F : ℂ_[p]) / (a : ℂ_[p])) ^ (n + 1) =
      (F : ℂ_[p]) ^ (n + 1) *
        (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (n + 1) := by
    rw [div_pow, div_pow, div_eq_mul_inv, inv_pow]
    field_simp [ha0]
  have hFpow : (1 / (F : ℂ_[p])) * (F : ℂ_[p]) ^ (n + 1) = (F : ℂ_[p]) ^ n := by
    rw [pow_succ]
    field_simp [hF_ne]
  calc (1 / (F : ℂ_[p])) *
        (χ (a : ZMod f) *
          ((a : ℂ_[p]) / teichmullerDirichletChar p (a : ZMod (teichmullerConductor p))) ^ (n + 1) *
          (((F : ℂ_[p]) / (a : ℂ_[p])) ^ (n + 1) *
            (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p])))
      = (1 / (F : ℂ_[p])) * (F : ℂ_[p]) ^ (n + 1) *
          (χ (a : ZMod f) *
            (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (n + 1) *
            (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p])) := by
        linear_combination (1 / (F : ℂ_[p])) * χ (a : ZMod f) *
          (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p]) * hdiv
    _ = (F : ℂ_[p]) ^ n *
          (χ (a : ZMod f) *
            (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (n + 1) *
            (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p])) := by
        rw [hFpow]

private theorem padicLFunctionNumer_natCast_succ_eq_of_dvd [hp : Fact p.Prime] {f : ℕ}
    (χ : DirichletCharacter ℂ_[p] f) {F₁ F₂ : ℕ}
    (hF₁q : teichmullerConductor p ∣ F₁) (hF₁f : f ∣ F₁) (hF₁0 : F₁ ≠ 0)
    (hdvd : F₁ ∣ F₂) (hF₂0 : F₂ ≠ 0) (n : ℕ) :
    padicLFunctionNumer p χ F₂ ((n + 1 : ℕ) : ℂ_[p]) =
      padicLFunctionNumer p χ F₁ ((n + 1 : ℕ) : ℂ_[p]) := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hF₂0
  have hpF₁ : p ∣ F₁ := dvd_teichmullerConductor.trans hF₁q
  rw [padicLFunctionNumer_natCast_succ χ hF₂0 n, padicLFunctionNumer_natCast_succ χ hF₁0 n]
  set S₁ : Finset ℕ := (Finset.Icc 1 F₁).filter (fun a ↦ ¬ p ∣ a)
  set S₂ : Finset ℕ := (Finset.Icc 1 (F₁ * m)).filter (fun a ↦ ¬ p ∣ a)
  have hbij : ∑ a ∈ S₂, χ (a : ZMod f) *
        (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (n + 1) *
        (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / ((F₁ * m : ℕ) : ℚ)) : ℚ) : ℂ_[p]) =
      ∑ a ∈ S₁, ∑ r ∈ Finset.range m,
        χ (a : ZMod f) *
          (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (n + 1) *
          (((Polynomial.bernoulli (n + 1)).eval
            (((a : ℚ) / (F₁ : ℚ) + (r : ℚ)) / (m : ℚ)) : ℚ) : ℂ_[p]) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun a _ ↦ ((a - 1) % F₁ + 1, (a - 1) / F₁)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      have hF₁pos : 0 < F₁ := Nat.pos_of_ne_zero hF₁0
      have hmod : (a - 1) % F₁ < F₁ := Nat.mod_lt _ hF₁pos
      have hlt_mul : a - 1 < m * F₁ := by
        have h1 : a ≤ F₁ * m := ha.1.2
        have h2 : 1 ≤ a := ha.1.1
        rw [mul_comm]; omega
      have hdiv_lt : (a - 1) / F₁ < m := (Nat.div_lt_iff_lt_mul hF₁pos).mpr hlt_mul
      have ha_eq : a = ((a - 1) % F₁ + 1) + F₁ * ((a - 1) / F₁) := by
        have := Nat.div_add_mod (a - 1) F₁; omega
      have hpa : ¬ p ∣ ((a - 1) % F₁ + 1) := fun hd ↦ ha.2
        (ha_eq ▸ dvd_add hd (dvd_mul_of_dvd_left hpF₁ _))
      exact ⟨⟨⟨by omega, by omega⟩, hpa⟩, hdiv_lt⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      simp only [Prod.mk.injEq] at heq
      have h1 := Nat.div_add_mod (a₁ - 1) F₁
      have h2 := Nat.div_add_mod (a₂ - 1) F₁
      have hq : (a₁ - 1) / F₁ = (a₂ - 1) / F₁ := heq.2
      have hr : (a₁ - 1) % F₁ = (a₂ - 1) % F₁ := by omega
      have hsub : a₁ - 1 = a₂ - 1 := by rw [← h1, ← h2, hq, hr]
      omega
    · rintro ⟨b, r⟩ hbr
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hbr
      refine ⟨b + F₁ * r, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        have hle : b + F₁ * r ≤ F₁ * m := by nlinarith [hbr.1.1.2, hbr.2]
        have hpa : ¬ p ∣ (b + F₁ * r) := fun hd ↦ hbr.1.2
          ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpF₁ r)).mp hd)
        exact ⟨⟨by omega, hle⟩, hpa⟩
      · have hsub : b + F₁ * r - 1 = (b - 1) + F₁ * r := by omega
        have hlt : b - 1 < F₁ := by omega
        have hdiv : (b - 1 + F₁ * r) / F₁ = r := by
          rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hF₁0), Nat.div_eq_of_lt hlt, zero_add]
        have hmod : (b - 1 + F₁ * r) % F₁ = b - 1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        ext
        · dsimp only; rw [hsub, hmod]; omega
        · dsimp only; rw [hsub, hdiv]
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      set b : ℕ := (a - 1) % F₁ + 1
      set r : ℕ := (a - 1) / F₁
      have ha_eq : a = b + F₁ * r := by
        have := Nat.div_add_mod (a - 1) F₁
        change a = ((a - 1) % F₁ + 1) + F₁ * ((a - 1) / F₁)
        omega
      have hχ : χ (a : ZMod f) = χ (b : ZMod f) := by
        obtain ⟨k, hk⟩ := hF₁f
        have : (a : ZMod f) = (b : ZMod f) := by
          rw [ha_eq, hk, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self]; simp
        rw [this]
      have hω : teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)) =
          teichmullerDirichletChar p (b : ZMod (teichmullerConductor p)) := by
        obtain ⟨k, hk⟩ := hF₁q
        have : (a : ZMod (teichmullerConductor p)) = (b : ZMod (teichmullerConductor p)) := by
          rw [ha_eq, hk, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self]; simp
        rw [this]
      have hrat : (a : ℚ) / ((F₁ * m : ℕ) : ℚ) = ((b : ℚ) / (F₁ : ℚ) + (r : ℚ)) / (m : ℚ) := by
        have hF₁q0 : (F₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hF₁0
        have hmq0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
        rw [ha_eq]; push_cast; field_simp [hF₁q0, hmq0]
      rw [hχ, hω, hrat]
  rw [hbij, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum]
  have hraabe := congrArg (Rat.cast (K := ℂ_[p]))
    (bernoulli_mul_eq (n + 1) m hm0 ((a : ℚ) / (F₁ : ℚ)))
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sum] at hraabe
  have hm_ne : (m : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hraabe' : (m : ℂ_[p]) ^ n *
      ∑ r ∈ Finset.range m,
        (((Polynomial.bernoulli (n + 1)).eval
          (((a : ℚ) / (F₁ : ℚ) + (r : ℚ)) / (m : ℚ)) : ℚ) : ℂ_[p]) =
      (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F₁ : ℚ)) : ℚ) : ℂ_[p]) := by
    apply mul_left_cancel₀ hm_ne
    calc (m : ℂ_[p]) * ((m : ℂ_[p]) ^ n *
            ∑ r ∈ Finset.range m, (((Polynomial.bernoulli (n + 1)).eval
              (((a : ℚ) / (F₁ : ℚ) + (r : ℚ)) / (m : ℚ)) : ℚ) : ℂ_[p]))
        = (m : ℂ_[p]) ^ (n + 1) *
            ∑ r ∈ Finset.range m, (((Polynomial.bernoulli (n + 1)).eval
              (((a : ℚ) / (F₁ : ℚ) + (r : ℚ)) / (m : ℚ)) : ℚ) : ℂ_[p]) := by
            rw [pow_succ]; ring
      _ = (m : ℂ_[p]) * (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F₁ : ℚ)) : ℚ) : ℂ_[p]) :=
            hraabe
  rw [Nat.cast_mul, mul_pow]
  linear_combination (F₁ : ℂ_[p]) ^ n *
    (χ (a : ZMod f) *
      (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (n + 1)) * hraabe'

private theorem summable_of_geom_bound [Fact p.Prime] {u : ℕ → ℂ_[p]} {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : ∀ n : ℕ, ‖u n‖ ≤ C * ρ ^ n) :
    Summable u := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hu
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C)

/-- Power-series expansion of `padicLFunctionNumer p χ F t` on `‖t‖ < padicPowerRadius p` with
geometrically decaying coefficients `‖c n‖ ≤ C * (padicBaseRatio p)^n`. -/
theorem exists_powerSeries_padicLFunctionNumer [hp : Fact p.Prime] {f : ℕ}
    (χ : DirichletCharacter ℂ_[p] f) {F : ℕ} (hFq : teichmullerConductor p ∣ F) :
    ∃ c : ℕ → ℂ_[p], ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, ‖c n‖ ≤ C * (padicBaseRatio p) ^ n) ∧
      ∀ t : ℂ_[p], ‖t‖ < padicPowerRadius p →
        padicLFunctionNumer p χ F t = ∑' n : ℕ, c n * t ^ n := by
  have hr0 : 0 ≤ padicBaseRatio p := padicBaseRatio_nonneg (p := p)
  have hnF : ‖(F : ℂ_[p])‖ ≤ (teichmullerConductor p : ℝ)⁻¹ := by
    obtain ⟨k, rfl⟩ := hFq
    rw [Nat.cast_mul, norm_mul, norm_teichmullerConductor]
    have hk : ‖(k : ℂ_[p])‖ ≤ 1 := norm_natCast_le_one_aux (p := p) k
    have hq0 : (0 : ℝ) ≤ (teichmullerConductor p : ℝ)⁻¹ := by positivity
    nlinarith
  set S : Finset ℕ := (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a)
  have hterm : ∀ a ∈ S,
      ∃ c : ℕ → ℂ_[p], ∃ C : ℝ, 0 ≤ C ∧
        (∀ n : ℕ, ‖c n‖ ≤ C * (padicBaseRatio p) ^ n) ∧
        ∀ t : ℂ_[p], ‖t‖ < padicPowerRadius p →
          diamondPow p a t *
            (∑' j : ℕ, padicBinom t j * ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j * (bernoulli j : ℂ_[p])) =
          ∑' n : ℕ, c n * t ^ n := by
    intro a ha
    have hpa : ¬ p ∣ a := (Finset.mem_filter.mp ha).2
    have hpa_int : ¬ (p : ℤ) ∣ (a : ℤ) := fun h ↦ hpa (Int.natCast_dvd_natCast.mp h)
    have hna : ‖(a : ℂ_[p])‖ = 1 := norm_natCast_eq_one_of_not_dvd hpa
    have hdiv : ‖(F : ℂ_[p]) / (a : ℂ_[p])‖ ≤ (teichmullerConductor p : ℝ)⁻¹ := by
      rwa [norm_div, hna, div_one]
    obtain ⟨a_seq, ha_bd, ha_eq⟩ := exists_powerSeries_of_padicBinom_tsum
      (w := fun k ↦ (diamondBracket p a - 1) ^ k) (C := 1) zero_le_one (fun k ↦ by
        rw [one_mul, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_diamondBracket_sub_one_le hpa_int) k)
    obtain ⟨b_seq, hb_bd, hb_eq⟩ := exists_powerSeries_of_padicBinom_tsum
      (w := fun j ↦ ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j * (bernoulli j : ℂ_[p]))
      (C := (p : ℝ)) (by positivity) (fun j ↦ by
        rw [norm_mul, norm_pow]
        calc ‖(F : ℂ_[p]) / (a : ℂ_[p])‖ ^ j * ‖(bernoulli j : ℂ_[p])‖
            ≤ ((teichmullerConductor p : ℝ)⁻¹) ^ j * (p : ℝ) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdiv j)
                (norm_bernoulli_le (p := p) j) (norm_nonneg _) (by positivity)
          _ = (p : ℝ) * ((teichmullerConductor p : ℝ)⁻¹) ^ j := mul_comm _ _)
    obtain ⟨c_seq, hc_bd, hc_eq⟩ := exists_powerSeries_mul zero_le_one (by positivity) ha_bd hb_bd
    refine ⟨c_seq, 1 * (p : ℝ), by positivity, hc_bd, fun t ht ↦ ?_⟩
    rw [diamondPow_of_not_dvd hpa_int, oneAddPow_def, ha_eq t ht]
    have hb_eq' : (∑' j : ℕ, padicBinom t j * ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j *
        (bernoulli j : ℂ_[p])) = ∑' m : ℕ, b_seq m * t ^ m := by
      simpa only [mul_assoc] using hb_eq t ht
    rw [hb_eq', hc_eq t ht]
  choose c_a C_a hC_a hbd_a heq_a using hterm
  refine ⟨fun n ↦ (1 / (F : ℂ_[p])) * ∑ a ∈ S.attach, χ (a.1 : ZMod f) * c_a a.1 a.2 n,
    ‖(1 / (F : ℂ_[p]))‖ * ∑ a ∈ S.attach, ‖χ (a.1 : ZMod f)‖ * C_a a.1 a.2,
    mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (norm_nonneg _) (hC_a a.1 a.2)),
    fun n ↦ ?_, fun t ht ↦ ?_⟩
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖∑ a ∈ S.attach, χ (a.1 : ZMod f) * c_a a.1 a.2 n‖
        ≤ ∑ a ∈ S.attach, ‖χ (a.1 : ZMod f) * c_a a.1 a.2 n‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ S.attach, (‖χ (a.1 : ZMod f)‖ * C_a a.1 a.2) * (padicBaseRatio p) ^ n := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hbd_a a.1 a.2 n) (norm_nonneg _)
      _ = (∑ a ∈ S.attach, ‖χ (a.1 : ZMod f)‖ * C_a a.1 a.2) * (padicBaseRatio p) ^ n :=
          (Finset.sum_mul _ _ _).symm
  · set ρ : ℝ := max ‖t‖ 1 * padicBaseRatio p
    have hρ0 : 0 ≤ ρ := mul_nonneg (by positivity) hr0
    have hρ1 : ρ < 1 := by
      simpa [ρ, padicBaseRatio, mul_div_assoc] using max_norm_mul_rpow_div_conductor_lt_one ht
    have hsum_a : ∀ a ∈ S.attach,
        Summable fun n : ℕ ↦ χ (a.1 : ZMod f) * c_a a.1 a.2 n * t ^ n := by
      intro a _
      refine summable_of_geom_bound (C := ‖χ (a.1 : ZMod f)‖ * C_a a.1 a.2) hρ0 hρ1 fun n ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (χ (a.1 : ZMod f)))
      have ht_le : ‖t‖ ^ n ≤ (max ‖t‖ 1) ^ n := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) n
      calc ‖c_a a.1 a.2 n‖ * ‖t‖ ^ n
          ≤ (C_a a.1 a.2 * (padicBaseRatio p) ^ n) * (max ‖t‖ 1) ^ n :=
            mul_le_mul (hbd_a a.1 a.2 n) ht_le (by positivity)
              (mul_nonneg (hC_a a.1 a.2) (pow_nonneg hr0 _))
        _ = C_a a.1 a.2 * ρ ^ n := by rw [mul_assoc, ← mul_pow, mul_comm (padicBaseRatio p)]
    rw [padicLFunctionNumer_def, ← Finset.sum_attach S]
    have hlin : (∑ a ∈ S.attach, χ (a.1 : ZMod f) * diamondPow p a.1 t *
        ∑' j : ℕ, padicBinom t j * ((F : ℂ_[p]) / (a.1 : ℂ_[p])) ^ j * (bernoulli j : ℂ_[p])) =
        ∑' n : ℕ, (∑ a ∈ S.attach, χ (a.1 : ZMod f) * c_a a.1 a.2 n) * t ^ n := by
      have h1 : (∑ a ∈ S.attach, χ (a.1 : ZMod f) * diamondPow p a.1 t *
          ∑' j : ℕ, padicBinom t j * ((F : ℂ_[p]) / (a.1 : ℂ_[p])) ^ j * (bernoulli j : ℂ_[p])) =
          ∑ a ∈ S.attach, ∑' n : ℕ, χ (a.1 : ZMod f) * c_a a.1 a.2 n * t ^ n := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mul_assoc, heq_a a.1 a.2 t ht, ← tsum_mul_left]
        exact tsum_congr fun n ↦ by ring
      rw [h1, ← Summable.tsum_finsetSum hsum_a]
      exact tsum_congr fun n ↦ (Finset.sum_mul _ _ _).symm
    rw [hlin, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring

/-- Independence of the auxiliary modulus `F`: `padicLFunctionNumer p χ F₁ t` equals
`padicLFunctionNumer p χ F₂ t` for any two nonzero multiples `F₁, F₂` of `q` and `f`, and all
`‖t‖ < padicPowerRadius p`. -/
theorem padicLFunctionNumer_eq [hp : Fact p.Prime] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ_[p] f) {F₁ F₂ : ℕ}
    (hF₁q : teichmullerConductor p ∣ F₁) (hF₁f : f ∣ F₁) (hF₁0 : F₁ ≠ 0)
    (hF₂q : teichmullerConductor p ∣ F₂) (hF₂f : f ∣ F₂) (hF₂0 : F₂ ≠ 0)
    {t : ℂ_[p]} (ht : ‖t‖ < padicPowerRadius p) :
    padicLFunctionNumer p χ F₁ t = padicLFunctionNumer p χ F₂ t := by
  have hr0 : 0 ≤ padicBaseRatio p := padicBaseRatio_nonneg (p := p)
  have hr1 : padicBaseRatio p < 1 := padicBaseRatio_lt_one (p := p)
  have hstep : ∀ {A B : ℕ}, teichmullerConductor p ∣ A → f ∣ A → A ≠ 0 → A ∣ B → B ≠ 0 →
      padicLFunctionNumer p χ B t = padicLFunctionNumer p χ A t := by
    intro A B hAq hAf hA0 hAB hB0
    obtain ⟨c₁, C₁, hC₁, hbd₁, heq₁⟩ := exists_powerSeries_padicLFunctionNumer χ (hAq.trans hAB)
    obtain ⟨c₂, C₂, hC₂, hbd₂, heq₂⟩ := exists_powerSeries_padicLFunctionNumer χ hAq
    set d : ℕ → ℂ_[p] := fun n ↦ c₁ n - c₂ n
    have hsd : Summable d := summable_of_geom_bound (C := max C₁ C₂) hr0 hr1 fun n ↦
      (norm_sub_le_max_aux (c₁ n) (c₂ n)).trans (max_le
        ((hbd₁ n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr0 _)))
        ((hbd₂ n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr0 _))))
    have hsum_t : ∀ s : ℂ_[p], ‖s‖ < padicPowerRadius p →
        padicLFunctionNumer p χ B s - padicLFunctionNumer p χ A s = ∑' n : ℕ, d n * s ^ n := by
      intro s hs
      rw [heq₁ s hs, heq₂ s hs]
      set ρ : ℝ := max ‖s‖ 1 * padicBaseRatio p
      have hρ0 : 0 ≤ ρ := mul_nonneg (by positivity) hr0
      have hρ1 : ρ < 1 := by
        simpa [ρ, padicBaseRatio, mul_div_assoc] using max_norm_mul_rpow_div_conductor_lt_one hs
      have hsm : ∀ (c : ℕ → ℂ_[p]) (C : ℝ), 0 ≤ C →
          (∀ n, ‖c n‖ ≤ C * (padicBaseRatio p) ^ n) → Summable fun n : ℕ ↦ c n * s ^ n := by
        intro c C hC hbd
        refine summable_of_geom_bound (C := C) hρ0 hρ1 fun n ↦ ?_
        rw [norm_mul, norm_pow]
        calc ‖c n‖ * ‖s‖ ^ n ≤ (C * (padicBaseRatio p) ^ n) * (max ‖s‖ 1) ^ n :=
              mul_le_mul (hbd n) (pow_le_pow_left₀ (norm_nonneg s) (le_max_left _ 1) n)
                (by positivity) (mul_nonneg hC (pow_nonneg hr0 _))
          _ = C * ρ ^ n := by rw [mul_assoc, ← mul_pow, mul_comm (padicBaseRatio p)]
      rw [← (hsm c₁ C₁ hC₁ hbd₁).tsum_sub (hsm c₂ C₂ hC₂ hbd₂)]
      exact tsum_congr fun n ↦ by simp [d, sub_mul]
    have hvan : ∀ m : ℕ, 1 ≤ m → (∑' n : ℕ, d n * ((p : ℂ_[p]) ^ m) ^ n) = 0 := by
      intro m hm
      have hpm_lt : ‖(p : ℂ_[p]) ^ m‖ < padicPowerRadius p := by
        rw [norm_pow, PadicComplex.norm_p]
        have hle : ((p : ℝ)⁻¹) ^ m ≤ 1 :=
          pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))
        exact hle.trans_lt one_lt_padicPowerRadius
      rw [← hsum_t ((p : ℂ_[p]) ^ m) hpm_lt]
      have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
      have hcast : ((p : ℂ_[p]) ^ m) = (((p ^ m - 1) + 1 : ℕ) : ℂ_[p]) := by
        rw [Nat.sub_add_cancel hpm_pos, Nat.cast_pow]
      rw [hcast, padicLFunctionNumer_natCast_succ_eq_of_dvd χ hAq hAf hA0 hAB hB0 (p ^ m - 1),
        sub_self]
    have hd0 := coeff_eq_zero_of_tsum_prime_pow_eq_zero hsd hvan
    have hdiff := hsum_t t ht
    simp only [hd0, zero_mul, tsum_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  set L : ℕ := Nat.lcm (teichmullerConductor p) f
  have hL0 : L ≠ 0 := Nat.lcm_ne_zero teichmullerConductor_ne_zero (NeZero.ne f)
  have h1 := hstep (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) hL0
    (Nat.lcm_dvd hF₁q hF₁f) hF₁0
  have h2 := hstep (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) hL0
    (Nat.lcm_dvd hF₂q hF₂f) hF₂0
  exact h1.trans h2.symm

/-- Washington's Theorem 5.11 formula for the `p`-adic `L`-function `L_p(s, χ)` at auxiliary
modulus `F`. -/
noncomputable def padicLFunctionAt (p : ℕ) [Fact p.Prime] {f : ℕ}
    (χ : DirichletCharacter ℂ_[p] f) (F : ℕ) (s : ℂ_[p]) : ℂ_[p] :=
  (1 / (s - 1)) * padicLFunctionNumer p χ F (1 - s)

theorem padicLFunctionAt_def [Fact p.Prime] {f : ℕ} (χ : DirichletCharacter ℂ_[p] f)
    (F : ℕ) (s : ℂ_[p]) :
    padicLFunctionAt p χ F s =
      (1 / (F : ℂ_[p])) * (1 / (s - 1)) *
        ∑ a ∈ (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a),
          χ (a : ZMod f) * diamondPow p a (1 - s) *
            ∑' j : ℕ, padicBinom (1 - s) j * ((F : ℂ_[p]) / (a : ℂ_[p])) ^ j *
              (bernoulli j : ℂ_[p]) := by
  unfold padicLFunctionAt padicLFunctionNumer
  ring

/-- The canonical Kubota–Leopoldt `p`-adic `L`-function `L_p(s, χ)` on `ℂ_[p]`, defined via
Washington's Theorem 5.11 at the minimal common multiple `lcm(q, f)`. -/
noncomputable def padicLFunction (p : ℕ) [Fact p.Prime] {f : ℕ}
    (χ : DirichletCharacter ℂ_[p] f) (s : ℂ_[p]) : ℂ_[p] :=
  padicLFunctionAt p χ (Nat.lcm (teichmullerConductor p) f) s

theorem padicLFunction_def [Fact p.Prime] {f : ℕ} (χ : DirichletCharacter ℂ_[p] f) (s : ℂ_[p]) :
    padicLFunction p χ s = padicLFunctionAt p χ (Nat.lcm (teichmullerConductor p) f) s := by
  rfl

/-- **Washington's Theorem 5.11**: for any positive multiple `F` of `q` and `f`, and any
`s ∈ ℂ_[p]` with `‖s‖ < q p^(-1/(p-1))`, `L_p(s, χ) = padicLFunctionAt p χ F s`. -/
theorem padicLFunction_eq_at [Fact p.Prime] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ_[p] f) {F : ℕ}
    (hFq : teichmullerConductor p ∣ F) (hFf : f ∣ F) (hF0 : F ≠ 0)
    {s : ℂ_[p]} (hs : ‖s‖ < padicPowerRadius p) :
    padicLFunction p χ s = padicLFunctionAt p χ F s := by
  rw [padicLFunction_def, padicLFunctionAt, padicLFunctionAt]
  congr 1
  have ht : ‖1 - s‖ < padicPowerRadius p :=
    (norm_sub_le_max_aux 1 s).trans_lt (max_lt (by simpa using one_lt_padicPowerRadius) hs)
  exact padicLFunctionNumer_eq χ (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
    (Nat.lcm_ne_zero teichmullerConductor_ne_zero (NeZero.ne f)) hFq hFf hF0 ht

/-- Kubota–Leopoldt interpolation at negative integers `s = 1 - (n + 1)`:
`L_p(1 - (n+1), χ) = -((n+1)⁻¹) * F^n * ∑_{a=1, p ∤ a}^F χ(a) ω(a)^{-(n+1)} B_{n+1}(a/F)`. -/
theorem padicLFunction_one_sub_natCast_succ [hp : Fact p.Prime] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ_[p] f) {F : ℕ}
    (hFq : teichmullerConductor p ∣ F) (hFf : f ∣ F) (hF0 : F ≠ 0) (n : ℕ) :
    padicLFunction p χ (1 - ((n + 1 : ℕ) : ℂ_[p])) =
      -((n + 1 : ℕ) : ℂ_[p])⁻¹ * ((F : ℂ_[p]) ^ n) *
        ∑ a ∈ (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a),
          χ (a : ZMod f) *
            (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (n + 1) *
            (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p]) := by
  have hs : ‖(1 : ℂ_[p]) - ((n + 1 : ℕ) : ℂ_[p])‖ < padicPowerRadius p := by
    refine (norm_sub_le_max_aux 1 _).trans_lt (max_lt ?_ ?_)
    · simpa using one_lt_padicPowerRadius
    · have h1 : ‖((n + 1 : ℕ) : ℂ_[p])‖ ≤ 1 := norm_natCast_le_one_aux (p := p) (n + 1)
      exact h1.trans_lt one_lt_padicPowerRadius
  rw [padicLFunction_eq_at χ hFq hFf hF0 hs, padicLFunctionAt]
  have h1 : (1 : ℂ_[p]) - (1 - ((n + 1 : ℕ) : ℂ_[p])) = ((n + 1 : ℕ) : ℂ_[p]) := by ring
  have h2 : (1 : ℂ_[p]) - ((n + 1 : ℕ) : ℂ_[p]) - 1 = -((n + 1 : ℕ) : ℂ_[p]) := by ring
  rw [h1, h2, padicLFunctionNumer_natCast_succ χ hF0 n]
  rw [one_div, inv_neg, mul_assoc]

/-- The `p`-adic `L`-function `L_p(s, χ)` vanishes identically on `‖s‖ < q p^(-1/(p-1))` for every
odd Dirichlet character `χ`. -/
theorem padicLFunction_eq_zero_of_odd [hp : Fact p.Prime] {f : ℕ} [NeZero f]
    {χ : DirichletCharacter ℂ_[p] f} (hodd : χ.Odd)
    {s : ℂ_[p]} (hs : ‖s‖ < padicPowerRadius p) :
    padicLFunction p χ s = 0 := by
  set F : ℕ := Nat.lcm (teichmullerConductor p) f
  have hFq : teichmullerConductor p ∣ F := Nat.dvd_lcm_left _ _
  have hFf : f ∣ F := Nat.dvd_lcm_right _ _
  have hF0 : F ≠ 0 := Nat.lcm_ne_zero teichmullerConductor_ne_zero (NeZero.ne f)
  have hpF : p ∣ F := dvd_teichmullerConductor.trans hFq
  obtain ⟨c, C, hC, hbd, heq⟩ := exists_powerSeries_padicLFunctionNumer χ hFq
  have hsc : Summable c := summable_of_geom_bound
    (padicBaseRatio_nonneg (p := p)) (padicBaseRatio_lt_one (p := p)) hbd
  have hvan_nat : ∀ n : ℕ, padicLFunctionNumer p χ F ((n + 1 : ℕ) : ℂ_[p]) = 0 := by
    intro n
    rw [padicLFunctionNumer_natCast_succ χ hF0 n]
    set S := (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a)
    set g : ℕ → ℂ_[p] := fun a ↦
      χ (a : ZMod f) *
        (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (n + 1) *
        (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p])
    have hsum_neg : ∑ a ∈ S, g a = -(∑ a ∈ S, g a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun a _ ↦ F - a) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
        have haF : a < F := lt_of_le_of_ne ha.1.2 (by rintro rfl; exact ha.2 hpF)
        refine ⟨⟨by omega, by omega⟩, fun h ↦ ha.2 ?_⟩
        have hpF' : p ∣ a + (F - a) := by rwa [Nat.add_sub_of_le ha.1.2]
        exact (Nat.dvd_add_left h).mp hpF'
      · intro a₁ ha₁ a₂ ha₂ heq'
        rw [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
        omega
      · intro b hb
        rw [Finset.mem_filter, Finset.mem_Icc] at hb
        have hbF : b < F := lt_of_le_of_ne hb.1.2 (by rintro rfl; exact hb.2 hpF)
        refine ⟨F - b, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, fun h ↦ hb.2 ?_⟩
        have hpF' : p ∣ b + (F - b) := by rwa [Nat.add_sub_of_le hb.1.2]
        exact (Nat.dvd_add_left h).mp hpF'
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_Icc] at ha
        dsimp only [g]
        have hFsub_f : ((F - a : ℕ) : ZMod f) = -(a : ZMod f) := by
          obtain ⟨k, hk⟩ := hFf
          rw [Nat.cast_sub ha.1.2, hk, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]
        have hFsub_q : ((F - a : ℕ) : ZMod (teichmullerConductor p)) =
            -(a : ZMod (teichmullerConductor p)) := by
          obtain ⟨k, hk⟩ := hFq
          rw [Nat.cast_sub ha.1.2, hk, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]
        have hχ : χ ((F - a : ℕ) : ZMod f) = -χ (a : ZMod f) := by
          rw [hFsub_f, show -(a : ZMod f) = (-1 : ZMod f) * (a : ZMod f) by ring, map_mul, hodd]
          ring
        have hω : teichmullerDirichletChar p ((F - a : ℕ) : ZMod (teichmullerConductor p)) =
            -teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)) := by
          rw [hFsub_q, show -(a : ZMod (teichmullerConductor p)) =
            (-1 : ZMod (teichmullerConductor p)) * (a : ZMod (teichmullerConductor p)) by ring,
            map_mul, teichmullerDirichletChar_odd]
          ring
        have hrat : ((F - a : ℕ) : ℚ) / (F : ℚ) = 1 - (a : ℚ) / (F : ℚ) := by
          have hFq0 : (F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hF0
          rw [Nat.cast_sub ha.1.2]
          field_simp [hFq0]
        have hB :
            (((Polynomial.bernoulli (n + 1)).eval (((F - a : ℕ) : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p]) =
            (-1 : ℂ_[p]) ^ (n + 1) *
              (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p]) := by
          rw [hrat, Polynomial.bernoulli_eval_one_sub]
          push_cast; rfl
        rw [hχ, hω, hB, inv_neg, neg_pow]
        have hsq : (-1 : ℂ_[p]) ^ (n + 1) * (-1 : ℂ_[p]) ^ (n + 1) = 1 := by
          rw [← mul_pow]
          norm_num
        linear_combination
          -(χ (a : ZMod f) *
            (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (n + 1) *
            (((Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p])) * hsq
    have hsum0 : ∑ a ∈ S, g a = 0 := by
      have : (2 : ℂ_[p]) * (∑ a ∈ S, g a) = 0 := by linear_combination hsum_neg
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    rw [hsum0, mul_zero]
  have hvan : ∀ m : ℕ, 1 ≤ m → (∑' n : ℕ, c n * ((p : ℂ_[p]) ^ m) ^ n) = 0 := by
    intro m hm
    have hpm_lt : ‖(p : ℂ_[p]) ^ m‖ < padicPowerRadius p := by
      rw [norm_pow, PadicComplex.norm_p]
      have hle : ((p : ℝ)⁻¹) ^ m ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))
      exact hle.trans_lt one_lt_padicPowerRadius
    rw [← heq ((p : ℂ_[p]) ^ m) hpm_lt]
    have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
    have hcast : ((p : ℂ_[p]) ^ m) = (((p ^ m - 1) + 1 : ℕ) : ℂ_[p]) := by
      rw [Nat.sub_add_cancel hpm_pos, Nat.cast_pow]
    rw [hcast]
    exact hvan_nat (p ^ m - 1)
  have hc0 := coeff_eq_zero_of_tsum_prime_pow_eq_zero hsc hvan
  have ht : ‖1 - s‖ < padicPowerRadius p :=
    (norm_sub_le_max_aux 1 s).trans_lt (max_lt (by simpa using one_lt_padicPowerRadius) hs)
  rw [padicLFunction_def, padicLFunctionAt, heq (1 - s) ht]
  simp [hc0]

/-- The `i`-th branch `ζ_{p, i}(s) = L_p(s, ω^{1 - i})` of the `p`-adic zeta function. -/
noncomputable def padicZetaBranch (p : ℕ) [Fact p.Prime] (i : ℕ) (s : ℂ_[p]) : ℂ_[p] :=
  padicLFunction p (teichmullerPow p (1 - (i : ℤ))) s

theorem padicZetaBranch_def [Fact p.Prime] (i : ℕ) (s : ℂ_[p]) :
    padicZetaBranch p i s = padicLFunction p (teichmullerPow p (1 - (i : ℤ))) s := by
  rfl

end PadicComplex

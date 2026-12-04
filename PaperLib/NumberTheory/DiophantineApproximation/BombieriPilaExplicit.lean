module

public import PaperLib.NumberTheory.DiophantineApproximation.BombieriPila

import PaperLib.NumberTheory.DiophantineApproximation.BombieriPilaDet
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Explicit Bombieri--Pila Bound for Irreducible Affine Plane Curves

This module establishes the literal explicit Bombieri--Pila bound for integer lattice points
in `{0, …, N}^2` lying on an irreducible (or absolutely irreducible) affine plane curve over `ℚ`
of degree `r ≥ 2` whenever `exp(r ^ 6) ≤ N`:
`#{(x, y) ∈ {0, …, N}^2 : F(x, y) = 0} ≤ N ^ (1 / r) * exp(12 * √(r * log N * log (log N)))`.

The proof is unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and combines the algebraic and `p`-adic determinant primitives of
`PaperLib.NumberTheory.DiophantineApproximation.BombieriPilaDet` with Chebyshev's explicit
estimates on `θ(x)` from `Mathlib.NumberTheory.Chebyshev`:

1. After shearing `F` and clearing denominators (`MvPolynomial.exists_shear_primitive_int`),
   the large-height dichotomy (`MvPolynomial.exists_aux_poly_of_large_coeff`) bounds the point
   count by `2 * r ^ 3`.
2. In the bounded-height regime, singular points contribute at most `2 * r ^ 3`
   (`MvPolynomial.card_singular_zeros_le_of_irreducible`). Taking auxiliary degree
   `D = ⌈√(log N)⌉₊` and monomial basis `{m : m 0 + m 1 ≤ D, m 0 < r}`, the exponent ratio is
   at most `α = 1 / r + 2 / D` and the factorial satisfies `s! ≤ 2 ^ (s * (s - 1) / 2)`.
3. For `P = ⌈2 * ((r + 1) * N) ^ α⌉₊`, Chebyshev's bounds on `θ(5 * P) - θ(P)` supply a pool
   of `11 * r ^ 4` primes in `(P, 5 * P]` whose product exceeds `N ^ (11 * r ^ 3)`, covering all
   regular points by smooth mod-`p` residue classes of cardinality at most `2 * r ^ 2 * D` each.

## Main declarations

- `MvPolynomial.card_affineBoxPoints_le_bombieriPila_of_irreducible`: explicit Bombieri--Pila
  bound for irreducible `F : MvPolynomial (Fin 2) ℚ` of total degree `r ≥ 2` and `exp(r ^ 6) ≤ N`.
- `MvPolynomial.card_affineBoxPoints_le_bombieriPila_of_absIrreducible`: specialization for
  absolutely irreducible curves (`Irreducible (F.map (algebraMap ℚ ℂ))`).
- `MvPolynomial.irreducible_map_complex_parabola`: active non-vacuity witness showing that the
  parabola `X 1 - X 0 ^ 2` is absolutely irreducible over `ℂ`.
-/

@[expose] public section

open scoped Polynomial

namespace MvPolynomial

/-! ### Part 1: Elementary Analytic Inequalities and Chebyshev Prime Pool -/

section AnalyticAndChebyshev

private lemma pow_four_div_24_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at h
  have h0 : 0 ≤ x ^ 0 / ((1 : ℕ) : ℝ) + x ^ 1 / ((1 : ℕ) : ℝ) +
      x ^ 2 / ((2 : ℕ) : ℝ) + x ^ 3 / ((6 : ℕ) : ℝ) := by positivity
  norm_num at h h0 ⊢
  linarith

private lemma two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (n + 1), by nlinarith⟩
  · exact ⟨n * (k + 1), by nlinarith⟩

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, mul_comm]
    exact two_dvd_mul_succ m

private lemma factorial_le_two_pow_choose_two (s : ℕ) : s.factorial ≤ 2 ^ (s * (s - 1) / 2) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    have hstep : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
      rcases two_dvd_mul_pred n with ⟨t, ht⟩
      have hmul : (n + 1) * n = 2 * (n + t) := by
        cases n with
        | zero => simp at ht; omega
        | succ m =>
          rw [Nat.add_sub_cancel] at ht
          linarith [show (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m by ring]
      rw [hmul, ht, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hstep, pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self (n := n)) ih

private lemma sum_log_primes_Ioc_eq_theta_sub (P : ℕ) :
    ∑ p ∈ (Finset.Ioc P (5 * P)).filter Nat.Prime, Real.log (p : ℝ) =
      Chebyshev.theta ((5 * P : ℕ) : ℝ) - Chebyshev.theta (P : ℝ) := by
  classical
  rw [Chebyshev.theta_eq_sum_primesLE_log (5 * P), Chebyshev.theta_eq_sum_primesLE_log P]
  have hunion : Nat.primesLE (5 * P) =
      Nat.primesLE P ∪ (Finset.Ioc P (5 * P)).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hle, hp⟩
      rcases le_or_gt p P with h | h
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨⟨h, hle⟩, hp⟩
    · rintro (⟨hle, hp⟩ | ⟨⟨_, hle⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hle, hp⟩
  have hdisj : Disjoint (Nat.primesLE P) ((Finset.Ioc P (5 * P)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Nat.mem_primesLE.mp hp1).1
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma card_primes_Ioc_ge_sqrt {P : ℕ} (hP : 2 ^ 28 ≤ P) :
    Real.sqrt (P : ℝ) ≤ (((Finset.Ioc P (5 * P)).filter Nat.Prime).card : ℝ) := by
  have hP_real : (2 ^ 28 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have h5P_pos : (0 : ℝ) < 5 * (P : ℝ) := by linarith
  set u : ℝ := Real.sqrt (Real.sqrt (5 * (P : ℝ)))
  have hu2 : u ^ 2 = Real.sqrt (5 * (P : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = 5 * (P : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (5 * (P : ℝ))) ^ 2 := by rw [hu2]
      _ = 5 * (P : ℝ) := Real.sq_sqrt h5P_pos.le
  have hu_ge80 : (80 : ℝ) ≤ u := by
    have h1 : (80 : ℝ) ^ 2 ≤ Real.sqrt (5 * (P : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (80 : ℝ) ^ 4 ≤ 2 ^ 28 := by norm_num
      nlinarith
    exact Real.le_sqrt_of_sq_le h1
  have hu_pos : 0 < u := by linarith
  have hlog5P : Real.log (5 * (P : ℝ)) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlog5P1 : Real.log (5 * (P : ℝ) + 1) ≤ 8 * u := by
    have hle : 5 * (P : ℝ) + 1 ≤ (2 * u) ^ 4 := by
      have : (2 * u) ^ 4 = 16 * u ^ 4 := by ring
      rw [this, hu4]; linarith
    calc Real.log (5 * (P : ℝ) + 1)
      _ ≤ Real.log ((2 * u) ^ 4) := Real.log_le_log (by linarith) hle
      _ = 4 * Real.log (2 * u) := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * (2 * u - 1) := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * u)]
      _ ≤ 8 * u := by linarith
  have htheta5P := Chebyshev.theta_ge (5 * P)
  have hthetaP := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg P)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h5P_cast : ((5 * P : ℕ) : ℝ) = 5 * (P : ℝ) := by push_cast; ring
  rw [h5P_cast] at htheta5P
  rw [hlog4] at hthetaP
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have herr_le : Real.log (5 * (P : ℝ) + 1) + 2 * Real.sqrt (5 * (P : ℝ)) * Real.log (5 * (P : ℝ)) ≤
      (P : ℝ) := by
    have h1 : 2 * Real.sqrt (5 * (P : ℝ)) * Real.log (5 * (P : ℝ)) ≤ 8 * u ^ 3 := by
      rw [← hu2]
      have : 2 * u ^ 2 * Real.log (5 * (P : ℝ)) ≤ 2 * u ^ 2 * (4 * u) :=
        mul_le_mul_of_nonneg_left hlog5P (by positivity)
      linarith
    have h2 : 8 * u + 8 * u ^ 3 ≤ 16 * u ^ 3 := by
      have : u ≤ u ^ 3 := by nlinarith
      linarith
    have h3 : 16 * u ^ 3 ≤ u ^ 4 / 5 := by
      have : 80 * u ^ 3 ≤ u * u ^ 3 := mul_le_mul_of_nonneg_right hu_ge80 (by positivity)
      linarith [show u * u ^ 3 = u ^ 4 by ring]
    linarith [hu4]
  have hsum_ge : (P : ℝ) ≤ ∑ p ∈ (Finset.Ioc P (5 * P)).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [sum_log_primes_Ioc_eq_theta_sub, h5P_cast]
    have h3log2 : 2 * (P : ℝ) ≤ 3 * (P : ℝ) * Real.log 2 := by nlinarith
    linarith
  have hsum_le : ∑ p ∈ (Finset.Ioc P (5 * P)).filter Nat.Prime, Real.log (p : ℝ) ≤
      (((Finset.Ioc P (5 * P)).filter Nat.Prime).card : ℝ) * (4 * u) := by
    calc ∑ p ∈ (Finset.Ioc P (5 * P)).filter Nat.Prime, Real.log (p : ℝ)
      _ ≤ ∑ _p ∈ (Finset.Ioc P (5 * P)).filter Nat.Prime, (4 * u) :=
          Finset.sum_le_sum fun p hp ↦ by
            have hp_pos : (0 : ℝ) < (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hp).2.pos
            have hp_le : (p : ℝ) ≤ 5 * (P : ℝ) := by
              have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
              exact_mod_cast hle
            exact (Real.log_le_log hp_pos hp_le).trans hlog5P
      _ = (((Finset.Ioc P (5 * P)).filter Nat.Prime).card : ℝ) * (4 * u) := by simp
  have hcard_ge_u2 : u ^ 2 ≤ (((Finset.Ioc P (5 * P)).filter Nat.Prime).card : ℝ) := by
    have h1 : u ^ 4 / 5 ≤ (((Finset.Ioc P (5 * P)).filter Nat.Prime).card : ℝ) * (4 * u) := by
      linarith [hu4]
    have h2 : u ^ 2 * (4 * u) ≤ u ^ 4 / 5 := by
      have : 20 * u ^ 3 ≤ u * u ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith : (20 : ℝ) ≤ u) (by positivity)
      linarith [show u * u ^ 3 = u ^ 4 by ring, show u ^ 2 * (4 * u) = 4 * u ^ 3 by ring]
    exact le_of_mul_le_mul_right (h2.trans h1) (by positivity : 0 < 4 * u)
  calc Real.sqrt (P : ℝ)
    _ ≤ Real.sqrt (5 * (P : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    _ = u ^ 2 := hu2.symm
    _ ≤ (((Finset.Ioc P (5 * P)).filter Nat.Prime).card : ℝ) := hcard_ge_u2

private lemma exists_chebyshev_prime_pool {r P : ℕ} (hr : 2 ≤ r)
    (hP_exp : Real.exp ((r : ℝ) ^ 5) ≤ (P : ℝ)) :
    ∃ Pset : Finset ℕ, Pset.card = 11 * r ^ 4 ∧
      ∀ p ∈ Pset, p.Prime ∧ P < p ∧ p ≤ 5 * P := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr5_ge32 : (32 : ℝ) ≤ (r : ℝ) ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ (r : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hrR 5
  have hP_ge28 : 2 ^ 28 ≤ P := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2pow : ((2 ^ 28 : ℕ) : ℝ) ≤ Real.exp 32 := by
      calc ((2 ^ 28 : ℕ) : ℝ) = (2 : ℝ) ^ 28 := by norm_num
        _ ≤ (2 : ℝ) ^ 32 := by norm_num
        _ ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
        _ = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num
    have hP_real : ((2 ^ 28 : ℕ) : ℝ) ≤ (P : ℝ) :=
      h2pow.trans ((Real.exp_le_exp.mpr hr5_ge32).trans hP_exp)
    exact_mod_cast hP_real
  have hsqrtP_ge : Real.exp ((r : ℝ) ^ 5 / 2) ≤ Real.sqrt (P : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_nat_mul]
    simpa [show (2 : ℝ) * ((r : ℝ) ^ 5 / 2) = (r : ℝ) ^ 5 by ring] using hP_exp
  have hm_le_exp : ((11 * r ^ 4 : ℕ) : ℝ) ≤ Real.exp ((r : ℝ) ^ 5 / 2) := by
    have hpow := pow_four_div_24_le_exp (show (0 : ℝ) ≤ (r : ℝ) ^ 5 / 2 by positivity)
    have hr16 : (65536 : ℝ) ≤ (r : ℝ) ^ 16 := by
      calc (65536 : ℝ) = 2 ^ 16 := by norm_num
        _ ≤ (r : ℝ) ^ 16 := pow_le_pow_left₀ (by norm_num) hrR 16
    have hcalc : ((11 * r ^ 4 : ℕ) : ℝ) ≤ ((r : ℝ) ^ 5 / 2) ^ 4 / 24 := by
      rw [show ((11 * r ^ 4 : ℕ) : ℝ) = 11 * (r : ℝ) ^ 4 by push_cast; ring,
        show ((r : ℝ) ^ 5 / 2) ^ 4 / 24 = ((r : ℝ) ^ 16 / 384) * (r : ℝ) ^ 4 by ring]
      have : (11 : ℝ) ≤ (r : ℝ) ^ 16 / 384 := by linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact hcalc.trans hpow
  have hcard_ge : 11 * r ^ 4 ≤ ((Finset.Ioc P (5 * P)).filter Nat.Prime).card := by
    have hR : ((11 * r ^ 4 : ℕ) : ℝ) ≤ (((Finset.Ioc P (5 * P)).filter Nat.Prime).card : ℝ) :=
      hm_le_exp.trans (hsqrtP_ge.trans (card_primes_Ioc_ge_sqrt hP_ge28))
    exact_mod_cast hR
  obtain ⟨Pset, hPset_sub, hPset_card⟩ := Finset.exists_subset_card_eq hcard_ge
  refine ⟨Pset, hPset_card, fun p hp ↦ ?_⟩
  rcases Finset.mem_filter.mp (hPset_sub hp) with ⟨hIoc, hp_prime⟩
  rcases Finset.mem_Ioc.mp hIoc with ⟨hgt, hle⟩
  exact ⟨hp_prime, hgt, hle⟩

end AnalyticAndChebyshev

/-! ### Part 2: Monomial Basis Combinatorics and Explicit Determinant Threshold -/

section MonomialBasisAndThreshold

private noncomputable def explicitMonomialBasis (d D : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (NumberField.monomialBox 2 D).filter fun m ↦ m 0 < d

private lemma mem_explicitMonomialBasis {d D : ℕ} {m : Fin 2 →₀ ℕ} :
    m ∈ explicitMonomialBasis d D ↔ m 0 + m 1 ≤ D ∧ m 0 < d := by
  simp only [explicitMonomialBasis, Finset.mem_filter, NumberField.mem_monomialBox,
    Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma card_explicitMonomialBasis {d D : ℕ} (hdD : d ≤ D) :
    (explicitMonomialBasis d D).card = d * (D + 1) - d * (d - 1) / 2 := by
  classical
  have hpart : (explicitMonomialBasis d D).card =
      ∑ a ∈ Finset.range d, ((explicitMonomialBasis d D).filter fun m ↦ m 0 = a).card :=
    Finset.card_eq_sum_card_fiberwise fun m hm ↦
      Finset.mem_range.mpr (mem_explicitMonomialBasis.mp hm).2
  have hfiber : ∀ a ∈ Finset.range d,
      ((explicitMonomialBasis d D).filter fun m ↦ m 0 = a).card = D + 1 - a := by
    intro a ha
    have ha_lt : a < d := Finset.mem_range.mp ha
    rw [← Finset.card_range (D + 1 - a)]
    refine Finset.card_bij (fun m _ ↦ m 1) ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmB, _⟩
      have hdeg := (mem_explicitMonomialBasis.mp hmB).1
      rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ hEq
      ext i; fin_cases i
      · exact (Finset.mem_filter.mp hm₁).2.trans (Finset.mem_filter.mp hm₂).2.symm
      · exact hEq
    · intro b hb
      have hb_lt : b < D + 1 - a := Finset.mem_range.mp hb
      refine ⟨Finsupp.single 0 a + Finsupp.single 1 b, ?_, by simp⟩
      rw [Finset.mem_filter, mem_explicitMonomialBasis]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      exact ⟨⟨by omega, ha_lt⟩, trivial⟩
  rw [hpart, Finset.sum_congr rfl hfiber]
  have hsum_add : (∑ a ∈ Finset.range d, (D + 1 - a)) + ∑ a ∈ Finset.range d, a =
      ∑ _a ∈ Finset.range d, (D + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha ↦ by have := Finset.mem_range.mp ha; omega
  rw [Finset.sum_range_id, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_add
  exact Nat.eq_sub_of_add_eq hsum_add

private lemma sum_degree_explicitMonomialBasis_le (d D : ℕ) :
    ∑ m ∈ explicitMonomialBasis d D, (m 0 + m 1) ≤ d * D * (D + 1) / 2 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin 2 →₀ ℕ ↦ m 0)
    (fun m hm ↦ Finset.mem_range.mpr (mem_explicitMonomialBasis.mp hm).2)]
  have hfiber : ∀ a ∈ Finset.range d,
      ∑ m ∈ (explicitMonomialBasis d D).filter (fun m ↦ m 0 = a), (m 0 + m 1) ≤
        D * (D + 1) / 2 := fun a _ ↦ by
    let fa := (explicitMonomialBasis d D).filter (fun m ↦ m 0 = a)
    have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ ↦ m 0 + m 1) (fa : Set (Fin 2 →₀ ℕ)) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h01 := (Finset.mem_filter.mp hm₁).2
      have h02 := (Finset.mem_filter.mp hm₂).2
      have h1 : m₁ 1 = m₂ 1 := by dsimp only at heq; omega
      ext i; fin_cases i
      · exact h01.trans h02.symm
      · exact h1
    have himg : fa.image (fun m : Fin 2 →₀ ℕ ↦ m 0 + m 1) ⊆ Finset.range (D + 1) := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      have hdeg := (mem_explicitMonomialBasis.mp (Finset.mem_filter.mp hm).1).1
      rw [Finset.mem_range]; omega
    calc ∑ m ∈ fa, (m 0 + m 1)
      _ = ∑ k ∈ fa.image (fun m : Fin 2 →₀ ℕ ↦ m 0 + m 1), id k :=
          (Finset.sum_image (f := id) hinj).symm
      _ ≤ ∑ k ∈ Finset.range (D + 1), k := Finset.sum_le_sum_of_subset himg
      _ = D * (D + 1) / 2 := by rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  calc ∑ a ∈ Finset.range d,
        ∑ m ∈ (explicitMonomialBasis d D).filter (fun m ↦ m 0 = a), (m 0 + m 1)
    _ ≤ ∑ _a ∈ Finset.range d, (D * (D + 1) / 2) := Finset.sum_le_sum hfiber
    _ = d * (D * (D + 1) / 2) := by simp
    _ ≤ d * D * (D + 1) / 2 := by
        rcases two_dvd_mul_succ D with ⟨t, ht⟩
        rw [ht, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [show d * D * (D + 1) = 2 * (d * t) by
          calc d * D * (D + 1) = d * (D * (D + 1)) := by ring
            _ = d * (2 * t) := by rw [ht]
            _ = 2 * (d * t) := by ring, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma explicitMonomialBasis_exponent_le {r D : ℕ} (hr : 2 ≤ r) (hD : r ^ 3 ≤ D) :
    let Bset := explicitMonomialBasis r D
    let s := Bset.card
    let K := s * (s - 1) / 2
    let E := ∑ m ∈ Bset, (m 0 + m 1)
    0 < K ∧ (E : ℝ) ≤ (1 / (r : ℝ) + 2 / (D : ℝ)) * (K : ℝ) := by
  intro Bset s K E
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hD_geR : (r : ℝ) ^ 3 ≤ (D : ℝ) := by exact_mod_cast hD
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD_geR
  have hr_le_D : r ≤ D := le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) r) hD
  have hs_eq : s = r * (D + 1) - r * (r - 1) / 2 := card_explicitMonomialBasis hr_le_D
  have hsub_le : r * (r - 1) / 2 ≤ r * (D + 1) := by
    have h1 : r * (r - 1) ≤ r * (D + 1) := Nat.mul_le_mul_left r (by omega)
    exact (Nat.div_le_self _ _).trans h1
  have hr_half_cast : ((r * (r - 1) / 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
    have hcast := congrArg (Nat.cast : ℕ → ℝ) (Nat.mul_div_cancel' (two_dvd_mul_pred r))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)] at hcast
    simp only [Nat.cast_ofNat, Nat.cast_one] at hcast
    linarith
  have hs_real : (s : ℝ) = (r : ℝ) * ((D : ℝ) + 1) - (r : ℝ) * ((r : ℝ) - 1) / 2 := by
    have hcast : (s : ℝ) = ((r * (D + 1) : ℕ) : ℝ) - ((r * (r - 1) / 2 : ℕ) : ℝ) := by
      rw [hs_eq, Nat.cast_sub hsub_le]
    rw [hcast, hr_half_cast]; push_cast; ring
  have hs1_ge : (r : ℝ) * ((D : ℝ) - (r : ℝ) / 2) ≤ (s : ℝ) - 1 := by
    rw [hs_real]
    have : 0 ≤ 3 * (r : ℝ) - 2 := by linarith
    nlinarith
  have hD_sub_pos : (0 : ℝ) < (D : ℝ) - (r : ℝ) / 2 := by nlinarith
  have hs_ge2 : 2 ≤ s := by
    have : (2 : ℝ) ≤ (s : ℝ) := by nlinarith
    exact_mod_cast this
  have hK_pos : 0 < K := by
    have h2 : 2 ≤ s * (s - 1) :=
      le_trans hs_ge2 (Nat.le_mul_of_pos_right s (by omega : 1 ≤ s - 1))
    dsimp only [K]; omega
  refine ⟨hK_pos, ?_⟩
  have hK_cast : (K : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
    have hcast := congrArg (Nat.cast : ℕ → ℝ) (Nat.mul_div_cancel' (two_dvd_mul_pred s))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s)] at hcast
    simp only [Nat.cast_ofNat, Nat.cast_one] at hcast
    dsimp only [K]; linarith
  have hE_le : (E : ℝ) ≤ (r : ℝ) * (D : ℝ) * ((D : ℝ) + 1) / 2 := by
    have h2 : 2 ∣ r * D * (D + 1) := by
      rw [mul_assoc]; exact dvd_mul_of_dvd_right (two_dvd_mul_succ D) r
    have hcast : ((r * D * (D + 1) / 2 : ℕ) : ℝ) = (r : ℝ) * (D : ℝ) * ((D : ℝ) + 1) / 2 := by
      have h3 := congrArg (Nat.cast : ℕ → ℝ) (Nat.mul_div_cancel' h2)
      push_cast at h3; linarith
    rw [← hcast]
    exact_mod_cast sum_degree_explicitMonomialBasis_le r D
  rw [hK_cast]
  suffices hmain : (r : ℝ) * (D : ℝ) * ((D : ℝ) + 1) ≤
      (1 / (r : ℝ) + 2 / (D : ℝ)) * ((s : ℝ) * ((s : ℝ) - 1)) by linarith
  have hprod_ge : ((r : ℝ) * ((D : ℝ) - (r : ℝ) / 2)) ^ 2 ≤ (s : ℝ) * ((s : ℝ) - 1) := by
    rw [sq]
    exact mul_le_mul (by linarith) hs1_ge (by positivity) (by linarith)
  have hkey : (D : ℝ) ^ 2 * ((D : ℝ) + 1) ≤
      ((D : ℝ) + 2 * (r : ℝ)) * ((D : ℝ) - (r : ℝ) / 2) ^ 2 := by
    have hdiff : ((D : ℝ) + 2 * (r : ℝ)) * ((D : ℝ) - (r : ℝ) / 2) ^ 2 -
        (D : ℝ) ^ 2 * ((D : ℝ) + 1) =
        (D : ℝ) * (((r : ℝ) - 1) * (D : ℝ) - (7 / 4 : ℝ) * (r : ℝ) ^ 2) + (r : ℝ) ^ 3 / 2 := by
      ring
    have h2r2 : 2 * (r : ℝ) ^ 2 ≤ (D : ℝ) := by nlinarith
    have hbr : (7 / 4 : ℝ) * (r : ℝ) ^ 2 ≤ ((r : ℝ) - 1) * (D : ℝ) := by nlinarith
    have hpos : 0 ≤ (D : ℝ) * (((r : ℝ) - 1) * (D : ℝ) - (7 / 4 : ℝ) * (r : ℝ) ^ 2) +
        (r : ℝ) ^ 3 / 2 := by positivity
    linarith
  have halg : (1 / (r : ℝ) + 2 / (D : ℝ)) * (((r : ℝ) * ((D : ℝ) - (r : ℝ) / 2)) ^ 2) =
      ((r : ℝ) / (D : ℝ)) * (((D : ℝ) + 2 * (r : ℝ)) * ((D : ℝ) - (r : ℝ) / 2) ^ 2) := by
    field_simp [hr_pos.ne', hD_pos.ne']
  have hlhs : (r : ℝ) * (D : ℝ) * ((D : ℝ) + 1) =
      ((r : ℝ) / (D : ℝ)) * ((D : ℝ) ^ 2 * ((D : ℝ) + 1)) := by
    field_simp [hD_pos.ne']
  calc (r : ℝ) * (D : ℝ) * ((D : ℝ) + 1)
    _ = ((r : ℝ) / (D : ℝ)) * ((D : ℝ) ^ 2 * ((D : ℝ) + 1)) := hlhs
    _ ≤ ((r : ℝ) / (D : ℝ)) * (((D : ℝ) + 2 * (r : ℝ)) * ((D : ℝ) - (r : ℝ) / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (1 / (r : ℝ) + 2 / (D : ℝ)) * (((r : ℝ) * ((D : ℝ) - (r : ℝ) / 2)) ^ 2) := halg.symm
    _ ≤ (1 / (r : ℝ) + 2 / (D : ℝ)) * ((s : ℝ) * ((s : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)

private lemma det_threshold_lt_prime_pow {s E B P p : ℕ} {α : ℝ}
    (hB : 1 ≤ B) (hK_pos : 0 < s * (s - 1) / 2)
    (hE_le : (E : ℝ) ≤ α * ((s * (s - 1) / 2 : ℕ) : ℝ))
    (hP_ge : 2 * (B : ℝ) ^ α ≤ (P : ℝ)) (hp_gt : P < p) :
    (s.factorial : ℤ) * (B : ℤ) ^ E < (p : ℤ) ^ (s * (s - 1) / 2) := by
  set K := s * (s - 1) / 2
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hbase_lt : 2 * (B : ℝ) ^ α < (p : ℝ) := lt_of_le_of_lt hP_ge (by exact_mod_cast hp_gt)
  have hpow_lt : (2 * (B : ℝ) ^ α) ^ K < (p : ℝ) ^ K :=
    pow_lt_pow_left₀ hbase_lt (by positivity) hK_pos.ne'
  rw [mul_pow, ← Real.rpow_natCast ((B : ℝ) ^ α) K, ← Real.rpow_mul hB_pos.le] at hpow_lt
  have hfact_le : (s.factorial : ℝ) ≤ (2 : ℝ) ^ K := by
    exact_mod_cast factorial_le_two_pow_choose_two s
  have hBpow_le : (B : ℝ) ^ E ≤ (B : ℝ) ^ (α * (K : ℝ)) := by
    rw [← Real.rpow_natCast (B : ℝ) E]
    exact Real.rpow_le_rpow_of_exponent_le hB_ge1 hE_le
  have hR_lt : (s.factorial : ℝ) * (B : ℝ) ^ E < (p : ℝ) ^ K :=
    lt_of_le_of_lt (mul_le_mul hfact_le hBpow_le (by positivity) (by positivity)) hpow_lt
  exact_mod_cast hR_lt

end MonomialBasisAndThreshold

/-! ### Part 3: Mod-`p` Zeros, Smooth Buckets, and Small-Height Product Bound -/

section ModPAndHeight

private lemma eval_map_ringHom {R : Type*} [CommRing R] (f : ℤ →+* R)
    (G : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    (G.map f).eval ![f x, f y] = f (G.eval ![x, y]) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add g h hg hh => rw [map_add, map_add, map_add, map_add, hg, hh]
  | mul_X g idx hg => rw [map_mul, map_mul, map_mul, map_mul, hg]; fin_cases idx <;> simp

private lemma eval_map_rat_eq_zero {G : MvPolynomial (Fin 2) ℤ} {x y : ℤ}
    (h : G.eval ![x, y] = 0) : (G.map (Int.castRingHom ℚ)).eval ![(x : ℚ), (y : ℚ)] = 0 := by
  have hev := eval_map_ringHom (Int.castRingHom ℚ) G x y
  simp only [Int.coe_castRingHom] at hev
  rw [hev, h, Int.cast_zero]

private lemma pderiv_zero_map_intCast_rat (G : MvPolynomial (Fin 2) ℤ) :
    pderiv 0 (G.map (Int.castRingHom ℚ)) = (pderiv 0 G).map (Int.castRingHom ℚ) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f idx hf =>
    rw [map_mul, map_X, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_X, hf]
    fin_cases idx <;> simp

private lemma totalDegree_map_le' {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) : (p.map f).totalDegree ≤ p.totalDegree := by
  rw [totalDegree]
  refine Finset.sup_le fun m hm ↦ le_totalDegree
    (mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hm) (by rw [coeff_map, h0, map_zero]))

private lemma card_mod_p_zeros_le {p d : ℕ} (hp : p.Prime)
    (Fint : MvPolynomial (Fin 2) ℤ) (hdeg : Fint.totalDegree = d)
    (hlead : ¬ (p : ℤ) ∣ Fint.coeff (Finsupp.single 0 d)) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
      (Fint.map (Int.castRingHom (ZMod p))).eval ![xy.1, xy.2] = 0).card ≤ d * p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set Fp : MvPolynomial (Fin 2) (ZMod p) := Fint.map (Int.castRingHom (ZMod p))
  set Zp := Finset.univ.filter fun xy : ZMod p × ZMod p ↦ Fp.eval ![xy.1, xy.2] = 0
  have hpart : Zp.card = ∑ y : ZMod p, (Zp.filter fun xy ↦ xy.2 = y).card :=
    Finset.card_eq_sum_card_fiberwise fun xy _ ↦ Finset.mem_univ xy.2
  have hfiber : ∀ y : ZMod p, (Zp.filter fun xy ↦ xy.2 = y).card ≤ d := fun y ↦ by
    let slice : MvPolynomial (Fin 2) (ZMod p) →+* Polynomial (ZMod p) :=
      eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C y]
    set fy : Polynomial (ZMod p) := slice Fp
    have hslice_eval : ∀ (G : MvPolynomial (Fin 2) (ZMod p)) (x : ZMod p),
        (slice G).eval x = G.eval ![x, y] := fun G x ↦ by
      induction G using MvPolynomial.induction_on with
      | C r => simp [slice]
      | add f g hf hg => simp [map_add, hf, hg]
      | mul_X f idx hf =>
        rw [map_mul, Polynomial.eval_mul, eval_mul, hf]
        congr 1; fin_cases idx <;> simp [slice]
    have hfy_sum : fy = ∑ m ∈ Fp.support,
        Polynomial.C (Fp.coeff m * y ^ m 1) * Polynomial.X ^ m 0 := by
      change slice Fp = _; conv_lhs => rw [Fp.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [slice, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_mul, map_pow]
      ring
    have hm_le : ∀ m ∈ Fp.support, m 0 + m 1 ≤ d := fun m hm ↦ by
      have hFdeg : Fp.totalDegree ≤ d := (totalDegree_map_le' _ _).trans hdeg.le
      have hle := le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle; omega
    have hfy_deg : fy.natDegree ≤ d := by
      rw [hfy_sum]
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      change (Polynomial.lcoeff (ZMod p) k) _ = 0; rw [map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have := hm_le m hm; have hne : k ≠ m 0 := by omega
      simp [hne]
    have hfy_ne : fy ≠ 0 := fun h0 ↦ by
      have hlead_p : Fp.coeff (Finsupp.single 0 d) ≠ 0 := by
        rw [coeff_map]; intro hc0; exact hlead ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc0)
      have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff d) h0
      rw [Polynomial.coeff_zero, hfy_sum] at hc
      change (Polynomial.lcoeff (ZMod p) d) _ = 0 at hc
      rw [map_sum] at hc; simp only [Polynomial.lcoeff_apply] at hc
      have hsingle : ∑ m ∈ Fp.support,
          (Polynomial.C (Fp.coeff m * y ^ m 1) * Polynomial.X ^ m 0).coeff d =
          Fp.coeff (Finsupp.single 0 d) := by
        rw [Finset.sum_eq_single (Finsupp.single 0 d)]
        · simp
        · intro m hm hne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have := hm_le m hm
          have hd_ne : d ≠ m 0 := fun heq ↦ hne (by
            ext i; fin_cases i
            · change m 0 = (Finsupp.single (0 : Fin 2) d) 0; simp [heq.symm]
            · change m 1 = (Finsupp.single (0 : Fin 2) d) 1; simp; omega)
          simp [hd_ne]
        · intro hnot; exact False.elim (hnot (mem_support_iff.mpr hlead_p))
      rw [hsingle] at hc; exact hlead_p hc
    have hinj : Set.InjOn Prod.fst (Zp.filter fun xy ↦ xy.2 = y : Set (ZMod p × ZMod p)) :=
      fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    have hsub : (Zp.filter fun xy ↦ xy.2 = y).image Prod.fst ⊆ fy.roots.toFinset := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨xy, hxy, rfl⟩
      rcases Finset.mem_filter.mp hxy with ⟨hxyZ, hxy2⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfy_ne, Polynomial.IsRoot.def, hslice_eval,
        ← hxy2]
      exact (Finset.mem_filter.mp hxyZ).2
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fy).trans hfy_deg))
  calc Zp.card
    _ = ∑ y : ZMod p, (Zp.filter fun xy ↦ xy.2 = y).card := hpart
    _ ≤ ∑ _y : ZMod p, d := Finset.sum_le_sum fun y _ ↦ hfiber y
    _ = p * d := by simp [ZMod.card]
    _ = d * p := mul_comm p d

private lemma smooth_bucket_card_le {r D B p : ℕ} (hr1 : 1 ≤ r) (hp : p.Prime)
    {Fint : MvPolynomial (Fin 2) ℤ} (hFint_deg : Fint.totalDegree = r)
    (hFint_lead : Fint.coeff (Finsupp.single 0 r) ≠ 0)
    (hFint_irr : Irreducible (Fint.map (Int.castRingHom ℚ)))
    (S_b : Finset (ℤ × ℤ))
    (hS_zero : ∀ q ∈ S_b, Fint.eval ![q.1, q.2] = 0)
    (hS_box : ∀ q ∈ S_b, |q.1| ≤ (B : ℤ) ∧ |q.2| ≤ (B : ℤ))
    (xy : ZMod p × ZMod p)
    (hS_res : ∀ q ∈ S_b, (q.1 : ZMod p) = xy.1 ∧ (q.2 : ZMod p) = xy.2 ∧
      ¬ (p : ℤ) ∣ (pderiv 0 Fint).eval ![q.1, q.2])
    (hpK : ((explicitMonomialBasis r D).card.factorial : ℤ) *
        (B : ℤ) ^ (∑ m ∈ explicitMonomialBasis r D, (m 0 + m 1)) <
        (p : ℤ) ^ ((explicitMonomialBasis r D).card * ((explicitMonomialBasis r D).card - 1) / 2)) :
    S_b.card ≤ 2 * r ^ 2 * D := by
  classical
  by_cases hemp : S_b = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  set Bset := explicitMonomialBasis r D
  set s := Bset.card
  set K := s * (s - 1) / 2
  set E := ∑ m ∈ Bset, (m 0 + m 1)
  let eB : Fin s ≃ Bset := (Fintype.equivFinOfCardEq (Fintype.card_coe Bset)).symm
  have hdet0 : ∀ Q : Fin s → ℤ × ℤ, (∀ i, Q i ∈ S_b) →
      (Matrix.of fun i j ↦ (monomial (eB j).1 (1 : ℤ)).eval ![(Q i).1, (Q i).2]).det = 0 := by
    intro Q hQ
    have hQ_res : ∀ i, (p : ℤ) ∣ (Q i).1 - q₀.1 ∧ (p : ℤ) ∣ (Q i).2 - q₀.2 := fun i ↦
      ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          (by rw [Int.cast_sub, (hS_res (Q i) (hQ i)).1, (hS_res q₀ hq₀).1, sub_self]),
       (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          (by rw [Int.cast_sub, (hS_res (Q i) (hQ i)).2.1, (hS_res q₀ hq₀).2.1, sub_self])⟩
    have hdvd := prime_pow_dvd_det_of_smooth_mod hp Fint q₀.1 q₀.2 (hS_res q₀ hq₀).2.2
      Q (fun i ↦ hS_zero (Q i) (hQ i)) hQ_res (fun j ↦ monomial (eB j).1 (1 : ℤ))
    set Mdet := Matrix.of fun i j ↦ (monomial (eB j).1 (1 : ℤ)).eval ![(Q i).1, (Q i).2]
    have hentry : ∀ i j, |Mdet i j| ≤ ((B ^ ((eB j).1 0 + (eB j).1 1) : ℕ) : ℤ) := fun i j ↦ by
      have hbox := hS_box (Q i) (hQ i)
      dsimp only [Mdet]
      rw [Matrix.of_apply, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul, abs_mul, abs_pow, abs_pow, Nat.cast_pow, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hbox.1 _)
        (pow_le_pow_left₀ (abs_nonneg _) hbox.2 _) (pow_nonneg (abs_nonneg _) _)
        (pow_nonneg (Nat.cast_nonneg B) _)
    have habs_le : |Mdet.det| ≤ (s.factorial : ℤ) * (B : ℤ) ^ E := by
      have h1 := det_int_abs_le Mdet (fun j ↦ B ^ ((eB j).1 0 + (eB j).1 1)) hentry
      have hprod : ∏ j : Fin s, ((B ^ ((eB j).1 0 + (eB j).1 1) : ℕ) : ℤ) = (B : ℤ) ^ E := by
        simp_rw [Nat.cast_pow]; rw [Finset.prod_pow_eq_pow_sum]; congr 1
        rw [Equiv.sum_comp eB (fun m : Bset ↦ m.1 0 + m.1 1)]
        exact Finset.sum_coe_sort Bset (fun m : Fin 2 →₀ ℕ ↦ m 0 + m 1)
      rwa [hprod] at h1
    have hlt : |Mdet.det| < (p : ℤ) ^ K := lt_of_le_of_lt habs_le hpK
    by_contra hne0
    have hdvd_abs : (p : ℤ) ^ K ∣ |Mdet.det| := by
      rcases le_or_gt 0 Mdet.det with h | h
      · rw [abs_of_nonneg h]; exact hdvd
      · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
    linarith [Int.le_of_dvd (abs_pos.mpr hne0) hdvd_abs]
  obtain ⟨G, hG_ne, hG_supp, hG_zero⟩ := exists_aux_poly_of_det_zero eB S_b hdet0
  have hG_deg : G.totalDegree ≤ D := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    have := (mem_explicitMonomialBasis.mp (hG_supp hm)).1
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  set Fq : MvPolynomial (Fin 2) ℚ := Fint.map (Int.castRingHom ℚ)
  have hFq_deg : Fq.totalDegree = r := by
    have hsupp : Fq.support = Fint.support := by ext m; simp [Fq, mem_support_iff, coeff_map]
    rw [totalDegree, hsupp, ← totalDegree, hFint_deg]
  have hFq_lead : Fq.coeff (Finsupp.single 0 r) ≠ 0 := by
    rw [coeff_map]; exact Int.cast_ne_zero.mpr hFint_lead
  have hG_ndvd : ¬ Fq ∣ G := not_dvd_of_support_X_zero_lt hFq_lead hG_ne fun m hm ↦
    (mem_explicitMonomialBasis.mp (hG_supp hm)).2
  let toQ : ℤ × ℤ → ℚ × ℚ := fun q ↦ ((q.1 : ℚ), (q.2 : ℚ))
  have htoQ_inj : Function.Injective toQ := fun p₁ p₂ h ↦
    Prod.ext (Int.cast_injective (congrArg Prod.fst h)) (Int.cast_injective (congrArg Prod.snd h))
  have hfilt : (S_b.image toQ).filter (fun q ↦ Fq.eval ![q.1, q.2] = 0 ∧ G.eval ![q.1, q.2] = 0) =
      S_b.image toQ := by
    rw [Finset.filter_eq_self]
    intro q hq; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
    exact ⟨eval_map_rat_eq_zero (hS_zero w hw), hG_zero w hw⟩
  have hcard := card_common_zeros_le_of_irreducible_not_dvd hFint_irr hFq_deg hr1 hFq_lead
    hG_deg hG_ndvd (S_b.image toQ)
  rwa [hfilt, Finset.card_image_of_injective _ htoQ_inj] at hcard

private lemma small_height_bad_prod_le {r N : ℕ} (hr : 2 ≤ r) (hN_r6 : r ^ 6 ≤ N)
    {Fint : MvPolynomial (Fin 2) ℤ} (hFint_deg : Fint.totalDegree = r)
    (hcoeff_le : ∀ m, |Fint.coeff m| ≤
      (((NumberField.monomialBox 2 r).card - 1).factorial : ℤ) *
        ((((r + 1) * N : ℕ) : ℤ) ^ (r * ((NumberField.monomialBox 2 r).card - 1))))
    {q : ℤ × ℤ} (hbox : |q.1| ≤ (((r + 1) * N : ℕ) : ℤ) ∧ |q.2| ≤ (((r + 1) * N : ℕ) : ℤ)) :
    |Fint.coeff (Finsupp.single 0 r) * (pderiv 0 Fint).eval ![q.1, q.2]| ≤
      (N : ℤ) ^ (11 * r ^ 3) := by
  classical
  set M_r : ℕ := (NumberField.monomialBox 2 r).card
  set B : ℕ := (r + 1) * N
  have hN_ge1 : 1 ≤ N := le_trans (by
    calc 1 ≤ 2 ^ 6 := by norm_num
      _ ≤ r ^ 6 := Nat.pow_le_pow_left hr 6) hN_r6
  have hB_ge1 : 1 ≤ B := Nat.mul_pos (by omega) hN_ge1
  have hMr_le : M_r ≤ 2 * r ^ 2 := by
    have hcard : M_r = (r + 2).choose 2 := NumberField.card_monomialBox 2 r
    rw [Nat.choose_two_right, show r + 2 - 1 = r + 1 by omega] at hcard
    have h4 : (r + 2) * (r + 1) ≤ 2 * (2 * r ^ 2) := by nlinarith
    omega
  have hr3_le_N : r ^ 3 ≤ N :=
    le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ r) (by decide : 3 ≤ 6)) hN_r6
  have hB_le_Nsq : B ≤ N ^ 2 := by
    have hr1_le_N : r + 1 ≤ N :=
      le_trans (le_trans (by nlinarith : r + 1 ≤ r ^ 2)
        (Nat.pow_le_pow_right (by omega : 1 ≤ r) (by decide : 2 ≤ 6))) hN_r6
    calc B = (r + 1) * N := rfl
      _ ≤ N * N := Nat.mul_le_mul_right N hr1_le_N
      _ = N ^ 2 := (sq N).symm
  have hH_nat : (M_r - 1).factorial * B ^ (r * (M_r - 1)) ≤ N ^ (5 * r ^ 3) := by
    have hMr1_le_r3 : M_r - 1 ≤ r ^ 3 := le_trans (Nat.sub_le _ 1) (by nlinarith)
    have hfact : (M_r - 1).factorial ≤ N ^ (r ^ 3) :=
      (Nat.factorial_le_pow (M_r - 1)).trans
        ((Nat.pow_le_pow_left (hMr1_le_r3.trans hr3_le_N) _).trans
          (Nat.pow_le_pow_right hN_ge1 hMr1_le_r3))
    have hBpow : B ^ (r * (M_r - 1)) ≤ N ^ (4 * r ^ 3) := by
      have hexp : 2 * (r * (M_r - 1)) ≤ 4 * r ^ 3 := by
        have h1 : M_r - 1 ≤ 2 * r ^ 2 := (Nat.sub_le _ 1).trans hMr_le
        have h2 : r * (M_r - 1) ≤ r * (2 * r ^ 2) := Nat.mul_le_mul_left r h1
        linarith [show r * (2 * r ^ 2) = 2 * r ^ 3 by ring]
      calc B ^ (r * (M_r - 1))
        _ ≤ (N ^ 2) ^ (r * (M_r - 1)) := Nat.pow_le_pow_left hB_le_Nsq _
        _ = N ^ (2 * (r * (M_r - 1))) := (pow_mul N 2 _).symm
        _ ≤ N ^ (4 * r ^ 3) := Nat.pow_le_pow_right hN_ge1 hexp
    calc (M_r - 1).factorial * B ^ (r * (M_r - 1))
      _ ≤ N ^ (r ^ 3) * N ^ (4 * r ^ 3) := Nat.mul_le_mul hfact hBpow
      _ = N ^ (r ^ 3 + 4 * r ^ 3) := (pow_add N _ _).symm
      _ = N ^ (5 * r ^ 3) := by congr 1; ring
  have hcoeff_N : ∀ m, |Fint.coeff m| ≤ (N : ℤ) ^ (5 * r ^ 3) := fun m ↦
    (hcoeff_le m).trans (by exact_mod_cast hH_nat)
  have hpderiv_le : |(pderiv 0 Fint).eval ![q.1, q.2]| ≤ (N : ℤ) ^ (5 * r ^ 3 + 2 * r + 1) := by
    rw [(pderiv 0 Fint).as_sum, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdeg_p : ∀ m ∈ (pderiv 0 Fint).support, m 0 + 1 + m 1 ≤ r := fun m hm ↦ by
      have hne : (pderiv 0 Fint).coeff m ≠ 0 := mem_support_iff.mp hm
      rw [coeff_pderiv] at hne
      have hmem : m + Finsupp.single 0 1 ∈ Fint.support :=
        mem_support_iff.mpr fun h0 ↦ hne (by simp [h0])
      have hle := le_totalDegree hmem
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, hFint_deg] at hle
      simpa [Finsupp.single_apply] using hle
    have hsupp_sub : (pderiv 0 Fint).support ⊆ NumberField.monomialBox 2 r := fun m hm ↦ by
      rw [NumberField.mem_monomialBox, Finsupp.degree_eq_sum, Fin.sum_univ_two]
      have := hdeg_p m hm; omega
    have hterm : ∀ m ∈ (pderiv 0 Fint).support,
        |(monomial m ((pderiv 0 Fint).coeff m)).eval ![q.1, q.2]| ≤
          (r : ℤ) * (N : ℤ) ^ (5 * r ^ 3) * (B : ℤ) ^ r := fun m hm ↦ by
      have hdeg1 := hdeg_p m hm
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_pderiv,
        abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
      have hm01 : |((m 0 : ℤ) + 1)| ≤ (r : ℤ) := by rw [abs_of_nonneg (by positivity)]; omega
      have hmon : |q.1| ^ m 0 * |q.2| ^ m 1 ≤ (B : ℤ) ^ r := by
        calc |q.1| ^ m 0 * |q.2| ^ m 1
          _ ≤ (B : ℤ) ^ m 0 * (B : ℤ) ^ m 1 :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hbox.1 _)
                (pow_le_pow_left₀ (abs_nonneg _) hbox.2 _) (pow_nonneg (abs_nonneg _) _)
                (pow_nonneg (Nat.cast_nonneg B) _)
          _ = (B : ℤ) ^ (m 0 + m 1) := (pow_add _ _ _).symm
          _ ≤ (B : ℤ) ^ r := pow_le_pow_right₀ (by exact_mod_cast hB_ge1) (by omega)
      have h1 : |Fint.coeff (m + Finsupp.single 0 1)| * |((m 0 : ℤ) + 1)| ≤
          (N : ℤ) ^ (5 * r ^ 3) * (r : ℤ) :=
        mul_le_mul (hcoeff_N _) hm01 (abs_nonneg _) (by positivity)
      calc |Fint.coeff (m + Finsupp.single 0 1)| * |((m 0 : ℤ) + 1)| *
            (|q.1| ^ m 0 * |q.2| ^ m 1)
        _ ≤ ((N : ℤ) ^ (5 * r ^ 3) * (r : ℤ)) * (B : ℤ) ^ r :=
            mul_le_mul h1 hmon (by positivity) (by positivity)
        _ = (r : ℤ) * (N : ℤ) ^ (5 * r ^ 3) * (B : ℤ) ^ r := by ring
    have hcard_supp : ((pderiv 0 Fint).support.card : ℤ) ≤ (M_r : ℤ) := by
      exact_mod_cast Finset.card_le_card hsupp_sub
    have hMr_r_le_N : (M_r : ℤ) * (r : ℤ) ≤ (N : ℤ) := by
      have hnat : M_r * r ≤ N := by
        have h1 : M_r * r ≤ (2 * r ^ 2) * r := Nat.mul_le_mul_right r hMr_le
        have h2 : (2 * r ^ 2) * r ≤ r ^ 4 := by
          calc (2 * r ^ 2) * r = 2 * r ^ 3 := by ring
            _ ≤ r * r ^ 3 := Nat.mul_le_mul_right _ hr
            _ = r ^ 4 := by ring
        exact le_trans (h1.trans h2)
          (le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ r) (by decide : 4 ≤ 6)) hN_r6)
      exact_mod_cast hnat
    have hBr_le : (B : ℤ) ^ r ≤ (N : ℤ) ^ (2 * r) := by
      have hnat : B ^ r ≤ N ^ (2 * r) := by
        calc B ^ r ≤ (N ^ 2) ^ r := Nat.pow_le_pow_left hB_le_Nsq r
          _ = N ^ (2 * r) := (pow_mul N 2 r).symm
      exact_mod_cast hnat
    calc ∑ m ∈ (pderiv 0 Fint).support, |(monomial m ((pderiv 0 Fint).coeff m)).eval ![q.1, q.2]|
      _ ≤ ∑ _m ∈ (pderiv 0 Fint).support, (r : ℤ) * (N : ℤ) ^ (5 * r ^ 3) * (B : ℤ) ^ r :=
          Finset.sum_le_sum hterm
      _ = ((pderiv 0 Fint).support.card : ℤ) * ((r : ℤ) * (N : ℤ) ^ (5 * r ^ 3) * (B : ℤ) ^ r) := by
          simp
      _ ≤ (M_r : ℤ) * ((r : ℤ) * (N : ℤ) ^ (5 * r ^ 3) * (B : ℤ) ^ r) :=
          mul_le_mul_of_nonneg_right hcard_supp (by positivity)
      _ = ((M_r : ℤ) * (r : ℤ)) * (N : ℤ) ^ (5 * r ^ 3) * (B : ℤ) ^ r := by ring
      _ ≤ (N : ℤ) * (N : ℤ) ^ (5 * r ^ 3) * (N : ℤ) ^ (2 * r) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hMr_r_le_N (by positivity)) hBr_le
            (by positivity) (by positivity)
      _ = (N : ℤ) ^ (5 * r ^ 3 + 2 * r + 1) := by
          rw [show (N : ℤ) * (N : ℤ) ^ (5 * r ^ 3) * (N : ℤ) ^ (2 * r) =
            (N : ℤ) ^ (5 * r ^ 3) * (N : ℤ) ^ (2 * r) * (N : ℤ) ^ 1 by ring,
            ← pow_add, ← pow_add]
  rw [abs_mul]
  calc |Fint.coeff (Finsupp.single 0 r)| * |(pderiv 0 Fint).eval ![q.1, q.2]|
    _ ≤ (N : ℤ) ^ (5 * r ^ 3) * (N : ℤ) ^ (5 * r ^ 3 + 2 * r + 1) :=
        mul_le_mul (hcoeff_N _) hpderiv_le (abs_nonneg _) (by positivity)
    _ = (N : ℤ) ^ (10 * r ^ 3 + 2 * r + 1) := by
        rw [← pow_add]; congr 1; ring
    _ ≤ (N : ℤ) ^ (11 * r ^ 3) :=
        pow_le_pow_right₀ (by exact_mod_cast hN_ge1)
          (by nlinarith : 10 * r ^ 3 + 2 * r + 1 ≤ 11 * r ^ 3)

end ModPAndHeight

/-! ### Part 4: Final Analytic Comparison and Explicit Bombieri--Pila Theorems -/

section ExplicitBombieriPila

private lemma exp_24_sqrt_le_bp_factor {r N : ℕ} (hr : 2 ≤ r)
    (hN : Real.exp ((r : ℝ) ^ 6) ≤ (N : ℝ)) :
    Real.exp (24 * Real.sqrt (Real.log (N : ℝ))) ≤
      Real.exp (12 * Real.sqrt ((r : ℝ) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr6_ge64 : (64 : ℝ) ≤ (r : ℝ) ^ 6 := by
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ (r : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hrR 6
  set L := Real.log (N : ℝ)
  have hL_ge : (r : ℝ) ^ 6 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hN
    rwa [Real.log_exp] at this
  have hL_ge64 : (64 : ℝ) ≤ L := hr6_ge64.trans hL_ge
  have hlogL_ge2 : (2 : ℝ) ≤ Real.log L := by
    have hexp2 : Real.exp 2 < 64 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hlog := Real.log_le_log (Real.exp_pos 2) (hexp2.le.trans hL_ge64)
    rwa [Real.log_exp] at hlog
  refine Real.exp_le_exp.mpr ?_
  have hsqrt : 2 * Real.sqrt L ≤ Real.sqrt ((r : ℝ) * L * Real.log L) := by
    rw [show 2 * Real.sqrt L = Real.sqrt (4 * L) by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    refine Real.sqrt_le_sqrt ?_
    have : 4 ≤ (r : ℝ) * Real.log L := by nlinarith
    nlinarith
  linarith

private lemma final_explicit_bound_le {r N D P : ℕ} (hr : 2 ≤ r)
    (hN : Real.exp ((r : ℝ) ^ 6) ≤ (N : ℝ))
    (hD_eq : D = ⌈Real.sqrt (Real.log (N : ℝ))⌉₊)
    (hP_eq : P = ⌈2 * ((((r + 1) * N : ℕ) : ℝ) ^ (1 / (r : ℝ) + 2 / (D : ℝ)))⌉₊) :
    (2 * r ^ 3 : ℝ) + 110 * (r : ℝ) ^ 7 * (P : ℝ) * (D : ℝ) ≤
      (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
        Real.exp (12 * Real.sqrt ((r : ℝ) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr6_ge64 : (64 : ℝ) ≤ (r : ℝ) ^ 6 := by
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ (r : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hrR 6
  set L := Real.log (N : ℝ)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have := Real.add_one_le_exp ((r : ℝ) ^ 6)
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL_ge_r6 : (r : ℝ) ^ 6 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hN
    rwa [Real.log_exp] at this
  have hL_ge64 : (64 : ℝ) ≤ L := hr6_ge64.trans hL_ge_r6
  have hr3_le_sqrtL : (r : ℝ) ^ 3 ≤ Real.sqrt L :=
    Real.le_sqrt_of_sq_le (by linarith [show ((r : ℝ) ^ 3) ^ 2 = (r : ℝ) ^ 6 by ring])
  have hsqrtL_ge8 : (8 : ℝ) ≤ Real.sqrt L :=
    le_trans (by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (r : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hrR 3) hr3_le_sqrtL
  have hD_ge_sqrtL : Real.sqrt L ≤ (D : ℝ) := hD_eq ▸ Nat.le_ceil (Real.sqrt L)
  have hD_le_2sqrtL : (D : ℝ) ≤ 2 * Real.sqrt L := by
    have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg L)
    rw [← hD_eq] at hlt
    linarith
  have hD_ge8 : (8 : ℝ) ≤ (D : ℝ) := hsqrtL_ge8.trans hD_ge_sqrtL
  set α : ℝ := 1 / (r : ℝ) + 2 / (D : ℝ)
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := by
    have h1 : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hrR
    have h2 : 2 / (D : ℝ) ≤ 2 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD_ge8
    dsimp only [α]; linarith
  set B : ℕ := (r + 1) * N
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by
    have : (B : ℝ) = ((r : ℝ) + 1) * (N : ℝ) := by dsimp only [B]; push_cast; ring
    rw [this]; nlinarith
  have hBpow_ge1 : (1 : ℝ) ≤ (B : ℝ) ^ α := Real.one_le_rpow hB_ge1 hα_pos.le
  have hP_le : (P : ℝ) ≤ 3 * (B : ℝ) ^ α := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * (B : ℝ) ^ α by positivity)
    rw [← hP_eq] at hlt
    linarith
  have hB_split : (B : ℝ) ^ α ≤ 2 * (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
      Real.exp (2 * Real.sqrt L) := by
    have hBcast : (B : ℝ) = ((r : ℝ) + 1) * (N : ℝ) := by dsimp only [B]; push_cast; ring
    rw [hBcast, Real.mul_rpow (by positivity) hN_pos.le]
    have hr1_pow : ((r : ℝ) + 1) ^ α ≤ 2 * (r : ℝ) := by
      calc ((r : ℝ) + 1) ^ α
        _ ≤ ((r : ℝ) + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hα_le1
        _ = (r : ℝ) + 1 := Real.rpow_one _
        _ ≤ 2 * (r : ℝ) := by linarith
    have hN_pow : (N : ℝ) ^ α = (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * (N : ℝ) ^ (2 / (D : ℝ)) := by
      dsimp only [α]; exact Real.rpow_add hN_pos _ _
    have hN_2D : (N : ℝ) ^ (2 / (D : ℝ)) ≤ Real.exp (2 * Real.sqrt L) := by
      rw [Real.rpow_def_of_pos hN_pos]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : L / (D : ℝ) ≤ L / Real.sqrt L :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hD_ge_sqrtL
      have hL_div : L / Real.sqrt L = Real.sqrt L := by
        rw [div_eq_iff (by linarith : Real.sqrt L ≠ 0), Real.mul_self_sqrt (by linarith)]
      linarith [show L * (2 / (D : ℝ)) = 2 * (L / (D : ℝ)) by ring, hL_div]
    rw [hN_pow]
    calc ((r : ℝ) + 1) ^ α * ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * (N : ℝ) ^ (2 / (D : ℝ)))
      _ ≤ (2 * (r : ℝ)) * ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.exp (2 * Real.sqrt L)) :=
          mul_le_mul hr1_pow (mul_le_mul_of_nonneg_left hN_2D (by positivity))
            (by positivity) (by positivity)
      _ = 2 * (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.exp (2 * Real.sqrt L) := by ring
  have hN1r_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
    Real.one_le_rpow hN_ge1 (by positivity)
  have hexp2_ge1 : (1 : ℝ) ≤ Real.exp (2 * Real.sqrt L) :=
    Real.one_le_exp (by positivity)
  have hmain_term : (2 * r ^ 3 : ℝ) + 110 * (r : ℝ) ^ 7 * (P : ℝ) * (D : ℝ) ≤
      1322 * (Real.sqrt L) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.exp (2 * Real.sqrt L) := by
    have hPD : (P : ℝ) * (D : ℝ) ≤
        12 * (r : ℝ) * Real.sqrt L * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
          Real.exp (2 * Real.sqrt L) := by
      calc (P : ℝ) * (D : ℝ)
        _ ≤ (3 * (2 * (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
              Real.exp (2 * Real.sqrt L))) * (2 * Real.sqrt L) :=
            mul_le_mul (hP_le.trans (mul_le_mul_of_nonneg_left hB_split (by norm_num)))
              hD_le_2sqrtL (by positivity) (by positivity)
        _ = 12 * (r : ℝ) * Real.sqrt L * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
              Real.exp (2 * Real.sqrt L) := by ring
    have hr8_le : (r : ℝ) ^ 8 ≤ (Real.sqrt L) ^ 3 := by
      have hr89 : (r : ℝ) ^ 8 ≤ (r : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by decide)
      have h9 : (r : ℝ) ^ 9 = ((r : ℝ) ^ 3) ^ 3 := by ring
      rw [h9] at hr89
      exact hr89.trans (pow_le_pow_left₀ (by positivity) hr3_le_sqrtL 3)
    have h2r3_le : (2 * r ^ 3 : ℝ) ≤
        2 * (Real.sqrt L) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.exp (2 * Real.sqrt L) := by
      have h1 : (r : ℝ) ^ 3 ≤ (Real.sqrt L) ^ 4 := by
        calc (r : ℝ) ^ 3 ≤ Real.sqrt L := hr3_le_sqrtL
          _ ≤ (Real.sqrt L) ^ 4 := le_self_pow₀ (by linarith) (by decide)
      have h2 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.exp (2 * Real.sqrt L) := by
        nlinarith
      calc (2 * r ^ 3 : ℝ) ≤ 2 * (Real.sqrt L) ^ 4 := by linarith
        _ ≤ 2 * (Real.sqrt L) ^ 4 * ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.exp (2 * Real.sqrt L)) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = 2 * (Real.sqrt L) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.exp (2 * Real.sqrt L) := by
            ring
    have h110_le : 110 * (r : ℝ) ^ 7 * (P : ℝ) * (D : ℝ) ≤
        1320 * (Real.sqrt L) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.exp (2 * Real.sqrt L) := by
      calc 110 * (r : ℝ) ^ 7 * (P : ℝ) * (D : ℝ)
        _ = 110 * (r : ℝ) ^ 7 * ((P : ℝ) * (D : ℝ)) := by ring
        _ ≤ 110 * (r : ℝ) ^ 7 * (12 * (r : ℝ) * Real.sqrt L *
              (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.exp (2 * Real.sqrt L)) :=
            mul_le_mul_of_nonneg_left hPD (by positivity)
        _ = 1320 * ((r : ℝ) ^ 8 * Real.sqrt L) * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
              Real.exp (2 * Real.sqrt L) := by ring
        _ ≤ 1320 * ((Real.sqrt L) ^ 3 * Real.sqrt L) * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
              Real.exp (2 * Real.sqrt L) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr8_le (by positivity))
                (by norm_num)) (by positivity)) (by positivity)
        _ = 1320 * (Real.sqrt L) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
              Real.exp (2 * Real.sqrt L) := by ring
    linarith
  have hexp22 : 1322 * (Real.sqrt L) ^ 4 ≤ Real.exp (22 * Real.sqrt L) := by
    have hpow := pow_four_div_24_le_exp (show 0 ≤ 22 * Real.sqrt L by positivity)
    have hnum : (1322 : ℝ) * (Real.sqrt L) ^ 4 ≤ (22 * Real.sqrt L) ^ 4 / 24 := by
      rw [show (22 * Real.sqrt L) ^ 4 / 24 = (22 ^ 4 / 24 : ℝ) * (Real.sqrt L) ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hnum.trans hpow
  calc (2 * r ^ 3 : ℝ) + 110 * (r : ℝ) ^ 7 * (P : ℝ) * (D : ℝ)
    _ ≤ 1322 * (Real.sqrt L) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
          Real.exp (2 * Real.sqrt L) := hmain_term
    _ ≤ Real.exp (22 * Real.sqrt L) * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
          Real.exp (2 * Real.sqrt L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp22 (by positivity))
          (by positivity)
    _ = (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * (Real.exp (22 * Real.sqrt L) *
          Real.exp (2 * Real.sqrt L)) := by ring
    _ = (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.exp (24 * Real.sqrt L) := by
        rw [← Real.exp_add]; congr 2; ring
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
          Real.exp (12 * Real.sqrt ((r : ℝ) * L * Real.log L)) :=
        mul_le_mul_of_nonneg_left (exp_24_sqrt_le_bp_factor hr hN) (by positivity)

private lemma bounded_height_reg_card_le {r N D P : ℕ} (hr : 2 ≤ r) (hN_r6 : r ^ 6 ≤ N)
    (hD_ge_r3 : r ^ 3 ≤ D) (hN : Real.exp ((r : ℝ) ^ 6) ≤ (N : ℝ))
    (hP_eq : P = ⌈2 * ((((r + 1) * N : ℕ) : ℝ) ^ (1 / (r : ℝ) + 2 / (D : ℝ)))⌉₊)
    {Fint : MvPolynomial (Fin 2) ℤ} (hFint_deg : Fint.totalDegree = r)
    (hFint_lead : Fint.coeff (Finsupp.single 0 r) ≠ 0)
    (hFint_irr : Irreducible (Fint.map (Int.castRingHom ℚ)))
    (S_reg : Finset (ℤ × ℤ))
    (hS_zero : ∀ q ∈ S_reg, Fint.eval ![q.1, q.2] = 0)
    (hS_reg : ∀ q ∈ S_reg, (pderiv 0 Fint).eval ![q.1, q.2] ≠ 0)
    (hS_box : ∀ q ∈ S_reg, |q.1| ≤ (((r + 1) * N : ℕ) : ℤ) ∧ |q.2| ≤ (((r + 1) * N : ℕ) : ℤ))
    (hbig : ∀ m, |Fint.coeff m| ≤
      (((NumberField.monomialBox 2 r).card - 1).factorial : ℤ) *
        ((((r + 1) * N : ℕ) : ℤ) ^ (r * ((NumberField.monomialBox 2 r).card - 1)))) :
    S_reg.card ≤ (11 * r ^ 4) * (r * (5 * P)) * (2 * r ^ 2 * D) := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hN_ge1 : 1 ≤ N := le_trans (by
    calc 1 ≤ 2 ^ 6 := by norm_num
      _ ≤ r ^ 6 := Nat.pow_le_pow_left hr 6) hN_r6
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  set B : ℕ := (r + 1) * N
  have hB_ge1 : 1 ≤ B := Nat.mul_pos (by omega) hN_ge1
  set α : ℝ := 1 / (r : ℝ) + 2 / (D : ℝ)
  have hP_ge : 2 * (B : ℝ) ^ α ≤ (P : ℝ) := hP_eq ▸ Nat.le_ceil _
  have hN1r_le_P : (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (P : ℝ) := by
    have hNB : (N : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left N (by omega : 0 < r + 1)
    have h1r_le_α : (1 : ℝ) / (r : ℝ) ≤ α := by
      dsimp only [α]; linarith [show (0 : ℝ) ≤ 2 / (D : ℝ) by positivity]
    have hB_ge1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge1
    calc (N : ℝ) ^ ((1 : ℝ) / (r : ℝ))
      _ ≤ (B : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := Real.rpow_le_rpow hN_pos.le hNB (by positivity)
      _ ≤ (B : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hB_ge1R h1r_le_α
      _ ≤ 2 * (B : ℝ) ^ α := by linarith [Real.rpow_nonneg (Nat.cast_nonneg B) α]
      _ ≤ (P : ℝ) := hP_ge
  have hP_exp : Real.exp ((r : ℝ) ^ 5) ≤ (P : ℝ) := by
    have hpow : Real.exp ((r : ℝ) ^ 5) ≤ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
      calc Real.exp ((r : ℝ) ^ 5)
        _ = (Real.exp ((r : ℝ) ^ 6)) ^ ((1 : ℝ) / (r : ℝ)) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            congr 1; field_simp [hr_pos.ne']
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
            Real.rpow_le_rpow (Real.exp_pos _).le hN (by positivity)
    exact hpow.trans hN1r_le_P
  obtain ⟨Pset, hPset_card, hPset_prop⟩ := exists_chebyshev_prime_pool hr hP_exp
  have hprod_gt : (N : ℤ) ^ (11 * r ^ 3) < ∏ p ∈ Pset, (p : ℤ) := by
    have hPset_ne : Pset.Nonempty := Finset.card_pos.mp (by rw [hPset_card]; positivity)
    have hR : ((N ^ (11 * r ^ 3) : ℕ) : ℝ) < ((∏ p ∈ Pset, p : ℕ) : ℝ) := by
      have h1 : ∏ _p ∈ Pset, (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) < ∏ p ∈ Pset, (p : ℝ) :=
        Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ by positivity)
          (fun p hp ↦ lt_of_le_of_lt hN1r_le_P (by exact_mod_cast (hPset_prop p hp).2.1))
          hPset_ne
      rw [Finset.prod_const, hPset_card, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ))),
        ← Real.rpow_mul hN_pos.le] at h1
      have hexp : (1 : ℝ) / (r : ℝ) * ((11 * r ^ 4 : ℕ) : ℝ) = ((11 * r ^ 3 : ℕ) : ℝ) := by
        push_cast; field_simp [hr_pos.ne']
      rw [hexp, Real.rpow_natCast] at h1
      simpa only [Nat.cast_pow, Nat.cast_prod] using h1
    have hNat : N ^ (11 * r ^ 3) < ∏ p ∈ Pset, p := by exact_mod_cast hR
    simpa only [Nat.cast_pow, Nat.cast_prod] using (Nat.cast_lt (α := ℤ)).mpr hNat
  have hreg_cover : ∀ q ∈ S_reg, ∃ p ∈ Pset,
      ¬ (p : ℤ) ∣ Fint.coeff (Finsupp.single 0 r) ∧
      ¬ (p : ℤ) ∣ (pderiv 0 Fint).eval ![q.1, q.2] := by
    intro q hq; by_contra hall; push Not at hall
    set val : ℤ := Fint.coeff (Finsupp.single 0 r) * (pderiv 0 Fint).eval ![q.1, q.2]
    have hval_ne : val ≠ 0 := mul_ne_zero hFint_lead (hS_reg q hq)
    have hprod_dvd : (∏ p ∈ Pset, p) ∣ val.natAbs :=
      Finset.prod_primes_dvd val.natAbs (fun p hp ↦ (hPset_prop p hp).1.prime) fun p hp ↦
        Int.natCast_dvd.mp (by
          by_cases h1 : (p : ℤ) ∣ Fint.coeff (Finsupp.single 0 r)
          · exact dvd_mul_of_dvd_left h1 _
          · exact dvd_mul_of_dvd_right (hall p hp h1) _)
    have hleZ : (∏ p ∈ Pset, (p : ℤ)) ≤ |val| := by
      have h1 : ((∏ p ∈ Pset, p : ℕ) : ℤ) ≤ (val.natAbs : ℤ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hval_ne) hprod_dvd
      rwa [Nat.cast_prod, Int.natCast_natAbs] at h1
    linarith [small_height_bad_prod_le hr hN_r6 hFint_deg hbig (hS_box q hq), hprod_gt]
  obtain ⟨hK_pos, hE_le⟩ := explicitMonomialBasis_exponent_le hr hD_ge_r3
  have hpK_gt : ∀ p ∈ Pset,
      ((explicitMonomialBasis r D).card.factorial : ℤ) *
        (B : ℤ) ^ (∑ m ∈ explicitMonomialBasis r D, (m 0 + m 1)) <
        (p : ℤ) ^ ((explicitMonomialBasis r D).card *
          ((explicitMonomialBasis r D).card - 1) / 2) := fun p hp ↦
    det_threshold_lt_prime_pow hB_ge1 hK_pos hE_le hP_ge (hPset_prop p hp).2.1
  let Pgood : Finset ℕ := Pset.filter fun p : ℕ ↦ ¬ (p : ℤ) ∣ Fint.coeff (Finsupp.single 0 r)
  let bucket (p : ℕ) (xy : ZMod p × ZMod p) : Finset (ℤ × ℤ) :=
    S_reg.filter fun q ↦ (q.1 : ZMod p) = xy.1 ∧ (q.2 : ZMod p) = xy.2 ∧
      ¬ (p : ℤ) ∣ (pderiv 0 Fint).eval ![q.1, q.2]
  let ZmodZeros (p : ℕ) : Finset (ZMod p × ZMod p) :=
    if hp : p.Prime then
      let _ : NeZero p := ⟨hp.ne_zero⟩
      Finset.univ.filter fun xy : ZMod p × ZMod p ↦
        (Fint.map (Int.castRingHom (ZMod p))).eval ![xy.1, xy.2] = 0
    else ∅
  have hsub : S_reg ⊆ Pgood.biUnion fun p ↦ (ZmodZeros p).biUnion fun xy ↦ bucket p xy := by
    intro q hq; obtain ⟨p, hp_mem, hp_lead, hp_sm⟩ := hreg_cover q hq
    have hp_prime : p.Prime := (hPset_prop p hp_mem).1
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hp_lead⟩,
      Finset.mem_biUnion.mpr ⟨((q.1 : ZMod p), (q.2 : ZMod p)), ?_,
        Finset.mem_filter.mpr ⟨hq, rfl, rfl, hp_sm⟩⟩⟩
    simp only [ZmodZeros, hp_prime, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    have hev := eval_map_ringHom (Int.castRingHom (ZMod p)) Fint q.1 q.2
    simp only [Int.coe_castRingHom] at hev
    rw [hev, hS_zero q hq, Int.cast_zero]
  have hinner : ∀ p ∈ Pgood,
      (∑ xy ∈ ZmodZeros p, (bucket p xy).card) ≤ r * (5 * P) * (2 * r ^ 2 * D) := by
    intro p hp
    have hp_mem : p ∈ Pset := (Finset.mem_filter.mp hp).1
    have hp_lead : ¬ (p : ℤ) ∣ Fint.coeff (Finsupp.single 0 r) := (Finset.mem_filter.mp hp).2
    have hp_prime : p.Prime := (hPset_prop p hp_mem).1
    have hzp : (ZmodZeros p).card ≤ r * p := by
      simp only [ZmodZeros, hp_prime, ↓reduceDIte]
      exact card_mod_p_zeros_le hp_prime Fint hFint_deg hp_lead
    have hbuck : ∀ xy : ZMod p × ZMod p, (bucket p xy).card ≤ 2 * r ^ 2 * D := fun xy ↦
      smooth_bucket_card_le hr1 hp_prime hFint_deg hFint_lead hFint_irr (bucket p xy)
        (fun q hq ↦ hS_zero q (Finset.mem_filter.mp hq).1)
        (fun q hq ↦ hS_box q (Finset.mem_filter.mp hq).1)
        xy (fun q hq ↦ (Finset.mem_filter.mp hq).2) (hpK_gt p hp_mem)
    calc ∑ xy ∈ ZmodZeros p, (bucket p xy).card
      _ ≤ ∑ _xy ∈ ZmodZeros p, (2 * r ^ 2 * D) := Finset.sum_le_sum fun xy _ ↦ hbuck xy
      _ = (ZmodZeros p).card * (2 * r ^ 2 * D) := by simp
      _ ≤ (r * p) * (2 * r ^ 2 * D) := Nat.mul_le_mul_right _ hzp
      _ ≤ (r * (5 * P)) * (2 * r ^ 2 * D) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r (hPset_prop p hp_mem).2.2)
  have hSreg_le := (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
  calc S_reg.card ≤ ∑ _p ∈ Pgood, r * (5 * P) * (2 * r ^ 2 * D) :=
        hSreg_le.trans (Finset.sum_le_sum hinner)
    _ = Pgood.card * (r * (5 * P) * (2 * r ^ 2 * D)) := by simp
    _ ≤ (11 * r ^ 4) * (r * (5 * P) * (2 * r ^ 2 * D)) :=
        Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hPset_card.le)
    _ = (11 * r ^ 4) * (r * (5 * P)) * (2 * r ^ 2 * D) := by ring

/-- **Explicit Bombieri--Pila Bound (Irreducible Curves over `ℚ`)**: for every irreducible
bivariate rational polynomial `F : MvPolynomial (Fin 2) ℚ` of total degree `r ≥ 2` and every
natural number `N` with `exp(r ^ 6) ≤ N`, the number of lattice points in `{0, …, N}^2` on
`F(x, y) = 0` is at most `N ^ (1 / r) * exp(12 * √(r * log N * log (log N)))`. -/
theorem card_affineBoxPoints_le_bombieriPila_of_irreducible
    {F : MvPolynomial (Fin 2) ℚ} (hF : Irreducible F)
    {r : ℕ} (hr : 2 ≤ r) (hdeg : F.totalDegree = r)
    {N : ℕ} (hN : Real.exp ((r : ℝ) ^ 6) ≤ (N : ℝ)) :
    ((F.affineBoxPoints N).card : ℝ) ≤
      (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
        Real.exp (12 * Real.sqrt ((r : ℝ) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hN_r6 : r ^ 6 ≤ N := by
    have h1 : ((r ^ 6 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have h2 := Real.add_one_le_exp ((r : ℝ) ^ 6)
      push_cast; linarith
    exact_mod_cast h1
  have hN_ge1 : 1 ≤ N := le_trans (by
    calc 1 ≤ 2 ^ 6 := by norm_num
      _ ≤ r ^ 6 := Nat.pow_le_pow_left hr 6) hN_r6
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge_r6 : (r : ℝ) ^ 6 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hN
    rwa [Real.log_exp] at this
  set D : ℕ := ⌈Real.sqrt L⌉₊
  have hD_ge_r3 : r ^ 3 ≤ D := by
    have hr3 : ((r ^ 3 : ℕ) : ℝ) ≤ Real.sqrt L := by
      push_cast
      exact Real.le_sqrt_of_sq_le (by linarith [show ((r : ℝ) ^ 3) ^ 2 = (r : ℝ) ^ 6 by ring])
    exact_mod_cast hr3.trans (Nat.le_ceil (Real.sqrt L))
  set B : ℕ := (r + 1) * N
  have hB_ge1 : 1 ≤ B := Nat.mul_pos (by omega) hN_ge1
  set α : ℝ := 1 / (r : ℝ) + 2 / (D : ℝ)
  set P : ℕ := ⌈2 * (B : ℝ) ^ α⌉₊
  have hfinal := final_explicit_bound_le hr hN (D := D) (P := P) rfl rfl
  obtain ⟨c, Fint, hc_le, hFint_deg, hFint_lead, hFint_irr, hFint_prim, hFint_zero⟩ :=
    exists_shear_primitive_int hF hdeg
  set Fq : MvPolynomial (Fin 2) ℚ := Fint.map (Int.castRingHom ℚ)
  have hFq_deg : Fq.totalDegree = r := by
    have hsupp : Fq.support = Fint.support := by ext m; simp [Fq, mem_support_iff, coeff_map]
    rw [totalDegree, hsupp, ← totalDegree, hFint_deg]
  have hFq_lead : Fq.coeff (Finsupp.single 0 r) ≠ 0 := by
    rw [coeff_map]; exact Int.cast_ne_zero.mpr hFint_lead
  let φ : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ) - (c : ℤ) * (p.1 : ℤ))
  have hφ_inj : Function.Injective φ := fun p₁ p₂ heq ↦ by
    have hp1 : p₁.1 = p₂.1 := Int.ofNat.inj (congrArg Prod.fst heq)
    have h2 : (p₁.2 : ℤ) - (c : ℤ) * (p₁.1 : ℤ) = (p₂.2 : ℤ) - (c : ℤ) * (p₂.1 : ℤ) :=
      congrArg Prod.snd heq
    rw [hp1] at h2
    exact Prod.ext hp1 (Int.ofNat.inj (sub_left_inj.mp h2))
  set S_Z : Finset (ℤ × ℤ) := (F.affineBoxPoints N).image φ
  have hcard_eq : (F.affineBoxPoints N).card = S_Z.card :=
    (Finset.card_image_of_injective _ hφ_inj).symm
  have hS_zero : ∀ p ∈ S_Z, Fint.eval ![p.1, p.2] = 0 := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hFq0 := (hFint_zero (q.1 : ℚ) (q.2 : ℚ)).mp (mem_affineBoxPoints_iff.mp hq).2.2
    have hev := eval_map_ringHom (Int.castRingHom ℚ) Fint (q.1 : ℤ)
      ((q.2 : ℤ) - (c : ℤ) * (q.1 : ℤ))
    simp only [Int.coe_castRingHom, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hev
    change Fq.eval ![(q.1 : ℚ), (q.2 : ℚ) - (c : ℚ) * (q.1 : ℚ)] = _ at hev
    rw [hFq0] at hev; exact Int.cast_eq_zero.mp hev.symm
  have hS_box : ∀ p ∈ S_Z, |p.1| ≤ (B : ℤ) ∧ |p.2| ≤ (B : ℤ) := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    rcases mem_affineBoxPoints_iff.mp hq with ⟨hq1, hq2, _⟩
    have hq1Z : (q.1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hq1
    have hq2Z : (q.2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hq2
    have hcZ : (c : ℤ) ≤ (r : ℤ) := by exact_mod_cast hc_le
    have hBN : (B : ℤ) = ((r : ℤ) + 1) * (N : ℤ) := by dsimp only [B]; push_cast; ring
    exact ⟨by rw [abs_of_nonneg (Int.natCast_nonneg q.1), hBN]; nlinarith,
      by rw [abs_le, hBN]; constructor <;> nlinarith⟩
  let toQ : ℤ × ℤ → ℚ × ℚ := fun p ↦ ((p.1 : ℚ), (p.2 : ℚ))
  have htoQ_inj : Function.Injective toQ := fun p₁ p₂ h ↦
    Prod.ext (Int.cast_injective (congrArg Prod.fst h)) (Int.cast_injective (congrArg Prod.snd h))
  -- Case 1: Large-height dichotomy
  set M_r : ℕ := (NumberField.monomialBox 2 r).card
  by_cases hbig : ∃ m, ((M_r - 1).factorial : ℤ) * (B : ℤ) ^ (r * (M_r - 1)) < |Fint.coeff m|
  · obtain ⟨G, hGdeg, hGndvd, hGzero⟩ :=
      exists_aux_poly_of_large_coeff hFint_deg hr1 hB_ge1 hFint_prim hFint_irr S_Z
        hS_zero hS_box hbig
    have hfilt : (S_Z.image toQ).filter (fun q ↦ Fq.eval ![q.1, q.2] = 0 ∧ G.eval ![q.1, q.2] = 0) =
        S_Z.image toQ := by
      rw [Finset.filter_eq_self]
      intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact ⟨eval_map_rat_eq_zero (hS_zero p hp), hGzero p hp⟩
    have hSZ_le : S_Z.card ≤ 2 * r ^ 3 := by
      have h1 := card_common_zeros_le_of_irreducible_not_dvd hFint_irr hFq_deg hr1 hFq_lead
        hGdeg hGndvd (S_Z.image toQ)
      rw [hfilt, Finset.card_image_of_injective _ htoQ_inj] at h1
      calc S_Z.card ≤ 2 * r ^ 2 * r := h1
        _ = 2 * r ^ 3 := by ring
    calc ((F.affineBoxPoints N).card : ℝ)
      _ = (S_Z.card : ℝ) := by exact_mod_cast hcard_eq
      _ ≤ (2 * r ^ 3 : ℝ) := by exact_mod_cast hSZ_le
      _ ≤ (2 * r ^ 3 : ℝ) + 110 * (r : ℝ) ^ 7 * (P : ℝ) * (D : ℝ) := by
          linarith [show (0 : ℝ) ≤ 110 * (r : ℝ) ^ 7 * (P : ℝ) * (D : ℝ) by positivity]
      _ ≤ _ := hfinal
  -- Case 2: Bounded-height regime
  push Not at hbig
  set S_sing := S_Z.filter fun p ↦ (pderiv 0 Fint).eval ![p.1, p.2] = 0
  set S_reg := S_Z.filter fun p ↦ (pderiv 0 Fint).eval ![p.1, p.2] ≠ 0
  have hSZ_split : S_Z.card = S_sing.card + S_reg.card :=
    (Finset.card_filter_add_card_filter_not (s := S_Z)
      (p := fun p ↦ (pderiv 0 Fint).eval ![p.1, p.2] = 0)).symm
  have hsing_le : S_sing.card ≤ 2 * r ^ 3 := by
    have hfilt : (S_sing.image toQ).filter
        (fun q ↦ Fq.eval ![q.1, q.2] = 0 ∧ (pderiv 0 Fq).eval ![q.1, q.2] = 0) =
        S_sing.image toQ := by
      rw [Finset.filter_eq_self]
      intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpZ, hpD⟩
      exact ⟨eval_map_rat_eq_zero (hS_zero p hpZ),
        by rw [pderiv_zero_map_intCast_rat]; exact eval_map_rat_eq_zero hpD⟩
    have hcard := card_singular_zeros_le_of_irreducible hFint_irr hFq_deg hr1 hFq_lead
      (S_sing.image toQ)
    rwa [hfilt, Finset.card_image_of_injective _ htoQ_inj] at hcard
  have hSreg_bound : S_reg.card ≤ (11 * r ^ 4) * (r * (5 * P)) * (2 * r ^ 2 * D) :=
    bounded_height_reg_card_le hr hN_r6 hD_ge_r3 hN rfl hFint_deg hFint_lead hFint_irr S_reg
      (fun q hq ↦ hS_zero q (Finset.mem_filter.mp hq).1)
      (fun q hq ↦ (Finset.mem_filter.mp hq).2)
      (fun q hq ↦ hS_box q (Finset.mem_filter.mp hq).1) hbig
  have hnat : (F.affineBoxPoints N).card ≤ 2 * r ^ 3 + 110 * r ^ 7 * P * D := by
    rw [hcard_eq, hSZ_split]
    calc S_sing.card + S_reg.card
      _ ≤ 2 * r ^ 3 + (11 * r ^ 4) * (r * (5 * P)) * (2 * r ^ 2 * D) :=
          Nat.add_le_add hsing_le hSreg_bound
      _ = 2 * r ^ 3 + 110 * r ^ 7 * P * D := by ring
  have hreal : ((F.affineBoxPoints N).card : ℝ) ≤
      (2 * r ^ 3 : ℝ) + 110 * (r : ℝ) ^ 7 * (P : ℝ) * (D : ℝ) := by
    have hcast : ((2 * r ^ 3 + 110 * r ^ 7 * P * D : ℕ) : ℝ) =
        (2 * r ^ 3 : ℝ) + 110 * (r : ℝ) ^ 7 * (P : ℝ) * (D : ℝ) := by push_cast; ring
    rw [← hcast]; exact_mod_cast hnat
  exact hreal.trans hfinal

/-- **Explicit Bombieri--Pila Bound (Absolutely Irreducible Curves over `ℚ`)**: for every
bivariate rational polynomial `F : MvPolynomial (Fin 2) ℚ` whose complex image
`F.map (algebraMap ℚ ℂ)` is irreducible of total degree `r ≥ 2`, and every natural number `N`
with `exp(r ^ 6) ≤ N`, the number of lattice points in `{0, …, N}^2` on `F(x, y) = 0` is at most
`N ^ (1 / r) * exp(12 * √(r * log N * log (log N)))`. -/
theorem card_affineBoxPoints_le_bombieriPila_of_absIrreducible
    {F : MvPolynomial (Fin 2) ℚ} (hF : Irreducible (F.map (algebraMap ℚ ℂ)))
    {r : ℕ} (hr : 2 ≤ r) (hdeg : F.totalDegree = r)
    {N : ℕ} (hN : Real.exp ((r : ℝ) ^ 6) ≤ (N : ℝ)) :
    ((F.affineBoxPoints N).card : ℝ) ≤
      (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
        Real.exp (12 * Real.sqrt ((r : ℝ) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) :=
  card_affineBoxPoints_le_bombieriPila_of_irreducible
    (Irreducible.of_map (f := map (algebraMap ℚ ℂ)) hF) hr hdeg hN

/-- **Active non-vacuity witness**: the parabola `X 1 - X 0 ^ 2` in `ℚ[X, Y]` is absolutely
irreducible (its image in `ℂ[X, Y]` is irreducible), witnessing the hypotheses of
`MvPolynomial.card_affineBoxPoints_le_bombieriPila_of_absIrreducible`. -/
theorem irreducible_map_complex_parabola :
    Irreducible ((X (1 : Fin 2) - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).map (algebraMap ℚ ℂ)) := by
  let swap : MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ :=
    (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv
  let e : MvPolynomial (Fin 2) ℂ ≃+* Polynomial (Polynomial ℂ) :=
    swap.trans ((finSuccEquiv ℂ 1).toRingEquiv.trans
      (Polynomial.mapEquiv (uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv))
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  have himg : e ((X (1 : Fin 2) - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).map (algebraMap ℚ ℂ)) =
      Polynomial.X - Polynomial.C (Polynomial.X ^ 2) := by
    rw [map_sub, map_pow, map_X, map_X, map_sub, map_pow]
    have h1 : e (X (1 : Fin 2)) = Polynomial.X := by
      change Polynomial.map _ (finSuccEquiv ℂ 1 (rename (Equiv.swap 0 1) (X 1))) = Polynomial.X
      rw [rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero, Polynomial.map_X]
    have h0 : e (X (0 : Fin 2)) = Polynomial.C Polynomial.X := by
      have h1' : (1 : Fin 2) = (0 : Fin 1).succ := rfl
      change Polynomial.map _ (finSuccEquiv ℂ 1 (rename (Equiv.swap 0 1) (X 0))) = _
      rw [rename_X, Equiv.swap_apply_left, h1', finSuccEquiv_X_succ, Polynomial.map_C]
      change Polynomial.C (uniqueAlgEquiv ℂ (Fin 1) (X 0)) = Polynomial.C Polynomial.X
      simp [uniqueAlgEquiv]
    rw [h1, h0, ← Polynomial.C_pow]
  change Irreducible (e _)
  rw [himg]
  have hmon : (Polynomial.X - Polynomial.C (Polynomial.X ^ 2 : Polynomial ℂ)).Monic :=
    Polynomial.monic_X_sub_C _
  have hdeg1 : (Polynomial.X - Polynomial.C (Polynomial.X ^ 2 : Polynomial ℂ)).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C _
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases isUnit_iff_exists_inv.mp hu with ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hq
    have hd := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hmon.ne_zero hq0, hdeg1, Polynomial.natDegree_one] at hd; omega
  · have ha0 : a ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hab, h0, mul_zero])
    have hds := congrArg Polynomial.natDegree hab
    rw [Polynomial.natDegree_mul ha0 hb0, hdeg1] at hds
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
    rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha | hb
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, by
        have : a.coeff 0 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, ha]
        rw [this]; exact hlc⟩)
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by
        have : b.coeff 0 = b.leadingCoeff := by rw [Polynomial.leadingCoeff, hb]
        rw [this, mul_comm]; exact hlc⟩)

end ExplicitBombieriPila

end MvPolynomial

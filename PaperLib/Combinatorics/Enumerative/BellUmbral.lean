module

public import PaperLib.Analysis.OrthogonalPolynomials.CharlierZeros
public import PaperLib.Combinatorics.Enumerative.IntRBell
public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Basic

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Int.Basic

/-!
# Bell Umbral Calculus, Charlier Orthogonality, and Linear Independence Modulo Primes

This module develops the umbral functional and Charlier orthogonality for the Bell numbers using
the integral Charlier polynomials `Polynomial.charlierPolyInt` from
`PaperLib.Analysis.OrthogonalPolynomials.CharlierZeros`, bridges the Bell umbral functional to
the formal umbral pairing `PaperLib.PowerSeries.umbralPair`, and proves the
Lunnon--Pleasants--Stephens (1979) linear independence theorem modulo primes:

- `Bell.umbralEval`, `Bell.umbralEval_def`: the $\mathbb{Z}$-linear Bell umbral evaluation
  functional $\mathcal{E} : \mathbb{Z}[X] \to \mathbb{Z}$ sending $X^n \mapsto B_n$.
- `Bell.umbralEval_X_pow`, `Bell.umbralEval_C`, `Bell.umbralEval_intCast`, `Bell.umbralEval_one`,
  `Bell.umbralEval_X`, `Bell.umbralEval_X_add_pow`, `Bell.umbralEval_eq_umbralPair`: elementary
  umbral evaluations, the $r$-Bell evaluation $\mathcal{E}((X + r)^n) = B_{n, r}$, and the bridge
  to `PaperLib.PowerSeries.umbralPair` paired with `PowerSeries.intRBellSeries R 0`.
- `Bell.umbralEval_comp_X_add_one`, `Bell.umbralEval_descPochhammer`,
  `Bell.umbralEval_descPochhammer_comp_X_sub_one`, `Bell.descPochhammer_mul_descPochhammer`,
  `Bell.natDegree_charlierPolyInt_le`, `Bell.umbralEval_charlierPolyInt_mul_descPochhammer`: umbral
  shift identity, falling-factorial evaluation, derangement identity
  $\mathcal{E}((X - 1)^{\underline{k}}) = (-1)^k D_k$, Vandermonde falling-factorial product
  expansion, degree bound for `Polynomial.charlierPolyInt`, and Charlier orthogonality.
- `Nat.dvd_of_sum_mul_bell_modEq`, `Bell.exists_umbral_witness`: Lunnon--Pleasants--Stephens
  (1979) linear independence of consecutive shifts of the Bell sequence modulo any prime $p$,
  together with concrete non-vacuity and orthogonality witnesses.
-/

public section

open PaperLib.Polynomial

open Finset Polynomial

/-! ### Bell umbral functional and Charlier orthogonality -/

namespace Bell

/-- The $\mathbb{Z}$-linear Bell umbral evaluation functional
$\mathcal{E} : \mathbb{Z}[X] \to \mathbb{Z}$ uniquely determined by $\mathcal{E}(X^n) = B_n$ for
all $n \in \mathbb{N}$. -/
noncomputable def umbralEval : ℤ[X] →ₗ[ℤ] ℤ :=
  PaperLib.Polynomial.momentFunctional fun n : ℕ ↦ (n.bell : ℤ)

/-- Definitional unfolding of `Bell.umbralEval`. -/
theorem umbralEval_def (P : ℤ[X]) :
    umbralEval P = ∑ n ∈ P.support, P.coeff n * (n.bell : ℤ) :=
  PaperLib.Polynomial.momentFunctional_apply (fun n : ℕ ↦ (n.bell : ℤ)) P

/-- Evaluation of `Bell.umbralEval` on monomials: $\mathcal{E}(X^n) = B_n$. -/
@[simp, grind =]
theorem umbralEval_X_pow (n : ℕ) : umbralEval ((X : ℤ[X]) ^ n) = (n.bell : ℤ) :=
  PaperLib.Polynomial.momentFunctional_X_pow (fun k : ℕ ↦ (k.bell : ℤ)) n

/-- Evaluation of `Bell.umbralEval` on constants: $\mathcal{E}(c) = c$. -/
@[grind =]
theorem umbralEval_C (c : ℤ) : umbralEval (C c) = c := by
  have h : C c = c • (1 : ℤ[X]) := by simp [smul_eq_C_mul]
  rw [h, map_smul, ← pow_zero (X : ℤ[X]), umbralEval_X_pow, Nat.bell_zero, Nat.cast_one,
    smul_eq_mul, mul_one]

/-- Evaluation of `Bell.umbralEval` on integer casts: $\mathcal{E}(c) = c$. -/
@[simp, grind =]
theorem umbralEval_intCast (c : ℤ) : umbralEval (c : ℤ[X]) = c := by
  simpa [Polynomial.C_eq_intCast] using umbralEval_C c

/-- Evaluation of `Bell.umbralEval` on $1$: $\mathcal{E}(1) = 1$. -/
@[simp, grind =]
theorem umbralEval_one : umbralEval (1 : ℤ[X]) = 1 := by
  simpa using umbralEval_C 1

/-- Evaluation of `Bell.umbralEval` on $X$: $\mathcal{E}(X) = 1$. -/
@[simp, grind =]
theorem umbralEval_X : umbralEval (X : ℤ[X]) = 1 := by
  simpa using umbralEval_X_pow 1

/-- Umbral evaluation of $(X + r)^n$ equals the integer-indexed $r$-Bell number $B_{n, r}$. -/
@[grind =]
theorem umbralEval_X_add_pow (r : ℤ) (n : ℕ) :
    umbralEval (((X : ℤ[X]) + C r) ^ n) = Int.rBell n r := by
  rw [add_pow, map_sum, Int.rBell_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (X : ℤ[X]) ^ k * C r ^ (n - k) * ↑(n.choose k) =
      ((n.choose k : ℤ) * r ^ (n - k)) • (X : ℤ[X]) ^ k := by
    rw [smul_eq_C_mul, ← C_pow, ← Polynomial.C_eq_natCast, map_mul, map_natCast]
    ring
  rw [hterm, map_smul, umbralEval_X_pow, smul_eq_mul]
  ring

/-- Umbral shift identity $\mathcal{E}(P(X + 1)) = \mathcal{E}(P(X)\, X)$ for every
$P \in \mathbb{Z}[X]$. -/
theorem umbralEval_comp_X_add_one (P : ℤ[X]) :
    umbralEval (P.comp (X + 1)) = umbralEval (P * X) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, add_mul, map_add, map_add, hp, hq]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = a • (X : ℤ[X]) ^ n := Polynomial.smul_X_eq_monomial.symm
    rw [hmon, Polynomial.smul_comp, smul_mul_assoc, map_smul, map_smul, Polynomial.pow_comp,
      Polynomial.X_comp, ← pow_succ, ← Polynomial.C_1, umbralEval_X_add_pow, Int.rBell_one_right,
      umbralEval_X_pow]

/-- Umbral evaluation of falling factorials: $\mathcal{E}(X^{\underline{k}}) = 1$ for every
$k \in \mathbb{N}$. -/
@[simp, grind =]
theorem umbralEval_descPochhammer (k : ℕ) :
    umbralEval (descPochhammer ℤ k) = 1 := by
  have hIcc : ∀ n : ℕ, Finset.range (n + 1) = Finset.Icc 0 n := fun n ↦ by
    ext j
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  have h : ∀ n ∈ Finset.Icc 0 k, (n.bell : ℤ) =
      ∑ j ∈ Finset.Icc 0 n,
        Nat.rStirlingSecond 0 n j • umbralEval (descPochhammer ℤ j) := by
    intro n _
    have hp := congrArg umbralEval (X_add_pow_eq_sum_rStirlingSecond_descPochhammer ℤ 0 n)
    simp only [Nat.cast_zero, C_0, add_zero, umbralEval_X_pow, map_sum] at hp
    rw [hp, hIcc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Nat.cast_smul_eq_nsmul]
  have h1 : ∀ n ∈ Finset.Icc 0 k, (n.bell : ℤ) =
      ∑ j ∈ Finset.Icc 0 n, Nat.rStirlingSecond 0 n j • (1 : ℤ) := by
    intro n _
    rw [Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum, hIcc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Nat.rStirlingSecond_zero_left, nsmul_eq_mul, mul_one]
  have hkMem : k ∈ Finset.Icc 0 k := Finset.mem_Icc.2 ⟨Nat.zero_le k, le_rfl⟩
  have hinv1 := (PaperLib.Nat.rStirling_inversion_iff (M := ℤ) 0 k
    (fun j ↦ umbralEval (descPochhammer ℤ j)) (fun n ↦ (n.bell : ℤ))).1 h k hkMem
  have hinv2 := (PaperLib.Nat.rStirling_inversion_iff (M := ℤ) 0 k
    (fun _ ↦ (1 : ℤ)) (fun n ↦ (n.bell : ℤ))).1 h1 k hkMem
  exact hinv1.trans hinv2.symm

/-- Umbral derangement identity:
$\mathcal{E}((X - 1)^{\underline{k}}) = (-1)^k D_k$ for every $k \in \mathbb{N}$. -/
theorem umbralEval_descPochhammer_comp_X_sub_one (k : ℕ) :
    umbralEval ((descPochhammer ℤ k).comp (X - 1)) =
      (-1 : ℤ) ^ k * (numDerangements k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcomp : ((descPochhammer ℤ k).comp (X - 1)) * X =
        (descPochhammer ℤ (k + 1)).comp (X - 1) +
          ((k + 1 : ℕ) : ℤ) • (descPochhammer ℤ k).comp (X - 1) := by
      rw [descPochhammer_succ_right, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.natCast_comp, zsmul_eq_mul]
      push_cast
      ring
    have hmulX : umbralEval (((descPochhammer ℤ k).comp (X - 1)) * X) = 1 := by
      rw [← umbralEval_comp_X_add_one, Polynomial.comp_assoc]
      have hsub : ((X : ℤ[X]) - 1).comp (X + 1) = X := by simp
      rw [hsub, Polynomial.comp_X, umbralEval_descPochhammer]
    have hev := congrArg umbralEval hcomp
    rw [hmulX, map_add, map_smul, ih, smul_eq_mul] at hev
    have hrec : (numDerangements (k + 1) : ℤ) =
        ((k + 1 : ℕ) : ℤ) * (numDerangements k : ℤ) + (-1 : ℤ) ^ (k + 1) := by
      have h := numDerangements_succ k
      rw [h, pow_succ]
      push_cast
      ring
    rw [hrec, mul_add]
    have hpow : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hpow, pow_succ]
    linarith

/-- Bridge between `Bell.umbralEval` and the formal umbral pairing `PaperLib.PowerSeries.umbralPair`
with the zero-index $r$-Bell generating series `PowerSeries.intRBellSeries R 0` over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem umbralEval_eq_umbralPair {R : Type*} [CommRing R] [Algebra ℚ R] (P : ℤ[X]) :
    algebraMap ℤ R (umbralEval P) =
      PaperLib.PowerSeries.umbralPair (PowerSeries.intRBellSeries R 0)
        (P.map (Int.castRingHom R)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.map_add, PaperLib.PowerSeries.umbralPair_add_right, hp, hq]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = a • (X : ℤ[X]) ^ n := Polynomial.smul_X_eq_monomial.symm
    have hmap : (Polynomial.monomial n a).map (Int.castRingHom R) =
        (a : R) • (X : R[X]) ^ n := by
      rw [Polynomial.map_monomial, Int.coe_castRingHom, ← Polynomial.smul_X_eq_monomial]
    rw [hmap, PaperLib.PowerSeries.umbralPair_smul_right,
      PaperLib.PowerSeries.umbralPair_X_pow_right, PowerSeries.coeff_intRBellSeries,
      Int.rBell_zero_right, hmon, map_smul umbralEval, umbralEval_X_pow, smul_eq_mul, map_mul,
      show algebraMap ℤ R a = (a : R) from eq_intCast (algebraMap ℤ R) a]
    congr 1
    have hbell_z : algebraMap ℤ R (n.bell : ℤ) = (n.bell : R) := by simp
    have hnf_cast : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) :=
      (map_natCast (algebraMap ℚ R) n.factorial).symm
    have hbell_cast : (n.bell : R) = algebraMap ℚ R (n.bell : ℚ) :=
      (map_natCast (algebraMap ℚ R) n.bell).symm
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hbell_z, hnf_cast, hbell_cast, ← map_mul, Int.cast_natCast, mul_div_cancel₀ _ hnf]

/-- Falling-factorial Vandermonde product identity:
$X^{\underline{j}} X^{\underline{m}} = \sum_{t=0}^{\min(j, m)} t!\, \binom{j}{t} \binom{m}{t}
X^{\underline{j + m - t}}$ in $\mathbb{Z}[X]$. -/
theorem descPochhammer_mul_descPochhammer (j m : ℕ) :
    descPochhammer ℤ j * descPochhammer ℤ m =
      ∑ t ∈ Finset.range (min j m + 1),
        ((t.factorial * j.choose t * m.choose t : ℕ) : ℤ) • descPochhammer ℤ (j + m - t) := by
  have hgen : ∀ (m : ℕ),
      descPochhammer ℤ j * descPochhammer ℤ m =
        ∑ t ∈ Finset.range (m + 1),
          ((t.factorial * j.choose t * m.choose t : ℕ) : ℤ) •
            descPochhammer ℤ (j + m - t) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, ← mul_assoc, ih, Finset.sum_mul]
      have hterm : ∀ t ∈ Finset.range (m + 1),
          ((t.factorial * j.choose t * m.choose t : ℕ) : ℤ) •
              descPochhammer ℤ (j + m - t) * (X - (m : ℤ[X])) =
            ((t.factorial * j.choose t * m.choose t : ℕ) : ℤ) •
                descPochhammer ℤ (j + (m + 1) - t) +
              (((t + 1).factorial * j.choose (t + 1) * m.choose t : ℕ) : ℤ) •
                descPochhammer ℤ (j + (m + 1) - (t + 1)) := by
        intro t ht
        have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        by_cases htj : t ≤ j
        · have hstep : descPochhammer ℤ (j + m - t) * (X - (m : ℤ[X])) =
              descPochhammer ℤ (j + (m + 1) - t) +
                ((j - t : ℕ) : ℤ) • descPochhammer ℤ (j + m - t) := by
            rw [show j + (m + 1) - t = (j + m - t) + 1 by omega, descPochhammer_succ_right,
              zsmul_eq_mul, Int.cast_natCast, Nat.cast_sub (by omega : t ≤ j + m),
              Nat.cast_sub htj, Nat.cast_add]
            ring
          have habs : t.factorial * j.choose t * m.choose t * (j - t) =
              (t + 1).factorial * j.choose (t + 1) * m.choose t := by
            have hch : j.choose t * (j - t) = (t + 1) * j.choose (t + 1) := by
              have h := Nat.choose_succ_right_eq j t
              linarith
            rw [Nat.factorial_succ]
            calc
              t.factorial * j.choose t * m.choose t * (j - t)
                  = t.factorial * (j.choose t * (j - t)) * m.choose t := by ring
              _ = t.factorial * ((t + 1) * j.choose (t + 1)) * m.choose t := by rw [hch]
              _ = (t + 1) * t.factorial * j.choose (t + 1) * m.choose t := by ring
          rw [smul_mul_assoc, hstep, smul_add, smul_smul, ← Nat.cast_mul, habs,
            show j + (m + 1) - (t + 1) = j + m - t by omega]
        · have hjt : j < t := not_le.mp htj
          simp [Nat.choose_eq_zero_of_lt hjt, Nat.choose_eq_zero_of_lt (by omega : j < t + 1)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have h1 :
          ∑ t ∈ Finset.range (m + 1),
              ((t.factorial * j.choose t * m.choose t : ℕ) : ℤ) •
                descPochhammer ℤ (j + (m + 1) - t) =
            ∑ t ∈ Finset.range (m + 2),
              ((t.factorial * j.choose t * m.choose t : ℕ) : ℤ) •
                descPochhammer ℤ (j + (m + 1) - t) := by
        rw [Finset.sum_range_succ _ (m + 1), Nat.choose_eq_zero_of_lt m.lt_succ_self]
        simp
      have h2 :
          ∑ t ∈ Finset.range (m + 1),
              (((t + 1).factorial * j.choose (t + 1) * m.choose t : ℕ) : ℤ) •
                descPochhammer ℤ (j + (m + 1) - (t + 1)) =
            ∑ t ∈ Finset.range (m + 2),
              ((t.factorial * j.choose t *
                  (if t = 0 then 0 else m.choose (t - 1)) : ℕ) : ℤ) •
                descPochhammer ℤ (j + (m + 1) - t) := by
        rw [Finset.sum_range_succ' _ (m + 1)]
        simp
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← add_smul, ← Nat.cast_add]
      congr 1
      cases t with
      | zero => simp
      | succ t =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ m t]
        change ((t + 1).factorial * j.choose (t + 1) * m.choose (t + 1) +
            (t + 1).factorial * j.choose (t + 1) * m.choose t : ℤ) =
          ((t + 1).factorial * j.choose (t + 1) * (m.choose t + m.choose (t + 1)) : ℤ)
        ring
  rw [hgen m]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right j m)))
    fun t _ ht ↦ ?_
  have hgt : min j m < t := by simp only [Finset.mem_range, not_lt] at ht; omega
  rcases le_total j m with hjm | hmj
  · rw [min_eq_left hjm] at hgt
    simp [Nat.choose_eq_zero_of_lt hgt]
  · rw [min_eq_right hmj] at hgt
    simp [Nat.choose_eq_zero_of_lt hgt]

/-- Degree bound $\deg C_k^{(1)} \le k$ for `Polynomial.charlierPolyInt`. -/
theorem natDegree_charlierPolyInt_le (k : ℕ) : (Polynomial.charlierPolyInt k).natDegree ≤ k := by
  rw [Polynomial.charlierPolyInt_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun j hj ↦ ?_⟩
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc
    (C ((-1 : ℤ) ^ j * (k.choose j : ℤ)) * descPochhammer ℤ j).natDegree
        ≤ (C ((-1 : ℤ) ^ j * (k.choose j : ℤ))).natDegree + (descPochhammer ℤ j).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ 0 + j := by rw [Polynomial.natDegree_C, descPochhammer_natDegree]
    _ ≤ k := by omega

private lemma alternating_sum_choose_mul_choose_charlier {k t : ℕ} (htk : t ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ j * (k.choose j : ℤ) * (j.choose t : ℤ) =
      if t = k then (-1 : ℤ) ^ k else 0 := by
  rw [(by omega : k + 1 = t + (k - t + 1)), Finset.sum_range_add]
  have hlow :
      ∑ j ∈ Finset.range t,
        (-1 : ℤ) ^ j * (k.choose j : ℤ) * (j.choose t : ℤ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero]
  rw [hlow, zero_add]
  have hrew :
      ∑ i ∈ Finset.range (k - t + 1),
          (-1 : ℤ) ^ (t + i) * (k.choose (t + i) : ℤ) * ((t + i).choose t : ℤ) =
        (-1 : ℤ) ^ t * (k.choose t : ℤ) * ∑ i ∈ Finset.range (k - t + 1),
          (-1 : ℤ) ^ i * (1 : ℤ) ^ (k - t - i) * ((k - t).choose i : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcm : k.choose (t + i) * (t + i).choose t = k.choose t * (k - t).choose i := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right t i) (n := k)
    have hcmz : (k.choose (t + i) : ℤ) * ((t + i).choose t : ℤ) =
        (k.choose t : ℤ) * ((k - t).choose i : ℤ) := by exact_mod_cast hcm
    calc
      (-1 : ℤ) ^ (t + i) * (k.choose (t + i) : ℤ) * ((t + i).choose t : ℤ)
          = (-1 : ℤ) ^ t * (-1 : ℤ) ^ i *
              ((k.choose (t + i) : ℤ) * ((t + i).choose t : ℤ)) := by rw [pow_add]; ring
      _ = (-1 : ℤ) ^ t * (k.choose t : ℤ) *
            ((-1 : ℤ) ^ i * (1 : ℤ) ^ (k - t - i) * ((k - t).choose i : ℤ)) := by
        rw [hcmz, one_pow]; ring
  rw [hrew, ← add_pow (-1 : ℤ) (1 : ℤ) (k - t)]
  rcases eq_or_ne t k with rfl | hne
  · simp
  · simp [hne, zero_pow (by omega : k - t ≠ 0)]

/-- Charlier orthogonality for `Polynomial.charlierPolyInt`:
$\mathcal{E}(C_k^{(1)}(X)\, X^{\underline{m}}) = (-1)^k k!\, \binom{m}{k}$ for all
$k, m \in \mathbb{N}$ (vanishing for $m < k$ and equalling $(-1)^k k!$ for $m = k$). -/
theorem umbralEval_charlierPolyInt_mul_descPochhammer (k m : ℕ) :
    umbralEval (Polynomial.charlierPolyInt k * descPochhammer ℤ m) =
      (-1 : ℤ) ^ k * (k.factorial : ℤ) * (m.choose k : ℤ) := by
  rw [Polynomial.charlierPolyInt_def, Finset.sum_mul, map_sum]
  have hev_prod : ∀ j ∈ Finset.range (k + 1),
      umbralEval (descPochhammer ℤ j * descPochhammer ℤ m) =
        ∑ t ∈ Finset.range (k + 1),
          (t.factorial : ℤ) * (j.choose t : ℤ) * (m.choose t : ℤ) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [descPochhammer_mul_descPochhammer, map_sum]
    simp_rw [map_smul, umbralEval_descPochhammer, smul_eq_mul, mul_one, Nat.cast_mul]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
      ((Nat.min_le_left j m).trans hjk))) fun t _ hnot ↦ ?_
    have hgt : min j m < t := by simp only [Finset.mem_range, not_lt] at hnot; omega
    rcases le_total j m with hjm | hmj
    · rw [min_eq_left hjm] at hgt
      simp [Nat.choose_eq_zero_of_lt hgt]
    · rw [min_eq_right hmj] at hgt
      simp [Nat.choose_eq_zero_of_lt hgt]
  calc
    ∑ j ∈ Finset.range (k + 1),
        umbralEval (C ((-1 : ℤ) ^ j * (k.choose j : ℤ)) * descPochhammer ℤ j *
          descPochhammer ℤ m)
        = ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℤ) ^ j * (k.choose j : ℤ)) *
              ∑ t ∈ Finset.range (k + 1),
                (t.factorial : ℤ) * (j.choose t : ℤ) * (m.choose t : ℤ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← smul_eq_C_mul, smul_mul_assoc, map_smul, smul_eq_mul, hev_prod j hj]
    _ = ∑ t ∈ Finset.range (k + 1),
          (t.factorial : ℤ) * (m.choose t : ℤ) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ j * (k.choose j : ℤ) * (j.choose t : ℤ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ t ∈ Finset.range (k + 1),
          (t.factorial : ℤ) * (m.choose t : ℤ) * (if t = k then (-1 : ℤ) ^ k else 0) :=
      Finset.sum_congr rfl fun t ht ↦ by
        have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [alternating_sum_choose_mul_choose_charlier htk]
    _ = (-1 : ℤ) ^ k * (k.factorial : ℤ) * (m.choose k : ℤ) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.self_mem_range_succ, ↓reduceIte]
      ring

end Bell

/-! ### Lunnon--Pleasants--Stephens linear independence modulo primes -/

namespace Nat

/-- Lunnon--Pleasants--Stephens (1979) linear independence of consecutive shifts of the Bell
sequence modulo a prime $p$: if $A < p$ and
$\sum_{k=0}^{A} \alpha(k) B_{n + k} \equiv 0 \pmod{p}$ for all $0 \le n \le A$, then
$p \mid \alpha(k)$ for every $0 \le k \le A$. -/
theorem dvd_of_sum_mul_bell_modEq {p A : ℕ} (hp : p.Prime) (hAp : A < p) (α : ℕ → ℤ)
    (hsum : ∀ n ≤ A, (p : ℤ) ∣ ∑ k ∈ Finset.range (A + 1), α k * ((n + k).bell : ℤ)) :
    ∀ k ≤ A, (p : ℤ) ∣ α k := by
  let P : ℤ[X] := ∑ k ∈ Finset.range (A + 1), α k • (X : ℤ[X]) ^ k
  have hQ_dvd : ∀ Q : ℤ[X], Q.natDegree ≤ A → (p : ℤ) ∣ Bell.umbralEval (Q * P) := by
    intro Q hQ
    have hQexp : Q = ∑ n ∈ Finset.range (A + 1), Q.coeff n • (X : ℤ[X]) ^ n := by
      ext m
      rw [Polynomial.finsetSum_coeff]
      simp_rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, zsmul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hm
      · rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hQexp, Finset.sum_mul, map_sum]
    refine Finset.dvd_sum fun n hn ↦ ?_
    have hnA : n ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    apply dvd_mul_of_dvd_right
    have hXP : Bell.umbralEval ((X : ℤ[X]) ^ n * P) =
        ∑ k ∈ Finset.range (A + 1), α k * ((n + k).bell : ℤ) := by
      simp only [P, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, map_smul, ← pow_add, Bell.umbralEval_X_pow, smul_eq_mul]
    rw [hXP]
    exact hsum n hnA
  let β (m : ℕ) : ℤ := ∑ k ∈ Finset.range (A + 1), α k * (Nat.rStirlingSecond 0 k m : ℤ)
  have hP_desc : P = ∑ m ∈ Finset.range (A + 1), β m • descPochhammer ℤ m := by
    simp only [P]
    calc
      ∑ k ∈ Finset.range (A + 1), α k • (X : ℤ[X]) ^ k
          = ∑ k ∈ Finset.range (A + 1),
              α k • ∑ m ∈ Finset.range (A + 1),
                (Nat.rStirlingSecond 0 k m : ℤ) • descPochhammer ℤ m := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkA : k ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        congr 1
        have hxp := X_add_pow_eq_sum_rStirlingSecond_descPochhammer ℤ 0 k
        simp only [Nat.cast_zero, C_0, add_zero] at hxp
        rw [hxp]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
        have hkm : k < m := by simp only [Finset.mem_range, not_lt] at hm; omega
        rw [Nat.rStirlingSecond_eq_zero_of_lt hkm, Nat.cast_zero, zero_smul]
      _ = ∑ m ∈ Finset.range (A + 1), β m • descPochhammer ℤ m := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [β, Finset.sum_smul]
  have hβ_dvd : ∀ d ≤ A, (p : ℤ) ∣ β (A - d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdA
      set j := A - d
      have hjA : j ≤ A := Nat.sub_le A d
      have hdiv := hQ_dvd (Polynomial.charlierPolyInt j)
        ((Bell.natDegree_charlierPolyInt_le j).trans hjA)
      rw [hP_desc, Finset.mul_sum, map_sum] at hdiv
      have hsum_eval :
          ∑ m ∈ Finset.range (A + 1),
              Bell.umbralEval (Polynomial.charlierPolyInt j * (β m • descPochhammer ℤ m)) =
            β j * ((-1 : ℤ) ^ j * (j.factorial : ℤ)) +
              ∑ m ∈ (Finset.range (A + 1)).erase j,
                β m * ((-1 : ℤ) ^ j * (j.factorial : ℤ) * (m.choose j : ℤ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjA))]
        congr 1
        · rw [mul_smul_comm, map_smul, Bell.umbralEval_charlierPolyInt_mul_descPochhammer,
            Nat.choose_self, Nat.cast_one, mul_one, smul_eq_mul]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_smul_comm, map_smul, Bell.umbralEval_charlierPolyInt_mul_descPochhammer,
            smul_eq_mul]
      rw [hsum_eval] at hdiv
      have hrest_dvd : (p : ℤ) ∣ ∑ m ∈ (Finset.range (A + 1)).erase j,
          β m * ((-1 : ℤ) ^ j * (j.factorial : ℤ) * (m.choose j : ℤ)) := by
        refine Finset.dvd_sum fun m hm ↦ ?_
        have hmj_ne : m ≠ j := Finset.ne_of_mem_erase hm
        have hmA : m ≤ A :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
        rcases lt_or_gt_of_ne hmj_ne with hmj | hjm
        · rw [Nat.choose_eq_zero_of_lt hmj]
          simp
        · have hsub : A - (A - m) = m := Nat.sub_sub_self hmA
          have hlt : A - m < d := by omega
          have hbm : (p : ℤ) ∣ β m := hsub ▸ ih (A - m) hlt (Nat.sub_le A m)
          exact dvd_mul_of_dvd_left hbm _
      have hterm_dvd : (p : ℤ) ∣ β j * ((-1 : ℤ) ^ j * (j.factorial : ℤ)) :=
        (dvd_add_left hrest_dvd).mp hdiv
      have hterm_dvd' : (p : ℤ) ∣ β j * (j.factorial : ℤ) := by
        have hmul := dvd_mul_of_dvd_left hterm_dvd ((-1 : ℤ) ^ j)
        have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by rw [← mul_pow]; norm_num
        have heq : β j * ((-1 : ℤ) ^ j * (j.factorial : ℤ)) * (-1 : ℤ) ^ j =
            β j * (j.factorial : ℤ) := by
          calc
            β j * ((-1 : ℤ) ^ j * (j.factorial : ℤ)) * (-1 : ℤ) ^ j
                = β j * (((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) * (j.factorial : ℤ)) := by ring
            _ = β j * (j.factorial : ℤ) := by rw [hsq, one_mul]
        rwa [heq] at hmul
      have hnotdvd_nat : ¬ p ∣ j.factorial := by
        intro hpf
        have := (Nat.Prime.dvd_factorial hp).mp hpf
        omega
      have hnotdvd : ¬ (p : ℤ) ∣ (j.factorial : ℤ) := by
        exact_mod_cast hnotdvd_nat
      have hprime : _root_.Prime (p : ℤ) :=
        Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      exact (hprime.dvd_or_dvd hterm_dvd').resolve_right hnotdvd
  have hβ_all : ∀ m ≤ A, (p : ℤ) ∣ β m := fun m hm ↦
    Nat.sub_sub_self hm ▸ hβ_dvd (A - m) (Nat.sub_le A m)
  intro k hkA
  have hPcoeff : P.coeff k = α k := by
    simp only [P, Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_le hkA) h
  rw [← hPcoeff, hP_desc, Polynomial.finsetSum_coeff]
  refine Finset.dvd_sum fun m hm ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul]
  exact dvd_mul_of_dvd_left (hβ_all m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) _

end Nat

namespace Bell

/-- Non-vacuity and orthogonality witness for `Bell.umbralEval` and `Polynomial.charlierPolyInt`:
verifies $\mathcal{E}((X + 1)^3) = B_{3, 1} = 15$,
$\mathcal{E}((X - 1)^{\underline{4}}) = (-1)^4 D_4 = 9$,
$\mathcal{E}(C_2^{(1)}(X)\, X^{\underline{2}}) = 2$,
$\mathcal{E}(C_2^{(1)}(X)\, X^{\underline{1}}) = 0$, and
$\mathcal{E}(C_1^{(1)}(X)\, X^{\underline{1}}) = -1$. -/
theorem exists_umbral_witness :
    umbralEval (((X : ℤ[X]) + C 1) ^ 3) = 15 ∧
      umbralEval ((descPochhammer ℤ 4).comp (X - 1)) = 9 ∧
      umbralEval (Polynomial.charlierPolyInt 2 * descPochhammer ℤ 2) = 2 ∧
      umbralEval (Polynomial.charlierPolyInt 2 * descPochhammer ℤ 1) = 0 ∧
      umbralEval (Polynomial.charlierPolyInt 1 * descPochhammer ℤ 1) = -1 := by
  have h1 : umbralEval (((X : ℤ[X]) + C 1) ^ 3) = 15 := by
    rw [umbralEval_X_add_pow, Int.rBell_one_right]
    have h4 : Nat.bell 4 = 15 := by
      rw [Nat.bell_eq_sum_stirlingSecond]
      decide
    exact_mod_cast h4
  have h2 : umbralEval ((descPochhammer ℤ 4).comp (X - 1)) = 9 := by
    rw [umbralEval_descPochhammer_comp_X_sub_one]
    have hd4 : numDerangements 4 = 9 := by decide
    rw [hd4]
    norm_num
  have h3 : umbralEval (Polynomial.charlierPolyInt 2 * descPochhammer ℤ 2) = 2 := by
    rw [umbralEval_charlierPolyInt_mul_descPochhammer]
    norm_num
  have h4 : umbralEval (Polynomial.charlierPolyInt 2 * descPochhammer ℤ 1) = 0 := by
    rw [umbralEval_charlierPolyInt_mul_descPochhammer]
    norm_num
  have h5 : umbralEval (Polynomial.charlierPolyInt 1 * descPochhammer ℤ 1) = -1 := by
    rw [umbralEval_charlierPolyInt_mul_descPochhammer]
    norm_num
  exact ⟨h1, h2, h3, h4, h5⟩

end Bell

end

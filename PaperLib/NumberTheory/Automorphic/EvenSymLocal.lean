module

public import PaperLib.NumberTheory.Automorphic.SL3Maass.MaassCuspForm
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Nat.Factorization.Induction

/-!
# Local Even-Adjoint Satake Power Series and Global Rankin–Selberg Cards

This module develops the purely algebraic and combinatorial foundations for the even-adjoint
Rankin–Selberg $L$-functions $L(s, \mathrm{Ad}^{2k}(f) \times (\mathrm{Ad}^{2k'}(f) \otimes \chi))$
attached to a local Satake parameter map $\gamma : \mathbb{N} \to \mathbb{C}$ and a Dirichlet
character $\chi \pmod q$:

1. **Local Satake formal power series** (`evenSymSatake`, `evenSymPowerSum`, `geomPowerSeries`,
   `evenSymLocalSeries`, `evenSymLocalCoeff`): Euler-factor inversion
   (`evenSymLocalPoly_mul_tsum_eq_one`, `evenSymLocalPoly_ne_zero_of_summable`), Euler derivation
   logarithmic-derivative recurrence (`evenSymLocalCoeff_mul_nat_eq_sum`), diagonal reality and
   nonnegativity (`evenSymPowerSum_im_eq_zero`, `evenSymLocalCoeff_diag_nonneg`,
   `evenSymLocalCoeff_diag_im`), and the $(1, 0)$ cubic recurrence.
2. **Global Dirichlet coefficients, generalized von Mangoldt function, and analytic cards**
   (`evenSymRankinCoeff`, `evenSymRankinVonMangoldt`, `evenSymGammaR`, `evenSymRankinCard`):
   coprime multiplicativity, reduction at $(0, 0, 1, 1)$ to `ArithmeticFunction.zeta`, exact card
   identification `evenSymRankinCard_one_zero_eq_sl3QuadTwistCard` at $(1, 0, 8d, \chi_{8d})$,
   diagonal positivity/reality, and the exact Dirichlet convolution
   `evenSymRankinCoeff_mul_log_eq_sum_divisors`.

Every theorem in this module is proved unconditionally under standard Lean axioms.

## References

- S. S. Gelbart and H. Jacquet, *A relation between automorphic representations of
  $\mathrm{GL}(2)$ and $\mathrm{GL}(3)$*, Ann. Sci. École Norm. Sup. (4) **11** (1978), 471–542,
  doi:10.24033/asens.1355.
- H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. **105** (1983), 367–464, doi:10.2307/2374264.
- D. Goldfeld, *Automorphic Forms and $L$-Functions for the Group $\mathrm{GL}(n, \mathbb{R})$*,
  Cambridge Studies in Advanced Mathematics **99**, Cambridge University Press, 2006.

## Tags

SL(3, Z), Satake parameters, Rankin-Selberg L-functions, Euler factors, von Mangoldt convolution
-/

public section

open Complex ComplexConjugate
open scoped ArithmeticFunction

namespace PaperLib.AutomorphicForm

open PaperLib.DirichletCharacter

/-! ### 1. Local Even-Adjoint Satake Power Series -/

section LocalPowerSeries

/-- The $i$-th Satake parameter $z^{i - k}$ of the degree-$k$ even adjoint lift
$\mathrm{Ad}^{2k}$ attached to a local parameter $z \in \mathbb{C}$. -/
noncomputable def evenSymSatake (z : ℂ) (k : ℕ) (i : Fin (2 * k + 1)) : ℂ :=
  z ^ ((i : ℤ) - (k : ℤ))

/-- Definitional equation for `PaperLib.AutomorphicForm.evenSymSatake`. -/
lemma evenSymSatake_def (z : ℂ) (k : ℕ) (i : Fin (2 * k + 1)) :
    evenSymSatake z k i = z ^ ((i : ℤ) - (k : ℤ)) := by rfl

/-- The $m$-th power sum $S_k(z, m) = \sum_{i = 0}^{2k} (z^{i - k})^m$ of the degree-$k$ even
adjoint Satake parameters. -/
noncomputable def evenSymPowerSum (z : ℂ) (k m : ℕ) : ℂ :=
  ∑ i : Fin (2 * k + 1), (evenSymSatake z k i) ^ m

/-- Definitional equation for `PaperLib.AutomorphicForm.evenSymPowerSum`. -/
lemma evenSymPowerSum_def (z : ℂ) (k m : ℕ) :
    evenSymPowerSum z k m = ∑ i : Fin (2 * k + 1), (evenSymSatake z k i) ^ m := by rfl

/-- The geometric formal power series $\sum_{e = 0}^{\infty} a^e X^e \in \mathbb{C}\llbracket X
\rrbracket$. -/
noncomputable def geomPowerSeries (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun e ↦ a ^ e

/-- Definitional equation for `PaperLib.AutomorphicForm.geomPowerSeries`. -/
lemma geomPowerSeries_def (a : ℂ) :
    geomPowerSeries a = PowerSeries.mk fun e ↦ a ^ e := by rfl

/-- The local Rankin–Selberg formal power series
$\prod_{i = 0}^{2k} \prod_{j = 0}^{2k'} (1 - z^{(i - k) + (j - k')} w X)^{-1}$ in
$\mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def evenSymLocalSeries (z w : ℂ) (k k' : ℕ) : PowerSeries ℂ :=
  ∏ i : Fin (2 * k + 1), ∏ j : Fin (2 * k' + 1),
    geomPowerSeries (evenSymSatake z k i * evenSymSatake z k' j * w)

/-- Definitional equation for `PaperLib.AutomorphicForm.evenSymLocalSeries`. -/
lemma evenSymLocalSeries_def (z w : ℂ) (k k' : ℕ) :
    evenSymLocalSeries z w k k' =
      ∏ i : Fin (2 * k + 1), ∏ j : Fin (2 * k' + 1),
        geomPowerSeries (evenSymSatake z k i * evenSymSatake z k' j * w) := by rfl

/-- The $e$-th local Dirichlet coefficient $c_{k, k'}(z, w; e) = [X^e]\,F_{k, k'}(z, w; X)$. -/
noncomputable def evenSymLocalCoeff (z w : ℂ) (k k' e : ℕ) : ℂ :=
  PowerSeries.coeff e (evenSymLocalSeries z w k k')

/-- Definitional equation for `PaperLib.AutomorphicForm.evenSymLocalCoeff`. -/
lemma evenSymLocalCoeff_def (z w : ℂ) (k k' e : ℕ) :
    evenSymLocalCoeff z w k k' e = PowerSeries.coeff e (evenSymLocalSeries z w k k') := by rfl

private lemma one_sub_C_mul_X_mul_geomPowerSeries (a : ℂ) :
    (1 - PowerSeries.C a * PowerSeries.X) * geomPowerSeries a = 1 := by
  ext e
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  cases e with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, zero_mul, mul_zero, sub_zero]
    simp [geomPowerSeries, PowerSeries.constantCoeff_mk]
  | succ n =>
    simp [geomPowerSeries, PowerSeries.coeff_succ_X_mul, pow_succ']

private lemma linearFactor_toPowerSeries (a : ℂ) :
    (1 - Polynomial.C a * Polynomial.X).toPowerSeries = 1 - PowerSeries.C a * PowerSeries.X := by
  simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]

private lemma toPowerSeries_finsetProd {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    (∏ i ∈ s, f i).toPowerSeries = ∏ i ∈ s, (f i).toPowerSeries := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Polynomial.coe_mul, ih, Finset.prod_insert his]

private lemma polynomial_eval_mul_tsum_of_toPowerSeries_mul_eq_one
    (P : Polynomial ℂ) (F : PowerSeries ℂ) (hPF : P.toPowerSeries * F = 1)
    {x : ℂ} (hsum : Summable fun e : ℕ ↦ PowerSeries.coeff e F * x ^ e) :
    P.eval x * (∑' e : ℕ, PowerSeries.coeff e F * x ^ e) = 1 := by
  have hmul : P.eval x * (∑' e : ℕ, PowerSeries.coeff e F * x ^ e) =
      ∑ r ∈ Finset.range (P.natDegree + 1),
        ∑' n : ℕ, (if r ≤ n then P.coeff r * PowerSeries.coeff (n - r) F * x ^ n else 0) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← tsum_mul_left]
    let g : ℕ → ℂ := fun n ↦
      if r ≤ n then P.coeff r * PowerSeries.coeff (n - r) F * x ^ n else 0
    have hcomp : (fun e : ℕ ↦ P.coeff r * x ^ r * (PowerSeries.coeff e F * x ^ e)) =
        fun e : ℕ ↦ g (e + r) := by
      funext e
      simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
      ring
    rw [hcomp]
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun e ↦ e.1 + r) ?_ ?_ ?_
    · intro a b hab; exact Subtype.ext (Nat.add_right_cancel hab)
    · intro n hn
      have hrn : r ≤ n := by
        by_contra hlt
        exact hn (by simp only [hlt, ↓reduceIte])
      refine ⟨⟨n - r, ?_⟩, Nat.sub_add_cancel hrn⟩
      change g (n - r + r) ≠ 0
      rwa [Nat.sub_add_cancel hrn]
    · intro e; rfl
  have hs_row (r : ℕ) :
      Summable fun n : ℕ ↦
        if r ≤ n then P.coeff r * PowerSeries.coeff (n - r) F * x ^ n else 0 := by
    have h1 : Summable fun e : ℕ ↦ P.coeff r * x ^ r * (PowerSeries.coeff e F * x ^ e) :=
      hsum.mul_left _
    have h2 :
        (fun e : ℕ ↦
          if r ≤ e + r then P.coeff r * PowerSeries.coeff (e + r - r) F * x ^ (e + r) else 0) =
        fun e : ℕ ↦ P.coeff r * x ^ r * (PowerSeries.coeff e F * x ^ e) := by
      funext e
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
      ring
    rw [← h2] at h1
    exact (summable_nat_add_iff r).mp h1
  rw [hmul, ← Summable.tsum_finsetSum fun r _ ↦ hs_row r]
  have hterm (n : ℕ) :
      (∑ r ∈ Finset.range (P.natDegree + 1),
          if r ≤ n then P.coeff r * PowerSeries.coeff (n - r) F * x ^ n else 0) =
        if n = 0 then 1 else 0 := by
    have hcoeff : PowerSeries.coeff n (P.toPowerSeries * F) = if n = 0 then 1 else 0 := by
      rw [hPF, PowerSeries.coeff_one]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a P.toPowerSeries * PowerSeries.coeff b F)] at hcoeff
    have hsum_eq :
        (∑ r ∈ Finset.range (P.natDegree + 1),
            if r ≤ n then P.coeff r * PowerSeries.coeff (n - r) F * x ^ n else 0) =
          (∑ r ∈ Finset.range (n + 1),
            P.coeff r * PowerSeries.coeff (n - r) F) * x ^ n := by
      rw [Finset.sum_mul, ← Finset.sum_filter]
      have hsub : (Finset.range (P.natDegree + 1)).filter (fun r ↦ r ≤ n) ⊆ Finset.range (n + 1) :=
        fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2)
      rw [Finset.sum_subset hsub]
      intro r hr hnot
      have hgt : P.natDegree < r := by
        simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le] at hnot
        by_contra hle
        exact Nat.not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          (hnot (Nat.lt_succ_of_le (Nat.not_lt.mp hle)))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, zero_mul]
    rw [hsum_eq]
    have hcoeff' : (∑ r ∈ Finset.range (n + 1), P.coeff r * PowerSeries.coeff (n - r) F) =
        if n = 0 then 1 else 0 := by
      simpa [Polynomial.coeff_coe] using hcoeff
    rw [hcoeff']
    split_ifs with hn
    · subst hn; simp
    · simp
  simp_rw [hterm]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

/-- The constant local coefficient equals $1$. -/
@[simp] theorem evenSymLocalCoeff_zero (z w : ℂ) (k k' : ℕ) :
    evenSymLocalCoeff z w k k' 0 = 1 := by
  simp only [evenSymLocalCoeff, evenSymLocalSeries, PowerSeries.coeff_zero_eq_constantCoeff,
    map_prod]
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
  simp [geomPowerSeries, PowerSeries.constantCoeff_mk]

/-- At $k = k' = 0$, $c_{0, 0}(z, w; e) = w^e$. -/
@[simp] theorem evenSymLocalCoeff_zero_zero (z w : ℂ) (e : ℕ) :
    evenSymLocalCoeff z w 0 0 e = w ^ e := by
  simp [evenSymLocalCoeff, evenSymLocalSeries, evenSymSatake, geomPowerSeries]

/-- Euler-factor inversion: wherever $\sum_{e = 0}^\infty c_{k, k'}(z, w; e)\,x^e$ converges, its
product with the local Euler polynomial equals $1$. -/
theorem evenSymLocalPoly_mul_tsum_eq_one (z w : ℂ) (k k' : ℕ) {x : ℂ}
    (hsum : Summable fun e : ℕ ↦ evenSymLocalCoeff z w k k' e * x ^ e) :
    (∏ i : Fin (2 * k + 1), ∏ j : Fin (2 * k' + 1),
        (1 - evenSymSatake z k i * evenSymSatake z k' j * w * x)) *
      (∑' e : ℕ, evenSymLocalCoeff z w k k' e * x ^ e) = 1 := by
  let P : Polynomial ℂ :=
    ∏ i : Fin (2 * k + 1), ∏ j : Fin (2 * k' + 1),
      (1 - Polynomial.C (evenSymSatake z k i * evenSymSatake z k' j * w) * Polynomial.X)
  have hPF : P.toPowerSeries * evenSymLocalSeries z w k k' = 1 := by
    simp only [P, evenSymLocalSeries, toPowerSeries_finsetProd, linearFactor_toPowerSeries,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
    exact one_sub_C_mul_X_mul_geomPowerSeries _
  have heval : P.eval x =
      ∏ i : Fin (2 * k + 1), ∏ j : Fin (2 * k' + 1),
        (1 - evenSymSatake z k i * evenSymSatake z k' j * w * x) := by
    simp [P, Polynomial.eval_prod]
  rw [← heval]
  exact polynomial_eval_mul_tsum_of_toPowerSeries_mul_eq_one P (evenSymLocalSeries z w k k')
    hPF hsum

/-- Wherever $\sum_{e = 0}^\infty c_{k, k'}(z, w; e)\,x^e$ converges, the local Euler polynomial
does not vanish at $x$. -/
theorem evenSymLocalPoly_ne_zero_of_summable (z w : ℂ) (k k' : ℕ) {x : ℂ}
    (hsum : Summable fun e : ℕ ↦ evenSymLocalCoeff z w k k' e * x ^ e) :
    ∏ i : Fin (2 * k + 1), ∏ j : Fin (2 * k' + 1),
        (1 - evenSymSatake z k i * evenSymSatake z k' j * w * x) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (evenSymLocalPoly_mul_tsum_eq_one z w k k' hsum)

/-- Euler derivation $D(\sum c_e X^e) = \sum e c_e X^e$ on `PowerSeries ℂ`. -/
private noncomputable def eulerDeriv (F : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun e ↦ (e : ℂ) * PowerSeries.coeff e F

private lemma eulerDeriv_mul (F G : PowerSeries ℂ) :
    eulerDeriv (F * G) = eulerDeriv F * G + F * eulerDeriv G := by
  ext e
  simp only [eulerDeriv, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : (ij.1 : ℂ) + (ij.2 : ℂ) = (e : ℂ) := by
    exact_mod_cast Finset.mem_antidiagonal.mp hij
  linear_combination -(PowerSeries.coeff ij.1 F * PowerSeries.coeff ij.2 G) * hsum

private lemma eulerDeriv_one : eulerDeriv 1 = 0 := by
  ext e
  cases e <;> simp [eulerDeriv]

/-- Logarithmic-derivative series $\sum_{m = 1}^{\infty} a^m X^m$ of `geomPowerSeries a`. -/
private noncomputable def logDerivGeom (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else a ^ m

private lemma eulerDeriv_geomPowerSeries (a : ℂ) :
    eulerDeriv (geomPowerSeries a) = logDerivGeom a * geomPowerSeries a := by
  ext e
  simp only [eulerDeriv, geomPowerSeries, logDerivGeom, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m r ↦ (if m = 0 then (0 : ℂ) else a ^ m) * a ^ r)]
  cases e with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero]
    have hterm : ∀ k ∈ Finset.range (n + 1), a ^ (k + 1) * a ^ (n + 1 - (k + 1)) = a ^ (n + 1) := by
      intro k hk
      rw [← pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma eulerDeriv_prod_geomPowerSeries {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    eulerDeriv (∏ r ∈ s, geomPowerSeries (a r)) =
      (∑ r ∈ s, logDerivGeom (a r)) * ∏ r ∈ s, geomPowerSeries (a r) := by
  classical
  induction s using Finset.induction with
  | empty => simp [eulerDeriv_one]
  | insert r s hrs ih =>
    rw [Finset.prod_insert hrs, eulerDeriv_mul, eulerDeriv_geomPowerSeries, ih,
      Finset.sum_insert hrs]
    ring

/-- Logarithmic-derivative recurrence for the local Rankin–Selberg coefficients:
$e\,c_{k, k'}(z, w; e) = \sum_{m = 1}^e w^m S_k(z, m)\,S_{k'}(z, m)\,c_{k, k'}(z, w; e - m)$. -/
theorem evenSymLocalCoeff_mul_nat_eq_sum (z w : ℂ) (k k' e : ℕ) :
    (e : ℂ) * evenSymLocalCoeff z w k k' e =
      ∑ m ∈ Finset.Icc 1 e,
        w ^ m * evenSymPowerSum z k m * evenSymPowerSum z k' m *
          evenSymLocalCoeff z w k k' (e - m) := by
  have hprod : evenSymLocalSeries z w k k' =
      ∏ ij : Fin (2 * k + 1) × Fin (2 * k' + 1),
        geomPowerSeries (evenSymSatake z k ij.1 * evenSymSatake z k' ij.2 * w) := by
    rw [evenSymLocalSeries_def, Fintype.prod_prod_type]
  have hD := congr_arg (PowerSeries.coeff e)
    (eulerDeriv_prod_geomPowerSeries (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k' + 1)))
      fun ij ↦ evenSymSatake z k ij.1 * evenSymSatake z k' ij.2 * w)
  rw [← hprod] at hD
  simp only [eulerDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hD
  rw [evenSymLocalCoeff_def, hD, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m r ↦ PowerSeries.coeff m
      (∑ ij : Fin (2 * k + 1) × Fin (2 * k' + 1),
        logDerivGeom (evenSymSatake z k ij.1 * evenSymSatake z k' ij.2 * w)) *
      PowerSeries.coeff r (evenSymLocalSeries z w k k'))]
  cases e with
  | zero => simp [logDerivGeom]
  | succ n =>
    rw [Finset.sum_range_succ']
    have h0 : PowerSeries.coeff 0
        (∑ ij : Fin (2 * k + 1) × Fin (2 * k' + 1),
          logDerivGeom (evenSymSatake z k ij.1 * evenSymSatake z k' ij.2 * w)) = 0 := by
      simp [map_sum, logDerivGeom]
    rw [h0, zero_mul, add_zero]
    rw [show Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨hm1, hmn⟩; exact ⟨m - 1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩; omega]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ_injective h)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [map_sum, logDerivGeom, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
      evenSymLocalCoeff_def]
    congr 1
    simp_rw [mul_pow, ← Finset.sum_mul, Fintype.sum_prod_type, ← Finset.mul_sum,
      ← Finset.sum_mul, evenSymPowerSum_def, Nat.succ_eq_add_one, pow_succ']
    ring

/-- At $k = k' = 1$, $w = 1$, the first local coefficient is $(z + 1 + z^{-1})^2$. -/
theorem evenSymLocalCoeff_one_prime (z : ℂ) :
    evenSymLocalCoeff z 1 1 1 1 = (z + 1 + z⁻¹) ^ 2 := by
  have h := evenSymLocalCoeff_mul_nat_eq_sum z 1 1 1 1
  simp only [Nat.cast_one, one_mul, Finset.Icc_self, Finset.sum_singleton, one_pow, Nat.sub_self,
    evenSymLocalCoeff_zero, mul_one] at h
  rw [h, evenSymPowerSum_def, Fin.sum_univ_three]
  simp only [evenSymSatake_def, pow_one, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self, zpow_neg_one, zpow_zero]
  have h21 : ((2 : ℤ) - 1) = 1 := by norm_num
  rw [h21, zpow_one]
  ring

/-- For a unitary self-dual Satake parameter ($\|z\| = 1$ or $\mathrm{Im}\,z = 0$), every
even-adjoint power sum $S_k(z, m)$ is real. -/
theorem evenSymPowerSum_im_eq_zero {z : ℂ} (hu : ‖z‖ = 1 ∨ z.im = 0) (k m : ℕ) :
    (evenSymPowerSum z k m).im = 0 := by
  rw [← Complex.conj_eq_iff_im, evenSymPowerSum_def, map_sum]
  rcases hu with hnorm | him
  · have hconj : conj z = z⁻¹ := by
      have h1 : z * conj z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
      exact eq_inv_of_mul_eq_one_right h1
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    simp only [Fin.revPerm_apply, evenSymSatake_def, map_pow, map_zpow₀, hconj, inv_zpow,
      ← zpow_neg]
    congr 2
    have hrev : ((Fin.rev i : Fin (2 * k + 1)) : ℕ) = 2 * k - (i : ℕ) := by
      simp [Fin.val_rev]
    have hi : (i : ℕ) ≤ 2 * k := Nat.le_of_lt_succ i.isLt
    rw [hrev]
    omega
  · have hconj : conj z = z := Complex.conj_eq_iff_im.mpr him
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [evenSymSatake_def, hconj]

private lemma evenSymLocalCoeff_diag_real_and_nonneg {z : ℂ}
    (hu : ‖z‖ = 1 ∨ z.im = 0) (k : ℕ) :
    ∀ e : ℕ, 0 ≤ (evenSymLocalCoeff z 1 k k e).re ∧ (evenSymLocalCoeff z 1 k k e).im = 0 := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero => simp
    | succ n =>
      have hrec := evenSymLocalCoeff_mul_nat_eq_sum z 1 k k (n + 1)
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hre : ((n + 1 : ℕ) : ℝ) * (evenSymLocalCoeff z 1 k k (n + 1)).re =
          ∑ m ∈ Finset.Icc 1 (n + 1),
            ((evenSymPowerSum z k m).re) ^ 2 *
              (evenSymLocalCoeff z 1 k k (n + 1 - m)).re := by
        have h1 := congr_arg Complex.re hrec
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
          Complex.re_sum, one_pow, one_mul] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : n + 1 - m < n + 1 := by
          have := (Finset.mem_Icc.mp hm).1; omega
        have himS := evenSymPowerSum_im_eq_zero hu k m
        have himC := (ih _ hmn).2
        simp only [Complex.mul_im, himS, himC]
        ring
      have him : ((n + 1 : ℕ) : ℝ) * (evenSymLocalCoeff z 1 k k (n + 1)).im = 0 := by
        have h1 := congr_arg Complex.im hrec
        simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
          Complex.im_sum, one_pow, one_mul] at h1
        rw [h1]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmn : n + 1 - m < n + 1 := by
          have := (Finset.mem_Icc.mp hm).1; omega
        have himS := evenSymPowerSum_im_eq_zero hu k m
        have himC := (ih _ hmn).2
        simp only [himS, himC]
        ring
      constructor
      · have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (n + 1),
            ((evenSymPowerSum z k m).re) ^ 2 *
              (evenSymLocalCoeff z 1 k k (n + 1 - m)).re :=
          Finset.sum_nonneg fun m hm ↦
            mul_nonneg (sq_nonneg _) (ih _ (by have := (Finset.mem_Icc.mp hm).1; omega)).1
        nlinarith
      · exact (mul_eq_zero.mp him).resolve_left hn

/-- Diagonal local Rankin–Selberg coefficients have nonnegative real part for unitary self-dual
$z$. -/
theorem evenSymLocalCoeff_diag_nonneg {z : ℂ} (hu : ‖z‖ = 1 ∨ z.im = 0)
    (k e : ℕ) : 0 ≤ (evenSymLocalCoeff z 1 k k e).re :=
  (evenSymLocalCoeff_diag_real_and_nonneg hu k e).1

/-- Diagonal local Rankin–Selberg coefficients are real for unitary self-dual $z$. -/
theorem evenSymLocalCoeff_diag_im {z : ℂ} (hu : ‖z‖ = 1 ∨ z.im = 0)
    (k e : ℕ) : (evenSymLocalCoeff z 1 k k e).im = 0 :=
  (evenSymLocalCoeff_diag_real_and_nonneg hu k e).2

private lemma evenSymLocalCoeff_one_zero_cubic {z w : ℂ} (hz : z ≠ 0) :
    let B : ℂ := z + 1 + z⁻¹
    evenSymLocalCoeff z w 1 0 1 = B * w ∧
      evenSymLocalCoeff z w 1 0 2 = (B ^ 2 - B) * w ^ 2 ∧
      ∀ m : ℕ, evenSymLocalCoeff z w 1 0 (m + 3) =
        B * w * evenSymLocalCoeff z w 1 0 (m + 2) -
          B * w ^ 2 * evenSymLocalCoeff z w 1 0 (m + 1) +
          w ^ 3 * evenSymLocalCoeff z w 1 0 m := by
  intro B
  let P : PowerSeries ℂ :=
    1 - PowerSeries.C (B * w) * PowerSeries.X +
      PowerSeries.C (B * w ^ 2) * PowerSeries.X ^ 2 -
      PowerSeries.C (w ^ 3) * PowerSeries.X ^ 3
  have hP_eq : P =
      (1 - PowerSeries.C (z⁻¹ * w) * PowerSeries.X) *
        (1 - PowerSeries.C w * PowerSeries.X) *
        (1 - PowerSeries.C (z * w) * PowerSeries.X) := by
    have hzinv : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
    have hB1 : B * w = z⁻¹ * w + w + z * w := by dsimp only [B]; ring
    have hB2 : B * w ^ 2 = (z⁻¹ * w) * w + (z⁻¹ * w) * (z * w) + w * (z * w) := by
      dsimp only [B]; linear_combination -w ^ 2 * hzinv
    have hB3 : w ^ 3 = (z⁻¹ * w) * w * (z * w) := by linear_combination -w ^ 3 * hzinv
    dsimp only [P]
    rw [hB1, hB2, hB3]
    simp only [map_add, map_mul]
    ring
  have hF : evenSymLocalSeries z w 1 0 =
      geomPowerSeries (z⁻¹ * w) * geomPowerSeries w * geomPowerSeries (z * w) := by
    rw [evenSymLocalSeries_def, Fin.prod_univ_three]
    have hprod1 (f : Fin (2 * 0 + 1) → PowerSeries ℂ) : (∏ j : Fin (2 * 0 + 1), f j) = f 0 :=
      Fin.prod_univ_one f
    simp only [hprod1, evenSymSatake_def, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self, zpow_neg_one, zpow_zero,
      mul_one, one_mul]
    rw [show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
  have hPF : P * evenSymLocalSeries z w 1 0 = 1 := by
    rw [hP_eq, hF]
    calc ((1 - PowerSeries.C (z⁻¹ * w) * PowerSeries.X) *
            (1 - PowerSeries.C w * PowerSeries.X) *
            (1 - PowerSeries.C (z * w) * PowerSeries.X)) *
          (geomPowerSeries (z⁻¹ * w) * geomPowerSeries w * geomPowerSeries (z * w))
        = ((1 - PowerSeries.C (z⁻¹ * w) * PowerSeries.X) * geomPowerSeries (z⁻¹ * w)) *
          ((1 - PowerSeries.C w * PowerSeries.X) * geomPowerSeries w) *
          ((1 - PowerSeries.C (z * w) * PowerSeries.X) * geomPowerSeries (z * w)) := by ring
      _ = 1 * 1 * 1 := by
          rw [one_sub_C_mul_X_mul_geomPowerSeries, one_sub_C_mul_X_mul_geomPowerSeries,
            one_sub_C_mul_X_mul_geomPowerSeries]
      _ = 1 := by ring
  have hcoeff_step (n : ℕ) :
      PowerSeries.coeff n (P * evenSymLocalSeries z w 1 0) = if n = 0 then 1 else 0 := by
    rw [hPF, PowerSeries.coeff_one]
  have h1 := hcoeff_step 1
  have h2 := hcoeff_step 2
  have hexpand (n : ℕ) :
      PowerSeries.coeff n (P * evenSymLocalSeries z w 1 0) =
        evenSymLocalCoeff z w 1 0 n -
          (if 1 ≤ n then B * w * evenSymLocalCoeff z w 1 0 (n - 1) else 0) +
          (if 2 ≤ n then B * w ^ 2 * evenSymLocalCoeff z w 1 0 (n - 2) else 0) -
          (if 3 ≤ n then w ^ 3 * evenSymLocalCoeff z w 1 0 (n - 3) else 0) := by
    simp only [P, sub_mul, add_mul, one_mul, map_sub, map_add, mul_assoc,
      PowerSeries.coeff_C_mul, evenSymLocalCoeff_def]
    have hX1 : PowerSeries.coeff n (PowerSeries.X * evenSymLocalSeries z w 1 0) =
        if 1 ≤ n then PowerSeries.coeff (n - 1) (evenSymLocalSeries z w 1 0) else 0 := by
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
          zero_mul]
        simp
      | succ k => simp [PowerSeries.coeff_succ_X_mul]
    have hX2 : PowerSeries.coeff n (PowerSeries.X ^ 2 * evenSymLocalSeries z w 1 0) =
        if 2 ≤ n then PowerSeries.coeff (n - 2) (evenSymLocalSeries z w 1 0) else 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
    have hX3 : PowerSeries.coeff n (PowerSeries.X ^ 3 * evenSymLocalSeries z w 1 0) =
        if 3 ≤ n then PowerSeries.coeff (n - 3) (evenSymLocalSeries z w 1 0) else 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
    rw [hX1, hX2, hX3]
    split_ifs <;> ring
  rw [hexpand] at h1 h2
  simp only [Nat.one_ne_zero, ↓reduceIte, le_refl, Nat.sub_self, evenSymLocalCoeff_zero, mul_one,
    Nat.not_ofNat_le_one, OfNat.ofNat_ne_zero, Nat.reduceSub,
    show ¬ (3 ≤ 2) by decide, show (1 : ℕ) ≤ 2 by decide] at h1 h2
  have hc1 : evenSymLocalCoeff z w 1 0 1 = B * w := by linear_combination h1
  have hc2 : evenSymLocalCoeff z w 1 0 2 = (B ^ 2 - B) * w ^ 2 := by
    rw [hc1] at h2; linear_combination h2
  refine ⟨hc1, hc2, fun m ↦ ?_⟩
  have hm := hcoeff_step (m + 3)
  rw [hexpand] at hm
  simp only [show m + 3 ≠ 0 by omega, ↓reduceIte, show 1 ≤ m + 3 by omega,
    show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega,
    show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega] at hm
  linear_combination hm

end LocalPowerSeries

/-! ### 2. Global Even-Adjoint Rankin–Selberg Coefficients and Analytic Cards -/

section GlobalCards

/-- Global even-adjoint Rankin–Selberg Dirichlet coefficient $c_{k, k', \chi}(n)$ built from local
Satake parameters $\gamma : \mathbb{N} \to \mathbb{C}$ and a Dirichlet character $\chi \pmod q$. -/
noncomputable def evenSymRankinCoeff (γ : ℕ → ℂ) (k k' : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors,
    evenSymLocalCoeff (γ p) (χ p) k k' (n.factorization p)

/-- Definitional equation for `PaperLib.AutomorphicForm.evenSymRankinCoeff`. -/
lemma evenSymRankinCoeff_def (γ : ℕ → ℂ) (k k' : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    evenSymRankinCoeff γ k k' χ n =
      if n = 0 then 0
      else ∏ p ∈ n.primeFactors,
        evenSymLocalCoeff (γ p) (χ p) k k' (n.factorization p) := by rfl

/-- Diagonal Rankin–Selberg von Mangoldt function $\Lambda_k(n)$, equal to
$(\mathrm{Re}\,S_k(\gamma(p), m))^2 \log p$ when $n = p^m$ ($p$ prime, $m \ge 1$) and $0$
otherwise. -/
noncomputable def evenSymRankinVonMangoldt (γ : ℕ → ℂ) (k : ℕ) (n : ℕ) : ℝ :=
  if IsPrimePow n then
    ((evenSymPowerSum (γ n.minFac) k (n.factorization n.minFac)).re) ^ 2 * Real.log (n.minFac : ℝ)
  else 0

/-- Definitional equation for `PaperLib.AutomorphicForm.evenSymRankinVonMangoldt`. -/
lemma evenSymRankinVonMangoldt_def (γ : ℕ → ℂ) (k : ℕ) (n : ℕ) :
    evenSymRankinVonMangoldt γ k n =
      if IsPrimePow n then
        ((evenSymPowerSum (γ n.minFac) k (n.factorization n.minFac)).re) ^ 2 *
          Real.log (n.minFac : ℝ)
      else 0 := by rfl

/-- Even-adjoint archimedean gamma-shift multiset
$\{-\bigl((i - k) + (j - k')\bigr)\,\alpha_0(\phi) : 0 \le i \le 2k,\; 0 \le j \le 2k'\}$. -/
noncomputable def evenSymGammaR (ϕ : HeckeWhittakerForm) (k k' : ℕ) : Multiset ℂ :=
  ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k' + 1))).val).map fun ij ↦
    -((((ij.1 : ℤ) - (k : ℤ)) + ((ij.2 : ℤ) - (k' : ℤ)) : ℤ) : ℂ) * ϕ.langlandsParam 0

/-- Definitional equation for `PaperLib.AutomorphicForm.evenSymGammaR`. -/
lemma evenSymGammaR_def (ϕ : HeckeWhittakerForm) (k k' : ℕ) :
    evenSymGammaR ϕ k k' =
      ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k' + 1))).val).map fun ij ↦
        -((((ij.1 : ℤ) - (k : ℤ)) + ((ij.2 : ℤ) - (k' : ℤ)) : ℤ) : ℂ) *
          ϕ.langlandsParam 0 := by rfl

/-- Completed analytic $L$-function card $\mathcal{D}(\phi, \gamma; k, k', \chi)$ for the
Rankin–Selberg convolution $\mathrm{Ad}^{2k}(f) \times (\mathrm{Ad}^{2k'}(f) \otimes \chi)$. -/
noncomputable def evenSymRankinCard (ϕ : HeckeWhittakerForm) (γ : ℕ → ℂ) (k k' : ℕ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    TauCeti.LFunctions.AnalyticLFunctionData :=
  let coeff := evenSymRankinCoeff γ k k' χ
  let cond : ℕ+ := ⟨q ^ ((2 * k + 1) * (2 * k' + 1)), pow_pos (NeZero.pos q) _⟩
  let gR := evenSymGammaR ϕ k k'
  { coeff := coeff
    conductor := cond
    gammaR := gR
    gammaC := 0
    rootNumber := 1
    completed := TauCeti.meromorphicContinuation 1 fun s ↦
      ((cond : ℕ) : ℂ) ^ (s / 2) *
        (gR.map fun μ ↦ Complex.Gammaℝ (s + μ)).prod *
        LSeries coeff s
    polarOrder :=
      if k = k' ∧ q = 1 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0 }

/-- Definitional equation for `PaperLib.AutomorphicForm.evenSymRankinCard`. -/
lemma evenSymRankinCard_def (ϕ : HeckeWhittakerForm) (γ : ℕ → ℂ) (k k' : ℕ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    evenSymRankinCard ϕ γ k k' χ =
      let coeff := evenSymRankinCoeff γ k k' χ
      let cond : ℕ+ := ⟨q ^ ((2 * k + 1) * (2 * k' + 1)), pow_pos (NeZero.pos q) _⟩
      let gR := evenSymGammaR ϕ k k'
      { coeff := coeff
        conductor := cond
        gammaR := gR
        gammaC := 0
        rootNumber := 1
        completed := TauCeti.meromorphicContinuation 1 fun s ↦
          ((cond : ℕ) : ℂ) ^ (s / 2) *
            (gR.map fun μ ↦ Complex.Gammaℝ (s + μ)).prod *
            LSeries coeff s
        polarOrder :=
          if k = k' ∧ q = 1 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0 } := by rfl

@[simp] theorem evenSymRankinCoeff_zero (γ : ℕ → ℂ) (k k' : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : evenSymRankinCoeff γ k k' χ 0 = 0 := by
  simp [evenSymRankinCoeff]

@[simp] theorem evenSymRankinCoeff_one (γ : ℕ → ℂ) (k k' : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : evenSymRankinCoeff γ k k' χ 1 = 1 := by
  simp [evenSymRankinCoeff]

/-- Prime-power evaluation $c_{k, k', \chi}(p^e) = c_{k, k'}(\gamma(p), \chi(p); e)$. -/
theorem evenSymRankinCoeff_prime_pow (γ : ℕ → ℂ) (k k' : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    evenSymRankinCoeff γ k k' χ (p ^ e) = evenSymLocalCoeff (γ p) (χ p) k k' e := by
  cases e with
  | zero => simp
  | succ m =>
    rw [evenSymRankinCoeff_def, ite_eq_right (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero m) hp, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]

/-- Coprime multiplicativity of `evenSymRankinCoeff`. -/
theorem evenSymRankinCoeff_mul_of_coprime (γ : ℕ → ℂ) (k k' : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    evenSymRankinCoeff γ k k' χ (m * n) =
      evenSymRankinCoeff γ k k' χ m * evenSymRankinCoeff γ k k' χ n := by
  rw [evenSymRankinCoeff_def, ite_eq_right (mul_ne_zero hm hn),
    evenSymRankinCoeff_def, ite_eq_right hm, evenSymRankinCoeff_def, ite_eq_right hn,
    Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hndvd : ¬ p ∣ n := fun hdvd ↦
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨(Nat.prime_of_mem_primeFactors hp), hdvd, hn⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hndvd : ¬ p ∣ m := fun hdvd ↦
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨(Nat.prime_of_mem_primeFactors hp), hdvd, hm⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]

/-- At $(k, k', q, \chi) = (0, 0, 1, 1)$, the global coefficients coincide with
`ArithmeticFunction.zeta`. -/
theorem evenSymRankinCoeff_zero_zero_one (γ : ℕ → ℂ) (n : ℕ) :
    evenSymRankinCoeff γ 0 0 (1 : DirichletCharacter ℂ 1) n = ArithmeticFunction.zeta n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [evenSymRankinCoeff_def, ite_eq_right hn, ArithmeticFunction.zeta_apply, ite_eq_right hn,
      Nat.cast_one]
    refine Finset.prod_eq_one fun p _ ↦ ?_
    have h1 : ((1 : DirichletCharacter ℂ 1) p) = 1 := by
      have : (p : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [this, map_one]
    simp [h1]

/-- At $(k, k') = (1, 0)$, for a self-dual normalized analytic $\mathrm{SL}_3(\mathbb{Z})$
Hecke–Maass cusp form $\phi$ with prime eigenvalues $\lambda_\phi(p, 1) = \gamma(p) + 1 +
\gamma(p)^{-1}$, the global coefficients coincide with $\lambda_\phi(n, 1)\,\chi(n)$. -/
theorem evenSymRankinCoeff_one_zero_eq {ϕ : HeckeWhittakerForm} [hcusp : IsSL3MaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) {γ : ℕ → ℂ}
    (hγ : ∀ p : ℕ, p.Prime → γ p ≠ 0 ∧ ϕ.coeff p 1 = γ p + 1 + (γ p)⁻¹)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    evenSymRankinCoeff γ 1 0 χ n = if n = 0 then 0 else ϕ.coeff n 1 * χ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn]
    have hprime_pow : ∀ (p : ℕ), p.Prime → ∀ m : ℕ,
        evenSymLocalCoeff (γ p) (χ p) 1 0 m = ϕ.coeff (p ^ m) 1 * (χ p) ^ m := by
      intro p hp
      obtain ⟨hz, hc1⟩ := hγ p hp
      obtain ⟨hL1, hL2, hLrec⟩ := evenSymLocalCoeff_one_zero_cubic (w := χ p) hz
      have hcomm (a b : ℕ) : ϕ.coeff a b = ϕ.coeff b a := ϕ.coeff_comm_of_dual_eq hdual a b
      have hrec := hcusp.hasExactPrimeHeckeRecurrence
      have hϕ0 : ϕ.coeff 1 1 = 1 := hcusp.coeff_one_one
      have hϕ2 : ϕ.coeff (p ^ 2) 1 = ϕ.coeff p 1 ^ 2 - ϕ.coeff p 1 := by
        have h1 := (hasExactPrimeHeckeRecurrence_iff ϕ).mp hrec p 1 hp
        simp only [dvd_refl, ↓reduceIte, hp.not_dvd_one, add_zero, Nat.div_self hp.pos,
          mul_one] at h1
        rw [show p * p = p ^ 2 by ring, hcomm 1 p, hcomm 1 (p ^ 2), hcomm p 1] at h1
        rw [hcomm p 1]; linear_combination -h1
      have hϕstep (m : ℕ) : ϕ.coeff (p ^ (m + 3)) 1 =
          ϕ.coeff p 1 * ϕ.coeff (p ^ (m + 2)) 1 - ϕ.coeff p 1 * ϕ.coeff (p ^ (m + 1)) 1 +
            ϕ.coeff (p ^ m) 1 := by
        have hb := (hasExactPrimeHeckeRecurrence_iff ϕ).mp hrec (p ^ (m + 2)) 1 hp
        have hdiv_b : p ^ (m + 2) / p = p ^ (m + 1) := by
          rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
        simp only [dvd_pow_self p (by omega : m + 2 ≠ 0), ↓reduceIte, hp.not_dvd_one, add_zero,
          mul_one, hdiv_b] at hb
        have ha := (hasExactPrimeHeckeRecurrence_iff ϕ).mp hrec 1 (p ^ (m + 1)) hp
        have hdiv_a : p ^ (m + 1) / p = p ^ m := by
          rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
        simp only [hp.not_dvd_one, ↓reduceIte, dvd_pow_self p (by omega : m + 1 ≠ 0), add_zero,
          mul_one, hdiv_a] at ha
        rw [← pow_succ'] at hb
        rw [hcomm 1 (p ^ (m + 2)), hcomm 1 p, hcomm 1 (p ^ (m + 3)),
          hcomm p (p ^ (m + 1))] at hb
        rw [hcomm 1 p] at ha
        linear_combination -hb + ha
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        rcases m with _ | _ | _ | k
        · simp [hϕ0]
        · simp [hL1, hc1]
        · rw [hL2, hϕ2, hc1]
        · rw [hLrec k, hϕstep k, hc1, ih (k + 2) (by omega), ih (k + 1) (by omega),
            ih k (by omega)]
          ring
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => exact (hn rfl).elim
    | one => simp [hcusp.coeff_one_one]
    | prime_pow p k hp _ =>
      rw [evenSymRankinCoeff_prime_pow γ 1 0 χ hp k, hprime_pow p hp k, Nat.cast_pow, map_pow]
    | coprime a b ha hb hcop iha ihb =>
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      rw [evenSymRankinCoeff_mul_of_coprime γ 1 0 χ ha0 hb0 hcop, iha ha0, ihb hb0,
        Nat.cast_mul, map_mul]
      have hϕmul : ϕ.coeff (a * b) 1 = ϕ.coeff a 1 * ϕ.coeff b 1 := by
        simpa using hcusp.coeff_mul_of_coprime (m₁ := a) (n₁ := 1) (m₂ := b) (n₂ := 1)
          (by simpa using hcop)
      rw [hϕmul]
      ring

/-- Exact card identification: at $(k, k', q, \chi) = (1, 0, 8d, \chi_{8d})$, the general
even-adjoint Rankin–Selberg card coincides identically with `sl3QuadTwistCard ϕ d hd`. -/
theorem evenSymRankinCard_one_zero_eq_sl3QuadTwistCard {ϕ : HeckeWhittakerForm}
    [IsSL3MaassCuspForm ϕ] (hdual : ϕ.dual = ϕ) {γ : ℕ → ℂ}
    (hγ : ∀ p : ℕ, p.Prime → γ p ≠ 0 ∧ ϕ.coeff p 1 = γ p + 1 + (γ p)⁻¹)
    (d : ℕ) (hd : IsOddSquarefree d) :
    let _ : NeZero (8 * d) := hd.neZero_eight_mul
    evenSymRankinCard ϕ γ 1 0 (quadraticCharEight ℂ d hd) =
      sl3QuadTwistCard ϕ d hd := by
  let _ : NeZero (8 * d) := hd.neZero_eight_mul
  have hcoeff : evenSymRankinCoeff γ 1 0 (quadraticCharEight ℂ d hd) =
      (sl3QuadTwistCard ϕ d hd).coeff := by
    funext n
    exact evenSymRankinCoeff_one_zero_eq hdual hγ _ n
  have hgammaR : evenSymGammaR ϕ 1 0 = (sl3QuadTwistCard ϕ d hd).gammaR := by
    rw [evenSymGammaR_def, sl3QuadTwistCard_gammaR]
    have hα0 := ϕ.langlandsParam_zero_of_dual_eq hdual
    have hα1 := ϕ.langlandsParam_one_of_dual_eq hdual
    have hα2 := ϕ.langlandsParam_two_of_dual_eq hdual
    have hα2' : ϕ.langlandsParam 2 = -ϕ.langlandsParam 0 := by rw [hα0, hα2]; ring
    have huniv : (Finset.univ : Finset (Fin 3 × Fin 1)).val =
        {(0, 0), (1, 0), (2, 0)} := by decide
    simp only [huniv, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      hα1, hα2', Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_sub, sub_self, add_zero, Int.cast_neg, Int.cast_one, Int.cast_zero,
      neg_neg, one_mul, neg_zero, zero_mul]
    rw [show ((2 : ℤ) - 1) = 1 by norm_num]
    simp only [Int.cast_one, neg_mul, one_mul]
    rw [Multiset.cons_swap]
    have hswap : (ϕ.langlandsParam 0 ::ₘ {-ϕ.langlandsParam 0} : Multiset ℂ) =
        (-ϕ.langlandsParam 0 ::ₘ {ϕ.langlandsParam 0} : Multiset ℂ) := Multiset.cons_swap _ _ _
    rw [hswap, Multiset.cons_swap]
  apply TauCeti.LFunctions.AnalyticLFunctionData.ext
  · exact hcoeff
  · apply PNat.eq
    rw [sl3QuadTwistCard_conductor]
    simp [evenSymRankinCard]
  · exact hgammaR
  · rfl
  · rfl
  · rw [sl3QuadTwistCard_completed]
    change TauCeti.meromorphicContinuation 1 (fun s ↦
      ((((8 * d) ^ ((2 * 1 + 1) * (2 * 0 + 1)) : ℕ) : ℂ) ^ (s / 2)) *
        ((evenSymGammaR ϕ 1 0).map (fun μ ↦ (s + μ).Gammaℝ)).prod *
          LSeries (evenSymRankinCoeff γ 1 0
            (quadraticCharEight ℂ d hd)) s) = _
    rw [hgammaR, sl3QuadTwistCard_gammaR, hcoeff]
    rfl
  · rw [sl3QuadTwistCard_polarOrder]
    simp [evenSymRankinCard]

/-- Diagonal global Rankin–Selberg coefficients have nonnegative real part. -/
theorem evenSymRankinCoeff_diag_nonneg {γ : ℕ → ℂ}
    (hγ : ∀ p : ℕ, p.Prime → ‖γ p‖ = 1 ∨ (γ p).im = 0) (k n : ℕ) :
    0 ≤ (evenSymRankinCoeff γ k k (1 : DirichletCharacter ℂ 1) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [evenSymRankinCoeff_def, ite_eq_right hn]
    have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        0 ≤ (∏ p ∈ s, evenSymLocalCoeff (γ p) ((1 : DirichletCharacter ℂ 1) p) k k
          (n.factorization p)).re ∧
        (∏ p ∈ s, evenSymLocalCoeff (γ p) ((1 : DirichletCharacter ℂ 1) p) k k
          (n.factorization p)).im = 0 := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert p s hps ih =>
        intro hs
        have hp := hs p (Finset.mem_insert_self p s)
        have ⟨hre_s, him_s⟩ := ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
        have h1 : ((1 : DirichletCharacter ℂ 1) p) = 1 := by
          rw [Subsingleton.elim (p : ZMod 1) 1, map_one]
        have hre_p := evenSymLocalCoeff_diag_nonneg (hγ p hp) k (n.factorization p)
        have him_p := evenSymLocalCoeff_diag_im (hγ p hp) k (n.factorization p)
        rw [Finset.prod_insert hps, h1]
        simp only [Complex.mul_re, Complex.mul_im, him_p, him_s, mul_zero, zero_mul, sub_zero,
          add_zero]
        exact ⟨mul_nonneg hre_p hre_s, trivial⟩
    exact (hprod n.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp).1

/-- Diagonal global Rankin–Selberg coefficients are real. -/
theorem evenSymRankinCoeff_diag_im {γ : ℕ → ℂ}
    (hγ : ∀ p : ℕ, p.Prime → ‖γ p‖ = 1 ∨ (γ p).im = 0) (k n : ℕ) :
    (evenSymRankinCoeff γ k k (1 : DirichletCharacter ℂ 1) n).im = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [evenSymRankinCoeff_def, ite_eq_right hn]
    have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        (∏ p ∈ s, evenSymLocalCoeff (γ p) ((1 : DirichletCharacter ℂ 1) p) k k
          (n.factorization p)).im = 0 := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert p s hps ih =>
        intro hs
        have hp := hs p (Finset.mem_insert_self p s)
        have him_s := ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
        have h1 : ((1 : DirichletCharacter ℂ 1) p) = 1 := by
          rw [Subsingleton.elim (p : ZMod 1) 1, map_one]
        have him_p := evenSymLocalCoeff_diag_im (hγ p hp) k (n.factorization p)
        rw [Finset.prod_insert hps, h1]
        simp only [Complex.mul_im, him_p, him_s, mul_zero, zero_mul, add_zero]
    exact hprod n.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp

/-- Nonnegativity of `evenSymRankinVonMangoldt`. -/
theorem evenSymRankinVonMangoldt_nonneg (γ : ℕ → ℂ) (k n : ℕ) :
    0 ≤ evenSymRankinVonMangoldt γ k n := by
  rw [evenSymRankinVonMangoldt_def]
  split_ifs
  · have hpos : 1 ≤ n.minFac := Nat.minFac_pos n
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hpos))
  · exact le_rfl

/-- Prime-power evaluation of `evenSymRankinVonMangoldt`. -/
theorem evenSymRankinVonMangoldt_prime_pow (γ : ℕ → ℂ) (k : ℕ) {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) :
    evenSymRankinVonMangoldt γ k (p ^ m) =
      ((evenSymPowerSum (γ p) k m).re) ^ 2 * Real.log (p : ℝ) := by
  have hpp : IsPrimePow (p ^ m) := hp.isPrimePow.pow hm.ne'
  have hmf : (p ^ m).minFac = p := Nat.Prime.pow_minFac hp hm.ne'
  rw [evenSymRankinVonMangoldt_def, ite_eq_left hpp, hmf, hp.factorization_pow,
    Finsupp.single_eq_same]

/-- Vanishing of `evenSymRankinVonMangoldt` away from prime powers. -/
theorem evenSymRankinVonMangoldt_eq_zero_of_not_isPrimePow (γ : ℕ → ℂ) (k : ℕ) {n : ℕ}
    (hn : ¬ IsPrimePow n) : evenSymRankinVonMangoldt γ k n = 0 := by
  rw [evenSymRankinVonMangoldt_def, ite_eq_right hn]

/-- Exact Dirichlet convolution identity
$\mathrm{Re}(c_{k, k, 1}(n))\,\log n = \sum_{d \mid n} \Lambda_k(d)\,\mathrm{Re}(c_{k, k, 1}(n/d))$
for all $n \ge 1$. -/
theorem evenSymRankinCoeff_mul_log_eq_sum_divisors {γ : ℕ → ℂ}
    (hγ : ∀ p : ℕ, p.Prime → ‖γ p‖ = 1 ∨ (γ p).im = 0) (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (evenSymRankinCoeff γ k k (1 : DirichletCharacter ℂ 1) n).re * Real.log (n : ℝ) =
      ∑ d ∈ n.divisors,
        evenSymRankinVonMangoldt γ k d *
          (evenSymRankinCoeff γ k k (1 : DirichletCharacter ℂ 1) (n / d)).re := by
  let c : ℕ → ℝ := fun m ↦ (evenSymRankinCoeff γ k k (1 : DirichletCharacter ℂ 1) m).re
  have hc_mul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → a.Coprime b → c (a * b) = c a * c b := by
    intro a b ha hb hcop
    dsimp only [c]
    rw [evenSymRankinCoeff_mul_of_coprime γ k k 1 ha hb hcop, Complex.mul_re,
      evenSymRankinCoeff_diag_im hγ k a, evenSymRankinCoeff_diag_im hγ k b, mul_zero, sub_zero]
  change c n * Real.log (n : ℝ) = ∑ d ∈ n.divisors, evenSymRankinVonMangoldt γ k d * c (n / d)
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn rfl).elim
  | one =>
    simp [evenSymRankinVonMangoldt_eq_zero_of_not_isPrimePow _ _ not_isPrimePow_one]
  | prime_pow p e hp _ =>
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    have h1 : ((1 : DirichletCharacter ℂ 1) p) = 1 := by
      rw [Subsingleton.elim (p : ZMod 1) 1, map_one]
    have hrec := congr_arg Complex.re (evenSymLocalCoeff_mul_nat_eq_sum (γ p) 1 k k e)
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.re_sum, one_pow, one_mul] at hrec
    have hlog : Real.log ((p ^ e : ℕ) : ℝ) = (e : ℝ) * Real.log (p : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    rw [hlog, show c (p ^ e) * ((e : ℝ) * Real.log (p : ℝ)) =
        ((e : ℝ) * c (p ^ e)) * Real.log (p : ℝ) by ring]
    have hc_pe : c (p ^ e) = (evenSymLocalCoeff (γ p) 1 k k e).re := by
      dsimp only [c]; rw [evenSymRankinCoeff_prime_pow γ k k 1 hp e, h1]
    rw [hc_pe, hrec, Finset.sum_mul, Finset.sum_range_succ']
    simp only [Function.Embedding.coeFn_mk, pow_zero,
      evenSymRankinVonMangoldt_eq_zero_of_not_isPrimePow _ _ not_isPrimePow_one, zero_mul, add_zero]
    rw [show Finset.Icc 1 e = (Finset.range e).image (· + 1) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨hm1, hme⟩; exact ⟨m - 1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩; omega]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ_injective h)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hme : m + 1 ≤ e := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    rw [evenSymRankinVonMangoldt_prime_pow γ k hp (Nat.succ_pos m), Nat.pow_div hme hp.pos]
    have hc_sub : c (p ^ (e - (m + 1))) = (evenSymLocalCoeff (γ p) 1 k k (e - (m + 1))).re := by
      dsimp only [c]; rw [evenSymRankinCoeff_prime_pow γ k k 1 hp, h1]
    rw [hc_sub]
    have himS := evenSymPowerSum_im_eq_zero (hγ p hp) k (m + 1)
    have himC := evenSymLocalCoeff_diag_im (hγ p hp) k (e - (m + 1))
    simp only [Complex.mul_im, himS, himC]
    ring
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [hc_mul ha0 hb0 hcop, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0), mul_add,
      show c a * c b * Real.log (a : ℝ) = (c a * Real.log (a : ℝ)) * c b by ring,
      show c a * c b * Real.log (b : ℝ) = c a * (c b * Real.log (b : ℝ)) by ring,
      iha ha0, ihb hb0, Finset.sum_mul, Finset.mul_sum]
    have hdiv_eq : (a * b).divisors =
        (a.divisors ×ˢ b.divisors).image (fun x : ℕ × ℕ ↦ x.1 * x.2) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hd, _⟩
        obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hd
        exact ⟨x, y, ⟨⟨hx, ha0⟩, ⟨hy, hb0⟩⟩, rfl⟩
      · rintro ⟨x, y, ⟨⟨hx, _⟩, ⟨hy, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul hx hy, mul_ne_zero ha0 hb0⟩
    rw [hdiv_eq, Finset.sum_image]
    · have hsplit :
          ∑ x ∈ a.divisors ×ˢ b.divisors,
              evenSymRankinVonMangoldt γ k (x.1 * x.2) * c (a * b / (x.1 * x.2)) =
            (∑ d ∈ a.divisors, evenSymRankinVonMangoldt γ k d * c (a / d) * c b) +
              (∑ d ∈ b.divisors, c a * (evenSymRankinVonMangoldt γ k d * c (b / d))) := by
        rw [Finset.sum_product]
        have hinner : ∀ d₁ ∈ a.divisors,
            (∑ d₂ ∈ b.divisors,
                evenSymRankinVonMangoldt γ k (d₁ * d₂) * c (a * b / (d₁ * d₂))) =
              if d₁ = 1 then
                ∑ d₂ ∈ b.divisors, c a * (evenSymRankinVonMangoldt γ k d₂ * c (b / d₂))
              else
                evenSymRankinVonMangoldt γ k d₁ * c (a / d₁) * c b := by
          intro d₁ hd₁
          have hd₁a : d₁ ∣ a := (Nat.mem_divisors.mp hd₁).1
          have hd₁0 : d₁ ≠ 0 := ne_zero_of_dvd_ne_zero ha0 hd₁a
          by_cases h1 : d₁ = 1
          · subst h1
            simp only [↓reduceIte, one_mul]
            refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
            have hd₂b : d₂ ∣ b := (Nat.mem_divisors.mp hd₂).1
            have hbd₂0 : b / d₂ ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨ne_zero_of_dvd_ne_zero hb0 hd₂b,
              Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hd₂b⟩
            rw [Nat.mul_div_assoc a hd₂b,
              hc_mul ha0 hbd₂0 (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hd₂b))]
            ring
          · simp only [h1, ↓reduceIte]
            rw [Finset.sum_eq_single 1]
            · rw [mul_one, ← Nat.div_mul_right_comm hd₁a]
              have had₁0 : a / d₁ ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd₁0,
                Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd₁a⟩
              rw [hc_mul had₁0 hb0 (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁a))]
              ring
            · intro d₂ hd₂ h2
              have hd₂b : d₂ ∣ b := (Nat.mem_divisors.mp hd₂).1
              have hcop12 : d₁.Coprime d₂ := (hcop.coprime_dvd_left hd₁a).coprime_dvd_right hd₂b
              have hnotpp : ¬ IsPrimePow (d₁ * d₂) := by
                intro hpp
                obtain ⟨p, m, hp, _, hpeq⟩ := hpp
                have hpn : p.Prime := Nat.prime_iff.mpr hp
                have hd₁_dvd : d₁ ∣ p ^ m := hpeq ▸ dvd_mul_right d₁ d₂
                have hd₂_dvd : d₂ ∣ p ^ m := hpeq ▸ dvd_mul_left d₂ d₁
                obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hpn).mp hd₁_dvd
                obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hpn).mp hd₂_dvd
                have hi0 : i ≠ 0 := fun hi ↦ h1 (by simp [hi])
                have hj0 : j ≠ 0 := fun hj ↦ h2 (by simp [hj])
                have hp1 : p ∣ p ^ i := dvd_pow_self p hi0
                have hp2 : p ∣ p ^ j := dvd_pow_self p hj0
                exact hpn.not_dvd_one (hcop12.gcd_eq_one ▸ Nat.dvd_gcd hp1 hp2)
              rw [evenSymRankinVonMangoldt_eq_zero_of_not_isPrimePow _ _ hnotpp, zero_mul]
            · intro hnot; exact (hnot (Nat.one_mem_divisors.mpr hb0)).elim
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.filter_eq',
          ite_eq_left (Nat.one_mem_divisors.mpr ha0), Finset.sum_singleton, add_comm]
        congr 1
        symm
        rw [← Finset.sum_erase_add _ _ (Nat.one_mem_divisors.mpr ha0),
          evenSymRankinVonMangoldt_eq_zero_of_not_isPrimePow _ _ not_isPrimePow_one,
          zero_mul, zero_mul, add_zero]
        congr 1
        ext d; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      exact hsplit.symm
    · intro x hx y hy hxy
      dsimp only at hxy
      have hx1 := (Nat.mem_divisors.mp (Finset.mem_product.mp hx).1).1
      have hx2 := (Nat.mem_divisors.mp (Finset.mem_product.mp hx).2).1
      have hy1 := (Nat.mem_divisors.mp (Finset.mem_product.mp hy).1).1
      have hy2 := (Nat.mem_divisors.mp (Finset.mem_product.mp hy).2).1
      have hcop_x1_y2 : x.1.Coprime y.2 := (hcop.coprime_dvd_left hx1).coprime_dvd_right hy2
      have hcop_y1_x2 : y.1.Coprime x.2 := (hcop.coprime_dvd_left hy1).coprime_dvd_right hx2
      have h1 : x.1 = y.1 := Nat.dvd_antisymm
        (hcop_x1_y2.dvd_of_dvd_mul_right (hxy ▸ dvd_mul_right x.1 x.2))
        (hcop_y1_x2.dvd_of_dvd_mul_right (hxy.symm ▸ dvd_mul_right y.1 y.2))
      have hx10 : x.1 ≠ 0 := ne_zero_of_dvd_ne_zero ha0 hx1
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx10) (h1 ▸ hxy))

end GlobalCards

end PaperLib.AutomorphicForm

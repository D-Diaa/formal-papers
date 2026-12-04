module

public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalCompute
public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalSquares

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic and Combinatorial Bounds for Even-Index Extremal Elliptic Genera

This module establishes nonnegative formal power series closure properties and truncated
$\ell^1$-norm bounds over ordered rings $R\llbracket X \rrbracket$, finite-truncation product
factorizations for $A(-X)$ and $B(X) = \varphi(X^4)^2 A(-X)$, an explicit truncated $\ell^1$-norm
bound on $C(X) = \frac{1 - X}{1 + X} \theta_4(X)^2 \varphi(X)^2$, and the strict odd-index lower
bound $24 r < [X^r]\,P_1(X)$ for every odd $r \ge 3$ (under standard Lean axioms).

## Main declarations
- `svSeriesB`, `svSeriesC`, `svSeriesD`, `svSeriesPTrunc`: auxiliary formal power series.
- `IsNonnegSeries`: coefficientwise nonnegativity on $R\llbracket X \rrbracket$ and closure lemmas.
- `svSeriesAneg_coeff_eq_finite_prod`, `svSeriesB_coeff_eq_finite_prod`: finite product formulas.
- `truncL1`, `truncL1_mul_le`, `abs_coeff_svSeriesC_le`: truncated $\ell^1$-norm and $C(X)$ bound.
- `svSeriesP1_coeff_gt_of_odd`, `svSeriesP1_coeff_ne_of_odd`: strict odd-index bound on $P_1(X)$.

## References
- M. R. Gaberdiel, S. Gukov, C. A. Keller, G. W. Moore, H. Ooguri, *Commun. Number Theory Phys.*
  **2** (2008), 743–801.
- M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Birkhäuser, 1985.
-/

namespace PaperLib

open TauCeti
open scoped Finset PowerSeries

/-! ## Section 1: Nonnegative Series and Finite-Truncation Factorizations -/

/-- Auxiliary series $B(X) = \varphi(X^4)^2 A(-X)$. -/
@[expose] public noncomputable def svSeriesB : ℤ⟦X⟧ :=
  (svSubPow 4 svPhiSeries) ^ 2 * svSeriesAneg

public theorem svSeriesB_def : svSeriesB = (svSubPow 4 svPhiSeries) ^ 2 * svSeriesAneg := rfl

/-- Auxiliary remainder series $C(X) = \frac{1 - X}{1 + X} \theta_4(X)^2 \varphi(X)^2$. -/
@[expose] public noncomputable def svSeriesC : ℤ⟦X⟧ :=
  (1 - PowerSeries.X) * svInvOneAddX * svTheta4Series ^ 2 * svPhiSeries ^ 2

public theorem svSeriesC_def :
    svSeriesC = (1 - PowerSeries.X) * svInvOneAddX * svTheta4Series ^ 2 * svPhiSeries ^ 2 := rfl

/-- Auxiliary difference series $D(X) = \theta_2(X)^4 B(X) - C(X)$. -/
@[expose] public noncomputable def svSeriesD : ℤ⟦X⟧ :=
  svTheta2Pow4 * svSeriesB - svSeriesC

public theorem svSeriesD_def : svSeriesD = svTheta2Pow4 * svSeriesB - svSeriesC := rfl

/-- Truncated odd-exponent square product polynomial
$P_{\mathrm{trunc}, k}(X) = \prod_{r=0}^{k-1} (1 + X^{2r+3})^2$. -/
@[expose] public noncomputable def svSeriesPTrunc (k : ℕ) : ℤ⟦X⟧ :=
  ∏ r ∈ Finset.range k, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2

public theorem svSeriesPTrunc_def (k : ℕ) :
    svSeriesPTrunc k =
      ∏ r ∈ Finset.range k, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2 := rfl

/-- Predicate stating that every power-series coefficient of `f` is nonnegative. -/
@[expose] public def IsNonnegSeries {R : Type*} [Semiring R] [PartialOrder R] (f : R⟦X⟧) : Prop :=
  ∀ n : ℕ, 0 ≤ f.coeff n

public theorem isNonnegSeries_one {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    IsNonnegSeries (1 : R⟦X⟧) := fun n ↦ by
  rw [PowerSeries.coeff_one]; split_ifs
  · exact zero_le_one
  · exact le_rfl

public theorem isNonnegSeries_X_pow {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (d : ℕ) : IsNonnegSeries ((PowerSeries.X : R⟦X⟧) ^ d) := fun n ↦ by
  rw [PowerSeries.coeff_X_pow]; split_ifs
  · exact zero_le_one
  · exact le_rfl

public theorem isNonnegSeries_X {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    IsNonnegSeries (PowerSeries.X : R⟦X⟧) := by
  simpa using isNonnegSeries_X_pow (R := R) 1

public theorem isNonnegSeries_add {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f g : R⟦X⟧} (hf : IsNonnegSeries f) (hg : IsNonnegSeries g) :
    IsNonnegSeries (f + g) := fun n ↦ by
  rw [map_add]; exact add_nonneg (hf n) (hg n)

public theorem isNonnegSeries_mul {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f g : R⟦X⟧} (hf : IsNonnegSeries f) (hg : IsNonnegSeries g) :
    IsNonnegSeries (f * g) := fun n ↦ by
  rw [PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

public theorem isNonnegSeries_pow {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f : R⟦X⟧} (hf : IsNonnegSeries f) (e : ℕ) : IsNonnegSeries (f ^ e) := by
  induction e with
  | zero => simpa [pow_zero] using isNonnegSeries_one (R := R)
  | succ e ih => rw [pow_succ]; exact isNonnegSeries_mul ih hf

public theorem isNonnegSeries_prod {ι R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (s : Finset ι) (f : ι → R⟦X⟧)
    (hf : ∀ i ∈ s, IsNonnegSeries (f i)) : IsNonnegSeries (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNonnegSeries_one (R := R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isNonnegSeries_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

public theorem isNonnegSeries_one_add_X_pow {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (d : ℕ) : IsNonnegSeries (1 + (PowerSeries.X : R⟦X⟧) ^ d) :=
  isNonnegSeries_add isNonnegSeries_one (isNonnegSeries_X_pow d)

public theorem isNonnegSeries_svInvOneSubXPow {d : ℕ} :
    IsNonnegSeries (svInvOneSubXPow d) := fun n ↦ by
  rw [svInvOneSubXPow_def, coeff_svSubPow]
  split_ifs <;> simp

public theorem coeff_zero_one_add_X_pow {R : Type*} [Semiring R] {d : ℕ} (hd : 1 ≤ d) :
    (1 + (PowerSeries.X : R⟦X⟧) ^ d).coeff 0 = 1 := by
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  have : (0 : ℕ) ≠ d := by omega
  simp [this]

public theorem coeff_zero_svInvOneSubXPow {d : ℕ} :
    (svInvOneSubXPow d).coeff 0 = 1 := by
  rw [svInvOneSubXPow_def, coeff_svSubPow]
  simp [dvd_zero]

public theorem coeff_zero_prod {ι R : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R⟦X⟧) :
    (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, PowerSeries.coeff_zero_eq_constantCoeff,
      map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff, ih]

public theorem coeff_le_coeff_mul_of_one_le_coeff_zero {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {f g : R⟦X⟧} (hf : IsNonnegSeries f) (hg : IsNonnegSeries g)
    (hg0 : 1 ≤ g.coeff 0) (n : ℕ) : f.coeff n ≤ (f * g).coeff n := by
  rw [PowerSeries.coeff_mul]
  have hmem : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (add_zero n)
  have hle : f.coeff n * g.coeff 0 ≤
      ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * g.coeff p.2 :=
    Finset.single_le_sum (fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)) hmem
  have hmul : f.coeff n ≤ f.coeff n * g.coeff 0 := by
    calc f.coeff n = f.coeff n * 1 := (mul_one _).symm
      _ ≤ f.coeff n * g.coeff 0 := mul_le_mul_of_nonneg_left hg0 (hf n)
  exact le_trans hmul hle

public theorem coeff_svInvOneSubXPow_mul (d : ℕ) (hd : 1 ≤ d) (f : ℤ⟦X⟧) (n : ℕ) :
    (svInvOneSubXPow d * f).coeff (n + d) =
      (svInvOneSubXPow d * f).coeff n + f.coeff (n + d) := by
  have h1 : ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ d) * (svInvOneSubXPow d * f)).coeff (n + d) =
      f.coeff (n + d) := by
    rw [← mul_assoc, one_sub_X_pow_mul_svInvOneSubXPow hd, one_mul]
  rw [sub_mul, one_mul, map_sub, mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ d),
    PowerSeries.coeff_mul_X_pow'] at h1
  have hle : d ≤ n + d := Nat.le_add_left d n
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel] at h1
  omega

public theorem coeff_svInvOneSubXPow_mul_lt (d : ℕ) (hd : 1 ≤ d) (f : ℤ⟦X⟧) {n : ℕ}
    (hn : n < d) : (svInvOneSubXPow d * f).coeff n = f.coeff n := by
  have h1 : ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ d) * (svInvOneSubXPow d * f)).coeff n =
      f.coeff n := by
    rw [← mul_assoc, one_sub_X_pow_mul_svInvOneSubXPow hd, one_mul]
  rw [sub_mul, one_mul, map_sub, mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ d),
    PowerSeries.coeff_mul_X_pow'] at h1
  have hnot : ¬ d ≤ n := by omega
  simp only [hnot, ↓reduceIte, sub_zero] at h1
  exact h1

/-- Exact coefficient formula for $(1 + X)^{-2}$. -/
public theorem coeff_svInvOneAddX_sq (m : ℕ) :
    (svInvOneAddX ^ 2).coeff m = (-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hcongr : ∀ x ∈ Finset.range (m + 1),
      svInvOneAddX.coeff x * svInvOneAddX.coeff (m - x) = (-1 : ℤ) ^ m := fun x hx ↦ by
    rw [Finset.mem_range] at hx
    rw [coeff_svInvOneAddX, coeff_svInvOneAddX, ← pow_add, show x + (m - x) = m by omega]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Verify `(svInvOneSubXPow d * f)` through degree `N` via a single linear forward check
`lsMulOneSubXPow N d b = a`. -/
public theorem hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq {f : ℤ⟦X⟧} {N d : ℕ} (hd : 1 ≤ d)
    {a b : List ℤ} (hf : HasCoeffsUpTo f N a) (heq : lsMulOneSubXPow N d b = a) :
    HasCoeffsUpTo (svInvOneSubXPow d * f) N b := by
  set Q : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ b.getD k 0
  have hQ : HasCoeffsUpTo Q N b := fun k _ ↦ PowerSeries.coeff_mk k _
  have hmul : HasCoeffsUpTo ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ d) * Q) N a :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsMulOneSubXPow hQ) heq
  have hEq : ∀ k ≤ N, ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ d) * Q).coeff k = f.coeff k := fun k hk ↦ by
    rw [hmul k hk, ← hf k hk]
  intro k hk
  have hc := coeff_mul_eq_of_coeff_eq (f₁ := svInvOneSubXPow d) (f₂ := svInvOneSubXPow d)
    (g₁ := (1 - (PowerSeries.X : ℤ⟦X⟧) ^ d) * Q) (g₂ := f) (n := k)
    (fun _ _ ↦ rfl) (fun j hj ↦ hEq j (le_trans hj hk))
  rw [← mul_assoc, mul_comm (svInvOneSubXPow d), one_sub_X_pow_mul_svInvOneSubXPow hd, one_mul]
    at hc
  rw [← hc, PowerSeries.coeff_mk]

/-- Verify `((svInvOneSubXPow d) ^ 2 * f)` through degree `N` via two forward multiplications. -/
public theorem hasCoeffsUpTo_svInvOneSubXPow_sq_mul_of_eq {f : ℤ⟦X⟧} {N d : ℕ} (hd : 1 ≤ d)
    {a b : List ℤ} (hf : HasCoeffsUpTo f N a)
    (heq : lsMulOneSubXPow N d (lsMulOneSubXPow N d b) = a) :
    HasCoeffsUpTo ((svInvOneSubXPow d) ^ 2 * f) N b := by
  rw [sq, mul_assoc]
  exact hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq hd
    (hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq hd hf heq) rfl

/-- Truncating a coefficient list to length `N + 1` preserves `HasCoeffsUpTo f N`. -/
public theorem hasCoeffsUpTo_take {f : ℤ⟦X⟧} {N : ℕ} {l : List ℤ}
    (hf : HasCoeffsUpTo f N l) : HasCoeffsUpTo f N (l.take (N + 1)) := fun k hk ↦ by
  rw [hf k hk]
  simp [List.getD_eq_getElem?_getD, show k < N + 1 by omega]

/-- Finite-truncation product formula for $A(-X)$ through degree $N$. -/
public theorem svSeriesAneg_coeff_eq_finite_prod (N : ℕ) {k : ℕ} (hk : k ≤ N) :
    svSeriesAneg.coeff k =
      (svInvOneSubXPow 2 *
        (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) *
        (∏ r ∈ Finset.range N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)).coeff k := by
  set L : ℤ⟦X⟧ := (1 - PowerSeries.X ^ 2) *
    ∏ j ∈ Finset.Ico 1 (N + 1), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1))) ^ 2
  set R : ℤ⟦X⟧ :=
    ∏ r ∈ Finset.range N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2
  set Linv : ℤ⟦X⟧ := svInvOneSubXPow 2 *
    ∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2
  have hLinv : Linv * L = 1 := by
    dsimp only [Linv, L]
    have hprod : (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) *
        (∏ j ∈ Finset.Ico 1 (N + 1),
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1))) ^ 2) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [← mul_pow, mul_comm, one_sub_X_pow_mul_svInvOneSubXPow (by omega), one_pow]
    calc svInvOneSubXPow 2 *
            (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) *
          ((1 - PowerSeries.X ^ 2) *
            ∏ j ∈ Finset.Ico 1 (N + 1), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1))) ^ 2)
        = ((1 - PowerSeries.X ^ 2) * svInvOneSubXPow 2) *
          ((∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) *
            (∏ j ∈ Finset.Ico 1 (N + 1),
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1))) ^ 2)) := by ring
      _ = 1 * 1 := by rw [one_sub_X_pow_mul_svInvOneSubXPow (by omega), hprod]
      _ = 1 := one_mul 1
  have hLR : ∀ m ≤ N, (L * svSeriesAneg).coeff m = R.coeff m := fun m hm ↦ by
    have hbase : (svSubPow 2 svPhiSeries) ^ 2 * svSeriesAneg = svNegX (svFermionSpec 2) := by
      have hA : (svSubPow 2 svPhiSeries) ^ 2 * svSeriesA = svFermionSpec 2 := by
        rw [svSeriesA_def, svSeriesAN_def, ← mul_assoc, ← mul_pow,
          svSubPow_svPhiSeries_mul_svPartSeries (by omega : 1 ≤ 2), one_pow, one_mul]
      have h := congrArg svNegX hA
      rw [svNegX_mul, svNegX_pow, svNegX_svSubPow_even ⟨1, rfl⟩] at h
      exact h
    have hPeven : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * L =
        (∏ j ∈ Finset.range (N + 1),
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1)))) ^ 2 := by
      have hprod : (∏ j ∈ Finset.range (N + 1),
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1)))) =
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) *
            ∏ j ∈ Finset.Ico 1 (N + 1), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1))) := by
        rw [Finset.prod_range_succ', mul_comm]
        congr 1
        refine Finset.prod_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega),
            by rw [Finset.mem_Ico] at hj; omega⟩)
          (fun _ _ ↦ rfl)
      dsimp only [L]
      rw [hprod, mul_pow, Finset.prod_pow]; ring
    have hF_neg : svNegX (svFermionSpecTrunc 2 N) = (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * R := by
      rw [svFermionSpecTrunc_eq_prod (by omega : 2 ≤ 2) N, svNegX_mul, svNegX_sub, svNegX_one,
        svNegX_X_pow, show (-1 : ℤ) ^ 2 = 1 by norm_num, map_one, one_mul, svNegX_prod]
      congr 1
      dsimp only [R]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have he : 2 * (r + 2) - 1 = 2 * r + 3 := by omega
      have he1 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
      rw [he, he1, ← sq, svNegX_pow, svNegX_sub, svNegX_one, svNegX_X_pow,
        show (-1 : ℤ) ^ (2 * r + 3) = -1 from Odd.neg_one_pow ⟨r + 1, by omega⟩]
      simp [sub_neg_eq_add]
    have hmul : ∀ t ≤ m, ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * (L * svSeriesAneg)).coeff t =
        ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * R).coeff t := fun t ht ↦ by
      rw [← mul_assoc, hPeven]
      have h1 : ∀ u ≤ t, (∏ j ∈ Finset.range (N + 1),
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1)))).coeff u =
          (svSubPow 2 svPhiSeries).coeff u := fun u hu ↦ by
        have hsub : (∏ j ∈ Finset.range (N + 1),
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1)))) =
            svSubPow 2 (∏ j ∈ Finset.range (N + 1),
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))) := by
          rw [svSubPow_prod (by omega : 1 ≤ 2)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [svSubPow_sub, svSubPow_one 2 (by omega), svSubPow_X_pow (by omega)]
        rw [hsub, coeff_svSubPow, coeff_svSubPow]
        split_ifs with h2
        · exact (coeff_svPhiSeries_eq_prod (by omega)).symm
        · rfl
      have hL1 : ((∏ j ∈ Finset.range (N + 1),
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1)))) ^ 2 * svSeriesAneg).coeff t =
          ((svSubPow 2 svPhiSeries) ^ 2 * svSeriesAneg).coeff t := by
        refine coeff_mul_eq_of_coeff_eq (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
        rw [sq, sq]
        exact coeff_mul_eq_of_coeff_eq (fun x hx ↦ h1 x (by omega)) (fun y hy ↦ h1 y (by omega))
      rw [hL1, hbase, ← hF_neg, coeff_svNegX, coeff_svNegX,
        coeff_svFermionSpec_eq_trunc (k := N) (by omega)]
    have hc :
        (svInvOneSubXPow 2 *
          ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * (L * svSeriesAneg))).coeff m =
        (svInvOneSubXPow 2 * ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * R)).coeff m :=
      coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl) hmul
    have hinv2 : svInvOneSubXPow 2 * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) = 1 := by
      rw [mul_comm, one_sub_X_pow_mul_svInvOneSubXPow (by omega)]
    rw [← mul_assoc, hinv2, one_mul, ← mul_assoc, hinv2, one_mul] at hc
    exact hc
  have hc := coeff_mul_eq_of_coeff_eq (f₁ := Linv) (f₂ := Linv)
    (g₁ := L * svSeriesAneg) (g₂ := R) (n := k) (fun _ _ ↦ rfl) (fun m hm ↦ hLR m (by omega))
  rw [← mul_assoc, hLinv, one_mul] at hc
  exact hc

/-- Finite-truncation product formula for $B(X) = \varphi(X^4)^2 A(-X)$ through degree $N$:
every factor has nonnegative integer coefficients and constant term $1$. -/
public theorem svSeriesB_coeff_eq_finite_prod (N : ℕ) {k : ℕ} (hk : k ≤ N) :
    svSeriesB.coeff k =
      (svInvOneSubXPow 2 *
        (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (4 * j + 2)) ^ 2) *
        (∏ r ∈ Finset.range (2 * N),
          (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)).coeff k := by
  set P4 : ℤ⟦X⟧ := ∏ m ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (4 * (m + 1)))
  set Atrunc : ℤ⟦X⟧ := svInvOneSubXPow 2 *
    (∏ j ∈ Finset.Ico 1 (2 * N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) *
    (∏ r ∈ Finset.range (2 * N), (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)
  have hP4 : ∀ u ≤ k, (svSubPow 4 svPhiSeries).coeff u = P4.coeff u := fun u hu ↦ by
    have hsub : P4 = svSubPow 4 (∏ m ∈ Finset.range N,
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1))) := by
      rw [svSubPow_prod (by omega : 1 ≤ 4)]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [svSubPow_sub, svSubPow_one 4 (by omega), svSubPow_X_pow (by omega)]
    rw [hsub, coeff_svSubPow, coeff_svSubPow]
    split_ifs with h4
    · exact coeff_svPhiSeries_eq_prod (by omega)
    · rfl
  have hB : svSeriesB.coeff k = (P4 ^ 2 * Atrunc).coeff k := by
    rw [svSeriesB_def]
    refine coeff_mul_eq_of_coeff_eq (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · rw [sq, sq]
      exact coeff_mul_eq_of_coeff_eq (fun x hx ↦ hP4 x (by omega)) (fun y hy ↦ hP4 y (by omega))
    · exact svSeriesAneg_coeff_eq_finite_prod (2 * N) (by omega)
  rw [hB]
  have hsplit : (∏ j ∈ Finset.Ico 1 (2 * N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) =
      (∏ m ∈ Finset.range N, (svInvOneSubXPow (4 * (m + 1))) ^ 2) *
      (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (4 * j + 2)) ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (2 * N + 1)) (fun j ↦ j % 2 = 1)]
    congr 1
    · symm
      refine Finset.prod_bij (fun m _ ↦ 2 * m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro _ _ _ _ h; omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_Ico] at hj
        exact ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _
        congr 2; omega
    · symm
      refine Finset.prod_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro _ _ _ _ h; omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_Ico] at hj
        exact ⟨j / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        congr 2; omega
  have hcancel : P4 ^ 2 * (∏ m ∈ Finset.range N, (svInvOneSubXPow (4 * (m + 1))) ^ 2) = 1 := by
    dsimp only [P4]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun m _ ↦ ?_
    rw [← mul_pow, one_sub_X_pow_mul_svInvOneSubXPow (by omega), one_pow]
  have halg : P4 ^ 2 * Atrunc =
      svInvOneSubXPow 2 *
        (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (4 * j + 2)) ^ 2) *
        (∏ r ∈ Finset.range (2 * N), (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) := by
    dsimp only [Atrunc]
    rw [hsplit]
    calc P4 ^ 2 * (svInvOneSubXPow 2 *
            ((∏ m ∈ Finset.range N, (svInvOneSubXPow (4 * (m + 1))) ^ 2) *
              (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (4 * j + 2)) ^ 2)) *
            (∏ r ∈ Finset.range (2 * N), (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2))
        = (P4 ^ 2 * (∏ m ∈ Finset.range N, (svInvOneSubXPow (4 * (m + 1))) ^ 2)) *
          (svInvOneSubXPow 2 *
            (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (4 * j + 2)) ^ 2) *
            (∏ r ∈ Finset.range (2 * N), (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)) := by
          ring
      _ = svInvOneSubXPow 2 *
            (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (4 * j + 2)) ^ 2) *
            (∏ r ∈ Finset.range (2 * N), (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) := by
          rw [hcancel, one_mul]
  rw [halg]

private theorem isNonnegSeries_svSeriesB : IsNonnegSeries svSeriesB := fun k ↦ by
  rw [svSeriesB_coeff_eq_finite_prod k le_rfl]
  refine isNonnegSeries_mul
    (isNonnegSeries_mul isNonnegSeries_svInvOneSubXPow ?_) ?_ k
  · exact isNonnegSeries_prod _ _ fun j _ ↦
      isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2
  · exact isNonnegSeries_prod _ _ fun r _ ↦
      isNonnegSeries_pow (isNonnegSeries_one_add_X_pow _) 2

private theorem svSeriesB_ge_subprod {J R : Finset ℕ} (hJ : ∀ j ∈ J, 1 ≤ j) (k : ℕ) :
    (svInvOneSubXPow 2 *
      (∏ j ∈ J, (svInvOneSubXPow (4 * j + 2)) ^ 2) *
      (∏ r ∈ R, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)).coeff k ≤ svSeriesB.coeff k := by
  set M := max k (max (J.sup id + 1) (R.sup id + 1))
  have hJM : J ⊆ Finset.Ico 1 (M + 1) := fun j hj ↦ by
    rw [Finset.mem_Ico]
    have hle : j ≤ J.sup id := Finset.le_sup (f := id) hj
    exact ⟨hJ j hj, by omega⟩
  have hRM : R ⊆ Finset.range (2 * M) := fun r hr ↦ by
    rw [Finset.mem_range]
    have hle : r ≤ R.sup id := Finset.le_sup (f := id) hr
    omega
  rw [svSeriesB_coeff_eq_finite_prod M (le_max_left _ _)]
  have hsplitJ : (∏ j ∈ Finset.Ico 1 (M + 1), (svInvOneSubXPow (4 * j + 2)) ^ 2) =
      (∏ j ∈ J, (svInvOneSubXPow (4 * j + 2)) ^ 2) *
      (∏ j ∈ Finset.Ico 1 (M + 1) \ J, (svInvOneSubXPow (4 * j + 2)) ^ 2) :=
    (Finset.prod_sdiff hJM).symm.trans (mul_comm _ _)
  have hsplitR : (∏ r ∈ Finset.range (2 * M), (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) =
      (∏ r ∈ R, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) *
      (∏ r ∈ Finset.range (2 * M) \ R, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) :=
    (Finset.prod_sdiff hRM).symm.trans (mul_comm _ _)
  rw [hsplitJ, hsplitR]
  set F : ℤ⟦X⟧ := svInvOneSubXPow 2 *
    (∏ j ∈ J, (svInvOneSubXPow (4 * j + 2)) ^ 2) *
    (∏ r ∈ R, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)
  set G : ℤ⟦X⟧ :=
    (∏ j ∈ Finset.Ico 1 (M + 1) \ J, (svInvOneSubXPow (4 * j + 2)) ^ 2) *
    (∏ r ∈ Finset.range (2 * M) \ R, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)
  have hFG : svInvOneSubXPow 2 *
      ((∏ j ∈ J, (svInvOneSubXPow (4 * j + 2)) ^ 2) *
        (∏ j ∈ Finset.Ico 1 (M + 1) \ J, (svInvOneSubXPow (4 * j + 2)) ^ 2)) *
      ((∏ r ∈ R, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) *
        (∏ r ∈ Finset.range (2 * M) \ R, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)) =
      F * G := by dsimp only [F, G]; ring
  rw [hFG]
  have hFnn : IsNonnegSeries F :=
    isNonnegSeries_mul
      (isNonnegSeries_mul isNonnegSeries_svInvOneSubXPow
        (isNonnegSeries_prod _ _ fun j _ ↦
          isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2))
      (isNonnegSeries_prod _ _ fun r _ ↦ isNonnegSeries_pow (isNonnegSeries_one_add_X_pow _) 2)
  have hGnn : IsNonnegSeries G :=
    isNonnegSeries_mul
      (isNonnegSeries_prod _ _ fun j _ ↦
        isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2)
      (isNonnegSeries_prod _ _ fun r _ ↦ isNonnegSeries_pow (isNonnegSeries_one_add_X_pow _) 2)
  have hG0 : G.coeff 0 = 1 := by
    dsimp only [G]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_prod]
    have h1 : ∀ j ∈ Finset.Ico 1 (M + 1) \ J,
        ((svInvOneSubXPow (4 * j + 2)) ^ 2).coeff 0 = 1 := fun j _ ↦ by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_svInvOneSubXPow, one_pow]
    have h2 : ∀ r ∈ Finset.range (2 * M) \ R,
        ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2).coeff 0 = 1 := fun r _ ↦ by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_one_add_X_pow (by omega), one_pow]
    rw [Finset.prod_eq_one h1, Finset.prod_eq_one h2, one_mul]
  exact coeff_le_coeff_mul_of_one_le_coeff_zero hFnn hGnn (by omega) k

/-! ## Section 2: Truncated $\ell^1$-Norm Upper Bound for `svSeriesC` -/

/-- Truncated $\ell^1$-norm $\sum_{k=0}^{N} |[X^k]\,f|$ of a formal power series
$f \in R\llbracket X \rrbracket$. -/
@[expose] public noncomputable def truncL1 {R : Type*} [Ring R] [LinearOrder R]
    (f : R⟦X⟧) (N : ℕ) : R :=
  ∑ k ∈ Finset.range (N + 1), |f.coeff k|

public theorem truncL1_def {R : Type*} [Ring R] [LinearOrder R]
    (f : R⟦X⟧) (N : ℕ) :
    truncL1 f N = ∑ k ∈ Finset.range (N + 1), |f.coeff k| := rfl

/-- The truncated $\ell^1$-norm of a formal power series is nonnegative. -/
public theorem truncL1_nonneg {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (f : R⟦X⟧) (N : ℕ) : 0 ≤ truncL1 f N :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem sum_range_sub {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), f (n - k) = ∑ k ∈ Finset.range (n + 1), f k := by
  refine Finset.sum_nbij (fun k ↦ n - k)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
    (fun a ha b hb h ↦ by
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at h; omega)
    (fun k hk ↦ ⟨n - k, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (by simp only [Finset.mem_coe, Finset.mem_range] at hk; omega)),
      by simp only [Finset.mem_coe, Finset.mem_range] at hk; dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

private theorem pairwiseDisjoint_antidiagonal (N : ℕ) :
    (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun p hpa hpb ↦ hab ?_
  rw [Finset.mem_antidiagonal] at hpa hpb; omega

/-- Submultiplicativity of the truncated $\ell^1$-norm on $R\llbracket X \rrbracket$. -/
public theorem truncL1_mul_le {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (f g : R⟦X⟧) (N : ℕ) :
    truncL1 (f * g) N ≤ truncL1 f N * truncL1 g N := by
  dsimp only [truncL1]
  have hstep1 : ∑ k ∈ Finset.range (N + 1), |(f * g).coeff k| ≤
      ∑ k ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal k, |f.coeff p.1| * |g.coeff p.2| := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul]
    calc |∑ p ∈ Finset.antidiagonal k, f.coeff p.1 * g.coeff p.2|
        ≤ ∑ p ∈ Finset.antidiagonal k, |f.coeff p.1 * g.coeff p.2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ Finset.antidiagonal k, |f.coeff p.1| * |g.coeff p.2| :=
          Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
  have hstep2 : (∑ k ∈ Finset.range (N + 1),
        ∑ p ∈ Finset.antidiagonal k, |f.coeff p.1| * |g.coeff p.2|) ≤
      (∑ i ∈ Finset.range (N + 1), |f.coeff i|) * (∑ j ∈ Finset.range (N + 1), |g.coeff j|) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_biUnion (pairwiseDisjoint_antidiagonal N)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨k, hk, hp⟩ := hp
    rw [Finset.mem_range] at hk
    rw [Finset.mem_antidiagonal] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  exact le_trans hstep1 hstep2

/-- Truncated $\ell^1$-norm bound for the theta series $\theta_4(X)$ through degree $N$. -/
public theorem truncL1_svTheta4Series_le (N : ℕ) :
    truncL1 svTheta4Series N ≤ 2 * (Nat.sqrt N : ℤ) + 1 := by
  dsimp only [truncL1]
  set S : Finset ℕ := (Finset.range (Nat.sqrt N + 1)).image (fun j ↦ j * j)
  have hsub : S ⊆ Finset.range (N + 1) := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    rw [Finset.mem_range] at hj ⊢
    have hle : j ≤ Nat.sqrt N := by omega
    have hsq : j * j ≤ N := le_trans (Nat.mul_le_mul hle hle) (Nat.sqrt_le N)
    omega
  have heq : ∑ k ∈ Finset.range (N + 1), |svTheta4Series.coeff k| =
      ∑ k ∈ S, |svTheta4Series.coeff k| := by
    symm
    refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
    by_cases hsq : Nat.sqrt k * Nat.sqrt k = k
    · exfalso; apply hnot
      rw [Finset.mem_image]
      refine ⟨Nat.sqrt k, Finset.mem_range.mpr ?_, hsq⟩
      rw [Finset.mem_range] at hk
      have : Nat.sqrt k ≤ Nat.sqrt N := Nat.sqrt_le_sqrt (by omega)
      omega
    · simp [coeff_svTheta4Series, hsq]
  rw [heq, Finset.sum_image (f := fun k ↦ |svTheta4Series.coeff k|) (g := fun j ↦ j * j)]
  · rw [Finset.sum_range_succ']
    have h0 : |svTheta4Series.coeff (0 * 0)| = 1 := by
      simp [coeff_svTheta4Series]
    have hpos : ∀ j ∈ Finset.range (Nat.sqrt N),
        |svTheta4Series.coeff ((j + 1) * (j + 1))| = 2 := fun j _ ↦ by
      rw [coeff_svTheta4Series, Nat.sqrt_eq (j + 1)]
      have hne : (j + 1) * (j + 1) ≠ 0 := by positivity
      simp [hne, abs_mul]
    rw [h0, Finset.sum_congr rfl hpos, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  · intro a _ b _ hab
    dsimp only at hab
    have h1 := Nat.sqrt_eq a
    have h2 := Nat.sqrt_eq b
    rw [← h1, ← h2, hab]

/-- Truncated $\ell^1$-norm bound for the Euler product series $\varphi(X)$ through degree $N$. -/
public theorem truncL1_svPhiSeries_le (N : ℕ) :
    truncL1 svPhiSeries N ≤ 2 * (Nat.sqrt N : ℤ) + 1 := by
  dsimp only [truncL1]
  set s := Nat.sqrt N
  set I : Finset ℤ := Finset.Icc (-(s : ℤ)) (s : ℤ)
  set S : Finset ℕ := (I.image pentagonal).filter (· < N + 1)
  have hsub : S ⊆ Finset.range (N + 1) := fun k hk ↦
    Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  have heq : ∑ k ∈ Finset.range (N + 1), |svPhiSeries.coeff k| =
      ∑ k ∈ S, |svPhiSeries.coeff k| := by
    symm
    refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
    by_cases hmem : k ∈ Set.range pentagonal
    · exfalso; apply hnot
      obtain ⟨j, rfl⟩ := hmem
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨j, Finset.mem_Icc.mpr ?_, rfl⟩, hk⟩
      have h2p := two_mul_natCast_pentagonal j
      have hsq : j.natAbs * j.natAbs ≤ pentagonal j := by
        have hZ : ((j.natAbs * j.natAbs : ℕ) : ℤ) ≤ (pentagonal j : ℤ) := by
          rcases le_or_gt 0 j with hj | hj
          · have hja : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg hj
            rw [Nat.cast_mul, hja]
            rcases eq_or_lt_of_le hj with rfl | hpos
            · nlinarith
            · nlinarith
          · have hja : (j.natAbs : ℤ) = -j := by omega
            rw [Nat.cast_mul, hja]; nlinarith
        exact_mod_cast hZ
      have hle : j.natAbs ≤ s := Nat.le_sqrt.mpr (by omega)
      have h1 : -(s : ℤ) ≤ j := by omega
      have h2 : j ≤ (s : ℤ) := by omega
      exact ⟨h1, h2⟩
    · have hzero : svPhiSeries.coeff k = 0 :=
        PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hmem
      rw [hzero, abs_zero]
  rw [heq]
  have hle1 : ∀ k ∈ S, |svPhiSeries.coeff k| ≤ 1 := fun k _ ↦ by
    by_cases hmem : k ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := hmem
      have hcoeff : svPhiSeries.coeff (pentagonal j) = Int.negOnePow j :=
        PowerSeries.coeff_pentagonalSeries_pentagonal ℤ j
      rw [hcoeff, Int.abs_negOnePow]
    · have hzero : svPhiSeries.coeff k = 0 :=
        PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hmem
      rw [hzero, abs_zero]; norm_num
  have hcard : S.card ≤ I.card := le_trans (Finset.card_filter_le _ _) Finset.card_image_le
  have hIcard : (I.card : ℤ) = 2 * (s : ℤ) + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    have : 0 ≤ (s : ℤ) + 1 - -(s : ℤ) := by omega
    rw [Int.toNat_of_nonneg this]; ring
  calc ∑ k ∈ S, |svPhiSeries.coeff k|
      ≤ ∑ _k ∈ S, (1 : ℤ) := Finset.sum_le_sum hle1
    _ = (S.card : ℤ) := by simp
    _ ≤ (I.card : ℤ) := by exact_mod_cast hcard
    _ = 2 * (s : ℤ) + 1 := hIcard

private theorem abs_coeff_one_sub_X_mul_svInvOneAddX (k : ℕ) :
    |((1 - PowerSeries.X) * svInvOneAddX).coeff k| ≤ 2 := by
  rw [sub_mul, one_mul, map_sub, mul_comm PowerSeries.X svInvOneAddX,
    show (PowerSeries.X : ℤ⟦X⟧) = PowerSeries.X ^ 1 by simp, PowerSeries.coeff_mul_X_pow']
  split_ifs with h
  · rw [coeff_svInvOneAddX, coeff_svInvOneAddX]
    have h1 : |(-1 : ℤ) ^ k| = 1 := by simp
    have h2 : |(-1 : ℤ) ^ (k - 1)| = 1 := by simp
    linarith [abs_sub ((-1 : ℤ) ^ k) ((-1 : ℤ) ^ (k - 1))]
  · rw [coeff_svInvOneAddX, sub_zero]
    simp

/-- Analytic upper bound $|[X^r]\,C(X)| \le 2 (2 \lfloor \sqrt{r} \rfloor + 1)^4$. -/
public theorem abs_coeff_svSeriesC_le (r : ℕ) :
    |svSeriesC.coeff r| ≤ 2 * (2 * (Nat.sqrt r : ℤ) + 1) ^ 4 := by
  rw [svSeriesC_def, mul_assoc ((1 - PowerSeries.X) * svInvOneAddX)]
  set A : ℤ⟦X⟧ := (1 - PowerSeries.X) * svInvOneAddX
  set G : ℤ⟦X⟧ := svTheta4Series ^ 2 * svPhiSeries ^ 2
  have hA : ∀ k, |A.coeff k| ≤ 2 := abs_coeff_one_sub_X_mul_svInvOneAddX
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : |∑ k ∈ Finset.range (r + 1), A.coeff k * G.coeff (r - k)| ≤ 2 * truncL1 G r := by
    calc |∑ k ∈ Finset.range (r + 1), A.coeff k * G.coeff (r - k)|
        ≤ ∑ k ∈ Finset.range (r + 1), |A.coeff k * G.coeff (r - k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (r + 1), 2 * |G.coeff (r - k)| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hA k) (abs_nonneg _)
      _ = 2 * ∑ k ∈ Finset.range (r + 1), |G.coeff (r - k)| := (Finset.mul_sum _ _ _).symm
      _ = 2 * truncL1 G r := by
          congr 1; dsimp only [truncL1]
          exact sum_range_sub r (fun k ↦ |G.coeff k|)
  have hL1 : truncL1 G r ≤ (2 * (Nat.sqrt r : ℤ) + 1) ^ 4 := by
    dsimp only [G]
    have ht1 : truncL1 svTheta4Series r ≤ 2 * (Nat.sqrt r : ℤ) + 1 :=
      truncL1_svTheta4Series_le r
    have hp1 : truncL1 svPhiSeries r ≤ 2 * (Nat.sqrt r : ℤ) + 1 :=
      truncL1_svPhiSeries_le r
    have hnn : (0 : ℤ) ≤ 2 * (Nat.sqrt r : ℤ) + 1 := by positivity
    have ht2 : truncL1 (svTheta4Series ^ 2) r ≤ (2 * (Nat.sqrt r : ℤ) + 1) ^ 2 := by
      rw [sq, sq]
      exact le_trans (truncL1_mul_le _ _ r)
        (mul_le_mul ht1 ht1 (truncL1_nonneg _ _) hnn)
    have hp2 : truncL1 (svPhiSeries ^ 2) r ≤ (2 * (Nat.sqrt r : ℤ) + 1) ^ 2 := by
      rw [sq, sq]
      exact le_trans (truncL1_mul_le _ _ r)
        (mul_le_mul hp1 hp1 (truncL1_nonneg _ _) hnn)
    calc truncL1 (svTheta4Series ^ 2 * svPhiSeries ^ 2) r
        ≤ truncL1 (svTheta4Series ^ 2) r * truncL1 (svPhiSeries ^ 2) r :=
          truncL1_mul_le _ _ r
      _ ≤ (2 * (Nat.sqrt r : ℤ) + 1) ^ 2 * (2 * (Nat.sqrt r : ℤ) + 1) ^ 2 :=
          mul_le_mul ht2 hp2 (truncL1_nonneg _ _) (by positivity)
      _ = (2 * (Nat.sqrt r : ℤ) + 1) ^ 4 := by ring
  linarith

/-! ## Section 3: Strict Lower Bound on Odd-Index Coefficients of `svSeriesP1` -/

/-- Exact relation $P_1(X) = P(X^4)^2 D(X)$. -/
public theorem svSeriesP1_eq_part4_sq_mul_svSeriesD :
    svSeriesP1 = (svSubPow 4 svPartSeries) ^ 2 * svSeriesD := by
  have hT4 : (svSubPow 4 svPhiSeries) ^ 2 * svSeriesT4A = svSeriesC := by
    have h := congrArg (svInvOneAddX * ·) one_add_X_mul_svSubPow_four_sq_mul_svSeriesT4A
    calc (svSubPow 4 svPhiSeries) ^ 2 * svSeriesT4A
        = (svInvOneAddX * (1 + PowerSeries.X)) *
            ((svSubPow 4 svPhiSeries) ^ 2 * svSeriesT4A) := by
          rw [svInvOneAddX_mul_one_add_X, one_mul]
      _ = svInvOneAddX *
            ((1 + PowerSeries.X) * (svSubPow 4 svPhiSeries) ^ 2 * svSeriesT4A) := by
          ring
      _ = svInvOneAddX * ((1 - PowerSeries.X) * svTheta4Series ^ 2 * svPhiSeries ^ 2) := h
      _ = svSeriesC := by rw [svSeriesC_def]; ring
  have hPhiP1 : (svSubPow 4 svPhiSeries) ^ 2 * svSeriesP1 = svSeriesD := by
    rw [svSeriesP1_eq_sub, mul_sub, svSeriesT2A_def, svSeriesD_def, ← hT4, svSeriesB_def]
    ring
  calc svSeriesP1
      = ((svSubPow 4 svPartSeries * svSubPow 4 svPhiSeries) ^ 2) * svSeriesP1 := by
        rw [svSubPow_svPartSeries_mul_svPhiSeries (by omega : 1 ≤ 4), one_pow, one_mul]
    _ = (svSubPow 4 svPartSeries) ^ 2 * ((svSubPow 4 svPhiSeries) ^ 2 * svSeriesP1) := by ring
    _ = (svSubPow 4 svPartSeries) ^ 2 * svSeriesD := by rw [hPhiP1]

private theorem isNonnegSeries_svTheta2Pow4 : IsNonnegSeries svTheta2Pow4 := fun n ↦ by
  rw [coeff_svTheta2Pow4]
  split_ifs
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · rfl

private theorem coeff_svTheta2Pow4_small :
    svTheta2Pow4.coeff 1 = 16 ∧ svTheta2Pow4.coeff 3 = 64 ∧
      svTheta2Pow4.coeff 5 = 96 ∧ svTheta2Pow4.coeff 7 = 128 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [coeff_svTheta2Pow4] <;> decide

private theorem sum_range_coeff_mul_ge {f g : ℤ⟦X⟧}
    (hf : IsNonnegSeries f) (hg : IsNonnegSeries g) {p q t : ℕ} (hpq : p + q ≤ t) :
    (∑ i ∈ Finset.range (p + 1), f.coeff i) * (∑ j ∈ Finset.range (q + 1), g.coeff j) ≤
      ∑ u ∈ Finset.range (t + 1), (f * g).coeff u := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hfg : ∑ u ∈ Finset.range (t + 1), (f * g).coeff u =
      ∑ p ∈ (Finset.range (t + 1)).biUnion Finset.antidiagonal, f.coeff p.1 * g.coeff p.2 := by
    rw [Finset.sum_biUnion (pairwiseDisjoint_antidiagonal t)]
    refine Finset.sum_congr rfl fun u _ ↦ PowerSeries.coeff_mul u f g
  rw [hfg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ mul_nonneg (hf x.1) (hg x.2))
  intro x hx
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
  rw [Finset.mem_biUnion]
  exact ⟨x.1 + x.2, Finset.mem_range.mpr (by omega), Finset.mem_antidiagonal.mpr rfl⟩

private theorem sum_range_coeff_svInvOneSubXPow_ge {d : ℕ} (hd : 1 ≤ d) (K : ℕ) :
    (K + 1 : ℤ) ≤ ∑ i ∈ Finset.range (d * K + 1), (svInvOneSubXPow d).coeff i := by
  set S : Finset ℕ := (Finset.range (K + 1)).image (fun a ↦ d * a)
  have hsub : S ⊆ Finset.range (d * K + 1) := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    rw [Finset.mem_range] at ha ⊢
    have : d * a ≤ d * K := Nat.mul_le_mul_left d (by omega)
    omega
  have hsum : ∑ i ∈ S, (svInvOneSubXPow d).coeff i = (K + 1 : ℤ) := by
    rw [Finset.sum_image (g := fun a ↦ d * a)]
    · have hc : ∀ a ∈ Finset.range (K + 1), (svInvOneSubXPow d).coeff (d * a) = 1 :=
        fun a _ ↦ by rw [svInvOneSubXPow_def, coeff_svSubPow]; simp [dvd_mul_right]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range]; simp
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hab
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
    isNonnegSeries_svInvOneSubXPow i

private noncomputable def svSeriesD4 : ℤ⟦X⟧ :=
  svInvOneSubXPow 2 * (svInvOneSubXPow 6) ^ 2 * (svInvOneSubXPow 10) ^ 2

private theorem coeff_svSeriesD4_even_ge (t : ℕ) :
    (((t / 16 : ℕ) + 1 : ℕ) : ℤ) ^ 4 ≤ svSeriesD4.coeff (2 * t) := by
  set F3 : ℤ⟦X⟧ := (svInvOneSubXPow 3) ^ 2
  set F5 : ℤ⟦X⟧ := (svInvOneSubXPow 5) ^ 2
  have hsub : svSeriesD4 = svSubPow 2 (svInvOneSubX * (F3 * F5)) := by
    dsimp only [svSeriesD4, F3, F5]
    rw [svSubPow_mul (by omega : 1 ≤ 2), svSubPow_mul (by omega : 1 ≤ 2),
      svSubPow_pow (by omega : 1 ≤ 2), svSubPow_pow (by omega : 1 ≤ 2),
      svInvOneSubXPow_def, svInvOneSubXPow_def, svInvOneSubXPow_def,
      svInvOneSubXPow_def, svInvOneSubXPow_def]
    have hsub2 : ∀ d : ℕ, svSubPow 2 (svSubPow d svInvOneSubX) = svSubPow (2 * d) svInvOneSubX := by
      intro d; ext n; rw [coeff_svSubPow, coeff_svSubPow, coeff_svSubPow]
      split_ifs with h2 hd h2d h2d' h2d'' <;> try rfl
      · exfalso; apply h2d; obtain ⟨a, rfl⟩ := h2; obtain ⟨b, hb⟩ := hd
        rw [Nat.mul_div_cancel_left a (by omega : 0 < 2)] at hb; exact ⟨b, by rw [hb]; ring⟩
      · exfalso; apply hd; obtain ⟨b, rfl⟩ := h2d'
        exact ⟨b, by rw [show 2 * d * b = 2 * (d * b) by ring,
          Nat.mul_div_cancel_left _ (by omega : 0 < 2)]⟩
      · exfalso; apply h2; exact dvd_trans (dvd_mul_right 2 d) h2d''
    rw [hsub2 3, hsub2 5]; ring
  rw [hsub, coeff_svSubPow]
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left t (by omega : 0 < 2)]
  have hsum : (svInvOneSubX * (F3 * F5)).coeff t =
      ∑ u ∈ Finset.range (t + 1), (F3 * F5).coeff u := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_svInvOneSubX, one_mul]
    exact sum_range_sub t (fun u ↦ (F3 * F5).coeff u)
  rw [hsum]
  set K := t / 16
  have h3nn : IsNonnegSeries (svInvOneSubXPow 3) := isNonnegSeries_svInvOneSubXPow
  have h5nn : IsNonnegSeries (svInvOneSubXPow 5) := isNonnegSeries_svInvOneSubXPow
  have hF3nn : IsNonnegSeries F3 := isNonnegSeries_pow h3nn 2
  have hF5nn : IsNonnegSeries F5 := isNonnegSeries_pow h5nn 2
  have h3 := sum_range_coeff_svInvOneSubXPow_ge (d := 3) (by omega) K
  have h5 := sum_range_coeff_svInvOneSubXPow_ge (d := 5) (by omega) K
  have hF3 : ((K + 1 : ℕ) : ℤ) ^ 2 ≤ ∑ i ∈ Finset.range (6 * K + 1), F3.coeff i := by
    have hmul := sum_range_coeff_mul_ge h3nn h3nn (p := 3 * K) (q := 3 * K) (t := 6 * K)
      (by omega)
    have hK0 : (0 : ℤ) ≤ (K : ℤ) + 1 := by positivity
    dsimp only [F3]
    rw [sq, Nat.cast_add, Nat.cast_one, sq]
    exact le_trans (mul_le_mul h3 h3 hK0 (le_trans hK0 h3)) hmul
  have hF5 : ((K + 1 : ℕ) : ℤ) ^ 2 ≤ ∑ i ∈ Finset.range (10 * K + 1), F5.coeff i := by
    have hmul := sum_range_coeff_mul_ge h5nn h5nn (p := 5 * K) (q := 5 * K) (t := 10 * K)
      (by omega)
    have hK0 : (0 : ℤ) ≤ (K : ℤ) + 1 := by positivity
    dsimp only [F5]
    rw [sq, Nat.cast_add, Nat.cast_one, sq]
    exact le_trans (mul_le_mul h5 h5 hK0 (le_trans hK0 h5)) hmul
  have h16 : 6 * K + 10 * K ≤ t := by omega
  have htot := sum_range_coeff_mul_ge hF3nn hF5nn h16
  have hsq0 : (0 : ℤ) ≤ ((K + 1 : ℕ) : ℤ) ^ 2 := by positivity
  calc (((K + 1 : ℕ) : ℤ)) ^ 4
      = (((K + 1 : ℕ) : ℤ)) ^ 2 * (((K + 1 : ℕ) : ℤ)) ^ 2 := by ring
    _ ≤ (∑ i ∈ Finset.range (6 * K + 1), F3.coeff i) *
          (∑ j ∈ Finset.range (10 * K + 1), F5.coeff j) :=
        mul_le_mul hF3 hF5 hsq0 (le_trans hsq0 hF3)
    _ ≤ ∑ u ∈ Finset.range (t + 1), (F3 * F5).coeff u := htot

private theorem coeff_svSeriesD4_even_mono {a b : ℕ} (hab : a ≤ b) :
    svSeriesD4.coeff (2 * a) ≤ svSeriesD4.coeff (2 * b) := by
  induction hab with
  | refl => exact le_rfl
  | @step b h ih =>
    have hstep : svSeriesD4.coeff (2 * b) ≤ svSeriesD4.coeff (2 * (b + 1)) := by
      have hrew : svSeriesD4 =
          svInvOneSubXPow 2 * ((svInvOneSubXPow 6) ^ 2 * (svInvOneSubXPow 10) ^ 2) := by
        dsimp only [svSeriesD4]; ring
      rw [hrew, show 2 * (b + 1) = 2 * b + 2 by omega, coeff_svInvOneSubXPow_mul 2 (by omega)]
      have hnn : 0 ≤ ((svInvOneSubXPow 6) ^ 2 * (svInvOneSubXPow 10) ^ 2).coeff (2 * b + 2) :=
        isNonnegSeries_mul (isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2)
          (isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2) _
      omega
    exact le_trans ih hstep

private def litP5_1 : List ℤ :=
  [1, 0, 0, 2, 0, 2, 1, 0, 4, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0]

private def litP5_2 : List ℤ :=
  [1, 0, 0, 2, 0, 2, 1, 2, 4, 2, 5, 2, 8, 4, 5, 10, 5, 12, 5, 12, 9, 10, 12, 6, 18, 6, 12, 10, 9,
   12, 5, 12, 5, 10, 5, 4, 8, 2, 5, 2, 4, 2, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def litP5 : List ℤ :=
  [1, 0, 0, 2, 0, 2, 1, 2, 4, 2, 5, 4, 8, 4, 9, 10, 9, 14, 9, 20, 13, 20, 17, 22, 26, 18, 32, 22,
   34, 24, 33, 32, 30, 36, 25, 44, 25, 36, 30, 32, 33, 24, 34, 22, 32, 18, 26, 22, 17, 20, 13,
   20, 9, 14, 9, 10, 9, 4, 8, 4, 5, 2, 4, 2, 1, 2, 0, 2, 0, 0, 1]

private theorem hasCoeffsUpTo_litP5 : HasCoeffsUpTo (svSeriesPTrunc 5) 70 litP5 := by
  have h1 : HasCoeffsUpTo
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 5) * ((1 + PowerSeries.X ^ 5) *
        ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) * 1)))) 70 litP5_1 :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
        (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
          (hasCoeffsUpTo_lsOne 70))))) (by decide)
  have h2 : HasCoeffsUpTo
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 9) * ((1 + PowerSeries.X ^ 9) *
        ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
          ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
            ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) * 1)))))))) 70 litP5_2 :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
        (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow h1)))) (by decide)
  have h3 : HasCoeffsUpTo
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 11) * ((1 + PowerSeries.X ^ 11) *
        ((1 + PowerSeries.X ^ 9) * ((1 + PowerSeries.X ^ 9) *
          ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
            ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
              ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) * 1)))))))))) 70 litP5 :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow h2)) (by decide)
  have hP5 : svSeriesPTrunc 5 =
      (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 11) * ((1 + PowerSeries.X ^ 11) *
        ((1 + PowerSeries.X ^ 9) * ((1 + PowerSeries.X ^ 9) *
          ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
            ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
              ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) * 1))))))))) := by
    rw [svSeriesPTrunc_def 5, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
    ring
  rwa [hP5]

private theorem sum_even_svSeriesP5 :
    ∑ j ∈ Finset.range 36, (svSeriesPTrunc 5).coeff (2 * j) = 512 := by
  have h1 : ∑ j ∈ Finset.range 36, (svSeriesPTrunc 5).coeff (2 * j) =
      ∑ j ∈ Finset.range 36, litP5.getD (2 * j) 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact hasCoeffsUpTo_litP5 (2 * j) (by omega)
  rw [h1]
  decide

private theorem coeff_svSeriesB_even_ge_analytic {m : ℕ} (hm : 35 ≤ m) :
    512 * ((((m - 35) / 16 : ℕ) + 1 : ℕ) : ℤ) ^ 4 ≤ svSeriesB.coeff (2 * m) := by
  have hsub : (svSeriesD4 * svSeriesPTrunc 5).coeff (2 * m) ≤ svSeriesB.coeff (2 * m) := by
    have hJ : ∀ j ∈ ({1, 2} : Finset ℕ), 1 ≤ j := by decide
    have hle := svSeriesB_ge_subprod (J := {1, 2}) (R := Finset.range 5) hJ (2 * m)
    have hD4 : svInvOneSubXPow 2 *
        (∏ j ∈ ({1, 2} : Finset ℕ), (svInvOneSubXPow (4 * j + 2)) ^ 2) *
        (∏ r ∈ Finset.range 5, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) =
        svSeriesD4 * svSeriesPTrunc 5 := by
      rw [Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), ← svSeriesPTrunc_def 5]
      dsimp only [svSeriesD4]; ring
    rwa [hD4] at hle
  have hD4nn : IsNonnegSeries svSeriesD4 :=
    isNonnegSeries_mul
      (isNonnegSeries_mul isNonnegSeries_svInvOneSubXPow
        (isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2))
      (isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2)
  have hP5nn : IsNonnegSeries (svSeriesPTrunc 5) :=
    isNonnegSeries_prod _ _ fun r _ ↦ isNonnegSeries_pow (isNonnegSeries_one_add_X_pow _) 2
  have hconv : (∑ j ∈ Finset.range 36, (svSeriesPTrunc 5).coeff (2 * j)) *
      svSeriesD4.coeff (2 * (m - 35)) ≤ (svSeriesD4 * svSeriesPTrunc 5).coeff (2 * m) := by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    set S : Finset (ℕ × ℕ) := (Finset.range 36).image (fun j ↦ (2 * (m - j), 2 * j))
    have hSsub : S ⊆ Finset.antidiagonal (2 * m) := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      rw [Finset.mem_range] at hj
      rw [Finset.mem_antidiagonal]; omega
    have hsumS : ∑ j ∈ Finset.range 36,
        (svSeriesPTrunc 5).coeff (2 * j) * svSeriesD4.coeff (2 * (m - 35)) ≤
        ∑ p ∈ S, svSeriesD4.coeff p.1 * (svSeriesPTrunc 5).coeff p.2 := by
      rw [Finset.sum_image (g := fun j ↦ (2 * (m - j), 2 * j))]
      · refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [mul_comm (svSeriesD4.coeff _)]
        exact mul_le_mul_of_nonneg_left
          (coeff_svSeriesD4_even_mono (by omega)) (hP5nn (2 * j))
      · intro a _ b _ hab
        have h2 : 2 * a = 2 * b := congrArg Prod.snd hab
        omega
    exact le_trans hsumS (Finset.sum_le_sum_of_subset_of_nonneg hSsub
      fun p _ _ ↦ mul_nonneg (hD4nn p.1) (hP5nn p.2))
  rw [sum_even_svSeriesP5] at hconv
  calc 512 * ((((m - 35) / 16 : ℕ) + 1 : ℕ) : ℤ) ^ 4
      ≤ 512 * svSeriesD4.coeff (2 * (m - 35)) :=
        mul_le_mul_of_nonneg_left (coeff_svSeriesD4_even_ge (m - 35)) (by norm_num)
    _ ≤ (svSeriesD4 * svSeriesPTrunc 5).coeff (2 * m) := hconv
    _ ≤ svSeriesB.coeff (2 * m) := hsub

private theorem coeff_svTheta2Pow4_mul_B_ge_four {r : ℕ} (hr : 7 ≤ r) :
    16 * svSeriesB.coeff (r - 1) + 64 * svSeriesB.coeff (r - 3) +
      96 * svSeriesB.coeff (r - 5) + 128 * svSeriesB.coeff (r - 7) ≤
      (svTheta2Pow4 * svSeriesB).coeff r := by
  rw [PowerSeries.coeff_mul]
  set S : Finset (ℕ × ℕ) := {(1, r - 1), (3, r - 3), (5, r - 5), (7, r - 7)}
  have hSsub : S ⊆ Finset.antidiagonal r := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rw [Finset.mem_antidiagonal] <;> omega
  have hsum : ∑ p ∈ S, svTheta2Pow4.coeff p.1 * svSeriesB.coeff p.2 =
      16 * svSeriesB.coeff (r - 1) + 64 * svSeriesB.coeff (r - 3) +
        96 * svSeriesB.coeff (r - 5) + 128 * svSeriesB.coeff (r - 7) := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    obtain ⟨h1, h3, h5, h7⟩ := coeff_svTheta2Pow4_small
    rw [h1, h3, h5, h7]; ring
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSsub fun p _ _ ↦
    mul_nonneg (isNonnegSeries_svTheta2Pow4 p.1) (isNonnegSeries_svSeriesB p.2)

private theorem svSeriesD_coeff_gt_of_odd_ge_109 {r : ℕ} (hr : Odd r) (hr109 : 109 ≤ r) :
    24 * (r : ℤ) < svSeriesD.coeff r := by
  obtain ⟨m0, rfl⟩ := hr
  set r := 2 * m0 + 1
  have hm0 : 54 ≤ m0 := by omega
  set q : ℕ := (m0 - 3 - 35) / 16 + 1
  have hBj : ∀ j ≤ 3, 512 * (q : ℤ) ^ 4 ≤ svSeriesB.coeff (2 * (m0 - j)) := fun j hj ↦ by
    have h := coeff_svSeriesB_even_ge_analytic (m := m0 - j) (by omega)
    have hdiv : (m0 - 3 - 35) / 16 ≤ (m0 - j - 35) / 16 := Nat.div_le_div_right (by omega)
    have hle : (q : ℤ) ≤ ((((m0 - j) - 35) / 16 + 1 : ℕ) : ℤ) := by
      dsimp only [q]; exact_mod_cast Nat.add_le_add_right hdiv 1
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 4)
      (by norm_num)) h
  have hB0 : 512 * (q : ℤ) ^ 4 ≤ svSeriesB.coeff (r - 1) := by
    rw [show r - 1 = 2 * (m0 - 0) by omega]; exact hBj 0 (by omega)
  have hB1 : 512 * (q : ℤ) ^ 4 ≤ svSeriesB.coeff (r - 3) := by
    rw [show r - 3 = 2 * (m0 - 1) by omega]; exact hBj 1 (by omega)
  have hB2 : 512 * (q : ℤ) ^ 4 ≤ svSeriesB.coeff (r - 5) := by
    rw [show r - 5 = 2 * (m0 - 2) by omega]; exact hBj 2 (by omega)
  have hB3 : 512 * (q : ℤ) ^ 4 ≤ svSeriesB.coeff (r - 7) := by
    rw [show r - 7 = 2 * (m0 - 3) by omega]; exact hBj 3 (by omega)
  have hLB : 155648 * (q : ℤ) ^ 4 ≤ (svTheta2Pow4 * svSeriesB).coeff r := by
    have h4 := coeff_svTheta2Pow4_mul_B_ge_four (r := r) (by omega); linarith
  have hC : svSeriesC.coeff r ≤ 2 * (2 * (Nat.sqrt r : ℤ) + 1) ^ 4 :=
    le_trans (le_abs_self _) (abs_coeff_svSeriesC_le r)
  set s : ℕ := Nat.sqrt r
  have hs2 : (s : ℤ) ^ 2 ≤ (r : ℤ) := by
    have : s * s ≤ r := Nat.sqrt_le r
    have hZ : ((s * s : ℕ) : ℤ) ≤ (r : ℤ) := by exact_mod_cast this
    simpa [sq] using hZ
  have hmain : 2 * (2 * (s : ℤ) + 1) ^ 4 + 24 * (r : ℤ) < 155648 * (q : ℤ) ^ 4 := by
    by_cases hr256 : r ≤ 255
    · have hs15 : s ≤ 15 := by have : s < 16 := Nat.sqrt_lt'.mpr (by omega); omega
      have hq2 : 2 ≤ q := by dsimp only [q]; omega
      have hq4 : (16 : ℤ) ≤ (q : ℤ) ^ 4 := by
        have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
        calc (16 : ℤ) = 2 ^ 4 := by norm_num
          _ ≤ (q : ℤ) ^ 4 := pow_le_pow_left₀ (by norm_num) hqZ 4
      have hs4 : (2 * (s : ℤ) + 1) ^ 4 ≤ 31 ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by omega : 2 * (s : ℤ) + 1 ≤ 31) 4
      nlinarith
    · have hge256 : 256 ≤ r := by omega
      have hs16 : 16 ≤ s := Nat.le_sqrt.mpr (by omega)
      have h3s : 2 * (s : ℤ) + 1 ≤ 3 * (s : ℤ) := by omega
      have hs4 : (2 * (s : ℤ) + 1) ^ 4 ≤ 81 * (r : ℤ) ^ 2 := by
        have h1 : (2 * (s : ℤ) + 1) ^ 4 ≤ (3 * (s : ℤ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h3s 4
        have h2 : (s : ℤ) ^ 4 ≤ (r : ℤ) ^ 2 := by
          rw [show (s : ℤ) ^ 4 = ((s : ℤ) ^ 2) ^ 2 by ring]
          exact pow_le_pow_left₀ (by positivity) hs2 2
        calc (2 * (s : ℤ) + 1) ^ 4 ≤ (3 * (s : ℤ)) ^ 4 := h1
          _ = 81 * (s : ℤ) ^ 4 := by ring
          _ ≤ 81 * (r : ℤ) ^ 2 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hrhs : 2 * (2 * (s : ℤ) + 1) ^ 4 + 24 * (r : ℤ) ≤ 186 * (r : ℤ) ^ 2 := by nlinarith
      have h48q : (r : ℤ) ≤ 48 * (q : ℤ) := by
        have hnat : r ≤ 48 * q := by dsimp only [q]; omega
        exact_mod_cast hnat
      have hq4 : (r : ℤ) ^ 4 ≤ 48 ^ 4 * (q : ℤ) ^ 4 := by
        calc (r : ℤ) ^ 4 ≤ (48 * (q : ℤ)) ^ 4 := pow_le_pow_left₀ (by positivity) h48q 4
          _ = 48 ^ 4 * (q : ℤ) ^ 4 := by ring
      have hr4 : 256 ^ 2 * (r : ℤ) ^ 2 ≤ (r : ℤ) ^ 4 := by
        have hgeZ : (256 : ℤ) ^ 2 ≤ (r : ℤ) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hge256) 2
        calc 256 ^ 2 * (r : ℤ) ^ 2 ≤ (r : ℤ) ^ 2 * (r : ℤ) ^ 2 :=
              mul_le_mul_of_nonneg_right hgeZ (by positivity)
          _ = (r : ℤ) ^ 4 := by ring
      have hr2pos : (0 : ℤ) < (r : ℤ) ^ 2 := by positivity
      nlinarith
  rw [svSeriesD_def, map_sub]; linarith

private def litBt1 : List ℤ :=
  [1, 0, 0, 2, 0, 2, 1, 0, 4, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def litBt2 : List ℤ :=
  [1, 0, 0, 2, 0, 2, 1, 2, 4, 2, 5, 2, 8, 4, 5, 10, 5, 12, 5, 12, 9, 10, 12, 6, 18, 6, 12, 10, 9,
   12, 5, 12, 5, 10, 5, 4, 8, 2, 5, 2, 4, 2, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def litBt3 : List ℤ :=
  [1, 0, 0, 2, 0, 2, 1, 2, 4, 2, 5, 4, 8, 6, 9, 10, 13, 14, 13, 22, 17, 28, 21, 32, 34, 34, 41,
   40, 54, 44, 61, 52, 71, 64, 69, 80, 74, 92, 74, 100, 86, 102, 91, 102, 105, 98, 111, 92, 122,
   92, 111, 98, 105, 102, 91, 102, 86, 100, 74, 92, 74, 80, 69, 64, 71, 52, 61, 44, 54, 40, 41,
   34, 34, 32, 21, 28, 17, 22, 13, 14, 13, 10, 9, 6, 8, 4, 5, 2, 4, 2, 1, 2, 0, 2, 0, 0, 1, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def litBt4 : List ℤ :=
  [1, 0, 0, 2, 0, 2, 1, 2, 4, 2, 5, 4, 8, 6, 9, 12, 13, 14, 17, 22, 21, 30, 25, 40, 38, 44, 49,
   56, 66, 62, 82, 78, 99, 92, 113, 116, 131, 136, 142, 170, 159, 188, 179, 216, 202, 230, 228,
   248, 263, 252, 288, 274, 310, 282, 325, 308, 331, 322, 332, 346, 331, 354, 324, 372, 324, 354,
   331, 346, 332, 322, 331, 308, 325, 282, 310, 274, 288, 252, 263, 248, 228, 230, 202, 216, 179,
   188, 159, 170, 142, 136, 131, 116, 113, 92, 99, 78, 82, 62, 66, 56, 49, 44, 38, 40, 25, 30,
   21, 22, 17]

private def litBt5 : List ℤ :=
  [1, 0, 1, 2, 1, 4, 2, 6, 6, 8, 11, 12, 19, 18, 28, 30, 41, 44, 58, 66, 79, 96, 104, 136, 142,
   180, 191, 236, 257, 298, 339, 376, 438, 468, 551, 584, 682, 720, 824, 890, 983, 1078, 1162,
   1294, 1364, 1524, 1592, 1772, 1855, 2024, 2143, 2298, 2453, 2580, 2778, 2888, 3109, 3210,
   3441, 3556, 3772, 3910, 4096, 4282, 4420, 4636, 4751, 4982, 5083, 5304, 5414, 5612, 5739,
   5894, 6049, 6168, 6337, 6420, 6600, 6668, 6828, 6898, 7030, 7114, 7209, 7302, 7368, 7472,
   7510, 7608, 7641, 7724, 7754, 7816, 7853, 7894, 7935, 7956, 8001, 8012, 8050, 8056, 8088,
   8096, 8113, 8126, 8134, 8148, 8151]

private def litBt6 : List ℤ :=
  [1, 0, 1, 2, 1, 4, 4, 6, 8, 12, 13, 20, 26, 30, 43, 52, 66, 80, 106, 120, 157, 188, 223, 276,
   328, 390, 462, 560, 637, 770, 889, 1036, 1205, 1400, 1602, 1848, 2132, 2402, 2772, 3130, 3550,
   4004, 4537, 5062, 5703, 6384, 7090, 7932, 8797, 9746, 10777, 11936, 13083, 14440, 15835,
   17318, 18960, 20698, 22517, 24504, 26645, 28800, 31239, 33742, 36371, 39204, 42206, 45264,
   48601, 52090, 55639, 59516, 63506, 67622, 72012, 76606, 81244, 86248, 91406, 96648, 102251,
   108020, 113879, 120094, 126515, 132976, 139858, 146906, 154024, 161548, 169265, 177028,
   185219, 193608, 202022, 210896, 219950, 229036, 238581, 248322, 258070, 268300, 278723,
   289140, 300056, 311162, 322252, 333852, 345647]

private def litBt7 : List ℤ :=
  [1, 0, 1, 2, 1, 4, 4, 6, 8, 12, 15, 20, 28, 34, 45, 60, 74, 92, 122, 144, 186, 228, 278, 342,
   417, 506, 606, 738, 873, 1046, 1246, 1472, 1733, 2050, 2391, 2800, 3270, 3786, 4396, 5078,
   5856, 6720, 7725, 8820, 10068, 11478, 13024, 14766, 16716, 18856, 21243, 23904, 26800, 30030,
   33580, 37474, 41738, 46444, 51553, 57138, 63275, 69888, 77114, 84982, 93463, 102674, 112658,
   123386, 134991, 147510, 160946, 175388, 190934, 207556, 225358, 244480, 264822, 286576,
   309835, 334530, 360868, 388908, 418633, 450224, 483768, 519262, 556844, 596672, 638703,
   683098, 730055, 779456, 831551, 886500, 944200, 1004940, 1068816, 1135804, 1206152, 1279988,
   1357312, 1438304, 1523192, 1611916, 1704688, 1801780, 1903040, 2008788, 2119248]

private def litBtiny : List ℤ :=
  [1, 0, 1, 2, 1, 4, 4, 6, 8, 12, 15, 20, 28, 34, 47, 60, 76, 96, 124, 152, 194, 240, 294, 366,
   447, 546, 662, 806, 966, 1166, 1397, 1662, 1980, 2350, 2775, 3274, 3850, 4506, 5275, 6150,
   7152, 8298, 9610, 11092, 12786, 14706, 16860, 19314, 22072, 25164, 28649, 32550, 36903, 41784,
   47222, 53264, 59992, 67462, 75728, 84888, 95015, 106166, 118483, 132036, 146911, 163268,
   181189, 200804, 222283, 245740, 271320, 299220, 329604, 362626, 398528, 437498, 479716,
   525484, 575008, 628516, 686343, 748732, 815977, 888440, 966416, 1050240, 1140324, 1237036,
   1340744, 1451928, 1571004, 1698388, 1834656, 1980264, 2135697, 2301600, 2478487, 2666944,
   2867664, 3081248, 3308356, 3549750, 3806152, 4078274, 4366980, 4673072, 4997344, 5340800,
   5704299]

private noncomputable def svSeriesBtiny : ℤ⟦X⟧ :=
  svInvOneSubXPow 2 *
    (∏ j ∈ ({1, 2, 3} : Finset ℕ), (svInvOneSubXPow (4 * j + 2)) ^ 2) *
    (∏ r ∈ Finset.range 7, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)

private theorem hasCoeffsUpTo_litBtiny : HasCoeffsUpTo svSeriesBtiny 108 litBtiny := by
  have h1 : HasCoeffsUpTo
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 5) * ((1 + PowerSeries.X ^ 5) *
        ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) * 1)))) 108 litBt1 :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
        (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
          (hasCoeffsUpTo_lsOne 108))))) (by decide)
  have h2 : HasCoeffsUpTo
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 9) * ((1 + PowerSeries.X ^ 9) *
        ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
          ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
            ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) * 1)))))))) 108 litBt2 :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
        (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow h1)))) (by decide)
  have h3 : HasCoeffsUpTo
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 13) * ((1 + PowerSeries.X ^ 13) *
        ((1 + PowerSeries.X ^ 11) * ((1 + PowerSeries.X ^ 11) *
          ((1 + PowerSeries.X ^ 9) * ((1 + PowerSeries.X ^ 9) *
            ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
              ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
                ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) * 1)))))))))))) 108 litBt3 :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
        (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow h2)))) (by decide)
  have h4 : HasCoeffsUpTo
      (∏ r ∈ Finset.range 7, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) 108 litBt4 := by
    have hP7 : (∏ r ∈ Finset.range 7, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) =
        (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 15) * ((1 + PowerSeries.X ^ 15) *
          ((1 + PowerSeries.X ^ 13) * ((1 + PowerSeries.X ^ 13) *
            ((1 + PowerSeries.X ^ 11) * ((1 + PowerSeries.X ^ 11) *
              ((1 + PowerSeries.X ^ 9) * ((1 + PowerSeries.X ^ 9) *
                ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
                  ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
                    ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) * 1))))))))))))) := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_zero]
      ring
    rw [hP7]
    exact hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow h3)) (by decide)
  have h5 := hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 2) (by omega) h4 (b := litBt5)
    (by decide)
  have h6 := hasCoeffsUpTo_svInvOneSubXPow_sq_mul_of_eq (d := 6) (by omega) h5 (b := litBt6)
    (by decide)
  have h7 := hasCoeffsUpTo_svInvOneSubXPow_sq_mul_of_eq (d := 10) (by omega) h6 (b := litBt7)
    (by decide)
  have h8 := hasCoeffsUpTo_svInvOneSubXPow_sq_mul_of_eq (d := 14) (by omega) h7 (b := litBtiny)
    (by decide)
  have hB : svSeriesBtiny =
      (svInvOneSubXPow 14) ^ 2 * ((svInvOneSubXPow 10) ^ 2 * ((svInvOneSubXPow 6) ^ 2 *
        (svInvOneSubXPow 2 *
          ∏ r ∈ Finset.range 7, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2))) := by
    dsimp only [svSeriesBtiny]
    rw [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    ring
  rwa [hB]

private def sqCeil107 (r : ℕ) : ℕ :=
  if r < 25 then 4 else if r < 36 then 5 else if r < 49 then 6 else if r < 64 then 7
  else if r < 81 then 8 else if r < 100 then 9 else 10

private theorem nat_sqrt_le_sqCeil107 {r : ℕ} (hr : r ≤ 107) : Nat.sqrt r ≤ sqCeil107 r := by
  have h : Nat.sqrt r < sqCeil107 r + 1 :=
    Nat.sqrt_lt'.mpr (by dsimp [sqCeil107]; split_ifs <;> omega)
  omega

private theorem svSeriesD_coeff_gt_of_odd_mid {r : ℕ} (hr : Odd r)
    (hr19 : 19 ≤ r) (hr107 : r ≤ 107) : 24 * (r : ℤ) < svSeriesD.coeff r := by
  have hB_le : ∀ n ≤ 108, litBtiny.getD n 0 ≤ svSeriesB.coeff n := fun n hn ↦ by
    rw [← hasCoeffsUpTo_litBtiny n hn]
    exact svSeriesB_ge_subprod (J := {1, 2, 3}) (R := Finset.range 7) (by decide) n
  have h4 := coeff_svTheta2Pow4_mul_B_ge_four (r := r) (by omega)
  have hsq : (Nat.sqrt r : ℤ) ≤ (sqCeil107 r : ℤ) := by
    exact_mod_cast nat_sqrt_le_sqCeil107 hr107
  have hC : svSeriesC.coeff r ≤ 2 * (2 * (sqCeil107 r : ℤ) + 1) ^ 4 := by
    have h1 : svSeriesC.coeff r ≤ 2 * (2 * (Nat.sqrt r : ℤ) + 1) ^ 4 :=
      le_trans (le_abs_self _) (abs_coeff_svSeriesC_le r)
    have h2 : (2 * (Nat.sqrt r : ℤ) + 1) ^ 4 ≤ (2 * (sqCeil107 r : ℤ) + 1) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by omega) 4
    linarith
  have hcheck : (List.range 45).all (fun i ↦
      let m := i + 9
      let r0 := 2 * m + 1
      decide (2 * (2 * (sqCeil107 r0 : ℤ) + 1) ^ 4 + 24 * (r0 : ℤ) <
        16 * litBtiny.getD (2 * m) 0 + 64 * litBtiny.getD (2 * m - 2) 0 +
          96 * litBtiny.getD (2 * m - 4) 0 + 128 * litBtiny.getD (2 * m - 6) 0)) = true := by
    decide
  obtain ⟨m, rfl⟩ := hr
  have hm := of_decide_eq_true (List.all_eq_true.mp hcheck (m - 9) (List.mem_range.mpr (by omega)))
  rw [show m - 9 + 9 = m by omega] at hm
  have hb0 := hB_le (2 * m) (by omega)
  have hb1 := hB_le (2 * m - 2) (by omega)
  have hb2 := hB_le (2 * m - 4) (by omega)
  have hb3 := hB_le (2 * m - 6) (by omega)
  rw [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 - 3 = 2 * m - 2 by omega,
    show 2 * m + 1 - 5 = 2 * m - 4 by omega, show 2 * m + 1 - 7 = 2 * m - 6 by omega] at h4
  rw [svSeriesD_def, map_sub]
  linarith

private def litB17_1 : List ℤ :=
  [1, 0, 0, 2, 0, 2, 1, 2, 4, 0, 5, 2, 4, 4, 1, 8, 1, 4]

private def litB17_2 : List ℤ :=
  [1, 0, 0, 2, 0, 2, 1, 2, 4, 2, 5, 4, 8, 6, 9, 10, 13, 14]

private def litB17_3 : List ℤ :=
  [1, 0, 0, 2, 0, 2, 1, 2, 4, 2, 5, 4, 8, 6, 9, 12, 13, 16]

private def litB17_4 : List ℤ :=
  [1, 0, 1, 2, 1, 4, 4, 6, 8, 12, 13, 20, 26, 30, 43, 52, 66, 82]

private def litB17 : List ℤ :=
  [1, 0, 1, 2, 1, 4, 4, 6, 8, 12, 15, 20, 28, 34, 47, 60, 76, 98]

private def litD17 : List ℤ :=
  [-1, 24, -25, 118, -1, 212, 140, 378, 568, 780, 1257, 1612, 2660, 3206, 5065, 6540, 9188, 12046]

private theorem hasCoeffsUpTo_litB17 : HasCoeffsUpTo svSeriesB 17 litB17 := by
  set F17 : ℤ⟦X⟧ := svInvOneSubXPow 2 *
    (∏ j ∈ Finset.Ico 1 4, (svInvOneSubXPow (4 * j + 2)) ^ 2) *
    (∏ r ∈ Finset.range 8, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)
  have hF17_ls : HasCoeffsUpTo F17 17 litB17 := by
    have h1 : HasCoeffsUpTo
        ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 7) * ((1 + PowerSeries.X ^ 7) *
          ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
            ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) * 1)))))) 17 litB17_1 :=
      hasCoeffsUpTo_of_eq
        (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
          (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
            (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
              (hasCoeffsUpTo_lsOne 17))))))) (by decide)
    have h2 : HasCoeffsUpTo
        ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 13) * ((1 + PowerSeries.X ^ 13) *
          ((1 + PowerSeries.X ^ 11) * ((1 + PowerSeries.X ^ 11) *
            ((1 + PowerSeries.X ^ 9) * ((1 + PowerSeries.X ^ 9) *
              ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
                ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
                  ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) * 1)))))))))))) 17 litB17_2 :=
      hasCoeffsUpTo_of_eq
        (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
          (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
            (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow h1)))))) (by decide)
    have h3 : HasCoeffsUpTo
        (∏ r ∈ Finset.range 8, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) 17 litB17_3 := by
      have hP8 : (∏ r ∈ Finset.range 8, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) =
          (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 17) * ((1 + PowerSeries.X ^ 17) *
            ((1 + PowerSeries.X ^ 15) * ((1 + PowerSeries.X ^ 15) *
              ((1 + PowerSeries.X ^ 13) * ((1 + PowerSeries.X ^ 13) *
                ((1 + PowerSeries.X ^ 11) * ((1 + PowerSeries.X ^ 11) *
                  ((1 + PowerSeries.X ^ 9) * ((1 + PowerSeries.X ^ 9) *
                    ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
                      ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
                        ((1 + PowerSeries.X ^ 3) *
                          ((1 + PowerSeries.X ^ 3) * 1))))))))))))))) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
        ring
      rw [hP8]
      exact hasCoeffsUpTo_of_eq
        (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
          (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow h2)))) (by decide)
    have h4 : HasCoeffsUpTo
        ((svInvOneSubXPow 6) ^ 2 * (svInvOneSubXPow 2 *
          ∏ r ∈ Finset.range 8, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)) 17 litB17_4 :=
      hasCoeffsUpTo_svInvOneSubXPow_sq_mul_of_eq (d := 6) (by omega)
        (hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 2) (by omega) h3
          (b := lsMulOneSubXPow 17 6 (lsMulOneSubXPow 17 6 litB17_4)) (by decide)) rfl
    have h5 : HasCoeffsUpTo
        ((svInvOneSubXPow 14) ^ 2 * ((svInvOneSubXPow 10) ^ 2 * ((svInvOneSubXPow 6) ^ 2 *
          (svInvOneSubXPow 2 *
            ∏ r ∈ Finset.range 8, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)))) 17 litB17 :=
      hasCoeffsUpTo_svInvOneSubXPow_sq_mul_of_eq (d := 14) (by omega)
        (hasCoeffsUpTo_svInvOneSubXPow_sq_mul_of_eq (d := 10) (by omega) h4
          (b := lsMulOneSubXPow 17 14 (lsMulOneSubXPow 17 14 litB17)) (by decide)) rfl
    have hF : F17 =
        (svInvOneSubXPow 14) ^ 2 * ((svInvOneSubXPow 10) ^ 2 * ((svInvOneSubXPow 6) ^ 2 *
          (svInvOneSubXPow 2 *
            ∏ r ∈ Finset.range 8, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2))) := by
      dsimp only [F17]
      have hIco : Finset.Ico 1 4 = ({1, 2, 3} : Finset ℕ) := by decide
      rw [hIco, Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
      ring
    rwa [hF]
  intro k hk
  rw [← hF17_ls k hk, svSeriesB_coeff_eq_finite_prod 17 hk]
  have hsplitJ : (∏ j ∈ Finset.Ico 1 18, (svInvOneSubXPow (4 * j + 2)) ^ 2) =
      (∏ j ∈ Finset.Ico 1 4, (svInvOneSubXPow (4 * j + 2)) ^ 2) *
      (∏ j ∈ Finset.Ico 4 18, (svInvOneSubXPow (4 * j + 2)) ^ 2) :=
    (Finset.prod_Ico_consecutive (f := fun j ↦ (svInvOneSubXPow (4 * j + 2)) ^ 2)
      (by omega) (by omega)).symm
  have hsplitR : (∏ r ∈ Finset.range 34, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) =
      (∏ r ∈ Finset.range 8, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) *
      (∏ r ∈ Finset.Ico 8 34, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) := by
    have h34 : Finset.range 34 = Finset.Ico 0 34 := by ext x; simp
    have h8 : Finset.range 8 = Finset.Ico 0 8 := by ext x; simp
    rw [h34, h8]
    exact (Finset.prod_Ico_consecutive
      (f := fun r ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) (by omega) (by omega)).symm
  rw [show (17 + 1 : ℕ) = 18 by rfl, show 2 * 17 = 34 by rfl, hsplitJ, hsplitR]
  set G : ℤ⟦X⟧ :=
    (∏ j ∈ Finset.Ico 4 18, (svInvOneSubXPow (4 * j + 2)) ^ 2) *
    (∏ r ∈ Finset.Ico 8 34, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)
  have hG1 : ∀ u ≤ 17, G.coeff u = (1 : ℤ⟦X⟧).coeff u := by
    have hprod_one : ∀ (s : Finset ℕ) (f : ℕ → ℤ⟦X⟧),
        (∀ i ∈ s, ∀ u ≤ 17, (f i).coeff u = (1 : ℤ⟦X⟧).coeff u) →
        ∀ u ≤ 17, (∏ i ∈ s, f i).coeff u = (1 : ℤ⟦X⟧).coeff u := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => intro u _; simp
      | insert a s ha ih =>
        intro u hu
        rw [Finset.prod_insert ha]
        have hmul := coeff_mul_eq_of_coeff_eq (n := u)
          (fun x hx ↦ hf a (Finset.mem_insert_self a s) x (by omega))
          (fun y hy ↦ ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) y (by omega))
        simpa using hmul
    have hJ1 : ∀ u ≤ 17,
        (∏ j ∈ Finset.Ico 4 18, (svInvOneSubXPow (4 * j + 2)) ^ 2).coeff u =
          (1 : ℤ⟦X⟧).coeff u :=
      hprod_one (Finset.Ico 4 18) (fun j ↦ (svInvOneSubXPow (4 * j + 2)) ^ 2) fun j hj u hu ↦ by
        rw [Finset.mem_Ico] at hj
        have hsingle : ∀ v ≤ 17,
            (svInvOneSubXPow (4 * j + 2)).coeff v = (1 : ℤ⟦X⟧).coeff v := fun v hv ↦ by
          rw [svInvOneSubXPow_def, coeff_svSubPow, PowerSeries.coeff_one]
          split_ifs with hd h0 h0'
          · simp
          · exfalso; have := Nat.le_of_dvd (by omega) hd; omega
          · exfalso; exact hd (by subst h0'; exact dvd_zero _)
          · rfl
        rw [sq]
        simpa using coeff_mul_eq_of_coeff_eq (n := u)
          (fun x hx ↦ hsingle x (by omega)) (fun y hy ↦ hsingle y (by omega))
    have hR1 : ∀ u ≤ 17,
        (∏ r ∈ Finset.Ico 8 34, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2).coeff u =
          (1 : ℤ⟦X⟧).coeff u :=
      hprod_one (Finset.Ico 8 34) (fun r ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)
        fun r hr u hu ↦ by
          rw [Finset.mem_Ico] at hr
          have hsingle : ∀ v ≤ 17,
              (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)).coeff v = (1 : ℤ⟦X⟧).coeff v :=
            fun v hv ↦ by
              rw [map_add, PowerSeries.coeff_X_pow]
              have : v ≠ 2 * r + 3 := by omega
              simp [this]
          rw [sq]
          simpa using coeff_mul_eq_of_coeff_eq (n := u)
            (fun x hx ↦ hsingle x (by omega)) (fun y hy ↦ hsingle y (by omega))
    intro u hu
    dsimp only [G]
    simpa using coeff_mul_eq_of_coeff_eq (n := u)
      (fun x hx ↦ hJ1 x (by omega)) (fun y hy ↦ hR1 y (by omega))
  have halg : svInvOneSubXPow 2 *
      ((∏ j ∈ Finset.Ico 1 4, (svInvOneSubXPow (4 * j + 2)) ^ 2) *
        (∏ j ∈ Finset.Ico 4 18, (svInvOneSubXPow (4 * j + 2)) ^ 2)) *
      ((∏ r ∈ Finset.range 8, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) *
        (∏ r ∈ Finset.Ico 8 34, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)) =
      F17 * G := by dsimp only [F17, G]; ring
  rw [halg]
  simpa using coeff_mul_eq_of_coeff_eq (n := k) (fun _ _ ↦ rfl) (fun u hu ↦ hG1 u (by omega))

private theorem hasCoeffsUpTo_litD17 : HasCoeffsUpTo svSeriesD 17 litD17 := by
  have hC : svSeriesC =
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 1) *
        (svInvOneAddX * (svTheta4Series ^ 2 * svPhiSeries ^ 2)) := by
    rw [svSeriesC_def, pow_one]; ring
  have hth2 : HasCoeffsUpTo svTheta2Pow4 17
      [0, 16, 0, 64, 0, 96, 0, 128, 0, 208, 0, 192, 0, 224, 0, 384, 0, 288] := by
    intro k hk
    rw [coeff_svTheta2Pow4]
    interval_cases k <;> decide
  have hth4 : HasCoeffsUpTo svTheta4Series 17
      [1, -2, 0, 0, 2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0] := by
    let sq17 : List ℕ := [0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4]
    have hsq : ∀ n ≤ 17, Nat.sqrt n = sq17.getD n 0 := fun n hn ↦ by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by interval_cases n <;> decide))
      · exact Nat.le_sqrt.mpr (by interval_cases n <;> decide)
    intro k hk
    rw [coeff_svTheta4Series, hsq k hk]
    interval_cases k <;> decide
  have hphi : HasCoeffsUpTo svPhiSeries 17
      [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0] :=
    hasCoeffsUpTo_of_eq (hasCoeffsUpTo_lsPhiPent 17) (by decide)
  rw [svSeriesD_def, hC]
  exact hasCoeffsUpTo_of_eq
    (hasCoeffsUpTo_lsSub (hasCoeffsUpTo_lsMul hth2 hasCoeffsUpTo_litB17)
      (hasCoeffsUpTo_lsMulOneSubXPow (hasCoeffsUpTo_lsDivOneAddX
        (hasCoeffsUpTo_lsMul (hasCoeffsUpTo_lsPow hth4 2) (hasCoeffsUpTo_lsPow hphi 2)))))
    (by decide)

private theorem svSeriesD_coeff_one : svSeriesD.coeff 1 = 24 := by
  rw [hasCoeffsUpTo_litD17 1 (by omega)]
  decide

private theorem svSeriesD_coeff_gt_of_odd_small {r : ℕ} (hr : Odd r)
    (hr3 : 3 ≤ r) (hr17 : r ≤ 17) : 24 * (r : ℤ) < svSeriesD.coeff r := by
  have hcheck : (List.range 8).all (fun i ↦
      let m := i + 1
      decide (24 * ((2 * m + 1 : ℕ) : ℤ) < litD17.getD (2 * m + 1) 0)) = true := by decide
  obtain ⟨m, rfl⟩ := hr
  rw [hasCoeffsUpTo_litD17 (2 * m + 1) (by omega)]
  have hm := of_decide_eq_true (List.all_eq_true.mp hcheck (m - 1) (List.mem_range.mpr (by omega)))
  rwa [show m - 1 + 1 = m by omega] at hm

private theorem svSeriesD_coeff_gt_of_odd {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    24 * (r : ℤ) < svSeriesD.coeff r := by
  have h19 : ¬ r ≤ 17 → 19 ≤ r := fun h ↦ by obtain ⟨k, rfl⟩ := hr; omega
  have h109 : ¬ r ≤ 107 → 109 ≤ r := fun h ↦ by obtain ⟨k, rfl⟩ := hr; omega
  by_cases h17 : r ≤ 17
  · exact svSeriesD_coeff_gt_of_odd_small hr hr3 h17
  · by_cases h107 : r ≤ 107
    · exact svSeriesD_coeff_gt_of_odd_mid hr (h19 h17) h107
    · exact svSeriesD_coeff_gt_of_odd_ge_109 hr (h109 h107)

private theorem svSeriesD_coeff_pos_of_odd {r : ℕ} (hr : Odd r) : 0 < svSeriesD.coeff r := by
  by_cases h3 : 3 ≤ r
  · linarith [svSeriesD_coeff_gt_of_odd hr h3]
  · obtain ⟨m, rfl⟩ := hr
    have hm : m = 0 := by omega
    subst hm
    rw [show 2 * 0 + 1 = 1 by rfl, svSeriesD_coeff_one]
    norm_num

/-- For every odd $r \ge 3$, the $r$-th coefficient of $P_1(X)$ satisfies $24 r < [X^r]\,P_1(X)$. -/
public theorem svSeriesP1_coeff_gt_of_odd {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    24 * (r : ℤ) < svSeriesP1.coeff r := by
  have hle_gen : ∀ (P D : ℤ⟦X⟧), P.coeff 0 = 1 →
      (∀ p ∈ Finset.antidiagonal r, 0 ≤ P.coeff p.1 * D.coeff p.2) →
      D.coeff r ≤ (P * D).coeff r := fun P D hP0 hnn ↦ by
    rw [PowerSeries.coeff_mul]
    have hmem0 : (0, r) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (zero_add r)
    simpa [hP0] using Finset.single_le_sum hnn hmem0
  rw [svSeriesP1_eq_part4_sq_mul_svSeriesD]
  have hP0 : ((svSubPow 4 svPartSeries) ^ 2).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_svSubPow]
    simp [coeff_svPartSeries]
  have hle : svSeriesD.coeff r ≤ ((svSubPow 4 svPartSeries) ^ 2 * svSeriesD).coeff r := by
    refine hle_gen _ _ hP0 fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [← svSubPow_pow (by omega : 1 ≤ 4), coeff_svSubPow]
    split_ifs with h4
    · have hnn : 0 ≤ (svPartSeries ^ 2).coeff (p.1 / 4) := by
        rw [coeff_svPartSeries_sq]
        exact Finset.sum_nonneg fun _ _ ↦ by positivity
      have hodd2 : Odd p.2 := by
        obtain ⟨a, ha⟩ := h4
        obtain ⟨b, hb⟩ := hr
        exact ⟨b - 2 * a, by omega⟩
      exact mul_nonneg hnn (le_of_lt (svSeriesD_coeff_pos_of_odd hodd2))
    · simp
  exact lt_of_lt_of_le (svSeriesD_coeff_gt_of_odd hr hr3) hle

/-- For every odd $r \ge 3$, the $r$-th coefficient of $P_1(X)$ differs from $24 r$. -/
public theorem svSeriesP1_coeff_ne_of_odd {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    svSeriesP1.coeff r ≠ 24 * (r : ℤ) :=
  ne_of_gt (svSeriesP1_coeff_gt_of_odd hr hr3)

end PaperLib

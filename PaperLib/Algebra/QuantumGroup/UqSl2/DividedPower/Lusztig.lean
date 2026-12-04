/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqSl2.DividedPower.Basic
public import TauCeti.QuantumGroups.UqSl2.Hopf
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic

import PaperLib.Algebra.QuantumGroup.UqSl2.Symmetry.Hopf
import TauCeti.QuantumGroups.UqSl2.ComulPow

/-!
# Lusztig Divided-Power Calculus and Ladder-Module Action

This module develops Lusztig's divided-power calculus in `TauCeti.UqSl2 q`—product, coproduct,
antipode, and higher-power commutation formulas for the root divided powers $E^{(n)}, F^{(n)}$—
together with their explicit action on the signed ladder modules `TauCeti.UqSl2.LadderModule` and
concrete nonvanishing results at $q = 2$. All results are proved unconditionally under standard
Lean axioms.

## Main results

* `PaperLib.UqSl2.eDividedPower_mul_eDividedPower`,
  `PaperLib.UqSl2.fDividedPower_mul_fDividedPower`: product laws for Lusztig divided powers.
* `PaperLib.UqSl2.comul_eDividedPower`, `PaperLib.UqSl2.comul_fDividedPower`,
  `PaperLib.UqSl2.antipode_eDividedPower`, `PaperLib.UqSl2.antipode_fDividedPower`: coproduct and
  antipode formulas for $E^{(r)}$ and $F^{(r)}$.
* `PaperLib.UqSl2.eDividedPower_mul_fDividedPower`: Lusztig's divided-power commutation formula
  expressing $E^{(m)} F^{(n)}$ in terms of Cartan binomial elements.
* `PaperLib.UqSl2.LadderModule.fDividedPower_smul_vec`,
  `PaperLib.UqSl2.LadderModule.fDividedPower_smul_vec_zero`,
  `PaperLib.UqSl2.LadderModule.eDividedPower_smul_vec`,
  `PaperLib.UqSl2.LadderModule.eDividedPower_smul_vec_self`: action of $F^{(n)}$ and $E^{(n)}$ on
  signed ladder module basis vectors.
* `PaperLib.UqSl2.eDividedPower_two_two_ne_zero`,
  `PaperLib.UqSl2.ladder_fDividedPower_two_two_ne_zero`: concrete nonvanishing at $q = 2$.

## References

* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics 155,
  Springer-Verlag, New York, Chapters IV and VI (§IV.2 and §§VI.1–VI.3), ISBN 0-387-94370-6,
  MR1321145, doi:10.1007/978-1-4612-0783-2.

## Tags

quantum group, Uq(sl2), divided powers, Lusztig calculus, ladder module
-/

public section

open scoped BigOperators TensorProduct

namespace PaperLib.UqSl2

open TauCeti.UqSl2

/-! ### 1. Lusztig divided-power product, Hopf, and commutation laws -/

section DividedPowerCalculus

/-- Rewrites `(r!)⁻¹ * [r choose s]_q` as `(s!)⁻¹ * ((r - s)!)⁻¹` when `[r]_q! ≠ 0` and
`s ≤ r`. -/
private lemma inv_quantumFactorial_mul_quantumBinomial {q : ℂ} {r s : ℕ}
    (hr : TauCeti.quantumFactorial q r ≠ 0) (hsr : s ≤ r) :
    (TauCeti.quantumFactorial q r)⁻¹ * TauCeti.quantumBinomial q r s =
      (TauCeti.quantumFactorial q s)⁻¹ * (TauCeti.quantumFactorial q (r - s))⁻¹ := by
  have hs_ne : TauCeti.quantumFactorial q s ≠ 0 :=
    TauCeti.quantumFactorial_ne_zero_of_le hsr hr
  have hsub_ne : TauCeti.quantumFactorial q (r - s) ≠ 0 :=
    TauCeti.quantumFactorial_ne_zero_of_le (Nat.sub_le r s) hr
  rw [TauCeti.quantumBinomial_eq_div hr hsr]
  field_simp

/-- Shared multiplication law for scaled powers `(m!)⁻¹ • x^m` and `(n!)⁻¹ • x^n`. -/
private lemma inv_quantumFactorial_smul_pow_mul {A : Type*} [Semiring A] [Algebra ℂ A]
    {q : ℂ} {m n : ℕ} (h : TauCeti.quantumFactorial q (m + n) ≠ 0) (x : A) :
    ((TauCeti.quantumFactorial q m)⁻¹ • x ^ m) * ((TauCeti.quantumFactorial q n)⁻¹ • x ^ n) =
      TauCeti.quantumBinomial q (m + n) m •
        ((TauCeti.quantumFactorial q (m + n))⁻¹ • x ^ (m + n)) := by
  have hfac := inv_quantumFactorial_mul_quantumBinomial h (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at hfac
  rw [smul_mul_smul_comm, ← pow_add, smul_smul,
    mul_comm (TauCeti.quantumBinomial q (m + n) m), hfac]

/-- Product law for raising divided powers: whenever $[m + n]_q! \ne 0$,
$E^{(m)} E^{(n)} = \begin{bmatrix} m + n \\ m \end{bmatrix}_q E^{(m + n)}$. -/
theorem eDividedPower_mul_eDividedPower {q : ℂ} {m n : ℕ}
    (h : TauCeti.quantumFactorial q (m + n) ≠ 0) :
    eDividedPower q m * eDividedPower q n =
      TauCeti.quantumBinomial q (m + n) m • eDividedPower q (m + n) := by
  rw [eDividedPower_def, eDividedPower_def, eDividedPower_def]
  exact inv_quantumFactorial_smul_pow_mul h (e q)

/-- Product law for lowering divided powers: whenever $[m + n]_q! \ne 0$,
$F^{(m)} F^{(n)} = \begin{bmatrix} m + n \\ m \end{bmatrix}_q F^{(m + n)}$. -/
theorem fDividedPower_mul_fDividedPower {q : ℂ} {m n : ℕ}
    (h : TauCeti.quantumFactorial q (m + n) ≠ 0) :
    fDividedPower q m * fDividedPower q n =
      TauCeti.quantumBinomial q (m + n) m • fDividedPower q (m + n) := by
  rw [fDividedPower_def, fDividedPower_def, fDividedPower_def]
  exact inv_quantumFactorial_smul_pow_mul h (f q)

/-- Coproduct of raising divided powers: for $q \ne 0$ and $[r]_q! \ne 0$,
$\Delta(E^{(r)}) = \sum_{s = 0}^r q^{s(r - s)} (E^{(s)} K^{r - s}) \otimes E^{(r - s)}$. -/
theorem comul_eDividedPower (q : ℂ) [Fact (q ≠ 0)] {r : ℕ}
    (hr : TauCeti.quantumFactorial q r ≠ 0) :
    Coalgebra.comul (R := ℂ) (eDividedPower q r) =
      ∑ s ∈ Finset.range (r + 1),
        q ^ (s * (r - s)) •
          ((eDividedPower q s * k q ^ (r - s)) ⊗ₜ[ℂ] eDividedPower q (r - s)) := by
  rw [eDividedPower_def, LinearMap.map_smul, comul_e_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  simp only [eDividedPower_def, smul_mul_assoc, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_smul]
  congr 1
  rw [mul_left_comm, inv_quantumFactorial_mul_quantumBinomial hr hsr]
  ring

/-- Coproduct of lowering divided powers: for $q \ne 0$ and $[r]_q! \ne 0$,
$\Delta(F^{(r)}) = \sum_{s = 0}^r q^{s(r - s)} F^{(r - s)} \otimes (F^{(s)} K^{-(r - s)})$. -/
theorem comul_fDividedPower (q : ℂ) [Fact (q ≠ 0)] {r : ℕ}
    (hr : TauCeti.quantumFactorial q r ≠ 0) :
    Coalgebra.comul (R := ℂ) (fDividedPower q r) =
      ∑ s ∈ Finset.range (r + 1),
        q ^ (s * (r - s)) •
          (fDividedPower q (r - s) ⊗ₜ[ℂ] (fDividedPower q s * kInv q ^ (r - s))) := by
  rw [fDividedPower_def, LinearMap.map_smul, comul_f_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  simp only [fDividedPower_def, smul_mul_assoc, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_smul]
  congr 1
  rw [mul_left_comm, inv_quantumFactorial_mul_quantumBinomial hr hsr]

/-- Antipode of raising divided powers: for $q \ne 0$ and all $r \in \mathbb{N}$ (in particular
whenever $[r]_q! \ne 0$), $S(E^{(r)}) = (-1)^r q^{r(r - 1)} K^{-r} E^{(r)}$. -/
theorem antipode_eDividedPower (q : ℂ) [Fact (q ≠ 0)] (r : ℕ) :
    HopfAlgebra.antipode ℂ (eDividedPower q r) =
      ((-1 : ℂ) ^ r * q ^ (r * (r - 1))) • (kInv q ^ r * eDividedPower q r) := by
  rw [eDividedPower_def, LinearMap.map_smul, antipode_e_pow, mul_smul_comm, smul_comm]

/-- Antipode of lowering divided powers: for $q \ne 0$ and all $r \in \mathbb{N}$ (in particular
whenever $[r]_q! \ne 0$), $S(F^{(r)}) = (-1)^r q^{-r(r - 1)} F^{(r)} K^r$. -/
theorem antipode_fDividedPower (q : ℂ) [Fact (q ≠ 0)] (r : ℕ) :
    HopfAlgebra.antipode ℂ (fDividedPower q r) =
      ((-1 : ℂ) ^ r * q ^ (-((r * (r - 1) : ℕ) : ℤ))) • (fDividedPower q r * k q ^ r) := by
  rw [fDividedPower_def, LinearMap.map_smul, antipode_f_pow, smul_mul_assoc, smul_comm,
    zpow_neg, zpow_natCast, inv_pow]

/-- **Lusztig's divided-power commutation formula**: for $q - q^{-1} \ne 0$ and $m, n \in
\mathbb{N}$ satisfying $[m]_q! \ne 0$ and $[n]_q! \ne 0$,
$E^{(m)} F^{(n)} = \sum_{j = 0}^{\min(m, n)} F^{(n - j)}
\begin{bmatrix} K ; 2 j - m - n \\ j \end{bmatrix}_q E^{(m - j)}$. -/
theorem eDividedPower_mul_fDividedPower {q : ℂ} (hq : q - q⁻¹ ≠ 0) {m n : ℕ}
    (hm : TauCeti.quantumFactorial q m ≠ 0) (hn : TauCeti.quantumFactorial q n ≠ 0) :
    eDividedPower q m * fDividedPower q n =
      ∑ j ∈ Finset.range (min m n + 1),
        fDividedPower q (n - j) * cartanBinomial q (2 * (j : ℤ) - m - n) j *
          eDividedPower q (m - j) := by
  rw [eDividedPower_def, fDividedPower_def, smul_mul_smul_comm, e_pow_mul_f_pow hq,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjmin : j ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjm : j ≤ m := hjmin.trans (Nat.min_le_left m n)
  have hjn : j ≤ n := hjmin.trans (Nat.min_le_right m n)
  have hj_ne : TauCeti.quantumFactorial q j ≠ 0 :=
    TauCeti.quantumFactorial_ne_zero_of_le hjm hm
  simp only [fDividedPower_def, cartanBinomial_def, eDividedPower_def,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  calc
    (TauCeti.quantumFactorial q m)⁻¹ * (TauCeti.quantumFactorial q n)⁻¹ *
        (TauCeti.quantumBinomial q m j * TauCeti.quantumBinomial q n j *
          TauCeti.quantumFactorial q j)
        = ((TauCeti.quantumFactorial q m)⁻¹ * TauCeti.quantumBinomial q m j) *
            (((TauCeti.quantumFactorial q n)⁻¹ * TauCeti.quantumBinomial q n j) *
              TauCeti.quantumFactorial q j) := by ring
    _ = ((TauCeti.quantumFactorial q j)⁻¹ * (TauCeti.quantumFactorial q (m - j))⁻¹) *
          (((TauCeti.quantumFactorial q j)⁻¹ * (TauCeti.quantumFactorial q (n - j))⁻¹) *
            TauCeti.quantumFactorial q j) := by
      rw [inv_quantumFactorial_mul_quantumBinomial hm hjm,
        inv_quantumFactorial_mul_quantumBinomial hn hjn]
    _ = (TauCeti.quantumFactorial q (m - j))⁻¹ *
          ((TauCeti.quantumFactorial q j)⁻¹ * (TauCeti.quantumFactorial q (n - j))⁻¹) := by
      rw [mul_comm (TauCeti.quantumFactorial q j)⁻¹ (TauCeti.quantumFactorial q (n - j))⁻¹,
        mul_assoc (TauCeti.quantumFactorial q (n - j))⁻¹, inv_mul_cancel₀ hj_ne, mul_one]
      ring

end DividedPowerCalculus

/-! ### 2. Action on signed ladder modules and concrete nonvanishing at `q = 2` -/

section LadderAction

/-- Expresses the shifted quantum product `∏_{i < n} [a + i + 1]_q` as
`[a + n choose n]_q * [n]_q!`. -/
private lemma prod_quantumInteger_add_one_eq_quantumBinomial_mul {q : ℂ} (a n : ℕ) :
    (∏ i ∈ Finset.range n, TauCeti.quantumInteger q ((a : ℤ) + i + 1)) =
      TauCeti.quantumBinomial q (a + n) n * TauCeti.quantumFactorial q n := by
  have hsub : ∀ t : ℕ,
      (∏ s ∈ Finset.range t, TauCeti.quantumInteger q (((a + n : ℕ) : ℤ) - s)) =
        TauCeti.quantumBinomial q (a + n) t * TauCeti.quantumFactorial q t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have habs := TauCeti.quantumBinomial_succ_right_eq q (a + n) t
      rw [Finset.prod_range_succ, ih, TauCeti.quantumFactorial_succ]
      linear_combination -TauCeti.quantumFactorial q t * habs
  rw [← Finset.prod_range_reflect (fun i ↦ TauCeti.quantumInteger q ((a : ℤ) + i + 1)) n,
    ← hsub n]
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  have hsn : s < n := Finset.mem_range.mp hs
  congr 1
  omega

namespace LadderModule

open TauCeti.UqSl2.LadderModule

/-- Action of the lowering divided power $F^{(n)}$ ($q \ne 0$, $[n]_q! \ne 0$) on a ladder vector
$v_j$ ($j \in \mathbb{N}$) of `LadderModule q m ε`:
$F^{(n)} v_j = \begin{bmatrix} j + n \\ n \end{bmatrix}_q v_{j + n}$. -/
theorem fDividedPower_smul_vec {q : ℂ} [Fact (q ≠ 0)] {m n : ℕ} {ε : ℤˣ}
    (hn : TauCeti.quantumFactorial q n ≠ 0) (j : ℕ) :
    fDividedPower q n • vec q m ε j =
      TauCeti.quantumBinomial q (j + n) n • vec q m ε ((j + n : ℕ)) := by
  rw [fDividedPower_def, smul_assoc, f_pow_smul_vec, smul_smul, Nat.cast_add]
  congr 1
  rw [prod_quantumInteger_add_one_eq_quantumBinomial_mul,
    mul_comm (TauCeti.quantumBinomial q (j + n) n), inv_mul_cancel_left₀ hn]

/-- On the highest-weight ladder vector $v_0$ of `LadderModule q m ε`, $F^{(n)} v_0 = v_n$
whenever $q \ne 0$ and $[n]_q! \ne 0$. -/
theorem fDividedPower_smul_vec_zero {q : ℂ} [Fact (q ≠ 0)] {m n : ℕ} {ε : ℤˣ}
    (hn : TauCeti.quantumFactorial q n ≠ 0) :
    fDividedPower q n • vec q m ε 0 = vec q m ε n := by
  simpa only [Nat.cast_zero, zero_add, TauCeti.quantumBinomial_self, one_smul] using
    fDividedPower_smul_vec (m := m) (ε := ε) hn 0

/-- Action of the raising divided power $E^{(n)}$ ($q \ne 0$, $[n]_q! \ne 0$) on a ladder vector
$v_j$ ($j \le m$) of `LadderModule q m ε`:
$E^{(n)} v_j = \varepsilon^n \begin{bmatrix} m - j + n \\ n \end{bmatrix}_q v_{j - n}$. -/
theorem eDividedPower_smul_vec {q : ℂ} [Fact (q ≠ 0)] {m n : ℕ} {ε : ℤˣ}
    (hn : TauCeti.quantumFactorial q n ≠ 0) {j : ℕ} (hj : j ≤ m) :
    eDividedPower q n • vec q m ε j =
      ((ε : ℂ) ^ n * TauCeti.quantumBinomial q (m - j + n) n) • vec q m ε ((j : ℤ) - n) := by
  rw [eDividedPower_def, smul_assoc, e_pow_smul_vec, smul_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range]
  congr 1
  have hcast : (∏ i ∈ Finset.range n, TauCeti.quantumInteger q ((m : ℤ) - j + i + 1)) =
      ∏ i ∈ Finset.range n, TauCeti.quantumInteger q (((m - j : ℕ) : ℤ) + i + 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub hj]
  rw [hcast, prod_quantumInteger_add_one_eq_quantumBinomial_mul,
    mul_left_comm (TauCeti.quantumFactorial q n)⁻¹,
    mul_comm (TauCeti.quantumBinomial q (m - j + n) n), inv_mul_cancel_left₀ hn]

/-- Action of $E^{(j)}$ on the ladder vector $v_j$ ($q \ne 0$, $j \le m$, $[j]_q! \ne 0$):
$E^{(j)} v_j = \varepsilon^j \begin{bmatrix} m \\ j \end{bmatrix}_q v_0$. -/
theorem eDividedPower_smul_vec_self {q : ℂ} [Fact (q ≠ 0)] {m j : ℕ} {ε : ℤˣ}
    (hj : j ≤ m) (hfac : TauCeti.quantumFactorial q j ≠ 0) :
    eDividedPower q j • vec q m ε j =
      ((ε : ℂ) ^ j * TauCeti.quantumBinomial q m j) • vec q m ε 0 := by
  simpa only [Nat.sub_add_cancel hj, sub_self, Int.cast_zero] using
    eDividedPower_smul_vec (ε := ε) hfac hj

end LadderModule

/-- Concrete nonvanishing at $q = 2$: the second raising divided power $E^{(2)}$ in
`TauCeti.UqSl2 2` is nonzero. -/
theorem eDividedPower_two_two_ne_zero : eDividedPower (2 : ℂ) 2 ≠ 0 := by
  have hpbw : pbwBasis (2 : ℂ) (0, 0, 2) = e (2 : ℂ) ^ 2 := by
    simp only [pbwBasis_apply, pow_zero, zpow_zero, Units.val_one, one_mul]
  have he2 : e (2 : ℂ) ^ 2 ≠ 0 := hpbw ▸ (pbwBasis (2 : ℂ)).ne_zero (0, 0, 2)
  rw [eDividedPower_def]
  exact smul_ne_zero
    (inv_ne_zero (TauCeti.quantumFactorial_ne_zero isGenericQuantumParameter_two 2)) he2

/-- Concrete nonvanishing on `TauCeti.UqSl2.LadderModule 2 2 1`: at $q = 2, m = 2, n = 2$, the
lowering divided power $F^{(2)}$ sends $v_0$ to the nonzero lowest-weight vector $v_2 \ne 0$. -/
theorem ladder_fDividedPower_two_two_ne_zero :
    fDividedPower (2 : ℂ) 2 • LadderModule.vec (2 : ℂ) 2 1 0 =
      LadderModule.vec (2 : ℂ) 2 1 2 ∧
      LadderModule.vec (2 : ℂ) 2 1 2 ≠ 0 := by
  refine ⟨LadderModule.fDividedPower_smul_vec_zero
    (TauCeti.quantumFactorial_ne_zero isGenericQuantumParameter_two 2), ?_⟩
  simp only [ne_eq, LadderModule.vec_eq_zero_iff]
  omega

end LadderAction

end PaperLib.UqSl2

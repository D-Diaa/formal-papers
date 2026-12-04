/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalSeries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Super-Virasoro Vacuum Moments, Cusp-1/2 Specializations, and Log-Derivative Recurrence

This module develops formal power-series identities over `ℤ⟦X⟧` (and over arbitrary semirings
for the formal Euler operator) governing specialized $\widetilde{\mathrm{R}}$-sector
$\mathcal{N} = (2, 2)$ super-Virasoro vacuum characters and their level-$N$ moments, cusp-$1/2$
specializations, and logarithmic-derivative recurrences.

## Main definitions

- `PaperLib.JacobiForm.svFermionSpecMomentTrunc`, `PaperLib.JacobiForm.svFermionSpecMoment`,
  `PaperLib.JacobiForm.svSeriesMoment`: truncated and stabilized order-`p` level-`N` moment
  specializations of the super-Virasoro fermion and vacuum generating series.
- `PaperLib.JacobiForm.svFermionSpecD2Trunc`, `PaperLib.JacobiForm.svFermionSpecD2`,
  `PaperLib.JacobiForm.svSeriesD2`, `PaperLib.JacobiForm.svSeriesD2neg`: second-moment level-`2`
  vacuum series $D_2(s)$ and $D_2(-s)$.
- `PaperLib.JacobiForm.svFermionSpecHalfTrunc`, `PaperLib.JacobiForm.svFermionSpecHalf`,
  `PaperLib.JacobiForm.svSeriesAh`: cusp-$1/2$ specialized fermion and vacuum generating series
  $A_h(s)$, together with the level-$4$ obstruction series `PaperLib.JacobiForm.svSeriesP4h`.
- `PaperLib.JacobiForm.svEulerOp`: formal Euler derivative $D(f) = X f'(X)$ on `R⟦X⟧` for any
  semiring `R`.
- `PaperLib.JacobiForm.svInvOneAddXPow`, `PaperLib.JacobiForm.svCA`,
  `PaperLib.JacobiForm.svLogDerA`: inverse of $1 + X^k$, arithmetic divisor coefficients
  $c_A(d)$, and the logarithmic-derivative series $L_A(X)$ of $A(-X)$.

## Main results

- `PaperLib.JacobiForm.coeff_svSeriesMoment`: arbitrary-index (`m : ℕ`) vacuum-coefficient
  expansion of `svSeriesMoment N p` for every level `N ≥ 2`.
- `PaperLib.JacobiForm.sum_odd_moment_svVacuumCoeff_eq_zero`: vanishing of all odd-order level-`2`
  moments by elliptic symmetry.
- `PaperLib.JacobiForm.svSeriesD2_eq`, `PaperLib.JacobiForm.svSeriesD2neg_eq`: exact Lambert
  factorizations $D_2(X) = -2 S_{\mathrm{odd}}(X) A(X)$ and
  $D_2(-X) = -2 S_{\mathrm{odd}}(-X) A(-X)$.
- `PaperLib.JacobiForm.sum_odd_svVacuumCoeff_half_eq_zero_index`,
  `PaperLib.JacobiForm.sum_odd_svVacuumCoeff_half_eq_zero`: vanishing of odd half-integer
  cusp-$1/2$ sums for arbitrary vacuum index `m : ℕ`.
- `PaperLib.JacobiForm.one_add_X_mul_svSubPow_two_mul_svFermionSpecHalf`,
  `PaperLib.JacobiForm.one_add_X_mul_svPhiSeries_cube_mul_svSeriesAh`,
  `PaperLib.JacobiForm.svPhiSeries_cube_mul_svSubPow_four_mul_svSeriesAh`,
  `PaperLib.JacobiForm.svSeriesP4h_eq`: general cusp-$1/2$ product identities and the closed form
  of `svSeriesP4h`.
- `PaperLib.JacobiForm.svEulerOp_svSeriesAneg`,
  `PaperLib.JacobiForm.coeff_svSeriesAneg_recurrence`,
  `PaperLib.JacobiForm.svSeriesAneg_coeff_nonneg`: logarithmic-derivative identity
  $D(A(-X)) = L_A(X) A(-X)$ and nonnegativity of all coefficients of $A(-X)$.

## References

- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984
  (`doi:10.1017/cbo9780511608650`).
- M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics, Vol. 55,
  Birkhäuser, 1985 (`doi:10.1007/978-1-4684-9162-3`).
- T. Kawai, Y. Yamada, and S.-K. Yang, *Elliptic genera and N = 2 superconformal field theory*,
  Nuclear Physics B 414 (1994), 191–212 (`doi:10.1016/0550-3213(94)90428-6`).
- M. R. Gaberdiel, S. Gukov, C. A. Keller, G. W. Moore, and H. Ooguri, *Extremal N=(2,2) 2D
  conformal field theories and constraints of modularity*, Communications in Number Theory and
  Physics 2 (2008), 743–801 (`doi:10.4310/cntp.2008.v2.n4.a3`).
- D. Zagier, *Elliptic Modular Forms and Their Applications*, in *The 1-2-3 of Modular Forms*,
  Springer, 2008 (`doi:10.1007/978-3-540-74119-0_1`).
-/

public section

open TauCeti
open scoped Finset PowerSeries

namespace PaperLib.JacobiForm

/-! ### 1. Arbitrary-Order and Arbitrary-Level Moment Specializations -/

/-- Truncated order-`p` level-`N` moment fermion specialization
`[s^j] = ∑ n ≤ j, (j - N * n)^p * F_k(n, j - N * n)`. -/
noncomputable def svFermionSpecMomentTrunc (N p k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun j ↦
    ∑ n ∈ Finset.range (j + 1),
      ((j : ℤ) - (N : ℤ) * (n : ℤ)) ^ p *
        superVirasoroFermionCoeff k n ((j : ℤ) - (N : ℤ) * (n : ℤ))

@[simp] theorem coeff_svFermionSpecMomentTrunc (N p k j : ℕ) :
    (svFermionSpecMomentTrunc N p k).coeff j =
      ∑ n ∈ Finset.range (j + 1),
        ((j : ℤ) - (N : ℤ) * (n : ℤ)) ^ p *
          superVirasoroFermionCoeff k n ((j : ℤ) - (N : ℤ) * (n : ℤ)) :=
  PowerSeries.coeff_mk j _

/-- Stabilized order-`p` level-`N` moment fermion specialization. -/
noncomputable def svFermionSpecMoment (N p : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun j ↦
    ∑ n ∈ Finset.range (j + 1),
      ((j : ℤ) - (N : ℤ) * (n : ℤ)) ^ p *
        superVirasoroFermionCoeff n n ((j : ℤ) - (N : ℤ) * (n : ℤ))

@[simp] theorem coeff_svFermionSpecMoment (N p j : ℕ) :
    (svFermionSpecMoment N p).coeff j =
      ∑ n ∈ Finset.range (j + 1),
        ((j : ℤ) - (N : ℤ) * (n : ℤ)) ^ p *
          superVirasoroFermionCoeff n n ((j : ℤ) - (N : ℤ) * (n : ℤ)) :=
  PowerSeries.coeff_mk j _

/-- Stabilization of `svFermionSpecMoment`: its `j`-th coefficient agrees with
`svFermionSpecMomentTrunc N p k` whenever `j ≤ k`. -/
theorem coeff_svFermionSpecMoment_eq_trunc {N p k j : ℕ} (hjk : j ≤ k) :
    (svFermionSpecMoment N p).coeff j = (svFermionSpecMomentTrunc N p k).coeff j := by
  rw [coeff_svFermionSpecMoment, coeff_svFermionSpecMomentTrunc]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  congr 1
  exact (superVirasoroFermionCoeff_eq_of_le (by omega) _).symm

/-- Order-`p` level-`N` moment vacuum series
$M_{N,p}(s) = P(s^N)^2 F_{N,p}(s)$. -/
@[expose] noncomputable def svSeriesMoment (N p : ℕ) : ℤ⟦X⟧ :=
  (svSubPow N svPartSeries) ^ 2 * svFermionSpecMoment N p

/-- Vacuum-coefficient expansion of `svSeriesMoment N p` for any level `N ≥ 2` and any vacuum
index `m : ℕ`. -/
theorem coeff_svSeriesMoment {N : ℕ} (hN : 2 ≤ N) (p m j : ℕ) :
    (svSeriesMoment N p).coeff j =
      ∑ n ∈ Finset.range (j + 1),
        ((j : ℤ) - (N : ℤ) * (n : ℤ)) ^ p *
          superVirasoroVacuumCoeff m n ((j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ)) := by
  have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  set g : ℕ → ℕ → ℤ := fun r s ↦
    (svPartSeries ^ 2).coeff r *
      (((j : ℤ) - (N : ℤ) * ((r + s : ℕ) : ℤ)) ^ p *
        superVirasoroFermionCoeff s s ((j : ℤ) - (N : ℤ) * ((r + s : ℕ) : ℤ)))
  have hg_zero : ∀ r s, j < N * r + s → g r s = 0 := fun r s hgt ↦ by
    dsimp only [g]
    have hlt : s < ((j : ℤ) - (N : ℤ) * ((r + s : ℕ) : ℤ)).natAbs := by
      have hgtz : (j : ℤ) < (N : ℤ) * (r : ℤ) + (s : ℤ) := by exact_mod_cast hgt
      have hpos : (N : ℤ) * ((r + s : ℕ) : ℤ) - (j : ℤ) > (s : ℤ) := by
        push_cast; nlinarith
      omega
    rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs s s _ hlt, mul_zero, mul_zero]
  have hLHS : (svSeriesMoment N p).coeff j =
      ∑ r ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (j + 1), g r s := by
    rw [svSeriesMoment, ← svSubPow_pow (by omega : 1 ≤ N), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_svSubPow, coeff_svFermionSpecMoment]
    have hstep1 : (∑ x ∈ Finset.range (j + 1),
        (if N ∣ x then (svPartSeries ^ 2).coeff (x / N) else 0) *
          ∑ s ∈ Finset.range (j - x + 1),
            (((j - x : ℕ) : ℤ) - (N : ℤ) * (s : ℤ)) ^ p *
              superVirasoroFermionCoeff s s (((j - x : ℕ) : ℤ) - (N : ℤ) * (s : ℤ))) =
        ∑ r ∈ Finset.range (j / N + 1), ∑ s ∈ Finset.range (j - N * r + 1), g r s := by
      symm
      refine Finset.sum_of_injOn (fun r ↦ N * r)
        (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h)
        (fun r hr ↦ ?_) (fun x hx hnot ↦ ?_) (fun r hr ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_range] at hr ⊢
        have := Nat.mul_div_le j N
        dsimp only; nlinarith
      · rw [Finset.mem_range] at hx
        by_cases hd : N ∣ x
        · exfalso; obtain ⟨r, rfl⟩ := hd
          exact hnot ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)))), rfl⟩
        · simp [hd]
      · rw [Finset.mem_range] at hr
        have hNr : N * r ≤ j := by have := Nat.mul_div_le j N; nlinarith
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left r (by omega : 0 < N),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [g]
        have hsub : ((j - N * r : ℕ) : ℤ) = (j : ℤ) - (N : ℤ) * (r : ℤ) := by zify [hNr]
        rw [show ((j - N * r : ℕ) : ℤ) - (N : ℤ) * (s : ℤ) =
          (j : ℤ) - (N : ℤ) * ((r + s : ℕ) : ℤ) by rw [hsub]; push_cast; ring]
    have hstep2 : (∑ r ∈ Finset.range (j / N + 1), ∑ s ∈ Finset.range (j - N * r + 1), g r s) =
        ∑ r ∈ Finset.range (j / N + 1), ∑ s ∈ Finset.range (j + 1), g r s :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_subset
        (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le j (N * r))))
        fun s _ hs ↦ hg_zero r s (by rw [Finset.mem_range] at hs; omega)
    rw [hstep1, hstep2]
    refine Finset.sum_subset (Finset.range_mono (by have := Nat.div_le_self j N; omega))
      fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ hg_zero r s ?_
    rw [Finset.mem_range] at hr
    have : j < N * r := by
      by_contra hle; push Not at hle
      have : r ≤ j / N := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      omega
    omega
  have hRHS : (∑ n ∈ Finset.range (j + 1),
      ((j : ℤ) - (N : ℤ) * (n : ℤ)) ^ p *
        superVirasoroVacuumCoeff m n ((j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ))) =
      ∑ r ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (j + 1), g r s := by
    have hrew : ∀ n ∈ Finset.range (j + 1),
        ((j : ℤ) - (N : ℤ) * (n : ℤ)) ^ p *
          superVirasoroVacuumCoeff m n ((j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ)) =
          ∑ r ∈ Finset.range (n + 1), g r (n - r) := fun n _ ↦ by
      rw [superVirasoroVacuumCoeff_eq_zero_left m,
        show (j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ) + (m : ℤ) =
          (j : ℤ) - (N : ℤ) * (n : ℤ) by ring,
        superVirasoroVacuumCoeff_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr; rw [← coeff_svPartSeries_sq]; dsimp only [g]
      rw [show r + (n - r) = n by omega, Nat.cast_zero, add_zero]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_of_injOn (fun p ↦ ⟨p.2, p.1 - p.2⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun p hp ↦ ?_) (fun q hq hnot ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst h
      have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by simpa [h2] using eq_of_heq (Sigma.mk.inj h).2
      exact Sigma.ext (by omega) (heq_of_eq h2)
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · simp only [Finset.mem_sigma, Finset.mem_range] at hq
      have hgt : j < q.1 + q.2 := by
        by_contra hle; apply hnot
        refine ⟨⟨q.1 + q.2, q.1⟩, ?_, by simp⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      exact hg_zero q.1 q.2 (by nlinarith)
  rw [hLHS, hRHS]

/-- Vanishing of all odd-order level-`2` super-Virasoro moments for arbitrary vacuum index `m` by
elliptic symmetry. -/
theorem sum_odd_moment_svVacuumCoeff_eq_zero {p : ℕ} (hp : Odd p) (m j : ℕ) :
    (∑ n ∈ Finset.range (j + 1),
      ((j : ℤ) - 2 * (n : ℤ)) ^ p *
        superVirasoroVacuumCoeff m n ((j : ℤ) - (m : ℤ) - 2 * (n : ℤ))) = 0 := by
  set S : ℤ := ∑ n ∈ Finset.range (j + 1),
    ((j : ℤ) - 2 * (n : ℤ)) ^ p *
      superVirasoroVacuumCoeff m n ((j : ℤ) - (m : ℤ) - 2 * (n : ℤ))
  have hneg : S = -S := by
    dsimp only [S]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    set n' := j - n
    have hn' : j + 1 - 1 - n = n' := by omega
    have hpow : ((j : ℤ) - 2 * (n' : ℤ)) ^ p = -(((j : ℤ) - 2 * (n : ℤ)) ^ p) := by
      rw [show (j : ℤ) - 2 * (n' : ℤ) = -((j : ℤ) - 2 * (n : ℤ)) by omega, hp.neg_pow]
    have hsym : superVirasoroVacuumCoeff m n' ((j : ℤ) - (m : ℤ) - 2 * (n' : ℤ)) =
        superVirasoroVacuumCoeff m n ((j : ℤ) - (m : ℤ) - 2 * (n : ℤ)) := by
      have h := superVirasoroVacuumCoeff_symm m n (d := 2 * (n : ℤ) - (j : ℤ)) (by omega)
      have hto : ((n : ℤ) - (2 * (n : ℤ) - (j : ℤ))).toNat = n' := by omega
      have hl : -(m : ℤ) - (2 * (n : ℤ) - (j : ℤ)) =
          (j : ℤ) - (m : ℤ) - 2 * (n : ℤ) := by ring
      have hr : -(m : ℤ) + (2 * (n : ℤ) - (j : ℤ)) =
          (j : ℤ) - (m : ℤ) - 2 * (n' : ℤ) := by omega
      rw [hto, hl, hr] at h
      exact h.symm
    rw [hn', hpow, hsym]; ring
  linarith

/-- Truncated second-moment fermion specialization
$[s^j] = \sum_{n \le j} (j - 2 n)^2 F_k(n, j - 2 n)$. -/
noncomputable def svFermionSpecD2Trunc (k : ℕ) : ℤ⟦X⟧ :=
  svFermionSpecMomentTrunc 2 2 k

@[simp] theorem coeff_svFermionSpecD2Trunc (k j : ℕ) :
    (svFermionSpecD2Trunc k).coeff j =
      ∑ n ∈ Finset.range (j + 1),
        ((j : ℤ) - 2 * (n : ℤ)) ^ 2 * superVirasoroFermionCoeff k n ((j : ℤ) - 2 * (n : ℤ)) := by
  simpa only [svFermionSpecD2Trunc, Nat.cast_ofNat] using coeff_svFermionSpecMomentTrunc 2 2 k j

/-- Stabilized second-moment fermion specialization. -/
noncomputable def svFermionSpecD2 : ℤ⟦X⟧ :=
  svFermionSpecMoment 2 2

@[simp] theorem coeff_svFermionSpecD2 (j : ℕ) :
    svFermionSpecD2.coeff j =
      ∑ n ∈ Finset.range (j + 1),
        ((j : ℤ) - 2 * (n : ℤ)) ^ 2 * superVirasoroFermionCoeff n n ((j : ℤ) - 2 * (n : ℤ)) := by
  simpa only [svFermionSpecD2, Nat.cast_ofNat] using coeff_svFermionSpecMoment 2 2 j

/-- Stabilization of `svFermionSpecD2` against `svFermionSpecD2Trunc k` for `j ≤ k`. -/
theorem coeff_svFermionSpecD2_eq_trunc {k j : ℕ} (hjk : j ≤ k) :
    svFermionSpecD2.coeff j = (svFermionSpecD2Trunc k).coeff j :=
  coeff_svFermionSpecMoment_eq_trunc hjk

/-- Second-moment level-$2$ vacuum series $D_2(s) = P(s^2)^2 F_{D2}(s)$. -/
noncomputable def svSeriesD2 : ℤ⟦X⟧ := svSeriesMoment 2 2

/-- Sign-flipped second-moment vacuum series $D_2(-s)$. -/
noncomputable def svSeriesD2neg : ℤ⟦X⟧ := svNegX svSeriesD2

/-- Unfolding identity `svSeriesD2neg = svNegX svSeriesD2`. -/
theorem svSeriesD2neg_def : svSeriesD2neg = svNegX svSeriesD2 := by rfl

/-- Arbitrary-index vacuum-coefficient expansion of `svSeriesD2`. -/
theorem coeff_svSeriesD2_index (m j : ℕ) :
    svSeriesD2.coeff j = ∑ n ∈ Finset.range (j + 1),
      ((j : ℤ) - 2 * (n : ℤ)) ^ 2 *
        superVirasoroVacuumCoeff m n ((j : ℤ) - (m : ℤ) - 2 * (n : ℤ)) := by
  simpa only [svSeriesD2, Nat.cast_ofNat] using coeff_svSeriesMoment (N := 2) (by decide) 2 m j

/-- Vacuum-coefficient expansion of `svSeriesD2` at index `0`. -/
theorem coeff_svSeriesD2 (j : ℕ) :
    svSeriesD2.coeff j = ∑ n ∈ Finset.range (j + 1),
      ((j : ℤ) - 2 * (n : ℤ)) ^ 2 *
        superVirasoroVacuumCoeff 0 n ((j : ℤ) - 2 * (n : ℤ)) := by
  simpa only [Nat.cast_zero, sub_zero] using coeff_svSeriesD2_index 0 j

private theorem svFermionSpecD2Trunc_zero : svFermionSpecD2Trunc 0 = 0 := by
  ext j
  rw [coeff_svFermionSpecD2Trunc, map_zero]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  simp only [superVirasoroFermionCoeff_zero]
  split_ifs with h <;> simp [h]

private theorem sum_shift_fermion_D2 {k j a : ℕ} (b : ℤ)
    (hsa : (a : ℤ) ≤ 2 * (a : ℤ) + b) :
    (∑ n ∈ Finset.range (j + 1),
        if a ≤ n then
          ((j : ℤ) - 2 * (n : ℤ)) ^ 2 *
            superVirasoroFermionCoeff k (n - a) ((j : ℤ) - 2 * (n : ℤ) - b)
        else 0) =
      if (2 * (a : ℤ) + b).toNat ≤ j then
        ∑ m ∈ Finset.range (j - (2 * (a : ℤ) + b).toNat + 1),
          (((j - (2 * (a : ℤ) + b).toNat : ℕ) : ℤ) - 2 * (m : ℤ) + b) ^ 2 *
            superVirasoroFermionCoeff k m
              (((j - (2 * (a : ℤ) + b).toNat : ℕ) : ℤ) - 2 * (m : ℤ))
      else 0 := by
  set s : ℕ := (2 * (a : ℤ) + b).toNat
  have hs : (s : ℤ) = 2 * (a : ℤ) + b := Int.toNat_of_nonneg (by omega)
  by_cases hsj : s ≤ j
  · simp only [hsj, ↓reduceIte]
    symm
    refine Finset.sum_of_injOn (fun m ↦ m + a)
      (fun m₁ _ m₂ _ h ↦ by dsimp only at h; omega)
      (fun m hm ↦ ?_) (fun n hn hnot ↦ ?_) (fun m _ ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_range] at hm ⊢; dsimp only; omega
    · rw [Finset.mem_range] at hn
      split_ifs with ha
      · have hgt : j - s < n - a := by
          by_contra hle; apply hnot
          exact ⟨n - a, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            by dsimp only; omega⟩
        rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k (n - a) _ (by omega), mul_zero]
      · rfl
    · have hle : a ≤ m + a := Nat.le_add_left a m
      simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
      have hd1 : (j : ℤ) - 2 * ((m + a : ℕ) : ℤ) =
          ((j - s : ℕ) : ℤ) - 2 * (m : ℤ) + b := by omega
      rw [hd1, add_sub_cancel_right]
  · simp only [hsj, ↓reduceIte]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    split_ifs with ha
    · rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k (n - a) _ (by omega), mul_zero]
    · rfl

private theorem svFermionSpecD2Trunc_succ (k : ℕ) :
    svFermionSpecD2Trunc (k + 1) =
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 3)) ^ 2 * svFermionSpecD2Trunc k -
        2 * (PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 3) * svFermionSpecTrunc 2 k := by
  set s := 2 * k + 3
  have hexp : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ s) ^ 2 * svFermionSpecD2Trunc k -
      2 * PowerSeries.X ^ s * svFermionSpecTrunc 2 k =
      svFermionSpecD2Trunc k - 2 * PowerSeries.X ^ s * svFermionSpecD2Trunc k -
        2 * PowerSeries.X ^ s * svFermionSpecTrunc 2 k +
        PowerSeries.X ^ (2 * s) * svFermionSpecD2Trunc k := by
    rw [show (2 * s : ℕ) = s + s from by omega, pow_add]; ring
  rw [hexp]
  ext j
  rw [coeff_svFermionSpecD2Trunc]
  have hrew : ∀ n ∈ Finset.range (j + 1),
      ((j : ℤ) - 2 * (n : ℤ)) ^ 2 *
        superVirasoroFermionCoeff (k + 1) n ((j : ℤ) - 2 * (n : ℤ)) =
      ((j : ℤ) - 2 * (n : ℤ)) ^ 2 * superVirasoroFermionCoeff k n ((j : ℤ) - 2 * (n : ℤ)) -
      (if k + 1 ≤ n then ((j : ℤ) - 2 * (n : ℤ)) ^ 2 *
        superVirasoroFermionCoeff k (n - (k + 1)) ((j : ℤ) - 2 * (n : ℤ) - 1) else 0) -
      (if k + 2 ≤ n then ((j : ℤ) - 2 * (n : ℤ)) ^ 2 *
        superVirasoroFermionCoeff k (n - (k + 2)) ((j : ℤ) - 2 * (n : ℤ) + 1) else 0) +
      (if s ≤ n then ((j : ℤ) - 2 * (n : ℤ)) ^ 2 *
        superVirasoroFermionCoeff k (n - s) ((j : ℤ) - 2 * (n : ℤ)) else 0) := by
    intro n _
    rw [superVirasoroFermionCoeff_succ]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  have h1 := sum_shift_fermion_D2 (k := k) (j := j) (a := k + 1) 1 (by omega)
  have h2 := sum_shift_fermion_D2 (k := k) (j := j) (a := k + 2) (-1) (by omega)
  have h3 := sum_shift_fermion_D2 (k := k) (j := j) (a := s) 0 (by omega)
  have hs1 : (2 * ((k + 1 : ℕ) : ℤ) + 1).toNat = s := by omega
  have hs2 : (2 * ((k + 2 : ℕ) : ℤ) + (-1)).toNat = s := by omega
  have hs3 : (2 * (s : ℤ) + 0).toNat = 2 * s := by omega
  rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3
  have h2' : (∑ n ∈ Finset.range (j + 1),
      if k + 2 ≤ n then ((j : ℤ) - 2 * (n : ℤ)) ^ 2 *
        superVirasoroFermionCoeff k (n - (k + 2)) ((j : ℤ) - 2 * (n : ℤ) + 1) else 0) =
      if s ≤ j then
        ∑ m ∈ Finset.range (j - s + 1),
          (((j - s : ℕ) : ℤ) - 2 * (m : ℤ) + (-1)) ^ 2 *
            superVirasoroFermionCoeff k m (((j - s : ℕ) : ℤ) - 2 * (m : ℤ))
      else 0 := by
    convert h2 using 2 with n
    split_ifs <;> ring_nf
  have h3' : (∑ n ∈ Finset.range (j + 1),
      if s ≤ n then ((j : ℤ) - 2 * (n : ℤ)) ^ 2 *
        superVirasoroFermionCoeff k (n - s) ((j : ℤ) - 2 * (n : ℤ)) else 0) =
      ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * s) * svFermionSpecD2Trunc k).coeff j := by
    have htmp : (∑ n ∈ Finset.range (j + 1),
        if s ≤ n then ((j : ℤ) - 2 * (n : ℤ)) ^ 2 *
          superVirasoroFermionCoeff k (n - s) ((j : ℤ) - 2 * (n : ℤ)) else 0) =
        if 2 * s ≤ j then
          ∑ m ∈ Finset.range (j - 2 * s + 1),
            (((j - 2 * s : ℕ) : ℤ) - 2 * (m : ℤ) + 0) ^ 2 *
              superVirasoroFermionCoeff k m (((j - 2 * s : ℕ) : ℤ) - 2 * (m : ℤ))
        else 0 := by
      convert h3 using 2 with n
      split_ifs <;> ring_nf
    rw [htmp, mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * s)), PowerSeries.coeff_mul_X_pow']
    split_ifs with hle
    · simp only [add_zero, coeff_svFermionSpecD2Trunc]
    · rfl
  have hmid : (if s ≤ j then
        ∑ m ∈ Finset.range (j - s + 1),
          (((j - s : ℕ) : ℤ) - 2 * (m : ℤ) + 1) ^ 2 *
            superVirasoroFermionCoeff k m (((j - s : ℕ) : ℤ) - 2 * (m : ℤ))
      else 0) +
      (if s ≤ j then
        ∑ m ∈ Finset.range (j - s + 1),
          (((j - s : ℕ) : ℤ) - 2 * (m : ℤ) + (-1)) ^ 2 *
            superVirasoroFermionCoeff k m (((j - s : ℕ) : ℤ) - 2 * (m : ℤ))
      else 0) =
      (2 * (PowerSeries.X : ℤ⟦X⟧) ^ s * svFermionSpecD2Trunc k).coeff j +
        (2 * (PowerSeries.X : ℤ⟦X⟧) ^ s * svFermionSpecTrunc 2 k).coeff j := by
    have h2l : ∀ f : ℤ⟦X⟧, (2 * (PowerSeries.X : ℤ⟦X⟧) ^ s * f).coeff j =
        2 * (if s ≤ j then f.coeff (j - s) else 0) := fun f ↦ by
      rw [show (2 : ℤ⟦X⟧) * PowerSeries.X ^ s * f = PowerSeries.C 2 * (f * PowerSeries.X ^ s)
        by simp; ring, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    rw [h2l, h2l]
    by_cases hsj : s ≤ j
    · simp only [hsj, ↓reduceIte, coeff_svFermionSpecD2Trunc, coeff_svFermionSpecTrunc,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      push_cast; ring
    · simp [hsj]
  rw [h1, h2', h3', map_add, map_sub, map_sub, ← coeff_svFermionSpecD2Trunc k j]
  linarith

private noncomputable def svSoddTrunc (k : ℕ) : ℤ⟦X⟧ :=
  ∑ r ∈ Finset.range k,
    (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * (svInvOneSubXPow (2 * r + 3)) ^ 2

private theorem svFermionSpecD2Trunc_eq (k : ℕ) :
    svFermionSpecD2Trunc k = -2 * svSoddTrunc k * svFermionSpecTrunc 2 k := by
  induction k with
  | zero => simp [svFermionSpecD2Trunc_zero, svSoddTrunc]
  | succ k ih =>
    set s := 2 * k + 3
    have hinv : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ s) * svInvOneSubXPow s = 1 :=
      one_sub_X_pow_mul_svInvOneSubXPow (by omega)
    have hstep : svFermionSpecTrunc 2 (k + 1) =
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ s) ^ 2 * svFermionSpecTrunc 2 k := by
      rw [svFermionSpecTrunc_succ (by omega : 2 ≤ 2) k]
      have he1 : 2 * (k + 1) + 1 = s := by omega
      have he2 : 2 * (k + 2) - 1 = s := by omega
      rw [he1, he2, sq]
    have hS : svSoddTrunc (k + 1) =
        svSoddTrunc k + (PowerSeries.X : ℤ⟦X⟧) ^ s * (svInvOneSubXPow s) ^ 2 :=
      Finset.sum_range_succ _ k
    rw [svFermionSpecD2Trunc_succ, ih, hS, hstep]
    have hsq : (svInvOneSubXPow s) ^ 2 * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ s) ^ 2 = 1 := by
      rw [← mul_pow, mul_comm, hinv, one_pow]
    calc (1 - PowerSeries.X ^ s) ^ 2 * (-2 * svSoddTrunc k * svFermionSpecTrunc 2 k) -
          2 * PowerSeries.X ^ s * svFermionSpecTrunc 2 k
        = -2 * svSoddTrunc k * ((1 - PowerSeries.X ^ s) ^ 2 * svFermionSpecTrunc 2 k) -
          2 * PowerSeries.X ^ s * 1 * svFermionSpecTrunc 2 k := by ring
      _ = -2 * svSoddTrunc k * ((1 - PowerSeries.X ^ s) ^ 2 * svFermionSpecTrunc 2 k) -
          2 * PowerSeries.X ^ s *
            ((svInvOneSubXPow s) ^ 2 * (1 - PowerSeries.X ^ s) ^ 2) *
            svFermionSpecTrunc 2 k := by rw [hsq]
      _ = -2 * (svSoddTrunc k + PowerSeries.X ^ s * (svInvOneSubXPow s) ^ 2) *
            ((1 - PowerSeries.X ^ s) ^ 2 * svFermionSpecTrunc 2 k) := by ring

private theorem coeff_svSoddTrunc_eq {k j : ℕ} (hjk : j ≤ k) :
    (svSoddTrunc k).coeff j = svSoddSeries.coeff j := by
  have hterm : ∀ m : ℕ, 1 ≤ m →
      ((PowerSeries.X : ℤ⟦X⟧) ^ m * (svInvOneSubXPow m) ^ 2).coeff j =
        if m ∣ j ∧ 1 ≤ j then ((j / m : ℕ) : ℤ) else 0 := by
    intro m hm
    rw [svInvOneSubXPow_def, ← svSubPow_pow hm, mul_comm, PowerSeries.coeff_mul_X_pow']
    have hsq : ∀ t : ℕ, (svInvOneSubX ^ 2).coeff t = (t : ℤ) + 1 := fun t ↦ by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [coeff_svInvOneSubX]
    by_cases hmj : m ≤ j
    · simp only [hmj, ↓reduceIte, coeff_svSubPow, hsq]
      by_cases hd : m ∣ j
      · have hdm : m ∣ (j - m) := Nat.dvd_sub hd (dvd_refl m)
        have hpos : 1 ≤ j := by omega
        simp only [hdm, hd, hpos, and_self, ↓reduceIte]
        obtain ⟨q, rfl⟩ := hd
        rcases Nat.eq_zero_or_pos q with rfl | hq1
        · simp at hpos
        have hsub : m * q - m = m * (q - 1) := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.mul_succ]
        rw [hsub, Nat.mul_div_cancel_left _ (by omega : 0 < m),
          Nat.mul_div_cancel_left _ (by omega : 0 < m)]
        omega
      · have hnd : ¬ m ∣ (j - m) := fun h ↦ hd (by
          obtain ⟨q, hq⟩ := h
          exact ⟨q + 1, by rw [Nat.mul_add, mul_one, ← hq]; omega⟩)
        simp [hd, hnd]
    · simp only [hmj, ↓reduceIte]
      split_ifs with h
      · exfalso; have := Nat.le_of_dvd (by omega) h.1; omega
      · rfl
  rw [svSoddTrunc, map_sum, coeff_svSoddSeries]
  have hrew : ∀ r ∈ Finset.range k,
      ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * (svInvOneSubXPow (2 * r + 3)) ^ 2).coeff j =
        if (2 * r + 3) ∣ j ∧ 1 ≤ j then ((j / (2 * r + 3) : ℕ) : ℤ) else 0 :=
    fun r _ ↦ hterm (2 * r + 3) (by omega)
  rw [Finset.sum_congr rfl hrew]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · rw [← Finset.sum_filter]
    refine Finset.sum_of_injOn (fun r ↦ 2 * r + 3)
      (fun r₁ _ r₂ _ h ↦ by dsimp only at h; omega)
      (fun r hr ↦ ?_) (fun d hd hnot ↦ ?_) (fun r _ ↦ rfl)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hr.2.1, hj0⟩, by dsimp only; omega, by dsimp only; omega⟩
    · exfalso; apply hnot
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have hdle : d ≤ j := Nat.le_of_dvd (by omega) hd.1.1
      refine ⟨(d - 3) / 2, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [show 2 * ((d - 3) / 2) + 3 = d by omega]; exact hd.1.1, by omega⟩

/-- Exact second-moment identity: $D_2(X) = -2 S_{\mathrm{odd}}(X) A(X)$. -/
theorem svSeriesD2_eq : svSeriesD2 = -2 * svSoddSeries * svSeriesA := by
  have hF : svFermionSpecD2 = -2 * svSoddSeries * svFermionSpec 2 := by
    ext j
    rw [coeff_svFermionSpecD2_eq_trunc (le_refl j), svFermionSpecD2Trunc_eq j,
      show (-2 : ℤ⟦X⟧) * svSoddTrunc j * svFermionSpecTrunc 2 j =
        PowerSeries.C (-2 : ℤ) * (svSoddTrunc j * svFermionSpecTrunc 2 j) by simp; ring,
      show (-2 : ℤ⟦X⟧) * svSoddSeries * svFermionSpec 2 =
        PowerSeries.C (-2 : ℤ) * (svSoddSeries * svFermionSpec 2) by simp; ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    congr 1
    exact coeff_mul_eq_of_coeff_eq (fun m hm ↦ coeff_svSoddTrunc_eq hm)
      (fun m hm ↦ (coeff_svFermionSpec_eq_trunc hm).symm)
  change svSeriesMoment 2 2 = _
  rw [svSeriesMoment, show svFermionSpecMoment 2 2 = svFermionSpecD2 from rfl,
    hF, svSeriesA_def, svSeriesAN_def]
  ring

/-- Sign-flipped second-moment identity: $D_2(-X) = -2 S_{\mathrm{odd}}(-X) A(-X)$. -/
theorem svSeriesD2neg_eq : svSeriesD2neg = -2 * svNegX svSoddSeries * svSeriesAneg := by
  have h := congrArg svNegX svSeriesD2_eq
  have h2 : svNegX (-2 : ℤ⟦X⟧) = -2 := by
    ext n
    rw [coeff_svNegX, show (-2 : ℤ⟦X⟧) = PowerSeries.C (-2 : ℤ) by simp, PowerSeries.coeff_C]
    split_ifs with hn <;> simp [hn]
  rw [svNegX_mul, svNegX_mul, h2] at h
  exact h

/-! ### 2. Cusp-$1/2$ Specialization and General Product Identities -/

/-- Truncated cusp-$1/2$ fermion specialization (even $2 n + d = 2 j$). -/
noncomputable def svFermionSpecHalfTrunc (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun j ↦
    ∑ n ∈ Finset.range (2 * j + 1),
      (-1 : ℤ) ^ (j + n) * superVirasoroFermionCoeff k n (2 * ((j : ℤ) - (n : ℤ)))

@[simp] theorem coeff_svFermionSpecHalfTrunc (k j : ℕ) :
    (svFermionSpecHalfTrunc k).coeff j =
      ∑ n ∈ Finset.range (2 * j + 1),
        (-1 : ℤ) ^ (j + n) * superVirasoroFermionCoeff k n (2 * ((j : ℤ) - (n : ℤ))) :=
  PowerSeries.coeff_mk j _

/-- Stabilized cusp-$1/2$ fermion specialization. -/
noncomputable def svFermionSpecHalf : ℤ⟦X⟧ :=
  PowerSeries.mk fun j ↦
    ∑ n ∈ Finset.range (2 * j + 1),
      (-1 : ℤ) ^ (j + n) * superVirasoroFermionCoeff n n (2 * ((j : ℤ) - (n : ℤ)))

@[simp] theorem coeff_svFermionSpecHalf (j : ℕ) :
    svFermionSpecHalf.coeff j =
      ∑ n ∈ Finset.range (2 * j + 1),
        (-1 : ℤ) ^ (j + n) * superVirasoroFermionCoeff n n (2 * ((j : ℤ) - (n : ℤ))) :=
  PowerSeries.coeff_mk j _

/-- Stabilization of `svFermionSpecHalf` against `svFermionSpecHalfTrunc k` for `2 * j ≤ k`. -/
theorem coeff_svFermionSpecHalf_eq_trunc {k j : ℕ} (hjk : 2 * j ≤ k) :
    svFermionSpecHalf.coeff j = (svFermionSpecHalfTrunc k).coeff j := by
  rw [coeff_svFermionSpecHalf, coeff_svFermionSpecHalfTrunc]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  congr 1
  exact (superVirasoroFermionCoeff_eq_of_le (by omega) _).symm

/-- Cusp-$1/2$ specialized vacuum series $A_h(q) = P(q)^2 F_{\mathrm{half}}(q)$. -/
noncomputable def svSeriesAh : ℤ⟦X⟧ := svPartSeries ^ 2 * svFermionSpecHalf

/-- Vacuum-coefficient expansion of `svSeriesAh` at index `0`. -/
theorem coeff_svSeriesAh (j : ℕ) :
    svSeriesAh.coeff j = ∑ n ∈ Finset.range (2 * j + 1),
      (-1 : ℤ) ^ (j + n) * superVirasoroVacuumCoeff 0 n (2 * ((j : ℤ) - (n : ℤ))) := by
  set g : ℕ → ℕ → ℤ := fun r s ↦
    (svPartSeries ^ 2).coeff r *
      ((-1 : ℤ) ^ (j + (r + s)) *
        superVirasoroFermionCoeff s s (2 * ((j : ℤ) - ((r + s : ℕ) : ℤ))))
  have hg_zero : ∀ r s, 2 * j < 2 * r + s → g r s = 0 := fun r s hgt ↦ by
    dsimp only [g]
    have hlt : s < (2 * ((j : ℤ) - ((r + s : ℕ) : ℤ))).natAbs := by omega
    rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs s s _ hlt, mul_zero, mul_zero]
  have hLHS : svSeriesAh.coeff j =
      ∑ r ∈ Finset.range (2 * j + 1), ∑ s ∈ Finset.range (2 * j + 1), g r s := by
    rw [svSeriesAh, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_svFermionSpecHalf]
    have hrew : ∀ r ∈ Finset.range (j + 1),
        (svPartSeries ^ 2).coeff r *
          ∑ s ∈ Finset.range (2 * (j - r) + 1),
            (-1 : ℤ) ^ ((j - r) + s) *
              superVirasoroFermionCoeff s s (2 * (((j - r : ℕ) : ℤ) - (s : ℤ))) =
        ∑ s ∈ Finset.range (2 * j + 1), g r s := fun r hr ↦ by
      rw [Finset.mem_range] at hr; rw [Finset.mul_sum]
      refine (Finset.sum_subset (Finset.range_mono (by omega : 2 * (j - r) + 1 ≤ 2 * j + 1))
        (fun s _ hs ↦ by
          rw [Finset.mem_range] at hs
          rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs s s _ (by omega), mul_zero,
            mul_zero])).trans (Finset.sum_congr rfl fun s _ ↦ ?_)
      dsimp only [g]
      have hsgn : (-1 : ℤ) ^ (j - r + s) = (-1 : ℤ) ^ (j + (r + s)) := by
        rw [show j + (r + s) = (j - r + s) + 2 * r by omega, pow_add (-1 : ℤ) (j - r + s),
          Even.neg_one_pow (⟨r, by omega⟩ : Even (2 * r)), mul_one]
      rw [hsgn, show 2 * (((j - r : ℕ) : ℤ) - (s : ℤ)) =
        2 * ((j : ℤ) - ((r + s : ℕ) : ℤ)) by omega]
    rw [Finset.sum_congr rfl hrew]
    exact Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦
      Finset.sum_eq_zero fun s _ ↦ hg_zero r s (by rw [Finset.mem_range] at hr; omega)
  have hRHS : (∑ n ∈ Finset.range (2 * j + 1),
      (-1 : ℤ) ^ (j + n) * superVirasoroVacuumCoeff 0 n (2 * ((j : ℤ) - (n : ℤ)))) =
      ∑ r ∈ Finset.range (2 * j + 1), ∑ s ∈ Finset.range (2 * j + 1), g r s := by
    have hrew : ∀ n ∈ Finset.range (2 * j + 1),
        (-1 : ℤ) ^ (j + n) * superVirasoroVacuumCoeff 0 n (2 * ((j : ℤ) - (n : ℤ))) =
          ∑ r ∈ Finset.range (n + 1), g r (n - r) := fun n _ ↦ by
      rw [superVirasoroVacuumCoeff_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr; rw [← coeff_svPartSeries_sq]; dsimp only [g]
      rw [show r + (n - r) = n by omega, Nat.cast_zero, add_zero]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_of_injOn (fun p ↦ ⟨p.2, p.1 - p.2⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun p hp ↦ ?_) (fun q hq hnot ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst h
      have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by simpa [h2] using eq_of_heq (Sigma.mk.inj h).2
      exact Sigma.ext (by omega) (heq_of_eq h2)
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · simp only [Finset.mem_sigma, Finset.mem_range] at hq
      have hgt : 2 * j < q.1 + q.2 := by
        by_contra hle; apply hnot
        refine ⟨⟨q.1 + q.2, q.1⟩, ?_, by simp⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      exact hg_zero q.1 q.2 (by omega)
  rw [hLHS, hRHS]

/-- Arbitrary-index vacuum-coefficient expansion of `svSeriesAh`. -/
theorem coeff_svSeriesAh_index (m j : ℕ) :
    svSeriesAh.coeff j = ∑ n ∈ Finset.range (2 * j + 1),
      (-1 : ℤ) ^ (j + n) * superVirasoroVacuumCoeff m n (2 * ((j : ℤ) - (n : ℤ)) - (m : ℤ)) := by
  rw [coeff_svSeriesAh]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [superVirasoroVacuumCoeff_eq_zero_left m]
  simp [sub_add_cancel]

/-- Arbitrary-index vanishing of odd half-integer sums at cusp $1/2$ by elliptic symmetry. -/
theorem sum_odd_svVacuumCoeff_half_eq_zero_index (m j : ℕ) :
    (∑ n ∈ Finset.range (2 * j + 2),
      (-1 : ℤ) ^ (j + n) *
        superVirasoroVacuumCoeff m n (2 * ((j : ℤ) - (n : ℤ)) + 1 - (m : ℤ))) = 0 := by
  set S : ℤ := ∑ n ∈ Finset.range (2 * j + 2),
    (-1 : ℤ) ^ (j + n) *
      superVirasoroVacuumCoeff m n (2 * ((j : ℤ) - (n : ℤ)) + 1 - (m : ℤ))
  have hneg : S = -S := by
    dsimp only [S]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    set n' := 2 * j + 1 - n
    have hpar : (-1 : ℤ) ^ (j + n') = -((-1 : ℤ) ^ (j + n)) := by
      have : (j + n') + (j + n) = 2 * (2 * j) + 1 := by omega
      have hprod : (-1 : ℤ) ^ (j + n') * (-1 : ℤ) ^ (j + n) = -1 := by
        rw [← pow_add, this, pow_succ,
          Even.neg_one_pow (⟨2 * j, by omega⟩ : Even (2 * (2 * j)))]
        ring
      rcases Nat.even_or_odd (j + n) with hev | hodd
      · rw [hev.neg_one_pow] at hprod ⊢; linarith
      · rw [hodd.neg_one_pow] at hprod ⊢; linarith
    have hsym : superVirasoroVacuumCoeff m n' (2 * ((j : ℤ) - (n' : ℤ)) + 1 - (m : ℤ)) =
        superVirasoroVacuumCoeff m n (2 * ((j : ℤ) - (n : ℤ)) + 1 - (m : ℤ)) := by
      have h := superVirasoroVacuumCoeff_symm m n
        (d := -(2 * ((j : ℤ) - (n : ℤ)) + 1)) (by omega)
      have hto : ((n : ℤ) - -(2 * ((j : ℤ) - (n : ℤ)) + 1)).toNat = n' := by omega
      have hl : -(m : ℤ) - -(2 * ((j : ℤ) - (n : ℤ)) + 1) =
          2 * ((j : ℤ) - (n : ℤ)) + 1 - (m : ℤ) := by ring
      have hr : -(m : ℤ) + -(2 * ((j : ℤ) - (n : ℤ)) + 1) =
          2 * ((j : ℤ) - (n' : ℤ)) + 1 - (m : ℤ) := by omega
      rw [hto, hl, hr] at h
      exact h.symm
    have hn' : 2 * j + 2 - 1 - n = n' := by omega
    rw [hn', hpar, hsym]; ring
  linarith

/-- Odd half-integer coefficients vanish identically at cusp $1/2$ by elliptic symmetry. -/
theorem sum_odd_svVacuumCoeff_half_eq_zero (j : ℕ) :
    (∑ n ∈ Finset.range (2 * j + 2),
      (-1 : ℤ) ^ (j + n) *
        superVirasoroVacuumCoeff 0 n (2 * ((j : ℤ) - (n : ℤ)) + 1)) = 0 := by
  simpa only [Nat.cast_zero, sub_zero] using sum_odd_svVacuumCoeff_half_eq_zero_index 0 j

private theorem svFermionSpecHalfTrunc_zero :
    svFermionSpecHalfTrunc 0 = 1 - PowerSeries.X := by
  ext j
  rw [coeff_svFermionSpecHalfTrunc, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
  by_cases hj0 : j = 0
  · subst hj0; simp [superVirasoroFermionCoeff_zero]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [hj0, ↓reduceIte, zero_sub, Finset.sum_range_succ, Finset.sum_range_zero,
        superVirasoroFermionCoeff_zero]
      norm_num
    · simp only [hj0, hj1, ↓reduceIte, sub_self]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      simp only [superVirasoroFermionCoeff_zero]
      split_ifs with h1 h2 h3
      · subst h2; omega
      · subst h3; omega
      · ring
      · ring

private theorem svFermionSpecHalfTrunc_succ (k : ℕ) :
    svFermionSpecHalfTrunc (k + 1) =
      (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 3)) * svFermionSpecHalfTrunc k := by
  set s := 2 * k + 3
  ext j
  rw [coeff_svFermionSpecHalfTrunc, add_mul, one_mul, map_add,
    mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ s), PowerSeries.coeff_mul_X_pow',
    coeff_svFermionSpecHalfTrunc]
  have hrew : ∀ n ∈ Finset.range (2 * j + 1),
      (-1 : ℤ) ^ (j + n) * superVirasoroFermionCoeff (k + 1) n (2 * ((j : ℤ) - (n : ℤ))) =
      (-1 : ℤ) ^ (j + n) * superVirasoroFermionCoeff k n (2 * ((j : ℤ) - (n : ℤ))) -
      (if k + 1 ≤ n then (-1 : ℤ) ^ (j + n) *
        superVirasoroFermionCoeff k (n - (k + 1)) (2 * ((j : ℤ) - (n : ℤ)) - 1) else 0) -
      (if k + 2 ≤ n then (-1 : ℤ) ^ (j + n) *
        superVirasoroFermionCoeff k (n - (k + 2)) (2 * ((j : ℤ) - (n : ℤ)) + 1) else 0) +
      (if s ≤ n then (-1 : ℤ) ^ (j + n) *
        superVirasoroFermionCoeff k (n - s) (2 * ((j : ℤ) - (n : ℤ))) else 0) := by
    intro n _
    rw [superVirasoroFermionCoeff_succ]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  have hcancel : (∑ n ∈ Finset.range (2 * j + 1),
      if k + 1 ≤ n then (-1 : ℤ) ^ (j + n) *
        superVirasoroFermionCoeff k (n - (k + 1)) (2 * ((j : ℤ) - (n : ℤ)) - 1) else 0) +
      (∑ n ∈ Finset.range (2 * j + 1),
      if k + 2 ≤ n then (-1 : ℤ) ^ (j + n) *
        superVirasoroFermionCoeff k (n - (k + 2))
          (2 * ((j : ℤ) - (n : ℤ)) + 1) else 0) = 0 := by
    have hshift : ∀ a : ℕ, ∀ b : ℤ,
        0 ≤ 2 * (a : ℤ) - b → (a : ℤ) ≤ 2 * (a : ℤ) - b →
        (∑ n ∈ Finset.range (2 * j + 1),
          if a ≤ n then (-1 : ℤ) ^ (j + n) *
            superVirasoroFermionCoeff k (n - a) (2 * ((j : ℤ) - (n : ℤ)) + b) else 0) =
        ∑ m ∈ Finset.range (2 * j + 1),
          (-1 : ℤ) ^ (j + m + a) *
            superVirasoroFermionCoeff k m (2 * ((j : ℤ) - ((m + a : ℕ) : ℤ)) + b) := by
      intro a b h0 ha
      have hsub : (∑ m ∈ Finset.range (2 * j + 1 - a),
            (-1 : ℤ) ^ (j + m + a) *
              superVirasoroFermionCoeff k m (2 * ((j : ℤ) - ((m + a : ℕ) : ℤ)) + b)) =
          ∑ m ∈ Finset.range (2 * j + 1),
            (-1 : ℤ) ^ (j + m + a) *
              superVirasoroFermionCoeff k m (2 * ((j : ℤ) - ((m + a : ℕ) : ℤ)) + b) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hmnot ↦ ?_
        rw [Finset.mem_range] at hmnot
        have hlt : m < (2 * ((j : ℤ) - ((m + a : ℕ) : ℤ)) + b).natAbs := by omega
        rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k m _ hlt, mul_zero]
      rw [← hsub]
      symm
      refine Finset.sum_of_injOn (fun m ↦ m + a)
        (fun m₁ _ m₂ _ h ↦ by dsimp only at h; omega)
        (fun m hm ↦ ?_) (fun n hn hnot ↦ ?_) (fun m _ ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_range] at hm ⊢; dsimp only; omega
      · rw [Finset.mem_range] at hn
        split_ifs with hle
        · exfalso; apply hnot
          exact ⟨n - a, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            by dsimp only; omega⟩
        · rfl
      · have hle : a ≤ m + a := Nat.le_add_left a m
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel, add_assoc]
    have h1 := hshift (k + 1) (-1) (by omega) (by omega)
    have h2 := hshift (k + 2) 1 (by omega) (by omega)
    have h1' : (∑ n ∈ Finset.range (2 * j + 1),
        if k + 1 ≤ n then (-1 : ℤ) ^ (j + n) *
          superVirasoroFermionCoeff k (n - (k + 1)) (2 * ((j : ℤ) - (n : ℤ)) - 1) else 0) =
        ∑ m ∈ Finset.range (2 * j + 1),
          (-1 : ℤ) ^ (j + m + (k + 1)) *
            superVirasoroFermionCoeff k m (2 * ((j : ℤ) - ((m + (k + 1) : ℕ) : ℤ)) - 1) := by
      simpa [sub_eq_add_neg] using h1
    rw [h1', h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hd : 2 * ((j : ℤ) - ((m + (k + 2) : ℕ) : ℤ)) + 1 =
        2 * ((j : ℤ) - ((m + (k + 1) : ℕ) : ℤ)) - 1 := by omega
    have hsgn : (-1 : ℤ) ^ (j + m + (k + 2)) = -((-1 : ℤ) ^ (j + m + (k + 1))) := by
      rw [show j + m + (k + 2) = (j + m + (k + 1)) + 1 from by omega, pow_succ]; ring
    rw [hd, hsgn]; ring
  have hlast : (∑ n ∈ Finset.range (2 * j + 1),
      if s ≤ n then (-1 : ℤ) ^ (j + n) *
        superVirasoroFermionCoeff k (n - s) (2 * ((j : ℤ) - (n : ℤ))) else 0) =
      if s ≤ j then (svFermionSpecHalfTrunc k).coeff (j - s) else 0 := by
    by_cases hsj : s ≤ j
    · simp only [hsj, ↓reduceIte, coeff_svFermionSpecHalfTrunc]
      symm
      refine Finset.sum_of_injOn (fun m ↦ m + s)
        (fun m₁ _ m₂ _ h ↦ by dsimp only at h; omega)
        (fun m hm ↦ ?_) (fun n hn hnot ↦ ?_) (fun m _ ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_range] at hm ⊢; dsimp only; omega
      · rw [Finset.mem_range] at hn
        split_ifs with hle
        · have hgt : 2 * (j - s) < n - s := by
            by_contra hle2; apply hnot
            exact ⟨n - s, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
              by dsimp only; omega⟩
          rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k (n - s) _ (by omega), mul_zero]
        · rfl
      · have hle : s ≤ m + s := Nat.le_add_left s m
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
        have hsgn : (-1 : ℤ) ^ (j - s + m) = (-1 : ℤ) ^ (j + (m + s)) := by
          have : j + (m + s) = (j - s + m) + 2 * s := by omega
          symm
          rw [this, pow_add, Even.neg_one_pow (⟨s, by omega⟩ : Even (2 * s)), mul_one]
        have hd : 2 * (((j - s : ℕ) : ℤ) - (m : ℤ)) =
            2 * ((j : ℤ) - ((m + s : ℕ) : ℤ)) := by omega
        rw [hsgn, hd]
    · simp only [hsj, ↓reduceIte]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      split_ifs with hle
      · rw [superVirasoroFermionCoeff_eq_zero_of_lt_natAbs k (n - s) _ (by omega), mul_zero]
      · rfl
  linarith

private theorem svFermionSpecHalfTrunc_eq_prod (k : ℕ) :
    svFermionSpecHalfTrunc k = (1 - PowerSeries.X) *
      ∏ r ∈ Finset.range k, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) := by
  induction k with
  | zero => simp [svFermionSpecHalfTrunc_zero]
  | succ k ih =>
    rw [svFermionSpecHalfTrunc_succ, ih, Finset.prod_range_succ]; ring

/-- Fundamental cusp-$1/2$ fermion identity:
$(1 + X) \varphi(X^2) F_{\mathrm{half}}(X) = (1 - X) \varphi(-X)$. -/
theorem one_add_X_mul_svSubPow_two_mul_svFermionSpecHalf :
    (1 + PowerSeries.X) * svSubPow 2 svPhiSeries * svFermionSpecHalf =
      (1 - PowerSeries.X) * svNegX svPhiSeries := by
  ext n
  set N := 2 * n + 1
  set P_even : ℤ⟦X⟧ :=
    ∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))
  set P_odd_p : ℤ⟦X⟧ :=
    ∏ r ∈ Finset.range N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 1))
  set P_all_n : ℤ⟦X⟧ := svNegX
    (∏ j ∈ Finset.range (2 * N), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1)))
  have hsplit : P_all_n = P_odd_p * P_even := by
    dsimp only [P_all_n]
    rw [prod_range_two_mul_one_sub_X_pow N, svNegX_mul, svNegX_prod, svNegX_prod]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [svNegX_sub, svNegX_one, svNegX_X_pow,
        show (-1 : ℤ) ^ (2 * r + 1) = -1 from Odd.neg_one_pow ⟨r, rfl⟩]
      simp [sub_neg_eq_add]
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [svNegX_sub, svNegX_one, svNegX_X_pow,
        show (-1 : ℤ) ^ (2 * (r + 1)) = 1 from Even.neg_one_pow ⟨r + 1, by omega⟩]
      simp
  have hPeven_eq : ∀ k ≤ n,
      (svSubPow 2 svPhiSeries).coeff k = P_even.coeff k := fun k hk ↦ by
    have hsub : P_even = svSubPow 2
        (∏ r ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))) := by
      rw [svSubPow_prod (by omega : 1 ≤ 2)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [svSubPow_sub, svSubPow_one 2 (by omega), svSubPow_X_pow (by omega)]
    rw [hsub, coeff_svSubPow, coeff_svSubPow]
    split_ifs with h2
    · exact coeff_svPhiSeries_eq_prod (by omega)
    · rfl
  have hPall_eq : ∀ k ≤ n, (svNegX svPhiSeries).coeff k = P_all_n.coeff k := fun k hk ↦ by
    dsimp only [P_all_n]
    rw [coeff_svNegX, coeff_svNegX, coeff_svPhiSeries_eq_prod (N := 2 * N) (by omega)]
  have hF_trunc : ∀ k ≤ n,
      svFermionSpecHalf.coeff k = (svFermionSpecHalfTrunc (2 * n)).coeff k :=
    fun k hk ↦ coeff_svFermionSpecHalf_eq_trunc (by omega)
  have hPodd : (1 + PowerSeries.X) * svFermionSpecHalfTrunc (2 * n) =
      (1 - PowerSeries.X) * P_odd_p := by
    rw [svFermionSpecHalfTrunc_eq_prod]
    have h1 : P_odd_p = (1 + PowerSeries.X) *
        ∏ r ∈ Finset.range (2 * n), (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) := by
      dsimp only [P_odd_p, N]
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      simp
    rw [h1]; ring
  have hL : ((1 + PowerSeries.X) * svSubPow 2 svPhiSeries * svFermionSpecHalf).coeff n =
      ((1 + PowerSeries.X) * P_even * svFermionSpecHalfTrunc (2 * n)).coeff n := by
    refine coeff_mul_eq_of_coeff_eq (fun k hk ↦ ?_) hF_trunc
    exact coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl) (fun m hm ↦ hPeven_eq m (by omega))
  have hR : ((1 - PowerSeries.X) * svNegX svPhiSeries).coeff n =
      ((1 - PowerSeries.X) * P_all_n).coeff n :=
    coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl) hPall_eq
  rw [hL, hR, hsplit]
  have hpoly : (1 + PowerSeries.X) * P_even * svFermionSpecHalfTrunc (2 * n) =
      (1 - PowerSeries.X) * (P_odd_p * P_even) := by
    calc (1 + PowerSeries.X) * P_even * svFermionSpecHalfTrunc (2 * n)
        = P_even * ((1 + PowerSeries.X) * svFermionSpecHalfTrunc (2 * n)) := by ring
      _ = P_even * ((1 - PowerSeries.X) * P_odd_p) := by rw [hPodd]
      _ = (1 - PowerSeries.X) * (P_odd_p * P_even) := by ring
  rw [hpoly]

/-- Cusp-$1/2$ vacuum product identity:
$(1 + X) \varphi(X)^3 \varphi(X^4) A_h(X) = (1 - X) \varphi(X^2)^2$. -/
theorem one_add_X_mul_svPhiSeries_cube_mul_svSeriesAh :
    (1 + PowerSeries.X) * svPhiSeries ^ 3 * svSubPow 4 svPhiSeries * svSeriesAh =
      (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 2 := by
  have h1 := svPhiSeries_mul_svPartSeries
  have h2 := svSubPow_svPhiSeries_mul_svPartSeries (k := 2) (by omega)
  calc (1 + PowerSeries.X) * svPhiSeries ^ 3 * svSubPow 4 svPhiSeries * svSeriesAh
      = (svSubPow 2 svPhiSeries * svSubPow 2 svPartSeries) *
          ((1 + PowerSeries.X) * svPhiSeries ^ 3 * svSubPow 4 svPhiSeries *
            (svPartSeries ^ 2 * svFermionSpecHalf)) := by
          rw [svSeriesAh, h2, one_mul]
    _ = svSubPow 2 svPartSeries * svPhiSeries * (svPhiSeries * svPartSeries) ^ 2 *
          svSubPow 4 svPhiSeries *
          ((1 + PowerSeries.X) * svSubPow 2 svPhiSeries * svFermionSpecHalf) := by ring
    _ = svSubPow 2 svPartSeries * svPhiSeries * svSubPow 4 svPhiSeries *
          ((1 - PowerSeries.X) * svNegX svPhiSeries) := by
          rw [h1, one_pow, mul_one, one_add_X_mul_svSubPow_two_mul_svFermionSpecHalf]
    _ = (1 - PowerSeries.X) * svSubPow 2 svPartSeries *
          (svPhiSeries * svSubPow 4 svPhiSeries * svNegX svPhiSeries) := by ring
    _ = (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries * svSubPow 2 svPartSeries) *
          (svSubPow 2 svPhiSeries) ^ 2 := by
          rw [svPhiSeries_mul_svSubPow_four_mul_svNegX]; ring
    _ = (1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 2 := by rw [h2, mul_one]

/-- Inverted cusp-$1/2$ vacuum product identity:
$\varphi(X)^3 \varphi(X^4) A_h(X) = \frac{1 - X}{1 + X} \varphi(X^2)^2$. -/
theorem svPhiSeries_cube_mul_svSubPow_four_mul_svSeriesAh :
    svPhiSeries ^ 3 * svSubPow 4 svPhiSeries * svSeriesAh =
      (1 - PowerSeries.X) * svInvOneAddX * (svSubPow 2 svPhiSeries) ^ 2 := by
  calc svPhiSeries ^ 3 * svSubPow 4 svPhiSeries * svSeriesAh
      = (svInvOneAddX * (1 + PowerSeries.X)) *
          (svPhiSeries ^ 3 * svSubPow 4 svPhiSeries * svSeriesAh) := by
          rw [svInvOneAddX_mul_one_add_X, one_mul]
    _ = svInvOneAddX *
          ((1 + PowerSeries.X) * svPhiSeries ^ 3 * svSubPow 4 svPhiSeries * svSeriesAh) := by
          ring
    _ = svInvOneAddX * ((1 - PowerSeries.X) * (svSubPow 2 svPhiSeries) ^ 2) := by
          rw [one_add_X_mul_svPhiSeries_cube_mul_svSeriesAh]
    _ = (1 - PowerSeries.X) * svInvOneAddX * (svSubPow 2 svPhiSeries) ^ 2 := by ring

section LevelFourCuspHalfObstruction

/-- Level-$4$ cusp-$1/2$ obstruction series (level-$4$ specialization)
$P_{4h}(q) = \varphi(q)^6 \varphi(q^4)^2 P(q^2)^4 A_h(q)$. -/
noncomputable def svSeriesP4h : ℤ⟦X⟧ :=
  svPhiSeries ^ 6 * (svSubPow 4 svPhiSeries) ^ 2 * (svSubPow 2 svPartSeries) ^ 4 * svSeriesAh

/-- Unfolding identity for `svSeriesP4h`. -/
theorem svSeriesP4h_def :
    svSeriesP4h =
      svPhiSeries ^ 6 * (svSubPow 4 svPhiSeries) ^ 2 *
        (svSubPow 2 svPartSeries) ^ 4 * svSeriesAh := by rfl

/-- Closed-form cusp-$1/2$ identity (level-$4$ specialization):
$P_{4h}(X) = \frac{1 - X}{1 + X} \varphi(X)^3 \varphi(X^4) P(X^2)^2$. -/
theorem svSeriesP4h_eq :
    svSeriesP4h = (1 - PowerSeries.X) * svInvOneAddX *
      svPhiSeries ^ 3 * svSubPow 4 svPhiSeries * (svSubPow 2 svPartSeries) ^ 2 := by
  have h2 := svSubPow_svPhiSeries_mul_svPartSeries (k := 2) (by omega)
  calc svSeriesP4h
      = svPhiSeries ^ 3 * svSubPow 4 svPhiSeries * (svSubPow 2 svPartSeries) ^ 4 *
          (svPhiSeries ^ 3 * svSubPow 4 svPhiSeries * svSeriesAh) := by
          rw [svSeriesP4h]; ring
    _ = svPhiSeries ^ 3 * svSubPow 4 svPhiSeries * (svSubPow 2 svPartSeries) ^ 4 *
          ((1 - PowerSeries.X) * svInvOneAddX * (svSubPow 2 svPhiSeries) ^ 2) := by
          rw [svPhiSeries_cube_mul_svSubPow_four_mul_svSeriesAh]
    _ = (1 - PowerSeries.X) * svInvOneAddX * svPhiSeries ^ 3 * svSubPow 4 svPhiSeries *
          (svSubPow 2 svPartSeries) ^ 2 *
          (svSubPow 2 svPhiSeries * svSubPow 2 svPartSeries) ^ 2 := by ring
    _ = (1 - PowerSeries.X) * svInvOneAddX * svPhiSeries ^ 3 * svSubPow 4 svPhiSeries *
          (svSubPow 2 svPartSeries) ^ 2 := by rw [h2, one_pow, mul_one]

end LevelFourCuspHalfObstruction

/-! ### 3. Formal Euler Operator and Log-Derivative Recurrence -/

/-- Euler derivative operator $D(f) = X f'(X)$ with $[X^n] D(f) = n \cdot [X^n] f$ over an
arbitrary semiring `R`. -/
noncomputable def svEulerOp {R : Type*} [Semiring R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n : R) * f.coeff n

@[simp] theorem coeff_svEulerOp {R : Type*} [Semiring R] (f : R⟦X⟧) (n : ℕ) :
    (svEulerOp f).coeff n = (n : R) * f.coeff n :=
  PowerSeries.coeff_mk n _

/-- The formal Euler operator annihilates `1`. -/
theorem svEulerOp_one {R : Type*} [Semiring R] : svEulerOp (1 : R⟦X⟧) = 0 := by
  ext n
  simp only [coeff_svEulerOp, PowerSeries.coeff_one, map_zero]
  split_ifs with h
  · subst h; simp
  · simp

/-- Additivity of the formal Euler operator. -/
theorem svEulerOp_add {R : Type*} [Semiring R] (f g : R⟦X⟧) :
    svEulerOp (f + g) = svEulerOp f + svEulerOp g := by
  ext n; simp [mul_add]

/-- Subtraction law for the formal Euler operator over any ring. -/
theorem svEulerOp_sub {R : Type*} [Ring R] (f g : R⟦X⟧) :
    svEulerOp (f - g) = svEulerOp f - svEulerOp g := by
  ext n; simp [mul_sub]

/-- Leibniz rule for the formal Euler operator over any commutative semiring. -/
theorem svEulerOp_mul {R : Type*} [CommSemiring R] (f g : R⟦X⟧) :
    svEulerOp (f * g) = svEulerOp f * g + f * svEulerOp g := by
  ext n
  rw [coeff_svEulerOp, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_svEulerOp, coeff_svEulerOp, ← hp, Nat.cast_add]; ring

/-- Action of the formal Euler operator on monomials `X ^ m`. -/
theorem svEulerOp_X_pow {R : Type*} [CommSemiring R] (m : ℕ) :
    svEulerOp ((PowerSeries.X : R⟦X⟧) ^ m) = PowerSeries.C (m : R) * PowerSeries.X ^ m := by
  ext n
  simp only [coeff_svEulerOp, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]
  split_ifs with h
  · subst h; simp
  · simp

private theorem svEulerOp_prod_log {ι : Type*} (s : Finset ι) (f h : ι → ℤ⟦X⟧)
    (hf : ∀ i ∈ s, svEulerOp (f i) = h i * f i) :
    svEulerOp (∏ i ∈ s, f i) = (∑ i ∈ s, h i) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [svEulerOp_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, svEulerOp_mul,
      hf a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    ring

/-- Inverse of $1 + X^k$ in $\mathbb{Z}\llbracket X \rrbracket$ for $k \ge 1$. -/
@[expose] noncomputable def svInvOneAddXPow (k : ℕ) : ℤ⟦X⟧ := svSubPow k svInvOneAddX

/-- Multiplicative inverse identity `(1 + X ^ k) * svInvOneAddXPow k = 1` for `k ≥ 1`. -/
theorem one_add_X_pow_mul_svInvOneAddXPow {k : ℕ} (hk : 1 ≤ k) :
    (1 + (PowerSeries.X : ℤ⟦X⟧) ^ k) * svInvOneAddXPow k = 1 := by
  have h := congrArg (svSubPow k) one_add_X_mul_svInvOneAddX
  rw [svSubPow_mul hk, svSubPow_add, svSubPow_one k hk,
    show (PowerSeries.X : ℤ⟦X⟧) = PowerSeries.X ^ 1 from (pow_one _).symm,
    svSubPow_X_pow hk, mul_one] at h
  exact h

/-- Log-derivative coefficients $c_A(d)$ of $A(-s)$:
$c_A(d) = 2(\sigma_1^{\mathrm{odd}}(d) - 1)$ for odd $d \ge 1$, and
$c_A(d) = 2\sigma_1^{\mathrm{even}}(d) - 2\sigma_1^{\mathrm{odd}}(d)$ for even $d \ge 2$. -/
@[expose] def svCA (d : ℕ) : ℤ :=
  if d = 0 then 0
  else if d % 2 = 1 then
    2 * ((∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 1), (u : ℤ)) - 1)
  else
    2 * (∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 0), (u : ℤ)) -
      2 * (∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 1), (u : ℤ))

/-- Log-derivative generating series $L_A(X) = \sum_{d \ge 1} c_A(d) X^d$. -/
noncomputable def svLogDerA : ℤ⟦X⟧ := PowerSeries.mk svCA

@[simp] theorem coeff_svLogDerA (d : ℕ) : svLogDerA.coeff d = svCA d :=
  PowerSeries.coeff_mk d _

/-- Nonnegativity of the logarithmic-derivative coefficients `svCA d`. -/
theorem svCA_nonneg (d : ℕ) : 0 ≤ svCA d := by
  rw [svCA]
  split_ifs with hd0 hodd
  · exact le_refl 0
  · have h1 : 1 ∈ d.divisors.filter (fun u ↦ u % 2 = 1) := by
      rw [Finset.mem_filter, Nat.mem_divisors]; exact ⟨⟨one_dvd d, hd0⟩, by omega⟩
    have hge : (1 : ℤ) ≤ ∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 1), (u : ℤ) :=
      Finset.single_le_sum (f := fun u : ℕ ↦ (u : ℤ)) (fun _ _ ↦ by positivity) h1
    linarith
  · have h2d : 2 ∣ d := by omega
    have hinj : (∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 1), (2 * (u : ℤ))) ≤
        ∑ v ∈ d.divisors.filter (fun v ↦ v % 2 = 0), (v : ℤ) := by
      have hmap : (∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 1), (2 * (u : ℤ))) =
          ∑ v ∈ (d.divisors.filter (fun u ↦ u % 2 = 1)).image (fun u : ℕ ↦ (2 * u : ℕ)),
            (v : ℤ) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun u _ ↦ by push_cast; ring
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_) (fun _ _ _ ↦ by positivity)
      rw [Finset.mem_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rw [Finset.mem_filter, Nat.mem_divisors] at hu ⊢
      refine ⟨⟨?_, hd0⟩, by omega⟩
      have hcop : Nat.Coprime 2 u := by
        rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hu.2
      exact hcop.mul_dvd_of_dvd_of_dvd h2d hu.1.1
    have hsum2 : (∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 1), (2 * (u : ℤ))) =
        2 * ∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 1), (u : ℤ) := by
      rw [Finset.mul_sum]
    have hnn : 0 ≤ ∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 1), (u : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith

private theorem svEulerOp_one_sub_X_pow_sq {m : ℕ} (hm : 1 ≤ m) :
    svEulerOp ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ m) ^ 2) =
      -(PowerSeries.C ((2 * m : ℕ) : ℤ) * PowerSeries.X ^ m * svInvOneSubXPow m) *
        (1 - PowerSeries.X ^ m) ^ 2 := by
  have h1 := one_sub_X_pow_mul_svInvOneSubXPow hm
  rw [sq, svEulerOp_mul, svEulerOp_sub, svEulerOp_one, zero_sub, svEulerOp_X_pow, ← sq]
  calc -(PowerSeries.C (m : ℤ) * PowerSeries.X ^ m) * (1 - PowerSeries.X ^ m) +
        (1 - PowerSeries.X ^ m) * -(PowerSeries.C (m : ℤ) * PowerSeries.X ^ m)
      = -(PowerSeries.C ((2 * m : ℕ) : ℤ) * PowerSeries.X ^ m) * (1 - PowerSeries.X ^ m) *
          ((1 - PowerSeries.X ^ m) * svInvOneSubXPow m) := by
        rw [h1, mul_one, Nat.cast_mul, map_mul]; simp; ring
    _ = -(PowerSeries.C ((2 * m : ℕ) : ℤ) * PowerSeries.X ^ m * svInvOneSubXPow m) *
          (1 - PowerSeries.X ^ m) ^ 2 := by ring

private theorem svEulerOp_one_add_X_pow_sq {m : ℕ} (hm : 1 ≤ m) :
    svEulerOp ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ m) ^ 2) =
      (PowerSeries.C ((2 * m : ℕ) : ℤ) * PowerSeries.X ^ m * svInvOneAddXPow m) *
        (1 + PowerSeries.X ^ m) ^ 2 := by
  have h1 := one_add_X_pow_mul_svInvOneAddXPow hm
  rw [sq, svEulerOp_mul, svEulerOp_add, svEulerOp_one, zero_add, svEulerOp_X_pow, ← sq]
  calc PowerSeries.C (m : ℤ) * PowerSeries.X ^ m * (1 + PowerSeries.X ^ m) +
        (1 + PowerSeries.X ^ m) * (PowerSeries.C (m : ℤ) * PowerSeries.X ^ m)
      = (PowerSeries.C ((2 * m : ℕ) : ℤ) * PowerSeries.X ^ m) * (1 + PowerSeries.X ^ m) *
          ((1 + PowerSeries.X ^ m) * svInvOneAddXPow m) := by
        rw [h1, mul_one, Nat.cast_mul, map_mul]; simp; ring
    _ = (PowerSeries.C ((2 * m : ℕ) : ℤ) * PowerSeries.X ^ m * svInvOneAddXPow m) *
          (1 + PowerSeries.X ^ m) ^ 2 := by ring

private theorem coeff_X_pow_mul_svInvOneSubXPow {m d : ℕ} (hm : 1 ≤ m) :
    ((PowerSeries.X : ℤ⟦X⟧) ^ m * svInvOneSubXPow m).coeff d =
      if m ∣ d ∧ 1 ≤ d then 1 else 0 := by
  rw [svInvOneSubXPow_def, mul_comm, PowerSeries.coeff_mul_X_pow']
  by_cases hmd : m ≤ d
  · simp only [hmd, ↓reduceIte, coeff_svSubPow, coeff_svInvOneSubX]
    by_cases hdv : m ∣ d
    · simp [hdv, Nat.dvd_sub hdv (dvd_refl m), (by omega : 1 ≤ d)]
    · have hnd : ¬ m ∣ (d - m) := fun ⟨q, hq⟩ ↦
        hdv ⟨q + 1, by rw [Nat.mul_add, mul_one, ← hq]; omega⟩
      simp [hdv, hnd]
  · simp only [hmd, ↓reduceIte]
    split_ifs with h
    · exfalso; have := Nat.le_of_dvd (by omega) h.1; omega
    · rfl

private theorem coeff_X_pow_mul_svInvOneAddXPow {m d : ℕ} (hm : 1 ≤ m) :
    ((PowerSeries.X : ℤ⟦X⟧) ^ m * svInvOneAddXPow m).coeff d =
      if m ∣ d ∧ 1 ≤ d then (-1 : ℤ) ^ (d / m - 1) else 0 := by
  rw [svInvOneAddXPow, mul_comm, PowerSeries.coeff_mul_X_pow']
  by_cases hmd : m ≤ d
  · simp only [hmd, ↓reduceIte, coeff_svSubPow, coeff_svInvOneAddX]
    by_cases hdv : m ∣ d
    · have hdm : m ∣ (d - m) := Nat.dvd_sub hdv (dvd_refl m)
      simp only [hdm, hdv, (by omega : 1 ≤ d), and_self, ↓reduceIte]
      obtain ⟨q, rfl⟩ := hdv
      rcases Nat.eq_zero_or_pos q with rfl | hq1
      · simp at hmd; omega
      · rw [show m * q - m = m * (q - 1) by cases q <;> simp [Nat.mul_succ],
          Nat.mul_div_cancel_left _ (by omega : 0 < m),
          Nat.mul_div_cancel_left _ (by omega : 0 < m)]
    · have hnd : ¬ m ∣ (d - m) := fun ⟨q, hq⟩ ↦
        hdv ⟨q + 1, by rw [Nat.mul_add, mul_one, ← hq]; omega⟩
      simp [hdv, hnd]
  · simp only [hmd, ↓reduceIte]
    split_ifs with h
    · exfalso; have := Nat.le_of_dvd (by omega) h.1; omega
    · rfl

/-- Exact logarithmic derivative identity $X \frac{d}{dX} A(-X) = L_A(X) A(-X)$. -/
theorem svEulerOp_svSeriesAneg : svEulerOp svSeriesAneg = svLogDerA * svSeriesAneg := by
  ext N
  set L : ℤ⟦X⟧ := (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) *
    ∏ r ∈ Finset.Ico 1 (N + 1), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1))) ^ 2
  set R : ℤ⟦X⟧ :=
    ∏ r ∈ Finset.range N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2
  set Linv : ℤ⟦X⟧ := svInvOneSubXPow 2 *
    ∏ r ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (r + 1))) ^ 2
  have hLinv : Linv * L = 1 := by
    dsimp only [Linv, L]
    have hprod : (∏ r ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (r + 1))) ^ 2) *
        (∏ r ∈ Finset.Ico 1 (N + 1),
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1))) ^ 2) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun r _ ↦ ?_
      rw [← mul_pow, mul_comm, one_sub_X_pow_mul_svInvOneSubXPow (by omega), one_pow]
    calc Linv * L
        = ((1 - PowerSeries.X ^ 2) * svInvOneSubXPow 2) *
          ((∏ r ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (r + 1))) ^ 2) *
            (∏ r ∈ Finset.Ico 1 (N + 1),
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1))) ^ 2)) := by ring
      _ = 1 := by rw [one_sub_X_pow_mul_svInvOneSubXPow (by omega), hprod, mul_one]
  have hLR : ∀ k ≤ N, (L * svSeriesAneg).coeff k = R.coeff k := by
    intro k hk
    have hbase : (svSubPow 2 svPhiSeries) ^ 2 * svSeriesAneg = svNegX (svFermionSpec 2) := by
      have hA : (svSubPow 2 svPhiSeries) ^ 2 * svSeriesA = svFermionSpec 2 := by
        rw [svSeriesA_def, svSeriesAN_def, ← mul_assoc, ← mul_pow,
          svSubPow_svPhiSeries_mul_svPartSeries (by omega : 1 ≤ 2), one_pow, one_mul]
      have h := congrArg svNegX hA
      rwa [svNegX_mul, svNegX_pow, svNegX_svSubPow_even ⟨1, rfl⟩] at h
    have hPeven : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * L =
        (∏ r ∈ Finset.range (N + 1),
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))) ^ 2 := by
      have hprod : (∏ r ∈ Finset.range (N + 1),
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))) =
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) *
            ∏ r ∈ Finset.Ico 1 (N + 1), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1))) := by
        rw [Finset.prod_range_succ', mul_comm]; congr 1
        refine Finset.prod_bij (fun r _ ↦ r + 1)
          (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega),
            by rw [Finset.mem_Ico] at hr; omega⟩) (fun _ _ ↦ rfl)
      dsimp only [L]; rw [hprod, mul_pow, Finset.prod_pow]; ring
    have hF_neg : svNegX (svFermionSpecTrunc 2 N) = (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * R := by
      rw [svFermionSpecTrunc_eq_prod (by omega : 2 ≤ 2) N, svNegX_mul, svNegX_sub, svNegX_one,
        svNegX_X_pow, show (-1 : ℤ) ^ 2 = 1 by norm_num, map_one, one_mul, svNegX_prod]
      congr 1; dsimp only [R]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [show 2 * (r + 2) - 1 = 2 * r + 3 by omega, show 2 * (r + 1) + 1 = 2 * r + 3 by omega,
        ← sq, svNegX_pow, svNegX_sub, svNegX_one, svNegX_X_pow,
        show (-1 : ℤ) ^ (2 * r + 3) = -1 from Odd.neg_one_pow ⟨r + 1, by omega⟩]
      simp [sub_neg_eq_add]
    have hmul : ∀ m ≤ N, ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * (L * svSeriesAneg)).coeff m =
        ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * R).coeff m := fun m hm ↦ by
      rw [← mul_assoc, hPeven]
      have h1 : ∀ t ≤ m, (∏ r ∈ Finset.range (N + 1),
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))).coeff t =
          (svSubPow 2 svPhiSeries).coeff t := fun t ht ↦ by
        have hsub : (∏ r ∈ Finset.range (N + 1),
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))) =
            svSubPow 2 (∏ r ∈ Finset.range (N + 1), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))) := by
          rw [svSubPow_prod (by omega : 1 ≤ 2)]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [svSubPow_sub, svSubPow_one 2 (by omega), svSubPow_X_pow (by omega)]
        rw [hsub, coeff_svSubPow, coeff_svSubPow]
        split_ifs with h2
        · exact (coeff_svPhiSeries_eq_prod (by omega)).symm
        · rfl
      have hL1 : ((∏ r ∈ Finset.range (N + 1),
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1)))) ^ 2 * svSeriesAneg).coeff m =
          ((svSubPow 2 svPhiSeries) ^ 2 * svSeriesAneg).coeff m := by
        refine coeff_mul_eq_of_coeff_eq (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
        rw [sq, sq]
        exact coeff_mul_eq_of_coeff_eq (fun x hx ↦ h1 x (by omega)) (fun y hy ↦ h1 y (by omega))
      rw [hL1, hbase, ← hF_neg, coeff_svNegX, coeff_svNegX, coeff_svFermionSpec_eq_trunc (by omega)]
    have hc :
        (svInvOneSubXPow 2 * ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * (L * svSeriesAneg))).coeff k =
        (svInvOneSubXPow 2 * ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * R)).coeff k :=
      coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl) (fun m hm ↦ hmul m (by omega))
    have hinv2 : svInvOneSubXPow 2 * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) = 1 := by
      rw [mul_comm, one_sub_X_pow_mul_svInvOneSubXPow (by omega)]
    rwa [← mul_assoc, hinv2, one_mul, ← mul_assoc, hinv2, one_mul] at hc
  -- Compute log-derivatives `HL` of `L` and `HR` of `R`
  set HL : ℤ⟦X⟧ := PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * svInvOneSubXPow 2 +
    ∑ r ∈ Finset.Ico 1 (N + 1),
      PowerSeries.C ((2 * (2 * (r + 1)) : ℕ) : ℤ) *
        PowerSeries.X ^ (2 * (r + 1)) * svInvOneSubXPow (2 * (r + 1))
  set HR : ℤ⟦X⟧ := ∑ r ∈ Finset.range N,
    PowerSeries.C ((2 * (2 * r + 3) : ℕ) : ℤ) *
      PowerSeries.X ^ (2 * r + 3) * svInvOneAddXPow (2 * r + 3)
  have hDL : svEulerOp L = -HL * L := by
    have h1 : svEulerOp (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) =
        -(PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * svInvOneSubXPow 2) *
          (1 - PowerSeries.X ^ 2) := by
      rw [svEulerOp_sub, svEulerOp_one, zero_sub, svEulerOp_X_pow]
      calc -(PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2)
          = -(PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2) *
              ((1 - PowerSeries.X ^ 2) * svInvOneSubXPow 2) := by
              rw [one_sub_X_pow_mul_svInvOneSubXPow (by omega), mul_one]
        _ = -(PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 * svInvOneSubXPow 2) *
              (1 - PowerSeries.X ^ 2) := by ring
    have h2 : svEulerOp (∏ r ∈ Finset.Ico 1 (N + 1),
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1))) ^ 2) =
        -(∑ r ∈ Finset.Ico 1 (N + 1),
          PowerSeries.C ((2 * (2 * (r + 1)) : ℕ) : ℤ) *
            PowerSeries.X ^ (2 * (r + 1)) * svInvOneSubXPow (2 * (r + 1))) *
          ∏ r ∈ Finset.Ico 1 (N + 1),
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (r + 1))) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      exact svEulerOp_prod_log _ _ _ fun r _ ↦ svEulerOp_one_sub_X_pow_sq (by omega)
    dsimp only [L, HL]; rw [svEulerOp_mul, h1, h2]; ring
  have hDR : svEulerOp R = HR * R :=
    svEulerOp_prod_log _ _ _ fun r _ ↦ svEulerOp_one_add_X_pow_sq (by omega)
  -- Now show `(HL + HR).coeff d = svCA d` for all `d ≤ N`
  have hH_coeff : ∀ d ≤ N, (HL + HR).coeff d = svLogDerA.coeff d := by
    intro d hd
    rw [coeff_svLogDerA, svCA, map_add]
    dsimp only [HL, HR]
    rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_svInvOneSubXPow (by omega),
      map_sum, map_sum]
    have hHL_sum : (∑ r ∈ Finset.Ico 1 (N + 1),
        (PowerSeries.C ((2 * (2 * (r + 1)) : ℕ) : ℤ) *
          PowerSeries.X ^ (2 * (r + 1)) * svInvOneSubXPow (2 * (r + 1))).coeff d) =
        ∑ r ∈ Finset.Ico 1 (N + 1),
          if (2 * (r + 1)) ∣ d ∧ 1 ≤ d then (2 * (2 * (r + 1)) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_svInvOneSubXPow (by omega)]
      split_ifs <;> push_cast <;> ring
    have hHR_sum : (∑ r ∈ Finset.range N,
        (PowerSeries.C ((2 * (2 * r + 3) : ℕ) : ℤ) *
          PowerSeries.X ^ (2 * r + 3) * svInvOneAddXPow (2 * r + 3)).coeff d) =
        ∑ r ∈ Finset.range N,
          if (2 * r + 3) ∣ d ∧ 1 ≤ d then
            (2 * (2 * r + 3) : ℤ) * (-1 : ℤ) ^ (d / (2 * r + 3) - 1)
          else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_svInvOneAddXPow (by omega)]
      split_ifs <;> push_cast <;> ring
    rw [hHL_sum, hHR_sum]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · simp only [hd0, ↓reduceIte]
      have hpos : 1 ≤ d := by omega
      have hEvenSum : (2 * if 2 ∣ d ∧ 1 ≤ d then (1 : ℤ) else 0) +
          (∑ r ∈ Finset.Ico 1 (N + 1),
            if (2 * (r + 1)) ∣ d ∧ 1 ≤ d then (2 * (2 * (r + 1)) : ℤ) else 0) =
          if d % 2 = 1 then 0 else
            2 * (∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 0), (u : ℤ)) - 2 := by
        by_cases hodd : d % 2 = 1
        · have hnd2 : ¬ 2 ∣ d := by omega
          simp only [hodd, hnd2, false_and, ↓reduceIte, mul_zero, zero_add]
          exact Finset.sum_eq_zero fun r _ ↦ by
            have hnd : ¬ (2 * (r + 1)) ∣ d := fun h ↦ by
              have : 2 ∣ d := dvd_trans ⟨r + 1, rfl⟩ h; omega
            simp [hnd]
        · have h2d : 2 ∣ d := by omega
          have h2in : 2 ∈ d.divisors.filter (fun u ↦ u % 2 = 0) := by
            rw [Finset.mem_filter, Nat.mem_divisors]; exact ⟨⟨by omega, hd0⟩, by omega⟩
          have hsum : (∑ r ∈ Finset.Ico 1 (N + 1),
              if (2 * (r + 1)) ∣ d ∧ 1 ≤ d then (2 * (2 * (r + 1)) : ℤ) else 0) =
              ∑ u ∈ (d.divisors.filter (fun u ↦ u % 2 = 0)).erase 2, (2 * (u : ℤ)) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_of_injOn (fun r ↦ 2 * (r + 1))
              (fun _ _ _ _ h ↦ by dsimp only at h; omega)
              (fun r hr ↦ ?_) (fun u hu hnot ↦ ?_) (fun _ _ ↦ by push_cast; ring)
            · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr
              rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
              dsimp only
              exact ⟨by omega, ⟨hr.2.1, hd0⟩, by omega⟩
            · exfalso; rw [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors] at hu
              have hule : u ≤ d := Nat.le_of_dvd (by omega) hu.2.1.1
              have hu0 : u ≠ 0 := fun h ↦ by subst h; simp at hu
              refine hnot ⟨u / 2 - 1, ?_, by dsimp only; omega⟩
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
              exact ⟨⟨by omega, by omega⟩,
                by rw [show 2 * (u / 2 - 1 + 1) = u by omega]; exact hu.2.1.1, hpos⟩
          simp only [hodd, ↓reduceIte, h2d, hpos, and_self, and_true, mul_one]
          simp only [hpos, and_true] at hsum
          rw [hsum, ← Finset.mul_sum, Finset.sum_erase_eq_sub h2in]; push_cast; ring
      have hOddSum : (∑ r ∈ Finset.range N,
          if (2 * r + 3) ∣ d ∧ 1 ≤ d then
            (2 * (2 * r + 3) : ℤ) * (-1 : ℤ) ^ (d / (2 * r + 3) - 1)
          else 0) =
          if d % 2 = 1 then
            2 * ((∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 1), (u : ℤ)) - 1)
          else
            -(2 * ((∑ u ∈ d.divisors.filter (fun u ↦ u % 2 = 1), (u : ℤ)) - 1)) := by
        have h1in : 1 ∈ d.divisors.filter (fun u ↦ u % 2 = 1) := by
          rw [Finset.mem_filter, Nat.mem_divisors]; exact ⟨⟨one_dvd d, hd0⟩, by omega⟩
        have hsum : (∑ r ∈ Finset.range N,
            if (2 * r + 3) ∣ d ∧ 1 ≤ d then
              (2 * (2 * r + 3) : ℤ) * (-1 : ℤ) ^ (d / (2 * r + 3) - 1)
            else 0) =
            ∑ u ∈ (d.divisors.filter (fun u ↦ u % 2 = 1)).erase 1,
              (2 * (u : ℤ)) * (if d % 2 = 1 then (1 : ℤ) else -1) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_of_injOn (fun r ↦ 2 * r + 3)
            (fun _ _ _ _ h ↦ by dsimp only at h; omega)
            (fun r hr ↦ ?_) (fun u hu hnot ↦ ?_) (fun r hr ↦ ?_)
          · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
            rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
            dsimp only
            exact ⟨by omega, ⟨hr.2.1, hd0⟩, by omega⟩
          · exfalso; rw [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors] at hu
            have hule : u ≤ d := Nat.le_of_dvd (by omega) hu.2.1.1
            have hu0 : u ≠ 0 := fun h ↦ by subst h; simp at hu
            refine hnot ⟨(u - 3) / 2, ?_, by dsimp only; omega⟩
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by rw [show 2 * ((u - 3) / 2) + 3 = u by omega]; exact hu.2.1.1, hpos⟩
          · rw [Finset.mem_filter, Finset.mem_range] at hr
            have hq : (2 * r + 3) * (d / (2 * r + 3)) = d := Nat.mul_div_cancel' hr.2.1
            have hq1 : 1 ≤ d / (2 * r + 3) := by
              rcases Nat.eq_zero_or_pos (d / (2 * r + 3)) with h0 | hq1
              · rw [h0, mul_zero] at hq; omega
              · exact hq1
            have hpar : (-1 : ℤ) ^ (d / (2 * r + 3) - 1) = if d % 2 = 1 then 1 else -1 := by
              split_ifs with hodd
              · have hqodd : (d / (2 * r + 3)) % 2 = 1 := by
                  by_contra hnot
                  have : 2 ∣ d := by rw [← hq]; exact dvd_mul_of_dvd_right (by omega) _
                  omega
                exact Even.neg_one_pow ⟨(d / (2 * r + 3) - 1) / 2, by omega⟩
              · have hcop : Nat.Coprime 2 (2 * r + 3) := by
                  rw [Nat.coprime_two_left]; exact ⟨r + 1, by omega⟩
                have h2q : 2 ∣ d / (2 * r + 3) := hcop.dvd_of_dvd_mul_left (by rw [hq]; omega)
                exact Odd.neg_one_pow ⟨(d / (2 * r + 3) - 2) / 2, by omega⟩
            rw [hpar]; push_cast; ring
        rw [hsum]
        split_ifs with hodd
        · simp only [mul_one, ← Finset.mul_sum, Finset.sum_erase_eq_sub h1in]; push_cast; ring
        · simp only [mul_neg, mul_one, Finset.sum_neg_distrib, ← Finset.mul_sum,
            Finset.sum_erase_eq_sub h1in]
          push_cast; ring
      rw [hEvenSum, hOddSum]
      split_ifs <;> ring
  -- Combine `hDL`, `hDR`, `hLR`, `hLinv`, and `hH_coeff`
  have hDiff : ∀ k ≤ N, (L * svEulerOp svSeriesAneg).coeff k =
      (L * ((HL + HR) * svSeriesAneg)).coeff k := fun k hk ↦ by
    have hD_eq : (svEulerOp (L * svSeriesAneg)).coeff k = (svEulerOp R).coeff k := by
      rw [coeff_svEulerOp, coeff_svEulerOp, hLR k hk]
    rw [svEulerOp_mul, hDL, hDR, map_add] at hD_eq
    have hHR_eq : (HR * R).coeff k = (HR * (L * svSeriesAneg)).coeff k :=
      coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl) (fun m hm ↦ (hLR m (by omega)).symm)
    rw [hHR_eq] at hD_eq
    rw [show L * ((HL + HR) * svSeriesAneg) = HR * (L * svSeriesAneg) - (-HL * L * svSeriesAneg)
      by ring, map_sub]
    linarith
  have hFinal := coeff_mul_eq_of_coeff_eq (f₁ := Linv) (f₂ := Linv)
    (g₁ := L * svEulerOp svSeriesAneg) (g₂ := L * ((HL + HR) * svSeriesAneg))
    (n := N) (fun _ _ ↦ rfl) hDiff
  rw [← mul_assoc, hLinv, one_mul, ← mul_assoc, hLinv, one_mul] at hFinal
  rw [hFinal]
  exact coeff_mul_eq_of_coeff_eq hH_coeff (fun _ _ ↦ rfl)

/-- Exact recurrence for coefficients of $A(-s)$:
$n \cdot [s^n] A(-s) = \sum_{d=1}^n c_A(d) \cdot [s^{n-d}] A(-s)$. -/
theorem coeff_svSeriesAneg_recurrence (n : ℕ) :
    (n : ℤ) * svSeriesAneg.coeff n =
      ∑ d ∈ Finset.Icc 1 n, svCA d * svSeriesAneg.coeff (n - d) := by
  have h := congrArg (PowerSeries.coeff n) svEulerOp_svSeriesAneg
  rw [coeff_svEulerOp, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [h]
  simp only [coeff_svLogDerA]
  rw [Finset.sum_range_succ']
  simp only [svCA, ↓reduceIte, zero_mul, add_zero]
  refine Finset.sum_bij (fun r _ ↦ r + 1)
    (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun d hd ↦ ⟨d - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hd; omega),
      by rw [Finset.mem_Icc] at hd; omega⟩)
    (fun _ _ ↦ rfl)

@[simp] theorem coeff_svSeriesAneg_zero : svSeriesAneg.coeff 0 = 1 := by
  rw [svSeriesAneg_def, coeff_svNegX, pow_zero, one_mul, svSeriesA_def,
    coeff_svSeriesAN (by omega : 2 ≤ 2) 0]
  simp [superVirasoroVacuumCoeff_zero_right]

/-- Every coefficient of $A(-s)$ is nonnegative. -/
theorem svSeriesAneg_coeff_nonneg : ∀ n : ℕ, 0 ≤ svSeriesAneg.coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hrec := coeff_svSeriesAneg_recurrence (m + 1)
      have hsum :
          0 ≤ ∑ d ∈ Finset.Icc 1 (m + 1), svCA d * svSeriesAneg.coeff (m + 1 - d) := by
        refine Finset.sum_nonneg fun d hd ↦ ?_
        rw [Finset.mem_Icc] at hd
        exact mul_nonneg (svCA_nonneg d) (ih (m + 1 - d) (by omega))
      have hmul : 0 ≤ ((m + 1 : ℕ) : ℤ) * svSeriesAneg.coeff (m + 1) := by linarith
      have hpos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by positivity
      nlinarith

end PaperLib.JacobiForm

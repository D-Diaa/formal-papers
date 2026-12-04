module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger

import PaperLib.Analysis.Spectral.JacobiOperator.Transfer
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.JitomirskayaCocycle
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.JitomirskayaLagrange
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SchnolSpectral
import Mathlib.LinearAlgebra.Lagrange

/-!
# Jitomirskaya's Non-Perturbative Anderson Localization for the Almost Mathieu Operator

Assembles the Berezanskii–Schnol spectral localization criterion (`SchnolSpectral`), Herman's
Lyapunov bound, uniform transfer-matrix upper bounds, supremum determinant lower bounds, and
cosine-polynomial representation (`JitomirskayaCocycle`), together with the two-block cosine
Lagrange interpolation estimate (`JitomirskayaLagrange`), to prove Jitomirskaya's non-perturbative
Anderson localization theorem for the supercritical Almost Mathieu operator (Jitomirskaya 1999,
*Ann. of Math.* 150, 1159–1175, Theorem 1).

## Main declarations

- `Dynamics.jitomirskaya_almostMathieu_andersonLocalization_proof`: pure-proof in Lean with standard
  axioms of
  `HasAndersonLocalization (almostMathieuOperator lam α x)` for irrational Diophantine $\alpha$,
  $\lambda > 1$, and Diophantine non-resonant phase $x$.
-/

public section

namespace Dynamics

open PaperLib.Dynamics

/-! ### 1. Finite-Volume Cramer's Rule Identity and Non-Resonant Phase Shift Invariance -/

private lemma dirichletPolyP_recurrence_general (b : ℤ → ℝ) (z : ℂ) (m : ℕ) :
    JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) b z (m + 2) =
      (z - (b (m + 1 : ℕ) : ℂ)) * JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) b z (m + 1) -
        JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) b z m := by
  have h2 := JacobiOperator.transferProd_succ_eq_dirichlet (a := (1 : ℤ → ℝ)) (b := b)
    (fun _ ↦ one_ne_zero) z (m + 1)
  have h1 := JacobiOperator.transferProd_succ_eq_dirichlet (a := (1 : ℤ → ℝ)) (b := b)
    (fun _ ↦ one_ne_zero) z m
  have hstep := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
    (JacobiOperator.transferProd_succ (1 : ℤ → ℝ) b z (m + 1))
  rw [h2, h1] at hstep
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, JacobiOperator.transferStep_apply_zero_zero,
    JacobiOperator.transferStep_apply_zero_one, Pi.one_apply, Complex.ofReal_one,
    Finset.prod_const_one, div_one, one_mul, neg_mul] at hstep
  simpa [sub_eq_add_neg] using hstep

private lemma formalDiff_one_step {b : ℤ → ℝ} {u : ℤ → ℂ} {z : ℂ}
    (hu : ∀ n : ℤ, JacobiOperator.formalDiff (1 : ℤ → ℝ) b u n = z * u n) (n : ℤ) :
    u (n + 1) = (z - (b n : ℂ)) * u n - u (n - 1) := by
  have h := hu n
  rw [JacobiOperator.formalDiff_apply] at h
  simp only [Pi.one_apply, Complex.ofReal_one, one_mul] at h
  linear_combination h

private lemma wronskian_dirichletPolyP_base {b : ℤ → ℝ} {u : ℤ → ℂ} {z : ℂ}
    (hu : ∀ n : ℤ, JacobiOperator.formalDiff (1 : ℤ → ℝ) b u n = z * u n) (k : ℕ) :
    JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) b z (k + 1) * u (k : ℤ) =
      u (-1) + JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) b z k * u ((k : ℤ) + 1) := by
  induction k with
  | zero =>
    have h0 := formalDiff_one_step hu 0
    simp only [Nat.cast_zero, zero_add, zero_sub] at h0 ⊢
    rw [JacobiOperator.dirichletPolyP_one, JacobiOperator.dirichletPolyP_zero, one_mul]
    linear_combination -h0
  | succ k ih =>
    have hrec := dirichletPolyP_recurrence_general b z k
    have hstep := formalDiff_one_step hu ((k + 1 : ℕ) : ℤ)
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hsub] at hstep
    rw [hrec]
    push_cast at ih hstep ⊢
    linear_combination ih - JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) b z (k + 1) * hstep

private lemma cramer_dirichletPolyP_shifted {b : ℤ → ℝ} {u : ℤ → ℂ} {z : ℂ}
    (hu : ∀ n : ℤ, JacobiOperator.formalDiff (1 : ℤ → ℝ) b u n = z * u n) (k r : ℕ) :
    JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) b z (k + r + 1) * u (k : ℤ) =
      JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) (fun n ↦ b (n + (k : ℤ) + 1)) z r * u (-1) +
      JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) b z k * u ((k + r + 1 : ℕ) : ℤ) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 =>
      simpa using wronskian_dirichletPolyP_base hu k
    | 1 =>
      have h0 := wronskian_dirichletPolyP_base hu k
      have hrec := dirichletPolyP_recurrence_general b z k
      have hstep := formalDiff_one_step hu ((k + 1 : ℕ) : ℤ)
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
        show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 1 + 1 : ℕ) : ℤ) by omega] at hstep
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at h0
      rw [show k + 1 + 1 = k + 2 by omega, hrec, JacobiOperator.dirichletPolyP_one]
      have hb_idx : (0 : ℤ) + (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
      have hu_idx : ((k + 2 : ℕ) : ℤ) = ((k + 1 + 1 : ℕ) : ℤ) := by omega
      rw [hb_idx, hu_idx]
      linear_combination (z - (b ((k + 1 : ℕ) : ℤ) : ℂ)) * h0 -
        JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) b z k * hstep
    | r + 2 =>
      have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      have hrecP := dirichletPolyP_recurrence_general b z (k + r + 1)
      have hrecQ := dirichletPolyP_recurrence_general (fun n ↦ b (n + (k : ℤ) + 1)) z r
      have hstep := formalDiff_one_step hu ((k + r + 2 : ℕ) : ℤ)
      have hidx1 : k + (r + 2) + 1 = (k + r + 1) + 2 := by omega
      have hidx2 : (k + r + 1) + 1 = k + (r + 1) + 1 := by omega
      have hb1 : ((r + 1 : ℕ) : ℤ) + (k : ℤ) + 1 = ((k + r + 2 : ℕ) : ℤ) := by omega
      have hb2 : (((k + r + 1) + 1 : ℕ) : ℤ) = ((k + r + 2 : ℕ) : ℤ) := by omega
      have hu_add : ((k + r + 2 : ℕ) : ℤ) + 1 = (((k + r + 1) + 2 : ℕ) : ℤ) := by omega
      have hu_mid : ((k + r + 2 : ℕ) : ℤ) = ((k + (r + 1) + 1 : ℕ) : ℤ) := by omega
      have hu_sub : ((k + r + 2 : ℕ) : ℤ) - 1 = ((k + r + 1 : ℕ) : ℤ) := by omega
      rw [hidx1, hrecP, hb2, hidx2]
      rw [hrecQ, hb1]
      rw [hu_add, hu_sub, hu_mid] at hstep
      linear_combination (z - (b ((k + r + 2 : ℕ) : ℤ) : ℂ)) * ih1 - ih0 -
        JacobiOperator.dirichletPolyP (1 : ℤ → ℝ) b z k * hstep

private lemma qpPotential_almostMathieu_shift (lam α x : ℝ) (s n : ℤ) :
    qpPotential α (almostMathieuPotentialFun lam) (x + (s : ℝ) * α) n =
      qpPotential α (almostMathieuPotentialFun lam) x (n + s) := by
  have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
  rw [qpPotential_apply hv, qpPotential_apply hv]
  congr 3; push_cast; ring

private lemma cramer_almostMathieu {lam α x E : ℝ} {u : ℤ → ℂ}
    (hu : ∀ n : ℤ, JacobiOperator.formalDiff (1 : ℤ → ℝ)
      (qpPotential α (almostMathieuPotentialFun lam) x) u n = (E : ℂ) * u n)
    {s y : ℤ} {m : ℕ} (hsy : s ≤ y) (hym : y ≤ s + (m : ℤ) - 1) :
    JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) (x + (s : ℝ) * α)) (E : ℂ) m * u y =
      JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) (x + ((y + 1 : ℤ) : ℝ) * α)) (E : ℂ)
        (s + (m : ℤ) - 1 - y).toNat * u (s - 1) +
      JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) (x + (s : ℝ) * α)) (E : ℂ)
        (y - s).toNat * u (s + (m : ℤ)) := by
  let b' : ℤ → ℝ := qpPotential α (almostMathieuPotentialFun lam) (x + (s : ℝ) * α)
  let u' : ℤ → ℂ := fun n ↦ u (n + s)
  have hu' : ∀ n : ℤ, JacobiOperator.formalDiff (1 : ℤ → ℝ) b' u' n = (E : ℂ) * u' n := by
    intro n
    have h := hu (n + s)
    rw [JacobiOperator.formalDiff_apply] at h ⊢
    simp only [u', b', qpPotential_almostMathieu_shift, Pi.one_apply, Complex.ofReal_one, one_mul,
      show n + 1 + s = n + s + 1 by omega, show n - 1 + s = n + s - 1 by omega] at h ⊢
    exact h
  let k : ℕ := (y - s).toNat
  let r : ℕ := (s + (m : ℤ) - 1 - y).toNat
  have hkr : k + r + 1 = m := by omega
  have hcr := cramer_dirichletPolyP_shifted hu' k r
  have hb'_shift : (fun n : ℤ ↦ b' (n + (k : ℤ) + 1)) =
      qpPotential α (almostMathieuPotentialFun lam) (x + ((y + 1 : ℤ) : ℝ) * α) := by
    funext n
    dsimp only [b']
    rw [qpPotential_almostMathieu_shift, qpPotential_almostMathieu_shift]
    rw [show n + (k : ℤ) + 1 + s = n + (y + 1) by dsimp only [k]; omega]
  have huk : u' (k : ℤ) = u y := by dsimp only [u', k]; congr 1; omega
  have hum1 : u' (-1) = u (s - 1) := by dsimp only [u']; congr 1; omega
  have hum : u' (m : ℤ) = u (s + (m : ℤ)) := by dsimp only [u']; congr 1; omega
  rw [hkr, hb'_shift, huk, hum1, hum] at hcr
  exact hcr

private lemma isNonResonantPhase_add_int_mul {α x : ℝ}
    (hnr : IsNonResonantPhase α x) (n₀ : ℤ) :
    IsNonResonantPhase α (x + (n₀ : ℝ) * α) := by
  obtain ⟨c, hc, τ, hτ, hbound⟩ := isNonResonantPhase_iff.mp hnr
  let c' : ℝ := c * (1 + 2 * |(n₀ : ℝ)|) ^ (-τ)
  refine isNonResonantPhase_iff.mpr ⟨c', by positivity, τ, hτ, fun k m ↦ ?_⟩
  have h1 := hbound (k + 2 * n₀) m
  have heq : 2 * (x + (n₀ : ℝ) * α) + (k : ℝ) * α - (m : ℝ) =
      2 * x + ((k + 2 * n₀ : ℤ) : ℝ) * α - (m : ℝ) := by
    push_cast; ring
  rw [heq]
  have htri : 1 + |((k + 2 * n₀ : ℤ) : ℝ)| ≤ (1 + 2 * |(n₀ : ℝ)|) * (1 + |(k : ℝ)|) := by
    have hadd : |((k + 2 * n₀ : ℤ) : ℝ)| ≤ |(k : ℝ)| + 2 * |(n₀ : ℝ)| := by
      push_cast
      calc |(k : ℝ) + 2 * (n₀ : ℝ)| ≤ |(k : ℝ)| + |2 * (n₀ : ℝ)| := abs_add_le _ _
        _ = |(k : ℝ)| + 2 * |(n₀ : ℝ)| := by rw [abs_mul, abs_two]
    nlinarith [abs_nonneg (k : ℝ), abs_nonneg (n₀ : ℝ)]
  have hτ_pos : 0 < τ := by linarith
  have hpow : ((1 + 2 * |(n₀ : ℝ)|) * (1 + |(k : ℝ)|)) ^ (-τ) ≤
      (1 + |((k + 2 * n₀ : ℤ) : ℝ)|) ^ (-τ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) htri hτ_pos.le)
  have hmul_pow : c' * (1 + |(k : ℝ)|) ^ (-τ) =
      c * ((1 + 2 * |(n₀ : ℝ)|) * (1 + |(k : ℝ)|)) ^ (-τ) := by
    dsimp only [c']
    rw [Real.mul_rpow (by positivity) (by positivity)]
    ring
  rw [hmul_pow]
  exact (mul_le_mul_of_nonneg_left hpow hc.le).trans h1

/-! ### 2. Exponential Decay of Generalized Eigenfunctions and Main Theorem -/

private lemma poly_le_exp_of_large {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∃ M₁ : ℕ, 100 ≤ M₁ ∧ ∀ m : ℕ, M₁ ≤ m →
      A * ((m : ℝ) + 1) * (2 * (m : ℝ) + 4) < Real.exp (c * (m : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (12 * A / (c / 3) ^ 3)
  refine ⟨max 100 N, le_max_left _ _, fun m hm ↦ ?_⟩
  have hm100 : 100 ≤ m := le_trans (le_max_left _ _) hm
  have hmN : N ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_r : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm100
  have h1 : c / 3 * (m : ℝ) ≤ Real.exp (c / 3 * (m : ℝ)) := by
    linarith [Real.add_one_le_exp (c / 3 * (m : ℝ))]
  have hpow3 : (c / 3 * (m : ℝ)) ^ 3 ≤ Real.exp (c * (m : ℝ)) := by
    calc (c / 3 * (m : ℝ)) ^ 3 ≤ (Real.exp (c / 3 * (m : ℝ))) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
      _ = Real.exp (c * (m : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpoly_le : A * ((m : ℝ) + 1) * (2 * (m : ℝ) + 4) ≤ 12 * A * (m : ℝ) ^ 2 := by
    have hprod : ((m : ℝ) + 1) * (2 * (m : ℝ) + 4) ≤ 12 * (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hm_gt : 12 * A / (c / 3) ^ 3 < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hmN)
  have hstrict : 12 * A * (m : ℝ) ^ 2 < (c / 3 * (m : ℝ)) ^ 3 := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < (c / 3) ^ 3)).mp hm_gt
    have hcub : (c / 3 * (m : ℝ)) ^ 3 = (c / 3) ^ 3 * (m : ℝ) * (m : ℝ) ^ 2 := by ring
    rw [hcub]
    have hsq : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
    nlinarith
  linarith

private lemma almostMathieu_generalized_eigenfunction_exp_decay {α lam x E : ℝ}
    (hα : Irrational α) (hlam : 1 < lam)
    (hdio : IsDiophantineFrequency α) (hnr : IsNonResonantPhase α x)
    {u : ℤ → ℂ} (hu_ne : u ≠ 0)
    (hu_sol : ∀ n : ℤ, JacobiOperator.formalDiff (1 : ℤ → ℝ)
      (qpPotential α (almostMathieuPotentialFun lam) x) u n = (E : ℂ) * u n)
    (hu_poly : ∃ C > 0, ∀ n : ℤ, ‖u n‖ ≤ C * (1 + |(n : ℝ)|)) :
    ∃ C' > 0, ∃ γ > 0, ∀ n : ℤ, ‖u n‖ ≤ C' * Real.exp (-γ * |(n : ℝ)|) := by
  -- Step 1: Pick n₀ with u n₀ ≠ 0 and shift/normalize to v with v 0 = 1
  have hex_n₀ : ∃ n₀ : ℤ, u n₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu_ne (funext h)
  obtain ⟨n₀, hn₀⟩ := hex_n₀
  obtain ⟨C₀, hC₀, hu_bdd⟩ := hu_poly
  let x' : ℝ := x + (n₀ : ℝ) * α
  have hnr' : IsNonResonantPhase α x' := isNonResonantPhase_add_int_mul hnr n₀
  let v : ℤ → ℂ := fun n ↦ u (n + n₀) / u n₀
  have hv0 : v 0 = 1 := by simp [v, div_self hn₀]
  have hv_sol : ∀ n : ℤ, JacobiOperator.formalDiff (1 : ℤ → ℝ)
      (qpPotential α (almostMathieuPotentialFun lam) x') v n = (E : ℂ) * v n := by
    intro n
    have h := hu_sol (n + n₀)
    rw [JacobiOperator.formalDiff_apply] at h ⊢
    simp only [v, x', qpPotential_almostMathieu_shift, Pi.one_apply, Complex.ofReal_one, one_mul,
      show n + 1 + n₀ = n + n₀ + 1 by omega, show n - 1 + n₀ = n + n₀ - 1 by omega] at h ⊢
    rw [← mul_div_assoc, ← add_div, ← add_div, h, mul_div_assoc]
  let Cv : ℝ := C₀ * (1 + |(n₀ : ℝ)|) / ‖u n₀‖
  have hCv_pos : 0 < Cv := by
    have : 0 < ‖u n₀‖ := norm_pos_iff.mpr hn₀
    positivity
  have hv_bdd : ∀ n : ℤ, ‖v n‖ ≤ Cv * (1 + |(n : ℝ)|) := fun n ↦ by
    have hun₀_pos : 0 < ‖u n₀‖ := norm_pos_iff.mpr hn₀
    have h1 := hu_bdd (n + n₀)
    have htri : 1 + |((n + n₀ : ℤ) : ℝ)| ≤ (1 + |(n₀ : ℝ)|) * (1 + |(n : ℝ)|) := by
      have ha : |((n + n₀ : ℤ) : ℝ)| ≤ |(n : ℝ)| + |(n₀ : ℝ)| := by
        push_cast; exact abs_add_le _ _
      nlinarith [abs_nonneg (n : ℝ), abs_nonneg (n₀ : ℝ)]
    dsimp only [v, Cv]
    rw [norm_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hun₀_pos]
    calc ‖u (n + n₀)‖ ≤ C₀ * (1 + |((n + n₀ : ℤ) : ℝ)|) := h1
      _ ≤ C₀ * ((1 + |(n₀ : ℝ)|) * (1 + |(n : ℝ)|)) := mul_le_mul_of_nonneg_left htri hC₀.le
      _ = C₀ * (1 + |(n₀ : ℝ)|) * (1 + |(n : ℝ)|) := by ring
  -- Step 2: Lyapunov exponent L ≥ log lam > 0, uniform upper bound, and Lagrange bound
  let L : ℝ := TransferCocycle.qpLyapunov α
    (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0)
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.log_pos hlam)
    (log_le_qpLyapunov_almostMathieu (by linarith) E)
  let δ : ℝ := L / 40
  have hδ : 0 < δ := by positivity
  obtain ⟨Cup, hCup_ge1, hCup⟩ := exists_uniform_upper_bound_almostMathieu (lam := lam) hα E hδ
  obtain ⟨M₀, hM₀_100, hLag⟩ := exists_twoBlock_lagrange_bound hα hdio hnr' hδ
  obtain ⟨M₁, _, hpoly_exp⟩ := poly_le_exp_of_large
    (A := 4 * Cup * Cv) (c := L / 20) (by positivity) (by positivity)
  let Y₀ : ℕ := max M₀ M₁ + 2
  -- Step 3: Exponential decay of v y for |y| ≥ Y₀
  have hv_large : ∀ y : ℤ, (Y₀ : ℤ) ≤ |y| → ‖v y‖ ≤ Real.exp (-(L / 8) * |(y : ℝ)|) := by
    intro y hy_ge
    let k : ℕ := y.natAbs
    have hk_ge : max M₀ M₁ + 2 ≤ k := by
      have h1 : (Y₀ : ℤ) ≤ (k : ℤ) := by
        simpa only [k, Int.natCast_natAbs] using hy_ge
      exact_mod_cast h1
    obtain ⟨m, hm_lo, hm_hi, φ₀, hφ₀⟩ :=
      exists_dirichletPolyP_ge_half_exp (α := α) (lam := lam) E (k := k) (by omega)
    have hm_M₀ : M₀ ≤ m := by omega
    have hm_M₁ : M₁ ≤ m := by omega
    have hm_100 : 100 ≤ m := by omega
    have hy_lo : (m : ℤ) ≤ |y| := by
      have : (m : ℤ) ≤ (k : ℤ) := by exact_mod_cast hm_hi
      simpa only [k, Int.natCast_natAbs] using this
    have hy_hi : |y| ≤ (m : ℤ) + 2 := by
      have : (k : ℤ) ≤ (m : ℤ) + 2 := by omega
      simpa only [k, Int.natCast_natAbs] using this
    obtain ⟨B₁, B₂, _, hcardS, hB1, hB2, hv_inj, hbasis_le⟩ :=
      hLag m hm_M₀ y hy_lo hy_hi
    let S : Finset ℤ := B₁ ∪ B₂
    let node : ℤ → ℂ := fun s ↦
      (Real.cos (2 * Real.pi * (x' + ((s : ℝ) + ((m : ℝ) - 1) / 2) * α)) : ℂ)
    -- Interpolate the cosine polynomial P of degree ≤ m on S
    obtain ⟨P, hP_deg, hP_eval⟩ := exists_cos_poly_dirichletPolyP lam α E m
    have hP_deg_lt : P.degree < (S.card : WithBot ℕ) := by
      have h1 : P.degree ≤ (P.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      have h2 : (P.natDegree : WithBot ℕ) ≤ (m : WithBot ℕ) := WithBot.coe_le_coe.mpr hP_deg
      have h3 : (m : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) :=
        WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
      rw [hcardS]
      exact lt_of_le_of_lt (h1.trans h2) h3
    have hP_interp := Lagrange.eq_interpolate (f := P) hv_inj hP_deg_lt
    let z₀ : ℂ := (Real.cos (2 * Real.pi * (φ₀ + ((m : ℝ) - 1) / 2 * α)) : ℂ)
    have hP_z₀ : P.eval z₀ = JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) φ₀) (E : ℂ) m := by
      have h := (hP_eval (φ₀ + ((m : ℝ) - 1) / 2 * α)).symm
      rwa [add_sub_cancel_right] at h
    have hP_node : ∀ s : ℤ, P.eval (node s) = JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) (x' + (s : ℝ) * α)) (E : ℂ) m := fun s ↦ by
      have h := (hP_eval (x' + ((s : ℝ) + ((m : ℝ) - 1) / 2) * α)).symm
      have harg : x' + ((s : ℝ) + ((m : ℝ) - 1) / 2) * α - ((m : ℝ) - 1) / 2 * α =
          x' + (s : ℝ) * α := by ring
      rwa [harg] at h
    -- Pigeonhole: pick s_* ∈ S maximizing ‖P_m(x' + s α)‖
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hcardS]; omega)
    obtain ⟨s₀, hs₀, hs₀_max⟩ := S.exists_max_image
      (fun s ↦ ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
        (qpPotential α (almostMathieuPotentialFun lam) (x' + (s : ℝ) * α)) (E : ℂ) m‖) hS_ne
    have hPm_s₀_lower :
        Real.exp ((L - δ) * (m : ℝ)) / (2 * ((m : ℝ) + 1)) ≤
          ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
            (qpPotential α (almostMathieuPotentialFun lam) (x' + (s₀ : ℝ) * α)) (E : ℂ) m‖ := by
      have heval_sum : P.eval z₀ =
          ∑ s ∈ S, P.eval (node s) * (Lagrange.basis S node s).eval z₀ := by
        conv_lhs => rw [hP_interp]
        rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C]
      have hnorm_le : (1 / 2 : ℝ) * Real.exp (L * (m : ℝ)) ≤
          ((m : ℝ) + 1) * Real.exp (δ * (m : ℝ)) *
            ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
              (qpPotential α (almostMathieuPotentialFun lam) (x' + (s₀ : ℝ) * α)) (E : ℂ) m‖ := by
        calc (1 / 2 : ℝ) * Real.exp (L * (m : ℝ))
            ≤ ‖P.eval z₀‖ := by rw [hP_z₀]; exact hφ₀
          _ = ‖∑ s ∈ S, P.eval (node s) * (Lagrange.basis S node s).eval z₀‖ := by rw [heval_sum]
          _ ≤ ∑ s ∈ S, ‖P.eval (node s)‖ * ‖(Lagrange.basis S node s).eval z₀‖ := by
                refine (norm_sum_le _ _).trans_eq ?_
                exact Finset.sum_congr rfl fun s _ ↦ norm_mul _ _
          _ ≤ ∑ _s ∈ S,
                ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
                  (qpPotential α (almostMathieuPotentialFun lam) (x' + (s₀ : ℝ) * α)) (E : ℂ) m‖ *
                Real.exp (δ * (m : ℝ)) := by
                refine Finset.sum_le_sum fun s hs ↦ ?_
                rw [hP_node s]
                exact mul_le_mul (hs₀_max s hs) (hbasis_le s hs _) (norm_nonneg _) (norm_nonneg _)
          _ = ((m : ℝ) + 1) * Real.exp (δ * (m : ℝ)) *
                ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
                  (qpPotential α (almostMathieuPotentialFun lam)
                    (x' + (s₀ : ℝ) * α)) (E : ℂ) m‖ := by
                rw [Finset.sum_const, hcardS, nsmul_eq_mul]; push_cast; ring
      have hden_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_right hnorm_le
        (by positivity : 0 ≤ 2 * Real.exp (-(δ * (m : ℝ))))
      have hlhs : (1 / 2 : ℝ) * Real.exp (L * (m : ℝ)) * (2 * Real.exp (-(δ * (m : ℝ)))) =
          Real.exp ((L - δ) * (m : ℝ)) := by
        rw [show (1 / 2 : ℝ) * Real.exp (L * (m : ℝ)) * (2 * Real.exp (-(δ * (m : ℝ)))) =
          Real.exp (L * (m : ℝ)) * Real.exp (-(δ * (m : ℝ))) by ring, ← Real.exp_add]
        congr 1; ring
      have hrhs : ((m : ℝ) + 1) * Real.exp (δ * (m : ℝ)) *
            ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
              (qpPotential α (almostMathieuPotentialFun lam) (x' + (s₀ : ℝ) * α)) (E : ℂ) m‖ *
            (2 * Real.exp (-(δ * (m : ℝ)))) =
          ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
            (qpPotential α (almostMathieuPotentialFun lam) (x' + (s₀ : ℝ) * α)) (E : ℂ) m‖ *
            (2 * ((m : ℝ) + 1)) := by
        have hc : Real.exp (δ * (m : ℝ)) * Real.exp (-(δ * (m : ℝ))) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc ((m : ℝ) + 1) * Real.exp (δ * (m : ℝ)) *
              ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
                (qpPotential α (almostMathieuPotentialFun lam) (x' + (s₀ : ℝ) * α)) (E : ℂ) m‖ *
              (2 * Real.exp (-(δ * (m : ℝ))))
            = ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
                (qpPotential α (almostMathieuPotentialFun lam) (x' + (s₀ : ℝ) * α)) (E : ℂ) m‖ *
                (2 * ((m : ℝ) + 1)) * (Real.exp (δ * (m : ℝ)) * Real.exp (-(δ * (m : ℝ)))) := by
                  ring
          _ = _ := by rw [hc, mul_one]
      linarith
    -- Upper bound on Cramer RHS when z ∈ [s₀, s₀ + m - 1] with sub-lengths ≤ 3m/4
    have hcramer_upper : ∀ (z : ℤ), s₀ ≤ z → z ≤ s₀ + (m : ℤ) - 1 →
        z - s₀ ≤ ((3 * m / 4 : ℕ) : ℤ) → s₀ + (m : ℤ) - 1 - z ≤ ((3 * m / 4 : ℕ) : ℤ) →
        |(z : ℝ)| ≤ (m : ℝ) + 2 →
        ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
          (qpPotential α (almostMathieuPotentialFun lam) (x' + (s₀ : ℝ) * α)) (E : ℂ) m‖ * ‖v z‖ ≤
          2 * Cup * Cv * (2 * (m : ℝ) + 4) * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) := by
      intro z hsz hzm hd1 hd2 hz_abs
      have hcr := cramer_almostMathieu hv_sol hsz hzm
      have hnorm_eq := congrArg norm hcr
      rw [norm_mul] at hnorm_eq
      rw [hnorm_eq]
      have hsub1_le : (((s₀ + (m : ℤ) - 1 - z).toNat : ℕ) : ℝ) ≤ 3 * (m : ℝ) / 4 := by
        have h1 : (s₀ + (m : ℤ) - 1 - z).toNat ≤ 3 * m / 4 := by omega
        have h2 : (((s₀ + (m : ℤ) - 1 - z).toNat : ℕ) : ℝ) ≤ ((3 * m / 4 : ℕ) : ℝ) := by
          exact_mod_cast h1
        have h3 : ((3 * m / 4 : ℕ) : ℝ) ≤ 3 * (m : ℝ) / 4 := by
          have : (3 * m / 4 : ℕ) * 4 ≤ 3 * m := Nat.div_mul_le_self (3 * m) 4
          have hr : ((3 * m / 4 : ℕ) : ℝ) * 4 ≤ 3 * (m : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hsub2_le : (((z - s₀).toNat : ℕ) : ℝ) ≤ 3 * (m : ℝ) / 4 := by
        have h1 : (z - s₀).toNat ≤ 3 * m / 4 := by omega
        have h2 : (((z - s₀).toNat : ℕ) : ℝ) ≤ ((3 * m / 4 : ℕ) : ℝ) := by
          exact_mod_cast h1
        have h3 : ((3 * m / 4 : ℕ) : ℝ) ≤ 3 * (m : ℝ) / 4 := by
          have : (3 * m / 4 : ℕ) * 4 ≤ 3 * m := Nat.div_mul_le_self (3 * m) 4
          have hr : ((3 * m / 4 : ℕ) : ℝ) * 4 ≤ 3 * (m : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hP1 : ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
          (qpPotential α (almostMathieuPotentialFun lam) (x' + ((z + 1 : ℤ) : ℝ) * α)) (E : ℂ)
          (s₀ + (m : ℤ) - 1 - z).toNat‖ ≤ Cup * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) := by
        refine (hCup _ _).2.trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hsub1_le (by positivity)
      have hP2 : ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
          (qpPotential α (almostMathieuPotentialFun lam) (x' + (s₀ : ℝ) * α)) (E : ℂ)
          (z - s₀).toNat‖ ≤ Cup * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) := by
        refine (hCup _ _).2.trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hsub2_le (by positivity)
      have hv_bd1 : ‖v (s₀ - 1)‖ ≤ Cv * (2 * (m : ℝ) + 4) := by
        refine (hv_bdd (s₀ - 1)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hCv_pos.le
        have hdiff : |(s₀ - 1 : ℤ)| ≤ |z| + (m : ℤ) + 1 := by
          rw [abs_le]
          have hz1 : -|z| ≤ z := neg_abs_le z
          have hz2 : z ≤ |z| := le_abs_self z
          omega
        have hdiff_r : |((s₀ - 1 : ℤ) : ℝ)| ≤ |(z : ℝ)| + (m : ℝ) + 1 := by exact_mod_cast hdiff
        linarith
      have hv_bd2 : ‖v (s₀ + (m : ℤ))‖ ≤ Cv * (2 * (m : ℝ) + 4) := by
        refine (hv_bdd (s₀ + (m : ℤ))).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hCv_pos.le
        have hdiff : |(s₀ + (m : ℤ) : ℤ)| ≤ |z| + (m : ℤ) + 1 := by
          rw [abs_le]
          have hz1 : -|z| ≤ z := neg_abs_le z
          have hz2 : z ≤ |z| := le_abs_self z
          omega
        have hdiff_r : |((s₀ + (m : ℤ) : ℤ) : ℝ)| ≤ |(z : ℝ)| + (m : ℝ) + 1 := by
          exact_mod_cast hdiff
        linarith
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ = ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
              (qpPotential α (almostMathieuPotentialFun lam) (x' + ((z + 1 : ℤ) : ℝ) * α))
              (E : ℂ) (s₀ + (m : ℤ) - 1 - z).toNat‖ * ‖v (s₀ - 1)‖ +
            ‖JacobiOperator.dirichletPolyP (1 : ℤ → ℝ)
              (qpPotential α (almostMathieuPotentialFun lam) (x' + (s₀ : ℝ) * α))
              (E : ℂ) (z - s₀).toNat‖ * ‖v (s₀ + (m : ℤ))‖ := by rw [norm_mul, norm_mul]
        _ ≤ (Cup * Real.exp ((L + δ) * (3 * (m : ℝ) / 4))) * (Cv * (2 * (m : ℝ) + 4)) +
            (Cup * Real.exp ((L + δ) * (3 * (m : ℝ) / 4))) * (Cv * (2 * (m : ℝ) + 4)) :=
            add_le_add
              (mul_le_mul hP1 hv_bd1 (norm_nonneg _) (by positivity))
              (mul_le_mul hP2 hv_bd2 (norm_nonneg _) (by positivity))
        _ = 2 * Cup * Cv * (2 * (m : ℝ) + 4) * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) := by ring
    -- Step 3a: Rule out s₀ ∈ B₁ using Cramer's rule at z = 0 (since v 0 = 1)
    have hs₀_not_B1 : s₀ ∉ B₁ := by
      intro hs1
      obtain ⟨h1, h2, h3, h4⟩ := hB1 s₀ hs1
      have hcr0 := hcramer_upper 0 h1 h2 h3 (by simpa using h4)
        (by simp only [Int.cast_zero, abs_zero]; positivity)
      rw [hv0, norm_one, mul_one] at hcr0
      have hcomb := hPm_s₀_lower.trans hcr0
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))] at hcomb
      have hpoly_lt := hpoly_exp m hm_M₁
      have hexp_split : Real.exp ((L - δ) * (m : ℝ)) =
          Real.exp ((L / 20) * (m : ℝ)) *
          Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) *
          Real.exp ((25 * L / 160) * (m : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [δ]; ring
      have hge1 : 1 ≤ Real.exp ((25 * L / 160) * (m : ℝ)) :=
        Real.one_le_exp (by positivity)
      have hstrict : 2 * Cup * Cv * (2 * (m : ℝ) + 4) * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) *
          (2 * ((m : ℝ) + 1)) < Real.exp ((L - δ) * (m : ℝ)) := by
        rw [hexp_split]
        have hlhs_eq : 2 * Cup * Cv * (2 * (m : ℝ) + 4) *
              Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) * (2 * ((m : ℝ) + 1)) =
            (4 * Cup * Cv * ((m : ℝ) + 1) * (2 * (m : ℝ) + 4)) *
              Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) := by ring
        rw [hlhs_eq]
        have hstep1 : (4 * Cup * Cv * ((m : ℝ) + 1) * (2 * (m : ℝ) + 4)) *
              Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) <
            Real.exp ((L / 20) * (m : ℝ)) * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) :=
          mul_lt_mul_of_pos_right hpoly_lt (Real.exp_pos _)
        have hstep2 : Real.exp ((L / 20) * (m : ℝ)) * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) ≤
            Real.exp ((L / 20) * (m : ℝ)) * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) *
              Real.exp ((25 * L / 160) * (m : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hge1
        linarith
      linarith
    -- Step 3b: Therefore s₀ ∈ B₂, and Cramer's rule at z = y gives exponential decay
    have hs₀_B2 : s₀ ∈ B₂ := (Finset.mem_union.mp hs₀).resolve_left hs₀_not_B1
    obtain ⟨h1, h2, h3, h4⟩ := hB2 s₀ hs₀_B2
    have hy_abs : |(y : ℝ)| ≤ (m : ℝ) + 2 := by exact_mod_cast hy_hi
    have hcry := hcramer_upper y h1 h2 h3 h4 hy_abs
    have hmul_vy : (Real.exp ((L - δ) * (m : ℝ)) / (2 * ((m : ℝ) + 1))) * ‖v y‖ ≤
        2 * Cup * Cv * (2 * (m : ℝ) + 4) * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) :=
      (mul_le_mul_of_nonneg_right hPm_s₀_lower (norm_nonneg _)).trans hcry
    have hvy_le : ‖v y‖ ≤ Real.exp (-(3 * L / 20) * (m : ℝ)) := by
      have hpoly_lt := hpoly_exp m hm_M₁
      have h1' : Real.exp ((L - δ) * (m : ℝ)) * ‖v y‖ ≤
          (4 * Cup * Cv * ((m : ℝ) + 1) * (2 * (m : ℝ) + 4)) *
            Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) := by
        have h := mul_le_mul_of_nonneg_right hmul_vy (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
        have hl : Real.exp ((L - δ) * (m : ℝ)) / (2 * ((m : ℝ) + 1)) * ‖v y‖ *
            (2 * ((m : ℝ) + 1)) = Real.exp ((L - δ) * (m : ℝ)) * ‖v y‖ := by
          field_simp
        linarith
      have h2' : Real.exp ((L - δ) * (m : ℝ)) * ‖v y‖ ≤
          Real.exp ((L / 20) * (m : ℝ)) * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) :=
        h1'.trans (mul_le_mul_of_nonneg_right hpoly_lt.le (Real.exp_pos _).le)
      have h3' : Real.exp ((L / 20) * (m : ℝ)) * Real.exp ((L + δ) * (3 * (m : ℝ) / 4)) ≤
          Real.exp ((L - δ) * (m : ℝ)) * Real.exp (-(3 * L / 20) * (m : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        dsimp only [δ]
        nlinarith
      exact le_of_mul_le_mul_left (h2'.trans h3') (Real.exp_pos _)
    refine hvy_le.trans (Real.exp_le_exp.mpr ?_)
    have hm_r : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_100
    nlinarith
  -- Step 4: Absorb |y| < Y₀ and shift back from v to u
  let Cdec : ℝ := max 1 (Cv * (1 + (Y₀ : ℝ)) * Real.exp ((L / 8) * (Y₀ : ℝ)))
  have hCdec_pos : 0 < Cdec := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv_all : ∀ y : ℤ, ‖v y‖ ≤ Cdec * Real.exp (-(L / 8) * |(y : ℝ)|) := by
    intro y
    by_cases hy : (Y₀ : ℤ) ≤ |y|
    · calc ‖v y‖ ≤ 1 * Real.exp (-(L / 8) * |(y : ℝ)|) := by simpa using hv_large y hy
        _ ≤ Cdec * Real.exp (-(L / 8) * |(y : ℝ)|) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hy_lt : |(y : ℝ)| ≤ (Y₀ : ℝ) := by
        have : |y| ≤ (Y₀ : ℤ) := le_of_not_ge hy
        exact_mod_cast this
      have hbd := hv_bdd y
      have h1 : Cv * (1 + |(y : ℝ)|) ≤ Cv * (1 + (Y₀ : ℝ)) := by nlinarith
      have h2 : Cv * (1 + (Y₀ : ℝ)) =
          (Cv * (1 + (Y₀ : ℝ)) * Real.exp ((L / 8) * (Y₀ : ℝ))) *
            Real.exp (-(L / 8) * (Y₀ : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, show (L / 8) * (Y₀ : ℝ) + -(L / 8) * (Y₀ : ℝ) = 0 by ring,
          Real.exp_zero, mul_one]
      have h3 : Real.exp (-(L / 8) * (Y₀ : ℝ)) ≤ Real.exp (-(L / 8) * |(y : ℝ)|) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc ‖v y‖ ≤ Cv * (1 + (Y₀ : ℝ)) := hbd.trans h1
        _ = (Cv * (1 + (Y₀ : ℝ)) * Real.exp ((L / 8) * (Y₀ : ℝ))) *
              Real.exp (-(L / 8) * (Y₀ : ℝ)) := h2
        _ ≤ Cdec * Real.exp (-(L / 8) * |(y : ℝ)|) :=
            mul_le_mul (le_max_right _ _) h3 (Real.exp_pos _).le hCdec_pos.le
  refine ⟨‖u n₀‖ * Cdec * Real.exp ((L / 8) * |(n₀ : ℝ)|),
    by have : 0 < ‖u n₀‖ := norm_pos_iff.mpr hn₀; positivity,
    L / 8, by positivity, fun n ↦ ?_⟩
  have hu_eq : u n = u n₀ * v (n - n₀) := by
    dsimp only [v]
    rw [sub_add_cancel, mul_div_cancel₀ _ hn₀]
  rw [hu_eq, norm_mul]
  have htri : |(n : ℝ)| - |(n₀ : ℝ)| ≤ |((n - n₀ : ℤ) : ℝ)| := by
    have h : |(n : ℝ)| ≤ |((n - n₀ : ℤ) : ℝ)| + |(n₀ : ℝ)| := by
      have : (n : ℝ) = ((n - n₀ : ℤ) : ℝ) + (n₀ : ℝ) := by push_cast; ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    linarith
  have hexp_le : Real.exp (-(L / 8) * |((n - n₀ : ℤ) : ℝ)|) ≤
      Real.exp ((L / 8) * |(n₀ : ℝ)|) * Real.exp (-(L / 8) * |(n : ℝ)|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc ‖u n₀‖ * ‖v (n - n₀)‖
      ≤ ‖u n₀‖ * (Cdec * Real.exp (-(L / 8) * |((n - n₀ : ℤ) : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (hv_all (n - n₀)) (norm_nonneg _)
    _ ≤ ‖u n₀‖ * (Cdec * (Real.exp ((L / 8) * |(n₀ : ℝ)|) *
          Real.exp (-(L / 8) * |(n : ℝ)|))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_le hCdec_pos.le) (norm_nonneg _)
    _ = ‖u n₀‖ * Cdec * Real.exp ((L / 8) * |(n₀ : ℝ)|) * Real.exp (-(L / 8) * |(n : ℝ)|) := by
        ring

/-- Pure-proof under standard Lean axioms of Jitomirskaya's non-perturbative Anderson localization
theorem for the
supercritical Almost Mathieu operator (`Dynamics.jitomirskaya_almostMathieu_andersonLocalization`).
-/
theorem jitomirskaya_almostMathieu_andersonLocalization_proof {α lam x : ℝ}
    (hα : Irrational α) (hlam : 1 < lam)
    (hdio : IsDiophantineFrequency α) (hnr : IsNonResonantPhase α x) :
    HasAndersonLocalization (almostMathieuOperator lam α x) := by
  rw [almostMathieuOperator_def, qpSchrodingerOp_def]
  exact hasAndersonLocalization_discreteSchrodinger_of_poly_bound_exp_decay
    (qpPotential α (almostMathieuPotentialFun lam) x)
    fun E u hu_ne hu_sol hu_poly ↦
      almostMathieu_generalized_eigenfunction_exp_decay hα hlam hdio hnr hu_ne hu_sol hu_poly

end Dynamics

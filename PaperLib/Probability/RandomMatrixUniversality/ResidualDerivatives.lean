module

public import PaperLib.Probability.RandomMatrixUniversality.InterpCumulantEngine

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Residual Derivatives and Good-Event Stability Helpers

Shared (under standard Lean axioms) derivative bounds, continuity, and good-event stability helpers
for the entrywise
resolvent residual `R_{ab} = (z + m_N) G_{ab} + δ_{ab}` and the averaged semicircle residual
`R̄ = m_N^2 + z m_N + 1`, used by both `LocalSemicircleMoments` and `LocalSemicircleAvg`.

1. **Derivative bounds** for `normTrace`, `entryResidual`, and `avgResidual`, plus Ward-factor
   first/second derivative bounds along `S_{ak}` and `A_{ak}`.
2. **Good-event set `goodHermSet`**, stability under rank-2 perturbations, continuity of
   `Y ↦ iteratedDeriv ℓ`, and indicator-majorant integral bounds for Stein--Cumulant remainders.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexRD (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Derivative Bounds for `entryResidual` and `avgResidual` -/
section ResidualDerivatives

variable {N : ℕ}

/-- Smoothness of `t ↦ normTrace (A + t • B) z`. -/
theorem contDiff_normTrace {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ normTrace (A + t • B) z) := by
  have htr : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹.trace) := by
    let trCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
      (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
    simpa [trCLM, Function.comp_def, Matrix.perturbedResolvent_def] using
      trCLM.contDiff.comp (Matrix.contDiff_perturbedResolvent hA hB hz)
  simpa [normTrace_def] using contDiff_const.mul htr

/-- Smoothness of `t ↦ entryResidual (A + t • B) z a b`. -/
theorem contDiff_entryResidual {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a b : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ entryResidual (A + t • B) z a b) := by
  have hG : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ a b) := by
    simpa [Matrix.perturbedResolvent_def] using
      Matrix.contDiff_perturbedResolvent_apply hA hB hz a b
  simpa [entryResidual_def] using
    ((contDiff_const.add (contDiff_normTrace hA hB hz)).mul hG).add contDiff_const

/-- Smoothness of `t ↦ avgResidual (A + t • B) z`. -/
theorem contDiff_avgResidual {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ avgResidual (A + t • B) z) := by
  have hm := contDiff_normTrace hA hB hz
  have heq : (fun t : ℝ ↦ avgResidual (A + t • B) z) =
      fun t ↦ normTrace (A + t • B) z * normTrace (A + t • B) z +
        z * normTrace (A + t • B) z + 1 := funext fun t ↦ avgResidual_def _ _
  rw [heq]
  exact ((hm.mul hm).add (contDiff_const.mul hm)).add contDiff_const

/-- Adding a constant does not change positive-order `iteratedDeriv`. -/
theorem iteratedDeriv_add_const_succ {f : ℝ → ℂ} {m : ℕ} {t : ℝ} (c : ℂ)
    (hf : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞) f t) :
    iteratedDeriv (m + 1) (fun s : ℝ ↦ f s + c) t = iteratedDeriv (m + 1) f t := by
  have h := iteratedDeriv_add (n := m + 1) (f := f) (g := fun _ : ℝ ↦ c) hf contDiffAt_const
  have hc : iteratedDeriv (m + 1) (fun _ : ℝ ↦ c) t = 0 := by rw [iteratedDeriv_const]; simp
  simpa [Pi.add_def, hc] using h

/-- Adding a constant on the left does not change positive-order `iteratedDeriv`. -/
theorem iteratedDeriv_const_add_succ {f : ℝ → ℂ} {m : ℕ} {t : ℝ} (c : ℂ)
    (hf : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞) f t) :
    iteratedDeriv (m + 1) (fun s : ℝ ↦ c + f s) t = iteratedDeriv (m + 1) f t := by
  have heq : (fun s : ℝ ↦ c + f s) = fun s ↦ f s + c := funext fun s ↦ add_comm _ _
  rw [heq]
  exact iteratedDeriv_add_const_succ c hf

/-- Explicit `ℓ`-th derivative bound for `normTrace` (`ℓ ≥ 1`) along a unit rank-2 Hermitian `B`. -/
theorem norm_iteratedDeriv_normTrace_succ_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) {i j : Fin N} {M : ℝ}
    (hM : 0 ≤ M) (hsupp : ∀ p q, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) → B p q = 0)
    (hBij : ‖B i j‖ ≤ 1) (hBji : ‖B j i‖ ≤ 1) (m : ℕ) (t : ℝ)
    (hGt : ∀ p q, ‖(A + t • B - z • 1)⁻¹ p q‖ ≤ M) :
    ‖iteratedDeriv (m + 1) (fun s : ℝ ↦ normTrace (A + s • B) z) t‖ ≤
      ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ (m + 1) / ((N : ℝ) * z.im) := by
  have htr_cd : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) := by
    let trCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
      (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
    have htop : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) := by
      simpa [trCLM, Function.comp_def, Matrix.perturbedResolvent_def] using
        trCLM.contDiff.comp (Matrix.contDiff_perturbedResolvent hA hB hz.ne')
    exact htop.of_le (by norm_cast; exact le_top)
  have htr : iteratedDeriv (m + 1) (fun s : ℝ ↦ normTrace (A + s • B) z) t =
      ((N : ℂ)⁻¹) * iteratedDeriv (m + 1) (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) t := by
    have heq : (fun s : ℝ ↦ normTrace (A + s • B) z) =
        fun s ↦ ((N : ℂ)⁻¹) * (A + s • B - z • 1)⁻¹.trace := funext fun s ↦ normTrace_def _ _
    rw [heq]
    exact iteratedDeriv_const_mul ((N : ℂ)⁻¹) htr_cd.contDiffAt
  rw [htr, norm_mul, norm_inv, Complex.norm_natCast]
  have hbd := norm_iteratedDeriv_resolvent_trace_succ_le_of_entry_bound hA hB hz hM hsupp hBij
    hBji m t hGt
  calc (N : ℝ)⁻¹ * ‖iteratedDeriv (m + 1) (fun s : ℝ ↦ (A + s • B - z • 1)⁻¹.trace) t‖
      ≤ (N : ℝ)⁻¹ * (((m + 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ (m + 1) / z.im) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ = ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ (m + 1) / ((N : ℝ) * z.im) := by ring

/-- Entry-bound estimate on `iteratedDeriv (m + 1) (entryResidual · z a b) t` when `1 ≤ N η`. -/
theorem norm_iteratedDeriv_entryResidual_succ_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {i j : Fin N} {M Cz : ℝ} (hM : 1 ≤ M) (hCz : 1 ≤ Cz)
    (hsupp : ∀ p q, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) → B p q = 0)
    (hBij : ‖B i j‖ ≤ 1) (hBji : ‖B j i‖ ≤ 1) (m : ℕ) (t : ℝ)
    (hGt : ∀ p q, ‖(A + t • B - z • 1)⁻¹ p q‖ ≤ M)
    (hCzt : ‖z + normTrace (A + t • B) z‖ ≤ Cz) (a b : Fin N) :
    ‖iteratedDeriv (m + 1) (fun s : ℝ ↦ entryResidual (A + s • B) z a b) t‖ ≤
      ((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (Cz + M) * M ^ (m + 2) := by
  let g0 : ℝ → ℂ := fun s ↦ z + normTrace (A + s • B) z
  let g1 : ℝ → ℂ := fun s ↦ (A + s • B - z • 1)⁻¹ a b
  have hg0 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g0 :=
    (contDiff_const.add (contDiff_normTrace hA hB hz.ne')).of_le (by norm_cast; exact le_top)
  have hg1 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g1 :=
    (by simpa [Matrix.perturbedResolvent_def] using
      Matrix.contDiff_perturbedResolvent_apply hA hB hz.ne' a b : ContDiff ℝ (⊤ : ℕ∞) g1).of_le
        (by norm_cast; exact le_top)
  have hadd : iteratedDeriv (m + 1) (fun s : ℝ ↦ entryResidual (A + s • B) z a b) t =
      iteratedDeriv (m + 1) (fun s : ℝ ↦ g0 s * g1 s) t := by
    let c : ℂ := (1 : Matrix (Fin N) (Fin N) ℂ) a b
    have heq : (fun s : ℝ ↦ entryResidual (A + s • B) z a b) = fun s ↦ g0 s * g1 s + c :=
      funext fun s ↦ entryResidual_def _ _ _ _
    rw [heq]
    exact iteratedDeriv_add_const_succ c (hg0.mul hg1).contDiffAt
  rw [hadd]
  let h : Fin 2 → ℝ → ℂ := ![g0, g1]
  have hprod : (fun s : ℝ ↦ g0 s * g1 s) = fun s ↦ ∏ r : Fin 2, h r s := funext fun s ↦ by
    simp [h, Fin.prod_univ_two]
  rw [hprod, iteratedDeriv_finset_prod (m + 1) (fun r ↦ by fin_cases r <;> assumption) t]
  have hterm (σ : Fin (m + 1) → Fin 2) :
      ‖∏ r : Fin 2, iteratedDeriv (Finset.univ.filter fun u ↦ σ u = r).card (h r) t‖ ≤
        ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (Cz + M) * M ^ (m + 2) := by
    rw [Fin.prod_univ_two, norm_mul]
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize hc0 : (Finset.univ.filter fun u : Fin (m + 1) ↦ σ u = 0).card = c0
    generalize hc1 : (Finset.univ.filter fun u : Fin (m + 1) ↦ σ u = 1).card = c1
    have hsum : c0 + c1 = m + 1 := by
      rw [← hc0, ← hc1]
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun u : Fin (m + 1) ↦ σ u = 0)
      have hnot : (Finset.univ.filter fun u : Fin (m + 1) ↦ ¬σ u = 0) =
          Finset.univ.filter fun u : Fin (m + 1) ↦ σ u = 1 := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := (σ u).isLt; omega
      rw [hnot, Finset.card_univ, Fintype.card_fin] at this; exact this
    have h1 := norm_iteratedDeriv_resolvent_apply_le_of_entry_bound hA hB hz.ne' (by linarith)
      hsupp hBij hBji c1 t hGt a b
    have hfac : (c0.factorial : ℝ) * (c1.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      have := Nat.factorial_mul_factorial_dvd_factorial_add c0 c1
      rw [hsum] at this
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) this
    rcases c0 with _ | k0
    · have hc1_eq : c1 = m + 1 := by omega
      subst hc1_eq
      rw [iteratedDeriv_zero]
      calc ‖g0 t‖ * ‖iteratedDeriv (m + 1) g1 t‖
          ≤ Cz * (((m + 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ (m + 1 + 1)) :=
            mul_le_mul hCzt h1 (norm_nonneg _) (by linarith)
        _ ≤ (Cz + M) * (((m + 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ (m + 2)) := by
            gcongr; linarith
        _ = ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (Cz + M) * M ^ (m + 2) := by ring
    · have h0' : iteratedDeriv (k0 + 1) g0 t =
          iteratedDeriv (k0 + 1) (fun s : ℝ ↦ normTrace (A + s • B) z) t :=
        iteratedDeriv_const_add_succ z
          ((contDiff_normTrace hA hB hz.ne').of_le (by norm_cast; exact le_top)).contDiffAt
      have h0 : ‖iteratedDeriv (k0 + 1) g0 t‖ ≤
          ((k0 + 1).factorial : ℝ) * 2 ^ (k0 + 1) * M ^ (k0 + 1) := by
        rw [h0']
        exact (norm_iteratedDeriv_normTrace_succ_le hA hB hz (by linarith) hsupp hBij hBji k0 t
          hGt).trans (div_le_self (by positivity) hNη)
      have hpow2 : (2 : ℝ) ^ (k0 + 1) * 2 ^ c1 = 2 ^ (m + 1) := by rw [← pow_add, hsum]
      have hpowM : M ^ (k0 + 1) * M ^ (c1 + 1) = M ^ (m + 2) := by
        rw [← pow_add]; congr 1; omega
      have hM_le : (1 : ℝ) ≤ Cz + M := by linarith
      calc ‖iteratedDeriv (k0 + 1) g0 t‖ * ‖iteratedDeriv c1 g1 t‖
          ≤ (((k0 + 1).factorial : ℝ) * 2 ^ (k0 + 1) * M ^ (k0 + 1)) *
              ((c1.factorial : ℝ) * 2 ^ c1 * M ^ (c1 + 1)) :=
            mul_le_mul h0 h1 (norm_nonneg _) (by positivity)
        _ = ((k0 + 1).factorial : ℝ) * (c1.factorial : ℝ) *
              (2 ^ (k0 + 1) * 2 ^ c1) * (M ^ (k0 + 1) * M ^ (c1 + 1)) := by ring
        _ ≤ ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ (m + 2) := by
            rw [hpow2, hpowM]; gcongr
        _ ≤ ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (Cz + M) * M ^ (m + 2) := by
            have : (0 : ℝ) ≤ ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ (m + 2) := by positivity
            nlinarith
  calc ‖∑ σ : Fin (m + 1) → Fin 2,
          ∏ r : Fin 2, iteratedDeriv (Finset.univ.filter fun u ↦ σ u = r).card (h r) t‖
      ≤ ∑ σ : Fin (m + 1) → Fin 2,
          ‖∏ r : Fin 2, iteratedDeriv (Finset.univ.filter fun u ↦ σ u = r).card (h r) t‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Fin (m + 1) → Fin 2,
          ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (Cz + M) * M ^ (m + 2) :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = ((2 : ℝ) ^ (m + 1)) *
          (((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (Cz + M) * M ^ (m + 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = ((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (Cz + M) * M ^ (m + 2) := by
        rw [show (4 : ℝ) ^ (m + 1) = 2 ^ (m + 1) * 2 ^ (m + 1) by rw [← mul_pow]; norm_num]; ring

/-- Entry-bound estimate on `iteratedDeriv s (avgResidual · z) t` for `s ≥ 1` and `1 ≤ N η`. -/
theorem norm_iteratedDeriv_avgResidual_succ_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {i j : Fin N} {M B0 : ℝ} (hM : 1 ≤ M) (hB0 : 0 ≤ B0)
    (hsupp : ∀ p q, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) → B p q = 0)
    (hBij : ‖B i j‖ ≤ 1) (hBji : ‖B j i‖ ≤ 1) (m : ℕ) (t : ℝ)
    (hGt : ∀ p q, ‖(A + t • B - z • 1)⁻¹ p q‖ ≤ M)
    (hB0t : ‖2 * normTrace (A + t • B) z + z‖ ≤ B0) :
    ‖iteratedDeriv (m + 1) (fun s : ℝ ↦ avgResidual (A + s • B) z) t‖ ≤
      2 * ((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (B0 + M / ((N : ℝ) * z.im)) *
        M ^ (m + 1) / ((N : ℝ) * z.im) := by
  let mt : ℝ → ℂ := fun s ↦ normTrace (A + s • B) z
  have hmt : ContDiff ℝ (⊤ : ℕ∞) mt := contDiff_normTrace hA hB hz.ne'
  have hderiv_avg : deriv (fun s : ℝ ↦ avgResidual (A + s • B) z) =
      fun s ↦ (2 * mt s + z) * deriv mt s := by
    funext s
    have hdm := (hmt.differentiable (by simp)).differentiableAt (x := s)
    have heq : (fun u : ℝ ↦ avgResidual (A + u • B) z) =
        fun u ↦ mt u * mt u + z * mt u + 1 := funext fun u ↦ avgResidual_def _ _
    rw [heq]
    have h1 : HasDerivAt (fun u ↦ mt u * mt u) (deriv mt s * mt s + mt s * deriv mt s) s :=
      hdm.hasDerivAt.mul hdm.hasDerivAt
    have h2 : HasDerivAt (fun u ↦ z * mt u) (z * deriv mt s) s :=
      hdm.hasDerivAt.const_mul z
    have h3 : HasDerivAt (fun u ↦ mt u * mt u + z * mt u + 1)
        ((deriv mt s * mt s + mt s * deriv mt s) + z * deriv mt s + 0) s :=
      (h1.add h2).add (hasDerivAt_const s (1 : ℂ))
    rw [h3.deriv]; ring
  rw [iteratedDeriv_succ', hderiv_avg]
  let g0 : ℝ → ℂ := fun s ↦ 2 * mt s + z
  let g1 : ℝ → ℂ := fun s ↦ deriv mt s
  have hg0 : ContDiff ℝ (m : ℕ∞) g0 :=
    ((contDiff_const.mul hmt).add contDiff_const).of_le (by norm_cast; exact le_top)
  have hg1 : ContDiff ℝ (m : ℕ∞) g1 :=
    ((contDiff_infty_iff_deriv.mp hmt).2).of_le (by norm_cast; exact le_top)
  let h : Fin 2 → ℝ → ℂ := ![g0, g1]
  have hprod : (fun s : ℝ ↦ (2 * mt s + z) * deriv mt s) = fun s ↦ ∏ r : Fin 2, h r s :=
    funext fun s ↦ by simp [h, g0, g1, Fin.prod_univ_two]
  rw [hprod, iteratedDeriv_finset_prod m (fun r ↦ by fin_cases r <;> assumption) t]
  have hNη_pos : (0 : ℝ) < (N : ℝ) * z.im := lt_of_lt_of_le zero_lt_one hNη
  have hterm (σ : Fin m → Fin 2) :
      ‖∏ r : Fin 2, iteratedDeriv (Finset.univ.filter fun u ↦ σ u = r).card (h r) t‖ ≤
        4 * ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (B0 + M / ((N : ℝ) * z.im)) *
          M ^ (m + 1) / ((N : ℝ) * z.im) := by
    rw [Fin.prod_univ_two, norm_mul]
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize hc0 : (Finset.univ.filter fun u : Fin m ↦ σ u = 0).card = c0
    generalize hc1 : (Finset.univ.filter fun u : Fin m ↦ σ u = 1).card = c1
    have hsum : c0 + c1 = m := by
      rw [← hc0, ← hc1]
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun u : Fin m ↦ σ u = 0)
      have hnot : (Finset.univ.filter fun u : Fin m ↦ ¬σ u = 0) =
          Finset.univ.filter fun u : Fin m ↦ σ u = 1 := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := (σ u).isLt; omega
      rw [hnot, Finset.card_univ, Fintype.card_fin] at this; exact this
    have h1_eq : iteratedDeriv c1 g1 t = iteratedDeriv (c1 + 1) mt t :=
      (iteratedDeriv_succ' (f := mt) (n := c1)).symm ▸ rfl
    have h1 : ‖iteratedDeriv c1 g1 t‖ ≤
        ((c1 + 1).factorial : ℝ) * 2 ^ (c1 + 1) * M ^ (c1 + 1) / ((N : ℝ) * z.im) := by
      rw [h1_eq]
      exact norm_iteratedDeriv_normTrace_succ_le hA hB hz (by linarith) hsupp hBij hBji c1 t hGt
    rcases c0 with _ | k0
    · have hc1_eq : c1 = m := by omega
      rw [hc1_eq] at h1 ⊢
      rw [iteratedDeriv_zero]
      have hnonneg : 0 ≤ ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (B0 + M / ((N : ℝ) * z.im)) *
          M ^ (m + 1) / ((N : ℝ) * z.im) := by positivity
      calc ‖g0 t‖ * ‖iteratedDeriv m g1 t‖
          ≤ B0 * (((m + 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ (m + 1) / ((N : ℝ) * z.im)) :=
            mul_le_mul hB0t h1 (norm_nonneg _) hB0
        _ ≤ (B0 + M / ((N : ℝ) * z.im)) *
              (((m + 1).factorial : ℝ) * 2 ^ (m + 1) * M ^ (m + 1) / ((N : ℝ) * z.im)) := by
            gcongr; linarith [div_nonneg (by linarith : (0 : ℝ) ≤ M) hNη_pos.le]
        _ = ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (B0 + M / ((N : ℝ) * z.im)) *
              M ^ (m + 1) / ((N : ℝ) * z.im) := by ring
        _ ≤ 4 * (((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (B0 + M / ((N : ℝ) * z.im)) *
              M ^ (m + 1) / ((N : ℝ) * z.im)) := by linarith
        _ = 4 * ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (B0 + M / ((N : ℝ) * z.im)) *
              M ^ (m + 1) / ((N : ℝ) * z.im) := by ring
    · have h0_eq : iteratedDeriv (k0 + 1) g0 t = 2 * iteratedDeriv (k0 + 1) mt t := by
        have hmtk : ContDiff ℝ ((k0 + 1 : ℕ) : ℕ∞) mt := hmt.of_le (by norm_cast; exact le_top)
        rw [iteratedDeriv_add_const_succ z (contDiff_const.mul hmtk).contDiffAt,
          iteratedDeriv_const_mul (2 : ℂ) hmtk.contDiffAt]
      have h0 : ‖iteratedDeriv (k0 + 1) g0 t‖ ≤
          2 * (((k0 + 1).factorial : ℝ) * 2 ^ (k0 + 1) * M ^ (k0 + 1) / ((N : ℝ) * z.im)) := by
        rw [h0_eq, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left
          (norm_iteratedDeriv_normTrace_succ_le hA hB hz (by linarith) hsupp hBij hBji k0 t hGt)
          zero_le_two
      have hsum1 : (k0 + 1) + (c1 + 1) = m + 1 := by omega
      have hfac : ((k0 + 1).factorial : ℝ) * ((c1 + 1).factorial : ℝ) ≤
          ((m + 1).factorial : ℝ) := by
        have := Nat.factorial_mul_factorial_dvd_factorial_add (k0 + 1) (c1 + 1)
        rw [hsum1] at this
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) this
      have hpow2 : (2 : ℝ) * (2 ^ (k0 + 1) * 2 ^ (c1 + 1)) ≤ 4 * 2 ^ (m + 1) := by
        rw [← pow_add, hsum1]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (m + 1)]
      have hpowM : M ^ (k0 + 1) * M ^ (c1 + 1) ≤ M * M ^ (m + 1) := by
        rw [← pow_add, hsum1]
        exact le_mul_of_one_le_left (by positivity) hM
      calc ‖iteratedDeriv (k0 + 1) g0 t‖ * ‖iteratedDeriv c1 g1 t‖
          ≤ (2 * (((k0 + 1).factorial : ℝ) * 2 ^ (k0 + 1) * M ^ (k0 + 1) / ((N : ℝ) * z.im))) *
              (((c1 + 1).factorial : ℝ) * 2 ^ (c1 + 1) * M ^ (c1 + 1) / ((N : ℝ) * z.im)) :=
            mul_le_mul h0 h1 (norm_nonneg _) (by positivity)
        _ = (((k0 + 1).factorial : ℝ) * ((c1 + 1).factorial : ℝ)) *
              (2 * (2 ^ (k0 + 1) * 2 ^ (c1 + 1))) *
              ((M ^ (k0 + 1) * M ^ (c1 + 1)) / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) := by ring
        _ ≤ ((m + 1).factorial : ℝ) * (4 * 2 ^ (m + 1)) *
              ((M * M ^ (m + 1)) / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) := by gcongr
        _ = ((m + 1).factorial : ℝ) * (4 * 2 ^ (m + 1)) *
              (M / ((N : ℝ) * z.im)) * M ^ (m + 1) / ((N : ℝ) * z.im) := by ring
        _ ≤ ((m + 1).factorial : ℝ) * (4 * 2 ^ (m + 1)) *
              (B0 + M / ((N : ℝ) * z.im)) * M ^ (m + 1) / ((N : ℝ) * z.im) := by
            gcongr; linarith
        _ = 4 * ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (B0 + M / ((N : ℝ) * z.im)) *
              M ^ (m + 1) / ((N : ℝ) * z.im) := by ring
  calc ‖∑ σ : Fin m → Fin 2,
          ∏ r : Fin 2, iteratedDeriv (Finset.univ.filter fun u ↦ σ u = r).card (h r) t‖
      ≤ ∑ σ : Fin m → Fin 2,
          ‖∏ r : Fin 2, iteratedDeriv (Finset.univ.filter fun u ↦ σ u = r).card (h r) t‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Fin m → Fin 2,
          4 * ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * (B0 + M / ((N : ℝ) * z.im)) *
            M ^ (m + 1) / ((N : ℝ) * z.im) := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = ((2 : ℝ) ^ m) * (4 * ((m + 1).factorial : ℝ) * 2 ^ (m + 1) *
          (B0 + M / ((N : ℝ) * z.im)) * M ^ (m + 1) / ((N : ℝ) * z.im)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = 2 * ((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (B0 + M / ((N : ℝ) * z.im)) *
          M ^ (m + 1) / ((N : ℝ) * z.im) := by
        have h4 : (4 : ℝ) ^ (m + 1) = 2 ^ (m + 1) * 2 ^ (m + 1) := by rw [← mul_pow]; norm_num
        rw [h4, pow_succ]; ring

private lemma rankTwo_mul_apply_sum_bound {A B : Matrix (Fin N) (Fin N) ℂ}
    {a k : Fin N} (hak : a ≠ k)
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {M : ℝ} (hM : 0 ≤ M) (hG : ∀ u v, ‖A u v‖ ≤ M) (b : Fin N) :
    ‖(A * (B * A) ^ 2) k b‖ ≤ 2 * M ^ 2 * (‖A k a‖ + ‖A a k‖ + ‖A k b‖) := by
  have h1 (u v : Fin N) : ‖B u v‖ ≤ 1 := by
    rcases hB with rfl | rfl
    · exact (Matrix.norm_apply_le_l2_opNorm _ u v).trans
        (Matrix.l2_opNorm_symmElementary_le_one a k)
    · exact (Matrix.norm_apply_le_l2_opNorm _ u v).trans
        (Matrix.l2_opNorm_skewHermitianElementary_le_one a k)
  have hsupp (p q : Fin N) (hp : p ≠ a ∨ q ≠ k) (hq : p ≠ k ∨ q ≠ a) : B p q = 0 := by
    have h1s : Matrix.single a k (1 : ℂ) p q = 0 := by
      rcases hp with h | h <;> simp [h.symm]
    have h2s : Matrix.single k a (1 : ℂ) p q = 0 := by
      rcases hq with h | h <;> simp [h.symm]
    rcases hB with rfl | rfl
    · rw [Matrix.symmElementary_of_ne hak, Matrix.add_apply, h1s, h2s, add_zero]
    · rw [Matrix.skewHermitianElementary_of_ne hak, Matrix.smul_apply, Matrix.sub_apply,
        h1s, h2s, sub_zero, smul_zero]
  have hsum2 (f : Fin N → Fin N → ℂ) :
      ∑ u : Fin N, ∑ v : Fin N, B u v * f u v = B a k * f a k + B k a * f k a := by
    rw [Finset.sum_eq_add a k hak]
    · rw [Finset.sum_eq_single k (fun v _ hv ↦ by rw [hsupp a v (Or.inr hv) (Or.inl hak), zero_mul])
          (by simp),
        Finset.sum_eq_single a
          (fun v _ hv ↦ by rw [hsupp k v (Or.inl hak.symm) (Or.inr hv), zero_mul]) (by simp)]
    · intro u _ ⟨hua, huk⟩
      exact Finset.sum_eq_zero fun v _ ↦ by rw [hsupp u v (Or.inl hua) (Or.inl huk), zero_mul]
    · simp
    · simp
  have hexp : (A * (B * A) ^ 2) k b =
      B a k * (B a k * (A k a * A k a * A k b) + B k a * (A k a * A k k * A a b)) +
      B k a * (B a k * (A k k * A a a * A k b) + B k a * (A k k * A a k * A a b)) := by
    rw [sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    trans ∑ u₁ : Fin N, ∑ v₁ : Fin N, B u₁ v₁ *
        (∑ u₂ : Fin N, ∑ v₂ : Fin N, B u₂ v₂ * (A k u₁ * A v₁ u₂ * A v₂ b))
    · simp_rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext v₂
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      conv_lhs =>
        arg 2; ext v₂
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ by ring
    · simp_rw [hsum2]
  rw [hexp]
  have hb1 : ‖B a k * (B a k * (A k a * A k a * A k b))‖ ≤ M ^ 2 * ‖A k a‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖B a k‖ * (‖B a k‖ * (‖A k a‖ * ‖A k a‖ * ‖A k b‖))
        ≤ 1 * (1 * (‖A k a‖ * M * M)) := by
            gcongr
            · exact h1 a k
            · exact h1 a k
            · exact hG k a
            · exact hG k b
      _ = M ^ 2 * ‖A k a‖ := by ring
  have hb2 : ‖B a k * (B k a * (A k a * A k k * A a b))‖ ≤ M ^ 2 * ‖A k a‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖B a k‖ * (‖B k a‖ * (‖A k a‖ * ‖A k k‖ * ‖A a b‖))
        ≤ 1 * (1 * (‖A k a‖ * M * M)) := by
            gcongr
            · exact h1 a k
            · exact h1 k a
            · exact hG k k
            · exact hG a b
      _ = M ^ 2 * ‖A k a‖ := by ring
  have hb3 : ‖B k a * (B a k * (A k k * A a a * A k b))‖ ≤ M ^ 2 * ‖A k b‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖B k a‖ * (‖B a k‖ * (‖A k k‖ * ‖A a a‖ * ‖A k b‖))
        ≤ 1 * (1 * (M * M * ‖A k b‖)) := by
            gcongr
            · exact h1 k a
            · exact h1 a k
            · exact hG k k
            · exact hG a a
      _ = M ^ 2 * ‖A k b‖ := by ring
  have hb4 : ‖B k a * (B k a * (A k k * A a k * A a b))‖ ≤ M ^ 2 * ‖A a k‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖B k a‖ * (‖B k a‖ * (‖A k k‖ * ‖A a k‖ * ‖A a b‖))
        ≤ 1 * (1 * (M * ‖A a k‖ * M)) := by
            gcongr
            · exact h1 k a
            · exact h1 k a
            · exact hG k k
            · exact hG a b
      _ = M ^ 2 * ‖A a k‖ := by ring
  have hrew :
      B a k * (B a k * (A k a * A k a * A k b) + B k a * (A k a * A k k * A a b)) +
      B k a * (B a k * (A k k * A a a * A k b) + B k a * (A k k * A a k * A a b)) =
      (B a k * (B a k * (A k a * A k a * A k b)) + B a k * (B k a * (A k a * A k k * A a b))) +
      (B k a * (B a k * (A k k * A a a * A k b)) + B k a * (B k a * (A k k * A a k * A a b))) := by
    ring
  rw [hrew]
  calc ‖(B a k * (B a k * (A k a * A k a * A k b)) + B a k * (B k a * (A k a * A k k * A a b))) +
        (B k a * (B a k * (A k k * A a a * A k b)) + B k a * (B k a * (A k k * A a k * A a b)))‖
      ≤ (‖B a k * (B a k * (A k a * A k a * A k b))‖ +
          ‖B a k * (B k a * (A k a * A k k * A a b))‖) +
        (‖B k a * (B a k * (A k k * A a a * A k b))‖ +
          ‖B k a * (B k a * (A k k * A a k * A a b))‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (M ^ 2 * ‖A k a‖ + M ^ 2 * ‖A k a‖) + (M ^ 2 * ‖A k b‖ + M ^ 2 * ‖A a k‖) := by linarith
    _ ≤ 2 * M ^ 2 * (‖A k a‖ + ‖A a k‖ + ‖A k b‖) := by
        nlinarith [sq_nonneg M, norm_nonneg (A a k), norm_nonneg (A k b)]

/-- **Second-derivative Ward-factor bound on `G_{kb}`**: for `B ∈ {S_{ak}, A_{ak}}` (`a ≠ k`),
`‖∂_B^2 G_{kb}‖ ≤ 4 M^2 (‖G_{ka}‖ + ‖G_{ak}‖ + ‖G_{kb}‖)`. -/
theorem norm_iteratedDeriv_two_resolvent_apply_ward_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {a k : Fin N} (hak : a ≠ k)
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {M : ℝ} (hM : 0 ≤ M) (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M) (b : Fin N) :
    ‖iteratedDeriv 2 (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ k b) 0‖ ≤
      4 * M ^ 2 * (‖(A - z • 1)⁻¹ k a‖ + ‖(A - z • 1)⁻¹ a k‖ + ‖(A - z • 1)⁻¹ k b‖) := by
  have hBh : B.IsHermitian := by
    rcases hB with rfl | rfl
    · exact Matrix.isHermitian_symmElementary a k
    · exact Matrix.isHermitian_skewHermitianElementary a k
  rw [iteratedDeriv_resolvent_apply_zero hA hBh hz 2 k b, norm_mul,
    show ‖(-1 : ℂ) ^ 2 * ((2 : ℕ).factorial : ℂ)‖ = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left
    (rankTwo_mul_apply_sum_bound hak hB hM hG b) zero_le_two).trans_eq (by ring)

/-- First derivative of `normTrace` along `S_{ak}` or `A_{ak}` (`a ≠ k`) bounded by `G^2`. -/
theorem norm_deriv_normTrace_ward_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {a k : Fin N} (hak : a ≠ k)
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k) :
    ‖deriv (fun t : ℝ ↦ normTrace (A + t • B) z) 0‖ ≤
      (N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
        ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) := by
  have hBh : B.IsHermitian := by
    rcases hB with rfl | rfl
    · exact Matrix.isHermitian_symmElementary a k
    · exact Matrix.isHermitian_skewHermitianElementary a k
  have htr_diff : DifferentiableAt ℝ (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹.trace) 0 := by
    let trCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
      (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹.trace) := by
      simpa [trCLM, Function.comp_def, Matrix.perturbedResolvent_def] using
        trCLM.contDiff.comp (Matrix.contDiff_perturbedResolvent hA hBh hz)
    exact (hcd.differentiable (by simp)).differentiableAt
  have hd : deriv (fun t : ℝ ↦ normTrace (A + t • B) z) 0 =
      ((N : ℂ)⁻¹) * (-((A - z • 1)⁻¹ * (B * (A - z • 1)⁻¹)).trace) := by
    have heq : (fun t : ℝ ↦ normTrace (A + t • B) z) =
        fun t ↦ ((N : ℂ)⁻¹) * (A + t • B - z • 1)⁻¹.trace := funext fun t ↦ normTrace_def _ _
    rw [heq, deriv_const_mul _ htr_diff]
    have htr := iteratedDeriv_resolvent_trace_zero hA hBh hz 1
    rw [iteratedDeriv_one, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
      neg_one_mul] at htr
    rw [htr]
  rw [hd, norm_mul, norm_inv, Complex.norm_natCast, norm_neg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  let G := (A - z • 1)⁻¹
  have hcyc : (G * (B * G)).trace = (B * (G * G)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [show (A - z • 1)⁻¹ * (B * (A - z • 1)⁻¹) = G * (B * G) from rfl, hcyc]
  have htr_single (i j : Fin N) (X : Matrix (Fin N) (Fin N) ℂ) :
      (Matrix.single i j (1 : ℂ) * X).trace = X j i := by
    rw [Matrix.trace, Finset.sum_eq_single i]
    · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp
      · intro c _ hcj; simp [Ne.symm hcj]
      · simp
    · intro c _ hci
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun d _ ↦ by simp [Ne.symm hci]
    · simp
  rcases hB with rfl | rfl
  · rw [Matrix.symmElementary_of_ne hak, Matrix.add_mul, Matrix.trace_add, htr_single, htr_single]
    exact norm_add_le _ _
  · rw [Matrix.skewHermitianElementary_of_ne hak, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.trace_smul, Matrix.trace_sub, htr_single, htr_single, smul_eq_mul, norm_mul,
      Complex.norm_I, one_mul]
    exact norm_sub_le _ _

/-- First derivative of `entryResidual · z a b` along `S_{ak}` or `A_{ak}` (`a ≠ k`). -/
theorem norm_deriv_entryResidual_ward_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {a k : Fin N} (hak : a ≠ k)
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {M Cz : ℝ} (hM : 0 ≤ M) (hCz : 0 ≤ Cz)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M) (hCzt : ‖z + normTrace A z‖ ≤ Cz) (b : Fin N) :
    ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B) z a b) 0‖ ≤
      (Cz + 1) * M * (‖(A - z • 1)⁻¹ k b‖ + ‖(A - z • 1)⁻¹ a k‖ +
        (N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
          ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)) := by
  have hBh : B.IsHermitian := by
    rcases hB with rfl | rfl
    · exact Matrix.isHermitian_symmElementary a k
    · exact Matrix.isHermitian_skewHermitianElementary a k
  have hd1 : DifferentiableAt ℝ (fun t : ℝ ↦ z + normTrace (A + t • B) z) 0 :=
    ((contDiff_const.add (contDiff_normTrace hA hBh hz)).differentiable (by simp)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ a b) 0 :=
    ((by simpa [Matrix.perturbedResolvent_def] using
      Matrix.contDiff_perturbedResolvent_apply hA hBh hz a b : ContDiff ℝ (⊤ : ℕ∞) _).differentiable
        (by simp)).differentiableAt
  have hd_eq : deriv (fun t : ℝ ↦ entryResidual (A + t • B) z a b) 0 =
      deriv (fun t : ℝ ↦ normTrace (A + t • B) z) 0 * (A - z • 1)⁻¹ a b +
        (z + normTrace A z) * deriv (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ a b) 0 := by
    have heq : (fun t : ℝ ↦ entryResidual (A + t • B) z a b) =
        fun t ↦ (z + normTrace (A + t • B) z) * (A + t • B - z • 1)⁻¹ a b +
          (1 : Matrix (Fin N) (Fin N) ℂ) a b := funext fun t ↦ entryResidual_def _ _ _ _
    rw [heq, deriv_add_const, deriv_fun_mul hd1 hd2, deriv_const_add]; simp
  have hdG : ‖deriv (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ a b) 0‖ ≤
      M * (‖(A - z • 1)⁻¹ k b‖ + ‖(A - z • 1)⁻¹ a k‖) := by
    rcases hB with rfl | rfl
    · rw [deriv_perturbedResolvent_symmElementary_of_ne hA hz hak a b, norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1 : ‖(A - z • 1)⁻¹ a a‖ * ‖(A - z • 1)⁻¹ k b‖ ≤ M * ‖(A - z • 1)⁻¹ k b‖ :=
        mul_le_mul_of_nonneg_right (hG a a) (norm_nonneg _)
      have h2 : ‖(A - z • 1)⁻¹ a k‖ * ‖(A - z • 1)⁻¹ a b‖ ≤ M * ‖(A - z • 1)⁻¹ a k‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hG a b) (norm_nonneg _)
      linarith
    · rw [deriv_perturbedResolvent_skewHermitianElementary_of_ne hA hz hak a b, norm_neg, norm_mul,
        Complex.norm_I, one_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1 : ‖(A - z • 1)⁻¹ a a‖ * ‖(A - z • 1)⁻¹ k b‖ ≤ M * ‖(A - z • 1)⁻¹ k b‖ :=
        mul_le_mul_of_nonneg_right (hG a a) (norm_nonneg _)
      have h2 : ‖(A - z • 1)⁻¹ a k‖ * ‖(A - z • 1)⁻¹ a b‖ ≤ M * ‖(A - z • 1)⁻¹ a k‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hG a b) (norm_nonneg _)
      linarith
  have hdtr := norm_deriv_normTrace_ward_le hA hz hak hB
  rw [hd_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 : ‖deriv (fun t : ℝ ↦ normTrace (A + t • B) z) 0‖ * ‖(A - z • 1)⁻¹ a b‖ ≤
      M * ((N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
        ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)) := by
    rw [mul_comm M]; exact mul_le_mul hdtr (hG a b) (norm_nonneg _) (by positivity)
  have h2 : ‖z + normTrace A z‖ * ‖deriv (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ a b) 0‖ ≤
      Cz * (M * (‖(A - z • 1)⁻¹ k b‖ + ‖(A - z • 1)⁻¹ a k‖)) :=
    mul_le_mul hCzt hdG (norm_nonneg _) hCz
  have h3 : (0 : ℝ) ≤ (N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
      ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) := by positivity
  have h4 : (0 : ℝ) ≤ ‖(A - z • 1)⁻¹ k b‖ + ‖(A - z • 1)⁻¹ a k‖ := by positivity
  have h1' : M * ((N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
      ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)) ≤
      (Cz + 1) * M * ((N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
      ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) h3
  have h2' : Cz * (M * (‖(A - z • 1)⁻¹ k b‖ + ‖(A - z • 1)⁻¹ a k‖)) ≤
      (Cz + 1) * M * (‖(A - z • 1)⁻¹ k b‖ + ‖(A - z • 1)⁻¹ a k‖) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) h4
  linarith

/-- First derivative of `avgResidual · z` along `S_{ak}` or `A_{ak}` (`a ≠ k`) in Ward form. -/
theorem norm_deriv_avgResidual_ward_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {a k : Fin N} (hak : a ≠ k)
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {B0 : ℝ} (hB0 : 0 ≤ B0) (hB0t : ‖2 * normTrace A z + z‖ ≤ B0) :
    ‖deriv (fun t : ℝ ↦ avgResidual (A + t • B) z) 0‖ ≤
      B0 * (N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
        ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) := by
  have hBh : B.IsHermitian := by
    rcases hB with rfl | rfl
    · exact Matrix.isHermitian_symmElementary a k
    · exact Matrix.isHermitian_skewHermitianElementary a k
  have hdm : DifferentiableAt ℝ (fun t : ℝ ↦ normTrace (A + t • B) z) 0 :=
    ((contDiff_normTrace hA hBh hz).differentiable (by simp)).differentiableAt
  have hd_eq : deriv (fun t : ℝ ↦ avgResidual (A + t • B) z) 0 =
      (2 * normTrace A z + z) * deriv (fun t : ℝ ↦ normTrace (A + t • B) z) 0 := by
    have h0 : normTrace (A + (0 : ℝ) • B) z = normTrace A z := by simp
    have ha := hdm.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ normTrace (A + t • B) z * normTrace (A + t • B) z +
        z * normTrace (A + t • B) z + 1)
        ((deriv (fun t : ℝ ↦ normTrace (A + t • B) z) 0 * normTrace A z +
          normTrace A z * deriv (fun t : ℝ ↦ normTrace (A + t • B) z) 0) +
          z * deriv (fun t : ℝ ↦ normTrace (A + t • B) z) 0 + 0) 0 := by
      have hraw := ((ha.mul ha).add (ha.const_mul z)).add (hasDerivAt_const 0 (1 : ℂ))
      rw [h0] at hraw
      exact hraw
    have heq : (fun t : ℝ ↦ avgResidual (A + t • B) z) =
        fun t ↦ normTrace (A + t • B) z * normTrace (A + t • B) z +
          z * normTrace (A + t • B) z + 1 := funext fun t ↦ avgResidual_def _ _
    rw [heq, h1.deriv]; ring
  rw [hd_eq, norm_mul, mul_assoc]
  exact mul_le_mul hB0t (norm_deriv_normTrace_ward_le hA hz hak hB) (norm_nonneg _) hB0

end ResidualDerivatives

/-! ### Section 2: Good-Event Matrix Set, Continuity, and Remainder Majorants -/
section GoodSetHelpers

variable {N : ℕ}

/-- Good-event set of matrices whose Hermitian projection has all resolvent entries at `z`
bounded in norm by `M0`. -/
def goodHermSet (N : ℕ) (z : ℂ) (M0 : ℝ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {Y | ∀ u v : Fin N, ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ M0}

@[simp]
theorem mem_goodHermSet_iff {z : ℂ} {M0 : ℝ} {Y : Matrix (Fin N) (Fin N) ℂ} :
    Y ∈ goodHermSet N z M0 ↔ ∀ u v : Fin N, ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ M0 := Iff.rfl

theorem mem_goodHermSet_of_isHermitian {z : ℂ} {M0 : ℝ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    A ∈ goodHermSet N z M0 ↔ ∀ u v : Fin N, ‖(A - z • 1)⁻¹ u v‖ ≤ M0 := by
  simp only [mem_goodHermSet_iff, hermPart_eq_self hA]

/-- `goodHermSet N z M0` is closed whenever `z.im ≠ 0`. -/
theorem isClosed_goodHermSet {z : ℂ} (hz : z.im ≠ 0) (M0 : ℝ) :
    IsClosed (goodHermSet N z M0) := by
  have heq : goodHermSet N z M0 =
      ⋂ u : Fin N, ⋂ v : Fin N, {Y | ‖(hermPart Y - z • 1)⁻¹ u v‖ ≤ M0} := by
    ext Y; simp [goodHermSet]
  rw [heq]
  refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ ?_
  have hcont : Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦ ‖(hermPart Y - z • 1)⁻¹ u v‖) :=
    continuous_norm.comp (((continuous_apply v).comp (continuous_apply u)).comp
      (continuous_resolvent_hermPart hz))
  exact isClosed_le hcont continuous_const

/-- `goodHermSet N z M0` is measurable whenever `z.im ≠ 0`. -/
theorem measurableSet_goodHermSet {z : ℂ} (hz : z.im ≠ 0) (M0 : ℝ) :
    MeasurableSet (goodHermSet N z M0) :=
  (isClosed_goodHermSet hz M0).measurableSet

/-- Global entry bound `‖(A - z • 1)⁻¹ u v‖ ≤ z.im⁻¹` for Hermitian `A` and `0 < z.im`. -/
theorem norm_resolvent_apply_le_inv_im {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (u v : Fin N) :
    ‖(A - z • 1)⁻¹ u v‖ ≤ z.im⁻¹ := by
  refine (Matrix.norm_apply_le_l2_opNorm _ u v).trans ?_
  simpa [abs_of_pos hz] using hA.l2_opNorm_inv_sub_smul_one_le hz.ne'

/-- Global bound `‖normTrace A z‖ ≤ z.im⁻¹` for Hermitian `A` and `0 < z.im`. -/
theorem norm_normTrace_le_inv_im {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    ‖normTrace A z‖ ≤ z.im⁻¹ := by
  rw [normTrace_def, norm_mul, norm_inv, Complex.norm_natCast]
  by_cases hN : N = 0
  · subst hN; simp [inv_nonneg.mpr hz.le]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have htr : ‖(A - z • 1)⁻¹.trace‖ ≤ (N : ℝ) * z.im⁻¹ := by
      rw [Matrix.trace]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ norm_resolvent_apply_le_inv_im hA hz i i).trans_eq ?_
      simp [Finset.sum_const]
    calc (N : ℝ)⁻¹ * ‖(A - z • 1)⁻¹.trace‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * z.im⁻¹) :=
          mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hNpos.le)
      _ = z.im⁻¹ := by field_simp [hNpos.ne']

/-- Bound `‖normTrace A z‖ ≤ M` whenever every resolvent entry is bounded by `M ≥ 0`. -/
theorem norm_normTrace_le_of_entry_bound {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M) :
    ‖normTrace A z‖ ≤ M := by
  rw [normTrace_def, norm_mul, norm_inv, Complex.norm_natCast]
  by_cases hN : N = 0
  · subst hN; simpa using hM
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have htr : ‖(A - z • 1)⁻¹.trace‖ ≤ (N : ℝ) * M := by
      rw [Matrix.trace]
      exact (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hG i i).trans_eq (by simp [Finset.sum_const]))
    calc (N : ℝ)⁻¹ * ‖(A - z • 1)⁻¹.trace‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * M) :=
          mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hNpos.le)
      _ = M := by field_simp [hNpos.ne']

/-- Rank-2 stability for `goodHermSet` along `S_{ak}` or `A_{ak}`. -/
theorem goodHermSet_add_smul_of_mem {z : ℂ} (hz : z.im ≠ 0) {a k : Fin N}
    {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {M0 t : ℝ} (hM0 : 0 < M0) (hsmall : 4 * |t| * M0 ≤ 1 / 2)
    {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y ∈ goodHermSet N z M0) :
    hermPart Y + t • B ∈ goodHermSet N z (2 * M0) := by
  have hBh : B.IsHermitian := by
    rcases hB with rfl | rfl
    · exact Matrix.isHermitian_symmElementary a k
    · exact Matrix.isHermitian_skewHermitianElementary a k
  have hsum_h : (hermPart Y + t • B).IsHermitian :=
    (isHermitian_hermPart Y).add (hBh.smul (by simp [IsSelfAdjoint]))
  rw [mem_goodHermSet_of_isHermitian hsum_h]
  rcases hB with rfl | rfl
  · exact (resolvent_symmElementary_stability (isHermitian_hermPart Y) hz a k hM0 hY hsmall).2.1
  · exact (resolvent_skewHermitianElementary_stability (isHermitian_hermPart Y) hz a k hM0 hY
      hsmall).2.1

/-- Chain rule for `iteratedDeriv` composed with scalar multiplication `s ↦ c * s`. -/
theorem iteratedDeriv_comp_real_mul (n : ℕ) (f : ℝ → ℂ) (c t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ f (c * s)) t = ((c ^ n : ℝ) : ℂ) * iteratedDeriv n f (c * t) := by
  induction n generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun s : ℝ ↦ f (c * s)) =
        fun u ↦ ((c ^ n : ℝ) : ℂ) * iteratedDeriv n f (c * u) := funext ih
    rw [hfun, deriv_const_mul_field]
    have hd : deriv (fun u : ℝ ↦ iteratedDeriv n f (c * u)) t =
        (c : ℂ) * deriv (iteratedDeriv n f) (c * t) := by
      have := deriv_comp_mul_left c (iteratedDeriv n f) t
      simpa [Complex.real_smul] using this
    rw [hd, pow_succ', Complex.ofReal_mul]; ring

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `Y ↦ iteratedDeriv ℓ (fun t ↦ (hermPart Y + t • B - z • 1)⁻¹ a b) 0`. -/
theorem continuous_iteratedDeriv_resolvent_apply_zero {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (ℓ : ℕ) (a b : Fin N) :
    Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ (hermPart Y + t • B - z • 1)⁻¹ a b) 0) := by
  have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ (hermPart Y + t • B - z • 1)⁻¹ a b) 0) =
      fun Y ↦ (-1 : ℂ) ^ ℓ * (ℓ.factorial : ℂ) *
        (((hermPart Y - z • 1)⁻¹ * (B * (hermPart Y - z • 1)⁻¹) ^ ℓ) a b) :=
    funext fun Y ↦ iteratedDeriv_resolvent_apply_zero (isHermitian_hermPart Y) hB hz ℓ a b
  rw [heq]
  have hG := continuous_resolvent_hermPart (N := N) hz
  have hmat : Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      (hermPart Y - z • 1)⁻¹ * (B * (hermPart Y - z • 1)⁻¹) ^ ℓ) :=
    hG.mul ((continuous_const.mul hG).pow ℓ)
  have happly : Continuous (fun X : Matrix (Fin N) (Fin N) ℂ ↦ X a b) :=
    (continuous_apply b).comp (continuous_apply a)
  exact continuous_const.mul (happly.comp hmat)

/-- Continuity of `Y ↦ iteratedDeriv ℓ (fun t ↦ normTrace (hermPart Y + t • B) z) 0`. -/
theorem continuous_iteratedDeriv_normTrace_zero {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (ℓ : ℕ) :
    Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ normTrace (hermPart Y + t • B) z) 0) := by
  have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ normTrace (hermPart Y + t • B) z) 0) =
      fun Y ↦ ((N : ℂ)⁻¹) * ∑ i : Fin N,
        iteratedDeriv ℓ (fun t : ℝ ↦ (hermPart Y + t • B - z • 1)⁻¹ i i) 0 := by
    funext Y
    have hcd : ∀ i : Fin N, ContDiff ℝ (ℓ : ℕ∞)
        (fun t : ℝ ↦ (hermPart Y + t • B - z • 1)⁻¹ i i) := fun i ↦
      (by simpa [Matrix.perturbedResolvent_def] using
        Matrix.contDiff_perturbedResolvent_apply (isHermitian_hermPart Y) hB hz i i :
          ContDiff ℝ (⊤ : ℕ∞) _).of_le (by norm_cast; exact le_top)
    have hfn : (fun t : ℝ ↦ normTrace (hermPart Y + t • B) z) =
        fun t ↦ ((N : ℂ)⁻¹) * ∑ i : Fin N, (hermPart Y + t • B - z • 1)⁻¹ i i :=
      funext fun t ↦ by rw [normTrace_def, Matrix.trace]; rfl
    rw [hfn, iteratedDeriv_const_mul ((N : ℂ)⁻¹) (ContDiff.sum fun i _ ↦ hcd i).contDiffAt]
    congr 1
    have hsum_eq : (fun t : ℝ ↦ ∑ i : Fin N, (hermPart Y + t • B - z • 1)⁻¹ i i) =
        ∑ i : Fin N, fun t : ℝ ↦ (hermPart Y + t • B - z • 1)⁻¹ i i :=
      funext fun t ↦ by simp [Finset.sum_apply]
    rw [hsum_eq]
    exact iteratedDeriv_sum (I := Finset.univ) (x := (0 : ℝ)) (fun i _ ↦ (hcd i).contDiffAt)
  rw [heq]
  exact continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦
    continuous_iteratedDeriv_resolvent_apply_zero hB hz ℓ i i)

/-- Continuity of `Y ↦ iteratedDeriv ℓ (fun t ↦ entryResidual (hermPart Y + t • B) z a b) 0`. -/
theorem continuous_iteratedDeriv_entryResidual_zero {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (ℓ : ℕ) (a b : Fin N) :
    Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ entryResidual (hermPart Y + t • B) z a b) 0) := by
  rcases ℓ with _ | m
  · simp only [iteratedDeriv_zero, zero_smul, add_zero]
    have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦ entryResidual (hermPart Y) z a b) =
        fun Y ↦ (z + normTrace (hermPart Y) z) * (hermPart Y - z • 1)⁻¹ a b +
          (1 : Matrix (Fin N) (Fin N) ℂ) a b := funext fun Y ↦ entryResidual_def _ _ _ _
    rw [heq]
    have hm := by
      simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
        continuous_iteratedDeriv_normTrace_zero (N := N) hB hz 0
    have hg := by
      simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
        continuous_iteratedDeriv_resolvent_apply_zero (N := N) hB hz 0 a b
    exact ((continuous_const.add hm).mul hg).add continuous_const
  · have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv (m + 1) (fun t : ℝ ↦ entryResidual (hermPart Y + t • B) z a b) 0) =
        fun Y ↦ ∑ σ : Fin (m + 1) → Fin 2,
          iteratedDeriv (Finset.univ.filter fun u ↦ σ u = 0).card
            (fun t : ℝ ↦ z + normTrace (hermPart Y + t • B) z) 0 *
          iteratedDeriv (Finset.univ.filter fun u ↦ σ u = 1).card
            (fun t : ℝ ↦ (hermPart Y + t • B - z • 1)⁻¹ a b) 0 := by
      funext Y
      let g0 : ℝ → ℂ := fun t ↦ z + normTrace (hermPart Y + t • B) z
      let g1 : ℝ → ℂ := fun t ↦ (hermPart Y + t • B - z • 1)⁻¹ a b
      have hg0 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g0 :=
        (contDiff_const.add (contDiff_normTrace (isHermitian_hermPart Y) hB hz)).of_le
          (by norm_cast; exact le_top)
      have hg1 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g1 :=
        (by simpa [Matrix.perturbedResolvent_def] using
          Matrix.contDiff_perturbedResolvent_apply (isHermitian_hermPart Y) hB hz a b :
            ContDiff ℝ (⊤ : ℕ∞) g1).of_le (by norm_cast; exact le_top)
      have hfn : (fun t : ℝ ↦ entryResidual (hermPart Y + t • B) z a b) =
          fun t ↦ g0 t * g1 t + (1 : Matrix (Fin N) (Fin N) ℂ) a b :=
        funext fun t ↦ entryResidual_def _ _ _ _
      rw [hfn, iteratedDeriv_add_const_succ _ (hg0.mul hg1).contDiffAt]
      let h : Fin 2 → ℝ → ℂ := ![g0, g1]
      have hprod : (fun t : ℝ ↦ g0 t * g1 t) = fun t ↦ ∏ r : Fin 2, h r t :=
        funext fun t ↦ by simp [h, Fin.prod_univ_two]
      rw [hprod, iteratedDeriv_finset_prod (m + 1) (fun r ↦ by fin_cases r <;> assumption) 0]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [h, g0, g1, Fin.prod_univ_two]
    rw [heq]
    refine continuous_sum_finset Finset.univ fun σ _ ↦ Continuous.mul ?_
      (continuous_iteratedDeriv_resolvent_apply_zero hB hz _ a b)
    generalize (Finset.univ.filter fun u : Fin (m + 1) ↦ σ u = 0).card = c0
    rcases c0 with _ | k0
    · simp only [iteratedDeriv_zero, zero_smul, add_zero]
      exact continuous_const.add (by
        simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
          continuous_iteratedDeriv_normTrace_zero (N := N) hB hz 0)
    · have hc : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
          iteratedDeriv (k0 + 1) (fun t : ℝ ↦ z + normTrace (hermPart Y + t • B) z) 0) =
          fun Y ↦ iteratedDeriv (k0 + 1) (fun t : ℝ ↦ normTrace (hermPart Y + t • B) z) 0 :=
        funext fun Y ↦ iteratedDeriv_const_add_succ z
          ((contDiff_normTrace (isHermitian_hermPart Y) hB hz).of_le
            (by norm_cast; exact le_top)).contDiffAt
      rw [hc]
      exact continuous_iteratedDeriv_normTrace_zero hB hz (k0 + 1)

/-- Continuity of `Y ↦ iteratedDeriv ℓ (fun t ↦ avgResidual (hermPart Y + t • B) z) 0`. -/
theorem continuous_iteratedDeriv_avgResidual_zero {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (ℓ : ℕ) :
    Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ avgResidual (hermPart Y + t • B) z) 0) := by
  have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ avgResidual (hermPart Y + t • B) z) 0) =
      fun Y ↦ (∑ σ : Fin ℓ → Fin 2,
        iteratedDeriv (Finset.univ.filter fun u ↦ σ u = 0).card
          (fun t : ℝ ↦ normTrace (hermPart Y + t • B) z) 0 *
        iteratedDeriv (Finset.univ.filter fun u ↦ σ u = 1).card
          (fun t : ℝ ↦ normTrace (hermPart Y + t • B) z) 0) +
        z * iteratedDeriv ℓ (fun t : ℝ ↦ normTrace (hermPart Y + t • B) z) 0 +
        iteratedDeriv ℓ (fun _ : ℝ ↦ (1 : ℂ)) 0 := by
    funext Y
    let mt : ℝ → ℂ := fun t ↦ normTrace (hermPart Y + t • B) z
    have hmt : ContDiff ℝ (ℓ : ℕ∞) mt :=
      (contDiff_normTrace (isHermitian_hermPart Y) hB hz).of_le (by norm_cast; exact le_top)
    have hfn : (fun t : ℝ ↦ avgResidual (hermPart Y + t • B) z) =
        fun t ↦ (mt t * mt t + z * mt t) + (1 : ℂ) := funext fun t ↦ avgResidual_def _ _
    rw [hfn]
    have h1 := iteratedDeriv_add (n := ℓ) (x := (0 : ℝ)) (f := fun t ↦ mt t * mt t + z * mt t)
      (g := fun _ : ℝ ↦ (1 : ℂ)) ((hmt.mul hmt).add (contDiff_const.mul hmt)).contDiffAt
      contDiffAt_const
    have h2 := iteratedDeriv_add (n := ℓ) (x := (0 : ℝ)) (f := fun t ↦ mt t * mt t)
      (g := fun t ↦ z * mt t) (hmt.mul hmt).contDiffAt (contDiff_const.mul hmt).contDiffAt
    change iteratedDeriv ℓ ((fun t ↦ mt t * mt t + z * mt t) + fun _ ↦ (1 : ℂ)) 0 = _
    rw [h1]
    change iteratedDeriv ℓ ((fun t ↦ mt t * mt t) + fun t ↦ z * mt t) 0 + _ = _
    rw [h2, iteratedDeriv_const_mul z hmt.contDiffAt]
    congr 2
    let h : Fin 2 → ℝ → ℂ := ![mt, mt]
    have hprod : (fun t : ℝ ↦ mt t * mt t) = fun t ↦ ∏ r : Fin 2, h r t :=
      funext fun t ↦ by simp [h, Fin.prod_univ_two]
    rw [hprod, iteratedDeriv_finset_prod ℓ (fun r ↦ by fin_cases r <;> exact hmt) 0]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [h, mt, Fin.prod_univ_two]
  rw [heq]
  refine ((continuous_sum_finset Finset.univ fun σ _ ↦
    (continuous_iteratedDeriv_normTrace_zero hB hz _).mul
      (continuous_iteratedDeriv_normTrace_zero hB hz _)).add
    (continuous_const.mul (continuous_iteratedDeriv_normTrace_zero hB hz ℓ))).add continuous_const

/-- Indicator majorant on `goodHermSet N z (2 * M0)` for Stein--Cumulant remainders:
equals `K_good` on `goodHermSet N z (2 * M0)` and `K_good + K_bad` outside, with clean
measurability, boundedness, and expectation bound in terms of
`P.real {ω | M ω ∉ goodHermSet N z M0}`. -/
theorem integral_goodHerm_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    {X : Ω → ℝ} {B : Matrix (Fin N) (Fin N) ℂ} {a k : Fin N}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {z : ℂ} (hz : z.im ≠ 0) {c R M0 K_good K_bad : ℝ}
    (hM0 : 0 < M0) (hKg : 0 ≤ K_good) (hKb : 0 ≤ K_bad)
    (hM_herm : ∀ ω, (M ω).IsHermitian) (hM_meas : Measurable M)
    (hX_meas : Measurable X) (hX_bd : ∀ ω, |c * X ω| ≤ R)
    (hsmall : 4 * R * M0 ≤ 1 / 2) :
    let F : Matrix (Fin N) (Fin N) ℂ → ℝ :=
      fun Y ↦ K_good + (goodHermSet N z (2 * M0))ᶜ.indicator (fun _ ↦ K_bad) Y
    Measurable F ∧ (∀ Y, |F Y| ≤ K_good + K_bad) ∧
      ∫ ω, F (M ω - (c * X ω) • B) ∂P ≤
        K_good + K_bad * P.real {ω | M ω ∉ goodHermSet N z M0} := by
  intro F
  have hmeas_set := (measurableSet_goodHermSet (N := N) hz (2 * M0)).compl
  have hF_meas : Measurable F := measurable_const.add (measurable_const.indicator hmeas_set)
  have hF_bd (Y : Matrix (Fin N) (Fin N) ℂ) : |F Y| ≤ K_good + K_bad := by
    dsimp only [F]
    by_cases hY : Y ∈ (goodHermSet N z (2 * M0))ᶜ
    · rw [Set.indicator_of_mem hY, abs_of_nonneg (add_nonneg hKg hKb)]
    · rw [Set.indicator_of_notMem hY, add_zero, abs_of_nonneg hKg]; linarith
  refine ⟨hF_meas, hF_bd, ?_⟩
  have hbad_meas : MeasurableSet {ω | M ω ∉ goodHermSet N z M0} :=
    (measurableSet_goodHermSet hz M0).compl.preimage hM_meas
  have hY_meas : Measurable (fun ω ↦ M ω - (c * X ω) • B) :=
    hM_meas.sub ((measurable_const.mul hX_meas).smul measurable_const)
  have hint_lhs : Integrable (fun ω ↦ F (M ω - (c * X ω) • B)) P :=
    (integrable_const (K_good + K_bad)).mono' (hF_meas.comp hY_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hF_bd _)
  have hint_rhs : Integrable (fun ω ↦ K_good +
      {ω | M ω ∉ goodHermSet N z M0}.indicator (fun _ ↦ K_bad) ω) P :=
    (integrable_const K_good).add ((integrable_const K_bad).indicator hbad_meas)
  have hpt (ω : Ω) : F (M ω - (c * X ω) • B) ≤
      K_good + {ω | M ω ∉ goodHermSet N z M0}.indicator (fun _ ↦ K_bad) ω := by
    dsimp only [F]
    by_cases hω : M ω ∈ goodHermSet N z M0
    · have hmem : M ω - (c * X ω) • B ∈ goodHermSet N z (2 * M0) := by
        have heq : M ω - (c * X ω) • B = hermPart (M ω) + (-(c * X ω)) • B := by
          rw [hermPart_eq_self (hM_herm ω), neg_smul, sub_eq_add_neg]
        rw [heq]
        refine goodHermSet_add_smul_of_mem hz hB hM0 ?_ hω
        rw [abs_neg]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hX_bd ω) (by norm_num))
          hM0.le).trans hsmall
      have hnot1 : M ω - (c * X ω) • B ∉ (goodHermSet N z (2 * M0))ᶜ := by simpa using hmem
      have hnot2 : ω ∉ {ω | M ω ∉ goodHermSet N z M0} := by simpa using hω
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    · have hmem_bad : ω ∈ {ω | M ω ∉ goodHermSet N z M0} := hω
      rw [Set.indicator_of_mem hmem_bad]
      by_cases hY : M ω - (c * X ω) • B ∈ (goodHermSet N z (2 * M0))ᶜ
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY]; linarith
  calc ∫ ω, F (M ω - (c * X ω) • B) ∂P
      ≤ ∫ ω, (K_good + {ω | M ω ∉ goodHermSet N z M0}.indicator (fun _ ↦ K_bad) ω) ∂P :=
        integral_mono hint_lhs hint_rhs hpt
    _ = K_good + K_bad * P.real {ω | M ω ∉ goodHermSet N z M0} := by
        rw [integral_add (integrable_const K_good) ((integrable_const K_bad).indicator hbad_meas),
          integral_const, integral_indicator_const _ hbad_meas, smul_eq_mul, smul_eq_mul,
          probReal_univ, one_mul, mul_comm]

end GoodSetHelpers

end ProbabilityTheory

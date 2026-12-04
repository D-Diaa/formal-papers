module

public import PaperLib.NumberTheory.Analytic.LargeSieve.MontgomeryVaughan

import PaperLib.NumberTheory.Sieve.MultiplicativeLargeSieve
import PaperLib.NumberTheory.Prime.LargeSieveBrunTitchmarsh.RisingSunMaximal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Sharp Additive, Arithmetic, and Weighted Farey Large Sieve Inequalities

This module establishes the sharp Montgomery–Vaughan–Selberg additive large sieve in dual and
bundled primal–dual forms, the sharp arithmetic large sieve for sifted sets and finite-set
intersections, the weighted periodic cosecant Hilbert inequality with explicit constant
$c = 49 / 25 < 2$, and the resulting weighted Farey large sieve inequality, all proved under
standard Lean axioms.

## Main declarations

- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.dualLargeSieve_wellSpacedFreq_sharp` and
  `PaperLib.NumberTheory.LargeSieveSelbergPiltz.additiveLargeSieve_wellSpacedFreq_dualBound`: sharp
  dual and bundled primal–dual additive large sieve bounds.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.arithmeticLargeSieve_siftedSet_residueBound` and
  `PaperLib.NumberTheory.LargeSieveSelbergPiltz.arithmeticLargeSieve_finsetInter_residueBound`:
  sharp arithmetic large sieve bounds with explicit denominator lower bound $L(Q; \omega) \ge 1$.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.weightedFareyHilbert_cscKernel_bound` and
  `PaperLib.NumberTheory.LargeSieveSelbergPiltz.weightedFareyLargeSieve_sharp`: weighted periodic
  cosecant Hilbert inequality and weighted Farey large sieve with explicit constant $c = 49 / 25$.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.additiveLargeSieve_equispaced_equality_wit`: exact
  equispaced equality witness.
-/

public section

open scoped Finset

namespace PaperLib.NumberTheory.LargeSieveSelbergPiltz

/-! ### 1. Sharp Primal, Dual, and Arithmetic Large Sieve Inequalities -/

/-- **Sharp Montgomery–Vaughan–Selberg additive large sieve (dual form)**: for any
$\delta \in (0, 1]$, any $\delta$-well-spaced family $\alpha : \iota \to \mathbb{R}$ modulo $1$,
$M \in \mathbb{Z}$, $N \ge 1$, and $v : \iota \to \mathbb{C}$,
$\sum_{n = M + 1}^{M + N} |\sum_i v_i e(n\alpha_i)|^2 \le (N - 1 + \delta^{-1}) \sum_i |v_i|^2$.
Proved from the Selberg–Beurling / Vaaler primal bound by Cauchy–Schwarz adjoint duality. -/
theorem dualLargeSieve_wellSpacedFreq_sharp {ι : Type*} [Fintype ι]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {α : ι → ℝ} (hα : LargeSieve.IsWellSpacedModOne δ α)
    (M : ℤ) {N : ℕ} (hN : 1 ≤ N) (v : ι → ℂ) :
    ∑ n ∈ Finset.Ioc M (M + N), ‖∑ i : ι, v i * CircleMethod.stdExp ((n : ℝ) * α i)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ i : ι, ‖v i‖ ^ 2 := by
  let T : ℝ :=
    ∑ n ∈ Finset.Ioc M (M + N), ‖∑ i : ι, v i * CircleMethod.stdExp ((n : ℝ) * α i)‖ ^ 2
  have hC_nn : 0 ≤ (N : ℝ) - 1 + δ⁻¹ := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [inv_pos.mpr hδ0]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ T) with hT0 | hT_pos
  · rw [← hT0]; exact mul_nonneg hC_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · let c : ℤ → ℂ := fun n ↦ star (∑ i : ι, v i * CircleMethod.stdExp ((n : ℝ) * α i))
    have hc_norm : ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 = T :=
      Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; rw [Complex.norm_conj]
    have hT_eq : (T : ℂ) = ∑ i : ι, v i * CircleMethod.trigPoly c M N (α i) := by
      calc (T : ℂ) = ∑ n ∈ Finset.Ioc M (M + N),
              c n * ∑ i : ι, v i * CircleMethod.stdExp ((n : ℝ) * α i) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp [c]; rw [Complex.conj_mul', Complex.ofReal_pow]
        _ = ∑ n ∈ Finset.Ioc M (M + N), ∑ i : ι,
              v i * (c n * CircleMethod.stdExp ((n : ℝ) * α i)) :=
            Finset.sum_congr rfl fun n _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i : ι, v i * CircleMethod.trigPoly c M N (α i) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [CircleMethod.trigPoly_def, Finset.mul_sum]
    have htri : T ≤ ∑ i : ι, ‖v i‖ * ‖CircleMethod.trigPoly c M N (α i)‖ := by
      calc T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT_pos]
        _ ≤ ∑ i : ι, ‖v i * CircleMethod.trigPoly c M N (α i)‖ := by
              rw [hT_eq]; exact norm_sum_le _ _
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
    have hcs : T ^ 2 ≤
        (∑ i : ι, ‖v i‖ ^ 2) * ∑ i : ι, ‖CircleMethod.trigPoly c M N (α i)‖ ^ 2 :=
      (pow_le_pow_left₀ hT_pos.le htri 2).trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    have hprim := LargeSieve.montgomery_vaughan_additive_large_sieve hδ0 hδ1 hα c M hN
    rw [hc_norm] at hprim
    have hbound : T ^ 2 ≤ ((N : ℝ) - 1 + δ⁻¹) * (∑ i : ι, ‖v i‖ ^ 2) * T :=
      hcs.trans ((mul_le_mul_of_nonneg_left hprim
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by ring))
    rw [sq] at hbound
    exact le_of_mul_le_mul_right hbound hT_pos

/-- **Sharp Montgomery–Vaughan–Selberg additive large sieve (bundled primal and dual pair)**:
combines the Selberg–Beurling / Vaaler primal bound with its Cauchy–Schwarz adjoint dual for any
$\delta \in (0, 1]$ and $N \ge 1$. -/
theorem additiveLargeSieve_wellSpacedFreq_dualBound {ι : Type*} [Fintype ι]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {α : ι → ℝ} (hα : LargeSieve.IsWellSpacedModOne δ α)
    (M : ℤ) {N : ℕ} (hN : 1 ≤ N) (c : ℤ → ℂ) (v : ι → ℂ) :
    (∑ i : ι, ‖CircleMethod.trigPoly c M N (α i)‖ ^ 2 ≤
        ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2) ∧
    (∑ n ∈ Finset.Ioc M (M + N), ‖∑ i : ι, v i * CircleMethod.stdExp ((n : ℝ) * α i)‖ ^ 2 ≤
        ((N : ℝ) - 1 + δ⁻¹) * ∑ i : ι, ‖v i‖ ^ 2) :=
  ⟨LargeSieve.montgomery_vaughan_additive_large_sieve hδ0 hδ1 hα c M hN,
    dualLargeSieve_wellSpacedFreq_sharp hδ0 hδ1 hα M hN v⟩

/-- **Sharp arithmetic large sieve for sifted sets**: if $A \subseteq (M, M + N]$ is
$\omega$-sifted up to $Q$ with $N, Q \ge 1$, then $L(Q; \omega) \ge 1$ and
$|A| \le (N - 1 + Q^2) / L(Q; \omega) \le (N + Q^2) / L(Q; \omega)$. -/
theorem arithmeticLargeSieve_siftedSet_residueBound {M : ℤ} {N Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    {ω : ℕ → ℕ} {A : Finset ℤ} (hA : LargeSieve.IsSiftedUpTo M N Q ω A) :
    1 ≤ LargeSieve.largeSieveDenom Q ω ∧
      (#A : ℝ) ≤ ((N : ℝ) - 1 + (Q : ℝ) ^ 2) / LargeSieve.largeSieveDenom Q ω ∧
      (#A : ℝ) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) / LargeSieve.largeSieveDenom Q ω := by
  have hL : 1 ≤ LargeSieve.largeSieveDenom Q ω :=
    LargeSieve.one_le_largeSieveDenom hQ fun p hp hpr ↦
      ((LargeSieve.isSiftedUpTo_iff.mp hA).2 p hp hpr).1
  have hsharp := LargeSieve.montgomery_vaughan_arithmetic_large_sieve hN hQ hA
  refine ⟨hL, hsharp, hsharp.trans ?_⟩
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **Sharp arithmetic large sieve for finite-set intersections**: for any finite set
$\mathcal{A} \subseteq \mathbb{Z}$ whose intersection $\mathcal{A} \cap (M, M + N]$ avoids at
least $\omega(p) < p$ residue classes modulo every prime $p \le Q$ ($N, Q \ge 1$),
$|\mathcal{A} \cap (M, M + N]| \le (N - 1 + Q^2) / L(Q; \omega)$. -/
theorem arithmeticLargeSieve_finsetInter_residueBound {M : ℤ} {N Q : ℕ} (hN : 1 ≤ N)
    (hQ : 1 ≤ Q) {ω : ℕ → ℕ} (𝒜 : Finset ℤ)
    (hω : ∀ p ≤ Q, p.Prime →
      ω p < p ∧
        ω p ≤ Nat.card {h : ZMod p // ∀ n ∈ 𝒜 ∩ Finset.Ioc M (M + N), (n : ZMod p) ≠ h}) :
    (#(𝒜 ∩ Finset.Ioc M (M + N)) : ℝ) ≤
      ((N : ℝ) - 1 + (Q : ℝ) ^ 2) / LargeSieve.largeSieveDenom Q ω :=
  (arithmeticLargeSieve_siftedSet_residueBound hN hQ
    (LargeSieve.isSiftedUpTo_iff.mpr ⟨fun _ hn ↦ (Finset.mem_inter.mp hn).2, hω⟩)).2.1

/-! ### 2. Weighted Farey Cosecant Hilbert Inequality and Weighted Farey Large Sieve -/

private lemma csc_grid_pair_diff_bound {Δ η δr δs : ℝ} {Lr Ls : ℕ}
    (hη : 0 < η) (hδr : 0 < δr) (hδs : 0 < δs)
    (hLr_ge : 350 ≤ Lr) (hLs_ge : 350 ≤ Ls)
    (hLr_hi : 2 * (Lr : ℝ) * η ≤ (7 / 10 : ℝ) * δr)
    (hLs_hi : 2 * (Ls : ℝ) * η ≤ (7 / 10 : ℝ) * δs)
    (hΔ_ge : max δr δs ≤ Δ) (h1Δ_ge : max δr δs ≤ 1 - Δ) :
    let Mr : ℝ := 2 * (Lr : ℝ) + 1
    let Ms : ℝ := 2 * (Ls : ℝ) + 1
    let C_cub : ℝ := (Real.pi)⁻¹ * (49 / 100 : ℝ) *
      (117 / 1400 + (100 / 51 : ℝ) * (49 / 100) * (117 / 5600 + 3 * (117 / 1400) ^ 2))
    let C_rem : ℝ := Real.pi ^ 2 / 2 * (49 / 100 : ℝ) * (117 / 1400)
    |(Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
        ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ),
          (Real.sin (Real.pi * (Δ + ((k - l : ℤ) : ℝ) * η)))⁻¹ -
        (Real.sin (Real.pi * Δ))⁻¹| ≤
      C_cub * (δr ^ 2 + δs ^ 2) * ((Δ ^ 3)⁻¹ + ((1 - Δ) ^ 3)⁻¹) +
        C_rem * (δr ^ 2 + δs ^ 2) := by
  intro Mr Ms C_cub C_rem
  have hMr : 0 < Mr := by dsimp [Mr]; positivity
  have hMs : 0 < Ms := by dsimp [Ms]; positivity
  have hΔ0 : 0 < Δ := hδr.trans_le ((le_max_left _ _).trans hΔ_ge)
  have hΔ1 : Δ < 1 := by linarith [hδr, le_max_left δr δs, h1Δ_ge]
  have h1Δ0 : 0 < 1 - Δ := by linarith
  have h7r : (0 : ℝ) < (7 / 10 : ℝ) * δr := by positivity
  have h7s : (0 : ℝ) < (7 / 10 : ℝ) * δs := by positivity
  obtain ⟨hm2_r, hm4_r⟩ := grid_moment_bounds hη hδr hLr_ge hLr_hi
  obtain ⟨hm2_s, hm4_s⟩ := grid_moment_bounds hη hδs hLs_ge hLs_hi
  set S2r := Mr⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ), ((k : ℝ) * η / ((7 / 10 : ℝ) * δr)) ^ 2
  set S2s := Ms⁻¹ * ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), ((l : ℝ) * η / ((7 / 10 : ℝ) * δs)) ^ 2
  set S4r := Mr⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ), ((k : ℝ) * η / ((7 / 10 : ℝ) * δr)) ^ 4
  set S4s := Ms⁻¹ * ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), ((l : ℝ) * η / ((7 / 10 : ℝ) * δs)) ^ 4
  have hS2r_nn : 0 ≤ S2r :=
    mul_nonneg (inv_nonneg.mpr hMr.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS2s_nn : 0 ≤ S2s :=
    mul_nonneg (inv_nonneg.mpr hMs.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS2r_eq : ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ), ((k : ℝ) * η / ((7 / 10 : ℝ) * δr)) ^ 2 =
    Mr * S2r := by
    dsimp [S2r]; rw [mul_inv_cancel_left₀ hMr.ne']
  have hS2s_eq : ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), ((l : ℝ) * η / ((7 / 10 : ℝ) * δs)) ^ 2 =
    Ms * S2s := by
    dsimp [S2s]; rw [mul_inv_cancel_left₀ hMs.ne']
  have hS4r_eq : ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ), ((k : ℝ) * η / ((7 / 10 : ℝ) * δr)) ^ 4 =
    Mr * S4r := by
    dsimp [S4r]; rw [mul_inv_cancel_left₀ hMr.ne']
  have hS4s_eq : ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), ((l : ℝ) * η / ((7 / 10 : ℝ) * δs)) ^ 4 =
    Ms * S4s := by
    dsimp [S4s]; rw [mul_inv_cancel_left₀ hMs.ne']
  have havg_e2 : (Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
      ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (((k - l : ℤ) : ℝ) * η) ^ 2 ≤
      (49 / 100 : ℝ) * (117 / 1400) * (δr ^ 2 + δs ^ 2) := by
    have h1 : ∀ k l : ℤ, (((k - l : ℤ) : ℝ) * η) ^ 2 =
        ((7 / 10 : ℝ) * δr) ^ 2 * ((k : ℝ) * η / ((7 / 10 : ℝ) * δr)) ^ 2 +
        ((7 / 10 : ℝ) * δs) ^ 2 * ((l : ℝ) * η / ((7 / 10 : ℝ) * δs)) ^ 2 -
        2 * η ^ 2 * (k : ℝ) * (l : ℝ) := fun k l ↦ by
      push_cast; field_simp [h7r.ne', h7s.ne']; ring
    have heq : (Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
        ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (((k - l : ℤ) : ℝ) * η) ^ 2 =
        (49 / 100 : ℝ) * (δr ^ 2 * S2r + δs ^ 2 * S2s) := by
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        (sum_Icc_int_moments Ls).2.1, mul_zero, Finset.sum_const_zero, sub_zero,
        Finset.sum_const, nsmul_eq_mul, (sum_Icc_int_moments Lr).1,
        (sum_Icc_int_moments Ls).1, ← Finset.mul_sum, hS2r_eq, hS2s_eq]
      dsimp [Mr, Ms]; field_simp [hMr.ne', hMs.ne']; ring
    rw [heq]; nlinarith [sq_nonneg δr, sq_nonneg δs]
  have havg_e4 : ∀ {D : ℝ}, max δr δs ≤ D →
      (Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
        ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (((k - l : ℤ) : ℝ) * η) ^ 4 / D ^ 2 ≤
      (49 / 100 : ℝ) ^ 2 * (117 / 5600 + 3 * (117 / 1400) ^ 2) * (δr ^ 2 + δs ^ 2) := by
    intro D hD
    have hD0 : 0 < D := hδr.trans_le ((le_max_left _ _).trans hD)
    have h1 : ∀ k l : ℤ, (((k - l : ℤ) : ℝ) * η) ^ 4 =
        (49 / 100 : ℝ) ^ 2 * (δr ^ 4 * ((k : ℝ) * η / ((7 / 10 : ℝ) * δr)) ^ 4 +
          6 * δr ^ 2 * δs ^ 2 * ((k : ℝ) * η / ((7 / 10 : ℝ) * δr)) ^ 2 *
            ((l : ℝ) * η / ((7 / 10 : ℝ) * δs)) ^ 2 +
          δs ^ 4 * ((l : ℝ) * η / ((7 / 10 : ℝ) * δs)) ^ 4) -
        (4 * η ^ 4 * (k : ℝ) ^ 3 * (l : ℝ) + 4 * η ^ 4 * (k : ℝ) * (l : ℝ) ^ 3) := fun k l ↦ by
      push_cast; field_simp [h7r.ne', h7s.ne']; ring
    have hdiv : (Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
        ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (((k - l : ℤ) : ℝ) * η) ^ 4 / D ^ 2 =
        ((Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
          ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (((k - l : ℤ) : ℝ) * η) ^ 4) / D ^ 2 := by
      simp_rw [← Finset.sum_div]; ring
    have heq4 : (Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
        ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (((k - l : ℤ) : ℝ) * η) ^ 4 =
        (49 / 100 : ℝ) ^ 2 * (δr ^ 4 * S4r + 6 * δr ^ 2 * δs ^ 2 * S2r * S2s + δs ^ 4 * S4s) := by
      have hsum_eq : ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
          ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (((k - l : ℤ) : ℝ) * η) ^ 4 =
          (49 / 100 : ℝ) ^ 2 * (δr ^ 4 * (Ms * (Mr * S4r)) +
            6 * δr ^ 2 * δs ^ 2 * (Mr * S2r) * (Ms * S2s) + δs ^ 4 * (Mr * (Ms * S4s))) := by
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hc1 : ∑ x ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
            4 * η ^ 4 * (x : ℝ) ^ 3 * ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (l : ℝ) = 0 := by
          simp only [(sum_Icc_int_moments Ls).2.1, mul_zero, Finset.sum_const_zero]
        have hc2 : ∑ x ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
            4 * η ^ 4 * (x : ℝ) * ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (l : ℝ) ^ 3 = 0 := by
          simp only [(sum_Icc_int_moments Ls).2.2.1, mul_zero, Finset.sum_const_zero]
        have ha : ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ), ∑ _l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ),
            ((k : ℝ) * η / ((7 / 10 : ℝ) * δr)) ^ 4 = Ms * (Mr * S4r) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, (sum_Icc_int_moments Ls).1, ← Finset.mul_sum,
            hS4r_eq]; rfl
        have hb : ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
            ((k : ℝ) * η / ((7 / 10 : ℝ) * δr)) ^ 2 *
              ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), ((l : ℝ) * η / ((7 / 10 : ℝ) * δs)) ^ 2 =
            (Mr * S2r) * (Ms * S2s) := by
          rw [← Finset.sum_mul, hS2r_eq, hS2s_eq]
        have hc : ∑ _k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ), ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ),
            ((l : ℝ) * η / ((7 / 10 : ℝ) * δs)) ^ 4 = Mr * (Ms * S4s) := by
          rw [hS4s_eq, Finset.sum_const, nsmul_eq_mul, (sum_Icc_int_moments Lr).1]
        have hb' : ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
            6 * δr ^ 2 * δs ^ 2 * ((k : ℝ) * η / ((7 / 10 : ℝ) * δr)) ^ 2 *
              ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), ((l : ℝ) * η / ((7 / 10 : ℝ) * δs)) ^ 2 =
            6 * δr ^ 2 * δs ^ 2 * (Mr * S2r) * (Ms * S2s) := by
          simp_rw [mul_assoc (6 * δr ^ 2 * δs ^ 2), ← Finset.mul_sum, hb]
        rw [hc1, hc2, add_zero, sub_zero]; congr 1
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [ha, hb', hc]
      rw [hsum_eq]; field_simp [hMr.ne', hMs.ne']
    rw [hdiv, heq4, div_le_iff₀ (sq_pos_of_pos hD0)]
    have hrD : δr ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hδr.le ((le_max_left _ _).trans hD) 2
    have hsD : δs ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hδs.le ((le_max_right _ _).trans hD) 2
    have hcrD : 2 * δr ^ 2 * δs ^ 2 ≤ D ^ 2 * (δr ^ 2 + δs ^ 2) := by
      have h1 : δr ^ 2 * δs ^ 2 ≤ D ^ 2 * δs ^ 2 := mul_le_mul_of_nonneg_right hrD (sq_nonneg _)
      have h2 : δs ^ 2 * δr ^ 2 ≤ D ^ 2 * δr ^ 2 := mul_le_mul_of_nonneg_right hsD (sq_nonneg _)
      linarith
    have h1r : δr ^ 4 * S4r ≤ D ^ 2 * δr ^ 2 * (117 / 5600) := by
      have h1 : δr ^ 4 * S4r ≤ δr ^ 4 * (117 / 5600) :=
        mul_le_mul_of_nonneg_left hm4_r (by positivity)
      have h2 : δr ^ 4 ≤ D ^ 2 * δr ^ 2 := by
        rw [show δr ^ 4 = δr ^ 2 * δr ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hrD (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 117 / 5600)]
    have h1s : δs ^ 4 * S4s ≤ D ^ 2 * δs ^ 2 * (117 / 5600) := by
      have h1 : δs ^ 4 * S4s ≤ δs ^ 4 * (117 / 5600) :=
        mul_le_mul_of_nonneg_left hm4_s (by positivity)
      have h2 : δs ^ 4 ≤ D ^ 2 * δs ^ 2 := by
        rw [show δs ^ 4 = δs ^ 2 * δs ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hsD (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 117 / 5600)]
    have h1c : 6 * δr ^ 2 * δs ^ 2 * S2r * S2s ≤
      3 * D ^ 2 * (δr ^ 2 + δs ^ 2) * (117 / 1400) ^ 2 := by
      have hp : S2r * S2s ≤ (117 / 1400) ^ 2 := by
        calc S2r * S2s ≤ (117 / 1400 : ℝ) * S2s := mul_le_mul_of_nonneg_right hm2_r hS2s_nn
          _ ≤ (117 / 1400 : ℝ) * (117 / 1400) := mul_le_mul_of_nonneg_left hm2_s (by norm_num)
          _ = (117 / 1400) ^ 2 := by ring
      have h1 : 6 * δr ^ 2 * δs ^ 2 * S2r * S2s ≤ 6 * δr ^ 2 * δs ^ 2 * (117 / 1400) ^ 2 := by
        rw [mul_assoc (6 * δr ^ 2 * δs ^ 2)]
        exact mul_le_mul_of_nonneg_left hp (by positivity)
      have h2 : 6 * δr ^ 2 * δs ^ 2 * (117 / 1400) ^ 2 ≤
          3 * D ^ 2 * (δr ^ 2 + δs ^ 2) * (117 / 1400) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hcomb : δr ^ 4 * S4r + 6 * δr ^ 2 * δs ^ 2 * S2r * S2s + δs ^ 4 * S4s ≤
        D ^ 2 * (117 / 5600 + 3 * (117 / 1400) ^ 2) * (δr ^ 2 + δs ^ 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (49 / 100 : ℝ) ^ 2)
    linarith
  -- Symmetrize via (k, l) ↦ (-k, -l)
  have hsym : (Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
      ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ),
        (Real.sin (Real.pi * (Δ + ((k - l : ℤ) : ℝ) * η)))⁻¹ -
      (Real.sin (Real.pi * Δ))⁻¹ =
      (Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
        ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ),
          (((Real.sin (Real.pi * (Δ + ((k - l : ℤ) : ℝ) * η)))⁻¹ +
            (Real.sin (Real.pi * (Δ - ((k - l : ℤ) : ℝ) * η)))⁻¹) / 2 -
            (Real.sin (Real.pi * Δ))⁻¹) := by
    have hneg : ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ), ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ),
        (Real.sin (Real.pi * (Δ + ((k - l : ℤ) : ℝ) * η)))⁻¹ =
        ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ), ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ),
          (Real.sin (Real.pi * (Δ - ((k - l : ℤ) : ℝ) * η)))⁻¹ :=
      Finset.sum_equiv (Equiv.neg ℤ)
        (fun k ↦ by simp only [Equiv.neg_apply, Finset.mem_Icc]; omega)
        (fun k _ ↦ Finset.sum_equiv (Equiv.neg ℤ)
          (fun l ↦ by simp only [Equiv.neg_apply, Finset.mem_Icc]; omega)
          (fun l _ ↦ by simp only [Equiv.neg_apply]; congr 3; push_cast; ring))
    have hconst : (Real.sin (Real.pi * Δ))⁻¹ =
        (Mr * Ms)⁻¹ * ∑ _k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
          ∑ _l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (Real.sin (Real.pi * Δ))⁻¹ := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, (sum_Icc_int_moments Lr).1,
        (sum_Icc_int_moments Ls).1]
      dsimp [Mr, Ms]; field_simp [hMr.ne', hMs.ne']
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← hneg]
    nth_rw 1 [hconst]; ring
  have hpt : ∀ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ), ∀ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ),
      0 ≤ ((Real.sin (Real.pi * (Δ + ((k - l : ℤ) : ℝ) * η)))⁻¹ +
          (Real.sin (Real.pi * (Δ - ((k - l : ℤ) : ℝ) * η)))⁻¹) / 2 -
        (Real.sin (Real.pi * Δ))⁻¹ ∧
      ((Real.sin (Real.pi * (Δ + ((k - l : ℤ) : ℝ) * η)))⁻¹ +
          (Real.sin (Real.pi * (Δ - ((k - l : ℤ) : ℝ) * η)))⁻¹) / 2 -
        (Real.sin (Real.pi * Δ))⁻¹ ≤
        ((Real.pi)⁻¹ * ((Δ ^ 3)⁻¹ + ((1 - Δ) ^ 3)⁻¹) + Real.pi ^ 2 / 2) *
          (((k - l : ℤ) : ℝ) * η) ^ 2 +
        (100 / 51 : ℝ) * (Real.pi)⁻¹ * (Δ ^ 3)⁻¹ * ((((k - l : ℤ) : ℝ) * η) ^ 4 / Δ ^ 2) +
        (100 / 51 : ℝ) * (Real.pi)⁻¹ * ((1 - Δ) ^ 3)⁻¹ *
          ((((k - l : ℤ) : ℝ) * η) ^ 4 / (1 - Δ) ^ 2) := fun k hk l hl ↦ by
    rw [Finset.mem_Icc] at hk hl
    set e := ((k - l : ℤ) : ℝ) * η
    have he : |e| ≤ (7 / 10 : ℝ) * max δr δs := by
      dsimp [e]; rw [abs_mul, abs_of_pos hη]
      have h1 : |((k - l : ℤ) : ℝ)| ≤ (Lr : ℝ) + (Ls : ℝ) := by
        have : |k - l| ≤ (Lr : ℤ) + (Ls : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      nlinarith [le_max_left δr δs, le_max_right δr δs]
    have ⟨he_lo, he_hi⟩ := abs_le.mp he
    have hmax_pos : 0 < max δr δs := lt_of_lt_of_le hδr (le_max_left _ _)
    have hmid := csc_midpoint_bounds (η := e) hΔ0 hΔ1
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨hmid.1, ?_⟩
    have hr1 := sq_div_sub_sq_bound hΔ0 (he.trans (mul_le_mul_of_nonneg_left hΔ_ge (by norm_num)))
    have hr2 := sq_div_sub_sq_bound h1Δ0 (he.trans (mul_le_mul_of_nonneg_left h1Δ_ge (by norm_num)))
    linarith [hmid.2]
  rw [hsym, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg hMr.le hMs.le))
    (Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun l hl ↦ (hpt k hk l hl).1))]
  set A1 : ℝ := (Real.pi)⁻¹ * ((Δ ^ 3)⁻¹ + ((1 - Δ) ^ 3)⁻¹) + Real.pi ^ 2 / 2
  set A2 : ℝ := (100 / 51 : ℝ) * (Real.pi)⁻¹ * (Δ ^ 3)⁻¹
  set A3 : ℝ := (100 / 51 : ℝ) * (Real.pi)⁻¹ * ((1 - Δ) ^ 3)⁻¹
  have hle1 : (Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
      ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ),
        (((Real.sin (Real.pi * (Δ + ((k - l : ℤ) : ℝ) * η)))⁻¹ +
          (Real.sin (Real.pi * (Δ - ((k - l : ℤ) : ℝ) * η)))⁻¹) / 2 -
          (Real.sin (Real.pi * Δ))⁻¹) ≤
      A1 * ((Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
        ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (((k - l : ℤ) : ℝ) * η) ^ 2) +
      A2 * ((Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
        ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (((k - l : ℤ) : ℝ) * η) ^ 4 / Δ ^ 2) +
      A3 * ((Mr * Ms)⁻¹ * ∑ k ∈ Finset.Icc (-(Lr : ℤ)) (Lr : ℤ),
        ∑ l ∈ Finset.Icc (-(Ls : ℤ)) (Ls : ℤ), (((k - l : ℤ) : ℝ) * η) ^ 4 / (1 - Δ) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦
      (hpt k hk l hl).2) (inv_nonneg.mpr (mul_nonneg hMr.le hMs.le))
    refine h1.trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hA1 : 0 ≤ A1 := by dsimp [A1]; positivity
  have hA2 : 0 ≤ A2 := by dsimp [A2]; positivity
  have hA3 : 0 ≤ A3 := by dsimp [A3]; positivity
  have hb1 := mul_le_mul_of_nonneg_left havg_e2 hA1
  have hb2 := mul_le_mul_of_nonneg_left (havg_e4 hΔ_ge) hA2
  have hb3 := mul_le_mul_of_nonneg_left (havg_e4 h1Δ_ge) hA3
  have htot : A1 * ((49 / 100 : ℝ) * (117 / 1400) * (δr ^ 2 + δs ^ 2)) +
      A2 * ((49 / 100 : ℝ) ^ 2 * (117 / 5600 + 3 * (117 / 1400) ^ 2) * (δr ^ 2 + δs ^ 2)) +
      A3 * ((49 / 100 : ℝ) ^ 2 * (117 / 5600 + 3 * (117 / 1400) ^ 2) * (δr ^ 2 + δs ^ 2)) =
      C_cub * (δr ^ 2 + δs ^ 2) * ((Δ ^ 3)⁻¹ + ((1 - Δ) ^ 3)⁻¹) +
        C_rem * (δr ^ 2 + δs ^ 2) := by
    dsimp [A1, A2, A3, C_cub, C_rem]; ring
  linarith

private lemma weighted_rem_quad_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ a : ι → ℝ} (hδ : ∀ r, 0 < δ r) (hδh : ∀ r, δ r ≤ 1 / 2)
    (hsum : ∑ r : ι, δ r ≤ 1) (ha : ∀ r, 0 ≤ a r) :
    ∑ r : ι, ∑ s ∈ Finset.univ.erase r, a r * a s * (δ r ^ 2 + δ s ^ 2) ≤
      (1 / 2 : ℝ) * ∑ r : ι, (δ r)⁻¹ * a r ^ 2 := by
  have hle_all : ∑ r : ι, ∑ s ∈ Finset.univ.erase r, a r * a s * (δ r ^ 2 + δ s ^ 2) ≤
      ∑ r : ι, ∑ s : ι, a r * a s * (δ r ^ 2 + δ s ^ 2) :=
    Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun s _ _ ↦ mul_nonneg (mul_nonneg (ha r) (ha s)) (by positivity)
  have hsplit : ∑ r : ι, ∑ s : ι, a r * a s * (δ r ^ 2 + δ s ^ 2) =
      2 * (∑ r : ι, a r * δ r ^ 2) * (∑ s : ι, a s) := by
    have h1 : ∀ r s : ι, a r * a s * (δ r ^ 2 + δ s ^ 2) =
        (a r * δ r ^ 2) * a s + a r * (a s * δ s ^ 2) := fun _ _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  set W := ∑ r : ι, (δ r)⁻¹ * a r ^ 2
  have hW_nn : 0 ≤ W :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (inv_nonneg.mpr (hδ r).le) (sq_nonneg _)
  have hcs1 : (∑ r : ι, a r * δ r ^ 2) ^ 2 ≤ W * (∑ r : ι, δ r ^ 5) := by
    have hrew : ∀ r : ι, a r * δ r ^ 2 = ((δ r)⁻¹.sqrt * a r) * (δ r ^ 5).sqrt := fun r ↦ by
      symm
      rw [mul_comm (Real.sqrt (δ r)⁻¹), mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr (hδ r).le)]
      have h5 : (δ r)⁻¹ * δ r ^ 5 = (δ r ^ 2) ^ 2 := by field_simp [(hδ r).ne']
      rw [h5, Real.sqrt_sq (sq_nonneg _)]
    calc (∑ r : ι, a r * δ r ^ 2) ^ 2
        = (∑ r : ι, ((δ r)⁻¹.sqrt * a r) * (δ r ^ 5).sqrt) ^ 2 := by
            rw [Finset.sum_congr rfl fun r _ ↦ hrew r]
      _ ≤ (∑ r : ι, ((δ r)⁻¹.sqrt * a r) ^ 2) * (∑ r : ι, (δ r ^ 5).sqrt ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = W * ∑ r : ι, δ r ^ 5 := by
          congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
          · rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hδ r).le)]
          · exact Real.sq_sqrt (pow_nonneg (hδ r).le 5)
  have hcs2 : (∑ s : ι, a s) ^ 2 ≤ W * (∑ s : ι, δ s) := by
    have hrew : ∀ s : ι, a s = ((δ s)⁻¹.sqrt * a s) * (δ s).sqrt := fun s ↦ by
      symm
      rw [mul_comm (Real.sqrt (δ s)⁻¹), mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr (hδ s).le),
        inv_mul_cancel₀ (hδ s).ne', Real.sqrt_one, mul_one]
    calc (∑ s : ι, a s) ^ 2
        = (∑ s : ι, ((δ s)⁻¹.sqrt * a s) * (δ s).sqrt) ^ 2 := by
            rw [Finset.sum_congr rfl fun s _ ↦ hrew s]
      _ ≤ (∑ s : ι, ((δ s)⁻¹.sqrt * a s) ^ 2) * (∑ s : ι, (δ s).sqrt ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = W * ∑ s : ι, δ s := by
          congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_
          · rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hδ s).le)]
          · exact Real.sq_sqrt (hδ s).le
  have h5_bd : ∑ r : ι, δ r ^ 5 ≤ 1 / 16 := by
    calc ∑ r : ι, δ r ^ 5 ≤ ∑ r : ι, (1 / 16 : ℝ) * δ r :=
          Finset.sum_le_sum fun r _ ↦ by
            have h4 : δ r ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (hδ r).le (hδh r) 4
            have : (1 / 2 : ℝ) ^ 4 = 1 / 16 := by norm_num
            rw [this] at h4; nlinarith [hδ r]
      _ = (1 / 16 : ℝ) * ∑ r : ι, δ r := by rw [Finset.mul_sum]
      _ ≤ 1 / 16 := by linarith
  have h1 : (∑ r : ι, a r * δ r ^ 2) ^ 2 ≤ (1 / 16 : ℝ) * W := hcs1.trans (by nlinarith)
  have h2 : (∑ s : ι, a s) ^ 2 ≤ W := hcs2.trans (by nlinarith)
  have hsq : (2 * (∑ r : ι, a r * δ r ^ 2) * (∑ s : ι, a s)) ^ 2 ≤ ((1 / 2 : ℝ) * W) ^ 2 := by
    have : (2 * (∑ r : ι, a r * δ r ^ 2) * (∑ s : ι, a s)) ^ 2 =
        4 * (∑ r : ι, a r * δ r ^ 2) ^ 2 * (∑ s : ι, a s) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg (∑ r : ι, a r * δ r ^ 2), sq_nonneg (∑ s : ι, a s)]
  have hnn : 0 ≤ 2 * (∑ r : ι, a r * δ r ^ 2) * (∑ s : ι, a s) :=
    mul_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (ha r) (sq_nonneg _)))
      (Finset.sum_nonneg fun s _ ↦ ha s)
  refine hle_all.trans (hsplit.le.trans ?_)
  nlinarith [sq_nonneg (2 * (∑ r : ι, a r * δ r ^ 2) * (∑ s : ι, a s) - (1 / 2 : ℝ) * W)]

/-- **Weighted periodic cosecant Hilbert inequality ($c = 49 / 25$)**:
for any finite family of frequencies $\alpha : \iota \to \mathbb{R}$ and spacings $\delta_r > 0$
satisfying $\max(\delta_r, \delta_s) \le \|\alpha_r - \alpha_s\|_{\mathbb{R}/\mathbb{Z}}$ for
$r \ne s$,
$$\left|\sum_{r, s} v_r \overline{v_s} K_{\csc}(\alpha_r - \alpha_s)\right|
  \le \frac{49}{25} \sum_r \delta_r^{-1} |v_r|^2.$$ -/
theorem weightedFareyHilbert_cscKernel_bound {ι : Type*} [Fintype ι]
    {α δ : ι → ℝ} (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ ⦃r s : ι⦄, r ≠ s → max (δ r) (δ s) ≤ Real.distInt (α r - α s))
    (v : ι → ℂ) :
    ‖∑ r : ι, ∑ s : ι, v r * star (v s) * (LargeSieve.cscKernel α r s : ℂ)‖ ≤
      (49 / 25 : ℝ) * ∑ r : ι, (δ r)⁻¹ * ‖v r‖ ^ 2 := by
  classical
  by_cases hcard : Fintype.card ι ≤ 1
  · have hzero : ∑ r : ι, ∑ s : ι, v r * star (v s) * (LargeSieve.cscKernel α r s : ℂ) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ by
        rw [Fintype.card_le_one_iff.mp hcard r s, LargeSieve.cscKernel_self, Complex.ofReal_zero,
          mul_zero]
    rw [hzero, norm_zero]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (inv_nonneg.mpr (hδ r).le) (sq_nonneg _))
  push Not at hcard
  obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hδ_half : ∀ r : ι, δ r ≤ 1 / 2 := fun r ↦ by
    obtain ⟨s, hrs⟩ : ∃ s : ι, r ≠ s := by
      by_contra hall; push Not at hall
      exact absurd (Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).symm.trans (hall b)) (by omega)
    exact (le_max_left (δ r) (δ s)).trans ((hsep hrs).trans (Real.distInt_le_half _))
  let sh : ι → ℝ := fun r ↦ α r - α r₀ + δ r₀ / 2
  let β : ι → ℝ := fun r ↦ Int.fract (sh r)
  let m : ι → ℤ := fun r ↦ ⌊sh r⌋
  let w : ι → ℂ := fun r ↦ ((-1 : ℝ) ^ (m r) : ℂ) * v r
  have hw_norm : ∀ r, ‖w r‖ = ‖v r‖ := fun r ↦ by
    dsimp [w]
    rw [norm_mul, ← Complex.ofReal_zpow, Complex.norm_real, Real.norm_eq_abs, abs_zpow, abs_neg,
      abs_one, one_zpow, one_mul]
  have hβ_sep : ∀ ⦃r s : ι⦄, r ≠ s → max (δ r) (δ s) ≤ Real.distInt (β r - β s) := by
    intro r s hrs
    have heq : β r - β s = α r - α s - ((m r - m s : ℤ) : ℝ) := by
      dsimp [β, sh, m]; rw [Int.fract, Int.fract]; push_cast; ring
    rw [heq, Real.distInt_sub_intCast]; exact hsep hrs
  have hβ_rng : ∀ r : ι, δ r / 2 ≤ β r ∧ β r ≤ 1 - δ r / 2 := fun r ↦ by
    by_cases hr : r = r₀
    · subst hr
      have hfr : β r = δ r / 2 := by
        dsimp [β, sh]; rw [show α r - α r + δ r / 2 = δ r / 2 by ring, Int.fract_eq_self]
        exact ⟨by linarith [hδ r], by linarith [hδ_half r]⟩
      rw [hfr]; exact ⟨le_rfl, by linarith [hδ_half r]⟩
    · have h0 : 0 ≤ β r := Int.fract_nonneg _
      have h1 : β r < 1 := Int.fract_lt_one _
      have hdist : (δ r + δ r₀) / 2 ≤ Real.distInt (β r - δ r₀ / 2) := by
        have hdiff : β r - δ r₀ / 2 = α r - α r₀ - (m r : ℝ) := by
          dsimp [β, sh, m]; rw [Int.fract]; ring
        rw [hdiff, Real.distInt_sub_intCast]
        exact (by linarith [le_max_left (δ r) (δ r₀), le_max_right (δ r) (δ r₀)] :
          (δ r + δ r₀) / 2 ≤ max (δ r) (δ r₀)).trans (hsep hr)
      have ha0 := hdist.trans (Real.distInt_le_abs_sub_int (β r - δ r₀ / 2) 0)
      have ha1 := hdist.trans (Real.distInt_le_abs_sub_int (β r - δ r₀ / 2) 1)
      simp only [Int.cast_zero, sub_zero, Int.cast_one] at ha0 ha1
      rw [abs_of_nonneg (by
        by_contra hlt; push Not at hlt; rw [abs_of_neg hlt] at ha0; linarith [hδ r])] at ha0
      rw [abs_of_neg (by linarith [hδ r₀])] at ha1
      exact ⟨by linarith [hδ r₀], by linarith⟩
  have hβ_inj : Function.Injective β := fun r s h ↦ by
    by_contra hne
    have h1 := hβ_sep hne; rw [h, sub_self, Real.distInt_zero] at h1
    linarith [hδ r, le_max_left (δ r) (δ s)]
  have hsum_δ : ∑ r : ι, δ r ≤ 1 := by
    let n := Fintype.card ι
    have hnc : (Finset.univ.image β).card = n := by
      rw [Finset.card_image_of_injective _ hβ_inj, Finset.card_univ]
    let emb := (Finset.univ.image β).orderEmbOfFin hnc
    have hmem : ∀ i : Fin n, ∃ r : ι, β r = emb i := fun i ↦ by
      have h := Finset.orderEmbOfFin_mem (Finset.univ.image β) hnc i
      rw [Finset.mem_image] at h; obtain ⟨r, _, hr⟩ := h; exact ⟨r, hr⟩
    choose σ hσ using hmem
    have hσ_inj : Function.Injective σ := fun i j hij ↦
      emb.injective (by rw [← hσ i, ← hσ j, hij])
    have hσ_bij : Function.Bijective σ :=
      (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, Fintype.card_fin n⟩
    have hmono : ∀ i j : Fin n, i < j → β (σ i) < β (σ j) := fun i j hij ↦ by
      rw [hσ i, hσ j]; exact emb.strictMono hij
    have hstep : ∀ i : ℕ, (hi : i + 1 < n) →
        (δ (σ ⟨i, by omega⟩) + δ (σ ⟨i + 1, hi⟩)) / 2 ≤
          β (σ ⟨i + 1, hi⟩) - β (σ ⟨i, by omega⟩) := fun i hi ↦ by
      have hne : σ ⟨i + 1, hi⟩ ≠ σ ⟨i, by omega⟩ := fun h ↦ by
        have := hσ_inj h; simp at this
      have h1 := (hβ_sep hne).trans (Real.distInt_le_abs_sub_int _ 0)
      simp only [Int.cast_zero, sub_zero] at h1
      rw [abs_of_pos (sub_pos.mpr (hmono ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.lt_def])))] at h1
      linarith [le_max_left (δ (σ ⟨i + 1, hi⟩)) (δ (σ ⟨i, by omega⟩)),
        le_max_right (δ (σ ⟨i + 1, hi⟩)) (δ (σ ⟨i, by omega⟩))]
    let fδ : ℕ → ℝ := fun j ↦ if hj : j < n then δ (σ ⟨j, hj⟩) else 0
    have htele : ∀ k : ℕ, (hk : k < n) →
        (∑ j ∈ Finset.range k, fδ j) + δ (σ ⟨k, hk⟩) / 2 ≤ β (σ ⟨k, hk⟩) := by
      intro k hk
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_add]
        exact (hβ_rng (σ ⟨0, hk⟩)).1
      | succ k ih =>
        rw [Finset.sum_range_succ]; dsimp [fδ]; simp only [show k < n by omega, ↓reduceDIte]
        linarith [ih (by omega), hstep k hk]
    have hn_gt : 1 < n := hcard
    have hfin := htele (n - 1) (by omega)
    have hlast := (hβ_rng (σ ⟨n - 1, by omega⟩)).2
    have hsum_eq : ∑ r : ι, δ r =
        (∑ j ∈ Finset.range (n - 1), fδ j) + δ (σ ⟨n - 1, by omega⟩) := by
      rw [← Equiv.sum_comp (Equiv.ofBijective σ hσ_bij) δ]
      have h1 : (∑ i : Fin n, δ ((Equiv.ofBijective σ hσ_bij) i)) = ∑ j ∈ Finset.range n, fδ j := by
        rw [← Fin.sum_univ_eq_sum_range fδ]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [fδ]; simp only [i.isLt, ↓reduceIte]
      rw [h1]
      have hsplit_n : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hsplit_n, Finset.sum_insert (by simp only [Finset.mem_range]; omega), add_comm]
      congr 1; dsimp [fδ]; simp only [show n - 1 < n by omega, ↓reduceDIte]
    linarith
  have hS_eq : ∑ r : ι, ∑ s : ι, v r * star (v s) * (LargeSieve.cscKernel α r s : ℂ) =
      ∑ r : ι, ∑ s : ι, w r * star (w s) * (LargeSieve.cscKernel β r s : ℂ) := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hrs : r = s
    · subst hrs; simp [LargeSieve.cscKernel_self]
    · rw [LargeSieve.cscKernel_of_ne α hrs, LargeSieve.cscKernel_of_ne β hrs]
      have hdiff : Real.pi * (α r - α s) =
          Real.pi * (β r - β s) + ((m r - m s : ℤ) : ℝ) * Real.pi := by
        dsimp [β, sh, m]; rw [Int.fract, Int.fract]; push_cast; ring
      have hsin : Real.sin (Real.pi * (α r - α s)) =
          (-1 : ℝ) ^ (m r - m s) * Real.sin (Real.pi * (β r - β s)) := by
        rw [hdiff, Real.sin_add_int_mul_pi]
      have hzpow : ((-1 : ℝ) ^ (m r - m s))⁻¹ = (-1 : ℝ) ^ (m r) * (-1 : ℝ) ^ (m s) := by
        rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), inv_div, div_eq_mul_inv, ← inv_zpow, inv_neg,
          inv_one, mul_comm]
      dsimp [w]
      rw [hsin, mul_inv, hzpow, Complex.ofReal_mul, Complex.ofReal_mul, map_mul,
        ← Complex.ofReal_zpow, ← Complex.ofReal_zpow, Complex.conj_ofReal]
      ring
  rw [hS_eq]
  let δ_min : ℝ := (Finset.univ.image δ).min' (Finset.image_nonempty.mpr ⟨r₀, Finset.mem_univ _⟩)
  have hδ_min_le : ∀ r : ι, δ_min ≤ δ r := fun r ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem δ (Finset.mem_univ r))
  have hδ_min_pos : 0 < δ_min := by
    have hmem_min : δ_min ∈ Finset.univ.image δ := Finset.min'_mem _ _
    obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp hmem_min
    rw [← hr₁]; exact hδ r₁
  let η : ℝ := δ_min / 1000
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let L : ι → ℕ := fun r ↦ ⌊(7 / 10 : ℝ) * δ r / (2 * η)⌋₊
  have hL_ge : ∀ r : ι, 350 ≤ L r := fun r ↦
    Nat.le_floor (by dsimp [η]; rw [le_div_iff₀ (by positivity)]; linarith [hδ_min_le r])
  have hL_hi : ∀ r : ι, 2 * (L r : ℝ) * η ≤ (7 / 10 : ℝ) * δ r := fun r ↦ by
    have h1 : (L r : ℝ) ≤ (7 / 10 : ℝ) * δ r / (2 * η) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (hδ r).le) (by positivity))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hL_lo : ∀ r : ι, (699 / 1000 : ℝ) * δ r < (2 * (L r : ℝ) + 1) * η := fun r ↦ by
    have h1 : (7 / 10 : ℝ) * δ r / (2 * η) < (L r : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at h1
    have h2 : η ≤ δ r / 1000 := by dsimp [η]; linarith [hδ_min_le r]
    linarith
  let P : Finset (Σ _ : ι, ℤ) := Finset.univ.sigma (fun r ↦ Finset.Icc (-(L r : ℤ)) (L r))
  let x : P → ℝ := fun p ↦ β p.1.1 + (p.1.2 : ℝ) * η
  let z : P → ℂ := fun p ↦ w p.1.1 / ((2 * (L p.1.1 : ℝ) + 1 : ℝ) : ℂ)
  have hp_mem : ∀ p : P, -(L p.1.1 : ℤ) ≤ p.1.2 ∧ p.1.2 ≤ (L p.1.1 : ℤ) := fun p ↦ by
    have h := p.2; simp only [P, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc, true_and] at h
    exact h
  have hws : LargeSieve.IsWellSpacedModOne η x := by
    rw [LargeSieve.isWellSpacedModOne_iff]
    intro p q hpq
    by_cases hrs : p.1.1 = q.1.1
    · have hne : p.1.2 ≠ q.1.2 :=
      fun hk ↦ hpq (Subtype.ext (Sigma.ext hrs (by simpa [hrs] using hk)))
      have hdiff : x p - x q = ((p.1.2 - q.1.2 : ℤ) : ℝ) * η := by
        dsimp [x]; rw [hrs]; push_cast; ring
      have habs_lo : η ≤ |x p - x q| := by
        rw [hdiff, abs_mul, abs_of_pos hη_pos]
        have h1 : (1 : ℝ) ≤ |((p.1.2 - q.1.2 : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |p.1.2 - q.1.2| := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [abs_of_neg (by omega)]; omega
            · rw [abs_of_pos (by omega)]; omega
          exact_mod_cast this
        nlinarith
      have habs_hi : |x p - x q| < 1 / 2 := by
        rw [hdiff, abs_mul, abs_of_pos hη_pos]
        have hp1 := hp_mem p; have hq1 := hp_mem q; rw [hrs] at hp1
        have h1 : |((p.1.2 - q.1.2 : ℤ) : ℝ)| ≤ 2 * (L q.1.1 : ℝ) := by
          have : |p.1.2 - q.1.2| ≤ 2 * (L q.1.1 : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
          exact_mod_cast this
        nlinarith [hL_hi q.1.1, hδ_half q.1.1]
      have hround : round (x p - x q) = 0 := by
        rw [round_eq_zero_iff]
        exact ⟨by linarith [(abs_lt.mp habs_hi).1], (abs_lt.mp habs_hi).2⟩
      rw [Real.distInt_def, hround, Int.cast_zero, sub_zero]; exact habs_lo
    · have hp1 := hp_mem p; have hq1 := hp_mem q
      let e : ℝ := ((p.1.2 - q.1.2 : ℤ) : ℝ) * η
      have he_abs : |e| ≤ (7 / 10 : ℝ) * max (δ p.1.1) (δ q.1.1) := by
        dsimp [e]; rw [abs_mul, abs_of_pos hη_pos]
        have h1 : |((p.1.2 - q.1.2 : ℤ) : ℝ)| ≤ (L p.1.1 : ℝ) + (L q.1.1 : ℝ) := by
          have : |p.1.2 - q.1.2| ≤ (L p.1.1 : ℤ) + (L q.1.1 : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
          exact_mod_cast this
        nlinarith [hL_hi p.1.1, hL_hi q.1.1, le_max_left (δ p.1.1) (δ q.1.1),
          le_max_right (δ p.1.1) (δ q.1.1)]
      have htri : Real.distInt (β p.1.1 - β q.1.1) - |e| ≤ Real.distInt (x p - x q) := by
        have h1 : Real.distInt (β p.1.1 - β q.1.1) = Real.distInt ((x p - x q) + (-e)) := by
          congr 1; dsimp [x, e]; push_cast; ring
        have h2 := Real.distInt_add_le (x p - x q) (-e)
        have h3 : Real.distInt (-e) ≤ |e| := by
          simpa using Real.distInt_le_abs_sub_int (-e) 0
        linarith
      dsimp [η]; linarith [hβ_sep hrs, hδ_min_le p.1.1, le_max_left (δ p.1.1) (δ q.1.1)]
  have hgrid_bd : ‖∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ)‖ ≤
      (1000 / 699 : ℝ) * ∑ r : ι, (δ r)⁻¹ * ‖w r‖ ^ 2 := by
    have h1 := LargeSieve.norm_sum_cscKernel_complex_conj_le hη_pos hws z z
    have h1' : ‖∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ)‖ ≤
        η⁻¹ * ∑ p : P, ‖z p‖ ^ 2 := by
      refine h1.trans_eq ?_
      rw [mul_assoc, ← Real.sqrt_eq_rpow,
        Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsum_z : ∑ p : P, ‖z p‖ ^ 2 = ∑ r : ι, (2 * (L r : ℝ) + 1)⁻¹ * ‖w r‖ ^ 2 := by
      rw [Finset.sum_coe_sort P (fun p ↦ ‖w p.1 / ((2 * (L p.1 : ℝ) + 1 : ℝ) : ℂ)‖ ^ 2)]
      dsimp only [P]; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hden : (0 : ℝ) < 2 * (L r : ℝ) + 1 := by positivity
      simp_rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden,
        Finset.sum_const, nsmul_eq_mul, (sum_Icc_int_moments (L r)).1]
      field_simp [hden.ne']
    refine h1'.trans ?_
    rw [hsum_z, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hinv : η⁻¹ * (2 * (L r : ℝ) + 1)⁻¹ ≤ (1000 / 699 : ℝ) * (δ r)⁻¹ := by
      rw [← mul_inv, mul_comm η]
      rw [show (1000 / 699 : ℝ) * (δ r)⁻¹ = ((699 / 1000 : ℝ) * δ r)⁻¹ by
        field_simp [(hδ r).ne']]
      exact (inv_strictAnti₀ (mul_pos (by norm_num) (hδ r)) (hL_lo r)).le
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  let avgK : ι → ι → ℝ := fun r s ↦
    ((2 * (L r : ℝ) + 1) * (2 * (L s : ℝ) + 1))⁻¹ *
      ∑ k ∈ Finset.Icc (-(L r : ℤ)) (L r), ∑ l ∈ Finset.Icc (-(L s : ℤ)) (L s),
        (Real.sin (Real.pi * (β r - β s + ((k - l : ℤ) : ℝ) * η)))⁻¹
  have hgrid_eq : ∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ) =
      ∑ r : ι, ∑ s ∈ Finset.univ.erase r, w r * star (w s) * (avgK r s : ℂ) := by
    let g : (Σ _ : ι, ℤ) → (Σ _ : ι, ℤ) → ℂ := fun p q ↦
      if hp : p ∈ P then if hq : q ∈ P then
        z ⟨p, hp⟩ * star (z ⟨q, hq⟩) * (LargeSieve.cscKernel x ⟨p, hp⟩ ⟨q, hq⟩ : ℂ) else 0 else 0
    have hrew : ∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ) =
        ∑ p ∈ P, ∑ q ∈ P, g p q := by
      rw [← Finset.sum_attach P]
      refine Finset.sum_congr rfl fun p _ ↦ by
        rw [← Finset.sum_attach P]
        exact Finset.sum_congr rfl fun q _ ↦ by dsimp [g]; simp only [p.2, q.2, ↓reduceIte]
    rw [hrew]
    change ∑ p ∈ Finset.univ.sigma (fun r ↦ Finset.Icc (-(L r : ℤ)) (L r)),
      ∑ q ∈ Finset.univ.sigma (fun s ↦ Finset.Icc (-(L s : ℤ)) (L s)), g p q = _
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [Finset.sum_sigma]
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hdiag : ∑ k ∈ Finset.Icc (-(L r : ℤ)) (L r),
        ∑ l ∈ Finset.Icc (-(L r : ℤ)) (L r), g ⟨r, k⟩ ⟨r, l⟩ = 0 := by
      have hswap : ∑ k ∈ Finset.Icc (-(L r : ℤ)) (L r),
          ∑ l ∈ Finset.Icc (-(L r : ℤ)) (L r), g ⟨r, k⟩ ⟨r, l⟩ =
          -∑ k ∈ Finset.Icc (-(L r : ℤ)) (L r),
            ∑ l ∈ Finset.Icc (-(L r : ℤ)) (L r), g ⟨r, k⟩ ⟨r, l⟩ := by
        nth_rw 1 [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hpa : (⟨r, a⟩ : Σ _ : ι, ℤ) ∈ P := Finset.mem_sigma.mpr ⟨Finset.mem_univ r, ha⟩
          have hpb : (⟨r, b⟩ : Σ _ : ι, ℤ) ∈ P := Finset.mem_sigma.mpr ⟨Finset.mem_univ r, hb⟩
          dsimp [g]; simp only [hpa, hpb, ↓reduceDIte, z]
          rw [LargeSieve.cscKernel_swap x ⟨⟨r, a⟩, hpa⟩ ⟨⟨r, b⟩, hpb⟩, Complex.ofReal_neg]; ring
      have h2 : (2 : ℂ) * (∑ k ∈ Finset.Icc (-(L r : ℤ)) (L r),
          ∑ l ∈ Finset.Icc (-(L r : ℤ)) (L r), g ⟨r, k⟩ ⟨r, l⟩) = 0 := by linear_combination hswap
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hdiag, zero_add]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
    dsimp [avgK]
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hpk : (⟨r, k⟩ : Σ _ : ι, ℤ) ∈ P := Finset.mem_sigma.mpr ⟨Finset.mem_univ r, hk⟩
    have hql : (⟨s, l⟩ : Σ _ : ι, ℤ) ∈ P := Finset.mem_sigma.mpr ⟨Finset.mem_univ s, hl⟩
    have hne : (⟨⟨r, k⟩, hpk⟩ : P) ≠ ⟨⟨s, l⟩, hql⟩ := fun h ↦ hrs (congrArg (fun u ↦ u.1.1) h)
    dsimp [g]; simp only [hpk, hql, ↓reduceDIte, z]
    rw [LargeSieve.cscKernel_of_ne x hne]
    have harg : x ⟨⟨r, k⟩, hpk⟩ - x ⟨⟨s, l⟩, hql⟩ = β r - β s + ((k - l : ℤ) : ℝ) * η := by
      dsimp [x]; push_cast; ring
    rw [harg, map_div₀, Complex.conj_ofReal]
    have h1 : ((2 * (L r : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h2 : ((2 * (L s : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [h1, h2]
  let C_cub : ℝ := (Real.pi)⁻¹ * (49 / 100 : ℝ) *
    (117 / 1400 + (100 / 51 : ℝ) * (49 / 100) * (117 / 5600 + 3 * (117 / 1400) ^ 2))
  let C_rem : ℝ := Real.pi ^ 2 / 2 * (49 / 100 : ℝ) * (117 / 1400)
  have hdiff_rs : ∀ r : ι, ∀ s ∈ Finset.univ.erase r,
      |avgK r s - LargeSieve.cscKernel β r s| ≤
        C_cub * (δ r ^ 2 + δ s ^ 2) * ((periodicDistPlus β r s ^ 3)⁻¹ +
          (periodicDistMinus β r s ^ 3)⁻¹) +
          C_rem * (δ r ^ 2 + δ s ^ 2) := fun r s hs ↦ by
    have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
    let Δ : ℝ := |β r - β s|
    have hΔ_ge : max (δ r) (δ s) ≤ Δ := by
      simpa [Δ] using (hβ_sep hrs).trans (Real.distInt_le_abs_sub_int (β r - β s) 0)
    have h1Δ_ge : max (δ r) (δ s) ≤ 1 - Δ := by
      rcases lt_or_gt_of_ne (fun h ↦ hrs (hβ_inj h)) with hlt | hgt
      · have hΔ_eq : Δ = β s - β r := by dsimp [Δ]; rw [abs_of_neg (by linarith)]; ring
        have h1 := (hβ_sep hrs).trans (Real.distInt_le_abs_sub_int (β r - β s) (-1))
        simp only [Int.cast_neg, Int.cast_one, sub_neg_eq_add] at h1
        rw [abs_of_pos (by linarith [(hβ_rng r).1, (hβ_rng s).2, hδ r, hδ s])] at h1; linarith
      · have hΔ_eq : Δ = β r - β s := by dsimp [Δ]; rw [abs_of_pos (by linarith)]
        have h1 := (hβ_sep hrs).trans (Real.distInt_le_abs_sub_int (β r - β s) 1)
        simp only [Int.cast_one] at h1
        rw [abs_of_neg (by linarith [(hβ_rng r).2, (hβ_rng s).1, hδ r, hδ s])] at h1; linarith
    have hbd := csc_grid_pair_diff_bound hη_pos (hδ r) (hδ s) (hL_ge r) (hL_ge s)
      (hL_hi r) (hL_hi s) hΔ_ge h1Δ_ge
    rcases lt_or_gt_of_ne (fun h ↦ hrs (hβ_inj h)) with hlt | hgt
    · have hΔ_eq : β r - β s = -Δ := by dsimp [Δ]; rw [abs_of_neg (by linarith)]; ring
      have hdP : periodicDistPlus β r s = Δ := by
        simp only [periodicDistPlus_def, hlt, ↓reduceIte, Δ, abs_of_neg (by linarith : β r -
          β s < 0)]; ring
      have hdM : periodicDistMinus β r s = 1 - Δ := by
        have hlt' : ¬(1 - β r < 1 - β s) := by linarith
        simp only [periodicDistMinus_def, periodicDistPlus_def, hlt', ↓reduceIte, Δ,
          abs_of_neg (by linarith : β r - β s < 0)]
        ring
      set S_pos : ℝ := ((2 * (L r : ℝ) + 1) * (2 * (L s : ℝ) + 1))⁻¹ *
          ∑ k ∈ Finset.Icc (-(L r : ℤ)) (L r), ∑ l ∈ Finset.Icc (-(L s : ℤ)) (L s),
            (Real.sin (Real.pi * (Δ + ((k - l : ℤ) : ℝ) * η)))⁻¹
      have hneg_avg : avgK r s = -S_pos := by
        dsimp [avgK, S_pos]; rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_equiv (Equiv.neg ℤ)
          (fun k ↦ by simp only [Equiv.neg_apply, Finset.mem_Icc]; omega)
          (fun k _ ↦ by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_equiv (Equiv.neg ℤ)
              (fun l ↦ by simp only [Equiv.neg_apply, Finset.mem_Icc]; omega)
              (fun l _ ↦ by
                simp only [Equiv.neg_apply]
                rw [hΔ_eq, show Real.pi * (-Δ + ((k - l : ℤ) : ℝ) * η) =
                  -(Real.pi * (Δ + ((-k - -l : ℤ) : ℝ) * η)) by push_cast; ring,
                  Real.sin_neg, inv_neg]))
      rw [hneg_avg, LargeSieve.cscKernel_of_ne β hrs, hΔ_eq, mul_neg, Real.sin_neg, inv_neg,
        show -S_pos - -(Real.sin (Real.pi * Δ))⁻¹ = -(S_pos - (Real.sin (Real.pi * Δ))⁻¹) by ring,
        abs_neg, hdP, hdM]
      exact hbd
    · have hΔ_eq : β r - β s = Δ := by dsimp [Δ]; rw [abs_of_pos (by linarith)]
      have hdP : periodicDistPlus β r s = 1 - Δ := by
        have hlt' : ¬(β r < β s) := by linarith
        simp only [periodicDistPlus_def, hlt', ↓reduceIte, Δ, abs_of_pos (by linarith : 0 < β r -
          β s)]; ring
      have hdM : periodicDistMinus β r s = Δ := by
        have hlt' : 1 - β r < 1 - β s := by linarith
        simp only [periodicDistMinus_def, periodicDistPlus_def, hlt', ↓reduceIte, Δ,
          abs_of_pos (by linarith : 0 < β r - β s)]
        ring
      dsimp [avgK]
      rw [LargeSieve.cscKernel_of_ne β hrs, hΔ_eq, hdP, hdM, add_comm ((1 - Δ) ^ 3)⁻¹]
      exact hbd
  have hdiff_sum : ‖(∑ r : ι, ∑ s : ι, w r * star (w s) * (LargeSieve.cscKernel β r s : ℂ)) -
      ∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ)‖ ≤
      (22 * C_cub + (1 / 2 : ℝ) * C_rem) * ∑ r : ι, (δ r)⁻¹ * ‖w r‖ ^ 2 := by
    have hrew : (∑ r : ι, ∑ s : ι, w r * star (w s) * (LargeSieve.cscKernel β r s : ℂ)) -
        ∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ) =
        ∑ r : ι, ∑ s ∈ Finset.univ.erase r,
          w r * star (w s) * ((LargeSieve.cscKernel β r s - avgK r s : ℝ) : ℂ) := by
      rw [hgrid_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), LargeSieve.cscKernel_self,
        Complex.ofReal_zero, mul_zero, zero_add, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by push_cast; ring
    have htri : ‖(∑ r : ι, ∑ s : ι, w r * star (w s) * (LargeSieve.cscKernel β r s : ℂ)) -
        ∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ)‖ ≤
        ∑ r : ι, ∑ s ∈ Finset.univ.erase r, ‖w r‖ * ‖w s‖ * |avgK r s -
          LargeSieve.cscKernel β r s| := by
      rw [hrew]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun s _ ↦ ?_))
      rw [norm_mul, norm_mul, Complex.star_def, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
    have hcub := periodic_cubic_quad_bound hδ hβ_rng hβ_sep (a :=
      fun r ↦ ‖w r‖) (fun _ ↦ norm_nonneg _)
    have hrem := weighted_rem_quad_bound hδ hδ_half hsum_δ (a :=
      fun r ↦ ‖w r‖) (fun _ ↦ norm_nonneg _)
    refine htri.trans ?_
    calc _ ≤ ∑ r : ι, ∑ s ∈ Finset.univ.erase r, ‖w r‖ * ‖w s‖ *
            (C_cub * (δ r ^ 2 + δ s ^ 2) * ((periodicDistPlus β r s ^ 3)⁻¹ +
              (periodicDistMinus β r s ^ 3)⁻¹) +
              C_rem * (δ r ^ 2 + δ s ^ 2)) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦
            mul_le_mul_of_nonneg_left (hdiff_rs r s hs) (by positivity)
      _ = C_cub * ∑ r : ι, ∑ s ∈ Finset.univ.erase r,
            ‖w r‖ * ‖w s‖ * (δ r ^ 2 + δ s ^ 2) * ((periodicDistPlus β r s ^ 3)⁻¹ +
              (periodicDistMinus β r s ^ 3)⁻¹) +
          C_rem * ∑ r : ι, ∑ s ∈ Finset.univ.erase r, ‖w r‖ * ‖w s‖ * (δ r ^ 2 + δ s ^ 2) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ C_cub * (22 * ∑ r : ι, (δ r)⁻¹ * ‖w r‖ ^ 2) +
          C_rem * ((1 / 2 : ℝ) * ∑ r : ι, (δ r)⁻¹ * ‖w r‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hcub (by dsimp [C_cub]; positivity))
            (mul_le_mul_of_nonneg_left hrem (by dsimp [C_rem]; positivity))
      _ = _ := by ring
  have hconst_lt : (1000 / 699 : ℝ) + (22 * C_cub + (1 / 2 : ℝ) * C_rem) ≤ 49 / 25 := by
    have hinv_pi : (Real.pi)⁻¹ < (3.1415 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) Real.pi_gt_d4
    have hpi_sq : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
    dsimp [C_cub, C_rem]; nlinarith
  have hW_eq : ∑ r : ι, (δ r)⁻¹ * ‖w r‖ ^ 2 = ∑ r : ι, (δ r)⁻¹ * ‖v r‖ ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by rw [hw_norm]
  calc ‖∑ r : ι, ∑ s : ι, w r * star (w s) * (LargeSieve.cscKernel β r s : ℂ)‖
      = ‖(∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ)) +
          ((∑ r : ι, ∑ s : ι, w r * star (w s) * (LargeSieve.cscKernel β r s : ℂ)) -
            ∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ))‖ := by
        congr 1; ring
    _ ≤ ‖∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ)‖ +
        ‖(∑ r : ι, ∑ s : ι, w r * star (w s) * (LargeSieve.cscKernel β r s : ℂ)) -
          ∑ p : P, ∑ q : P, z p * star (z q) * (LargeSieve.cscKernel x p q : ℂ)‖ := norm_add_le _ _
    _ ≤ ((1000 / 699 : ℝ) + (22 * C_cub + (1 / 2 : ℝ) * C_rem)) * ∑ r : ι, (δ r)⁻¹ * ‖w r‖ ^ 2 := by
        linarith [hgrid_bd, hdiff_sum]
    _ ≤ (49 / 25 : ℝ) * ∑ r : ι, (δ r)⁻¹ * ‖w r‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hconst_lt
          (Finset.sum_nonneg fun r _ ↦ mul_nonneg (inv_nonneg.mpr (hδ r).le) (sq_nonneg _))
    _ = _ := by rw [hW_eq]

private lemma two_I_sin_mul_sum_Ioc_stdExp_aux (M : ℤ) (N : ℕ) (x : ℝ) :
    (2 : ℂ) * Complex.I * (Real.sin (Real.pi * x) : ℂ) *
        ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * x) =
      CircleMethod.stdExp (((M : ℝ) + N + 1 / 2) * x) -
        CircleMethod.stdExp (((M : ℝ) + 1 / 2) * x) := by
  have h2sin : (2 : ℂ) * Complex.I * (Real.sin (Real.pi * x) : ℂ) =
      CircleMethod.stdExp (x / 2) - CircleMethod.stdExp (-(x / 2)) := by
    rw [CircleMethod.stdExp_def, CircleMethod.stdExp_def, Complex.ofReal_sin, Complex.sin]
    have h1 : 2 * ↑Real.pi * Complex.I * ↑(x / 2) = (↑(Real.pi * x) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : 2 * ↑Real.pi * Complex.I * ↑(-(x / 2)) = -((↑(Real.pi * x) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Ioc M (M + ((N + 1 : ℕ) : ℤ)) =
        insert (M + (N : ℤ) + 1) (Finset.Ioc M (M + (N : ℤ))) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), mul_add, ih,
      h2sin, sub_mul, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
    have h1 : x / 2 + ((M + (N : ℤ) + 1 : ℤ) : ℝ) * x = ((M : ℝ) + (N + 1 : ℕ) + 1 / 2) * x := by
      push_cast; ring
    have h2 : -(x / 2) + ((M + (N : ℤ) + 1 : ℤ) : ℝ) * x = ((M : ℝ) + N + 1 / 2) * x := by
      push_cast; ring
    rw [h1, h2]; ring

/-- **Weighted Farey large sieve inequality (Montgomery–Vaughan sharp form, $c = 49 / 25$)**:
for any $M \in \mathbb{Z}$, $N, Q \ge 1$, and $c : \mathbb{Z} \to \mathbb{C}$,
$$\sum_{r = 1}^Q \left(N + \frac{49}{25} r Q\right)^{-1}
  \sum_{\substack{1 \le a \le r \\ (a, r) = 1}} |S_c(M, N; a / r)|^2
  \le \sum_{n = M + 1}^{M + N} |c_n|^2.$$ -/
theorem weightedFareyLargeSieve_sharp (c : ℤ → ℂ) (M : ℤ) {N Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) :
    ∑ r ∈ Finset.Icc 1 Q, ((N : ℝ) + (49 / 25 : ℝ) * (r : ℝ) * (Q : ℝ))⁻¹ *
        ∑ a ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r),
          ‖CircleMethod.trigPoly c M N ((a : ℝ) / (r : ℝ))‖ ^ 2 ≤
      ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  classical
  have hgen : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {α δ : ι → ℝ},
      (∀ r, 0 < δ r) → (∀ ⦃r s : ι⦄, r ≠ s → max (δ r) (δ s) ≤ Real.distInt (α r - α s)) →
      ∑ r : ι, ((N : ℝ) + (49 / 25 : ℝ) * (δ r)⁻¹)⁻¹ * ‖CircleMethod.trigPoly c M N (α r)‖ ^ 2 ≤
        ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
    intro ι _ _ α δ hδ hsep
    have hdual : ∀ v : ι → ℂ,
        ∑ n ∈ Finset.Ioc M (M + N), ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 ≤
          ∑ r : ι, ((N : ℝ) + (49 / 25 : ℝ) * (δ r)⁻¹) * ‖v r‖ ^ 2 := fun v ↦ by
      let A : ℝ := (M : ℝ) + N + 1 / 2; let B : ℝ := (M : ℝ) + 1 / 2
      let x₁ : ι → ℂ := fun r ↦ v r * CircleMethod.stdExp (A * α r)
      let x₂ : ι → ℂ := fun r ↦ v r * CircleMethod.stdExp (B * α r)
      have hC : ((∑ n ∈ Finset.Ioc M (M + N),
            ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ) =
          (N : ℂ) * ((∑ r : ι, ‖v r‖ ^ 2 : ℝ) : ℂ) + (2 * Complex.I)⁻¹ *
            ((∑ r : ι, ∑ s : ι, x₁ r * star (x₁ s) * (LargeSieve.cscKernel α r s : ℂ)) -
              ∑ r : ι, ∑ s : ι, x₂ r * star (x₂ s) * (LargeSieve.cscKernel α r s : ℂ)) := by
        have hexp : ((∑ n ∈ Finset.Ioc M (M + N),
              ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ) =
            ∑ r : ι, ∑ s : ι, v r * star (v s) *
              ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * (α r - α s)) := by
          rw [Complex.ofReal_sum]
          trans ∑ n ∈ Finset.Ioc M (M + N), ∑ r : ι, ∑ s : ι,
              v r * star (v s) * CircleMethod.stdExp ((n : ℝ) * (α r - α s))
          · refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [star_mul, CircleMethod.star_stdExp,
              show (v r * CircleMethod.stdExp ((n : ℝ) * α r)) *
                  (CircleMethod.stdExp (-((n : ℝ) * α s)) * star (v s)) =
                v r * star (v s) * (CircleMethod.stdExp ((n : ℝ) * α r) *
                  CircleMethod.stdExp (-((n : ℝ) * α s))) by ring, ← CircleMethod.stdExp_add]
            congr 2; ring
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum]
        rw [hexp]
        have hdiag : ∀ r : ι, ∑ n ∈ Finset.Ioc M (M + N),
            CircleMethod.stdExp ((n : ℝ) * (α r - α r)) = (N : ℂ) := fun r ↦ by
          simp only [sub_self, mul_zero, CircleMethod.stdExp_zero, Finset.sum_const, Int.card_Ioc,
            add_sub_cancel_left, Int.toNat_natCast, nsmul_one]
        have hoff : ∀ {r s : ι}, r ≠ s →
            ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * (α r - α s)) =
              (2 * Complex.I)⁻¹ * ((CircleMethod.stdExp (A * α r) *
                  star (CircleMethod.stdExp (A * α s)) -
                CircleMethod.stdExp (B * α r) * star (CircleMethod.stdExp (B * α s))) *
                (LargeSieve.cscKernel α r s : ℂ)) := fun {r s} hrs ↦ by
          have hsin : Real.sin (Real.pi * (α r - α s)) ≠ 0 := by
            intro h0; rw [Real.sin_eq_zero_iff] at h0; obtain ⟨m, hm⟩ := h0
            have h1 := hsep hrs
            have heq : α r - α s = (m : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
            rw [heq, Real.distInt_intCast] at h1; linarith [hδ r, le_max_left (δ r) (δ s)]
          have hmul := two_I_sin_mul_sum_Ioc_stdExp_aux M N (α r - α s)
          have h2I : (2 : ℂ) * Complex.I * (Real.sin (Real.pi * (α r - α s)) : ℂ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
              (Complex.ofReal_ne_zero.mpr hsin)
          have hrhs : CircleMethod.stdExp (A * (α r - α s)) - CircleMethod.stdExp (B * (α r -
            α s)) =
              CircleMethod.stdExp (A * α r) * star (CircleMethod.stdExp (A * α s)) -
                CircleMethod.stdExp (B * α r) * star (CircleMethod.stdExp (B * α s)) := by
            simp_rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]; congr 2 <;> ring
          rw [show ((M : ℝ) + N + 1 / 2) = A from rfl, show ((M : ℝ) + 1 / 2) = B from rfl,
            hrhs] at hmul
          rw [LargeSieve.cscKernel_of_ne α hrs, Complex.ofReal_inv,
            ← inv_mul_cancel_left₀ h2I (∑ n ∈ Finset.Ioc M (M + N),
              CircleMethod.stdExp ((n : ℝ) * (α r - α s))), hmul, mul_inv]
          ring
        have hsplit : ∑ r : ι, ∑ s : ι, v r * star (v s) *
              ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * (α r - α s)) =
            (∑ r : ι, v r * star (v r) * (N : ℂ)) +
              ∑ r : ι, ∑ s ∈ Finset.univ.erase r, v r * star (v s) *
                ∑ n ∈ Finset.Ioc M (M + N), CircleMethod.stdExp ((n : ℝ) * (α r - α s)) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hdiag r]
        rw [hsplit]; congr 1
        · rw [Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by
            rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]; ring
        · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
            LargeSieve.cscKernel_self, Complex.ofReal_zero, mul_zero, mul_zero, sub_self, zero_add,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [hoff (Finset.ne_of_mem_erase hs).symm]; dsimp [x₁, x₂]
          rw [map_mul, map_mul]; ring
      have hnorm : ∑ n ∈ Finset.Ioc M (M + N),
            ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 ≤
          (N : ℝ) * ∑ r : ι, ‖v r‖ ^ 2 +
            (1 / 2 : ℝ) *
              (‖∑ r : ι, ∑ s : ι, x₁ r * star (x₁ s) * (LargeSieve.cscKernel α r s : ℂ)‖ +
                ‖∑ r : ι, ∑ s : ι, x₂ r * star (x₂ s) * (LargeSieve.cscKernel α r s : ℂ)‖) := by
        have hnn : 0 ≤ ∑ n ∈ Finset.Ioc M (M + N),
            ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hsub : ‖(∑ r : ι, ∑ s : ι, x₁ r * star (x₁ s) * (LargeSieve.cscKernel α r s : ℂ)) -
            ∑ r : ι, ∑ s : ι, x₂ r * star (x₂ s) * (LargeSieve.cscKernel α r s : ℂ)‖ ≤
            ‖∑ r : ι, ∑ s : ι, x₁ r * star (x₁ s) * (LargeSieve.cscKernel α r s : ℂ)‖ +
            ‖∑ r : ι, ∑ s : ι, x₂ r * star (x₂ s) * (LargeSieve.cscKernel α r s : ℂ)‖ :=
          norm_sub_le _ _
        calc _ = ‖((∑ n ∈ Finset.Ioc M (M + N),
              ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
          _ ≤ ‖(N : ℂ) * ((∑ r : ι, ‖v r‖ ^ 2 : ℝ) : ℂ)‖ +
              ‖(2 * Complex.I)⁻¹ * ((∑ r : ι, ∑ s : ι, x₁ r * star (x₁ s) *
                (LargeSieve.cscKernel α r s : ℂ)) -
                ∑ r : ι, ∑ s : ι, x₂ r * star (x₂ s) * (LargeSieve.cscKernel α r s : ℂ))‖ := by
              rw [hC]; exact norm_add_le _ _
          _ ≤ _ := by
              rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), norm_mul, norm_inv,
                norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, one_div]
              linarith
      have hb1 := weightedFareyHilbert_cscKernel_bound hδ hsep x₁
      have hb2 := weightedFareyHilbert_cscKernel_bound hδ hsep x₂
      have hx1 : ∀ r, ‖x₁ r‖ = ‖v r‖ := fun r ↦ by
        dsimp [x₁]; rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
      have hx2 : ∀ r, ‖x₂ r‖ = ‖v r‖ := fun r ↦ by
        dsimp [x₂]; rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
      simp_rw [hx1] at hb1; simp_rw [hx2] at hb2
      calc _ ≤ (N : ℝ) * ∑ r : ι, ‖v r‖ ^ 2 + (49 / 25 : ℝ) * ∑ r : ι, (δ r)⁻¹ * ‖v r‖ ^ 2 := by
            linarith
        _ = _ := by rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun r _ ↦ by ring
    let w : ι → ℝ := fun r ↦ ((N : ℝ) + (49 / 25 : ℝ) * (δ r)⁻¹)⁻¹
    have hw_pos : ∀ r, 0 < w r := fun r ↦ inv_pos.mpr (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have := inv_pos.mpr (hδ r); linarith)
    let T : ℝ := ∑ r : ι, w r * ‖CircleMethod.trigPoly c M N (α r)‖ ^ 2
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw_pos r).le (sq_nonneg _) : 0 ≤
      T)
      with hT0 | hT_pos
    · change ∑ r : ι, w r * ‖CircleMethod.trigPoly c M N (α r)‖ ^ 2 ≤ _
      rw [← hT0]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · let v : ι → ℂ := fun r ↦ (w r : ℂ) * star (CircleMethod.trigPoly c M N (α r))
      have hT_eq : (T : ℂ) = ∑ n ∈ Finset.Ioc M (M + N),
          c n * ∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r) := by
        calc (T : ℂ) = ∑ r : ι, (w r : ℂ) *
                (star (CircleMethod.trigPoly c M N (α r)) * CircleMethod.trigPoly c M N (α r)) := by
              rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
          _ = ∑ r : ι, ∑ n ∈ Finset.Ioc M (M + N),
                c n * (v r * CircleMethod.stdExp ((n : ℝ) * α r)) :=
              Finset.sum_congr rfl fun r _ ↦ by
                nth_rw 2 [CircleMethod.trigPoly_def]
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun n _ ↦ by dsimp [v]; ring
          _ = _ := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      have htri : T ≤ ∑ n ∈ Finset.Ioc M (M + N),
          ‖c n‖ * ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ := by
        calc T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT_pos]
          _ ≤ ∑ n ∈ Finset.Ioc M (M + N),
                ‖c n * ∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ := by
                rw [hT_eq]; exact norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
      have hcs : T ^ 2 ≤ (∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2) *
          ∑ n ∈ Finset.Ioc M (M + N), ‖∑ r : ι, v r * CircleMethod.stdExp ((n : ℝ) * α r)‖ ^ 2 :=
        (pow_le_pow_left₀ hT_pos.le htri 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      have hdv : ∑ r : ι, ((N : ℝ) + (49 / 25 : ℝ) * (δ r)⁻¹) * ‖v r‖ ^ 2 = T :=
        Finset.sum_congr rfl fun r _ ↦ by
          dsimp [v]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos r),
            Complex.norm_conj, mul_pow]
          have hpos : (N : ℝ) + (49 / 25 : ℝ) * (δ r)⁻¹ ≠ 0 := by
            have : (1 : ℝ) ≤ N := by exact_mod_cast hN
            have := inv_pos.mpr (hδ r); linarith
          dsimp [w]; field_simp [hpos]
      have hd := hdual v; rw [hdv] at hd
      have hsq : T ^ 2 ≤ (∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2) * T :=
        hcs.trans (mul_le_mul_of_nonneg_left hd (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      rw [sq] at hsq; exact le_of_mul_le_mul_right hsq hT_pos
  let F : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 Q).sigma (fun r ↦ (Finset.Icc 1 r).filter (Nat.Coprime · r))
      |>.map ⟨fun p ↦ (p.1, p.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩
  let α : F → ℝ := fun p ↦ (p.1.2 : ℝ) / (p.1.1 : ℝ)
  let δ : F → ℝ := fun p ↦ ((p.1.1 : ℝ) * (Q : ℝ))⁻¹
  have hmem : ∀ p : F, 1 ≤ p.1.1 ∧ p.1.1 ≤ Q ∧ 1 ≤ p.1.2 ∧ p.1.2 ≤ p.1.1 ∧
      Nat.Coprime p.1.2 p.1.1 := fun ⟨⟨r, a⟩, hp⟩ ↦ by
    simp only [F, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
    obtain ⟨⟨r', a'⟩, ⟨⟨hr1, hrQ⟩, ⟨ha1, har⟩, hcop⟩, heq⟩ := hp
    cases heq; exact ⟨hr1, hrQ, ha1, har, hcop⟩
  have hδ : ∀ p : F, 0 < δ p := fun p ↦ by
    have hp := hmem p
    exact inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have hsep : ∀ ⦃p₁ p₂ : F⦄, p₁ ≠ p₂ → max (δ p₁) (δ p₂) ≤ Real.distInt (α p₁ - α p₂) := by
    intro p₁ p₂ hne
    have h1 := hmem p₁; have h2 := hmem p₂
    have hpair : (p₁.1.1, p₁.1.2) ≠ (p₂.1.1, p₂.1.2) := fun h ↦
      hne (Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
    have hdist := CircleMethod.inv_mul_le_distInt_div_sub_div h1.1 h2.1 h1.2.2.1 h1.2.2.2.1
      h2.2.2.1 h2.2.2.2.1 h1.2.2.2.2 h2.2.2.2.2 hpair
    have hp1 : (0 : ℝ) < p₁.1.1 := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1.1)
    have hp2 : (0 : ℝ) < p₂.1.1 := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h2.1)
    refine (max_le ?_ ?_).trans hdist
    · dsimp [δ]; rw [one_div]
      exact inv_anti₀ (mul_pos hp1 hp2)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h2.2.1) hp1.le)
    · dsimp [δ]; rw [one_div, mul_comm (p₁.1.1 : ℝ) (p₂.1.1 : ℝ)]
      exact inv_anti₀ (mul_pos hp2 hp1)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h1.2.1) hp2.le)
  refine le_trans ?_ (hgen hδ hsep)
  have heq_sum : ∑ r ∈ Finset.Icc 1 Q, ((N : ℝ) + (49 / 25 : ℝ) * (r : ℝ) * (Q : ℝ))⁻¹ *
        ∑ a ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r),
          ‖CircleMethod.trigPoly c M N ((a : ℝ) / (r : ℝ))‖ ^ 2 =
      ∑ p : F, ((N : ℝ) + (49 / 25 : ℝ) * (δ p)⁻¹)⁻¹ * ‖CircleMethod.trigPoly c M N (α p)‖ ^ 2 := by
    calc ∑ r ∈ Finset.Icc 1 Q, ((N : ℝ) + (49 / 25 : ℝ) * (r : ℝ) * (Q : ℝ))⁻¹ *
            ∑ a ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r),
              ‖CircleMethod.trigPoly c M N ((a : ℝ) / (r : ℝ))‖ ^ 2
        = ∑ p ∈ (Finset.Icc 1 Q).sigma (fun r ↦ (Finset.Icc 1 r).filter (Nat.Coprime · r)),
            ((N : ℝ) + (49 / 25 : ℝ) * (p.1 : ℝ) * (Q : ℝ))⁻¹ *
              ‖CircleMethod.trigPoly c M N ((p.2 : ℝ) / (p.1 : ℝ))‖ ^ 2 := by
          rw [Finset.sum_sigma]; simp_rw [Finset.mul_sum]
      _ = ∑ p ∈ F, ((N : ℝ) + (49 / 25 : ℝ) * (p.1 : ℝ) * (Q : ℝ))⁻¹ *
            ‖CircleMethod.trigPoly c M N ((p.2 : ℝ) / (p.1 : ℝ))‖ ^ 2 := by
          dsimp only [F]; rw [Finset.sum_map]; rfl
      _ = _ := by
          rw [← Finset.sum_coe_sort F]
          exact Finset.sum_congr rfl fun p _ ↦ by dsimp [α, δ]; rw [inv_inv, mul_assoc]
  exact heq_sum.le


/-- Non-vacuity witness demonstrating exact equality in the additive large sieve for
equispaced frequencies `k / R` (`R = 2`, `N = 1`). -/
theorem additiveLargeSieve_equispaced_equality_wit :
    ∃ (R : ℕ) (_hR : 1 ≤ R) (α : Fin R → ℝ) (c : ℤ → ℂ) (M : ℤ),
      LargeSieve.IsWellSpacedModOne ((R : ℝ)⁻¹) α ∧
        ∑ k : Fin R, ‖CircleMethod.trigPoly c M 1 (α k)‖ ^ 2 =
          (((1 : ℕ) : ℝ) - 1 + ((R : ℝ)⁻¹)⁻¹) * ∑ n ∈ Finset.Ioc M (M + 1), ‖c n‖ ^ 2 ∧
        0 < ∑ n ∈ Finset.Ioc M (M + 1), ‖c n‖ ^ 2 := by
  refine ⟨2, by omega, fun k ↦ (k.val : ℝ) / 2, fun _ ↦ 1, 0, ?_⟩
  have h := LargeSieve.montgomery_vaughan_additive_large_sieve_eq_of_equispaced (R := 2) (by omega)
    (fun _ ↦ 1) 0
  refine ⟨h.1, by simpa using h.2, ?_⟩
  simp



end PaperLib.NumberTheory.LargeSieveSelbergPiltz

end

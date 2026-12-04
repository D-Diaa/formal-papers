module

public import PaperLib.Probability.RandomMatrixUniversality.LindebergSwapping

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Tao--Vu Four-Moment Eigenvalue Comparison Theorem (Core Proof)

Assembles the pure-proof under standard Lean axioms of
`ProbabilityTheory.tao_vu_four_moment_comparison_uniform` and
`ProbabilityTheory.tao_vu_four_moment_comparison_core` from `LindebergSwapping`,
`CanonicalWignerModel`, `HolomorphicPerturbation`, `EigenvalueRepulsion`, and `EntrywiseLocalLaw`:

* Entrywise truncation and recentering at scale `τ = N ^ (-1/2 + ε)` with `O(N ^ (-c₁))` coupling.
* Product-measure realization via `map_truncCoords_eq_pi_of_indepFun_re_im` and smooth `Q`-cutoff
  removal via `exists_eigenvalueQ_prob` (`c_v = 2`).
* Coordinate-by-coordinate Lindeberg telescoping (`lindeberg_telescope_le_of_targetVar`) using
  `exists_localResolventBound_prob` (`c_v = 2, D = 4`) and
  `exists_deriv_bound_cutoff_observable_poly` with matching off-diagonal variance splits, `q = 4`
  off-diagonal Taylor expansion, and `q = 2` diagonal Taylor expansion.
* Small-`N` constant absorption for `1 ≤ N < N₀`.

## Main declarations

* `ProbabilityTheory.tao_vu_four_moment_comparison_uniform`: uniform-in-`k` (`1 ≤ k ≤ N ^ c₁`)
  symmetry-free four-moment comparison theorem for arbitrary standard Wigner ensembles with
  independent real/imaginary parts and matching off-diagonal variance splits.
* `ProbabilityTheory.tao_vu_four_moment_comparison_core`: fixed-arity four-moment comparison theorem
  for same-symmetry-class ensembles, obtained as a direct corollary of the uniform theorem.
-/

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open PaperLib.ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

private def truncCoordMeas {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (_hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (τ : ℝ) (p : Fin N × Fin N) : Measure ℝ :=
  P.map (truncRecenter P (fun ω ↦ coordsOfMatrix (H ω) p) τ)

private instance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (τ : ℝ) (p : Fin N × Fin N) :
    IsProbabilityMeasure (truncCoordMeas P hmeas τ p) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_truncRecenter P (measurable_coordsOfMatrix_apply hmeas p) τ).aemeasurable).mpr
    inferInstance

private lemma rpow_comb_step {N : ℕ} (hN : 1 ≤ N) {c₁ θ β γ : ℝ} {d : ℕ}
    (hexp : c₁ + (d : ℝ) * θ + β ≤ γ) :
    (N : ℝ) ^ c₁ * (N : ℝ) ^ ((d : ℝ) * θ) * (N : ℝ) ^ β ≤ (N : ℝ) ^ γ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
  exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp

private lemma extract_uniform_moment_max {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {μ : ℕ → ℝ} (hM : HasUniformMoments H P μ) {N p₀ : ℕ} (hN : 1 ≤ N) (hp₀ : 5 ≤ p₀)
    {M_max : ℝ} (hbound : ∀ d ∈ ({1, 2, 3, 4, 5, p₀} : Finset ℕ), μ d ≤ M_max) :
    ∀ d ∈ ({1, 2, 3, 4, 5, p₀} : Finset ℕ),
      ∀ i j : Fin N, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) d (P N) ∧
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ d ∂(P N) ≤ M_max := by
  intro d hd i j
  have hd1 : 1 ≤ d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h := ((hasUniformMoments_def H P μ).mp hM d hd1).2 N hN i j
  exact ⟨h.1, h.2.trans (hbound d hd)⟩

private lemma diag_step_error_le_uniform {N k : ℕ} (hN : 1 ≤ N)
    {c₀' δ ε c₁ C₁ M_max C_abs : ℝ}
    (hδ_eq : δ = c₀' / 20) (hε_eq : ε = δ / 120) (hc₁_eq : c₁ = δ / 40)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 80) (hC₁ : 0 < C₁) (hM1 : 1 ≤ M_max) (hCabs : 0 < C_abs)
    (hkN : (k : ℝ) ≤ (N : ℝ) ^ c₁)
    {ν₁ ν₂ : Measure ℝ}
    (hd2 : |∫ t, t ^ 2 ∂ν₁ - ∫ t, t ^ 2 ∂ν₂| ≤ (C₁ + 4 * M_max ^ 2) * (N : ℝ) ^ (-1 - c₀'))
    (hd3 : (∫ t, |t| ^ 3 ∂ν₁) + (∫ t, |t| ^ 3 ∂ν₂) ≤
      32 * M_max ^ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2)) :
    let B_G : ℝ := (N : ℝ) ^ c₁
    let C_der : ℝ := C_abs * (k : ℝ) ^ 10
    let A_N : ℝ := 896 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε)
    2 * B_G * (N : ℝ) ^ (-4 : ℝ) +
      (∑ d ∈ Finset.Icc 2 2,
        (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) * |∫ t, t ^ d ∂ν₁ - ∫ t, t ^ d ∂ν₂|) +
      (C_der * B_G * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
        ((∫ t, |t| ^ 3 ∂ν₁) + (∫ t, |t| ^ 3 ∂ν₂)) ≤
      (2 + C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2 +
        896 ^ 3 * (32 * M_max ^ 3) / 6)) * (N : ℝ) ^ (-1 - c₁) := by
  intro B_G C_der A_N
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM_nn : 0 ≤ M_max := by linarith
  have hk10 : (k : ℝ) ^ 10 ≤ (N : ℝ) ^ (10 * c₁) := by
    calc (k : ℝ) ^ 10 ≤ ((N : ℝ) ^ c₁) ^ 10 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hkN 10
      _ = (N : ℝ) ^ (10 * c₁) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ c₁) 10, ← Real.rpow_mul hN_pos.le]
          congr 1; ring
  have hCB_le : C_der * B_G ≤ C_abs * (N : ℝ) ^ (11 * c₁) := by
    dsimp only [C_der, B_G]
    calc C_abs * (k : ℝ) ^ 10 * (N : ℝ) ^ c₁
        ≤ C_abs * (N : ℝ) ^ (10 * c₁) * (N : ℝ) ^ c₁ := by gcongr
      _ = C_abs * ((N : ℝ) ^ (10 * c₁) * (N : ℝ) ^ c₁) := by ring
      _ = C_abs * (N : ℝ) ^ (11 * c₁) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hA_pow (d : ℕ) :
      A_N ^ d = (896 : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) * (3 * δ / 2 + 45 * ε)) := by
    dsimp only [A_N]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
    congr 2; ring
  have ht0 : 2 * B_G * (N : ℝ) ^ (-4 : ℝ) ≤ 2 * (N : ℝ) ^ (-1 - c₁) := by
    dsimp only [B_G]
    rw [mul_assoc, ← Real.rpow_add hN_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by norm_num)
  have ht2 : (C_der * B_G * A_N ^ 2 / ((2 : ℕ).factorial : ℝ)) *
      |∫ t, t ^ 2 ∂ν₁ - ∫ t, t ^ 2 ∂ν₂| ≤
      (C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2)) * (N : ℝ) ^ (-1 - c₁) := by
    have hstep1 : (C_der * B_G * A_N ^ 2 / ((2 : ℕ).factorial : ℝ)) *
        |∫ t, t ^ 2 ∂ν₁ - ∫ t, t ^ 2 ∂ν₂| ≤
        (C_abs * (N : ℝ) ^ (11 * c₁) * A_N ^ 2 / ((2 : ℕ).factorial : ℝ)) *
          ((C₁ + 4 * M_max ^ 2) * (N : ℝ) ^ (-1 - c₀')) := by
      gcongr
    refine hstep1.trans ?_
    rw [hA_pow 2, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]
    have hcomb := rpow_comb_step hN (d := 2) (c₁ := 11 * c₁) (θ := 3 * δ / 2 + 45 * ε)
      (β := -1 - c₀') (γ := -1 - c₁) (by norm_num; linarith)
    calc C_abs * (N : ℝ) ^ (11 * c₁) *
            (896 ^ 2 * (N : ℝ) ^ ((2 : ℕ) * (3 * δ / 2 + 45 * ε))) / 2 *
            ((C₁ + 4 * M_max ^ 2) * (N : ℝ) ^ (-1 - c₀'))
        = (C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2)) *
            ((N : ℝ) ^ (11 * c₁) * (N : ℝ) ^ ((2 : ℕ) * (3 * δ / 2 + 45 * ε)) *
              (N : ℝ) ^ (-1 - c₀')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcomb (by positivity)
  have ht3 : (C_der * B_G * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
      ((∫ t, |t| ^ 3 ∂ν₁) + (∫ t, |t| ^ 3 ∂ν₂)) ≤
      (C_abs * (896 ^ 3 * (32 * M_max ^ 3) / 6)) * (N : ℝ) ^ (-1 - c₁) := by
    have hstep1 : (C_der * B_G * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
        ((∫ t, |t| ^ 3 ∂ν₁) + (∫ t, |t| ^ 3 ∂ν₂)) ≤
        (C_abs * (N : ℝ) ^ (11 * c₁) * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
          (32 * M_max ^ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2)) := by
      have hnn : 0 ≤ (∫ t, |t| ^ 3 ∂ν₁) + (∫ t, |t| ^ 3 ∂ν₂) :=
        add_nonneg (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)
      gcongr
    refine hstep1.trans ?_
    rw [hA_pow 3, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]
    have hcomb := rpow_comb_step hN (d := 3) (c₁ := 11 * c₁) (θ := 3 * δ / 2 + 45 * ε)
      (β := -(3 : ℝ) / 2) (γ := -1 - c₁) (by norm_num; linarith)
    calc C_abs * (N : ℝ) ^ (11 * c₁) *
            (896 ^ 3 * (N : ℝ) ^ ((3 : ℕ) * (3 * δ / 2 + 45 * ε))) / 6 *
            (32 * M_max ^ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2))
        = (C_abs * (896 ^ 3 * (32 * M_max ^ 3) / 6)) *
            ((N : ℝ) ^ (11 * c₁) * (N : ℝ) ^ ((3 : ℕ) * (3 * δ / 2 + 45 * ε)) *
              (N : ℝ) ^ (-(3 : ℝ) / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hsum2 : Finset.Icc 2 2 = {2} := by decide
  rw [hsum2, Finset.sum_singleton]
  linarith

private lemma off_step_error_le_uniform {N k : ℕ} (hN : 1 ≤ N)
    {c₀' δ ε c₁ C₁ M_max C_abs : ℝ}
    (hδ_eq : δ = c₀' / 20) (hε_eq : ε = δ / 120) (hc₁_eq : c₁ = δ / 40)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 80) (hC₁ : 0 < C₁) (hM1 : 1 ≤ M_max) (hCabs : 0 < C_abs)
    (hkN : (k : ℝ) ≤ (N : ℝ) ^ c₁)
    {ν₁ ν₂ : Measure ℝ}
    (hd2 : |∫ t, t ^ 2 ∂ν₁ - ∫ t, t ^ 2 ∂ν₂| ≤ (C₁ + 4 * M_max ^ 2) * (N : ℝ) ^ (-2 - c₀'))
    (hd3 : |∫ t, t ^ 3 ∂ν₁ - ∫ t, t ^ 3 ∂ν₂| ≤ (C₁ + 12 * M_max ^ 3) * (N : ℝ) ^ (-2 - c₀'))
    (hd4 : |∫ t, t ^ 4 ∂ν₁ - ∫ t, t ^ 4 ∂ν₂| ≤
      (C₁ + 28 * M_max ^ 4) * (N : ℝ) ^ (-(5 : ℝ) / 2 - c₀'))
    (hd5 : (∫ t, |t| ^ 5 ∂ν₁) + (∫ t, |t| ^ 5 ∂ν₂) ≤
      128 * M_max ^ 5 * (N : ℝ) ^ (-(5 : ℝ) / 2)) :
    let B_G : ℝ := (N : ℝ) ^ c₁
    let C_der : ℝ := C_abs * (k : ℝ) ^ 10
    let A_N : ℝ := 896 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε)
    2 * B_G * (N : ℝ) ^ (-4 : ℝ) +
      (∑ d ∈ Finset.Icc 2 4,
        (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) * |∫ t, t ^ d ∂ν₁ - ∫ t, t ^ d ∂ν₂|) +
      (C_der * B_G * A_N ^ 5 / ((5 : ℕ).factorial : ℝ)) *
        ((∫ t, |t| ^ 5 ∂ν₁) + (∫ t, |t| ^ 5 ∂ν₂)) ≤
      (2 + C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2 +
        896 ^ 3 * (C₁ + 12 * M_max ^ 3) / 6 +
        896 ^ 4 * (C₁ + 28 * M_max ^ 4) / 24 +
        896 ^ 5 * (128 * M_max ^ 5) / 120)) * (N : ℝ) ^ (-2 - c₁) := by
  intro B_G C_der A_N
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM_nn : 0 ≤ M_max := by linarith
  have hk10 : (k : ℝ) ^ 10 ≤ (N : ℝ) ^ (10 * c₁) := by
    calc (k : ℝ) ^ 10 ≤ ((N : ℝ) ^ c₁) ^ 10 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hkN 10
      _ = (N : ℝ) ^ (10 * c₁) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ c₁) 10, ← Real.rpow_mul hN_pos.le]
          congr 1; ring
  have hCB_le : C_der * B_G ≤ C_abs * (N : ℝ) ^ (11 * c₁) := by
    dsimp only [C_der, B_G]
    calc C_abs * (k : ℝ) ^ 10 * (N : ℝ) ^ c₁
        ≤ C_abs * (N : ℝ) ^ (10 * c₁) * (N : ℝ) ^ c₁ := by gcongr
      _ = C_abs * ((N : ℝ) ^ (10 * c₁) * (N : ℝ) ^ c₁) := by ring
      _ = C_abs * (N : ℝ) ^ (11 * c₁) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hA_pow (d : ℕ) :
      A_N ^ d = (896 : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) * (3 * δ / 2 + 45 * ε)) := by
    dsimp only [A_N]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
    congr 2; ring
  have ht0 : 2 * B_G * (N : ℝ) ^ (-4 : ℝ) ≤ 2 * (N : ℝ) ^ (-2 - c₁) := by
    dsimp only [B_G]
    rw [mul_assoc, ← Real.rpow_add hN_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by norm_num)
  have ht2 : (C_der * B_G * A_N ^ 2 / ((2 : ℕ).factorial : ℝ)) *
      |∫ t, t ^ 2 ∂ν₁ - ∫ t, t ^ 2 ∂ν₂| ≤
      (C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2)) * (N : ℝ) ^ (-2 - c₁) := by
    have hstep1 : (C_der * B_G * A_N ^ 2 / ((2 : ℕ).factorial : ℝ)) *
        |∫ t, t ^ 2 ∂ν₁ - ∫ t, t ^ 2 ∂ν₂| ≤
        (C_abs * (N : ℝ) ^ (11 * c₁) * A_N ^ 2 / ((2 : ℕ).factorial : ℝ)) *
          ((C₁ + 4 * M_max ^ 2) * (N : ℝ) ^ (-2 - c₀')) := by
      gcongr
    refine hstep1.trans ?_
    rw [hA_pow 2, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]
    have hcomb := rpow_comb_step hN (d := 2) (c₁ := 11 * c₁) (θ := 3 * δ / 2 + 45 * ε)
      (β := -2 - c₀') (γ := -2 - c₁) (by norm_num; linarith)
    calc C_abs * (N : ℝ) ^ (11 * c₁) *
            (896 ^ 2 * (N : ℝ) ^ ((2 : ℕ) * (3 * δ / 2 + 45 * ε))) / 2 *
            ((C₁ + 4 * M_max ^ 2) * (N : ℝ) ^ (-2 - c₀'))
        = (C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2)) *
            ((N : ℝ) ^ (11 * c₁) * (N : ℝ) ^ ((2 : ℕ) * (3 * δ / 2 + 45 * ε)) *
              (N : ℝ) ^ (-2 - c₀')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcomb (by positivity)
  have ht3 : (C_der * B_G * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
      |∫ t, t ^ 3 ∂ν₁ - ∫ t, t ^ 3 ∂ν₂| ≤
      (C_abs * (896 ^ 3 * (C₁ + 12 * M_max ^ 3) / 6)) * (N : ℝ) ^ (-2 - c₁) := by
    have hstep1 : (C_der * B_G * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
        |∫ t, t ^ 3 ∂ν₁ - ∫ t, t ^ 3 ∂ν₂| ≤
        (C_abs * (N : ℝ) ^ (11 * c₁) * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
          ((C₁ + 12 * M_max ^ 3) * (N : ℝ) ^ (-2 - c₀')) := by
      gcongr
    refine hstep1.trans ?_
    rw [hA_pow 3, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]
    have hcomb := rpow_comb_step hN (d := 3) (c₁ := 11 * c₁) (θ := 3 * δ / 2 + 45 * ε)
      (β := -2 - c₀') (γ := -2 - c₁) (by norm_num; linarith)
    calc C_abs * (N : ℝ) ^ (11 * c₁) *
            (896 ^ 3 * (N : ℝ) ^ ((3 : ℕ) * (3 * δ / 2 + 45 * ε))) / 6 *
            ((C₁ + 12 * M_max ^ 3) * (N : ℝ) ^ (-2 - c₀'))
        = (C_abs * (896 ^ 3 * (C₁ + 12 * M_max ^ 3) / 6)) *
            ((N : ℝ) ^ (11 * c₁) * (N : ℝ) ^ ((3 : ℕ) * (3 * δ / 2 + 45 * ε)) *
              (N : ℝ) ^ (-2 - c₀')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcomb (by positivity)
  have ht4 : (C_der * B_G * A_N ^ 4 / ((4 : ℕ).factorial : ℝ)) *
      |∫ t, t ^ 4 ∂ν₁ - ∫ t, t ^ 4 ∂ν₂| ≤
      (C_abs * (896 ^ 4 * (C₁ + 28 * M_max ^ 4) / 24)) * (N : ℝ) ^ (-2 - c₁) := by
    have hstep1 : (C_der * B_G * A_N ^ 4 / ((4 : ℕ).factorial : ℝ)) *
        |∫ t, t ^ 4 ∂ν₁ - ∫ t, t ^ 4 ∂ν₂| ≤
        (C_abs * (N : ℝ) ^ (11 * c₁) * A_N ^ 4 / ((4 : ℕ).factorial : ℝ)) *
          ((C₁ + 28 * M_max ^ 4) * (N : ℝ) ^ (-(5 : ℝ) / 2 - c₀')) := by
      gcongr
    refine hstep1.trans ?_
    rw [hA_pow 4, show ((4 : ℕ).factorial : ℝ) = 24 by norm_num]
    have hcomb := rpow_comb_step hN (d := 4) (c₁ := 11 * c₁) (θ := 3 * δ / 2 + 45 * ε)
      (β := -(5 : ℝ) / 2 - c₀') (γ := -2 - c₁) (by norm_num; linarith)
    calc C_abs * (N : ℝ) ^ (11 * c₁) *
            (896 ^ 4 * (N : ℝ) ^ ((4 : ℕ) * (3 * δ / 2 + 45 * ε))) / 24 *
            ((C₁ + 28 * M_max ^ 4) * (N : ℝ) ^ (-(5 : ℝ) / 2 - c₀'))
        = (C_abs * (896 ^ 4 * (C₁ + 28 * M_max ^ 4) / 24)) *
            ((N : ℝ) ^ (11 * c₁) * (N : ℝ) ^ ((4 : ℕ) * (3 * δ / 2 + 45 * ε)) *
              (N : ℝ) ^ (-(5 : ℝ) / 2 - c₀')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcomb (by positivity)
  have ht5 : (C_der * B_G * A_N ^ 5 / ((5 : ℕ).factorial : ℝ)) *
      ((∫ t, |t| ^ 5 ∂ν₁) + (∫ t, |t| ^ 5 ∂ν₂)) ≤
      (C_abs * (896 ^ 5 * (128 * M_max ^ 5) / 120)) * (N : ℝ) ^ (-2 - c₁) := by
    have hstep1 : (C_der * B_G * A_N ^ 5 / ((5 : ℕ).factorial : ℝ)) *
        ((∫ t, |t| ^ 5 ∂ν₁) + (∫ t, |t| ^ 5 ∂ν₂)) ≤
        (C_abs * (N : ℝ) ^ (11 * c₁) * A_N ^ 5 / ((5 : ℕ).factorial : ℝ)) *
          (128 * M_max ^ 5 * (N : ℝ) ^ (-(5 : ℝ) / 2)) := by
      have hnn : 0 ≤ (∫ t, |t| ^ 5 ∂ν₁) + (∫ t, |t| ^ 5 ∂ν₂) :=
        add_nonneg (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)
      gcongr
    refine hstep1.trans ?_
    rw [hA_pow 5, show ((5 : ℕ).factorial : ℝ) = 120 by norm_num]
    have hcomb := rpow_comb_step hN (d := 5) (c₁ := 11 * c₁) (θ := 3 * δ / 2 + 45 * ε)
      (β := -(5 : ℝ) / 2) (γ := -2 - c₁) (by norm_num; linarith)
    calc C_abs * (N : ℝ) ^ (11 * c₁) *
            (896 ^ 5 * (N : ℝ) ^ ((5 : ℕ) * (3 * δ / 2 + 45 * ε))) / 120 *
            (128 * M_max ^ 5 * (N : ℝ) ^ (-(5 : ℝ) / 2))
        = (C_abs * (896 ^ 5 * (128 * M_max ^ 5) / 120)) *
            ((N : ℝ) ^ (11 * c₁) * (N : ℝ) ^ ((5 : ℕ) * (3 * δ / 2 + 45 * ε)) *
              (N : ℝ) ^ (-(5 : ℝ) / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hsum24 : Finset.Icc 2 4 = {2, 3, 4} := by decide
  rw [hsum24, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  linarith

private lemma large_N_comparison_uniform {Ω : Type*} {Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {N k p₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {H' : Ω' → Matrix (Fin N) (Fin N) ℂ}
    (hN4 : 4 ≤ N) (hk1 : 1 ≤ k) (hp₀ : 5 ≤ p₀)
    {c₀ c₀' δ ε c₁ c₂ c₂' C₁ M_max C_abs C_Q : ℝ}
    (hc₀'_le : c₀' ≤ c₀) (hc₀'_le4 : c₀' ≤ 1 / 4)
    (hδ_eq : δ = c₀' / 20) (hε_eq : ε = δ / 120) (hc₁_eq : c₁ = δ / 40)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 80) (hC₁ : 0 < C₁) (hM1 : 1 ≤ M_max)
    (hCabs : 0 < C_abs) (hCQ : 0 < C_Q)
    (hkN : (k : ℝ) ≤ (N : ℝ) ^ c₁)
    (hp₀_eps : ∀ r : ℕ, r ≤ 4 → (8 : ℝ) ≤ ε * ((p₀ - r : ℕ) : ℝ))
    (hW : IsStandardWignerMatrix H P c₂) (hW' : IsStandardWignerMatrix H' P' c₂')
    (hLp_H : ∀ d ∈ ({1, 2, 3, 4, 5, p₀} : Finset ℕ),
      ∀ i j : Fin N, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) d P ∧
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ d ∂P ≤ M_max)
    (hLp_H' : ∀ d ∈ ({1, 2, 3, 4, 5, p₀} : Finset ℕ),
      ∀ i j : Fin N, MemLp (fun ω' ↦ ((Real.sqrt N : ℝ) : ℂ) * H' ω' i j) d P' ∧
        ∫ ω', ‖((Real.sqrt N : ℝ) : ℂ) * H' ω' i j‖ ^ d ∂P' ≤ M_max)
    (hre_im : ∀ i j : Fin N, i < j →
      IndepFun (fun ω ↦ (H ω i j).re) (fun ω ↦ (H ω i j).im) P)
    (hre_im' : ∀ i j : Fin N, i < j →
      IndepFun (fun ω' ↦ (H' ω' i j).re) (fun ω' ↦ (H' ω' i j).im) P')
    (hoff : ∀ i j : Fin N, i < j → ∀ a b : ℕ, a + b ≤ 4 →
      |∫ ω, ((Real.sqrt N * (H ω i j).re) ^ a * (Real.sqrt N * (H ω i j).im) ^ b) ∂P -
        ∫ ω', ((Real.sqrt N * (H' ω' i j).re) ^ a * (Real.sqrt N * (H' ω' i j).im) ^ b) ∂P'| ≤
        C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 - c₀))
    (hoff2 : ∀ i j : Fin N, i < j →
      |∫ ω, (Real.sqrt N * (H ω i j).re) ^ 2 ∂P -
        ∫ ω', (Real.sqrt N * (H' ω' i j).re) ^ 2 ∂P'| ≤
        C₁ * (N : ℝ) ^ (-1 - c₀))
    (hdiag : ∀ i : Fin N, ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
      |∫ ω, (Real.sqrt N * (H ω i i).re) ^ r ∂P -
        ∫ ω', (Real.sqrt N * (H' ω' i i).re) ^ r ∂P'| ≤
        C₁ * (N : ℝ) ^ (-c₀))
    (hvar7 : 16 * M_max ^ 2 ≤ (N : ℝ) ^ (7 : ℝ))
    (hvar_c0 : 8 * C₁ ≤ (N : ℝ) ^ c₀')
    (idx : Fin k → Fin (Fintype.card (Fin N))) (γ : Fin k → ℝ)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : ContDiff ℝ 5 G)
    (hGb : ∀ α : MultiIndex k, α.degree ≤ 5 → ∀ x, |euclidPartialDeriv α G x| ≤ (N : ℝ) ^ c₁)
    (hderiv_p :
      ∀ (p : Fin N × Fin N) {H₀ : Matrix (Fin N) (Fin N) ℂ}
        (hL : HasLocalResolventBound H₀ ε (12 * (N : ℝ) ^ (2 * ε) + 4) ((N : ℝ) ^ (-4 * ε))),
        ‖H₀‖ ≤ 12 * (N : ℝ) ^ (2 * ε) →
        let f : ℝ → ℝ := fun t ↦
          G (WithLp.toLp 2 fun r : Fin k ↦
              (N : ℝ) * ((isHermitian_add_ofReal_smul hL.isHermitian
                (isHermitian_elemMatrix p) t).eigenvalues₀ (idx r) - γ r)) *
            ∏ r : Fin k, eigenvalueQCutoff (H₀ + (t : ℂ) • elemMatrix p)
              (isHermitian_add_ofReal_smul hL.isHermitian (isHermitian_elemMatrix p) t)
              (idx r) ((N : ℝ) ^ (3 * δ))
        ∀ t ∈ Set.Icc (-2 * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε))
            (2 * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε)),
          ContDiffAt ℝ (5 : WithTop ℕ∞) f t ∧
            ∀ d : ℕ, d ≤ 5 →
              |iteratedDeriv d f t| ≤
                (C_abs * (k : ℝ) ^ 10) * (N : ℝ) ^ c₁ *
                  (896 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε)) ^ d)
    (hloc_prob : ∀ {K : ℝ≥0} {μ : Fin N × Fin N → Measure ℝ} [∀ q, IsProbabilityMeasure (μ q)],
      (K : ℝ) ≤ (N : ℝ) ^ (-1 + 3 * ε) →
      IsSubgaussianWignerMatrix (matrixOfCoords (N := N)) (Measure.pi μ) K 2 →
      (Measure.pi μ).real {x | ¬ (HasLocalResolventBound (matrixOfCoords x) ε
        (12 * (N : ℝ) ^ (2 * ε) + 4) ((N : ℝ) ^ (-4 * ε)) ∧
        ‖matrixOfCoords x‖ ≤ 12 * (N : ℝ) ^ (2 * ε))} ≤ (N : ℝ) ^ (-4 : ℝ))
    (hQ_prob : ∀ {K : ℝ≥0} {μ : Fin N × Fin N → Measure ℝ} [∀ q, IsProbabilityMeasure (μ q)],
      (K : ℝ) ≤ (N : ℝ) ^ (-1 + 3 * ε) →
      IsSubgaussianWignerMatrix (matrixOfCoords (N := N)) (Measure.pi μ) K 2 →
      (∀ i j : Fin N, i ≠ j → (2 * (N : ℝ))⁻¹ ≤ ∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi μ)) →
      ∀ α : Fin (Fintype.card (Fin N)),
        (Measure.pi μ).real {x |
          (∃ β : Fin (Fintype.card (Fin N)), β ≠ α ∧
            (isHermitian_matrixOfCoords x).eigenvalues₀ β =
              (isHermitian_matrixOfCoords x).eigenvalues₀ α) ∨
          (N : ℝ) ^ (3 * δ) < eigenvalueQ (matrixOfCoords x) (isHermitian_matrixOfCoords x) α} ≤
          C_Q * (N : ℝ) ^ (-δ / 2)) :
    |∫ ω, G (WithLp.toLp 2 fun r ↦
        (N : ℝ) * ((hW.isHermitian ω).eigenvalues₀ (idx r) - γ r)) ∂P -
      ∫ ω', G (WithLp.toLp 2 fun r ↦
        (N : ℝ) * ((hW'.isHermitian ω').eigenvalues₀ (idx r) - γ r)) ∂P'| ≤
      (4 * M_max + 2 * C_Q +
        (2 + C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2 +
          896 ^ 3 * (32 * M_max ^ 3) / 6)) +
        (2 + C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2 +
          896 ^ 3 * (C₁ + 12 * M_max ^ 3) / 6 +
          896 ^ 4 * (C₁ + 28 * M_max ^ 4) / 24 +
          896 ^ 5 * (128 * M_max ^ 5) / 120))) * (N : ℝ) ^ (-c₁) := by
  have hN : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM_nn : 0 ≤ M_max := by linarith
  have hε_pos : 0 < ε := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let τ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + ε)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hN_pos _
  let B_G : ℝ := (N : ℝ) ^ c₁
  have hBG_nn : 0 ≤ B_G := Real.rpow_nonneg hN_pos.le _
  let C_der : ℝ := C_abs * (k : ℝ) ^ 10
  have hCder_pos : 0 < C_der := by positivity
  have hG0 : ∀ y, |G y| ≤ B_G := fun y ↦ by
    simpa [euclidPartialDeriv_zero] using hGb 0 (by simp [MultiIndex.degree_zero]) y
  let K : ℝ≥0 := NNReal.mk τ hτ_pos.le ^ 2
  have hK_le : (K : ℝ) ≤ (N : ℝ) ^ (-1 + 3 * ε) := by
    have hK_eq : (K : ℝ) = (N : ℝ) ^ (-1 + 2 * ε) := by
      simp only [K, NNReal.coe_pow, NNReal.coe_mk, τ]
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
      congr 1; ring
    rw [hK_eq]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hW_aw := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    ((isStandardWignerMatrix_def _ _ _).mp hW).1
  have hW'_aw := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    ((isStandardWignerMatrix_def _ _ _).mp hW').1
  have hmeas_H : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j := hW_aw.2.2.2.2.1
  have hmeas_H' : ∀ i j : Fin N, Measurable fun ω' ↦ H' ω' i j := hW'_aw.2.2.2.2.1
  let X_tr : Ω → (Fin N × Fin N → ℝ) :=
    fun ω p ↦ truncRecenter P (fun ω' ↦ coordsOfMatrix (H ω') p) τ ω
  let X_tr' : Ω' → (Fin N × Fin N → ℝ) :=
    fun ω' p ↦ truncRecenter P' (fun ω'' ↦ coordsOfMatrix (H' ω'') p) τ ω'
  have hX_meas (p : Fin N × Fin N) : Measurable (fun ω ↦ X_tr ω p) :=
    measurable_truncRecenter P (measurable_coordsOfMatrix_apply hmeas_H p) τ
  have hX'_meas (p : Fin N × Fin N) : Measurable (fun ω' ↦ X_tr' ω' p) :=
    measurable_truncRecenter P' (measurable_coordsOfMatrix_apply hmeas_H' p) τ
  let ν : Fin N × Fin N → Measure ℝ := truncCoordMeas P hmeas_H τ
  let ν' : Fin N × Fin N → Measure ℝ := truncCoordMeas P' hmeas_H' τ
  have hcoup1 := abs_integral_microscopic_sub_trunc_le hN hW (p₀ := p₀) (by omega)
    (hLp_H p₀ (by simp)) hτ_pos idx γ hG hBG_nn hGb
  have hcoup2 := abs_integral_microscopic_sub_trunc_le hN hW' (p₀ := p₀) (by omega)
    (hLp_H' p₀ (by simp)) hτ_pos idx γ hG hBG_nn hGb
  have hcoup_rhs : 2 * (k : ℝ) * B_G * (N : ℝ) ^ 3 * (τ ^ (p₀ - 1))⁻¹ *
      ((N : ℝ) ^ (-(p₀ : ℝ) / 2) * M_max) ≤ 2 * M_max * (N : ℝ) ^ (-c₁) := by
    have hfac : (τ ^ (p₀ - 1))⁻¹ * (N : ℝ) ^ (-(p₀ : ℝ) / 2) ≤ (N : ℝ) ^ (-(17 : ℝ) / 2) := by
      rw [rpow_trunc_factor hN (by omega : 1 ≤ p₀)]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [hp₀_eps 1 (by omega)])
    have hexp : (k : ℝ) * B_G * (N : ℝ) ^ 3 * (N : ℝ) ^ (-(17 : ℝ) / 2) ≤ (N : ℝ) ^ (-c₁) := by
      calc (k : ℝ) * B_G * (N : ℝ) ^ 3 * (N : ℝ) ^ (-(17 : ℝ) / 2)
          ≤ (N : ℝ) ^ c₁ * B_G * (N : ℝ) ^ 3 * (N : ℝ) ^ (-(17 : ℝ) / 2) := by gcongr
        _ = (N : ℝ) ^ (2 * c₁ + 3 - 17 / 2) := by
            dsimp only [B_G]
            rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
              ← Real.rpow_add hN_pos]
            congr 1; norm_num; ring
        _ ≤ (N : ℝ) ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc 2 * (k : ℝ) * B_G * (N : ℝ) ^ 3 * (τ ^ (p₀ - 1))⁻¹ *
            ((N : ℝ) ^ (-(p₀ : ℝ) / 2) * M_max)
        = 2 * M_max * ((k : ℝ) * B_G * (N : ℝ) ^ 3 *
            ((τ ^ (p₀ - 1))⁻¹ * (N : ℝ) ^ (-(p₀ : ℝ) / 2))) := by ring
      _ ≤ 2 * M_max * ((k : ℝ) * B_G * (N : ℝ) ^ 3 * (N : ℝ) ^ (-(17 : ℝ) / 2)) := by gcongr
      _ ≤ 2 * M_max * (N : ℝ) ^ (-c₁) := by gcongr
  have hmap1 : P.map X_tr = Measure.pi ν :=
    map_truncCoords_eq_pi_of_indepFun_re_im hW hre_im τ
  have hmap2 : P'.map X_tr' = Measure.pi ν' :=
    map_truncCoords_eq_pi_of_indepFun_re_im hW' hre_im' τ
  let g_mat : (Fin N × Fin N → ℝ) → ℝ := fun x ↦
    G (WithLp.toLp 2 fun r : Fin k ↦
      (N : ℝ) * ((isHermitian_matrixOfCoords x).eigenvalues₀ (idx r) - γ r))
  have hg_cont : Continuous g_mat := hG.continuous.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun r ↦ continuous_const.mul (((continuous_apply (idx r)).comp
      ((Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ)).comp
        continuous_matrixOfCoords_subtype)).sub continuous_const)))
  have hpush1 : ∫ ω, g_mat (X_tr ω) ∂P = ∫ x, g_mat x ∂(Measure.pi ν) := by
    rw [← hmap1, integral_map (Measurable.of_eval hX_meas).aemeasurable
      hg_cont.aestronglyMeasurable]
  have hpush2 : ∫ ω', g_mat (X_tr' ω') ∂P' = ∫ x, g_mat x ∂(Measure.pi ν') := by
    rw [← hmap2, integral_map (Measurable.of_eval hX'_meas).aemeasurable
      hg_cont.aestronglyMeasurable]
  let v : Fin N × Fin N → ℝ := fun p ↦ ∫ ω, coordsOfMatrix (H ω) p ^ 2 ∂P
  have hv_nn (p : Fin N × Fin N) : 0 ≤ v p := integral_nonneg fun _ ↦ sq_nonneg _
  have hv_sum (i j : Fin N) (hij : i ≠ j) : v (i, j) + v (j, i) = (N : ℝ)⁻¹ :=
    coord_sq_integral_sum_eq_inv hW hij
  have hpow_comb (a b : ℝ) (hab : a ≤ b) : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 hab
  have hvar_diff_off (p : Fin N × Fin N) (hp : p.1 ≠ p.2) :
      |∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P' - v p| ≤ C₁ * (N : ℝ) ^ (-2 - c₀') := by
    have hre_bound (i j : Fin N) (hlt : i < j) :
        |∫ ω', (H' ω' i j).re ^ 2 ∂P' - ∫ ω, (H ω i j).re ^ 2 ∂P| ≤
          C₁ * (N : ℝ) ^ (-2 - c₀') := by
      have hsc1 : ∫ ω, (Real.sqrt N * (H ω i j).re) ^ 2 ∂P =
          (N : ℝ) * ∫ ω, (H ω i j).re ^ 2 ∂P := by
        have hfun : (fun ω ↦ (Real.sqrt N * (H ω i j).re) ^ 2) =
            fun ω ↦ (N : ℝ) * (H ω i j).re ^ 2 := by
          ext ω; rw [mul_pow, Real.sq_sqrt hN_pos.le]
        rw [hfun, integral_const_mul]
      have hsc2 : ∫ ω', (Real.sqrt N * (H' ω' i j).re) ^ 2 ∂P' =
          (N : ℝ) * ∫ ω', (H' ω' i j).re ^ 2 ∂P' := by
        have hfun : (fun ω' ↦ (Real.sqrt N * (H' ω' i j).re) ^ 2) =
            fun ω' ↦ (N : ℝ) * (H' ω' i j).re ^ 2 := by
          ext ω'; rw [mul_pow, Real.sq_sqrt hN_pos.le]
        rw [hfun, integral_const_mul]
      have h0 := hoff2 i j hlt
      rw [hsc1, hsc2, ← mul_sub, abs_mul, abs_of_pos hN_pos, abs_sub_comm] at h0
      have h1 : |∫ ω', (H' ω' i j).re ^ 2 ∂P' - ∫ ω, (H ω i j).re ^ 2 ∂P| ≤
          (N : ℝ)⁻¹ * (C₁ * (N : ℝ) ^ (-1 - c₀)) := by
        rw [inv_mul_eq_div, le_div_iff₀' hN_pos]; exact h0
      refine h1.trans ?_
      have hr : (N : ℝ)⁻¹ * (C₁ * (N : ℝ) ^ (-1 - c₀)) = C₁ * (N : ℝ) ^ (-2 - c₀) := by
        have hinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (N : ℝ)).symm
        calc (N : ℝ)⁻¹ * (C₁ * (N : ℝ) ^ (-1 - c₀))
            = C₁ * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-1 - c₀)) := by rw [hinv]; ring
          _ = C₁ * (N : ℝ) ^ (-2 - c₀) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
      rw [hr]
      exact mul_le_mul_of_nonneg_left (hpow_comb _ _ (by linarith)) hC₁.le
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hle : p.1 ≤ p.2 := le_of_lt hlt
      simpa only [v, coordsOfMatrix_of_le _ hle] using hre_bound p.1 p.2 hlt
    · have hsum_H := coord_sq_integral_sum_eq_inv hW hp
      have hsum_H' := coord_sq_integral_sum_eq_inv hW' hp
      have hswap : ∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P' - v p =
          -(∫ ω', coordsOfMatrix (H' ω') (p.2, p.1) ^ 2 ∂P' -
            ∫ ω, coordsOfMatrix (H ω) (p.2, p.1) ^ 2 ∂P) := by
        dsimp only [v]
        have h1 : (∫ ω', coordsOfMatrix (H' ω') (p.1, p.2) ^ 2 ∂P') +
            (∫ ω', coordsOfMatrix (H' ω') (p.2, p.1) ^ 2 ∂P') = (N : ℝ)⁻¹ := hsum_H'
        have h2 : (∫ ω, coordsOfMatrix (H ω) (p.1, p.2) ^ 2 ∂P) +
            (∫ ω, coordsOfMatrix (H ω) (p.2, p.1) ^ 2 ∂P) = (N : ℝ)⁻¹ := hsum_H
        have hp_eq : (p.1, p.2) = p := Prod.eta p
        rw [hp_eq] at h1 h2
        linarith
      rw [hswap, abs_neg]
      have hle : p.2 ≤ p.1 := le_of_lt hgt
      simpa only [coordsOfMatrix_of_le (p := (p.2, p.1)) _ hle] using hre_bound p.2 p.1 hgt
  have hsub1 (p : Fin N × Fin N) : HasSubgaussianMGF (id : ℝ → ℝ) K (ν p) :=
    hasSubgaussianMGF_id_map (hX_meas p)
      (hasSubgaussianMGF_truncRecenter (measurable_coordsOfMatrix_apply hmeas_H p) hτ_pos.le)
  have hsub2 (p : Fin N × Fin N) : HasSubgaussianMGF (id : ℝ → ℝ) K (ν' p) :=
    hasSubgaussianMGF_id_map (hX'_meas p)
      (hasSubgaussianMGF_truncRecenter (measurable_coordsOfMatrix_apply hmeas_H' p) hτ_pos.le)
  have hsupp1 (p : Fin N × Fin N) : ∀ᵐ t ∂(ν p), |t| ≤ 2 * τ := by
    dsimp only [ν, truncCoordMeas]
    rw [ae_map_iff (hX_meas p).aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)]
    exact .of_forall fun ω ↦ abs_truncRecenter_le hτ_pos.le ω
  have hsupp2 (p : Fin N × Fin N) : ∀ᵐ t ∂(ν' p), |t| ≤ 2 * τ := by
    dsimp only [ν', truncCoordMeas]
    rw [ae_map_iff (hX'_meas p).aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)]
    exact .of_forall fun ω' ↦ abs_truncRecenter_le hτ_pos.le ω'
  have hmean1 (p : Fin N × Fin N) : ∫ t, t ∂(ν p) = 0 :=
    (integral_map (hX_meas p).aemeasurable continuous_id.aestronglyMeasurable).trans
      (integral_truncRecenter_eq_zero (measurable_coordsOfMatrix_apply hmeas_H p) hτ_pos.le)
  have hmean2 (p : Fin N × Fin N) : ∫ t, t ∂(ν' p) = 0 :=
    (integral_map (hX'_meas p).aemeasurable continuous_id.aestronglyMeasurable).trans
      (integral_truncRecenter_eq_zero (measurable_coordsOfMatrix_apply hmeas_H' p) hτ_pos.le)
  have hint_pow1 (p : Fin N × Fin N) : Integrable (fun t : ℝ ↦ t ^ 2) (ν p) :=
    Integrable.of_bound (continuous_pow 2).aestronglyMeasurable ((2 * τ) ^ 2)
      ((hsupp1 p).mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2)
  have hint_pow2 (p : Fin N × Fin N) : Integrable (fun t : ℝ ↦ t ^ 2) (ν' p) :=
    Integrable.of_bound (continuous_pow 2).aestronglyMeasurable ((2 * τ) ^ 2)
      ((hsupp2 p).mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2)
  have hmom_map1 (p : Fin N × Fin N) (d : ℕ) :
      ∫ t, t ^ d ∂(ν p) = ∫ ω, X_tr ω p ^ d ∂P :=
    integral_map (hX_meas p).aemeasurable (continuous_pow d).aestronglyMeasurable
  have hmom_map2 (p : Fin N × Fin N) (d : ℕ) :
      ∫ t, t ^ d ∂(ν' p) = ∫ ω', X_tr' ω' p ^ d ∂P' :=
    integral_map (hX'_meas p).aemeasurable (continuous_pow d).aestronglyMeasurable
  have habs_map1 (p : Fin N × Fin N) (d : ℕ) :
      ∫ t, |t| ^ d ∂(ν p) = ∫ ω, |X_tr ω p| ^ d ∂P :=
    integral_map (hX_meas p).aemeasurable (continuous_abs.pow d).aestronglyMeasurable
  have habs_map2 (p : Fin N × Fin N) (d : ℕ) :
      ∫ t, |t| ^ d ∂(ν' p) = ∫ ω', |X_tr' ω' p| ^ d ∂P' :=
    integral_map (hX'_meas p).aemeasurable (continuous_abs.pow d).aestronglyMeasurable
  have htr1 (p : Fin N × Fin N) :
      |∫ ω, X_tr ω p ^ 2 ∂P - ∫ ω, coordsOfMatrix (H ω) p ^ 2 ∂P| ≤
        2 * M_max ^ 2 * (N : ℝ) ^ (-9 : ℝ) ∧
      |∫ ω, X_tr ω p ^ 3 ∂P - ∫ ω, coordsOfMatrix (H ω) p ^ 3 ∂P| ≤
        6 * M_max ^ 3 * (N : ℝ) ^ (-(19 : ℝ) / 2) ∧
      |∫ ω, X_tr ω p ^ 4 ∂P - ∫ ω, coordsOfMatrix (H ω) p ^ 4 ∂P| ≤
        14 * M_max ^ 4 * (N : ℝ) ^ (-10 : ℝ) ∧
      ∫ ω, |X_tr ω p| ^ 3 ∂P ≤ 16 * M_max ^ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2) ∧
      ∫ ω, |X_tr ω p| ^ 5 ∂P ≤ 64 * M_max ^ 5 * (N : ℝ) ^ (-(5 : ℝ) / 2) :=
    trunc_marginal_bounds hN hp₀ hM1 hp₀_eps hW hLp_H p
  have htr2 (p : Fin N × Fin N) :
      |∫ ω', X_tr' ω' p ^ 2 ∂P' - ∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P'| ≤
        2 * M_max ^ 2 * (N : ℝ) ^ (-9 : ℝ) ∧
      |∫ ω', X_tr' ω' p ^ 3 ∂P' - ∫ ω', coordsOfMatrix (H' ω') p ^ 3 ∂P'| ≤
        6 * M_max ^ 3 * (N : ℝ) ^ (-(19 : ℝ) / 2) ∧
      |∫ ω', X_tr' ω' p ^ 4 ∂P' - ∫ ω', coordsOfMatrix (H' ω') p ^ 4 ∂P'| ≤
        14 * M_max ^ 4 * (N : ℝ) ^ (-10 : ℝ) ∧
      ∫ ω', |X_tr' ω' p| ^ 3 ∂P' ≤ 16 * M_max ^ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2) ∧
      ∫ ω', |X_tr' ω' p| ^ 5 ∂P' ≤ 64 * M_max ^ 5 * (N : ℝ) ^ (-(5 : ℝ) / 2) :=
    trunc_marginal_bounds hN hp₀ hM1 hp₀_eps hW' hLp_H' p
  let δ_v : ℝ := 2 * M_max ^ 2 * (N : ℝ) ^ (-9 : ℝ) + C₁ * (N : ℝ) ^ (-2 - c₀')
  have hδv_nn : 0 ≤ δ_v := by positivity
  have hδv_le : δ_v ≤ (4 * (N : ℝ) ^ 2)⁻¹ := by
    have hpart1 : 2 * M_max ^ 2 * (N : ℝ) ^ (-9 : ℝ) ≤ (8 * (N : ℝ) ^ 2)⁻¹ := by
      have h7' : 16 * M_max ^ 2 ≤ (N : ℝ) ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast (N : ℝ) 7]; simpa using hvar7
      have h9 : (N : ℝ) ^ (-9 : ℝ) = ((N : ℝ) ^ 9)⁻¹ := by
        rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
          Real.rpow_natCast]
      rw [h9, mul_inv_le_iff₀ (pow_pos hN_pos 9)]
      have hmul : (8 * (N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 9 = (N : ℝ) ^ (7 : ℕ) / 8 := by field_simp
      rw [hmul, le_div_iff₀ (by norm_num : (0 : ℝ) < 8),
        show 2 * M_max ^ 2 * 8 = 16 * M_max ^ 2 by ring]
      exact h7'
    have hpart2 : C₁ * (N : ℝ) ^ (-2 - c₀') ≤ (8 * (N : ℝ) ^ 2)⁻¹ := by
      have hpow2 : (N : ℝ) ^ (-2 - c₀') = ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ c₀')⁻¹ := by
        rw [show -2 - c₀' = -((2 : ℕ) : ℝ) + -c₀' by norm_num; ring,
          Real.rpow_add hN_pos, Real.rpow_neg hN_pos.le, Real.rpow_natCast,
          Real.rpow_neg hN_pos.le]
      rw [hpow2, mul_inv]
      have hc0_inv : C₁ * ((N : ℝ) ^ c₀')⁻¹ ≤ (8 : ℝ)⁻¹ := by
        rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN_pos _), inv_mul_eq_div,
          le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
        linarith
      calc C₁ * (((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ c₀')⁻¹)
          = (C₁ * ((N : ℝ) ^ c₀')⁻¹) * ((N : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ (8 : ℝ)⁻¹ * ((N : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hc0_inv (by positivity)
    have hsum_inv : (8 * (N : ℝ) ^ 2)⁻¹ + (8 * (N : ℝ) ^ 2)⁻¹ = (4 * (N : ℝ) ^ 2)⁻¹ := by
      field_simp; ring
    dsimp only [δ_v]; linarith
  have hvar1 (p : Fin N × Fin N) : p.1 ≠ p.2 →
      |∫ t, t ^ 2 ∂(ν p) - v p| ≤ δ_v := fun _ ↦ by
    rw [hmom_map1 p 2]
    exact (htr1 p).1.trans (le_add_of_nonneg_right (by positivity))
  have hvar2 (p : Fin N × Fin N) (hp : p.1 ≠ p.2) :
      |∫ t, t ^ 2 ∂(ν' p) - v p| ≤ δ_v := by
    rw [hmom_map2 p 2]
    have htri := abs_sub_le (∫ ω', X_tr' ω' p ^ 2 ∂P')
      (∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P') (v p)
    exact htri.trans (add_le_add (htr2 p).1 (hvar_diff_off p hp))
  have hrate := coord_moment_diff_of_rate hN hoff hdiag
  have hbase1 := row_variance_defect_base_of_targetVar hN v hv_sum hδv_nn hδv_le hvar1 hint_pow1
  have hbase2 := row_variance_defect_base_of_targetVar hN v hv_sum hδv_nn hδv_le hvar2 hint_pow2
  have hW_pi1 := isSubgaussianWignerMatrix_matrixOfCoords_pi ν hsub1 hbase1.1
  have hW_pi2 := isSubgaussianWignerMatrix_matrixOfCoords_pi ν' hsub2 hbase2.1
  have hBQ_pos : (0 : ℝ) < (N : ℝ) ^ (3 * δ) := Real.rpow_pos_of_pos hN_pos _
  have hcut1 := cutoff_removal_le hBQ_pos hBG_nn idx γ hG.continuous hG0 (μ := ν)
    (fun α ↦ hQ_prob hK_le hW_pi1 hbase1.2 α)
  have hcut2 := cutoff_removal_le hBQ_pos hBG_nn idx γ hG.continuous hG0 (μ := ν')
    (fun α ↦ hQ_prob hK_le hW_pi2 hbase2.2 α)
  have hcut_rhs : (k : ℝ) * B_G * (C_Q * (N : ℝ) ^ (-δ / 2)) ≤ C_Q * (N : ℝ) ^ (-c₁) := by
    have hexp : (k : ℝ) * B_G * (N : ℝ) ^ (-δ / 2) ≤ (N : ℝ) ^ (-c₁) := by
      calc (k : ℝ) * B_G * (N : ℝ) ^ (-δ / 2)
          ≤ (N : ℝ) ^ c₁ * B_G * (N : ℝ) ^ (-δ / 2) := by gcongr
        _ = (N : ℝ) ^ (2 * c₁ - δ / 2) := by
            dsimp only [B_G]
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc (k : ℝ) * B_G * (C_Q * (N : ℝ) ^ (-δ / 2))
        = C_Q * ((k : ℝ) * B_G * (N : ℝ) ^ (-δ / 2)) := by ring
      _ ≤ C_Q * (N : ℝ) ^ (-c₁) := by gcongr
  let C_diag : ℝ := 2 + C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2 +
    896 ^ 3 * (32 * M_max ^ 3) / 6)
  let C_off : ℝ := 2 + C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2 +
    896 ^ 3 * (C₁ + 12 * M_max ^ 3) / 6 +
    896 ^ 4 * (C₁ + 28 * M_max ^ 4) / 24 +
    896 ^ 5 * (128 * M_max ^ 5) / 120)
  have hdiag_step (p : Fin N × Fin N) (hp : p.1 = p.2) :
      let A_N : ℝ := 896 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε)
      2 * B_G * (N : ℝ) ^ (-4 : ℝ) +
        (∑ d ∈ Finset.Icc 2 2,
          (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) *
            |∫ t, t ^ d ∂(ν p) - ∫ t, t ^ d ∂(ν' p)|) +
        (C_der * B_G * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
          ((∫ t, |t| ^ 3 ∂(ν p)) + (∫ t, |t| ^ 3 ∂(ν' p))) ≤
        C_diag * (N : ℝ) ^ (-1 - c₁) := by
    refine diag_step_error_le_uniform hN hδ_eq hε_eq hc₁_eq hδ_pos hδ_le hC₁ hM1 hCabs hkN ?_ ?_
    · rw [hmom_map1 p 2, hmom_map2 p 2]
      have htri : |∫ ω, X_tr ω p ^ 2 ∂P - ∫ ω', X_tr' ω' p ^ 2 ∂P'| ≤
          |∫ ω, X_tr ω p ^ 2 ∂P - ∫ ω, coordsOfMatrix (H ω) p ^ 2 ∂P| +
            |∫ ω, coordsOfMatrix (H ω) p ^ 2 ∂P - ∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P'| +
            |∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P' - ∫ ω', X_tr' ω' p ^ 2 ∂P'| := by
        linarith [abs_sub_le (∫ ω, X_tr ω p ^ 2 ∂P) (∫ ω, coordsOfMatrix (H ω) p ^ 2 ∂P)
            (∫ ω', X_tr' ω' p ^ 2 ∂P'),
          abs_sub_le (∫ ω, coordsOfMatrix (H ω) p ^ 2 ∂P)
            (∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P') (∫ ω', X_tr' ω' p ^ 2 ∂P')]
      have hrate_d : |∫ ω, coordsOfMatrix (H ω) p ^ 2 ∂P -
          ∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P'| ≤ C₁ * (N : ℝ) ^ (-1 - c₀') :=
        (hrate.2 p hp).trans (mul_le_mul_of_nonneg_left (hpow_comb _ _ (by linarith)) hC₁.le)
      have h9 : 2 * M_max ^ 2 * (N : ℝ) ^ (-9 : ℝ) ≤ 2 * M_max ^ 2 * (N : ℝ) ^ (-1 - c₀') :=
        mul_le_mul_of_nonneg_left (hpow_comb _ _ (by linarith)) (by positivity)
      have htr1' : |∫ ω, X_tr ω p ^ 2 ∂P - ∫ ω, coordsOfMatrix (H ω) p ^ 2 ∂P| ≤
          2 * M_max ^ 2 * (N : ℝ) ^ (-1 - c₀') := (htr1 p).1.trans h9
      have htr2' : |∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P' - ∫ ω', X_tr' ω' p ^ 2 ∂P'| ≤
          2 * M_max ^ 2 * (N : ℝ) ^ (-1 - c₀') := by
        rw [abs_sub_comm]; exact (htr2 p).1.trans h9
      linarith
    · rw [habs_map1 p 3, habs_map2 p 3]
      linarith [(htr1 p).2.2.2.1, (htr2 p).2.2.2.1]
  have hoff_step (p : Fin N × Fin N) (hp : p.1 ≠ p.2) :
      let A_N : ℝ := 896 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε)
      2 * B_G * (N : ℝ) ^ (-4 : ℝ) +
        (∑ d ∈ Finset.Icc 2 4,
          (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) *
            |∫ t, t ^ d ∂(ν p) - ∫ t, t ^ d ∂(ν' p)|) +
        (C_der * B_G * A_N ^ 5 / ((5 : ℕ).factorial : ℝ)) *
          ((∫ t, |t| ^ 5 ∂(ν p)) + (∫ t, |t| ^ 5 ∂(ν' p))) ≤
        C_off * (N : ℝ) ^ (-2 - c₁) := by
    refine off_step_error_le_uniform hN hδ_eq hε_eq hc₁_eq hδ_pos hδ_le hC₁ hM1 hCabs hkN
      ?_ ?_ ?_ ?_
    · rw [hmom_map1 p 2, hmom_map2 p 2]
      have htri : |∫ ω, X_tr ω p ^ 2 ∂P - ∫ ω', X_tr' ω' p ^ 2 ∂P'| ≤
          |∫ ω, X_tr ω p ^ 2 ∂P - v p| +
            |v p - ∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P'| +
            |∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P' - ∫ ω', X_tr' ω' p ^ 2 ∂P'| := by
        linarith [abs_sub_le (∫ ω, X_tr ω p ^ 2 ∂P) (v p) (∫ ω', X_tr' ω' p ^ 2 ∂P'),
          abs_sub_le (v p) (∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P')
            (∫ ω', X_tr' ω' p ^ 2 ∂P')]
      have h9 : 2 * M_max ^ 2 * (N : ℝ) ^ (-9 : ℝ) ≤ 2 * M_max ^ 2 * (N : ℝ) ^ (-2 - c₀') :=
        mul_le_mul_of_nonneg_left (hpow_comb _ _ (by linarith)) (by positivity)
      have htr1' : |∫ ω, X_tr ω p ^ 2 ∂P - v p| ≤
          2 * M_max ^ 2 * (N : ℝ) ^ (-2 - c₀') := (htr1 p).1.trans h9
      have htr2' : |∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P' - ∫ ω', X_tr' ω' p ^ 2 ∂P'| ≤
          2 * M_max ^ 2 * (N : ℝ) ^ (-2 - c₀') := by
        rw [abs_sub_comm]; exact (htr2 p).1.trans h9
      have hv_diff : |v p - ∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P'| ≤
          C₁ * (N : ℝ) ^ (-2 - c₀') := by
        rw [abs_sub_comm]; exact hvar_diff_off p hp
      linarith
    · rw [hmom_map1 p 3, hmom_map2 p 3]
      have htri : |∫ ω, X_tr ω p ^ 3 ∂P - ∫ ω', X_tr' ω' p ^ 3 ∂P'| ≤
          |∫ ω, X_tr ω p ^ 3 ∂P - ∫ ω, coordsOfMatrix (H ω) p ^ 3 ∂P| +
            |∫ ω, coordsOfMatrix (H ω) p ^ 3 ∂P - ∫ ω', coordsOfMatrix (H' ω') p ^ 3 ∂P'| +
            |∫ ω', coordsOfMatrix (H' ω') p ^ 3 ∂P' - ∫ ω', X_tr' ω' p ^ 3 ∂P'| := by
        linarith [abs_sub_le (∫ ω, X_tr ω p ^ 3 ∂P) (∫ ω, coordsOfMatrix (H ω) p ^ 3 ∂P)
            (∫ ω', X_tr' ω' p ^ 3 ∂P'),
          abs_sub_le (∫ ω, coordsOfMatrix (H ω) p ^ 3 ∂P)
            (∫ ω', coordsOfMatrix (H' ω') p ^ 3 ∂P') (∫ ω', X_tr' ω' p ^ 3 ∂P')]
      have hrate3 : |∫ ω, coordsOfMatrix (H ω) p ^ 3 ∂P -
          ∫ ω', coordsOfMatrix (H' ω') p ^ 3 ∂P'| ≤ C₁ * (N : ℝ) ^ (-2 - c₀') :=
        (hrate.1 p hp 3 (by omega)).trans
          (mul_le_mul_of_nonneg_left (hpow_comb _ _ (by norm_num; linarith)) hC₁.le)
      have h19 : 6 * M_max ^ 3 * (N : ℝ) ^ (-(19 : ℝ) / 2) ≤
          6 * M_max ^ 3 * (N : ℝ) ^ (-2 - c₀') :=
        mul_le_mul_of_nonneg_left (hpow_comb _ _ (by linarith)) (by positivity)
      have htr1' : |∫ ω, X_tr ω p ^ 3 ∂P - ∫ ω, coordsOfMatrix (H ω) p ^ 3 ∂P| ≤
          6 * M_max ^ 3 * (N : ℝ) ^ (-2 - c₀') := (htr1 p).2.1.trans h19
      have htr2' : |∫ ω', coordsOfMatrix (H' ω') p ^ 3 ∂P' - ∫ ω', X_tr' ω' p ^ 3 ∂P'| ≤
          6 * M_max ^ 3 * (N : ℝ) ^ (-2 - c₀') := by
        rw [abs_sub_comm]; exact (htr2 p).2.1.trans h19
      linarith
    · rw [hmom_map1 p 4, hmom_map2 p 4]
      have htri : |∫ ω, X_tr ω p ^ 4 ∂P - ∫ ω', X_tr' ω' p ^ 4 ∂P'| ≤
          |∫ ω, X_tr ω p ^ 4 ∂P - ∫ ω, coordsOfMatrix (H ω) p ^ 4 ∂P| +
            |∫ ω, coordsOfMatrix (H ω) p ^ 4 ∂P - ∫ ω', coordsOfMatrix (H' ω') p ^ 4 ∂P'| +
            |∫ ω', coordsOfMatrix (H' ω') p ^ 4 ∂P' - ∫ ω', X_tr' ω' p ^ 4 ∂P'| := by
        linarith [abs_sub_le (∫ ω, X_tr ω p ^ 4 ∂P) (∫ ω, coordsOfMatrix (H ω) p ^ 4 ∂P)
            (∫ ω', X_tr' ω' p ^ 4 ∂P'),
          abs_sub_le (∫ ω, coordsOfMatrix (H ω) p ^ 4 ∂P)
            (∫ ω', coordsOfMatrix (H' ω') p ^ 4 ∂P') (∫ ω', X_tr' ω' p ^ 4 ∂P')]
      have hrate4 : |∫ ω, coordsOfMatrix (H ω) p ^ 4 ∂P -
          ∫ ω', coordsOfMatrix (H' ω') p ^ 4 ∂P'| ≤ C₁ * (N : ℝ) ^ (-(5 : ℝ) / 2 - c₀') :=
        (hrate.1 p hp 4 le_rfl).trans
          (mul_le_mul_of_nonneg_left (hpow_comb _ _ (by norm_num; linarith)) hC₁.le)
      have h10 : 14 * M_max ^ 4 * (N : ℝ) ^ (-10 : ℝ) ≤
          14 * M_max ^ 4 * (N : ℝ) ^ (-(5 : ℝ) / 2 - c₀') :=
        mul_le_mul_of_nonneg_left (hpow_comb _ _ (by linarith)) (by positivity)
      have htr1' : |∫ ω, X_tr ω p ^ 4 ∂P - ∫ ω, coordsOfMatrix (H ω) p ^ 4 ∂P| ≤
          14 * M_max ^ 4 * (N : ℝ) ^ (-(5 : ℝ) / 2 - c₀') := (htr1 p).2.2.1.trans h10
      have htr2' : |∫ ω', coordsOfMatrix (H' ω') p ^ 4 ∂P' - ∫ ω', X_tr' ω' p ^ 4 ∂P'| ≤
          14 * M_max ^ 4 * (N : ℝ) ^ (-(5 : ℝ) / 2 - c₀') := by
        rw [abs_sub_comm]; exact (htr2 p).2.2.1.trans h10
      linarith
    · rw [habs_map1 p 5, habs_map2 p 5]
      linarith [(htr1 p).2.2.2.2, (htr2 p).2.2.2.2]
  let GoodMat : Matrix (Fin N) (Fin N) ℂ → Prop := fun H₀ ↦
    HasLocalResolventBound H₀ ε (12 * (N : ℝ) ^ (2 * ε) + 4) ((N : ℝ) ^ (-4 * ε)) ∧
      ‖H₀‖ ≤ 12 * (N : ℝ) ^ (2 * ε)
  have htele := lindeberg_telescope_le_of_targetVar hN v hv_nn hv_sum (τ := τ)
    (B_Q := (N : ℝ) ^ (3 * δ)) (B_G := B_G) (C_der := C_der)
    (A_N := 896 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε)) (p_bad := (N : ℝ) ^ (-4 : ℝ))
    (err_diag := C_diag * (N : ℝ) ^ (-1 - c₁)) (err_off := C_off * (N : ℝ) ^ (-2 - c₁))
    (δ_v := δ_v) (K := K) hτ_pos hBQ_pos hBG_nn hCder_pos.le (by positivity) (by positivity)
    hδv_nn hδv_le idx γ hG.continuous hG0 GoodMat
    (fun p {H₀} _hH₀ hGood ↦ hderiv_p p hGood.1 hGood.2)
    (fun hW_μ ↦ hloc_prob hK_le hW_μ) hsub1 hsub2 hsupp1 hsupp2 hmean1 hmean2 hvar1 hvar2
    hint_pow1 hint_pow2 hdiag_step hoff_step
  have htele_simp : (N : ℝ) * (C_diag * (N : ℝ) ^ (-1 - c₁)) +
      (N : ℝ) ^ 2 * (C_off * (N : ℝ) ^ (-2 - c₁)) = (C_diag + C_off) * (N : ℝ) ^ (-c₁) := by
    have h1 : (N : ℝ) * (N : ℝ) ^ (-1 - c₁) = (N : ℝ) ^ (-c₁) := by
      calc (N : ℝ) * (N : ℝ) ^ (-1 - c₁)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 - c₁) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + (-1 - c₁)) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ (-c₁) := by congr 1; ring
    have h2 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-2 - c₁) = (N : ℝ) ^ (-c₁) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
    calc (N : ℝ) * (C_diag * (N : ℝ) ^ (-1 - c₁)) +
            (N : ℝ) ^ 2 * (C_off * (N : ℝ) ^ (-2 - c₁))
        = C_diag * ((N : ℝ) * (N : ℝ) ^ (-1 - c₁)) +
            C_off * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-2 - c₁)) := by ring
      _ = (C_diag + C_off) * (N : ℝ) ^ (-c₁) := by rw [h1, h2]; ring
  let I_H := ∫ ω, G (WithLp.toLp 2 fun r ↦
    (N : ℝ) * ((hW.isHermitian ω).eigenvalues₀ (idx r) - γ r)) ∂P
  let I_H' := ∫ ω', G (WithLp.toLp 2 fun r ↦
    (N : ℝ) * ((hW'.isHermitian ω').eigenvalues₀ (idx r) - γ r)) ∂P'
  let I_tr := ∫ x, g_mat x ∂(Measure.pi ν)
  let I_tr' := ∫ x, g_mat x ∂(Measure.pi ν')
  let I_cut := ∫ x, cutoffObs idx γ G ((N : ℝ) ^ (3 * δ)) x ∂(Measure.pi ν)
  let I_cut' := ∫ x, cutoffObs idx γ G ((N : ℝ) ^ (3 * δ)) x ∂(Measure.pi ν')
  have htri : |I_H - I_H'| ≤ |I_H - I_tr| + |I_tr - I_cut| + |I_cut - I_cut'| +
      |I_cut' - I_tr'| + |I_tr' - I_H'| := by
    have h1 := abs_sub_le I_H I_tr I_H'
    have h2 := abs_sub_le I_tr I_cut I_H'
    have h3 := abs_sub_le I_cut I_cut' I_H'
    have h4 := abs_sub_le I_cut' I_tr' I_H'
    linarith
  have he1 : |I_H - I_tr| ≤ 2 * M_max * (N : ℝ) ^ (-c₁) := by
    have h := hcoup1.trans hcoup_rhs
    simpa only [I_H, I_tr, ← hpush1, g_mat] using h
  have he5 : |I_tr' - I_H'| ≤ 2 * M_max * (N : ℝ) ^ (-c₁) := by
    rw [abs_sub_comm]
    have h := hcoup2.trans hcoup_rhs
    simpa only [I_H', I_tr', ← hpush2, g_mat] using h
  have he2 : |I_tr - I_cut| ≤ C_Q * (N : ℝ) ^ (-c₁) := hcut1.trans hcut_rhs
  have he4 : |I_cut' - I_tr'| ≤ C_Q * (N : ℝ) ^ (-c₁) := by
    rw [abs_sub_comm]; exact hcut2.trans hcut_rhs
  have he3 : |I_cut - I_cut'| ≤ (C_diag + C_off) * (N : ℝ) ^ (-c₁) := htele.trans_eq htele_simp
  dsimp only [C_diag, C_off] at he3
  linarith

private lemma fourMoment_deriv_bound_cutoff_observable_poly :
    ∃ C_abs > (0 : ℝ),
      ∀ {k m : ℕ}, 1 ≤ k → 4 ≤ m → ∀ {δ ε M Λ τ B_G : ℝ},
        δ ≤ 1 / 4 → 0 < ε → ε ≤ δ / 120 →
        ∀ {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hL : HasLocalResolventBound H₀ ε M Λ),
          Λ ≤ 1 / 2 → ‖H₀‖ ≤ 12 * (m : ℝ) ^ (2 * ε) → ‖H₀‖ ≤ M - 3 →
          ((Nat.log 2 (24 * m) + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ (15 * ε) →
          ∀ (hV_elem : (∃ p q : Fin m, V = Matrix.symmElementary p q) ∨
            (∃ p q : Fin m, V = Matrix.skewHermitianElementary p q)),
            0 < τ → 4 * τ ≤ 1 / 64 →
            4 * τ ≤ (448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹ / 40 →
            ∀ (idx : Fin k → Fin (Fintype.card (Fin m))) (γ : Fin k → ℝ)
              (G : EuclideanSpace ℝ (Fin k) → ℝ), ContDiff ℝ 5 G → 0 ≤ B_G →
              (∀ α : MultiIndex k, α.degree ≤ 5 → ∀ x, |euclidPartialDeriv α G x| ≤ B_G) →
              let hV_herm : V.IsHermitian := by
                rcases hV_elem with ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩
                · exact Matrix.isHermitian_symmElementary p q
                · exact Matrix.isHermitian_skewHermitianElementary p q
              let f : ℝ → ℝ := fun t ↦
                G (WithLp.toLp 2 fun r : Fin k ↦
                    (m : ℝ) * ((isHermitian_add_ofReal_smul hL.isHermitian hV_herm t).eigenvalues₀
                      (idx r) - γ r)) *
                  ∏ r : Fin k, eigenvalueQCutoff (H₀ + (t : ℂ) • V)
                    (isHermitian_add_ofReal_smul hL.isHermitian hV_herm t) (idx r)
                    ((m : ℝ) ^ (3 * δ))
              ∀ t ∈ Set.Icc (-2 * τ) (2 * τ),
                ContDiffAt ℝ (5 : WithTop ℕ∞) f t ∧
                  ∀ d : ℕ, d ≤ 5 →
                    |iteratedDeriv d f t| ≤
                      C_abs * (k : ℝ) ^ 10 * B_G * (896 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε)) ^ d := by
  obtain ⟨C_abs, hCabs_pos, hpoly⟩ :=
    PaperLib.Probability.RandomMatrix.exists_deriv_bound_cutoff_observable_poly 5
      (C_lam := 120) (C_Q := 3360) (by norm_num) (by norm_num)
  refine ⟨C_abs, hCabs_pos, ?_⟩
  intro k m hk hm δ ε M Λ τ B_G hδ_le hε hε_le H₀ V hL hΛ hnorm hM hlog
    hV_elem hτ_pos hτ_small hτ_T₀ idx γ G hG hBG hG_bnd hV_herm f t ht
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hδ_pos : 0 < δ := by linarith
  set r : ℝ := (1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)
  set T₀ : ℝ := (448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹
  set T₁ : ℝ := (3 / 4 : ℝ) * T₀
  set K_R : ℝ := 112 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε)
  set K_R2 : ℝ := 128 * (m : ℝ) ^ (1 + 3 * δ + 30 * ε)
  set A : ℝ := 896 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε)
  set B_off : ℝ := (m : ℝ) ^ (3 * δ)
  have hr_pos : 0 < r := by positivity
  have hT₀_pos : 0 < T₀ := by positivity
  have hT₁_pos : 0 < T₁ := by positivity
  have hT₁_lt : T₁ < T₀ := by dsimp only [T₁]; linarith
  have hKR : 0 < K_R := by positivity
  have hKR2 : 0 ≤ K_R2 := by positivity
  have h4K : T₀ ≤ (4 * K_R)⁻¹ := by dsimp only [T₀, K_R]; ring_nf; exact le_rfl
  have hB_pos : 0 < B_off := by positivity
  have hA_nn : 0 ≤ A := by positivity
  have hV_l1 : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2 := by
    rcases hV_elem with ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩
    · exact sum_norm_symmElementary_le p q
    · exact sum_norm_skewHermitianElementary_le p q
  have hV_op : ‖V‖ ≤ 1 := by
    rcases hV_elem with ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩
    · exact Matrix.l2_opNorm_symmElementary_le_one p q
    · exact Matrix.l2_opNorm_skewHermitianElementary_le_one p q
  have hnorm24 : ‖H₀‖ ≤ 24 * (m : ℝ) ^ (2 * ε) := by
    linarith [show (0 : ℝ) ≤ (m : ℝ) ^ (2 * ε) by positivity]
  have hM2 : ‖H₀‖ ≤ M - 2 := by linarith
  have hΛ1 : Λ ≤ 1 := by linarith
  let Active : Fin (Fintype.card (Fin m)) → Prop := fun α ↦
    (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      hL.isHermitian.eigenvalues₀ β ≠ hL.isHermitian.eigenvalues₀ α) ∧
    eigenvalueQ H₀ hL.isHermitian α ≤ 4 * B_off
  have hact_branch : ∀ α : Fin (Fintype.card (Fin m)), Active α →
      ∀ s ∈ Set.Ioo (-(4 * τ)) (4 * τ),
        (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
          (isHermitian_add_ofReal_smul hL.isHermitian hV_herm s).eigenvalues₀ β ≠
            (isHermitian_add_ofReal_smul hL.isHermitian hV_herm s).eigenvalues₀ α) ∧
        ContDiffAt ℝ ((5 : ℕ) : WithTop ℕ∞)
          (fun u : ℝ ↦
            (m : ℝ) * (isHermitian_add_ofReal_smul hL.isHermitian hV_herm u).eigenvalues₀ α) s ∧
        (∀ d : ℕ, 1 ≤ d → d ≤ 5 →
          |iteratedDeriv d
            (fun u : ℝ ↦
              (m : ℝ) * (isHermitian_add_ofReal_smul hL.isHermitian hV_herm u).eigenvalues₀ α)
            s| ≤ 120 * A ^ d) ∧
        ContDiffAt ℝ ((5 : ℕ) : WithTop ℕ∞)
          (fun u : ℝ ↦ eigenvalueQ (H₀ + (u : ℂ) • V)
            (isHermitian_add_ofReal_smul hL.isHermitian hV_herm u) α / B_off) s ∧
        (∀ d : ℕ, d ≤ 5 →
          |iteratedDeriv d
            (fun u : ℝ ↦ eigenvalueQ (H₀ + (u : ℂ) • V)
              (isHermitian_add_ofReal_smul hL.isHermitian hV_herm u) α / B_off) s| ≤
            3360 * A ^ d) := by
    intro α ⟨hsimple, hQ⟩ s hs
    set c : ℂ := (hL.isHermitian.eigenvalues₀ α : ℂ)
    have hlam := holomorphicEigenvalue_diffContOnCl_and_bound hm hδ_le hε hε_le hL hΛ1 hnorm24 hM2
      hV_herm hV_l1 hlog hsimple hQ
    have hU_prod : ∀ p ∈ Metric.closedBall (0 : ℂ) T₀ ×ˢ Metric.sphere c r,
        IsUnit (H₀ + p.1 • V - p.2 • 1) :=
      fun p hp ↦ contour_resolvent_isUnit_on_prod hm hδ_le hε hε_le hL hΛ1 hnorm24 hM2 hV_l1
        hlog hsimple hQ hp.1 hp.2
    have hR₀_bnd : ∀ z ∈ Metric.sphere c r, ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R :=
      fun z hz a b ↦ contour_norm_inv_apply_le hm hδ_le hε hε_le hL hΛ1 hnorm24 hM2
        hsimple hQ hlog hz a b
    have hR₀_sq_bnd : ∀ z ∈ Metric.sphere c r, ∀ a b : Fin m,
        ‖((H₀ - z • 1)⁻¹ * (H₀ - z • 1)⁻¹) a b‖ ≤ K_R2 :=
      fun z hz a b ↦ contour_norm_inv_sq_apply_le hm hδ_le hε hε_le hL hΛ1 hM2 hsimple hQ hz a b
    have hgap : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
        2 * r ≤ |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| :=
      fun β hβα ↦ contour_gap_ge hm1 hL.isHermitian hsimple hQ hβα
    have hlam_half : ∀ z ∈ Metric.closedBall (0 : ℂ) T₀,
        ‖holomorphicEigenvalue H₀ V c r z - c‖ ≤ (1 / 2 : ℝ) * r := fun z hz ↦ by
      have hz_div : ‖z‖ / T₀ ≤ 1 := (div_le_one hT₀_pos).mpr (mem_closedBall_zero_iff.mp hz)
      have h1 := hlam.2.1 z hz
      have h2 : (1 / 14 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2) ≤ (1 / 2 : ℝ) * r := by
        rw [show (1 / 2 : ℝ) * r = (1 / 8 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2) by
          dsimp only [r]; ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      calc ‖holomorphicEigenvalue H₀ V c r z - c‖
          ≤ (‖z‖ / T₀) * ((1 / 14 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)) := h1
        _ ≤ 1 * ((1 / 14 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)) :=
            mul_le_mul_of_nonneg_right hz_div (by positivity)
        _ = (1 / 14 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2) := one_mul _
        _ ≤ (1 / 2 : ℝ) * r := h2
    have hlam_m_inv : ∀ z ∈ Metric.closedBall (0 : ℂ) T₀,
        ‖holomorphicEigenvalue H₀ V c r z - c‖ ≤ (m : ℝ)⁻¹ := fun z hz ↦ by
      have h1 := hlam_half z hz
      have h2 : (1 / 2 : ℝ) * r ≤ (m : ℝ) ^ (-1 - 3 * δ / 2) := by
        dsimp only [r]
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ (-1 - 3 * δ / 2) by positivity]
      have hrp : (m : ℝ) ^ (-1 - 3 * δ / 2) ≤ (m : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one (m : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
      exact h1.trans (h2.trans hrp)
    have hQ_dc : DiffContOnCl ℂ (holomorphicEigenvalueQ H₀ V c r) (Metric.ball (0 : ℂ) T₁) :=
      PaperLib.Probability.RandomMatrix.holomorphicEigenvalueQ_diffContOnCl hr_pos hT₁_pos hT₁_lt
        hKR h4K (by norm_num) (by norm_num) hV_l1 hlam.1 hlam_half hU_prod hR₀_bnd
    have hQ_bnd : ∀ z ∈ Metric.closedBall (0 : ℂ) T₁,
        ‖holomorphicEigenvalueQ H₀ V c r z‖ ≤ 28 * B_off := fun z hz ↦ by
      have hz_T₀ : z ∈ Metric.closedBall (0 : ℂ) T₀ := by
        rw [mem_closedBall_zero_iff] at hz ⊢; dsimp only [T₁] at hz; linarith
      have hnb := PaperLib.Probability.RandomMatrix.norm_holomorphicEigenvalueQ_le hm1
        hL.isHermitian hr_pos hKR hKR2 h4K (by norm_num) (by norm_num) hV_l1 hU_prod hR₀_bnd
        hR₀_sq_bnd hgap hz_T₀ (hlam_half z hz_T₀)
      have hterm1 : 4 * ‖z‖ * K_R2 / ((1 - (1 / 2 : ℝ)) ^ 2 * r * (m : ℝ) ^ 2) ≤ 20 * B_off := by
        have hz_le : ‖z‖ ≤ T₀ := mem_closedBall_zero_iff.mp hz_T₀
        have hstep1 : 4 * ‖z‖ * K_R2 / ((1 - (1 / 2 : ℝ)) ^ 2 * r * (m : ℝ) ^ 2) ≤
            4 * T₀ * K_R2 / ((1 - (1 / 2 : ℝ)) ^ 2 * r * (m : ℝ) ^ 2) := by gcongr
        have hrp_eq : T₀ * K_R2 / (r * (m : ℝ) ^ 2) =
            (128 / 112 : ℝ) * (m : ℝ) ^ (3 * δ - 15 * ε) := by
          dsimp only [T₀, K_R2, r]
          have hpow : (m : ℝ) ^ (1 + 3 * δ + 30 * ε) * ((m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹ *
              ((m : ℝ) ^ (-1 - 3 * δ / 2))⁻¹ * ((m : ℝ) ^ 2)⁻¹ = (m : ℝ) ^ (3 * δ - 15 * ε) := by
            rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_neg hm_pos.le, ← Real.rpow_natCast (m : ℝ) 2,
              ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos,
              ← Real.rpow_add hm_pos]
            congr 1; ring
          calc (448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹ * (128 * (m : ℝ) ^ (1 + 3 * δ + 30 * ε)) /
                  (1 / 4 * (m : ℝ) ^ (-1 - 3 * δ / 2) * (m : ℝ) ^ 2)
              = (128 / 112 : ℝ) * ((m : ℝ) ^ (1 + 3 * δ + 30 * ε) *
                  ((m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹ * ((m : ℝ) ^ (-1 - 3 * δ / 2))⁻¹ *
                  ((m : ℝ) ^ 2)⁻¹) := by ring
            _ = (128 / 112 : ℝ) * (m : ℝ) ^ (3 * δ - 15 * ε) := by rw [hpow]
        have hrp_le : (m : ℝ) ^ (3 * δ - 15 * ε) ≤ B_off :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
        have hcalc : 4 * T₀ * K_R2 / ((1 - (1 / 2 : ℝ)) ^ 2 * r * (m : ℝ) ^ 2) =
            16 * (T₀ * K_R2 / (r * (m : ℝ) ^ 2)) := by ring
        refine hstep1.trans ?_
        rw [hcalc, hrp_eq]
        calc 16 * ((128 / 112 : ℝ) * (m : ℝ) ^ (3 * δ - 15 * ε))
            ≤ 16 * ((128 / 112 : ℝ) * B_off) := by gcongr
          _ ≤ 20 * B_off := by linarith
      have hterm2 : (1 - (1 / 2 : ℝ) / 2)⁻¹ ^ 2 * eigenvalueQ H₀ hL.isHermitian α ≤ 8 * B_off := by
        calc (1 - (1 / 2 : ℝ) / 2)⁻¹ ^ 2 * eigenvalueQ H₀ hL.isHermitian α
            ≤ (1 - (1 / 2 : ℝ) / 2)⁻¹ ^ 2 * (4 * B_off) := by gcongr
          _ ≤ 8 * B_off := by linarith
      linarith
    have hQ_real : ∀ u ∈ Set.Ioo (-T₁) T₁,
        holomorphicEigenvalueQ H₀ V c r (u : ℂ) =
          (eigenvalueQ (H₀ + (u : ℂ) • V)
            (isHermitian_add_ofReal_smul hL.isHermitian hV_herm u) α : ℂ) := by
      intro u hu
      have hu_Icc : u ∈ Set.Icc (-T₀) T₀ := by
        dsimp only [T₁] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hiso := spectral_isolation_on_Icc hm hδ_le hε hε_le hL hΛ1 hnorm24 hM2 hV_herm hV_l1
        hlog hsimple hQ hu_Icc
      exact PaperLib.Probability.RandomMatrix.holomorphicEigenvalueQ_ofReal hL.isHermitian hV_herm
        hr_pos hU_prod hu_Icc (hlam.2.2 u hu_Icc) hiso.1 hiso.2.1
    have hs_abs : |s| ≤ 4 * τ := (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩).le
    have hs_Icc : s ∈ Set.Icc (-T₀) T₀ :=
      abs_le.mp (hs_abs.trans (by linarith [hτ_T₀]))
    have hiso_s := spectral_isolation_on_Icc hm hδ_le hε hε_le hL hΛ1 hnorm24 hM2 hV_herm hV_l1
      hlog hsimple hQ hs_Icc
    have hs_lam : |s| + T₀ / 2 ≤ T₀ := by linarith [hs_abs, hτ_T₀]
    have hs_Q : |s| + T₀ / 2 ≤ T₁ := by dsimp only [T₁]; linarith [hs_abs, hτ_T₀]
    have hab := PaperLib.Probability.RandomMatrix.active_branch_eigenvalue_and_Q_deriv_bounds
      hL.isHermitian hV_herm (r_c := T₀ / 2) (M_lam := (m : ℝ)⁻¹) (M_Q := 28 * B_off)
      (κ := (m : ℝ)) (B := B_off) 5 (by positivity) hm_pos.le hB_pos hlam.1 hlam_m_inv
      (fun u hu ↦ hlam.2.2 u (Set.Ioo_subset_Icc_self hu)) hQ_dc hQ_bnd hQ_real 0 hs_lam hs_Q
    have hA_inv : (T₀ / 2)⁻¹ = A := by dsimp only [T₀, A]; field_simp; ring
    have hκM : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
    have hMQB : 28 * B_off / B_off = 28 := by field_simp [hB_pos.ne']
    have hfact_le (d : ℕ) (hd : d ≤ 5) : (d.factorial : ℝ) ≤ 120 := by
      exact_mod_cast Nat.factorial_le hd
    refine ⟨hiso_s.2.2, ?_, ?_, ?_, ?_⟩
    · simpa only [sub_zero] using hab.1
    · intro d hd1 hd5
      have h1 := hab.2.1 d hd1 hd5
      simp only [sub_zero, hκM, mul_one, hA_inv] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hfact_le d hd5) (pow_nonneg hA_nn d))
    · exact hab.2.2.1
    · intro d hd5
      have h1 := hab.2.2.2 d hd5
      rw [hMQB, hA_inv] at h1
      have h2 : (d.factorial : ℝ) * 28 ≤ 3360 := by linarith [hfact_le d hd5]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hA_nn d))
  have hinact_branch : ∀ α : Fin (Fintype.card (Fin m)), ¬ Active α →
      ∀ s ∈ Set.Ioo (-(4 * τ)) (4 * τ),
        (¬ ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
            (isHermitian_add_ofReal_smul hL.isHermitian hV_herm s).eigenvalues₀ β ≠
              (isHermitian_add_ofReal_smul hL.isHermitian hV_herm s).eigenvalues₀ α) ∨
          2 * B_off ≤ eigenvalueQ (H₀ + (s : ℂ) • V)
            (isHermitian_add_ofReal_smul hL.isHermitian hV_herm s) α := by
    intro α hinact s hs
    have hB_budget : 4 * (4 * τ) * K_R2 / ((1 - (1 / 80 : ℝ)) ^ 2 * r * (m : ℝ) ^ 2) +
        (1 - (1 / 80 : ℝ) / 2)⁻¹ ^ 2 * (2 * B_off) ≤ 4 * B_off := by
      have hstep1 : 4 * (4 * τ) * K_R2 / ((1 - (1 / 80 : ℝ)) ^ 2 * r * (m : ℝ) ^ 2) ≤
          4 * (T₀ / 40) * K_R2 / ((1 - (1 / 80 : ℝ)) ^ 2 * r * (m : ℝ) ^ 2) := by gcongr
      have hrp_eq : T₀ * K_R2 / (r * (m : ℝ) ^ 2) =
          (128 / 112 : ℝ) * (m : ℝ) ^ (3 * δ - 15 * ε) := by
        dsimp only [T₀, K_R2, r]
        have hpow : (m : ℝ) ^ (1 + 3 * δ + 30 * ε) * ((m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹ *
            ((m : ℝ) ^ (-1 - 3 * δ / 2))⁻¹ * ((m : ℝ) ^ 2)⁻¹ = (m : ℝ) ^ (3 * δ - 15 * ε) := by
          rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_neg hm_pos.le, ← Real.rpow_natCast (m : ℝ) 2,
            ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos,
            ← Real.rpow_add hm_pos]
          congr 1; ring
        calc (448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹ * (128 * (m : ℝ) ^ (1 + 3 * δ + 30 * ε)) /
                (1 / 4 * (m : ℝ) ^ (-1 - 3 * δ / 2) * (m : ℝ) ^ 2)
            = (128 / 112 : ℝ) * ((m : ℝ) ^ (1 + 3 * δ + 30 * ε) *
                ((m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹ * ((m : ℝ) ^ (-1 - 3 * δ / 2))⁻¹ *
                ((m : ℝ) ^ 2)⁻¹) := by ring
          _ = (128 / 112 : ℝ) * (m : ℝ) ^ (3 * δ - 15 * ε) := by rw [hpow]
      have hrp_le : (m : ℝ) ^ (3 * δ - 15 * ε) ≤ B_off :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
      have hcalc : 4 * (T₀ / 40) * K_R2 / ((1 - (1 / 80 : ℝ)) ^ 2 * r * (m : ℝ) ^ 2) =
          (6400 / (10 * 6241) : ℝ) * (T₀ * K_R2 / (r * (m : ℝ) ^ 2)) := by ring
      have hpart1 : 4 * (4 * τ) * K_R2 / ((1 - (1 / 80 : ℝ)) ^ 2 * r * (m : ℝ) ^ 2) ≤ B_off := by
        refine hstep1.trans ?_
        rw [hcalc, hrp_eq]
        calc (6400 / (10 * 6241) : ℝ) * ((128 / 112 : ℝ) * (m : ℝ) ^ (3 * δ - 15 * ε))
            ≤ (6400 / (10 * 6241) : ℝ) * ((128 / 112 : ℝ) * B_off) := by gcongr
          _ ≤ B_off := by linarith
      have hpart2 : (1 - (1 / 80 : ℝ) / 2)⁻¹ ^ 2 * (2 * B_off) ≤ 3 * B_off := by linarith
      linarith
    have hs_abs : |s| ≤ 4 * τ := (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩).le
    have hpert :
        (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
            (isHermitian_add_ofReal_smul hL.isHermitian hV_herm s).eigenvalues₀ β ≠
              (isHermitian_add_ofReal_smul hL.isHermitian hV_herm s).eigenvalues₀ α) →
          eigenvalueQ (H₀ + (s : ℂ) • V)
            (isHermitian_add_ofReal_smul hL.isHermitian hV_herm s) α ≤ 2 * B_off →
          let Hs := H₀ + (s : ℂ) • V
          let hHs := isHermitian_add_ofReal_smul hL.isHermitian hV_herm s
          let c_s : ℂ := (hHs.eigenvalues₀ α : ℂ)
          (∀ p ∈ Metric.closedBall (0 : ℂ) T₀ ×ˢ Metric.sphere c_s r,
              IsUnit (Hs + p.1 • V - p.2 • 1)) ∧
            (∀ z ∈ Metric.sphere c_s r, ∀ a b : Fin m, ‖(Hs - z • 1)⁻¹ a b‖ ≤ K_R) ∧
            (∀ z ∈ Metric.sphere c_s r, ∀ a b : Fin m,
              ‖((Hs - z • 1)⁻¹ * (Hs - z • 1)⁻¹) a b‖ ≤ K_R2) ∧
            (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
              2 * r ≤ |hHs.eigenvalues₀ β - hHs.eigenvalues₀ α|) ∧
            ‖holomorphicEigenvalue Hs V c_s r ((-s : ℝ) : ℂ) - c_s‖ ≤ (1 / 80 : ℝ) * r ∧
            holomorphicEigenvalue Hs V c_s r ((-s : ℝ) : ℂ) = (hL.isHermitian.eigenvalues₀ α : ℂ) ∧
            (∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
              (hL.isHermitian.eigenvalues₀ β : ℂ) ∉ Metric.closedBall c_s r) := by
      intro hsimple_s hQ2_s Hs hHs c_s
      have hQ4_s : eigenvalueQ Hs hHs α ≤ 4 * B_off := by linarith
      have hs_32 : |s| ≤ 1 / 32 := hs_abs.trans (by linarith)
      have hLs : HasLocalResolventBound Hs ε M (Λ + 32 * |s|) := by
        rcases hV_elem with ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩
        · exact hL.of_add_smul_symmElementary hm1 hΛ p q hs_32
        · exact hL.of_add_smul_skewHermitianElementary hm1 hΛ p q hs_32
      have hΛs : Λ + 32 * |s| ≤ 1 := by linarith
      have hnorm_s_step : ‖Hs‖ ≤ ‖H₀‖ + 1 := by
        calc ‖H₀ + (s : ℂ) • V‖ ≤ ‖H₀‖ + ‖(s : ℂ) • V‖ := norm_add_le _ _
          _ = ‖H₀‖ + |s| * ‖V‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖H₀‖ + (1 / 64 : ℝ) * 1 := by gcongr; exact hs_abs.trans hτ_small
          _ ≤ ‖H₀‖ + 1 := by linarith
      have hnorm_s : ‖Hs‖ ≤ 24 * (m : ℝ) ^ (2 * ε) := by
        have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ (2 * ε) := Real.one_le_rpow hm_ge1 (by positivity)
        linarith
      have hMs : ‖Hs‖ ≤ M - 2 := by linarith
      have hback : Hs + ((-s : ℝ) : ℂ) • V = H₀ := by
        dsimp only [Hs]; push_cast; simp [neg_smul]
      have hneg_s_Icc : -s ∈ Set.Icc (-T₀) T₀ :=
        abs_le.mp (by rw [abs_neg]; exact hs_abs.trans (by linarith [hτ_T₀]))
      have hneg_s_cb : ((-s : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) T₀ := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr hneg_s_Icc
      have hlam_s := holomorphicEigenvalue_diffContOnCl_and_bound hm hδ_le hε hε_le hLs hΛs hnorm_s
        hMs hV_herm hV_l1 hlog hsimple_s hQ4_s
      have hiso_back := spectral_isolation_on_Icc hm hδ_le hε hε_le hLs hΛs hnorm_s hMs hV_herm
        hV_l1 hlog hsimple_s hQ4_s hneg_s_Icc
      have hev_eq : ∀ γ' : Fin (Fintype.card (Fin m)),
          (isHermitian_add_ofReal_smul hLs.isHermitian hV_herm (-s)).eigenvalues₀ γ' =
            hL.isHermitian.eigenvalues₀ γ' := fun γ' ↦ by congr 1
      refine ⟨fun p hp ↦ contour_resolvent_isUnit_on_prod hm hδ_le hε hε_le hLs hΛs hnorm_s hMs
          hV_l1 hlog hsimple_s hQ4_s hp.1 hp.2,
        fun z hz a b ↦ contour_norm_inv_apply_le hm hδ_le hε hε_le hLs hΛs hnorm_s hMs
          hsimple_s hQ4_s hlog hz a b,
        fun z hz a b ↦ contour_norm_inv_sq_apply_le hm hδ_le hε hε_le hLs hΛs hMs hsimple_s
          hQ4_s hz a b,
        fun β hβα ↦ contour_gap_ge hm1 hLs.isHermitian hsimple_s hQ4_s hβα, ?_, ?_, ?_⟩
      · have h1 := hlam_s.2.1 ((-s : ℝ) : ℂ) hneg_s_cb
        have hs_ratio : ‖((-s : ℝ) : ℂ)‖ / T₀ ≤ 1 / 40 := by
          rw [div_le_iff₀ hT₀_pos, Complex.norm_real, Real.norm_eq_abs, abs_neg]
          linarith
        have h2 : (1 / 14 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2) = (2 / 7 : ℝ) * r := by
          dsimp only [r]; ring
        calc ‖holomorphicEigenvalue Hs V c_s r ((-s : ℝ) : ℂ) - c_s‖
            ≤ (‖((-s : ℝ) : ℂ)‖ / T₀) * ((1 / 14 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)) := h1
          _ ≤ (1 / 40 : ℝ) * ((2 / 7 : ℝ) * r) := by
              rw [h2]; exact mul_le_mul_of_nonneg_right hs_ratio (by positivity)
          _ ≤ (1 / 80 : ℝ) * r := by linarith
      · rw [hlam_s.2.2 (-s) hneg_s_Icc, hev_eq α]
      · intro β hβα
        have h1 := hiso_back.2.1 β hβα
        rwa [hev_eq β] at h1
    rcases PaperLib.Probability.RandomMatrix.inactive_branch_not_simple_or_Q_gt_on_Ioo hm1
        hL.isHermitian hV_herm hr_pos (by linarith [hτ_T₀]) hKR hKR2 h4K (by norm_num) (by norm_num)
        hV_l1 hB_budget hinact hs hpert with hnot_simple | hQgt
    · exact Or.inl hnot_simple
    · exact Or.inr hQgt.le
  have hT_dom : 0 < 4 * τ := by linarith
  have hT_eval : 0 ≤ 2 * τ := by linarith
  have hT_lt : 2 * τ < 4 * τ := by linarith
  have ht' : t ∈ Set.Icc (-(2 * τ)) (2 * τ) := by simpa only [neg_mul] using ht
  have hres := hpoly hk hL.isHermitian hV_herm (T_dom := 4 * τ) (T_eval := 2 * τ) (κ := (m : ℝ))
    (B_off := B_off) (A := A) hT_dom hT_eval hT_lt hB_pos hA_nn hBG Active hact_branch
    hinact_branch idx γ G hG hG_bnd t ht'
  refine ⟨by simpa only [Nat.cast_ofNat] using hres.1, fun d hd ↦ ?_⟩
  simpa only [show (2 * 5 : ℕ) = 10 by norm_num] using hres.2 d hd

public section

/-- **Uniform growing-`k`, symmetry-free Tao--Vu four-moment eigenvalue comparison theorem.**
For every moment-matching exponent `c₀ > 0`, there exists a universal `c₁ ∈ (0, 1/4)` (independent
of the arity `k`) such that any two standard Wigner ensembles with independent real/imaginary parts,
uniform finite moments, four-moment matching at rate `(c₀, C₁)`, and off-diagonal second-moment
matching at rate `C₁ N^{-1 - c₀}` satisfy a uniform `O(N^{-c₁})` comparison bound for all growing
arities `1 ≤ k ≤ N ^ c₁` and all `C^5` test functions `G` on `ℝ^k`. -/
theorem tao_vu_four_moment_comparison_uniform.{u, v}
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 / 4 ∧
      ∀ {Ω : ℕ → Type u} {Ω' : ℕ → Type v} [∀ N, MeasurableSpace (Ω N)]
        [∀ N, MeasurableSpace (Ω' N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
        (P' : ∀ N, Measure (Ω' N)) [∀ N, IsProbabilityMeasure (P' N)]
        (H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ)
        {c₂ c₂' C₁ : ℝ} {μ μ' : ℕ → ℝ}
        (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
        (hW' : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H' N) (P' N) c₂'),
        HasUniformMoments H P μ →
        HasUniformMoments H' P' μ' →
        (∀ N, 1 ≤ N → ∀ i j : Fin N, i < j →
          IndepFun (fun ω ↦ (H N ω i j).re) (fun ω ↦ (H N ω i j).im) (P N)) →
        (∀ N, 1 ≤ N → ∀ i j : Fin N, i < j →
          IndepFun (fun ω' ↦ (H' N ω' i j).re) (fun ω' ↦ (H' N ω' i j).im) (P' N)) →
        0 < C₁ →
        (∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N, i < j → ∀ a b : ℕ, a + b ≤ 4 →
          |∫ ω, ((Real.sqrt N * (H N ω i j).re) ^ a * (Real.sqrt N * (H N ω i j).im) ^ b)
              ∂(P N) -
            ∫ ω', ((Real.sqrt N * (H' N ω' i j).re) ^ a * (Real.sqrt N * (H' N ω' i j).im) ^ b)
              ∂(P' N)| ≤
            C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 - c₀)) →
        (∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N, i < j →
          |∫ ω, (Real.sqrt N * (H N ω i j).re) ^ 2 ∂(P N) -
            ∫ ω', (Real.sqrt N * (H' N ω' i j).re) ^ 2 ∂(P' N)| ≤
            C₁ * (N : ℝ) ^ (-1 - c₀)) →
        (∀ N : ℕ, 1 ≤ N → ∀ i : Fin N, ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
          |∫ ω, (Real.sqrt N * (H N ω i i).re) ^ r ∂(P N) -
            ∫ ω', (Real.sqrt N * (H' N ω' i i).re) ^ r ∂(P' N)| ≤
            C₁ * (N : ℝ) ^ (-c₀)) →
        ∃ C₂ > (0 : ℝ), ∀ (N : ℕ) (hN : 1 ≤ N) (k : ℕ), 1 ≤ k →
          (k : ℝ) ≤ (N : ℝ) ^ c₁ →
          ∀ (idx : Fin k → Fin (Fintype.card (Fin N)))
          (γ : Fin k → ℝ) (G : EuclideanSpace ℝ (Fin k) → ℝ), ContDiff ℝ 5 G →
          (∀ α : MultiIndex k, α.degree ≤ 5 → ∀ x, |euclidPartialDeriv α G x| ≤ (N : ℝ) ^ c₁) →
          |∫ ω, G (WithLp.toLp 2 fun r ↦
              (N : ℝ) * (((hW N hN).isHermitian ω).eigenvalues₀ (idx r) - γ r)) ∂(P N) -
            ∫ ω', G (WithLp.toLp 2 fun r ↦
              (N : ℝ) * (((hW' N hN).isHermitian ω').eigenvalues₀ (idx r) - γ r)) ∂(P' N)| ≤
            C₂ * (N : ℝ) ^ (-c₁) := by
  let c₀' : ℝ := min c₀ (1 / 4)
  have hc₀'_pos : 0 < c₀' := lt_min hc₀ (by norm_num)
  have hc₀'_le : c₀' ≤ c₀ := min_le_left _ _
  have hc₀'_le4 : c₀' ≤ 1 / 4 := min_le_right _ _
  let δ : ℝ := c₀' / 20
  have hδ_pos : 0 < δ := by positivity
  have hδ_le80 : δ ≤ 1 / 80 := by dsimp only [δ]; linarith
  have hδ_le4 : δ ≤ 1 / 4 := by linarith
  let ε : ℝ := δ / 120
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ δ / 120 := le_rfl
  have hε_100 : ε ≤ 1 / 100 := by dsimp only [ε]; linarith
  let c₁ : ℝ := δ / 40
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_lt4 : c₁ < 1 / 4 := by dsimp only [c₁]; linarith
  let p₀ : ℕ := Nat.ceil (8 / ε) + 5
  have hp₀5 : 5 ≤ p₀ := Nat.le_add_left 5 _
  have hp₀_eps : ∀ r : ℕ, r ≤ 4 → (8 : ℝ) ≤ ε * ((p₀ - r : ℕ) : ℝ) := fun r hr ↦ by
    have h1 : Nat.ceil (8 / ε) ≤ p₀ - r := by omega
    have h2 : 8 / ε ≤ ((p₀ - r : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h3 := mul_le_mul_of_nonneg_left h2 hε_pos.le
    rwa [mul_div_cancel₀ _ hε_pos.ne'] at h3
  obtain ⟨C_abs, hCabs_pos, hderiv_all⟩ := fourMoment_deriv_bound_cutoff_observable_poly
  obtain ⟨m_loc, hm_loc⟩ := exists_localResolventBound_prob (ε := ε) (c_v := 2) (D := 4)
    hε_pos hε_100
  obtain ⟨m_Q, C_Q, hCQ_pos, hm_Q⟩ := exists_eigenvalueQ_prob (δ := δ) (ε := ε) (c_v := 2)
    hδ_pos hδ_le4 hε_pos hε_le
  obtain ⟨m_log, hm_log⟩ := exists_nat_log_le_rpow hε_pos
  obtain ⟨m_Λ, hm_Λ⟩ := exists_nat_const_le_rpow (α := 4 * ε) (by positivity) 2
  obtain ⟨m_τ1, hm_τ1⟩ := exists_nat_const_le_rpow (α := 1 / 2 - ε) (by linarith) 256
  have hα_T₀ : 0 < 1 / 2 - (3 * δ / 2 + 46 * ε) := by dsimp only [ε]; linarith
  obtain ⟨m_τ2, hm_τ2⟩ := exists_nat_const_le_rpow hα_T₀ 71680
  refine ⟨c₁, hc₁_pos, hc₁_lt4, ?_⟩
  intro Ω Ω' _ _ P _ H P' _ H' c₂ c₂' C₁ μ μ' hW hW' hM hM' hre_im hre_im' hC₁ hoff hoff2 hdiag
  let S : Finset ℕ := {1, 2, 3, 4, 5, p₀}
  let M_max : ℝ := 1 + ∑ d ∈ S, (|μ d| + |μ' d|)
  have hM1 : 1 ≤ M_max := by
    have hnn : 0 ≤ ∑ d ∈ S, (|μ d| + |μ' d|) := Finset.sum_nonneg fun d _ ↦ by positivity
    dsimp only [M_max]; linarith
  have hM_le (d : ℕ) (hd : d ∈ S) : μ d ≤ M_max := by
    have h1 : |μ d| + |μ' d| ≤ ∑ e ∈ S, (|μ e| + |μ' e|) :=
      Finset.single_le_sum (f := fun e ↦ |μ e| + |μ' e|) (fun e _ ↦ by positivity) hd
    dsimp only [M_max]
    linarith [le_abs_self (μ d), abs_nonneg (μ' d)]
  have hM'_le (d : ℕ) (hd : d ∈ S) : μ' d ≤ M_max := by
    have h1 : |μ d| + |μ' d| ≤ ∑ e ∈ S, (|μ e| + |μ' e|) :=
      Finset.single_le_sum (f := fun e ↦ |μ e| + |μ' e|) (fun e _ ↦ by positivity) hd
    dsimp only [M_max]
    linarith [le_abs_self (μ' d), abs_nonneg (μ d)]
  obtain ⟨m_var, hm_var⟩ := exists_nat_const_le_rpow (α := 7) (by norm_num) (16 * M_max ^ 2)
  obtain ⟨m_c0, hm_c0⟩ := exists_nat_const_le_rpow hc₀'_pos (8 * C₁)
  let N₀ : ℕ := max 4 (max m_loc (max m_Q (max m_log (max m_Λ (max m_τ1
    (max m_τ2 (max m_var m_c0)))))))
  let C_large : ℝ := 4 * M_max + 2 * C_Q +
    (2 + C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2 + 896 ^ 3 * (32 * M_max ^ 3) / 6)) +
    (2 + C_abs * (896 ^ 2 * (C₁ + 4 * M_max ^ 2) / 2 + 896 ^ 3 * (C₁ + 12 * M_max ^ 3) / 6 +
      896 ^ 4 * (C₁ + 28 * M_max ^ 4) / 24 + 896 ^ 5 * (128 * M_max ^ 5) / 120))
  let C_small : ℝ := 2 * (N₀ : ℝ) ^ (2 * c₁) + 1
  let C₂ : ℝ := max C_large C_small
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C₂, hC₂_pos, fun N hN k hk1 hkN idx γ G hG hGb ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hG0 : ∀ y, |G y| ≤ (N : ℝ) ^ c₁ := fun y ↦ by
    simpa [euclidPartialDeriv_zero] using hGb 0 (by simp [MultiIndex.degree_zero]) y
  by_cases hN_big : N₀ ≤ N
  · have hN4 : 4 ≤ N := by omega
    have hN_loc : m_loc ≤ N := by omega
    have hN_Q : m_Q ≤ N := by omega
    have hN_log : m_log ≤ N := by omega
    have hN_Λ : m_Λ ≤ N := by omega
    have hN_τ1 : m_τ1 ≤ N := by omega
    have hN_τ2 : m_τ2 ≤ N := by omega
    have hN_var : m_var ≤ N := by omega
    have hN_c0 : m_c0 ≤ N := by omega
    have hΛ_le : (N : ℝ) ^ (-4 * ε) ≤ 1 / 2 := by
      rw [show -4 * ε = -(4 * ε) by ring, Real.rpow_neg hN_pos.le, one_div]
      exact inv_anti₀ zero_lt_two (hm_Λ N hN_Λ)
    have hτ_small : 4 * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) ≤ 1 / 64 := by
      have hinv : (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) = ((N : ℝ) ^ (1 / 2 - ε))⁻¹ := by
        rw [← Real.rpow_neg hN_pos.le]; congr 1; ring
      rw [hinv, show (1 / 64 : ℝ) = 4 * (256 : ℝ)⁻¹ by norm_num]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (hm_τ1 N hN_τ1)) (by norm_num)
    have hτ_T₀ : 4 * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) ≤
        (448 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹ / 40 := by
      have hprod : 4 * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) *
          (40 * (448 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε))) ≤ 1 := by
        have hr : (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) * (N : ℝ) ^ (3 * δ / 2 + 45 * ε) =
            ((N : ℝ) ^ (1 / 2 - (3 * δ / 2 + 46 * ε)))⁻¹ := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_neg hN_pos.le]; congr 1; ring
        have hcalc : 4 * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) *
            (40 * (448 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε))) =
            71680 * ((N : ℝ) ^ (1 / 2 - (3 * δ / 2 + 46 * ε)))⁻¹ := by
          rw [← hr]; ring
        rw [hcalc]
        exact (mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mpr (by linarith [hm_τ2 N hN_τ2])
      rw [show (448 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹ / 40 =
          1 / (40 * (448 * (N : ℝ) ^ (3 * δ / 2 + 45 * ε))) by field_simp,
        le_div_iff₀ (by positivity)]
      exact hprod
    have hmain := large_N_comparison_uniform hN4 hk1 hp₀5 hc₀'_le hc₀'_le4 rfl rfl rfl hδ_pos
      hδ_le80 hC₁ hM1 hCabs_pos hCQ_pos hkN hp₀_eps (hW N hN) (hW' N hN)
      (extract_uniform_moment_max hM hN hp₀5 hM_le)
      (extract_uniform_moment_max hM' hN hp₀5 hM'_le)
      (hre_im N hN) (hre_im' N hN)
      (hoff N hN) (hoff2 N hN) (hdiag N hN) (hm_var N hN_var) (hm_c0 N hN_c0)
      idx γ hG hGb
      (fun p H₀ hL hnorm ↦ hderiv_all hk1 hN4 hδ_le4 hε_pos hε_le hL hΛ_le hnorm (by linarith)
        (hm_log N hN_log) (elemMatrix_mem_elementary p) (Real.rpow_pos_of_pos hN_pos _) hτ_small
        hτ_T₀ idx γ G hG (Real.rpow_nonneg hN_pos.le _) hGb)
      (fun hK hW_μ ↦ hm_loc N hN_loc hK hW_μ)
      (fun hK hW_μ hlo α ↦ hm_Q N hN_Q hK hW_μ hlo α)
    exact hmain.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hN_pos.le _))
  · have hN_lt : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_of_not_ge hN_big)
    have h1 : |∫ ω, G (WithLp.toLp 2 fun r ↦
        (N : ℝ) * (((hW N hN).isHermitian ω).eigenvalues₀ (idx r) - γ r)) ∂(P N)| ≤
        (N : ℝ) ^ c₁ := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := (N : ℝ) ^ c₁) (.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact hG0 _)).trans_eq (by simp)
    have h2 : |∫ ω', G (WithLp.toLp 2 fun r ↦
        (N : ℝ) * (((hW' N hN).isHermitian ω').eigenvalues₀ (idx r) - γ r)) ∂(P' N)| ≤
        (N : ℝ) ^ c₁ := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := (N : ℝ) ^ c₁) (.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact hG0 _)).trans_eq (by simp)
    have h3 : 2 * (N : ℝ) ^ c₁ ≤ C_small * (N : ℝ) ^ (-c₁) := by
      have heq : (N : ℝ) ^ c₁ = (N : ℝ) ^ (2 * c₁) * (N : ℝ) ^ (-c₁) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [heq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
      have hpow : (N : ℝ) ^ (2 * c₁) ≤ (N₀ : ℝ) ^ (2 * c₁) :=
        Real.rpow_le_rpow hN_pos.le hN_lt (by positivity)
      dsimp only [C_small]
      linarith
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans ((by linarith :
      (N : ℝ) ^ c₁ + (N : ℝ) ^ c₁ ≤ C_small * (N : ℝ) ^ (-c₁)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _))))

/-- **Core Tao--Vu four-moment eigenvalue comparison theorem.** For every arity `k ≥ 1` and
moment-matching exponent `c₀ > 0`, there exists `c₁ ∈ (0, 1/4)` (depending only on `c₀`) such that
any two standard Wigner ensembles of the same symmetry class with uniform finite moments and
four-moment matching at rate `(c₀, C₁)` have expectations of `C^5` test functions `G` on any
rescaled eigenvalue tuple `N (λ_{idx r} - γ r)` differing by at most `C₂ N^{-c₁}`. -/
theorem tao_vu_four_moment_comparison_core.{u, v}
    {k : ℕ} (hk : 1 ≤ k) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 / 4 ∧
      ∀ {Ω : ℕ → Type u} {Ω' : ℕ → Type v} [∀ N, MeasurableSpace (Ω N)]
        [∀ N, MeasurableSpace (Ω' N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
        (P' : ∀ N, Measure (Ω' N)) [∀ N, IsProbabilityMeasure (P' N)]
        (H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ)
        {c₂ c₂' C₁ : ℝ} {μ μ' : ℕ → ℝ}
        (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
        (hW' : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H' N) (P' N) c₂'),
        HasUniformMoments H P μ →
        HasUniformMoments H' P' μ' →
        ((∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N) ∧ IsRealSymmetricEnsemble (H' N)) ∨
          (∀ N, 1 ≤ N →
            IsComplexHermitianEnsemble (H N) (P N) ∧ IsComplexHermitianEnsemble (H' N) (P' N))) →
        0 < C₁ →
        (∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N, i < j → ∀ a b : ℕ, a + b ≤ 4 →
          |∫ ω, ((Real.sqrt N * (H N ω i j).re) ^ a * (Real.sqrt N * (H N ω i j).im) ^ b)
              ∂(P N) -
            ∫ ω', ((Real.sqrt N * (H' N ω' i j).re) ^ a * (Real.sqrt N * (H' N ω' i j).im) ^ b)
              ∂(P' N)| ≤
            C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 - c₀)) →
        (∀ N : ℕ, 1 ≤ N → ∀ i : Fin N, ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
          |∫ ω, (Real.sqrt N * (H N ω i i).re) ^ r ∂(P N) -
            ∫ ω', (Real.sqrt N * (H' N ω' i i).re) ^ r ∂(P' N)| ≤
            C₁ * (N : ℝ) ^ (-c₀)) →
        ∃ C₂ > (0 : ℝ), ∀ (N : ℕ) (hN : 1 ≤ N) (idx : Fin k → Fin (Fintype.card (Fin N)))
          (γ : Fin k → ℝ) (G : EuclideanSpace ℝ (Fin k) → ℝ), ContDiff ℝ 5 G →
          (∀ α : MultiIndex k, α.degree ≤ 5 → ∀ x, |euclidPartialDeriv α G x| ≤ (N : ℝ) ^ c₁) →
          |∫ ω, G (WithLp.toLp 2 fun r ↦
              (N : ℝ) * (((hW N hN).isHermitian ω).eigenvalues₀ (idx r) - γ r)) ∂(P N) -
            ∫ ω', G (WithLp.toLp 2 fun r ↦
              (N : ℝ) * (((hW' N hN).isHermitian ω').eigenvalues₀ (idx r) - γ r)) ∂(P' N)| ≤
            C₂ * (N : ℝ) ^ (-c₁) := by
  obtain ⟨c₁, hc₁_pos, hc₁_lt4, hunif⟩ := tao_vu_four_moment_comparison_uniform.{u, v} hc₀
  refine ⟨c₁, hc₁_pos, hc₁_lt4, ?_⟩
  intro Ω Ω' _ _ P _ H P' _ H' c₂ c₂' C₁ μ μ' hW hW' hM hM' hsym hC₁ hoff hdiag
  have hre_im : ∀ N, 1 ≤ N → ∀ i j : Fin N, i < j →
      IndepFun (fun ω ↦ (H N ω i j).re) (fun ω ↦ (H N ω i j).im) (P N) := fun N hN i j hlt ↦ by
    rcases hsym with hreal | hcplx
    · have him0 : (fun ω ↦ (H N ω i j).im) = fun _ ↦ (0 : ℝ) :=
        funext fun ω ↦ (isRealSymmetricEnsemble_def _).mp (hreal N hN).1 ω i j
      rw [him0]; exact indepFun_const_right _ 0
    · exact ((isComplexHermitianEnsemble_def _ _).mp (hcplx N hN).1 i j hlt).1
  have hre_im' : ∀ N, 1 ≤ N → ∀ i j : Fin N, i < j →
      IndepFun (fun ω' ↦ (H' N ω' i j).re) (fun ω' ↦ (H' N ω' i j).im) (P' N) :=
    fun N hN i j hlt ↦ by
      rcases hsym with hreal | hcplx
      · have him0 : (fun ω' ↦ (H' N ω' i j).im) = fun _ ↦ (0 : ℝ) :=
          funext fun ω' ↦ (isRealSymmetricEnsemble_def _).mp (hreal N hN).2 ω' i j
        rw [him0]; exact indepFun_const_right _ 0
      · exact ((isComplexHermitianEnsemble_def _ _).mp (hcplx N hN).2 i j hlt).1
  have hoff2 : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N, i < j →
      |∫ ω, (Real.sqrt N * (H N ω i j).re) ^ 2 ∂(P N) -
        ∫ ω', (Real.sqrt N * (H' N ω' i j).re) ^ 2 ∂(P' N)| ≤
        C₁ * (N : ℝ) ^ (-1 - c₀) := fun N hN i j hlt ↦ by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    obtain ⟨isReal, hsym1, hsym2⟩ : ∃ isReal : Bool,
        ((isReal = true ∧ IsRealSymmetricEnsemble (H N)) ∨
          (isReal = false ∧ IsComplexHermitianEnsemble (H N) (P N))) ∧
        ((isReal = true ∧ IsRealSymmetricEnsemble (H' N)) ∨
          (isReal = false ∧ IsComplexHermitianEnsemble (H' N) (P' N))) := by
      rcases hsym with hreal | hcplx
      · exact ⟨true, Or.inl ⟨rfl, (hreal N hN).1⟩, Or.inl ⟨rfl, (hreal N hN).2⟩⟩
      · exact ⟨false, Or.inr ⟨rfl, (hcplx N hN).1⟩, Or.inr ⟨rfl, (hcplx N hN).2⟩⟩
    have h1 : ∫ ω, (H N ω i j).re ^ 2 ∂(P N) = targetVar isReal N (i, j) := by
      simpa only [coordsOfMatrix_of_le (p := (i, j)) _ hlt.le] using
        coord_sq_integral_eq_targetVar (hW N hN) hsym1 (p := (i, j)) hlt.ne
    have h2 : ∫ ω', (H' N ω' i j).re ^ 2 ∂(P' N) = targetVar isReal N (i, j) := by
      simpa only [coordsOfMatrix_of_le (p := (i, j)) _ hlt.le] using
        coord_sq_integral_eq_targetVar (hW' N hN) hsym2 (p := (i, j)) hlt.ne
    have hsc1 : ∫ ω, (Real.sqrt N * (H N ω i j).re) ^ 2 ∂(P N) =
        (N : ℝ) * ∫ ω, (H N ω i j).re ^ 2 ∂(P N) := by
      have hfun : (fun ω ↦ (Real.sqrt N * (H N ω i j).re) ^ 2) =
          fun ω ↦ (N : ℝ) * (H N ω i j).re ^ 2 := by
        ext ω; rw [mul_pow, Real.sq_sqrt hN_pos.le]
      rw [hfun, integral_const_mul]
    have hsc2 : ∫ ω', (Real.sqrt N * (H' N ω' i j).re) ^ 2 ∂(P' N) =
        (N : ℝ) * ∫ ω', (H' N ω' i j).re ^ 2 ∂(P' N) := by
      have hfun : (fun ω' ↦ (Real.sqrt N * (H' N ω' i j).re) ^ 2) =
          fun ω' ↦ (N : ℝ) * (H' N ω' i j).re ^ 2 := by
        ext ω'; rw [mul_pow, Real.sq_sqrt hN_pos.le]
      rw [hfun, integral_const_mul]
    rw [hsc1, hsc2, h1, h2, sub_self, abs_zero]
    positivity
  obtain ⟨C₂_u, hC₂u_pos, hbound_u⟩ :=
    hunif P H P' H' hW hW' hM hM' hre_im hre_im' hC₁ hoff hoff2 hdiag
  obtain ⟨N_k, hN_k⟩ := exists_nat_const_le_rpow hc₁_pos (k : ℝ)
  let C_small : ℝ := 2 * (N_k : ℝ) ^ (2 * c₁) + 1
  refine ⟨max C₂_u C_small, lt_of_lt_of_le hC₂u_pos (le_max_left _ _),
    fun N hN idx γ G hG hGb ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  by_cases hNk : N_k ≤ N
  · exact (hbound_u N hN k hk (hN_k N hNk) idx γ G hG hGb).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _))
  · have hN_lt : (N : ℝ) ≤ (N_k : ℝ) := by exact_mod_cast (le_of_not_ge hNk)
    have hG0 : ∀ y, |G y| ≤ (N : ℝ) ^ c₁ := fun y ↦ by
      simpa [euclidPartialDeriv_zero] using hGb 0 (by simp [MultiIndex.degree_zero]) y
    have h1 : |∫ ω, G (WithLp.toLp 2 fun r ↦
        (N : ℝ) * (((hW N hN).isHermitian ω).eigenvalues₀ (idx r) - γ r)) ∂(P N)| ≤
        (N : ℝ) ^ c₁ := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := (N : ℝ) ^ c₁) (.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact hG0 _)).trans_eq (by simp)
    have h2 : |∫ ω', G (WithLp.toLp 2 fun r ↦
        (N : ℝ) * (((hW' N hN).isHermitian ω').eigenvalues₀ (idx r) - γ r)) ∂(P' N)| ≤
        (N : ℝ) ^ c₁ := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := (N : ℝ) ^ c₁) (.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact hG0 _)).trans_eq (by simp)
    have h3 : 2 * (N : ℝ) ^ c₁ ≤ C_small * (N : ℝ) ^ (-c₁) := by
      have heq : (N : ℝ) ^ c₁ = (N : ℝ) ^ (2 * c₁) * (N : ℝ) ^ (-c₁) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [heq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
      have hpow : (N : ℝ) ^ (2 * c₁) ≤ (N_k : ℝ) ^ (2 * c₁) :=
        Real.rpow_le_rpow hN_pos.le hN_lt (by positivity)
      dsimp only [C_small]
      linarith
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans ((by linarith :
      (N : ℝ) ^ c₁ + (N : ℝ) ^ c₁ ≤ C_small * (N : ℝ) ^ (-c₁)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _))))

end

end ProbabilityTheory

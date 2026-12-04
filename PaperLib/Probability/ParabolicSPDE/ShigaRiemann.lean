/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ParabolicSPDE.ShigaMode

/-!
# Riemann-Sum `L¹` Toolkit and Field Proximity for Shiga's Discretized Brackets

This module provides the generic `L¹` Riemann-sum convergence theorem `riemannSum_L1_tendsto`
over Shiga's dyadic-like time grids, together with simultaneous prefix factorization
(`shigaCanU_shigaDiscU_prefix`), uniform `L²` field proximity
(`tendsto_sup_integral_sq_shigaCanU_sub_shigaDiscU`), weighted spatial Fubini transfer
(`integral_sq_shigaCanU_sub_shigaDiscU_mul_le`), and Hölder `u^γ` proximity
(`tendsto_sup_integral_rpow_sub_rpow_sq_mul_sq`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.Shiga

section RiemannTools

/-- Grid node `(shigaGridTime b M_h n j : ℝ)` written as `j / N_n`. -/
lemma shigaGridTime_coe_div
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n j : ℕ) :
    (shigaGridTime b M_h n j : ℝ) =
      (j : ℝ) / (shigaStepsPerUnit b M_h n : ℝ) := by
  rw [coe_shigaGridTime, shigaStepSize_eq_inv, div_eq_mul_inv]

/-- Decompose an interval integral over `[a / N, b / N]` into adjacent `1 / N` cells. -/
lemma intervalIntegral_grid_sum {N : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℕ} (hab : a ≤ b) :
    ∫ r in ((a : ℝ) / (N : ℝ))..((b : ℝ) / (N : ℝ)), g r =
      ∑ j ∈ Finset.Ico a b,
        ∫ r in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), g r := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm

/-- Decompose `∫ r in Ioc s t, g r ∂nnvolume` into grid cells
`Ico (⌊Ns⌋₊ + 1) (⌊Nt⌋₊ + 1)` plus two boundary pieces of width at most `1 / N`. -/
lemma setIntegral_Ioc_nnvolume_sub_grid_sum {N : ℕ} {g : ℝ≥0 → ℝ} (hg : Continuous g)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let g' : ℝ → ℝ := fun r ↦ g (Real.toNNReal r)
    let a : ℕ := ⌊(N : ℝ) * (s : ℝ)⌋₊
    let b : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊
    ∫ r in Set.Ioc s t, g r ∂nnvolume =
      (∑ j ∈ Finset.Ico (a + 1) (b + 1),
        ∫ r in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), g' r) +
      (∫ r in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), g' r) -
      (∫ r in (t : ℝ)..(((b + 1 : ℕ) : ℝ) / (N : ℝ)), g' r) := by
  intro g' a b
  have hg' : Continuous g' := hg.comp continuous_real_toNNReal
  have hab : a + 1 ≤ b + 1 := Nat.succ_le_succ <|
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hst) (Nat.cast_nonneg N))
  rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral hst]
  have h1 : (∫ r in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), g' r) +
      (∫ r in (((a + 1 : ℕ) : ℝ) / (N : ℝ))..(((b + 1 : ℕ) : ℝ) / (N : ℝ)), g' r) =
      ∫ r in (s : ℝ)..(((b + 1 : ℕ) : ℝ) / (N : ℝ)), g' r :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)
  have h2 : (∫ r in (s : ℝ)..(t : ℝ), g' r) +
      (∫ r in (t : ℝ)..(((b + 1 : ℕ) : ℝ) / (N : ℝ)), g' r) =
      ∫ r in (s : ℝ)..(((b + 1 : ℕ) : ℝ) / (N : ℝ)), g' r :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)
  rw [← intervalIntegral_grid_sum hg' hab]
  linarith

/-- Fubini swap between `shigaCoinMeasure` and `intervalIntegral` for a continuous function
factoring through a finite prefix of coins. -/
lemma integral_shigaCoin_intervalIntegral_swap (K r : ℕ) {p q : ℝ} (hpq : p ≤ q)
    (F : (Fin r → Bool) → ℝ → ℝ) (hF_cont : ∀ v, Continuous (F v)) :
    ∫ ω, (∫ u in p..q, F (shigaCoinPrefix K r ω) u) ∂shigaCoinMeasure =
      ∫ u in p..q, (∫ ω, F (shigaCoinPrefix K r ω) u ∂shigaCoinMeasure) := by
  simp_rw [intervalIntegral.integral_of_le hpq]
  exact integral_shigaCoin_integral_swap_gen (volume.restrict (Set.Ioc p q)) K r F fun v ↦
    ((hF_cont v).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

/-- Generic `L¹` Riemann-sum convergence theorem over grid indices
`Ico (⌊N_n * s⌋₊ + 1) (⌊N_n * t⌋₊ + 1)` against `∫ r in Ioc s t, G n r ω`. -/
lemma riemannSum_L1_tendsto
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (T : ℕ) (htT : (t : ℝ) ≤ (T : ℝ))
    {G : ℕ → ℝ≥0 → ShigaCoin → ℝ} {D : ℕ → ℕ → ShigaCoin → ℝ}
    (hG_cont : ∀ n ω, Continuous (fun r ↦ G n r ω))
    (hpref : ∀ n, ∃ (r : ℕ) (Ψ : (Fin r → Bool) → ℝ≥0 → ℝ)
      (Φ : (Fin r → Bool) → ℕ → ℝ),
      (∀ v, Continuous (Ψ v)) ∧
      (∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
        ∀ ω, G n u ω = Ψ (shigaCoinPrefix (n + 1) r ω) u) ∧
      (∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n, ∀ ω,
        D n j ω = Φ (shigaCoinPrefix (n + 1) r ω) j))
    (hG_L1 : ∃ CG : ℝ, 0 ≤ CG ∧ ∀ n, ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      ∫ ω, |G n u ω| ∂shigaCoinMeasure ≤ CG)
    (hprox : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, |D n j ω - G n u ω| ∂shigaCoinMeasure ≤ ε) :
    Tendsto (fun n ↦
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * D n j ω -
          ∫ r in Set.Ioc s t, G n r ω ∂nnvolume| ∂shigaCoinMeasure)
      atTop (𝓝 0) := by
  obtain ⟨CG, hCG0, hCG⟩ := hG_L1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε₁ : ℝ := ε / (2 * ((T : ℝ) + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨N₁, hN₁⟩ := hprox ε₁ hε₁
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, 2 * (1 / ((N₂ : ℝ) + 1)) * CG < ε / 2 := by
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * CG / ε)
    refine ⟨N₂, ?_⟩
    have hpos : (0 : ℝ) < (N₂ : ℝ) + 1 := by positivity
    have h1 : 4 * CG / ε < (N₂ : ℝ) + 1 := by linarith
    have h2 : 4 * CG < ((N₂ : ℝ) + 1) * ε := (div_lt_iff₀ hε).1 h1
    rw [one_div, ← div_eq_mul_inv, div_mul_eq_mul_div, div_lt_iff₀ hpos]
    linarith
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  set N : ℕ := shigaStepsPerUnit b M_h n
  set δ : ℝ := shigaStepSize b M_h n
  have hNpos : 0 < N := shigaStepsPerUnit_pos b M_h n
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδinv : δ = (N : ℝ)⁻¹ := shigaStepSize_eq_inv b M_h n
  set a : ℕ := ⌊(N : ℝ) * (s : ℝ)⌋₊
  set b_idx : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊
  have hab : a ≤ b_idx :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hst) (Nat.cast_nonneg N))
  have hb_le : b_idx ≤ T * N := by
    refine Nat.floor_le_of_le ?_
    calc (N : ℝ) * (t : ℝ) ≤ (N : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left htT hNposR.le
      _ = ((T * N : ℕ) : ℝ) := by push_cast; ring
  have hb1_le : b_idx + 1 ≤ (T + 1) * N := by
    have : 1 ≤ N := hNpos
    nlinarith
  have hsa : (s : ℝ) ≤ ((a + 1 : ℕ) : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hNposR, mul_comm, Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  have htb : (t : ℝ) ≤ ((b_idx + 1 : ℕ) : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hNposR, mul_comm, Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  have hsa_diff : ((a + 1 : ℕ) : ℝ) / (N : ℝ) - (s : ℝ) ≤ δ := by
    have ha_le : (a : ℝ) ≤ (N : ℝ) * (s : ℝ) := Nat.floor_le (by positivity)
    rw [Nat.cast_add_one, hδinv, ← one_div]
    have hrew : ((a : ℝ) + 1) / (N : ℝ) - (s : ℝ) =
        ((a : ℝ) + 1 - (N : ℝ) * (s : ℝ)) / (N : ℝ) := by
      field_simp [hNposR.ne']
    rw [hrew, div_le_div_iff_of_pos_right hNposR]
    linarith
  have htb_diff : ((b_idx + 1 : ℕ) : ℝ) / (N : ℝ) - (t : ℝ) ≤ δ := by
    have hb_fl : (b_idx : ℝ) ≤ (N : ℝ) * (t : ℝ) := Nat.floor_le (by positivity)
    rw [Nat.cast_add_one, hδinv, ← one_div]
    have hrew : ((b_idx : ℝ) + 1) / (N : ℝ) - (t : ℝ) =
        ((b_idx : ℝ) + 1 - (N : ℝ) * (t : ℝ)) / (N : ℝ) := by
      field_simp [hNposR.ne']
    rw [hrew, div_le_div_iff_of_pos_right hNposR]
    linarith
  obtain ⟨r, Ψ, Φ, hΨ_cont, hΨ_eq, hΦ_eq⟩ := hpref n
  let G' : ℝ → ShigaCoin → ℝ := fun u ω ↦ G n (Real.toNNReal u) ω
  let Ψ' : (Fin r → Bool) → ℝ → ℝ := fun v u ↦ Ψ v (Real.toNNReal u)
  have hΨ'_cont : ∀ v, Continuous (Ψ' v) := fun v ↦
    (hΨ_cont v).comp continuous_real_toNNReal
  have hcell_eq : ∀ j : ℕ,
      (((j + 1 : ℕ) : ℝ) / (N : ℝ)) - ((j : ℝ) / (N : ℝ)) = δ := fun j ↦ by
    rw [hδinv, Nat.cast_add_one]; field_simp [hNposR.ne']; ring
  have hcell_le : ∀ j : ℕ,
      (j : ℝ) / (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) := fun j ↦ by
    have := hcell_eq j; linarith
  have hpt : ∀ ω,
      |∑ j ∈ Finset.Ico (a + 1) (b_idx + 1), δ * D n j ω -
          ∫ u in Set.Ioc s t, G n u ω ∂nnvolume| ≤
        (∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
          ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
            |D n j ω - G' u ω|) +
        (∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|) +
        (∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|) := fun ω ↦ by
    have hG'c : Continuous (fun u ↦ G' u ω) :=
      (hG_cont n ω).comp continuous_real_toNNReal
    rw [setIntegral_Ioc_nnvolume_sub_grid_sum (N := N) (hG_cont n ω) hst]
    have hsum_diff :
        ∑ j ∈ Finset.Ico (a + 1) (b_idx + 1), δ * D n j ω -
          ∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
            ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω =
        ∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
          ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
            (D n j ω - G' u ω) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hG'c.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, hcell_eq j]
    have hdecomp :
        ∑ j ∈ Finset.Ico (a + 1) (b_idx + 1), δ * D n j ω -
          ((∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
              ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω) +
            (∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω) -
            (∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω)) =
        (∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
          ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
            (D n j ω - G' u ω)) -
        (∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω) +
        (∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω) := by
      linarith [hsum_diff]
    rw [hdecomp]
    have h1 := abs_add_le
      ((∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
          ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
            (D n j ω - G' u ω)) -
        (∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω))
      (∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω)
    have h2 := abs_sub
      (∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
        ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), (D n j ω - G' u ω))
      (∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω)
    have h3 : |∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
          ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
            (D n j ω - G' u ω)| ≤
        ∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
          ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
            |D n j ω - G' u ω| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact intervalIntegral.abs_integral_le_integral_abs (hcell_le j)
    have h4 : |∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω| ≤
        ∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω| :=
      intervalIntegral.abs_integral_le_integral_abs hsa
    have h5 : |∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), G' u ω| ≤
        ∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω| :=
      intervalIntegral.abs_integral_le_integral_abs htb
    linarith
  have hrew_Ioc : ∀ ω, ∫ u in Set.Ioc s t, G n u ω ∂nnvolume =
      ∫ u in (s : ℝ)..(t : ℝ), Ψ' (shigaCoinPrefix (n + 1) r ω) u := fun ω ↦ by
    rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral hst]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hu
    have hu0 : 0 ≤ u := le_trans s.2 hu.1
    have huT : ((Real.toNNReal u : ℝ≥0) : ℝ) ≤ (T + 1 : ℝ) := by
      rw [Real.coe_toNNReal u hu0]; linarith [hu.2]
    exact hΨ_eq _ huT ω
  have hint_lhs : Integrable (fun ω ↦
      |∑ j ∈ Finset.Ico (a + 1) (b_idx + 1), δ * D n j ω -
        ∫ u in Set.Ioc s t, G n u ω ∂nnvolume|) shigaCoinMeasure := by
    have heq : (fun ω ↦ |∑ j ∈ Finset.Ico (a + 1) (b_idx + 1), δ * D n j ω -
          ∫ u in Set.Ioc s t, G n u ω ∂nnvolume|) = fun ω ↦
        |∑ j ∈ Finset.Ico (a + 1) (b_idx + 1), δ * Φ (shigaCoinPrefix (n + 1) r ω) j -
          ∫ u in (s : ℝ)..(t : ℝ), Ψ' (shigaCoinPrefix (n + 1) r ω) u| := by
      ext ω; rw [hrew_Ioc ω]; congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hΦ_eq j (le_trans (Finset.mem_Ico.1 hj).2.le hb1_le) ω]
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ |∑ j ∈ Finset.Ico (a + 1) (b_idx + 1), δ * Φ v j -
        ∫ u in (s : ℝ)..(t : ℝ), Ψ' v u|)
  have hcell_rew : ∀ j ∈ Finset.Ico (a + 1) (b_idx + 1), ∀ ω,
      ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), |D n j ω - G' u ω| =
      ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
        |Φ (shigaCoinPrefix (n + 1) r ω) j - Ψ' (shigaCoinPrefix (n + 1) r ω) u| := by
    intro j hj ω
    have hj_le : j ≤ (T + 1) * N := le_trans (Finset.mem_Ico.1 hj).2.le hb1_le
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (hcell_le j)] at hu
    have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
    have huT : ((Real.toNNReal u : ℝ≥0) : ℝ) ≤ (T + 1 : ℝ) := by
      rw [Real.coe_toNNReal u hu0]
      have h1 : (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (T + 1 : ℝ) := by
        rw [div_le_iff₀ hNposR]
        have : j + 1 ≤ (T + 1) * N :=
          le_trans (Nat.succ_le_of_lt (Finset.mem_Ico.1 hj).2) hb1_le
        exact_mod_cast this
      exact hu.2.trans h1
    dsimp only [G', Ψ']
    rw [hΦ_eq j hj_le ω, hΨ_eq _ huT ω]
  have hbd_rew : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ (T + 1 : ℝ) → ∀ ω,
      ∫ u in p..q, |G' u ω| = ∫ u in p..q, |Ψ' (shigaCoinPrefix (n + 1) r ω) u| := by
    intro p q hp hpq hqT ω
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hpq] at hu
    have hu0 : 0 ≤ u := hp.trans hu.1
    have huT : ((Real.toNNReal u : ℝ≥0) : ℝ) ≤ (T + 1 : ℝ) := by
      rw [Real.coe_toNNReal u hu0]; exact hu.2.trans hqT
    dsimp only [G', Ψ']
    rw [hΨ_eq _ huT ω]
  have ha1_le : ((a + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (T + 1 : ℝ) := by
    rw [div_le_iff₀ hNposR]
    have : a + 1 ≤ (T + 1) * N := le_trans (Nat.succ_le_succ hab) hb1_le
    exact_mod_cast this
  have hb1_leR : ((b_idx + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (T + 1 : ℝ) := by
    rw [div_le_iff₀ hNposR]; exact_mod_cast hb1_le
  have hint_cell : ∀ j ∈ Finset.Ico (a + 1) (b_idx + 1),
      Integrable (fun ω ↦
        ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), |D n j ω - G' u ω|)
        shigaCoinMeasure := fun j hj ↦ by
    have heq : (fun ω ↦
        ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
          |D n j ω - G' u ω|) =
        fun ω ↦ ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
          |Φ (shigaCoinPrefix (n + 1) r ω) j - Ψ' (shigaCoinPrefix (n + 1) r ω) u| :=
      funext (hcell_rew j hj)
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
        |Φ v j - Ψ' v u|)
  have hint_bd1 : Integrable (fun ω ↦
      ∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|) shigaCoinMeasure := by
    rw [show (fun ω ↦ ∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|) =
        fun ω ↦ ∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)),
          |Ψ' (shigaCoinPrefix (n + 1) r ω) u| from funext (hbd_rew s.2 hsa ha1_le)]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ ∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), |Ψ' v u|)
  have hint_bd2 : Integrable (fun ω ↦
      ∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|) shigaCoinMeasure := by
    rw [show (fun ω ↦ ∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|) =
        fun ω ↦ ∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)),
          |Ψ' (shigaCoinPrefix (n + 1) r ω) u| from funext (hbd_rew t.2 htb hb1_leR)]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ ∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), |Ψ' v u|)
  have hint_sum := integrable_finsetSum (Finset.Ico (a + 1) (b_idx + 1)) hint_cell
  have hcell_bound : ∀ j ∈ Finset.Ico (a + 1) (b_idx + 1),
      ∫ ω, (∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
          |D n j ω - G' u ω|)
        ∂shigaCoinMeasure ≤ δ * ε₁ := by
    intro j hj
    have hj_le : j ≤ (T + 1) * N := le_trans (Finset.mem_Ico.1 hj).2.le hb1_le
    rw [show (fun ω ↦ ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
          |D n j ω - G' u ω|) =
        fun ω ↦ ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
          |Φ (shigaCoinPrefix (n + 1) r ω) j - Ψ' (shigaCoinPrefix (n + 1) r ω) u| from
        funext (hcell_rew j hj)]
    rw [integral_shigaCoin_intervalIntegral_swap (n + 1) r (hcell_le j)
      (fun v u ↦ |Φ v j - Ψ' v u|) (fun v ↦ (continuous_const.sub (hΨ'_cont v)).abs)]
    have hcont_inner : Continuous (fun u ↦
        ∫ ω, |Φ (shigaCoinPrefix (n + 1) r ω) j - Ψ' (shigaCoinPrefix (n + 1) r ω) u|
          ∂shigaCoinMeasure) := by
      have heq : (fun u ↦ ∫ ω,
            |Φ (shigaCoinPrefix (n + 1) r ω) j - Ψ' (shigaCoinPrefix (n + 1) r ω) u|
            ∂shigaCoinMeasure) =
          fun u ↦ ∑ v : Fin r → Bool,
            (shigaCoinMeasure (shigaCoinPrefix (n + 1) r ⁻¹' {v})).toReal *
              |Φ v j - Ψ' v u| := by
        ext u; exact integral_comp_shigaCoinPrefix (n + 1) r (fun v ↦ |Φ v j - Ψ' v u|)
      rw [heq]
      exact continuous_finsetSum _ fun v _ ↦
        continuous_const.mul (continuous_const.sub (hΨ'_cont v)).abs
    calc ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
            (∫ ω, |Φ (shigaCoinPrefix (n + 1) r ω) j - Ψ' (shigaCoinPrefix (n + 1) r ω) u|
              ∂shigaCoinMeasure)
        ≤ ∫ _u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), ε₁ := by
          refine intervalIntegral.integral_mono_on (hcell_le j)
            (hcont_inner.intervalIntegrable _ _) intervalIntegrable_const fun u hu ↦ ?_
          have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
          set u_nn : ℝ≥0 := Real.toNNReal u
          have hu_coe : (u_nn : ℝ) = u := Real.coe_toNNReal u hu0
          have huT : (u_nn : ℝ) ≤ (T + 1 : ℝ) := by
            rw [hu_coe]
            have h1 : (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (T + 1 : ℝ) := by
              rw [div_le_iff₀ hNposR]
              have : j + 1 ≤ (T + 1) * N :=
                le_trans (Nat.succ_le_of_lt (Finset.mem_Ico.1 hj).2) hb1_le
              exact_mod_cast this
            exact hu.2.trans h1
          have hdist : |(u_nn : ℝ) - (j : ℝ) * δ| ≤ δ := by
            have hjd : (j : ℝ) * δ = (j : ℝ) / (N : ℝ) := by rw [hδinv, div_eq_mul_inv]
            rw [hu_coe, hjd, abs_of_nonneg (sub_nonneg.2 hu.1)]
            linarith [hu.2, hcell_eq j]
          have hfun : (fun ω ↦ |Φ (shigaCoinPrefix (n + 1) r ω) j -
              Ψ' (shigaCoinPrefix (n + 1) r ω) u|) =
              fun ω ↦ |D n j ω - G n u_nn ω| := by
            ext ω
            rw [hΦ_eq j hj_le ω]; dsimp only [Ψ']; rw [hΨ_eq u_nn huT ω]
          rw [hfun]
          exact hN₁ n (le_trans (le_max_left _ _) hn) j hj_le u_nn huT hdist
      _ = δ * ε₁ := by rw [intervalIntegral.integral_const, smul_eq_mul, hcell_eq j]
  have hbd_bound : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ (T + 1 : ℝ) → q - p ≤ δ →
      ∫ ω, (∫ u in p..q, |G' u ω|) ∂shigaCoinMeasure ≤ δ * CG := by
    intro p q hp hpq hqT hqp
    rw [show (fun ω ↦ ∫ u in p..q, |G' u ω|) =
        fun ω ↦ ∫ u in p..q, |Ψ' (shigaCoinPrefix (n + 1) r ω) u| from
        funext (hbd_rew hp hpq hqT)]
    rw [integral_shigaCoin_intervalIntegral_swap (n + 1) r hpq
      (fun v u ↦ |Ψ' v u|) (fun v ↦ (hΨ'_cont v).abs)]
    have hcont_inner : Continuous (fun u ↦
        ∫ ω, |Ψ' (shigaCoinPrefix (n + 1) r ω) u| ∂shigaCoinMeasure) := by
      have heq : (fun u ↦ ∫ ω, |Ψ' (shigaCoinPrefix (n + 1) r ω) u| ∂shigaCoinMeasure) =
          fun u ↦ ∑ v : Fin r → Bool,
            (shigaCoinMeasure (shigaCoinPrefix (n + 1) r ⁻¹' {v})).toReal * |Ψ' v u| := by
        ext u; exact integral_comp_shigaCoinPrefix (n + 1) r (fun v ↦ |Ψ' v u|)
      rw [heq]
      exact continuous_finsetSum _ fun v _ ↦ continuous_const.mul (hΨ'_cont v).abs
    calc ∫ u in p..q, (∫ ω, |Ψ' (shigaCoinPrefix (n + 1) r ω) u| ∂shigaCoinMeasure)
        ≤ ∫ _u in p..q, CG := by
          refine intervalIntegral.integral_mono_on hpq
            (hcont_inner.intervalIntegrable _ _) intervalIntegrable_const fun u hu ↦ ?_
          have hu0 : 0 ≤ u := hp.trans hu.1
          set u_nn : ℝ≥0 := Real.toNNReal u
          have huT : (u_nn : ℝ) ≤ (T + 1 : ℝ) := by
            rw [Real.coe_toNNReal u hu0]; exact hu.2.trans hqT
          have hfun : (fun ω ↦ |Ψ' (shigaCoinPrefix (n + 1) r ω) u|) =
              fun ω ↦ |G n u_nn ω| := by
            ext ω; dsimp only [Ψ']; rw [hΨ_eq u_nn huT ω]
          rw [hfun]
          exact hCG n u_nn huT
      _ = (q - p) * CG := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ δ * CG := mul_le_mul_of_nonneg_right hqp hCG0
  have hsum_le : ∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
      ∫ ω, (∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
          |D n j ω - G' u ω|) ∂shigaCoinMeasure ≤ (T : ℝ) * ε₁ := by
    calc ∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
          ∫ ω, (∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
              |D n j ω - G' u ω|) ∂shigaCoinMeasure
        ≤ ∑ _j ∈ Finset.Ico (a + 1) (b_idx + 1), (δ * ε₁) := Finset.sum_le_sum hcell_bound
      _ = ((Finset.Ico (a + 1) (b_idx + 1)).card : ℝ) * (δ * ε₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((T * N : ℕ) : ℝ) * (δ * ε₁) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : (Finset.Ico (a + 1) (b_idx + 1)).card ≤ T * N := by
            rw [Nat.card_Ico]; omega
          exact_mod_cast hc
      _ = (T : ℝ) * ε₁ := by
          push_cast; rw [hδinv]; field_simp [hNposR.ne']
  have hbd_tot : 2 * (δ * CG) < ε / 2 := by
    have hδle : δ ≤ 1 / ((N₂ : ℝ) + 1) := by
      refine (shigaStepSize_le_inv b M_h n).trans ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : N₂ ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast Nat.succ_le_succ this
    calc 2 * (δ * CG) = 2 * δ * CG := by ring
      _ ≤ 2 * (1 / ((N₂ : ℝ) + 1)) * CG :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδle zero_le_two) hCG0
      _ < ε / 2 := hN₂
  have hmain_lt : (T : ℝ) * ε₁ < ε / 2 := by
    dsimp only [ε₁]
    have hpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have hlt : (T : ℝ) < (T : ℝ) + 1 := by linarith
    calc (T : ℝ) * (ε / (2 * ((T : ℝ) + 1)))
        < ((T : ℝ) + 1) * (ε / (2 * ((T : ℝ) + 1))) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ε / 2 := by field_simp [hpos.ne']
  have hint_sum_bd1 : Integrable (fun ω ↦
      (∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
        ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
          |D n j ω - G' u ω|) +
      ∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|) shigaCoinMeasure :=
    hint_sum.add hint_bd1
  calc ∫ ω, |∑ j ∈ Finset.Ico (a + 1) (b_idx + 1), δ * D n j ω -
          ∫ u in Set.Ioc s t, G n u ω ∂nnvolume| ∂shigaCoinMeasure
      ≤ ∫ ω, ((∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
            ∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
              |D n j ω - G' u ω|) +
          (∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|) +
          (∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|))
          ∂shigaCoinMeasure :=
        integral_mono hint_lhs (hint_sum_bd1.add hint_bd2) hpt
    _ = (∑ j ∈ Finset.Ico (a + 1) (b_idx + 1),
          ∫ ω, (∫ u in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)),
              |D n j ω - G' u ω|) ∂shigaCoinMeasure) +
        (∫ ω, (∫ u in (s : ℝ)..(((a + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|)
          ∂shigaCoinMeasure) +
        (∫ ω, (∫ u in (t : ℝ)..(((b_idx + 1 : ℕ) : ℝ) / (N : ℝ)), |G' u ω|)
          ∂shigaCoinMeasure) := by
        rw [integral_add hint_sum_bd1 hint_bd2, integral_add hint_sum hint_bd1,
          integral_finsetSum _ hint_cell]
    _ ≤ (T : ℝ) * ε₁ + δ * CG + δ * CG :=
        add_le_add (add_le_add hsum_le (hbd_bound s.2 hsa ha1_le hsa_diff))
          (hbd_bound t.2 htb hb1_leR htb_diff)
    _ < ε := by linarith

/-- Helper: convert uniform `L²` step-wise proximity into uniform `L¹` proximity via
`|a| ≤ (2 c)⁻¹ a² + c / 2`. -/
lemma l1_prox_of_l2_prox
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ) (T : ℕ)
    {G : ℕ → ℝ≥0 → ShigaCoin → ℝ} {D : ℕ → ℕ → ShigaCoin → ℝ}
    (hint : ∀ n, ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
        Integrable (fun ω ↦ |D n j ω - G n u ω|) shigaCoinMeasure ∧
        Integrable (fun ω ↦ (D n j ω - G n u ω) ^ 2) shigaCoinMeasure)
    (hL2 : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, (D n j ω - G n u ω) ^ 2 ∂shigaCoinMeasure ≤ ε) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, |D n j ω - G n u ω| ∂shigaCoinMeasure ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hL2 (ε ^ 2) (by positivity)
  refine ⟨N₀, fun n hn j hj u hu hdist ↦ ?_⟩
  obtain ⟨hI1, hI2⟩ := hint n j hj u hu
  calc ∫ ω, |D n j ω - G n u ω| ∂shigaCoinMeasure
      ≤ ∫ ω, ((2 * ε)⁻¹ * (D n j ω - G n u ω) ^ 2 + ε / 2) ∂shigaCoinMeasure := by
        refine integral_mono hI1 ((hI2.const_mul _).add (integrable_const _)) fun ω ↦ ?_
        simpa [mul_one, one_pow] using
          abs_mul_le_weighted_sq (a := D n j ω - G n u ω) (b := 1) hε
    _ = (2 * ε)⁻¹ * (∫ ω, (D n j ω - G n u ω) ^ 2 ∂shigaCoinMeasure) + ε / 2 := by
        rw [integral_add (hI2.const_mul _) (integrable_const _),
          integral_const_mul, integral_const]; simp [Measure.real]
    _ ≤ (2 * ε)⁻¹ * (ε ^ 2) + ε / 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hN₀ n hn j hj u hu hdist) (by positivity)) le_rfl
    _ = ε := by field_simp [hε.ne']; ring

/-- Helper: convert uniform `L²` step-wise proximity plus uniform `L²` bounds into uniform
`L¹` proximity for squares `D² - G²`. -/
lemma l1_sq_prox_of_l2_prox
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (M_h : ℝ) (T : ℕ)
    {G : ℕ → ℝ≥0 → ShigaCoin → ℝ} {D : ℕ → ℕ → ShigaCoin → ℝ}
    (hint : ∀ n, ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
        Integrable (fun ω ↦ |(D n j ω) ^ 2 - (G n u ω) ^ 2|) shigaCoinMeasure ∧
        Integrable (fun ω ↦ (D n j ω - G n u ω) ^ 2) shigaCoinMeasure ∧
        Integrable (fun ω ↦ (D n j ω) ^ 2) shigaCoinMeasure ∧
        Integrable (fun ω ↦ (G n u ω) ^ 2) shigaCoinMeasure)
    {CM : ℝ} (hCM0 : 0 ≤ CM)
    (hD2 : ∀ n, ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∫ ω, (D n j ω) ^ 2 ∂shigaCoinMeasure ≤ CM)
    (hG2 : ∀ n, ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      ∫ ω, (G n u ω) ^ 2 ∂shigaCoinMeasure ≤ CM)
    (hL2 : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, (D n j ω - G n u ω) ^ 2 ∂shigaCoinMeasure ≤ ε) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, |(D n j ω) ^ 2 - (G n u ω) ^ 2| ∂shigaCoinMeasure ≤ ε := by
  intro ε hε
  set c : ℝ := ε / (4 * (CM + 1))
  have hc : 0 < c := by positivity
  obtain ⟨N₀, hN₀⟩ := hL2 (c * ε) (by positivity)
  refine ⟨N₀, fun n hn j hj u hu hdist ↦ ?_⟩
  obtain ⟨hI1, hI2, hID, hIG⟩ := hint n j hj u hu
  have hIDG : Integrable (fun ω ↦ (D n j ω) ^ 2 + (G n u ω) ^ 2) shigaCoinMeasure :=
    hID.add hIG
  calc ∫ ω, |(D n j ω) ^ 2 - (G n u ω) ^ 2| ∂shigaCoinMeasure
      ≤ ∫ ω, ((2 * c)⁻¹ * (D n j ω - G n u ω) ^ 2 +
          c * ((D n j ω) ^ 2 + (G n u ω) ^ 2)) ∂shigaCoinMeasure := by
        refine integral_mono hI1 ((hI2.const_mul _).add (hIDG.const_mul _)) fun ω ↦ ?_
        have h1 := abs_mul_le_weighted_sq (a := D n j ω - G n u ω) (b := D n j ω + G n u ω) hc
        have hfac : (D n j ω) ^ 2 - (G n u ω) ^ 2 =
            (D n j ω - G n u ω) * (D n j ω + G n u ω) := by ring
        have hsq : (D n j ω + G n u ω) ^ 2 ≤ 2 * ((D n j ω) ^ 2 + (G n u ω) ^ 2) := by
          nlinarith [sq_nonneg (D n j ω - G n u ω)]
        rw [hfac]
        linarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ c / 2)]
    _ = (2 * c)⁻¹ * (∫ ω, (D n j ω - G n u ω) ^ 2 ∂shigaCoinMeasure) +
          c * ((∫ ω, (D n j ω) ^ 2 ∂shigaCoinMeasure) +
            (∫ ω, (G n u ω) ^ 2 ∂shigaCoinMeasure)) := by
        rw [integral_add (hI2.const_mul _) (hIDG.const_mul _),
          integral_const_mul, integral_const_mul, integral_add hID hIG]
    _ ≤ (2 * c)⁻¹ * (c * ε) + c * (CM + CM) :=
        add_le_add (mul_le_mul_of_nonneg_left (hN₀ n hn j hj u hu hdist) (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add (hD2 n j hj) (hG2 n u hu)) hc.le)
    _ ≤ ε / 2 + ε / 2 := by
        have h1 : (2 * c)⁻¹ * (c * ε) = ε / 2 := by field_simp [hc.ne']
        have h2 : c * (CM + CM) ≤ ε / 2 := by
          dsimp only [c]
          have hpos : (0 : ℝ) < 4 * (CM + 1) := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
          nlinarith
        linarith
    _ = ε := by ring

/-- Uniform `L²` norm bound `∫ (shigaBasisClamp b n k y) ^ 2 ≤ 3`. -/
lemma integral_sq_shigaBasisClamp_le_three
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (n k : ℕ) :
    ∫ y : ℝ, (shigaBasisClamp b n k y) ^ 2 ≤ 3 := by
  have hdiff_int : Integrable (fun y ↦ (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y) ^ 2)
      volume := ((memLp_shigaBasisClamp b n k).sub (Lp.memLp (b k))).integrable_sq
  have hbk_int : Integrable (fun y ↦ ((b k : ℝ → ℝ) y) ^ 2) volume :=
    (Lp.memLp (b k)).integrable_sq
  have hbk_sq : ∫ y : ℝ, ((b k : ℝ → ℝ) y) ^ 2 = 1 := by
    have h1 : ‖b k‖ ^ 2 = ∫ y : ℝ, ((b k : ℝ → ℝ) y) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    rw [← h1, b.orthonormal.1 k, one_pow]
  have hclamp_int : Integrable (fun y ↦ (shigaBasisClamp b n k y) ^ 2) volume :=
    (memLp_shigaBasisClamp b n k).integrable_sq
  calc ∫ y : ℝ, (shigaBasisClamp b n k y) ^ 2
      ≤ ∫ y : ℝ, (2 * ((b k : ℝ → ℝ) y) ^ 2 +
          2 * (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y) ^ 2) :=
        integral_mono hclamp_int ((hbk_int.const_mul 2).add (hdiff_int.const_mul 2)) fun y ↦ by
          nlinarith [sq_nonneg (shigaBasisClamp b n k y - 2 * (b k : ℝ → ℝ) y)]
    _ = 2 * (∫ y : ℝ, ((b k : ℝ → ℝ) y) ^ 2) +
          2 * (∫ y : ℝ, (shigaBasisClamp b n k y - (b k : ℝ → ℝ) y) ^ 2) := by
        rw [integral_add (hbk_int.const_mul 2) (hdiff_int.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * 1 + 2 * (2 : ℝ)⁻¹ ^ (n + k + 2) := by
        rw [hbk_sq]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (integral_sq_shigaBasisClamp_sub_le b n k) zero_le_two)
    _ ≤ 3 := by
        have hpow : (2 : ℝ)⁻¹ ^ (n + k + 2) ≤ (2 : ℝ)⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        norm_num at hpow; linarith

end RiemannTools

section StepwiseProximity

private lemma abs_le_mul_exp_of_tem {u₀ : ℝ → ℝ} {lam C : ℝ}
    (hC : ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C) (x : ℝ) :
    |u₀ x| ≤ C * exp (lam * |x|) := by
  have h1 := hC x
  have h2 : exp (-lam * |x|) = (exp (lam * |x|))⁻¹ := by rw [neg_mul, exp_neg]
  rw [h2, mul_inv_le_iff₀ (exp_pos _)] at h1
  exact h1

/-- Simultaneous finite-prefix representative `ω_rep` for `shigaCanU`, `shigaInterpZ`, and
`shigaDiscU` on time horizon `[0, T + 1]`. -/
lemma shigaCanU_shigaDiscU_prefix
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n T : ℕ) :
    ∃ ω_rep : (Fin (((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) → Bool) →
        ShigaCoin,
      (∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) → ∀ ω x,
        shigaCanU γ u₀ b h M_h n u ω x =
          shigaCanU γ u₀ b h M_h n u
            (ω_rep (shigaCoinPrefix (n + 1)
              (((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) ω)) x) ∧
      (∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) → ∀ ω x,
        shigaInterpZ γ u₀ b h M_h n u ω x =
          shigaInterpZ γ u₀ b h M_h n u
            (ω_rep (shigaCoinPrefix (n + 1)
              (((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) ω)) x) ∧
      (∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n, ∀ ω x,
        shigaDiscU γ u₀ b h M_h n j ω x =
          shigaDiscU γ u₀ b h M_h n j
            (ω_rep (shigaCoinPrefix (n + 1)
              (((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) ω)) x) := by
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  choose ω_rep hω_rep using fun v : Fin r → Bool ↦ shigaCoinPrefix_surjective (n + 1) r v
  obtain ⟨ΨC, hΨC⟩ :=
    shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n (T + 1)
  obtain ⟨ΨI, hΨI⟩ := shigaInterpU_family_factors_prefix γ u₀ b h M_h n (T + 1)
  obtain ⟨ΦD, hΦD⟩ :=
    shigaDiscU_family_factors_prefix γ u₀ b h M_h n ((T + 1) * shigaStepsPerUnit b M_h n + 1)
  refine ⟨ω_rep, ?_, ?_, ?_⟩
  · intro u hu ω x
    have hu' : (u : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast hu
    rw [hΨC u hu' ω x, hΨC u hu' (ω_rep (shigaCoinPrefix (n + 1) r ω)) x, hω_rep]
  · intro u hu ω x
    have hu' : (u : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast hu
    have h1 := shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n u ω x
    have h2 := shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n u
      (ω_rep (shigaCoinPrefix (n + 1) r ω)) x
    have h3 : shigaInterpU γ u₀ b h M_h n u ω x =
        shigaInterpU γ u₀ b h M_h n u (ω_rep (shigaCoinPrefix (n + 1) r ω)) x := by
      rw [hΨI u hu' ω x, hΨI u hu' (ω_rep (shigaCoinPrefix (n + 1) r ω)) x, hω_rep]
    linarith
  · intro j hj ω x
    have hj1 : j ≤ (T + 1) * shigaStepsPerUnit b M_h n + 1 := Nat.le_succ_of_le hj
    rw [hΦD j hj1 ω x, hΦD j hj1 (ω_rep (shigaCoinPrefix (n + 1) r ω)) x, hω_rep]

/-- Uniform `L²` proximity between `shigaCanU ... u ω x` and `shigaDiscU ... j ω x` for
`|u - j * δ_n| ≤ δ_n` and `|x| ≤ R`. -/
lemma tendsto_sup_integral_sq_shigaCanU_sub_shigaDiscU
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    (T : ℕ) (R : ℝ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
      ∀ x : ℝ, |x| ≤ R →
        ∫ ω, (shigaCanU γ u₀ b h M_h n u ω x -
          shigaDiscU γ u₀ b h M_h n j ω x) ^ 2 ∂shigaCoinMeasure ≤ ε := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hu₀_tem (1 / 8) (by norm_num)
  have hC₀0 : 0 ≤ C₀ := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC₀ 0)
  have hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp ((1 / 8 : ℝ) * |x|) :=
    abs_le_mul_exp_of_tem hC₀
  obtain ⟨C_inc, hCinc0, hCinc⟩ :=
    shigaInterpZ_increment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn (by norm_num : (0 : ℝ) < 1 / 8)
      hC₀0 hu₀_exp b hh_meas hh_summ hh_sum (T + 1)
  set R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  intro ε hε
  set sε : ℝ := √(ε / 9)
  have hsε : 0 < sε := Real.sqrt_pos.2 (by positivity)
  have hK_comp : IsCompact (Set.Icc (0 : ℝ≥0) ⟨(T + 1 : ℝ), by positivity⟩ ×ˢ
      Set.Icc (-R') R') := isCompact_Icc.prod isCompact_Icc
  have hflow_uc := hK_comp.uniformContinuousOn_of_continuous
    (continuous_shigaHeatFlow_of_tempered hu₀_cont hChalf).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hflow_uc
  obtain ⟨η, hη, hη_uc⟩ := hflow_uc sε hsε
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, 1 / ((N₁ : ℝ) + 1) < η := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (η⁻¹)
    refine ⟨N₁, ?_⟩
    rw [one_div, inv_lt_iff_one_lt_mul₀ (by positivity)]
    have h1 : 1 < η * ((N₁ : ℝ) + 1) := by
      have := (inv_lt_iff_one_lt_mul₀ hη).1 (lt_trans hN₁ (lt_add_one _))
      linarith
    linarith
  obtain ⟨N₂, hN₂⟩ :=
    shigaInterpInit_tendsto_uniform hu₀_cont hChalf b M_h (T + 1) (R := R') hsε
  set c : ℝ := √(ε / 18)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  set K_inc : ℝ := (c ^ 24)⁻¹ * C_inc * (2 * exp (26 * (1 / 8 : ℝ) * R'))
  have hKinc0 : 0 ≤ K_inc := by positivity
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, K_inc * (1 / ((N₃ : ℝ) + 1)) ≤ ε / 18 := by
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (18 * K_inc / ε)
    refine ⟨N₃, ?_⟩
    have hpos : (0 : ℝ) < (N₃ : ℝ) + 1 := by positivity
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have h1 : 18 * K_inc < ((N₃ : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).1 (lt_trans hN₃ (lt_add_one _))
    linarith
  refine ⟨max N₁ (max N₂ N₃), fun n hn j hj u hu hdist x hx ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set N : ℕ := shigaStepsPerUnit b M_h n
  set δ : ℝ := shigaStepSize b M_h n
  have hNpos : 0 < N := shigaStepsPerUnit_pos b M_h n
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  have hδinv : δ ≤ 1 / ((n : ℝ) + 1) := shigaStepSize_le_inv b M_h n
  set u_j : ℝ≥0 := shigaGridTime b M_h n j
  have huj_coe : (u_j : ℝ) = (j : ℝ) * δ := coe_shigaGridTime b M_h n j
  have huj_le : (u_j : ℝ) ≤ (T + 1 : ℝ) := by
    rw [huj_coe]; dsimp only [δ]
    rw [shigaStepSize_eq_inv, ← div_eq_mul_inv, div_le_iff₀ hNposR]
    exact_mod_cast hj
  have hxR' : |x| ≤ R' := hx.trans (le_max_left R 0)
  have hxIcc : x ∈ Set.Icc (-R') R' := abs_le.1 hxR'
  have hterm1 : (shigaHeatFlow (u : ℝ) u₀ x -
      shigaHeatFlow (u_j : ℝ) u₀ x) ^ 2 ≤ ε / 9 := by
    have hpu : (u, x) ∈
        Set.Icc (0 : ℝ≥0) ⟨(T + 1 : ℝ), by positivity⟩ ×ˢ Set.Icc (-R') R' :=
      ⟨⟨bot_le, hu⟩, hxIcc⟩
    have hpj : (u_j, x) ∈
        Set.Icc (0 : ℝ≥0) ⟨(T + 1 : ℝ), by positivity⟩ ×ˢ Set.Icc (-R') R' :=
      ⟨⟨bot_le, huj_le⟩, hxIcc⟩
    have hdist_p : dist (u, x) (u_j, x) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, NNReal.dist_eq, huj_coe]
      calc |(u : ℝ) - (j : ℝ) * δ| ≤ δ := hdist
        _ ≤ 1 / ((n : ℝ) + 1) := hδinv
        _ ≤ 1 / ((N₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn1)
        _ < η := hN₁
    have hlt := hη_uc (u, x) hpu (u_j, x) hpj hdist_p
    rw [Real.dist_eq] at hlt
    calc (shigaHeatFlow (u : ℝ) u₀ x - shigaHeatFlow (u_j : ℝ) u₀ x) ^ 2
        = |shigaHeatFlow (u : ℝ) u₀ x - shigaHeatFlow (u_j : ℝ) u₀ x| ^ 2 := (sq_abs _).symm
      _ ≤ sε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      _ = ε / 9 := Real.sq_sqrt (by positivity)
  have hterm2 :
      (shigaHeatFlow (u_j : ℝ) u₀ x - shigaInterpInit u₀ b M_h n u_j x) ^ 2 ≤ ε / 9 := by
    have huj' : (u_j : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast huj_le
    have hlt := hN₂ n hn2 u_j huj' x hxR'
    calc (shigaHeatFlow (u_j : ℝ) u₀ x - shigaInterpInit u₀ b M_h n u_j x) ^ 2
        = |shigaInterpInit u₀ b M_h n u_j x - shigaHeatFlow (u_j : ℝ) u₀ x| ^ 2 := by
          rw [← sq_abs, abs_sub_comm]
      _ ≤ sε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      _ = ε / 9 := Real.sq_sqrt (by positivity)
  have hpt : ∀ ω, (shigaCanU γ u₀ b h M_h n u ω x -
        shigaDiscU γ u₀ b h M_h n j ω x) ^ 2 ≤
      3 * (ε / 9 + ε / 9 + c ^ 2 + (c ^ 24)⁻¹ *
        (shigaInterpZ γ u₀ b h M_h n u ω x -
          shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26) := by
    intro ω
    have hdisc_nn : 0 ≤ shigaDiscU γ u₀ b h M_h n j ω x :=
      shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω x
    have hdisc_eq : shigaDiscU γ u₀ b h M_h n j ω x =
        shigaInterpInit u₀ b M_h n u_j x + shigaInterpZ γ u₀ b h M_h n u_j ω x := by
      have hnode : shigaInterpU γ u₀ b h M_h n u_j ω x = shigaDiscU γ u₀ b h M_h n j ω x :=
        linInterpTime_node hNpos (fun m ↦ shigaDiscU γ u₀ b h M_h n m ω) j
          (shigaGridTime_coe_div b M_h n j) x
      rw [← hnode,
        shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n u_j ω x]
    set A : ℝ := shigaHeatFlow (u : ℝ) u₀ x + shigaInterpZ γ u₀ b h M_h n u ω x
    set B : ℝ := shigaInterpInit u₀ b M_h n u_j x + shigaInterpZ γ u₀ b h M_h n u_j ω x
    have hmax_sub : |max 0 A - max 0 B| ≤ |A - B| := by
      rcases le_total 0 A with hA | hA <;> rcases le_total 0 B with hB | hB <;>
        simp only [max_eq_right, max_eq_left, hA, hB, sub_zero, zero_sub, sub_self,
          abs_zero, abs_neg]
      · exact le_rfl
      · rw [abs_of_nonneg hA, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg hB, abs_of_nonpos (by linarith)]; linarith
      · exact abs_nonneg _
    have habs : |shigaCanU γ u₀ b h M_h n u ω x - shigaDiscU γ u₀ b h M_h n j ω x| ≤
        |shigaHeatFlow (u : ℝ) u₀ x - shigaHeatFlow (u_j : ℝ) u₀ x| +
        |shigaHeatFlow (u_j : ℝ) u₀ x - shigaInterpInit u₀ b M_h n u_j x| +
        |shigaInterpZ γ u₀ b h M_h n u ω x - shigaInterpZ γ u₀ b h M_h n u_j ω x| := by
      rw [shigaCanU_def, show shigaDiscU γ u₀ b h M_h n j ω x = max 0 B by
        rw [← hdisc_eq, max_eq_right hdisc_nn]]
      refine hmax_sub.trans ?_
      have hAB : A - B = (shigaHeatFlow (u : ℝ) u₀ x - shigaHeatFlow (u_j : ℝ) u₀ x) +
          (shigaHeatFlow (u_j : ℝ) u₀ x - shigaInterpInit u₀ b M_h n u_j x) +
          (shigaInterpZ γ u₀ b h M_h n u ω x - shigaInterpZ γ u₀ b h M_h n u_j ω x) := by
        dsimp only [A, B]; ring
      rw [hAB]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    set d1 : ℝ := |shigaHeatFlow (u : ℝ) u₀ x - shigaHeatFlow (u_j : ℝ) u₀ x|
    set d2 : ℝ := |shigaHeatFlow (u_j : ℝ) u₀ x - shigaInterpInit u₀ b M_h n u_j x|
    set d3 : ℝ :=
      |shigaInterpZ γ u₀ b h M_h n u ω x - shigaInterpZ γ u₀ b h M_h n u_j ω x|
    have hsq3 : (d1 + d2 + d3) ^ 2 ≤ 3 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2) := by
      nlinarith [sq_nonneg (d1 - d2), sq_nonneg (d2 - d3), sq_nonneg (d3 - d1)]
    have hd3 : d3 ^ 2 ≤ c ^ 2 + (c ^ 24)⁻¹ *
        (shigaInterpZ γ u₀ b h M_h n u ω x -
          shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26 := by
      have hd3_nn : 0 ≤ d3 := abs_nonneg _
      have hpow := pow_le_add_inv_pow_mul_pow hd3_nn hc (show 2 ≤ 26 by decide)
      have h26 : d3 ^ 26 =
          (shigaInterpZ γ u₀ b h M_h n u ω x -
            shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26 :=
        Even.pow_abs (by decide : Even 26) _
      simpa only [h26] using hpow
    have h1' : d1 ^ 2 ≤ ε / 9 := by dsimp only [d1]; rwa [sq_abs]
    have h2' : d2 ^ 2 ≤ ε / 9 := by dsimp only [d2]; rwa [sq_abs]
    calc (shigaCanU γ u₀ b h M_h n u ω x - shigaDiscU γ u₀ b h M_h n j ω x) ^ 2
        = |shigaCanU γ u₀ b h M_h n u ω x - shigaDiscU γ u₀ b h M_h n j ω x| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (d1 + d2 + d3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ 3 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2) := hsq3
      _ ≤ 3 * (ε / 9 + ε / 9 + (c ^ 2 + (c ^ 24)⁻¹ *
            (shigaInterpZ γ u₀ b h M_h n u ω x -
              shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26)) :=
          by linarith
      _ = 3 * (ε / 9 + ε / 9 + c ^ 2 + (c ^ 24)⁻¹ *
            (shigaInterpZ γ u₀ b h M_h n u ω x -
              shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26) :=
          by ring
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨ω_rep, hC_rep, hZ_rep, hD_rep⟩ :=
    shigaCanU_shigaDiscU_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hint_lhs : Integrable (fun ω ↦ (shigaCanU γ u₀ b h M_h n u ω x -
      shigaDiscU γ u₀ b h M_h n j ω x) ^ 2) shigaCoinMeasure := by
    have heq : (fun ω ↦ (shigaCanU γ u₀ b h M_h n u ω x -
          shigaDiscU γ u₀ b h M_h n j ω x) ^ 2) =
        fun ω ↦ (shigaCanU γ u₀ b h M_h n u (ω_rep (shigaCoinPrefix (n + 1) r ω)) x -
          shigaDiscU γ u₀ b h M_h n j (ω_rep (shigaCoinPrefix (n + 1) r ω)) x) ^ 2 :=
      funext fun ω ↦ by rw [hC_rep u hu ω x, hD_rep j hj ω x]
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ (shigaCanU γ u₀ b h M_h n u (ω_rep v) x -
        shigaDiscU γ u₀ b h M_h n j (ω_rep v) x) ^ 2)
  have hint_Z26 : Integrable (fun ω ↦ (shigaInterpZ γ u₀ b h M_h n u ω x -
      shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26) shigaCoinMeasure := by
    have heq : (fun ω ↦ (shigaInterpZ γ u₀ b h M_h n u ω x -
          shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26) =
        fun ω ↦ (shigaInterpZ γ u₀ b h M_h n u (ω_rep (shigaCoinPrefix (n + 1) r ω)) x -
          shigaInterpZ γ u₀ b h M_h n u_j (ω_rep (shigaCoinPrefix (n + 1) r ω)) x) ^ 26 :=
      funext fun ω ↦ by rw [hZ_rep u hu ω x, hZ_rep u_j huj_le ω x]
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ (shigaInterpZ γ u₀ b h M_h n u (ω_rep v) x -
        shigaInterpZ γ u₀ b h M_h n u_j (ω_rep v) x) ^ 26)
  have hZ_bound : (c ^ 24)⁻¹ * ∫ ω, (shigaInterpZ γ u₀ b h M_h n u ω x -
      shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26 ∂shigaCoinMeasure ≤ ε / 18 := by
    have h1 := hCinc n u u_j (by exact_mod_cast hu) (by exact_mod_cast huj_le) x x
    rw [sub_self, abs_zero, zero_pow (by decide : 6 ≠ 0), add_zero] at h1
    have hdist3 : |(u : ℝ) - (u_j : ℝ)| ^ 3 ≤ 1 / ((N₃ : ℝ) + 1) := by
      have hle : |(u : ℝ) - (u_j : ℝ)| ≤ δ := by rwa [huj_coe]
      calc |(u : ℝ) - (u_j : ℝ)| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hle 3
        _ ≤ δ := by nlinarith [sq_nonneg δ]
        _ ≤ 1 / ((n : ℝ) + 1) := hδinv
        _ ≤ 1 / ((N₃ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn3)
    have hexp_le : exp (26 * (1 / 8 : ℝ) * |x|) + exp (26 * (1 / 8 : ℝ) * |x|) ≤
        2 * exp (26 * (1 / 8 : ℝ) * R') := by
      have h2 : exp (26 * (1 / 8 : ℝ) * |x|) ≤ exp (26 * (1 / 8 : ℝ) * R') :=
        Real.exp_le_exp.2 (by linarith)
      linarith
    calc (c ^ 24)⁻¹ * ∫ ω, (shigaInterpZ γ u₀ b h M_h n u ω x -
            shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26 ∂shigaCoinMeasure
        ≤ (c ^ 24)⁻¹ * (C_inc * |(u : ℝ) - (u_j : ℝ)| ^ 3 *
            (exp (26 * (1 / 8 : ℝ) * |x|) + exp (26 * (1 / 8 : ℝ) * |x|))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (c ^ 24)⁻¹ * (C_inc * (1 / ((N₃ : ℝ) + 1)) *
            (2 * exp (26 * (1 / 8 : ℝ) * R'))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hdist3 hCinc0) hexp_le
            (by positivity) (by positivity)
      _ = K_inc * (1 / ((N₃ : ℝ) + 1)) := by dsimp only [K_inc]; ring
      _ ≤ ε / 18 := hN₃
  have hcsq : c ^ 2 = ε / 18 := Real.sq_sqrt (by positivity)
  calc ∫ ω, (shigaCanU γ u₀ b h M_h n u ω x -
          shigaDiscU γ u₀ b h M_h n j ω x) ^ 2 ∂shigaCoinMeasure
      ≤ ∫ ω, (3 * (ε / 9 + ε / 9 + c ^ 2 + (c ^ 24)⁻¹ *
            (shigaInterpZ γ u₀ b h M_h n u ω x -
              shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26)) ∂shigaCoinMeasure :=
        integral_mono hint_lhs
          (((integrable_const _).add (hint_Z26.const_mul _)).const_mul 3) hpt
    _ = 3 * (ε / 9 + ε / 9 + c ^ 2 + (c ^ 24)⁻¹ *
          ∫ ω, (shigaInterpZ γ u₀ b h M_h n u ω x -
              shigaInterpZ γ u₀ b h M_h n u_j ω x) ^ 26 ∂shigaCoinMeasure) := by
        rw [integral_const_mul, integral_add (integrable_const _) (hint_Z26.const_mul _),
          integral_const, integral_const_mul]; simp [Measure.real]
    _ ≤ ε := by linarith

/-- Weighted spatial Fubini transfer for `E[∫ (shigaCanU - shigaDiscU)^2 * w]`. -/
lemma integral_sq_shigaCanU_sub_shigaDiscU_mul_le
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ y, 0 ≤ w y)
    {R : ℝ} (hR : ∀ y, R < |y| → w y = 0) (hw_int : Integrable w volume)
    {T n j : ℕ} (hj : j ≤ (T + 1) * shigaStepsPerUnit b M_h n)
    {u : ℝ≥0} (hu : (u : ℝ) ≤ (T + 1 : ℝ))
    {ε : ℝ} (hε : ∀ y : ℝ, |y| ≤ R →
      ∫ ω, (shigaCanU γ u₀ b h M_h n u ω y -
        shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure ≤ ε) :
    ∫ ω, (∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
        shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * w y) ∂shigaCoinMeasure ≤
      ε * ∫ y : ℝ, w y := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨ω_rep, hC_rep, _, hD_rep⟩ :=
    shigaCanU_shigaDiscU_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  let F : (Fin r → Bool) → ℝ → ℝ := fun v y ↦
    (shigaCanU γ u₀ b h M_h n u (ω_rep v) y -
      shigaDiscU γ u₀ b h M_h n j (ω_rep v) y) ^ 2 * w y
  have hF_int : ∀ v, Integrable (F v) volume := fun v ↦ by
    have hcont : Continuous (fun y : ℝ ↦
        (shigaCanU γ u₀ b h M_h n u (ω_rep v) y -
          shigaDiscU γ u₀ b h M_h n j (ω_rep v) y) ^ 2) :=
      (((continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n (ω_rep v)).comp
          (continuous_const.prodMk continuous_id)).sub
        (continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j
          (ω_rep v))).pow 2
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc (a := -(max R 0)) (b := max R 0)).exists_bound_of_continuousOn
        hcont.continuousOn
    refine (hw_int.const_mul (max M 0)).mono'
      (hcont.aestronglyMeasurable.mul hw_meas.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    by_cases hy : |y| ≤ R
    · have hyIcc : y ∈ Set.Icc (-(max R 0)) (max R 0) := abs_le.1 (hy.trans (le_max_left R 0))
      have h1 := hM y hyIcc
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn y))]
      exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left M 0)) (hw_nn y)
    · have hw0 : w y = 0 := hR y (lt_of_not_ge hy)
      simp [F, hw0]
  have hrew : (fun ω ↦ ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
        shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * w y) =
      fun ω ↦ ∫ y : ℝ, F (shigaCoinPrefix (n + 1) r ω) y := by
    ext ω; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [F]; rw [hC_rep u hu ω y, hD_rep j hj ω y]
  rw [hrew, integral_shigaCoin_integral_swap_gen volume (n + 1) r F hF_int]
  have hint_inner : Integrable (fun y : ℝ ↦
      ∫ ω, F (shigaCoinPrefix (n + 1) r ω) y ∂shigaCoinMeasure) volume := by
    have heq : (fun y : ℝ ↦ ∫ ω, F (shigaCoinPrefix (n + 1) r ω) y ∂shigaCoinMeasure) =
        fun y ↦ ∑ v : Fin r → Bool,
          (shigaCoinMeasure (shigaCoinPrefix (n + 1) r ⁻¹' {v})).toReal * F v y := by
      ext y; exact integral_comp_shigaCoinPrefix (n + 1) r (fun v ↦ F v y)
    rw [heq]
    exact integrable_finsetSum Finset.univ fun v _ ↦ (hF_int v).const_mul _
  calc ∫ y : ℝ, (∫ ω, F (shigaCoinPrefix (n + 1) r ω) y ∂shigaCoinMeasure)
      ≤ ∫ y : ℝ, ε * w y := by
        refine integral_mono hint_inner (hw_int.const_mul ε) fun y ↦ ?_
        have heq_y : (fun ω ↦ F (shigaCoinPrefix (n + 1) r ω) y) =
            fun ω ↦ (shigaCanU γ u₀ b h M_h n u ω y -
              shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * w y := by
          ext ω; dsimp only [F]; rw [← hC_rep u hu ω y, ← hD_rep j hj ω y]
        rw [heq_y, integral_mul_const]
        by_cases hy : |y| ≤ R
        · exact mul_le_mul_of_nonneg_right (hε y hy) (hw_nn y)
        · simp [hR y (lt_of_not_ge hy)]
    _ = ε * ∫ y : ℝ, w y := integral_const_mul ε w

/-- Deterministic spatial upper bound for `shigaDiscU ... n j ω y` for fixed `n, j`. -/
lemma exists_shigaDiscU_le
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n j : ℕ) :
    ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ ω y, shigaDiscU γ u₀ b h M_h n j ω y ≤ Mj := by
  obtain ⟨M₀, hM₀⟩ :=
    (continuous_shigaInitCutoff hu₀_cont n).bounded_above_of_compact_support
      (hasCompactSupport_shigaInitCutoff u₀ n)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hM₀_le : ∀ y, shigaInitCutoff u₀ n y ≤ M₀ := fun y ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ y)
  exact ⟨(3 / 2 : ℝ) ^ j * M₀, by positivity,
    fun ω y ↦ shigaDiscU_le_pow (γ := γ) hu₀_nn b hh_bdd n hM₀_le j ω y⟩

/-- Uniform `L¹` proximity for the weighted `γ`-power difference
`∫ y, ((shigaDiscU ... j ω y) ^ γ - (shigaCanU ... u ω y) ^ γ) ^ 2 * (φ y) ^ 2`. -/
lemma tendsto_sup_integral_rpow_sub_rpow_sq_mul_sq
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (T : ℕ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ j ≤ (T + 1) * shigaStepsPerUnit b M_h n,
      ∀ u : ℝ≥0, (u : ℝ) ≤ (T + 1 : ℝ) →
      |(u : ℝ) - (j : ℝ) * shigaStepSize b M_h n| ≤ shigaStepSize b M_h n →
        ∫ ω, (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
            (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2)
          ∂shigaCoinMeasure ≤ ε := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hsupp.isBounded
  have hφR : ∀ y, R < |y| → (φ y) ^ 2 = 0 := fun y hy ↦ by
    have h0 : φ y = 0 := by
      by_contra hne
      have hb := hR (subset_tsupport _ (Function.mem_support.2 hne))
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      linarith
    simp [h0]
  have hφ2_supp : HasCompactSupport (fun y : ℝ ↦ (φ y) ^ 2) :=
    hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0))
  have hφ2_int : Integrable (fun y : ℝ ↦ (φ y) ^ 2) volume :=
    (hφ.pow 2).integrable_of_hasCompactSupport hφ2_supp
  set Iφ : ℝ := ∫ y : ℝ, (φ y) ^ 2
  have hIφ0 : 0 ≤ Iφ := integral_nonneg fun _ ↦ sq_nonneg _
  intro ε hε
  set η : ℝ := min 1 (ε / (2 * (Iφ + 1)))
  have hη0 : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηI : η * Iφ ≤ ε / 2 := by
    have h1 : η ≤ ε / (2 * (Iφ + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < 2 * (Iφ + 1) := by positivity
    calc η * Iφ ≤ (ε / (2 * (Iφ + 1))) * Iφ := mul_le_mul_of_nonneg_right h1 hIφ0
      _ ≤ (ε / (2 * (Iφ + 1))) * (Iφ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hpos.ne']
  set εU : ℝ := η * ε / (2 * (Iφ + 1))
  have hεU : 0 < εU := by positivity
  obtain ⟨N₀, hN₀⟩ :=
    tendsto_sup_integral_sq_shigaCanU_sub_shigaDiscU hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum T R εU hεU
  refine ⟨N₀, fun n hn j hj u hu hdist ↦ ?_⟩
  set r : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨ω_rep, hC_rep, _, hD_rep⟩ :=
    shigaCanU_shigaDiscU_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hint_lhs : Integrable (fun ω ↦ ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
      (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) shigaCoinMeasure := by
    have heq : (fun ω ↦ ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) =
        fun ω ↦ ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j
            (ω_rep (shigaCoinPrefix (n + 1) r ω)) y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u
            (ω_rep (shigaCoinPrefix (n + 1) r ω)) y) ^ γ) ^ 2 * (φ y) ^ 2 :=
      funext fun ω ↦ integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [hC_rep u hu ω y, hD_rep j hj ω y])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j (ω_rep v) y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u (ω_rep v) y) ^ γ) ^ 2 * (φ y) ^ 2)
  have hint_sq : Integrable (fun ω ↦ ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
      shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2) shigaCoinMeasure := by
    have heq : (fun ω ↦ ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
          shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2) =
        fun ω ↦ ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u
            (ω_rep (shigaCoinPrefix (n + 1) r ω)) y -
          shigaDiscU γ u₀ b h M_h n j
            (ω_rep (shigaCoinPrefix (n + 1) r ω)) y) ^ 2 * (φ y) ^ 2 :=
      funext fun ω ↦ integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [hC_rep u hu ω y, hD_rep j hj ω y])
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u (ω_rep v) y -
        shigaDiscU γ u₀ b h M_h n j (ω_rep v) y) ^ 2 * (φ y) ^ 2)
  have hpt : ∀ ω, ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2 ≤
      η * Iφ + η⁻¹ * ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
        shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2 := fun ω ↦ by
    have hcontU : Continuous (fun y : ℝ ↦ shigaCanU γ u₀ b h M_h n u ω y) :=
      (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω).comp
        (continuous_const.prodMk continuous_id)
    have hcontD : Continuous (fun y : ℝ ↦ shigaDiscU γ u₀ b h M_h n j ω y) :=
      continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
    have hcont1 : Continuous (fun y : ℝ ↦ ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) :=
      (((hcontD.rpow_const fun _ ↦ Or.inr (by linarith)).sub
        (hcontU.rpow_const fun _ ↦ Or.inr (by linarith))).pow 2).mul (hφ.pow 2)
    have hint1 : Integrable (fun y : ℝ ↦ ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
        (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) volume :=
      hcont1.integrable_of_hasCompactSupport hφ2_supp.mul_left
    have hint2 : Integrable (fun y : ℝ ↦ (shigaCanU γ u₀ b h M_h n u ω y -
        shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2) volume :=
      (((hcontU.sub hcontD).pow 2).mul (hφ.pow 2)).integrable_of_hasCompactSupport
        hφ2_supp.mul_left
    calc ∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
            (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2
        ≤ ∫ y : ℝ, (η * (φ y) ^ 2 + η⁻¹ * ((shigaCanU γ u₀ b h M_h n u ω y -
            shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2)) := by
          refine integral_mono hint1
            ((hφ2_int.const_mul η).add (hint2.const_mul η⁻¹)) fun y ↦ ?_
          have hd_nn : 0 ≤ shigaDiscU γ u₀ b h M_h n j ω y :=
            shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω y
          have hu_nn : 0 ≤ shigaCanU γ u₀ b h M_h n u ω y :=
            shigaCanU_nonneg γ u₀ b h M_h n u ω y
          have h1 : |(shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
              (shigaCanU γ u₀ b h M_h n u ω y) ^ γ| ≤
              |shigaDiscU γ u₀ b h M_h n j ω y - shigaCanU γ u₀ b h M_h n u ω y| ^ γ :=
            abs_rpow_sub_rpow_le (by linarith) hγ₂.le hd_nn hu_nn
          have h2 : ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
              (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 ≤
              |shigaCanU γ u₀ b h M_h n u ω y -
                shigaDiscU γ u₀ b h M_h n j ω y| ^ (2 * γ) := by
            rw [← sq_abs, abs_sub_comm (shigaCanU γ u₀ b h M_h n u ω y)]
            calc |(shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
                    (shigaCanU γ u₀ b h M_h n u ω y) ^ γ| ^ 2
                ≤ (|shigaDiscU γ u₀ b h M_h n j ω y -
                    shigaCanU γ u₀ b h M_h n u ω y| ^ γ) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ = |shigaDiscU γ u₀ b h M_h n j ω y -
                    shigaCanU γ u₀ b h M_h n u ω y| ^ (2 * γ) := by
                  rw [← rpow_natCast, ← rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_comm γ 2]
          have h3 := rpow_two_mul_le_add_inv_mul_sq hγ₁ hγ₂ (abs_nonneg
            (shigaCanU γ u₀ b h M_h n u ω y - shigaDiscU γ u₀ b h M_h n j ω y)) hη0 hη1
          rw [sq_abs] at h3
          have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) (sq_nonneg (φ y))
          linarith
      _ = η * Iφ + η⁻¹ * ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
            shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2 := by
          rw [integral_add (hφ2_int.const_mul η) (hint2.const_mul η⁻¹),
            integral_const_mul, integral_const_mul]
  have hfub := integral_sq_shigaCanU_sub_shigaDiscU_mul_le (γ := γ) hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_bdd (hφ.pow 2).measurable (fun _ ↦ sq_nonneg _) hφR hφ2_int hj hu
    (fun y hy ↦ hN₀ n hn j hj u hu hdist y hy)
  have h2nd : η⁻¹ * (εU * Iφ) ≤ ε / 2 := by
    dsimp only [εU]
    have hpos : (0 : ℝ) < 2 * (Iφ + 1) := by positivity
    calc η⁻¹ * (η * ε / (2 * (Iφ + 1)) * Iφ)
        = (ε / (2 * (Iφ + 1))) * Iφ := by field_simp [hη0.ne', hpos.ne']
      _ ≤ (ε / (2 * (Iφ + 1))) * (Iφ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hpos.ne']
  calc ∫ ω, (∫ y : ℝ, ((shigaDiscU γ u₀ b h M_h n j ω y) ^ γ -
          (shigaCanU γ u₀ b h M_h n u ω y) ^ γ) ^ 2 * (φ y) ^ 2) ∂shigaCoinMeasure
      ≤ ∫ ω, (η * Iφ + η⁻¹ * ∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
          shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2) ∂shigaCoinMeasure :=
        integral_mono hint_lhs ((integrable_const _).add (hint_sq.const_mul _)) hpt
    _ = η * Iφ + η⁻¹ * ∫ ω, (∫ y : ℝ, (shigaCanU γ u₀ b h M_h n u ω y -
          shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * (φ y) ^ 2) ∂shigaCoinMeasure := by
        rw [integral_add (integrable_const _) (hint_sq.const_mul _),
          integral_const, integral_const_mul]; simp [Measure.real]
    _ ≤ η * Iφ + η⁻¹ * (εU * Iφ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hfub (by positivity))
    _ ≤ ε := by linarith

end StepwiseProximity

end ProbabilityTheory.Shiga

module

public import Mathlib.Analysis.ODE.Basic
public import PaperLib.Dynamics.Melnikov.SaddleDichotomy
public import PaperLib.Dynamics.Melnikov.SaddleBranch
public import PaperLib.Dynamics.Melnikov.EnergySplitting

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connecting-Orbit Melnikov Bifurcation, Uniqueness, and Concrete Witness

This module extends the planar homoclinic Melnikov theorem
(`PaperLib.Dynamics.Melnikov.PlanarMelnikov`) to general connecting orbits (both homoclinic
`z_minus = z_plus` and heteroclinic `z_minus ≠ z_plus` satisfying
`planarEnergy f z_minus (z_plus, 0) = 0`), proves local uniqueness of the bifurcation parameter
`c ε` and connecting orbit `γ_conn ε` via the parameter-Lipschitz energy splitting estimate
(`Dynamics.energyGap_param_lipschitz_estimate`), and provides a concrete non-trivial witness
`Dynamics.tanhConnectingWitness` on `z'' = 2 z^3 - 2 z` with `Γ(t) = (tanh t, sech² t)`.

## Main declarations

* `Dynamics.exists_unperturbedConnecting_decay`: bilateral exponential decay of any connecting
  orbit `Γ` between two hyperbolic saddles `(z_minus, 0)` and `(z_plus, 0)`.
* `Dynamics.existsUnique_perturbedConnecting_of_simpleZero`: existence, `O(ε)` parameter shift
  `|c ε - c₀| ≤ C_param * ε`, `O(ε)` orbit approximation, bilateral exponential decay, and local
  uniqueness of `(c ε, γ_conn ε)` in a neighborhood of `c₀` and a uniform tube around `Γ`.
* `Dynamics.existsUnique_perturbedConnecting_of_strictDeriv`: strict-derivative specialization
  deducing the uniform slope bound from `HasStrictDerivAt (melnikovIntegral Γ g) d c₀` (`d ≠ 0`).
* `Dynamics.tanhConnectingWitness`: concrete heteroclinic witness inhabiting the theorem.

## References

* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Springer, 1983, §4.5.
* C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Springer, 2006, Ch. 4.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Dynamics

section ConnectingBifurcation

/-- Any unperturbed connecting orbit `Γ` from `(z_minus, 0)` (at `atBot`) to `(z_plus, 0)` (at
`atTop`) between two hyperbolic saddles decays exponentially at rates `ω_minus / 2` and
`ω_plus / 2`. -/
theorem exists_unperturbedConnecting_decay
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_minus ω_minus z_plus ω_plus : ℝ}
    (hz_m : f z_minus = 0) (hω_m : 0 < ω_minus)
    (hf_deriv_m : HasStrictDerivAt f (ω_minus ^ 2) z_minus)
    (hz_p : f z_plus = 0) (hω_p : 0 < ω_plus)
    (hf_deriv_p : HasStrictDerivAt f (ω_plus ^ 2) z_plus)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_bot : Tendsto Γ atBot (𝓝 (z_minus, 0)))
    (hΓ_top : Tendsto Γ atTop (𝓝 (z_plus, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    (hΓ_sec : ℓ (Γ 0) = ℓ₀) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0) :
    ∃ C_Γ > 0,
      (∀ t : ℝ, t ≤ 0 → ‖Γ t - (z_minus, 0)‖ ≤ C_Γ * Real.exp ((ω_minus / 2) * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖Γ t - (z_plus, 0)‖ ≤ C_Γ * Real.exp (-(ω_plus / 2) * t)) := by
  let h0 : ℝ → ℝ → (ℝ × ℝ) → ℝ := fun _ _ _ ↦ 0
  obtain ⟨_, _, _, C_s, hCs, _, _, _, _, ρ_s, hρ_s, γ_s, hs_prop, _, hs_uniq⟩ :=
    exists_perturbedStableBranch hf_lip hz_p hω_p hf_deriv_p hΓ_sol hΓ_top ℓ hΓ_sec hΓ_trans
      (h := h0) (c_lo := 0) (c_hi := 0) (ε_max := 1) (C₁ := 0) (C₂ := 0) (C₄ := 0)
      le_rfl zero_lt_one le_rfl le_rfl le_rfl
      (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ by simp [h0])
      (fun _ _ _ _ _ _ ↦ by simp [h0]) (fun _ _ _ _ _ _ _ ↦ by simp [h0])
  obtain ⟨_, _, _, C_u, hCu, _, _, _, _, ρ_u, hρ_u, γ_u, hu_prop, _, hu_uniq⟩ :=
    exists_perturbedUnstableBranch hf_lip hz_m hω_m hf_deriv_m hΓ_sol hΓ_bot ℓ hΓ_sec hΓ_trans
      (h := h0) (c_lo := 0) (c_hi := 0) (ε_max := 1) (C₁ := 0) (C₂ := 0) (C₄ := 0)
      le_rfl zero_lt_one le_rfl le_rfl le_rfl
      (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ by simp [h0])
      (fun _ _ _ _ _ _ ↦ by simp [h0]) (fun _ _ _ _ _ _ _ ↦ by simp [h0])
  have hΓ_s : ∀ t : ℝ, 0 ≤ t → Γ t = γ_s 0 0 t :=
    hs_uniq 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, by positivity⟩ Γ
      (fun t _ ↦ by
        rw [show planarSecondOrderField f (Γ t) + (0, h0 0 0 (Γ t)) =
          planarSecondOrderField f (Γ t) by ext <;> simp [h0]]
        exact hΓ_sol t)
      hΓ_sec (fun t _ ↦ by simpa using hρ_s.le)
  have hΓ_u : ∀ t : ℝ, t ≤ 0 → Γ t = γ_u 0 0 t :=
    hu_uniq 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, by positivity⟩ Γ
      (fun t _ ↦ by
        rw [show planarSecondOrderField f (Γ t) + (0, h0 0 0 (Γ t)) =
          planarSecondOrderField f (Γ t) by ext <;> simp [h0]]
        exact hΓ_sol t)
      hΓ_sec (fun t _ ↦ by simpa using hρ_u.le)
  refine ⟨max C_s C_u, lt_of_lt_of_le hCs (le_max_left _ _), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hΓ_u t ht]
    exact ((hu_prop 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, by positivity⟩).2.2.2.1 t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · rw [hΓ_s t ht]
    exact ((hs_prop 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, by positivity⟩).2.2.2.1 t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

private theorem glued_connecting_of_energyGap_zero
    {f : ℝ → ℝ} {z_minus ω_minus z_plus ω_plus C_dec C_err ε δ_E : ℝ}
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    {Γ γ_s γ_u : ℝ → ℝ × ℝ} {force : (ℝ × ℝ) → ℝ}
    (h_inj : ∀ u₁ ∈ closedBall (Γ 0) δ_E, ∀ u₂ ∈ closedBall (Γ 0) δ_E,
      ℓ u₁ = ℓ u₂ → planarEnergy f z_minus u₁ = planarEnergy f z_minus u₂ → u₁ = u₂)
    (hs_sol : ∀ t : ℝ, HasDerivAt γ_s (planarSecondOrderField f (γ_s t) + (0, force (γ_s t))) t)
    (hs_sec : ℓ (γ_s 0) = ℓ₀) (hs_tend : Tendsto γ_s atTop (𝓝 (z_plus, 0)))
    (hs_dec : ∀ t : ℝ, 0 ≤ t → ‖γ_s t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t))
    (hs_err : ∀ t : ℝ, 0 ≤ t → ‖γ_s t - Γ t‖ ≤ C_err * ε)
    (hu_sol : ∀ t : ℝ, HasDerivAt γ_u (planarSecondOrderField f (γ_u t) + (0, force (γ_u t))) t)
    (hu_sec : ℓ (γ_u 0) = ℓ₀) (hu_tend : Tendsto γ_u atBot (𝓝 (z_minus, 0)))
    (hu_dec : ∀ t : ℝ, t ≤ 0 → ‖γ_u t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t))
    (hu_err : ∀ t : ℝ, t ≤ 0 → ‖γ_u t - Γ t‖ ≤ C_err * ε)
    (h_close : C_err * ε ≤ δ_E)
    (h_gap0 : energyGap f z_minus γ_u γ_s = 0) :
    ∃ γ_conn : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt γ_conn (planarSecondOrderField f (γ_conn t) + (0, force (γ_conn t))) t) ∧
      ℓ (γ_conn 0) = ℓ₀ ∧
      Tendsto γ_conn atBot (𝓝 (z_minus, 0)) ∧
      Tendsto γ_conn atTop (𝓝 (z_plus, 0)) ∧
      (∀ t : ℝ, ‖γ_conn t - Γ t‖ ≤ C_err * ε) ∧
      (∀ t : ℝ, t ≤ 0 → ‖γ_conn t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖γ_conn t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t)) := by
  have hs0_mem : γ_s 0 ∈ closedBall (Γ 0) δ_E := by
    rw [mem_closedBall, dist_eq_norm]; exact (hs_err 0 le_rfl).trans h_close
  have hu0_mem : γ_u 0 ∈ closedBall (Γ 0) δ_E := by
    rw [mem_closedBall, dist_eq_norm]; exact (hu_err 0 le_rfl).trans h_close
  have h_match : γ_u 0 = γ_s 0 :=
    h_inj (γ_u 0) hu0_mem (γ_s 0) hs0_mem (hu_sec.trans hs_sec.symm) (sub_eq_zero.1 h_gap0)
  let γ_conn : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then γ_s t else γ_u t
  have h_eq_Ici : ∀ t ∈ Ici (0 : ℝ), γ_conn t = γ_s t := fun t ht ↦ by
    simp only [γ_conn, mem_Ici.1 ht, ↓reduceIte]
  have h_eq_Iic : ∀ t ∈ Iic (0 : ℝ), γ_conn t = γ_u t := fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Iic.1 ht) with rfl | hlt
    · simp [γ_conn, h_match]
    · simp only [γ_conn, not_le.2 hlt, ↓reduceIte]
  refine ⟨γ_conn, fun t ↦ ?_, by simp [γ_conn, hs_sec], ?_, ?_, fun t ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩
  · rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hcongr : γ_conn =ᶠ[𝓝 t] γ_u :=
        Filter.Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ h_eq_Iic s (le_of_lt hs)
      have hd := (hu_sol t).congr_of_eventuallyEq hcongr
      simpa [h_eq_Iic t hlt.le] using hd
    · have hd_s : HasDerivWithinAt γ_conn
          (planarSecondOrderField f (γ_conn 0) + (0, force (γ_conn 0))) (Ici 0) 0 := by
        simpa [h_eq_Ici 0 le_rfl] using
          (hs_sol 0).hasDerivWithinAt.congr (fun s hs ↦ h_eq_Ici s hs) (h_eq_Ici 0 le_rfl)
      have hd_u : HasDerivWithinAt γ_conn
          (planarSecondOrderField f (γ_conn 0) + (0, force (γ_conn 0))) (Iic 0) 0 := by
        simpa [h_eq_Iic 0 le_rfl] using
          (hu_sol 0).hasDerivWithinAt.congr (fun s hs ↦ h_eq_Iic s hs) (h_eq_Iic 0 le_rfl)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hd_u.union hd_s
    · have hcongr : γ_conn =ᶠ[𝓝 t] γ_s :=
        Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ h_eq_Ici s (le_of_lt hs)
      have hd := (hs_sol t).congr_of_eventuallyEq hcongr
      simpa [h_eq_Ici t hgt.le] using hd
  · exact hu_tend.congr' ((eventually_le_atBot 0).mono fun t ht ↦ (h_eq_Iic t ht).symm)
  · exact hs_tend.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ (h_eq_Ici t ht).symm)
  · rcases le_total 0 t with ht | ht
    · rw [h_eq_Ici t ht]; exact hs_err t ht
    · rw [h_eq_Iic t ht]; exact hu_err t ht
  · rw [h_eq_Iic t ht]; exact hu_dec t ht
  · rw [h_eq_Ici t ht]; exact hs_dec t ht

/-- **Connecting-Orbit Melnikov Existence and Uniqueness Theorem**:
given an unperturbed connecting orbit `Γ` between two hyperbolic saddles `(z_minus, 0)` and
`(z_plus, 0)` (including homoclinic `z_minus = z_plus` and heteroclinic `z_minus ≠ z_plus`) with
`planarEnergy f z_minus (z_plus, 0) = 0`, transverse to `ℓ u = ℓ₀`, and a simple zero `c₀` of
`melnikovIntegral Γ g` with uniform slope `≥ m₀ > 0` on `[c₀ - δ_M, c₀ + δ_M]`, for every
sufficiently small `ε > 0` there exists a **unique** wave speed `c ε ∈ Icc (c₀ - δ) (c₀ + δ)`
(with `|c ε - c₀| ≤ C_param * ε`, hence `c ε → c₀`) and a **unique** global perturbed connecting
orbit `γ_conn ε` inside a uniform tube `‖γ' t - Γ t‖ ≤ ρ_tube` satisfying `ℓ (γ' 0) = ℓ₀`. -/
theorem existsUnique_perturbedConnecting_of_simpleZero
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_minus ω_minus z_plus ω_plus : ℝ}
    (hz_m : f z_minus = 0) (hω_m : 0 < ω_minus)
    (hf_deriv_m : HasStrictDerivAt f (ω_minus ^ 2) z_minus)
    (hz_p : f z_plus = 0) (hω_p : 0 < ω_plus)
    (hf_deriv_p : HasStrictDerivAt f (ω_plus ^ 2) z_plus)
    (hE_saddle : planarEnergy f z_minus (z_plus, 0) = 0)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_bot : Tendsto Γ atBot (𝓝 (z_minus, 0)))
    (hΓ_top : Tendsto Γ atTop (𝓝 (z_plus, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    (hΓ_sec : ℓ (Γ 0) = ℓ₀) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0)
    {h : ℝ → ℝ → (ℝ × ℝ) → ℝ} {g : ℝ → (ℝ × ℝ) → ℝ}
    {c_lo c_hi c₀ δ_M m₀ ε_max C₁ C₂ C₃ C₄ C₅ C₆ : ℝ}
    (hδ_M : 0 < δ_M) (hδ_lo : c_lo ≤ c₀ - δ_M) (hδ_hi : c₀ + δ_M ≤ c_hi)
    (hm₀ : 0 < m₀) (hε_max : 0 < ε_max)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆)
    (hh0 : ∀ c ∈ Icc c_lo c_hi, ∀ u, h c 0 u = 0)
    (hhp_m : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_minus, 0) = 0)
    (hhp_p : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_plus, 0) = 0)
    (hh_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u| ≤ C₁ * ε)
    (hh_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u v,
      |h c ε u - h c ε v| ≤ C₂ * ε * ‖u - v‖)
    (hh_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c' ε u - h c'' ε u| ≤ C₄ * ε * |c' - c''|)
    (hh_exp_w : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c ε u - ε * g c u| ≤ C₃ * ε ^ 2 * min ‖u - (z_minus, 0)‖ ‖u - (z_plus, 0)‖)
    (hh_rem_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |(h c' ε u - ε * g c' u) - (h c'' ε u - ε * g c'' u)| ≤ C₅ * ε ^ 2 * |c' - c''|)
    (hg_param_lip : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ u v,
      |(g c' u - g c'' u) - (g c' v - g c'' v)| ≤ C₆ * |c' - c''| * ‖u - v‖)
    (hM_zero : melnikovIntegral Γ g c₀ = 0)
    (hM_slope :
      (∀ c' ∈ Icc (c₀ - δ_M) (c₀ + δ_M), ∀ c'' ∈ Icc (c₀ - δ_M) (c₀ + δ_M), c' ≤ c'' →
        m₀ * (c'' - c') ≤ melnikovIntegral Γ g c'' - melnikovIntegral Γ g c') ∨
      (∀ c' ∈ Icc (c₀ - δ_M) (c₀ + δ_M), ∀ c'' ∈ Icc (c₀ - δ_M) (c₀ + δ_M), c' ≤ c'' →
        m₀ * (c'' - c') ≤ melnikovIntegral Γ g c' - melnikovIntegral Γ g c'')) :
    ∃ ε₀ > 0, ε₀ ≤ ε_max ∧ ∃ δ > 0, δ ≤ δ_M ∧
      ∃ C_conn > 0, ∃ C_dec > 0, ∃ C_param > 0, ∃ ρ_tube > 0,
      ∃ c : ℝ → ℝ, ∃ γ_conn : ℝ → ℝ → ℝ × ℝ,
        Tendsto c (𝓝[>] 0) (𝓝 c₀) ∧
        ∀ ε ∈ Ioo 0 ε₀,
          c ε ∈ Ioo (c₀ - δ) (c₀ + δ) ∧
          |c ε - c₀| ≤ C_param * ε ∧
          (∀ t : ℝ, HasDerivAt (γ_conn ε)
            (planarSecondOrderField f (γ_conn ε t) + (0, h (c ε) ε (γ_conn ε t))) t) ∧
          ℓ (γ_conn ε 0) = ℓ₀ ∧
          Tendsto (γ_conn ε) atBot (𝓝 (z_minus, 0)) ∧
          Tendsto (γ_conn ε) atTop (𝓝 (z_plus, 0)) ∧
          (∀ t : ℝ, ‖γ_conn ε t - Γ t‖ ≤ C_conn * ε) ∧
          (∀ t : ℝ, t ≤ 0 → ‖γ_conn ε t - (z_minus, 0)‖ ≤
            C_dec * Real.exp ((ω_minus / 2) * t)) ∧
          (∀ t : ℝ, 0 ≤ t → ‖γ_conn ε t - (z_plus, 0)‖ ≤
            C_dec * Real.exp (-(ω_plus / 2) * t)) ∧
          ∀ c' ∈ Icc (c₀ - δ) (c₀ + δ), ∀ γ' : ℝ → ℝ × ℝ,
            (∀ t : ℝ, HasDerivAt γ'
              (planarSecondOrderField f (γ' t) + (0, h c' ε (γ' t))) t) →
            ℓ (γ' 0) = ℓ₀ →
            (∀ t : ℝ, ‖γ' t - Γ t‖ ≤ ρ_tube) →
            c' = c ε ∧ ∀ t : ℝ, γ' t = γ_conn ε t := by
  have hc : c_lo ≤ c_hi := by linarith
  have hsub : Icc (c₀ - δ_M) (c₀ + δ_M) ⊆ Icc c_lo c_hi := fun x hx ↦
    ⟨hδ_lo.trans hx.1, hx.2.trans hδ_hi⟩
  have hΓ_cont : Continuous Γ := continuous_iff_continuousAt.2 fun t ↦ (hΓ_sol t).continuousAt
  obtain ⟨C_Γ, hC_Γ, hΓ_bot_dec, hΓ_top_dec⟩ := exists_unperturbedConnecting_decay hf_lip
    hz_m hω_m hf_deriv_m hz_p hω_p hf_deriv_p hΓ_sol hΓ_bot hΓ_top ℓ hΓ_sec hΓ_trans
  obtain ⟨ε_s, hε_s, hε_s_le, C_dec_s, hC_dec_s, C_err_s, hC_err_s, C_lip_s, hC_lip_s, ρ_s, hρ_s,
      γ_s, hs_prop, hs_lip, hs_uniq⟩ :=
    exists_perturbedStableBranch hf_lip hz_p hω_p hf_deriv_p hΓ_sol hΓ_top ℓ hΓ_sec hΓ_trans
      hc hε_max hC₁ hC₂ hC₄ hh0 hhp_p hh_bd hh_lip hh_param
  obtain ⟨ε_u, hε_u, hε_u_le, C_dec_u, hC_dec_u, C_err_u, hC_err_u, C_lip_u, hC_lip_u, ρ_u, hρ_u,
      γ_u, hu_prop, hu_lip, hu_uniq⟩ :=
    exists_perturbedUnstableBranch hf_lip hz_m hω_m hf_deriv_m hΓ_sol hΓ_bot ℓ hΓ_sec hΓ_trans
      hc hε_max hC₁ hC₂ hC₄ hh0 hhp_m hh_bd hh_lip hh_param
  obtain ⟨hg_zero, hg_bd, hg_lip, hg_param⟩ :=
    forcing_firstOrder_bounds_weighted hε_max hhp_m hhp_p hh_bd hh_lip hh_param hh_exp_w
  obtain ⟨hg_int, _⟩ := melnikovIntegral_integrable_and_lipschitz_connecting hω_m hω_p hC_Γ.le
    hC₁ hC₂ hC₄ hΓ_cont hΓ_bot_dec hΓ_top_dec hg_bd hg_lip hg_param
  obtain ⟨δ_E, hδ_E, h_inj⟩ :=
    exists_radius_eq_of_planarEnergy_eq hf_lip.continuous z_minus ℓ (Γ 0) hΓ_trans
  let C_dec : ℝ := max C_Γ (max C_dec_s C_dec_u)
  have hC_dec : 0 < C_dec := lt_of_lt_of_le hC_Γ (le_max_left _ _)
  let C_conn : ℝ := max C_err_s C_err_u
  have hC_conn : 0 < C_conn := lt_of_lt_of_le hC_err_s (le_max_left _ _)
  let C_lip : ℝ := max C_lip_s C_lip_u
  have hC_lip_nn : 0 ≤ C_lip := le_trans hC_lip_s.le (le_max_left _ _)
  let C_split : ℝ := 2 * C_dec * (C₃ * C_dec + 2 * C₂ * C_conn) / ω_minus +
    2 * C_dec * (C₃ * C_dec + 2 * C₂ * C_conn) / ω_plus
  have hC_split_nn : 0 ≤ C_split := by positivity
  let K_lip : ℝ := 2 * C_dec * (1 / ω_minus + 1 / ω_plus) *
    (C_lip * C₃ * ε_max + 6 * C₂ * C_lip + C₅ + 2 * C₆ * C_conn)
  have hK_lip_nn : 0 ≤ K_lip := by positivity
  let C_param : ℝ := 2 * (C_split + 1) / m₀
  have hC_param : 0 < C_param := by positivity
  let ρ_tube : ℝ := min ρ_s ρ_u
  have hρ_tube : 0 < ρ_tube := lt_min hρ_s hρ_u
  let ε₀ : ℝ := min (min ε_s ε_u) (min (δ_E / (C_conn + 1))
    (min (ρ_tube / (C_conn + 1)) (min (δ_M / (2 * C_param)) (m₀ / (2 * (K_lip + 1))))))
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε_s hε_u)
    (lt_min (div_pos hδ_E (by positivity)) (lt_min (div_pos hρ_tube (by positivity))
      (lt_min (div_pos hδ_M (by positivity)) (div_pos hm₀ (by positivity)))))
  have hε₀_le : ε₀ ≤ ε_max :=
    (min_le_left _ _).trans ((min_le_left _ _).trans hε_s_le)
  have h_slope_abs : ∀ c' ∈ Icc (c₀ - δ_M) (c₀ + δ_M), ∀ c'' ∈ Icc (c₀ - δ_M) (c₀ + δ_M),
      m₀ * |c' - c''| ≤ |melnikovIntegral Γ g c' - melnikovIntegral Γ g c''| := by
    intro c' hc' c'' hc''
    rcases le_total c' c'' with hle | hle
    · rw [abs_sub_comm c' c'', abs_of_nonneg (sub_nonneg.2 hle)]
      rcases hM_slope with hinc | hdec
      · exact (hinc c' hc' c'' hc'' hle).trans (by rw [abs_sub_comm]; exact le_abs_self _)
      · exact (hdec c' hc' c'' hc'' hle).trans (by
          rw [show melnikovIntegral Γ g c' - melnikovIntegral Γ g c'' =
            -(melnikovIntegral Γ g c'' - melnikovIntegral Γ g c') by ring]
          exact le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]
      rcases hM_slope with hinc | hdec
      · exact (hinc c'' hc'' c' hc' hle).trans (le_abs_self _)
      · exact (hdec c'' hc'' c' hc' hle).trans
          (by rw [← neg_sub (melnikovIntegral Γ g c')]; exact neg_le_abs _)
  have h_sign_opp : ∀ u : ℝ, 0 < u → u ≤ δ_M →
      melnikovIntegral Γ g (c₀ - u) * melnikovIntegral Γ g (c₀ + u) < 0 ∧
      m₀ * u ≤ min |melnikovIntegral Γ g (c₀ - u)| |melnikovIntegral Γ g (c₀ + u)| := by
    intro u hu hu_le
    have hc₀_m : c₀ ∈ Icc (c₀ - δ_M) (c₀ + δ_M) := ⟨by linarith, by linarith⟩
    have hm_m : c₀ - u ∈ Icc (c₀ - δ_M) (c₀ + δ_M) := ⟨by linarith, by linarith⟩
    have hp_m : c₀ + u ∈ Icc (c₀ - δ_M) (c₀ + δ_M) := ⟨by linarith, by linarith⟩
    rcases hM_slope with hinc | hdec
    · have hp : m₀ * u ≤ melnikovIntegral Γ g (c₀ + u) := by
        simpa [hM_zero] using hinc c₀ hc₀_m (c₀ + u) hp_m (by linarith)
      have hm : m₀ * u ≤ -melnikovIntegral Γ g (c₀ - u) := by
        simpa [hM_zero] using hinc (c₀ - u) hm_m c₀ hc₀_m (by linarith)
      have hp_pos : 0 < melnikovIntegral Γ g (c₀ + u) := lt_of_lt_of_le (mul_pos hm₀ hu) hp
      have hm_neg : melnikovIntegral Γ g (c₀ - u) < 0 := by linarith [mul_pos hm₀ hu]
      exact ⟨mul_neg_of_neg_of_pos hm_neg hp_pos,
        le_min (by rwa [abs_of_neg hm_neg]) (by rwa [abs_of_pos hp_pos])⟩
    · have hp : m₀ * u ≤ -melnikovIntegral Γ g (c₀ + u) := by
        simpa [hM_zero] using hdec c₀ hc₀_m (c₀ + u) hp_m (by linarith)
      have hm : m₀ * u ≤ melnikovIntegral Γ g (c₀ - u) := by
        simpa [hM_zero] using hdec (c₀ - u) hm_m c₀ hc₀_m (by linarith)
      have hm_pos : 0 < melnikovIntegral Γ g (c₀ - u) := lt_of_lt_of_le (mul_pos hm₀ hu) hm
      have hp_neg : melnikovIntegral Γ g (c₀ + u) < 0 := by linarith [mul_pos hm₀ hu]
      exact ⟨mul_neg_of_pos_of_neg hm_pos hp_neg,
        le_min (by rwa [abs_of_pos hm_pos]) (by rwa [abs_of_neg hp_neg])⟩
  have h_core : ∀ ε ∈ Ioo 0 ε₀, ∃ p : ℝ × (ℝ → ℝ × ℝ),
      p.1 ∈ Ioo (c₀ - C_param * ε) (c₀ + C_param * ε) ∧
      (∀ t : ℝ, HasDerivAt p.2 (planarSecondOrderField f (p.2 t) + (0, h p.1 ε (p.2 t))) t) ∧
      ℓ (p.2 0) = ℓ₀ ∧
      Tendsto p.2 atBot (𝓝 (z_minus, 0)) ∧
      Tendsto p.2 atTop (𝓝 (z_plus, 0)) ∧
      (∀ t : ℝ, ‖p.2 t - Γ t‖ ≤ C_conn * ε) ∧
      (∀ t : ℝ, t ≤ 0 → ‖p.2 t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖p.2 t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t)) ∧
      energyGap f z_minus (γ_u p.1 ε) (γ_s p.1 ε) = 0 := by
    intro ε hε
    have hε_s_mem : ε ∈ Icc 0 ε_s :=
      ⟨hε.1.le, hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hε_u_mem : ε ∈ Icc 0 ε_u :=
      ⟨hε.1.le, hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hε_max_mem : ε ∈ Icc 0 ε_max := ⟨hε.1.le, hε.2.le.trans hε₀_le⟩
    have h_close : C_conn * ε ≤ δ_E := by
      have h1 : ε ≤ δ_E / (C_conn + 1) :=
        hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc C_conn * ε ≤ (C_conn + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.1.le
        _ ≤ (C_conn + 1) * (δ_E / (C_conn + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ_E := mul_div_cancel₀ _ (by positivity)
    let u := C_param * ε
    have hu_pos : 0 < u := mul_pos hC_param hε.1
    have hu_le : u ≤ δ_M := by
      have h1 : ε ≤ δ_M / (2 * C_param) := hε.2.le.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      calc u = C_param * ε := rfl
        _ ≤ C_param * (δ_M / (2 * C_param)) := mul_le_mul_of_nonneg_left h1 hC_param.le
        _ = δ_M / 2 := by field_simp
        _ ≤ δ_M := half_le_self hδ_M.le
    let a := c₀ - u; let b := c₀ + u
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have ha_sub : a ∈ Icc (c₀ - δ_M) (c₀ + δ_M) := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hb_sub : b ∈ Icc (c₀ - δ_M) (c₀ + δ_M) := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
    let R : ℝ := C_conn * ε₀ + 1
    have h_err_s_R : C_err_s * ε ≤ R := by
      have h1 : C_err_s * ε ≤ C_conn * ε₀ :=
        mul_le_mul (le_max_left _ _) hε.2.le hε.1.le hC_conn.le
      dsimp [R]; linarith
    have h_err_u_R : C_err_u * ε ≤ R := by
      have h1 : C_err_u * ε ≤ C_conn * ε₀ :=
        mul_le_mul (le_max_right _ _) hε.2.le hε.1.le hC_conn.le
      dsimp [R]; linarith
    obtain ⟨C_E, hC_E, hE_lip⟩ :=
      exists_lipschitz_planarEnergy_closedBall hf_lip.continuous z_minus (Γ 0) R
    have hgap_cont : ContinuousOn (fun c ↦ energyGap f z_minus (γ_u c ε) (γ_s c ε)) (Icc a b) := by
      rw [Metric.continuousOn_iff]
      intro c' hc' r hr
      have hden_pos : 0 < 2 * C_E * (C_lip * ε + 1) + 1 := by
        have : 0 ≤ C_lip * ε := mul_nonneg hC_lip_nn hε.1.le
        positivity
      refine ⟨r / (2 * C_E * (C_lip * ε + 1) + 1), div_pos hr hden_pos,
        fun c'' hc'' hdist ↦ ?_⟩
      have hc'm : c' ∈ Icc c_lo c_hi := hsub ⟨ha_sub.1.trans hc'.1, hc'.2.trans hb_sub.2⟩
      have hc''m : c'' ∈ Icc c_lo c_hi := hsub ⟨ha_sub.1.trans hc''.1, hc''.2.trans hb_sub.2⟩
      have hm_s' : γ_s c' ε 0 ∈ closedBall (Γ 0) R := by
        rw [mem_closedBall, dist_eq_norm]
        exact ((hs_prop c' hc'm ε hε_s_mem).2.2.2.2 0 le_rfl).trans h_err_s_R
      have hm_s'' : γ_s c'' ε 0 ∈ closedBall (Γ 0) R := by
        rw [mem_closedBall, dist_eq_norm]
        exact ((hs_prop c'' hc''m ε hε_s_mem).2.2.2.2 0 le_rfl).trans h_err_s_R
      have hm_u' : γ_u c' ε 0 ∈ closedBall (Γ 0) R := by
        rw [mem_closedBall, dist_eq_norm]
        exact ((hu_prop c' hc'm ε hε_u_mem).2.2.2.2 0 le_rfl).trans h_err_u_R
      have hm_u'' : γ_u c'' ε 0 ∈ closedBall (Γ 0) R := by
        rw [mem_closedBall, dist_eq_norm]
        exact ((hu_prop c'' hc''m ε hε_u_mem).2.2.2.2 0 le_rfl).trans h_err_u_R
      have hl_s : ‖γ_s c'' ε 0 - γ_s c' ε 0‖ ≤ C_lip * ε * |c'' - c'| :=
        (hs_lip c'' hc''m c' hc'm ε hε_s_mem 0 le_rfl).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
            (abs_nonneg _))
      have hl_u : ‖γ_u c'' ε 0 - γ_u c' ε 0‖ ≤ C_lip * ε * |c'' - c'| :=
        (hu_lip c'' hc''m c' hc'm ε hε_u_mem 0 le_rfl).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le)
            (abs_nonneg _))
      have hdiff_E : |energyGap f z_minus (γ_u c'' ε) (γ_s c'' ε) -
          energyGap f z_minus (γ_u c' ε) (γ_s c' ε)| ≤
          2 * C_E * (C_lip * ε + 1) * dist c'' c' := by
        change |(planarEnergy f z_minus (γ_u c'' ε 0) - planarEnergy f z_minus (γ_s c'' ε 0)) -
            (planarEnergy f z_minus (γ_u c' ε 0) - planarEnergy f z_minus (γ_s c' ε 0))| ≤ _
        rw [show (planarEnergy f z_minus (γ_u c'' ε 0) - planarEnergy f z_minus (γ_s c'' ε 0)) -
            (planarEnergy f z_minus (γ_u c' ε 0) - planarEnergy f z_minus (γ_s c' ε 0)) =
          (planarEnergy f z_minus (γ_u c'' ε 0) - planarEnergy f z_minus (γ_u c' ε 0)) -
            (planarEnergy f z_minus (γ_s c'' ε 0) - planarEnergy f z_minus (γ_s c' ε 0)) by ring]
        have h1 := (hE_lip _ hm_u'' _ hm_u').trans (mul_le_mul_of_nonneg_left hl_u hC_E.le)
        have h2 := (hE_lip _ hm_s'' _ hm_s').trans (mul_le_mul_of_nonneg_left hl_s hC_E.le)
        calc _ ≤ |planarEnergy f z_minus (γ_u c'' ε 0) - planarEnergy f z_minus (γ_u c' ε 0)| +
                |planarEnergy f z_minus (γ_s c'' ε 0) - planarEnergy f z_minus (γ_s c' ε 0)| :=
              abs_sub _ _
          _ ≤ C_E * (C_lip * ε * |c'' - c'|) + C_E * (C_lip * ε * |c'' - c'|) := add_le_add h1 h2
          _ = (2 * C_E * (C_lip * ε)) * dist c'' c' := by rw [Real.dist_eq]; ring
          _ ≤ 2 * C_E * (C_lip * ε + 1) * dist c'' c' := by gcongr; linarith
      calc dist (energyGap f z_minus (γ_u c'' ε) (γ_s c'' ε))
            (energyGap f z_minus (γ_u c' ε) (γ_s c' ε))
          = |energyGap f z_minus (γ_u c'' ε) (γ_s c'' ε) -
              energyGap f z_minus (γ_u c' ε) (γ_s c' ε)| := Real.dist_eq _ _
        _ ≤ 2 * C_E * (C_lip * ε + 1) * dist c'' c' := hdiff_E
        _ < (2 * C_E * (C_lip * ε + 1) + 1) * (r / (2 * C_E * (C_lip * ε + 1) + 1)) :=
            (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt
              (mul_lt_mul_of_pos_left hdist hden_pos)
        _ = r := mul_div_cancel₀ _ hden_pos.ne'
    have hsplit_bd : ∀ c ∈ Icc c_lo c_hi,
        |energyGap f z_minus (γ_u c ε) (γ_s c ε) - ε * melnikovIntegral Γ g c| ≤
          C_split * ε ^ 2 := fun c hc_m ↦ by
      have hsp := hs_prop c hc_m ε hε_s_mem
      have hup := hu_prop c hc_m ε hε_u_mem
      have hs_dec_c : ∀ t : ℝ, 0 ≤ t → ‖γ_s c ε t - (z_plus, 0)‖ ≤
          C_dec * Real.exp (-(ω_plus / 2) * t) := fun t ht ↦
        (hsp.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
      have hu_dec_c : ∀ t : ℝ, t ≤ 0 → ‖γ_u c ε t - (z_minus, 0)‖ ≤
          C_dec * Real.exp ((ω_minus / 2) * t) := fun t ht ↦
        (hup.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
      have hg_exp_s : ∀ t : ℝ, 0 ≤ t →
          |h c ε (γ_s c ε t) - ε * g c (γ_s c ε t)| ≤ (C₃ * C_dec) * ε ^ 2 := fun t ht ↦
        (hh_exp_w c hc_m ε hε_max_mem (γ_s c ε t)).trans (by
          have hmin : min ‖γ_s c ε t - (z_minus, 0)‖ ‖γ_s c ε t - (z_plus, 0)‖ ≤ C_dec :=
            (min_le_right _ _).trans ((hs_dec_c t ht).trans
              (mul_le_of_le_one_right hC_dec.le (Real.exp_le_one_iff.2 (by
                have : 0 ≤ (ω_plus / 2) * t := mul_nonneg (half_pos hω_p).le ht
                linarith))))
          calc C₃ * ε ^ 2 * min ‖γ_s c ε t - (z_minus, 0)‖ ‖γ_s c ε t - (z_plus, 0)‖
              ≤ C₃ * ε ^ 2 * C_dec := mul_le_mul_of_nonneg_left hmin (by positivity)
            _ = (C₃ * C_dec) * ε ^ 2 := by ring)
      have hg_exp_u : ∀ t : ℝ, t ≤ 0 →
          |h c ε (γ_u c ε t) - ε * g c (γ_u c ε t)| ≤ (C₃ * C_dec) * ε ^ 2 := fun t ht ↦
        (hh_exp_w c hc_m ε hε_max_mem (γ_u c ε t)).trans (by
          have hmin : min ‖γ_u c ε t - (z_minus, 0)‖ ‖γ_u c ε t - (z_plus, 0)‖ ≤ C_dec :=
            (min_le_left _ _).trans ((hu_dec_c t ht).trans
              (mul_le_of_le_one_right hC_dec.le (Real.exp_le_one_iff.2
                (mul_nonpos_of_nonneg_of_nonpos (half_pos hω_m).le ht))))
          calc C₃ * ε ^ 2 * min ‖γ_u c ε t - (z_minus, 0)‖ ‖γ_u c ε t - (z_plus, 0)‖
              ≤ C₃ * ε ^ 2 * C_dec := mul_le_mul_of_nonneg_left hmin (by positivity)
            _ = (C₃ * C_dec) * ε ^ 2 := by ring)
      exact energyGap_splitting_estimate_connecting hf_lip.continuous hω_m hω_p hE_saddle
        hC_dec.le hC_conn.le hC₁ hC₂ (mul_nonneg hC₃ hC_dec.le) hε.1.le hΓ_cont
        (fun t ht ↦ (hΓ_bot_dec t ht).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
        (fun t ht ↦ (hΓ_top_dec t ht).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
        hsp.1 hsp.2.2.1 hs_dec_c
        (fun t ht ↦ (hsp.2.2.2.2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le))
        hup.1 hup.2.2.1 hu_dec_c
        (fun t ht ↦ (hup.2.2.2.2 t ht).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le))
        (hh_bd c hc_m ε hε_max_mem) (hh_lip c hc_m ε hε_max_mem)
        (hg_zero c hc_m).1 (hg_zero c hc_m).2 (hg_lip c hc_m) hg_exp_s hg_exp_u (hg_int c hc_m)
    obtain ⟨hM_opp, hM_mag⟩ := h_sign_opp u hu_pos hu_le
    have hstrict : C_split * ε ^ 2 <
        ε * min |melnikovIntegral Γ g a| |melnikovIntegral Γ g b| := by
      have hdom : C_split * ε < m₀ * u := by
        have hlt : C_split < m₀ * C_param := by
          dsimp [C_param]
          rw [mul_div_cancel₀ _ hm₀.ne']; linarith
        calc C_split * ε < (m₀ * C_param) * ε := mul_lt_mul_of_pos_right hlt hε.1
          _ = m₀ * u := by dsimp [u]; ring
      calc C_split * ε ^ 2 = (C_split * ε) * ε := by ring
        _ < (m₀ * u) * ε := mul_lt_mul_of_pos_right hdom hε.1
        _ ≤ (min |melnikovIntegral Γ g a| |melnikovIntegral Γ g b|) * ε :=
            mul_le_mul_of_nonneg_right hM_mag hε.1.le
        _ = ε * min |melnikovIntegral Γ g a| |melnikovIntegral Γ g b| := by ring
    have ha_bd := hsplit_bd a (hsub ha_sub)
    have hb_bd := hsplit_bd b (hsub hb_sub)
    have hMa_lt := hstrict.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.1.le)
    have hMb_lt := hstrict.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.1.le)
    have h_opp_gap : energyGap f z_minus (γ_u a ε) (γ_s a ε) *
        energyGap f z_minus (γ_u b ε) (γ_s b ε) < 0 := by
      rcases mul_neg_iff.1 hM_opp with ⟨hMa_pos, hMb_neg⟩ | ⟨hMa_neg, hMb_pos⟩
      · have ha_pos : 0 < energyGap f z_minus (γ_u a ε) (γ_s a ε) := by
          rw [abs_of_pos hMa_pos] at hMa_lt; linarith [(abs_lt.1 (ha_bd.trans_lt hMa_lt)).1]
        have hb_neg : energyGap f z_minus (γ_u b ε) (γ_s b ε) < 0 := by
          rw [abs_of_neg hMb_neg] at hMb_lt; linarith [(abs_lt.1 (hb_bd.trans_lt hMb_lt)).2]
        exact mul_neg_of_pos_of_neg ha_pos hb_neg
      · have ha_neg : energyGap f z_minus (γ_u a ε) (γ_s a ε) < 0 := by
          rw [abs_of_neg hMa_neg] at hMa_lt; linarith [(abs_lt.1 (ha_bd.trans_lt hMa_lt)).2]
        have hb_pos : 0 < energyGap f z_minus (γ_u b ε) (γ_s b ε) := by
          rw [abs_of_pos hMb_pos] at hMb_lt; linarith [(abs_lt.1 (hb_bd.trans_lt hMb_lt)).1]
        exact mul_neg_of_neg_of_pos ha_neg hb_pos
    obtain ⟨c, hc_mem, hc_gap0⟩ :
        ∃ c ∈ Ioo a b, energyGap f z_minus (γ_u c ε) (γ_s c ε) = 0 := by
      rcases mul_neg_iff.1 h_opp_gap with ⟨hga_pos, hgb_neg⟩ | ⟨hga_neg, hgb_pos⟩
      · obtain ⟨c, hc_icc, hce⟩ := intermediate_value_Icc' hab hgap_cont ⟨hgb_neg.le, hga_pos.le⟩
        exact ⟨c, ⟨lt_of_le_of_ne hc_icc.1 fun he ↦ by rw [← he] at hce; linarith,
          lt_of_le_of_ne hc_icc.2 fun he ↦ by rw [he] at hce; linarith⟩, hce⟩
      · obtain ⟨c, hc_icc, hce⟩ := intermediate_value_Icc hab hgap_cont ⟨hga_neg.le, hgb_pos.le⟩
        exact ⟨c, ⟨lt_of_le_of_ne hc_icc.1 fun he ↦ by rw [← he] at hce; linarith,
          lt_of_le_of_ne hc_icc.2 fun he ↦ by rw [he] at hce; linarith⟩, hce⟩
    have hcm : c ∈ Icc c_lo c_hi := hsub ⟨ha_sub.1.trans hc_mem.1.le, hc_mem.2.le.trans hb_sub.2⟩
    have hsp := hs_prop c hcm ε hε_s_mem
    have hup := hu_prop c hcm ε hε_u_mem
    obtain ⟨γ_conn, hconn_sol, hconn_sec, hconn_bot, hconn_top, hconn_err, hconn_bot_dec,
        hconn_top_dec⟩ :=
      glued_connecting_of_energyGap_zero ℓ h_inj hsp.1 hsp.2.1 hsp.2.2.1
        (fun t ht ↦ (hsp.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
        (fun t ht ↦ (hsp.2.2.2.2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le))
        hup.1 hup.2.1 hup.2.2.1
        (fun t ht ↦ (hup.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
        (fun t ht ↦ (hup.2.2.2.2 t ht).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le))
        h_close hc_gap0
    exact ⟨(c, γ_conn), hc_mem, hconn_sol, hconn_sec, hconn_bot, hconn_top, hconn_err,
      hconn_bot_dec, hconn_top_dec, hc_gap0⟩
  classical
  obtain ⟨p, hp_spec⟩ : ∃ p : ℝ → ℝ × (ℝ → ℝ × ℝ), ∀ ε ∈ Ioo 0 ε₀,
      (p ε).1 ∈ Ioo (c₀ - C_param * ε) (c₀ + C_param * ε) ∧
      (∀ t : ℝ, HasDerivAt (p ε).2
        (planarSecondOrderField f ((p ε).2 t) + (0, h (p ε).1 ε ((p ε).2 t))) t) ∧
      ℓ ((p ε).2 0) = ℓ₀ ∧
      Tendsto (p ε).2 atBot (𝓝 (z_minus, 0)) ∧
      Tendsto (p ε).2 atTop (𝓝 (z_plus, 0)) ∧
      (∀ t : ℝ, ‖(p ε).2 t - Γ t‖ ≤ C_conn * ε) ∧
      (∀ t : ℝ, t ≤ 0 → ‖(p ε).2 t - (z_minus, 0)‖ ≤ C_dec * Real.exp ((ω_minus / 2) * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖(p ε).2 t - (z_plus, 0)‖ ≤ C_dec * Real.exp (-(ω_plus / 2) * t)) ∧
      energyGap f z_minus (γ_u (p ε).1 ε) (γ_s (p ε).1 ε) = 0 :=
    ⟨fun ε ↦ if hε : ε ∈ Ioo 0 ε₀ then Classical.choose (h_core ε hε) else (c₀, Γ),
      fun ε hε ↦ by dsimp only; split_ifs; exact Classical.choose_spec (h_core ε hε)⟩
  let c : ℝ → ℝ := fun ε ↦ (p ε).1
  let γ_conn : ℝ → ℝ → ℝ × ℝ := fun ε ↦ (p ε).2
  refine ⟨ε₀, hε₀, hε₀_le, δ_M, hδ_M, le_rfl, C_conn, hC_conn, C_dec, hC_dec, C_param, hC_param,
    ρ_tube, hρ_tube, c, γ_conn, ?_, fun ε hε ↦ ?_⟩
  · have h_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖c ε - c₀‖ ≤ C_param * ε := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      have hcm := (hp_spec ε hε).1
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hcm.1], by linarith [hcm.2]⟩
    have htend0 : Tendsto (fun ε : ℝ ↦ C_param * ε) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id
      simpa using hid.const_mul C_param
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' h_bd htend0)
  · obtain ⟨hcm, hsol, hsec, hbot, htop, herr, hbot_dec, htop_dec, hgap_c⟩ := hp_spec ε hε
    have hc_dist : |c ε - c₀| ≤ C_param * ε := by
      rw [abs_le]; exact ⟨by linarith [hcm.1], by linarith [hcm.2]⟩
    have hc_in : c ε ∈ Ioo (c₀ - δ_M) (c₀ + δ_M) := by
      have h_half : C_param * ε ≤ δ_M / 2 := by
        have h1 : ε ≤ δ_M / (2 * C_param) := hε.2.le.trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
        calc C_param * ε ≤ C_param * (δ_M / (2 * C_param)) :=
              mul_le_mul_of_nonneg_left h1 hC_param.le
          _ = δ_M / 2 := by field_simp
      exact ⟨by linarith [hcm.1], by linarith [hcm.2]⟩
    refine ⟨hc_in, hc_dist, hsol, hsec, hbot, htop, herr, hbot_dec, htop_dec, ?_⟩
    intro c' hc' γ' hγ'_sol hγ'_sec hγ'_tube
    have hε_s_mem : ε ∈ Icc 0 ε_s :=
      ⟨hε.1.le, hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hε_u_mem : ε ∈ Icc 0 ε_u :=
      ⟨hε.1.le, hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hε_max_mem : ε ∈ Icc 0 ε_max := ⟨hε.1.le, hε.2.le.trans hε₀_le⟩
    have hc'_m : c' ∈ Icc c_lo c_hi := hsub hc'
    have hc_m : c ε ∈ Icc c_lo c_hi := hsub ⟨hc_in.1.le, hc_in.2.le⟩
    have hγ'_s : ∀ t : ℝ, 0 ≤ t → γ' t = γ_s c' ε t :=
      hs_uniq c' hc'_m ε hε_s_mem γ' (fun t _ ↦ hγ'_sol t) hγ'_sec
        (fun t _ ↦ (hγ'_tube t).trans (min_le_left _ _))
    have hγ'_u : ∀ t : ℝ, t ≤ 0 → γ' t = γ_u c' ε t :=
      hu_uniq c' hc'_m ε hε_u_mem γ' (fun t _ ↦ hγ'_sol t) hγ'_sec
        (fun t _ ↦ (hγ'_tube t).trans (min_le_right _ _))
    have hgap_c' : energyGap f z_minus (γ_u c' ε) (γ_s c' ε) = 0 := by
      rw [energyGap_def, ← hγ'_u 0 le_rfl, ← hγ'_s 0 le_rfl, sub_self]
    have hsp' := hs_prop c' hc'_m ε hε_s_mem
    have hsp := hs_prop (c ε) hc_m ε hε_s_mem
    have hup' := hu_prop c' hc'_m ε hε_u_mem
    have hup := hu_prop (c ε) hc_m ε hε_u_mem
    have hplip := energyGap_param_lipschitz_estimate hf_lip.continuous hω_m hω_p hE_saddle
      hC_dec.le hC_conn.le hC_lip_nn hC₁ hC₂ hC₃ hC₅ hC₆ hε.1.le hε_max_mem.2
      (abs_nonneg (c' - c ε)) hΓ_cont
      (fun t ht ↦ (hΓ_bot_dec t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      (fun t ht ↦ (hΓ_top_dec t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      hsp'.1 hsp'.2.2.1
      (fun t ht ↦ (hsp'.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
      hsp.1 hsp.2.2.1
      (fun t ht ↦ (hsp.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
      (fun t ht ↦ (hsp.2.2.2.2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le))
      (fun t ht ↦ (hs_lip c' hc'_m (c ε) hc_m ε hε_s_mem t ht).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
          (abs_nonneg _)))
      hup'.1 hup'.2.2.1
      (fun t ht ↦ (hup'.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
      hup.1 hup.2.2.1
      (fun t ht ↦ (hup.2.2.2.1 t ht).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
      (fun t ht ↦ (hup.2.2.2.2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le))
      (fun t ht ↦ (hu_lip c' hc'_m (c ε) hc_m ε hε_u_mem t ht).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le)
          (abs_nonneg _)))
      (hh_bd c' hc'_m ε hε_max_mem) (hh_lip c' hc'_m ε hε_max_mem)
      (hh_bd (c ε) hc_m ε hε_max_mem) (hh_lip (c ε) hc_m ε hε_max_mem)
      (hg_zero c' hc'_m).1 (hg_zero c' hc'_m).2 (hg_zero (c ε) hc_m).1 (hg_zero (c ε) hc_m).2
      (hg_lip c' hc'_m) (hg_lip (c ε) hc_m) (hg_param_lip c' hc'_m (c ε) hc_m)
      (hh_exp_w c' hc'_m ε hε_max_mem) (hh_rem_param c' hc'_m (c ε) hc_m ε hε_max_mem)
      (hg_int c' hc'_m) (hg_int (c ε) hc_m)
    rw [hgap_c', hgap_c, zero_sub, zero_sub] at hplip
    have hM_bd : ε * |melnikovIntegral Γ g c' - melnikovIntegral Γ g (c ε)| ≤
        K_lip * ε ^ 2 * |c' - c ε| := by
      have h1 : -(ε * ∫ t : ℝ, (Γ t).2 * g c' (Γ t)) - -(ε * ∫ t : ℝ, (Γ t).2 * g (c ε) (Γ t)) =
          -(ε * (melnikovIntegral Γ g c' - melnikovIntegral Γ g (c ε))) := by
        rw [melnikovIntegral_def, melnikovIntegral_def]; ring
      rw [h1, abs_neg, abs_mul, abs_of_pos hε.1] at hplip
      exact hplip
    have hM_slope' := h_slope_abs c' hc' (c ε) ⟨hc_in.1.le, hc_in.2.le⟩
    have hc_eq : c' = c ε := by
      by_contra hne
      have hpos_d : 0 < |c' - c ε| := abs_pos.2 (sub_ne_zero.2 hne)
      have hε_lt : K_lip * ε < m₀ := by
        have h1 : ε < m₀ / (2 * (K_lip + 1)) := hε.2.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))))
        calc K_lip * ε ≤ (K_lip + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.1.le
          _ < (K_lip + 1) * (m₀ / (2 * (K_lip + 1))) := mul_lt_mul_of_pos_left h1 (by positivity)
          _ = m₀ / 2 := by field_simp
          _ < m₀ := half_lt_self hm₀
      have h1 : ε * (m₀ * |c' - c ε|) ≤ (K_lip * ε) * (ε * |c' - c ε|) :=
        (mul_le_mul_of_nonneg_left hM_slope' hε.1.le).trans (hM_bd.trans_eq (by ring))
      have h2 : ε * (m₀ * |c' - c ε|) ≤ m₀ * ε * |c' - c ε| := le_of_eq (by ring)
      have h3 : (K_lip * ε) * (ε * |c' - c ε|) < m₀ * (ε * |c' - c ε|) :=
        mul_lt_mul_of_pos_right hε_lt (mul_pos hε.1 hpos_d)
      linarith
    refine ⟨hc_eq, fun t ↦ ?_⟩
    have h_conn_tube : ∀ s : ℝ, ‖γ_conn ε s - Γ s‖ ≤ ρ_tube := fun s ↦ by
      have h1 : ε ≤ ρ_tube / (C_conn + 1) :=
        hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hle : C_conn * ε ≤ ρ_tube := calc
        C_conn * ε ≤ (C_conn + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.1.le
        _ ≤ (C_conn + 1) * (ρ_tube / (C_conn + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ρ_tube := mul_div_cancel₀ _ (by positivity)
      exact (herr s).trans hle
    rcases le_total 0 t with ht | ht
    · rw [hγ'_s t ht, hc_eq]
      exact (hs_uniq (c ε) hc_m ε hε_s_mem (γ_conn ε) (fun s _ ↦ hsol s) hsec
        (fun s _ ↦ (h_conn_tube s).trans (min_le_left _ _)) t ht).symm
    · rw [hγ'_u t ht, hc_eq]
      exact (hu_uniq (c ε) hc_m ε hε_u_mem (γ_conn ε) (fun s _ ↦ hsol s) hsec
        (fun s _ ↦ (h_conn_tube s).trans (min_le_right _ _)) t ht).symm

/-- Strict-derivative corollary of `Dynamics.existsUnique_perturbedConnecting_of_simpleZero`:
deduces the uniform slope bound on a neighborhood of `c₀` directly from
`HasStrictDerivAt (melnikovIntegral Γ g) d c₀` with `d ≠ 0`. -/
theorem existsUnique_perturbedConnecting_of_strictDeriv
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzWith L_f f)
    {z_minus ω_minus z_plus ω_plus : ℝ}
    (hz_m : f z_minus = 0) (hω_m : 0 < ω_minus)
    (hf_deriv_m : HasStrictDerivAt f (ω_minus ^ 2) z_minus)
    (hz_p : f z_plus = 0) (hω_p : 0 < ω_plus)
    (hf_deriv_p : HasStrictDerivAt f (ω_plus ^ 2) z_plus)
    (hE_saddle : planarEnergy f z_minus (z_plus, 0) = 0)
    {Γ : ℝ → ℝ × ℝ}
    (hΓ_sol : ∀ t : ℝ, HasDerivAt Γ (planarSecondOrderField f (Γ t)) t)
    (hΓ_bot : Tendsto Γ atBot (𝓝 (z_minus, 0)))
    (hΓ_top : Tendsto Γ atTop (𝓝 (z_plus, 0)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) {ℓ₀ : ℝ}
    (hΓ_sec : ℓ (Γ 0) = ℓ₀) (hΓ_trans : ℓ (planarSecondOrderField f (Γ 0)) ≠ 0)
    {h : ℝ → ℝ → (ℝ × ℝ) → ℝ} {g : ℝ → (ℝ × ℝ) → ℝ}
    {c_lo c_hi c₀ d ε_max C₁ C₂ C₃ C₄ C₅ C₆ : ℝ}
    (hc₀ : c₀ ∈ Ioo c_lo c_hi) (hε_max : 0 < ε_max)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆)
    (hh0 : ∀ c ∈ Icc c_lo c_hi, ∀ u, h c 0 u = 0)
    (hhp_m : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_minus, 0) = 0)
    (hhp_p : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, h c ε (z_plus, 0) = 0)
    (hh_bd : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u, |h c ε u| ≤ C₁ * ε)
    (hh_lip : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u v,
      |h c ε u - h c ε v| ≤ C₂ * ε * ‖u - v‖)
    (hh_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c' ε u - h c'' ε u| ≤ C₄ * ε * |c' - c''|)
    (hh_exp_w : ∀ c ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |h c ε u - ε * g c u| ≤ C₃ * ε ^ 2 * min ‖u - (z_minus, 0)‖ ‖u - (z_plus, 0)‖)
    (hh_rem_param : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ ε ∈ Icc 0 ε_max, ∀ u,
      |(h c' ε u - ε * g c' u) - (h c'' ε u - ε * g c'' u)| ≤ C₅ * ε ^ 2 * |c' - c''|)
    (hg_param_lip : ∀ c' ∈ Icc c_lo c_hi, ∀ c'' ∈ Icc c_lo c_hi, ∀ u v,
      |(g c' u - g c'' u) - (g c' v - g c'' v)| ≤ C₆ * |c' - c''| * ‖u - v‖)
    (hM_zero : melnikovIntegral Γ g c₀ = 0)
    (hM_strict : HasStrictDerivAt (melnikovIntegral Γ g) d c₀) (hd : d ≠ 0) :
    ∃ ε₀ > 0, ε₀ ≤ ε_max ∧ ∃ δ > 0, c₀ - δ ∈ Icc c_lo c_hi ∧ c₀ + δ ∈ Icc c_lo c_hi ∧
      ∃ C_conn > 0, ∃ C_dec > 0, ∃ C_param > 0, ∃ ρ_tube > 0,
      ∃ c : ℝ → ℝ, ∃ γ_conn : ℝ → ℝ → ℝ × ℝ,
        Tendsto c (𝓝[>] 0) (𝓝 c₀) ∧
        ∀ ε ∈ Ioo 0 ε₀,
          c ε ∈ Ioo (c₀ - δ) (c₀ + δ) ∧
          |c ε - c₀| ≤ C_param * ε ∧
          (∀ t : ℝ, HasDerivAt (γ_conn ε)
            (planarSecondOrderField f (γ_conn ε t) + (0, h (c ε) ε (γ_conn ε t))) t) ∧
          ℓ (γ_conn ε 0) = ℓ₀ ∧
          Tendsto (γ_conn ε) atBot (𝓝 (z_minus, 0)) ∧
          Tendsto (γ_conn ε) atTop (𝓝 (z_plus, 0)) ∧
          (∀ t : ℝ, ‖γ_conn ε t - Γ t‖ ≤ C_conn * ε) ∧
          (∀ t : ℝ, t ≤ 0 → ‖γ_conn ε t - (z_minus, 0)‖ ≤
            C_dec * Real.exp ((ω_minus / 2) * t)) ∧
          (∀ t : ℝ, 0 ≤ t → ‖γ_conn ε t - (z_plus, 0)‖ ≤
            C_dec * Real.exp (-(ω_plus / 2) * t)) ∧
          ∀ c' ∈ Icc (c₀ - δ) (c₀ + δ), ∀ γ' : ℝ → ℝ × ℝ,
            (∀ t : ℝ, HasDerivAt γ'
              (planarSecondOrderField f (γ' t) + (0, h c' ε (γ' t))) t) →
            ℓ (γ' 0) = ℓ₀ →
            (∀ t : ℝ, ‖γ' t - Γ t‖ ≤ ρ_tube) →
            c' = c ε ∧ ∀ t : ℝ, γ' t = γ_conn ε t := by
  have hm₀ : 0 < |d| / 2 := half_pos (abs_pos.2 hd)
  have h_little : ∀ᶠ p : ℝ × ℝ in 𝓝 (c₀, c₀),
      ‖melnikovIntegral Γ g p.1 - melnikovIntegral Γ g p.2 - (p.1 - p.2) * d‖ ≤
        (|d| / 2) * ‖p.1 - p.2‖ := by
    have h_o := (Asymptotics.isLittleO_iff.1
      (hasStrictFDerivAt_iff_isLittleO.1 hM_strict.hasStrictFDerivAt)) hm₀
    simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using h_o
  rw [nhds_prod_eq] at h_little
  obtain ⟨u₁, hu₁, u₂, hu₂, h_prod⟩ := Filter.mem_prod_iff.1 h_little
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hu₁
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hu₂
  let δ_M : ℝ := min ((min r₁ r₂) / 2) (min ((c₀ - c_lo) / 2) ((c_hi - c₀) / 2))
  have hδ_M : 0 < δ_M :=
    lt_min (half_pos (lt_min hr₁ hr₂)) (lt_min (half_pos (sub_pos.2 hc₀.1))
      (half_pos (sub_pos.2 hc₀.2)))
  have hδ_lo : c_lo ≤ c₀ - δ_M := by
    have : δ_M ≤ (c₀ - c_lo) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hc₀.1]
  have hδ_hi : c₀ + δ_M ≤ c_hi := by
    have : δ_M ≤ (c_hi - c₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hc₀.2]
  have h_err_bd : ∀ c' ∈ Icc (c₀ - δ_M) (c₀ + δ_M), ∀ c'' ∈ Icc (c₀ - δ_M) (c₀ + δ_M),
      |melnikovIntegral Γ g c'' - melnikovIntegral Γ g c' - (c'' - c') * d| ≤
        (|d| / 2) * |c'' - c'| := by
    intro c' hc' c'' hc''
    have hr1_lt : δ_M < r₁ :=
      (min_le_left _ _).trans_lt ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _))
    have hr2_lt : δ_M < r₂ :=
      (min_le_left _ _).trans_lt ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _))
    have hmem : (c'', c') ∈ u₁ ×ˢ u₂ := by
      refine ⟨hball₁ ?_, hball₂ ?_⟩
      · rw [mem_ball, Real.dist_eq]
        exact (abs_le.2 ⟨by linarith [hc''.1], by linarith [hc''.2]⟩).trans_lt hr1_lt
      · rw [mem_ball, Real.dist_eq]
        exact (abs_le.2 ⟨by linarith [hc'.1], by linarith [hc'.2]⟩).trans_lt hr2_lt
    have hres := h_prod hmem
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hres
    exact hres
  have hM_slope :
      (∀ c' ∈ Icc (c₀ - δ_M) (c₀ + δ_M), ∀ c'' ∈ Icc (c₀ - δ_M) (c₀ + δ_M), c' ≤ c'' →
        (|d| / 2) * (c'' - c') ≤ melnikovIntegral Γ g c'' - melnikovIntegral Γ g c') ∨
      (∀ c' ∈ Icc (c₀ - δ_M) (c₀ + δ_M), ∀ c'' ∈ Icc (c₀ - δ_M) (c₀ + δ_M), c' ≤ c'' →
        (|d| / 2) * (c'' - c') ≤ melnikovIntegral Γ g c' - melnikovIntegral Γ g c'') := by
    rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
    · refine Or.inr fun c' hc' c'' hc'' hle ↦ ?_
      have h1 := h_err_bd c' hc' c'' hc''
      rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_neg hd_neg, abs_le] at h1
      rw [abs_of_neg hd_neg]
      have h_mul : (c'' - c') * d = -(c'' - c') * (-d) := by ring
      have h_div : (-d / 2) * (c'' - c') = (c'' - c') * (-d) / 2 := by ring
      linarith [h1.2, h_mul, h_div]
    · refine Or.inl fun c' hc' c'' hc'' hle ↦ ?_
      have h1 := h_err_bd c' hc' c'' hc''
      rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_pos hd_pos, abs_le] at h1
      rw [abs_of_pos hd_pos]
      have h_mul : (c'' - c') * d = d * (c'' - c') := by ring
      have h_div : (d / 2) * (c'' - c') = (c'' - c') * d / 2 := by ring
      linarith [h1.1, h_mul, h_div]
  obtain ⟨ε₀, hε₀, hε₀_le, δ, hδ, hδ_le, C_conn, hC_conn, C_dec, hC_dec, C_param, hC_param,
      ρ_tube, hρ_tube, c, γ_conn, hc_tend, hprop⟩ :=
    existsUnique_perturbedConnecting_of_simpleZero hf_lip hz_m hω_m hf_deriv_m
      hz_p hω_p hf_deriv_p hE_saddle hΓ_sol hΓ_bot hΓ_top ℓ hΓ_sec hΓ_trans
      hδ_M hδ_lo hδ_hi hm₀ hε_max hC₁ hC₂ hC₃ hC₄ hC₅ hC₆
      hh0 hhp_m hhp_p hh_bd hh_lip hh_param hh_exp_w hh_rem_param hg_param_lip
      hM_zero hM_slope
  exact ⟨ε₀, hε₀, hε₀_le, δ, hδ, ⟨hδ_lo.trans (by linarith), by linarith⟩,
    ⟨by linarith, (by linarith : c₀ + δ ≤ c₀ + δ_M).trans hδ_hi⟩,
    C_conn, hC_conn, C_dec, hC_dec, C_param, hC_param, ρ_tube, hρ_tube, c, γ_conn, hc_tend, hprop⟩

end ConnectingBifurcation

section ConcreteWitness

/-- Clamping cutoff `x ↦ max (-2) (min 2 x)` used in `Dynamics.tanhConnectingWitness`. -/
def witnessClamp (x : ℝ) : ℝ := max (-2) (min 2 x)

theorem witnessClamp_def (x : ℝ) : witnessClamp x = max (-2) (min 2 x) := rfl

private lemma witnessClamp_abs_le (x : ℝ) : |witnessClamp x| ≤ 2 := by
  dsimp [witnessClamp]; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma witnessClamp_lip (x y : ℝ) : |witnessClamp x - witnessClamp y| ≤ |x - y| := by
  have hmin : |min (2 : ℝ) x - min 2 y| ≤ |x - y| := by
    rw [min_def, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y), abs_nonneg (x - y)]
  dsimp [witnessClamp]
  rw [max_comm (-2) (min 2 x), max_comm (-2) (min 2 y)]
  exact (abs_max_sub_max_le_abs (min 2 x) (min 2 y) (-2)).trans hmin

private lemma witnessClamp_neg (x : ℝ) : witnessClamp (-x) = -witnessClamp x := by
  dsimp [witnessClamp]; rw [min_def, min_def, max_def, max_def]
  split_ifs <;> linarith

private lemma witnessClamp_eq_self {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) : witnessClamp x = x := by
  dsimp [witnessClamp]; rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Cubic double-well nonlinearity `2 z^3 - 2 z` cut off outside `[-2, 2]`. -/
def witnessField (z : ℝ) : ℝ := 2 * (witnessClamp z) ^ 3 - 2 * witnessClamp z

@[simp]
theorem witnessField_apply (z : ℝ) :
    witnessField z = 2 * (witnessClamp z) ^ 3 - 2 * witnessClamp z := rfl

/-- Explicit heteroclinic orbit `t ↦ (tanh t, sech² t)` for `witnessField`. -/
noncomputable def witnessOrbit (t : ℝ) : ℝ × ℝ := (Real.tanh t, (Real.cosh t)⁻¹ ^ 2)

@[simp]
theorem witnessOrbit_apply (t : ℝ) :
    witnessOrbit t = (Real.tanh t, (Real.cosh t)⁻¹ ^ 2) := rfl

/-- Parameterized damping perturbation `ε (c - 1) clamp(y)` for `witnessField`. -/
def witnessForcing (c ε : ℝ) (u : ℝ × ℝ) : ℝ := ε * (c - 1) * witnessClamp u.2

@[simp]
theorem witnessForcing_apply (c ε : ℝ) (u : ℝ × ℝ) :
    witnessForcing c ε u = ε * (c - 1) * witnessClamp u.2 := rfl

private def witnessFirstOrder (c : ℝ) (u : ℝ × ℝ) : ℝ := (c - 1) * witnessClamp u.2

/-- Concrete `[Nontrivial]` heteroclinic witness for
`Dynamics.existsUnique_perturbedConnecting_of_simpleZero` on `z'' = 2 z^3 - 2 z` (cut off
outside `[-2, 2]`), connecting `(-1, 0)` to `(1, 0)` along `(tanh t, sech² t)` with
`h c ε (z, y) = ε * (c - 1) * clamp(y)`. -/
theorem tanhConnectingWitness :
    ∃ ε₀ > 0, ∃ δ > 0, ∃ C_conn > 0, ∃ C_dec > 0, ∃ C_param > 0, ∃ ρ_tube > 0,
      ∃ c : ℝ → ℝ, ∃ γ_conn : ℝ → ℝ → ℝ × ℝ,
        Tendsto c (𝓝[>] 0) (𝓝 1) ∧
        ∀ ε ∈ Ioo 0 ε₀,
          c ε ∈ Ioo (1 - δ) (1 + δ) ∧
          |c ε - 1| ≤ C_param * ε ∧
          (∀ t : ℝ, HasDerivAt (γ_conn ε)
            (planarSecondOrderField witnessField (γ_conn ε t) +
              (0, witnessForcing (c ε) ε (γ_conn ε t))) t) ∧
          (γ_conn ε 0).1 = 0 ∧
          Tendsto (γ_conn ε) atBot (𝓝 (-1, 0)) ∧
          Tendsto (γ_conn ε) atTop (𝓝 (1, 0)) ∧
          (∀ t : ℝ, ‖γ_conn ε t - witnessOrbit t‖ ≤ C_conn * ε) ∧
          (∀ t : ℝ, t ≤ 0 → ‖γ_conn ε t - (-1, 0)‖ ≤ C_dec * Real.exp t) ∧
          (∀ t : ℝ, 0 ≤ t → ‖γ_conn ε t - (1, 0)‖ ≤ C_dec * Real.exp (-t)) ∧
          ∀ c' ∈ Icc (1 - δ) (1 + δ), ∀ γ' : ℝ → ℝ × ℝ,
            (∀ t : ℝ, HasDerivAt γ'
              (planarSecondOrderField witnessField (γ' t) +
                (0, witnessForcing c' ε (γ' t))) t) →
            (γ' 0).1 = 0 →
            (∀ t : ℝ, ‖γ' t - witnessOrbit t‖ ≤ ρ_tube) →
            c' = c ε ∧ ∀ t : ℝ, γ' t = γ_conn ε t := by
  have hf_lip : LipschitzWith 26 witnessField := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    let u := witnessClamp z₁; let v := witnessClamp z₂
    have hu := witnessClamp_abs_le z₁; have hv := witnessClamp_abs_le z₂
    have hfac : witnessField z₁ - witnessField z₂ =
        (u - v) * (2 * (u ^ 2 + u * v + v ^ 2) - 2) := by
      dsimp [witnessField, u, v]; ring
    have hbd : |2 * (u ^ 2 + u * v + v ^ 2) - 2| ≤ 26 := by
      have h1 : |u * v| ≤ 4 := by
        rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg v]
      have h2 : u ^ 2 ≤ 4 := by nlinarith [abs_le.1 hu]
      have h3 : v ^ 2 ≤ 4 := by nlinarith [abs_le.1 hv]
      calc |2 * (u ^ 2 + u * v + v ^ 2) - 2|
          ≤ |2 * (u ^ 2 + u * v + v ^ 2)| + |(2 : ℝ)| := abs_sub _ _
        _ = 2 * |u ^ 2 + u * v + v ^ 2| + 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (|u ^ 2| + |u * v| + |v ^ 2|) + 2 := by
            gcongr; exact abs_add_three _ _ _
        _ = 2 * (u ^ 2 + |u * v| + v ^ 2) + 2 := by
            rw [abs_of_nonneg (sq_nonneg u), abs_of_nonneg (sq_nonneg v)]
        _ ≤ 26 := by linarith
    rw [hfac, abs_mul]
    calc |u - v| * |2 * (u ^ 2 + u * v + v ^ 2) - 2| ≤ |u - v| * 26 :=
          mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = 26 * |witnessClamp z₁ - witnessClamp z₂| := by ring
      _ ≤ 26 * |z₁ - z₂| := mul_le_mul_of_nonneg_left (witnessClamp_lip z₁ z₂) (by norm_num)
  have hf_deriv : ∀ {z : ℝ}, z ∈ Ioo (-2 : ℝ) 2 →
      HasStrictDerivAt witnessField (6 * z ^ 2 - 2) z := fun {z} hz ↦ by
    have hraw : HasStrictDerivAt (fun x : ℝ ↦ 2 * x ^ 3 - 2 * x) (6 * z ^ 2 - 2) z := by
      have h1 := ((hasStrictDerivAt_pow 3 z).const_mul (2 : ℝ)).sub
        ((hasStrictDerivAt_id z).const_mul (2 : ℝ))
      exact h1.congr_deriv (by simp; ring)
    refine hraw.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    dsimp only [witnessField]
    rw [witnessClamp_eq_self (Ioo_subset_Icc_self hx)]
  have hz_m : witnessField (-1) = 0 := by
    dsimp [witnessField]; rw [witnessClamp_eq_self (by norm_num)]; norm_num
  have hz_p : witnessField 1 = 0 := by
    dsimp [witnessField]; rw [witnessClamp_eq_self (by norm_num)]; norm_num
  have hfd_m : HasStrictDerivAt witnessField (2 ^ 2) (-1) := by
    convert hf_deriv (by norm_num : (-1 : ℝ) ∈ Ioo (-2) 2) using 1; norm_num
  have hfd_p : HasStrictDerivAt witnessField (2 ^ 2) 1 := by
    convert hf_deriv (by norm_num : (1 : ℝ) ∈ Ioo (-2) 2) using 1; norm_num
  have hE_sad : planarEnergy witnessField (-1) (1, 0) = 0 := by
    rw [planarEnergy_def]
    have hodd : ∀ t : ℝ, witnessField (-t) = -witnessField t := fun t ↦ by
      dsimp [witnessField]; rw [witnessClamp_neg]; ring
    have hint : (∫ t in (-1 : ℝ)..1, witnessField t) = 0 := by
      have h1 := intervalIntegral.integral_comp_neg witnessField (a := (-1 : ℝ)) (b := 1)
      simp_rw [hodd, intervalIntegral.integral_neg, neg_neg] at h1
      linarith
    rw [hint]; norm_num
  have hΓ_sol : ∀ t : ℝ,
      HasDerivAt witnessOrbit (planarSecondOrderField witnessField (witnessOrbit t)) t := by
    intro t
    have htanh_d : HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
      have heq : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
      rw [heq]
      convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne' using 1
      have hsq := Real.cosh_sq_sub_sinh_sq t
      field_simp [(Real.cosh_pos t).ne']
      linarith
    have hsech_d : HasDerivAt (fun s ↦ (Real.cosh s)⁻¹ ^ 2)
        (2 * (Real.tanh t) ^ 3 - 2 * Real.tanh t) t := by
      have hc2 : HasDerivAt (fun s ↦ Real.cosh s ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
        simpa using (Real.hasDerivAt_cosh t).fun_pow 2
      have hinv2 := hc2.inv (pow_ne_zero 2 (Real.cosh_pos t).ne')
      have heq : (fun s ↦ (Real.cosh s)⁻¹ ^ 2) = fun s ↦ (Real.cosh s ^ 2)⁻¹ := by
        ext s; rw [inv_pow]
      rw [heq]
      refine hinv2.congr_deriv ?_
      have hsq := Real.cosh_sq_sub_sinh_sq t
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos t).ne']
      rw [← sub_add_cancel (Real.cosh t ^ 2) (Real.sinh t ^ 2), hsq]
      ring
    have htanh_lt : |Real.tanh t| < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
        div_lt_one (Real.cosh_pos t)]
      have hsq := Real.cosh_sq_sub_sinh_sq t
      rw [← sq_lt_sq₀ (abs_nonneg _) (Real.cosh_pos t).le, sq_abs]
      linarith [sq_nonneg (Real.sinh t)]
    have hcl : witnessClamp (Real.tanh t) = Real.tanh t :=
      witnessClamp_eq_self
        ⟨by linarith [(abs_lt.1 htanh_lt).1], by linarith [(abs_lt.1 htanh_lt).2]⟩
    refine (htanh_d.prodMk hsech_d).congr_deriv ?_
    ext <;> simp [witnessOrbit, witnessField, hcl]
  have htend_tanh_top : Tendsto Real.tanh atTop (𝓝 1) := by
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
      convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop zero_lt_two) using 2
      simp [neg_mul]
    have hnum : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h2
    have hden : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-2 * t)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h2
    have hdiv : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)))
        atTop (𝓝 ((1 - 0) / (1 + 0))) := hnum.div hden (by norm_num)
    simp only [sub_zero, add_zero, div_one] at hdiv
    refine hdiv.congr fun t ↦ ?_
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hmul : Real.exp (-2 * t) = Real.exp (-t) / Real.exp t := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hmul]; field_simp [hexp]
  have htend_sech_top : Tendsto (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ 2 * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2
    have hinv : Tendsto (fun t : ℝ ↦ (Real.cosh t)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero (fun t ↦ (inv_pos.2 (Real.cosh_pos t)).le) (fun t ↦ ?_) h0
      rw [Real.cosh_eq, inv_div]
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      nlinarith [Real.exp_pos t, Real.exp_pos (-t), Real.exp_neg t,
        show Real.exp t * Real.exp (-t) = 1 by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]]
    simpa using hinv.pow 2
  have hΓ_top : Tendsto witnessOrbit atTop (𝓝 (1, 0)) := htend_tanh_top.prodMk_nhds htend_sech_top
  have hΓ_bot : Tendsto witnessOrbit atBot (𝓝 (-1, 0)) := by
    have ht1 : Tendsto (fun t ↦ -Real.tanh t) atTop (𝓝 (-1)) := htend_tanh_top.neg
    exact (ht1.prodMk_nhds htend_sech_top).comp tendsto_neg_atBot_atTop |>.congr fun t ↦ by
      simp [witnessOrbit, Real.tanh_neg, Real.cosh_neg]
  let ℓ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hΓ_sec : ℓ (witnessOrbit 0) = 0 := by simp [ℓ, witnessOrbit]
  have hΓ_trans : ℓ (planarSecondOrderField witnessField (witnessOrbit 0)) ≠ 0 := by
    simp [ℓ, witnessOrbit]
  have h_pos_I : ∃ I > 0, ∀ c : ℝ,
      melnikovIntegral witnessOrbit witnessFirstOrder c = (c - 1) * I := by
    let φ : ℝ → ℝ := fun t ↦ ((witnessOrbit t).2) ^ 2
    have hg_id : ∀ c t, (witnessOrbit t).2 * witnessFirstOrder c (witnessOrbit t) = (c - 1) * φ t :=
      fun c t ↦ by
        have hmem : (witnessOrbit t).2 ∈ Icc (-2 : ℝ) 2 := by
          have h1 : 0 < (Real.cosh t)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.2 (Real.cosh_pos t))
          have h2 : (Real.cosh t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh t)
          have h3 : (Real.cosh t)⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.2 (Real.cosh_pos t)]
          dsimp [witnessOrbit]; exact ⟨by linarith, by linarith⟩
        dsimp [witnessFirstOrder, φ]
        dsimp only [witnessOrbit] at hmem
        rw [witnessClamp_eq_self hmem]; ring
    have h_int_dec : ∃ C_Γ > 0, (∀ t ≤ 0, ‖witnessOrbit t - (-1, 0)‖ ≤ C_Γ * Real.exp t) ∧
        (∀ t ≥ 0, ‖witnessOrbit t - (1, 0)‖ ≤ C_Γ * Real.exp (-t)) := by
      simpa using exists_unperturbedConnecting_decay hf_lip hz_m zero_lt_two hfd_m hz_p zero_lt_two
        hfd_p hΓ_sol hΓ_bot hΓ_top ℓ hΓ_sec hΓ_trans
    obtain ⟨C_Γ, hC_Γ, hbot_d, htop_d⟩ := h_int_dec
    have hφ_int : Integrable φ := by
      have h_m := melnikovIntegral_integrable_and_lipschitz_connecting (z_minus := -1) (z_plus := 1)
        zero_lt_two zero_lt_two hC_Γ.le (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) ≤ 2)
        (continuous_iff_continuousAt.2 fun t ↦ (hΓ_sol t).continuousAt)
        (fun t ht ↦ (hbot_d t ht).trans_eq (by ring_nf))
        (fun t ht ↦ (htop_d t ht).trans_eq (by ring_nf))
        (g := witnessFirstOrder) (c_lo := 0) (c_hi := 2)
        (fun c hc u ↦ by
          dsimp [witnessFirstOrder]; rw [abs_mul]
          exact (mul_le_mul (by rw [abs_le]; constructor <;> linarith [hc.1, hc.2])
            (witnessClamp_abs_le u.2) (abs_nonneg _) zero_le_one).trans_eq (by norm_num))
        (fun c hc u v ↦ by
          dsimp [witnessFirstOrder]; rw [← mul_sub, abs_mul]
          have h1 : |c - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
          have h2 : |u.2 - v.2| ≤ ‖u - v‖ := le_max_right _ _
          exact (mul_le_mul h1 ((witnessClamp_lip u.2 v.2).trans h2) (abs_nonneg _)
            zero_le_one).trans_eq (by ring))
        (fun c' hc' c'' hc'' u ↦ by
          dsimp [witnessFirstOrder]
          rw [show (c' - 1) * witnessClamp u.2 - (c'' - 1) * witnessClamp u.2 =
            (c' - c'') * witnessClamp u.2 by ring, abs_mul]
          exact (mul_le_mul_of_nonneg_left (witnessClamp_abs_le u.2) (abs_nonneg _)).trans_eq
            (by ring))
      have h2 := h_m.1 2 (by norm_num)
      refine h2.congr (ae_of_all _ fun t ↦ ?_)
      have h2_id := hg_id 2 t
      rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at h2_id
      dsimp only [φ] at h2_id
      exact h2_id
    have hI_pos : 0 < ∫ t : ℝ, φ t := by
      have hφ_cont : Continuous φ := by
        dsimp [φ, witnessOrbit]; fun_prop (disch := exact fun t ↦ (Real.cosh_pos t).ne')
      have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦ sq_nonneg _
      have h01_pos : 0 < ∫ t in (0 : ℝ)..1, φ t :=
        intervalIntegral.integral_pos zero_lt_one hφ_cont.continuousOn
          (fun t _ ↦ hφ_nn t) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ, witnessOrbit]⟩
      have h_set : ∫ t in Ioc (0 : ℝ) 1, φ t ≤ ∫ t : ℝ, φ t :=
        setIntegral_le_integral hφ_int (ae_of_all _ hφ_nn)
      rw [← intervalIntegral.integral_of_le zero_le_one] at h_set
      exact h01_pos.trans_le h_set
    refine ⟨∫ t : ℝ, φ t, hI_pos, fun c ↦ ?_⟩
    rw [melnikovIntegral_def]
    simp_rw [hg_id c, integral_const_mul]
  obtain ⟨I, hI_pos, hM_eq⟩ := h_pos_I
  obtain ⟨ε₀, hε₀, _, δ, hδ, _, C_conn, hC_conn, C_dec, hC_dec, C_param, hC_param, ρ_tube,
      hρ_tube, c, γ_conn, hc_tend, hprop⟩ :=
    existsUnique_perturbedConnecting_of_simpleZero hf_lip hz_m zero_lt_two hfd_m
      hz_p zero_lt_two hfd_p hE_sad hΓ_sol hΓ_bot hΓ_top ℓ hΓ_sec hΓ_trans
      (h := witnessForcing) (g := witnessFirstOrder)
      (c_lo := 0) (c_hi := 2) (c₀ := 1) (δ_M := 1 / 2) (m₀ := I) (ε_max := 1)
      (C₁ := 2) (C₂ := 1) (C₃ := 0) (C₄ := 2) (C₅ := 0) (C₆ := 1)
      (by norm_num) (by norm_num) (by norm_num) hI_pos zero_lt_one
      (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
      (fun c hc u ↦ by simp [witnessForcing])
      (fun c hc ε hε ↦ by simp [witnessForcing, witnessClamp])
      (fun c hc ε hε ↦ by simp [witnessForcing, witnessClamp])
      (fun c hc ε hε u ↦ by
        dsimp [witnessForcing]; rw [abs_mul, abs_mul, abs_of_nonneg hε.1]
        have hc1 : |c - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hc1 hε.1) (witnessClamp_abs_le u.2)
          (abs_nonneg _) (mul_nonneg hε.1 zero_le_one)).trans_eq (by ring))
      (fun c hc ε hε u v ↦ by
        dsimp [witnessForcing]
        rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hε.1]
        have hc1 : |c - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
        have h2 : |u.2 - v.2| ≤ ‖u - v‖ := le_max_right _ _
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hc1 hε.1)
          ((witnessClamp_lip u.2 v.2).trans h2) (abs_nonneg _)
          (mul_nonneg hε.1 zero_le_one)).trans_eq (by ring))
      (fun c' hc' c'' hc'' ε hε u ↦ by
        dsimp [witnessForcing]
        rw [show ε * (c' - 1) * witnessClamp u.2 - ε * (c'' - 1) * witnessClamp u.2 =
          ε * (c' - c'') * witnessClamp u.2 by ring, abs_mul, abs_mul, abs_of_nonneg hε.1]
        exact (mul_le_mul_of_nonneg_left (witnessClamp_abs_le u.2)
          (mul_nonneg hε.1 (abs_nonneg _))).trans_eq (by ring))
      (fun c hc ε hε u ↦ by
        dsimp [witnessForcing, witnessFirstOrder]
        rw [show ε * (c - 1) * witnessClamp u.2 - ε * ((c - 1) * witnessClamp u.2) = 0 by ring,
          abs_zero]
        positivity)
      (fun c' hc' c'' hc'' ε hε u ↦ by
        dsimp [witnessForcing, witnessFirstOrder]
        rw [show ε * (c' - 1) * witnessClamp u.2 - ε * ((c' - 1) * witnessClamp u.2) -
            (ε * (c'' - 1) * witnessClamp u.2 - ε * ((c'' - 1) * witnessClamp u.2)) = 0 by ring,
          abs_zero]
        positivity)
      (fun c' hc' c'' hc'' u v ↦ by
        dsimp [witnessFirstOrder]
        rw [show (c' - 1) * witnessClamp u.2 - (c'' - 1) * witnessClamp u.2 -
            ((c' - 1) * witnessClamp v.2 - (c'' - 1) * witnessClamp v.2) =
          (c' - c'') * (witnessClamp u.2 - witnessClamp v.2) by ring, abs_mul]
        have h2 : |u.2 - v.2| ≤ ‖u - v‖ := le_max_right _ _
        exact (mul_le_mul_of_nonneg_left ((witnessClamp_lip u.2 v.2).trans h2)
          (abs_nonneg _)).trans_eq (by ring))
      (by simp [hM_eq])
      (Or.inl fun c' _ c'' _ hle ↦ by
        rw [hM_eq c'', hM_eq c']; exact le_of_eq (by ring))
  refine ⟨ε₀, hε₀, δ, hδ, C_conn, hC_conn, C_dec, hC_dec, C_param, hC_param, ρ_tube, hρ_tube,
    c, γ_conn, hc_tend, fun ε hε ↦ ?_⟩
  obtain ⟨hc_in, hc_d, hsol, hsec, hbot, htop, herr, hbot_d, htop_d, huniq⟩ := hprop ε hε
  refine ⟨hc_in, hc_d, hsol, hsec, hbot, htop, herr, ?_, ?_, fun c' hc' γ' hγ'_s hγ'_sec hγ'_t ↦ ?_⟩
  · intro t ht; simpa using hbot_d t ht
  · intro t ht; simpa using htop_d t ht
  · exact huniq c' hc' γ' hγ'_s hγ'_sec hγ'_t

end ConcreteWitness

end Dynamics

module

public import PaperLib.NumericalAnalysis.SemiLagrangian.MonotoneInterpolator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Modified Patankar Semi-Lagrangian Schemes, Kružkov Doubling, and Feedback Reconstruction

This module develops the backward semi-Lagrangian Hamilton–Jacobi–Bellman (HJB) scheme and its
Modified Patankar Semi-Lagrangian (MPSL) specialization on `EuclideanSpace ℝ ι`, proves
$O(\sqrt{\Delta t} + \Delta x / \sqrt{\Delta t})$ convergence under standard Lean axioms via
spatial Kružkov variable doubling (`NumericalAnalysis.slBellmanGrid_error_le` and
`NumericalAnalysis.mpslGrid_error_le`), and formalizes the fully discrete finite-control-grid MPSL
scheme and unconditionally positive, mass-conserving MPE optimal control-trajectory reconstruction
with concrete `Fin 2` and `Fin 3` witnesses.

## Main declarations

- **Backward semi-Lagrangian Bellman scheme & Kružkov doubling convergence**:
  `NumericalAnalysis.slBellmanGrid`, `NumericalAnalysis.slBellmanGrid_terminal`,
  `NumericalAnalysis.slBellmanGrid_step`, `NumericalAnalysis.mpslGrid`,
  `NumericalAnalysis.mpslGrid_def`, `NumericalAnalysis.abs_slBellmanGrid_le`,
  `NumericalAnalysis.slBellmanGrid_error_le`, `NumericalAnalysis.mpslGrid_error_le`.
- **Discrete finite-control MPSL & MPE optimal control-trajectory reconstruction**:
  `NumericalAnalysis.discreteMPSLGrid`, `NumericalAnalysis.discreteMPSLGrid_terminal`,
  `NumericalAnalysis.discreteMPSLGrid_step`, `NumericalAnalysis.discreteMPSLGrid_node_indep`,
  `NumericalAnalysis.mpeFeedbackControl`, `NumericalAnalysis.mpeFeedbackTrajectory`,
  `NumericalAnalysis.mpeFeedbackTrajectory_nonneg`, `NumericalAnalysis.mpeFeedbackTrajectory_pos`,
  `NumericalAnalysis.sum_mpeFeedbackTrajectory`,
  `NumericalAnalysis.mpeFeedbackTrajectory_mem_subsimplex`,
  `NumericalAnalysis.mpeFeedbackTrajectory_mem_omegaBox`,
  `NumericalAnalysis.mpeFeedbackTrajectory_cached_eq`.
- **Concrete witnesses**: `NumericalAnalysis.mpsl_finTwo_exact_convergence_witness`,
  `NumericalAnalysis.mpsl_finThree_feedback_witness`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace NumericalAnalysis

/-! ### Backward semi-Lagrangian Bellman scheme and spatial Kružkov doubling convergence -/

section SemiLagrangianConvergence

/-- Auxiliary backward-time step recursion for `NumericalAnalysis.slBellmanGrid`. -/
noncomputable def slBellmanGridGo {ι κ U : Type*}
    (t₀ tf : ℝ) (nBar : ℕ) (A : Set U) (nodes : κ → EuclideanSpace ℝ ι)
    (step : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ) : ℕ → κ → ℝ
  | 0, j => φ (nodes j)
  | k + 1, j =>
      let Δt := (tf - t₀) / (nBar : ℝ)
      sInf ((fun a ↦ interp (slBellmanGridGo t₀ tf nBar A nodes step interp ℓ φ k)
          (step Δt (nodes j) a) +
        Δt * ℓ (nodes j) a (t₀ + ((nBar - k : ℕ) : ℝ) * Δt)) '' A)

/-- Backward-in-time semi-Lagrangian Bellman iteration on a spatial grid `nodes : κ → E` over
`nBar` uniform time steps of length `Δt = (tf - t₀) / nBar`. -/
noncomputable def slBellmanGrid {ι κ U : Type*}
    (t₀ tf : ℝ) (nBar : ℕ) (A : Set U) (nodes : κ → EuclideanSpace ℝ ι)
    (step : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ)
    (n : ℕ) (i : κ) : ℝ :=
  slBellmanGridGo t₀ tf nBar A nodes step interp ℓ φ (nBar - n) i

/-- Terminal grid condition `slBellmanGrid ... nBar i = φ (nodes i)`. -/
@[simp, grind =]
theorem slBellmanGrid_terminal {ι κ U : Type*}
    (t₀ tf : ℝ) (nBar : ℕ) (A : Set U) (nodes : κ → EuclideanSpace ℝ ι)
    (step : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ) (i : κ) :
    slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ nBar i = φ (nodes i) := by
  simp [slBellmanGrid, slBellmanGridGo]

/-- Backward dynamic-programming recursion for `slBellmanGrid` at any step `n < nBar`. -/
theorem slBellmanGrid_step {ι κ U : Type*}
    (t₀ tf : ℝ) {nBar n : ℕ} (hn : n < nBar) (A : Set U) (nodes : κ → EuclideanSpace ℝ ι)
    (step : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ) (i : κ) :
    let Δt := (tf - t₀) / (nBar : ℝ)
    slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ n i =
      sInf ((fun a ↦ interp (slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ (n + 1))
          (step Δt (nodes i) a) +
        Δt * ℓ (nodes i) a (t₀ + ((n + 1 : ℕ) : ℝ) * Δt)) '' A) := by
  have h1 : nBar - n = (nBar - (n + 1)) + 1 := by omega
  have h2 : nBar - (nBar - (n + 1)) = n + 1 := by omega
  dsimp only [slBellmanGrid]
  rw [h1, slBellmanGridGo, h2]; rfl

/-- Modified Patankar Semi-Lagrangian (MPSL) backward Bellman scheme. -/
noncomputable def mpslGrid {ι κ U : Type*} [Fintype ι] [DecidableEq ι]
    (t₀ tf : ℝ) (nBar : ℕ) (A : Set U) (nodes : κ → EuclideanSpace ℝ ι)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ) : ℕ → κ → ℝ :=
  slBellmanGrid t₀ tf nBar A nodes
    (fun Δt x a ↦ eucMpeStep Δt (P x ⊙ Pc a) (D x ⊙ Dc a) x) interp ℓ φ

/-- Definitional expansion of `NumericalAnalysis.mpslGrid`. -/
theorem mpslGrid_def {ι κ U : Type*} [Fintype ι] [DecidableEq ι]
    (t₀ tf : ℝ) (nBar : ℕ) (A : Set U) (nodes : κ → EuclideanSpace ℝ ι)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ) :
    mpslGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ =
      slBellmanGrid t₀ tf nBar A nodes
        (fun Δt x a ↦ eucMpeStep Δt (P x ⊙ Pc a) (D x ⊙ Dc a) x) interp ℓ φ := rfl

/-- Uniform $\ell^\infty$ stability bound `|V_n i| ≤ M_φ + (nBar - n) * Δt * M_ℓ`. -/
theorem abs_slBellmanGrid_le {ι κ U : Type*} [Fintype ι]
    {t₀ tf : ℝ} (ht : t₀ < tf) {nBar : ℕ} (hnBar : 1 ≤ nBar)
    {D : Set (EuclideanSpace ℝ ι)} {A : Set U} (hA : A.Nonempty)
    {nodes : κ → EuclideanSpace ℝ ι} {Δx C_I : ℝ}
    {step : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι}
    {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ}
    {ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    {M_ℓ M_φ : ℝ}
    (hI : IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp)
    (hstep_mem : ∀ x ∈ D, ∀ a ∈ A, step ((tf - t₀) / (nBar : ℝ)) x a ∈ D)
    (hℓ_bnd : ∀ x ∈ D, ∀ a ∈ A, ∀ t ∈ Set.Icc t₀ tf, |ℓ x a t| ≤ M_ℓ)
    (hφ_bnd : ∀ x ∈ D, |φ x| ≤ M_φ) :
    ∀ {n : ℕ}, n ≤ nBar → ∀ i : κ,
      |slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ n i| ≤
        M_φ + ((nBar - n : ℕ) : ℝ) * ((tf - t₀) / (nBar : ℝ)) * M_ℓ := by
  let Δt := (tf - t₀) / (nBar : ℝ)
  have hnBar_pos : (0 : ℝ) < (nBar : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔt_pos : 0 < Δt := div_pos (sub_pos.mpr ht) hnBar_pos
  have haux : ∀ k ≤ nBar, ∀ i : κ,
      |slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ (nBar - k) i| ≤
        M_φ + (k : ℝ) * Δt * M_ℓ := by
    intro k; induction k with
    | zero =>
      intro _ i; simp only [Nat.sub_zero, slBellmanGrid_terminal, Nat.cast_zero, zero_mul, add_zero]
      exact hφ_bnd (nodes i) (hI.2.1 i)
    | succ k ih =>
      intro hk i
      have hn_lt : nBar - (k + 1) < nBar := by omega
      have hsucc : nBar - (k + 1) + 1 = nBar - k := by omega
      rw [slBellmanGrid_step t₀ tf hn_lt, hsucc]
      let B := M_φ + (k : ℝ) * Δt * M_ℓ
      have ht_mem : t₀ + ((nBar - k : ℕ) : ℝ) * Δt ∈ Set.Icc t₀ tf := by
        have hT : (nBar : ℝ) * Δt = tf - t₀ := mul_div_cancel₀ _ hnBar_pos.ne'
        have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le nBar k)) hΔt_pos.le
        exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (nBar - k)) hΔt_pos.le], by linarith⟩
      have hterm : ∀ a ∈ A, |interp (slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ (nBar - k))
            (step Δt (nodes i) a) +
          Δt * ℓ (nodes i) a (t₀ + ((nBar - k : ℕ) : ℝ) * Δt)| ≤ B + Δt * M_ℓ := fun a ha ↦ by
        have h1 := hI.abs_interp_le (ih (by omega)) (hstep_mem (nodes i) (hI.2.1 i) a ha)
        have h2 : |Δt * ℓ (nodes i) a (t₀ + ((nBar - k : ℕ) : ℝ) * Δt)| ≤ Δt * M_ℓ := by
          rw [abs_mul, abs_of_pos hΔt_pos]
          exact mul_le_mul_of_nonneg_left (hℓ_bnd (nodes i) (hI.2.1 i) a ha _ ht_mem) hΔt_pos.le
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      obtain ⟨a₀, ha₀⟩ := hA
      have hbdd : BddBelow ((fun a ↦ interp
            (slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ (nBar - k)) (step Δt (nodes i) a) +
          Δt * ℓ (nodes i) a (t₀ + ((nBar - k : ℕ) : ℝ) * Δt)) '' A) :=
        ⟨-(B + Δt * M_ℓ), by rintro _ ⟨a, ha, rfl⟩; exact (abs_le.mp (hterm a ha)).1⟩
      rw [show M_φ + ((k + 1 : ℕ) : ℝ) * Δt * M_ℓ = B + Δt * M_ℓ by dsimp [B]; push_cast; ring,
        abs_le]
      exact ⟨le_csInf ⟨_, a₀, ha₀, rfl⟩
          (by rintro _ ⟨a, ha, rfl⟩; exact (abs_le.mp (hterm a ha)).1),
        (csInf_le hbdd ⟨a₀, ha₀, rfl⟩).trans (abs_le.mp (hterm a₀ ha₀)).2⟩
  intro n hn i
  simpa [show nBar - (nBar - n) = n by omega] using haux (nBar - n) (Nat.sub_le _ _) i

private lemma kruzkov_step_alg {d ε ε' Δt Δx C_I M_F L_F C_S L_ℓ T : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hΔt : 0 < Δt) (hΔtT : Δt ≤ T)
    (hMF : 0 ≤ M_F) (hLF : 0 ≤ L_F) (hCS : 0 ≤ C_S)
    (hstep_eps : ε' = ε * Real.exp ((C_S + 2 * L_F + L_F * M_F + 1) * Δt)) :
    d ^ 2 / (2 * ε') + (2 * d * C_S * Δt ^ 2 + (2 * M_F + C_S * T) ^ 2 * Δt ^ 2) / (2 * ε') +
      C_I * Δx ^ 2 / (2 * ε') + Δt * ((L_F * d / ε' + L_ℓ) * (d + M_F * Δt) + L_ℓ * Δt) ≤
    d ^ 2 / (2 * ε) +
      (((2 * M_F + C_S * T) ^ 2 + (C_S + L_F * M_F) * T) * Δt ^ 2 + C_I * Δx ^ 2) / (2 * ε') +
      Δt * (L_ℓ ^ 2 * ε' / 2 + L_ℓ * (M_F + 1) * Δt) := by
  let K := C_S + 2 * L_F + L_F * M_F + 1
  have h2ε' : 0 < 2 * ε' := mul_pos two_pos hε'
  have hcoeff : (1 + K * Δt) / (2 * ε') ≤ 1 / (2 * ε) := by
    rw [hstep_eps, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (K * Δt))
      (show (0 : ℝ) ≤ 2 * ε by positivity)
    linarith
  have hquad : (1 + K * Δt) * (d ^ 2 / (2 * ε')) ≤ d ^ 2 / (2 * ε) := by
    have h := mul_le_mul_of_nonneg_left hcoeff (sq_nonneg d)
    linarith [show d ^ 2 * ((1 + K * Δt) / (2 * ε')) = (1 + K * Δt) * (d ^ 2 / (2 * ε')) by ring,
      show d ^ 2 * (1 / (2 * ε)) = d ^ 2 / (2 * ε) by ring]
  have hY1 : d * Δt / ε' ≤ d ^ 2 / (2 * ε') + Δt ^ 2 / (2 * ε') := by
    have h0 : d * Δt ≤ d ^ 2 / 2 + Δt ^ 2 / 2 := by nlinarith [sq_nonneg (d - Δt)]
    have h1 := div_le_div_of_nonneg_right h0 hε'.le
    linarith [show (d ^ 2 / 2 + Δt ^ 2 / 2) / ε' = d ^ 2 / (2 * ε') + Δt ^ 2 / (2 * ε') by
      field_simp]
  have hY2 : L_ℓ * d ≤ d ^ 2 / (2 * ε') + L_ℓ ^ 2 * ε' / 2 := by
    have hsq : 0 ≤ (d - L_ℓ * ε') ^ 2 / (2 * ε') := div_nonneg (sq_nonneg _) h2ε'.le
    linarith [show d ^ 2 / (2 * ε') + L_ℓ ^ 2 * ε' / 2 - L_ℓ * d =
      (d - L_ℓ * ε') ^ 2 / (2 * ε') by field_simp; ring]
  have hΔt3 : Δt * (Δt ^ 2 / (2 * ε')) ≤ T * Δt ^ 2 / (2 * ε') := by
    rw [show Δt * (Δt ^ 2 / (2 * ε')) = Δt * Δt ^ 2 / (2 * ε') by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΔtT (sq_nonneg Δt)) h2ε'.le
  have hCS_t : 2 * d * C_S * Δt ^ 2 / (2 * ε') ≤
      C_S * Δt * (d ^ 2 / (2 * ε')) + C_S * T * Δt ^ 2 / (2 * ε') := by
    have h1 : 2 * d * C_S * Δt ^ 2 / (2 * ε') = C_S * Δt * (d * Δt / ε') := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hY1 (mul_nonneg hCS hΔt.le)
    have h3 := mul_le_mul_of_nonneg_left hΔt3 hCS
    linarith [show C_S * (T * Δt ^ 2 / (2 * ε')) = C_S * T * Δt ^ 2 / (2 * ε') by ring,
      show C_S * Δt * (d ^ 2 / (2 * ε') + Δt ^ 2 / (2 * ε')) =
        C_S * Δt * (d ^ 2 / (2 * ε')) + C_S * (Δt * (Δt ^ 2 / (2 * ε'))) by ring]
  have hLF_t : Δt * (L_F * d / ε' * (M_F * Δt)) ≤
      L_F * M_F * Δt * (d ^ 2 / (2 * ε')) + L_F * M_F * T * Δt ^ 2 / (2 * ε') := by
    have h1 : Δt * (L_F * d / ε' * (M_F * Δt)) = L_F * M_F * Δt * (d * Δt / ε') := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hY1 (mul_nonneg (mul_nonneg hLF hMF) hΔt.le)
    have h3 := mul_le_mul_of_nonneg_left hΔt3 (mul_nonneg hLF hMF)
    linarith [show L_F * M_F * (T * Δt ^ 2 / (2 * ε')) = L_F * M_F * T * Δt ^ 2 / (2 * ε') by ring,
      show L_F * M_F * Δt * (d ^ 2 / (2 * ε') + Δt ^ 2 / (2 * ε')) =
        L_F * M_F * Δt * (d ^ 2 / (2 * ε')) + L_F * M_F * (Δt * (Δt ^ 2 / (2 * ε'))) by ring]
  have hLℓ_t := mul_le_mul_of_nonneg_left hY2 hΔt.le
  have hLF_sq : Δt * (L_F * d / ε' * d) = 2 * L_F * Δt * (d ^ 2 / (2 * ε')) := by field_simp
  have hsplit : (2 * d * C_S * Δt ^ 2 + (2 * M_F + C_S * T) ^ 2 * Δt ^ 2) / (2 * ε') =
      2 * d * C_S * Δt ^ 2 / (2 * ε') + (2 * M_F + C_S * T) ^ 2 * Δt ^ 2 / (2 * ε') := add_div ..
  have hsplit2 : (((2 * M_F + C_S * T) ^ 2 + (C_S + L_F * M_F) * T) * Δt ^ 2 + C_I * Δx ^ 2) /
      (2 * ε') = (2 * M_F + C_S * T) ^ 2 * Δt ^ 2 / (2 * ε') + C_S * T * Δt ^ 2 / (2 * ε') +
      L_F * M_F * T * Δt ^ 2 / (2 * ε') + C_I * Δx ^ 2 / (2 * ε') := by ring
  have hlin : Δt * ((L_F * d / ε' + L_ℓ) * (d + M_F * Δt) + L_ℓ * Δt) =
      Δt * (L_F * d / ε' * d) + Δt * (L_F * d / ε' * (M_F * Δt)) +
      Δt * (L_ℓ * d) + Δt * (L_ℓ * (M_F + 1) * Δt) := by ring
  have hcomb : d ^ 2 / (2 * ε') + C_S * Δt * (d ^ 2 / (2 * ε')) +
      2 * L_F * Δt * (d ^ 2 / (2 * ε')) + L_F * M_F * Δt * (d ^ 2 / (2 * ε')) +
      Δt * (d ^ 2 / (2 * ε')) = (1 + K * Δt) * (d ^ 2 / (2 * ε')) := by dsimp [K]; ring
  rw [hsplit, hsplit2, hlin, hLF_sq]; linarith

private lemma kruzkov_quad_geom {ι : Type*} [Fintype ι]
    {x y y' fx sx : EuclideanSpace ℝ ι} {Δt T M_F C_S : ℝ}
    (hΔt : 0 < Δt) (hΔtT : Δt ≤ T) (hMF : 0 ≤ M_F) (hCS : 0 ≤ C_S)
    (hfx : ‖fx‖ ≤ M_F) (hcons : ‖sx - (x + Δt • fx)‖ ≤ C_S * Δt ^ 2)
    (hy' : ‖y' - y‖ ≤ M_F * Δt) :
    ‖sx - y'‖ ^ 2 ≤ ‖x - y‖ ^ 2 + 2 * ⟪x - y, Δt • fx - (y' - y)⟫_ℝ +
      2 * ‖x - y‖ * C_S * Δt ^ 2 + (2 * M_F + C_S * T) ^ 2 * Δt ^ 2 := by
  let r := sx - (x + Δt • fx)
  let δ := (sx - x) - (y' - y)
  have h1 : ‖sx - x‖ ≤ M_F * Δt + C_S * Δt ^ 2 := by
    rw [show sx - x = Δt • fx + r by dsimp [r]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ hcons)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hΔt, mul_comm]
    exact mul_le_mul_of_nonneg_right hfx hΔt.le
  have hCSΔ : C_S * Δt ^ 2 ≤ C_S * T * Δt := by
    rw [sq, show C_S * (Δt * Δt) = C_S * Δt * Δt by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔtT hCS) hΔt.le
  have hδ_norm : ‖δ‖ ≤ (2 * M_F + C_S * T) * Δt := by
    have hsub := (norm_sub_le (sx - x) (y' - y)).trans (add_le_add h1 hy'); linarith
  have hT_nonneg : 0 ≤ T := hΔt.le.trans hΔtT
  have hδ_sq : ‖δ‖ ^ 2 ≤ (2 * M_F + C_S * T) ^ 2 * Δt ^ 2 := by
    have hM1 : 0 ≤ (2 * M_F + C_S * T) * Δt := by positivity
    nlinarith [norm_nonneg δ]
  have hinner : ⟪x - y, r⟫_ℝ ≤ ‖x - y‖ * (C_S * Δt ^ 2) :=
    (real_inner_le_norm (x - y) r).trans (mul_le_mul_of_nonneg_left hcons (norm_nonneg _))
  have hsplit : sx - y' = (x - y) + δ := by dsimp [δ]; abel
  have hδ_eq : δ = (Δt • fx - (y' - y)) + r := by dsimp [δ, r]; abel
  rw [hsplit, norm_add_sq_real, show ⟪x - y, δ⟫_ℝ = ⟪x - y, Δt • fx - (y' - y)⟫_ℝ + ⟪x - y, r⟫_ℝ by
    rw [hδ_eq, inner_add_right]]
  linarith

private lemma kruzkov_upper_step {ι κ U : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} {A : Set U} {nodes : κ → EuclideanSpace ℝ ι}
    {F : EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι}
    {step : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι}
    {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ}
    {ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ}
    {v : EuclideanSpace ℝ ι → ℝ → ℝ} {W_next : κ → ℝ}
    {t₁ t₂ Δt T Δx C_I M_F L_F C_S L_ℓ ε₁ ε₂ B_next V_cur η : ℝ}
    (hΔt : 0 < Δt) (htdiff : t₂ - t₁ = Δt) (hΔtT : Δt ≤ T)
    (hMF : 0 ≤ M_F) (hLF : 0 ≤ L_F) (hCS : 0 ≤ C_S) (hLℓ : 0 ≤ L_ℓ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hstep_eps : ε₂ = ε₁ * Real.exp ((C_S + 2 * L_F + L_F * M_F + 1) * Δt))
    (hI : IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp)
    {j : κ} {y : EuclideanSpace ℝ ι}
    (hF_bnd : ∀ z ∈ D, ∀ a ∈ A, ‖F z a‖ ≤ M_F)
    (hF_lip : ∀ z₁ ∈ D, ∀ z₂ ∈ D, ∀ a ∈ A, ‖F z₁ a - F z₂ a‖ ≤ L_F * ‖z₁ - z₂‖)
    (hstep_mem : ∀ a ∈ A, step Δt (nodes j) a ∈ D)
    (hstep_cons : ∀ a ∈ A, ‖step Δt (nodes j) a - (nodes j + Δt • F (nodes j) a)‖ ≤ C_S * Δt ^ 2)
    (hℓ_lip : ∀ z ∈ D, ∀ a ∈ A, ∀ s ∈ Set.Icc t₁ t₂,
      |ℓ (nodes j) a t₂ - ℓ z a s| ≤ L_ℓ * (‖nodes j - z‖ + |t₂ - s|))
    (hV_le : ∀ a ∈ A, V_cur ≤ interp W_next (step Δt (nodes j) a) + Δt * ℓ (nodes j) a t₂)
    (hih : ∀ j' : κ, ∀ y' ∈ D, W_next j' - v y' t₂ - ‖nodes j' - y'‖ ^ 2 / (2 * ε₂) ≤ B_next)
    {α : ℝ → U} {γ : ℝ → EuclideanSpace ℝ ι}
    (hαγ : ∀ s ∈ Set.Icc t₁ t₂, α s ∈ A ∧ γ s ∈ D)
    (hγ_int : ∀ s ∈ Set.Icc t₁ t₂,
      IntervalIntegrable (fun τ ↦ F (γ τ) (α τ)) MeasureTheory.volume t₁ s ∧
      γ s = y + ∫ τ in t₁..s, F (γ τ) (α τ))
    (hℓ_int : IntervalIntegrable (fun τ ↦ ℓ (γ τ) (α τ) τ) MeasureTheory.volume t₁ t₂)
    (hdpp : (∫ s in t₁..t₂, ℓ (γ s) (α s) s) + v (γ t₂) t₂ ≤ v y t₁ + η) :
    V_cur - v y t₁ - ‖nodes j - y‖ ^ 2 / (2 * ε₁) ≤ B_next +
      (((2 * M_F + C_S * T) ^ 2 + (C_S + L_F * M_F) * T) * Δt ^ 2 + C_I * Δx ^ 2) / (2 * ε₂) +
      Δt * (L_ℓ ^ 2 * ε₂ / 2 + L_ℓ * (M_F + 1) * Δt) + η := by
  have hx : nodes j ∈ D := hI.2.1 j
  have ht_le : t₁ ≤ t₂ := by linarith
  let y' := γ t₂
  have hy'_D : y' ∈ D := (hαγ t₂ ⟨ht_le, le_rfl⟩).2
  have hγ_dist : ∀ s ∈ Set.Icc t₁ t₂, ‖γ s - y‖ ≤ M_F * Δt := fun s hs ↦ by
    rw [show γ s - y = ∫ τ in t₁..s, F (γ τ) (α τ) by rw [(hγ_int s hs).2]; abel]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := s) (C := M_F)
      (f := fun τ ↦ F (γ τ) (α τ)) fun τ hτ ↦ by
        rw [Set.uIoc_of_le hs.1] at hτ
        have hτ' : τ ∈ Set.Icc t₁ t₂ := ⟨hτ.1.le, hτ.2.trans hs.2⟩
        exact hF_bnd (γ τ) (hαγ τ hτ').2 (α τ) (hαγ τ hτ').1
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hMF)
  let p := (1 / ε₂) • (nodes j - y)
  let M_1 := 2 * M_F + C_S * T
  let C_lhs := V_cur - v y' t₂ - B_next - ‖nodes j - y‖ ^ 2 / (2 * ε₂) -
    (2 * ‖nodes j - y‖ * C_S * Δt ^ 2 + M_1 ^ 2 * Δt ^ 2) / (2 * ε₂) -
    C_I * Δx ^ 2 / (2 * ε₂) + ⟪p, y' - y⟫_ℝ
  let B_err := (L_F * ‖nodes j - y‖ / ε₂ + L_ℓ) * (‖nodes j - y‖ + M_F * Δt) + L_ℓ * Δt
  have hs_le : ∀ s ∈ Set.Icc t₁ t₂,
      C_lhs / Δt ≤ ⟪p, F (γ s) (α s)⟫_ℝ + ℓ (γ s) (α s) s + B_err := fun s hs ↦ by
    have ha : α s ∈ A := (hαγ s hs).1
    have hstep_D := hstep_mem (α s) ha
    have hW_le : ∀ j' : κ, W_next j' ≤ ‖nodes j' - y'‖ ^ 2 / (2 * ε₂) + (v y' t₂ + B_next) :=
      fun j' ↦ by linarith [hih j' y' hy'_D]
    have hinterp_le : interp W_next (step Δt (nodes j) (α s)) ≤
        ‖step Δt (nodes j) (α s) - y'‖ ^ 2 / (2 * ε₂) + C_I * Δx ^ 2 / (2 * ε₂) +
        (v y' t₂ + B_next) := by
      have h1 := hI.2.2.1 hW_le (step Δt (nodes j) (α s)) hstep_D
      rw [hI.interp_add_const _ _ hstep_D] at h1
      linarith [(abs_le.mp (hI.abs_interp_sq_div_sub_le hε₂ y' hstep_D)).2]
    have hgeom := kruzkov_quad_geom hΔt hΔtT hMF hCS (hF_bnd (nodes j) hx (α s) ha)
      (hstep_cons (α s) ha) (hγ_dist t₂ ⟨ht_le, le_rfl⟩)
    have hdiv := div_le_div_of_nonneg_right hgeom (by positivity : (0 : ℝ) ≤ 2 * ε₂)
    have hsmul : ⟪p, Δt • F (nodes j) (α s) - (y' - y)⟫_ℝ =
        2 * ⟪nodes j - y, Δt • F (nodes j) (α s) - (y' - y)⟫_ℝ / (2 * ε₂) := by
      dsimp [p]; rw [real_inner_smul_left]; field_simp
    have hinner_split : ⟪p, Δt • F (nodes j) (α s) - (y' - y)⟫_ℝ =
        Δt * ⟪p, F (nodes j) (α s)⟫_ℝ - ⟪p, y' - y⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right]
    have hdiv_eq : (‖nodes j - y‖ ^ 2 + 2 * ⟪nodes j - y, Δt • F (nodes j) (α s) - (y' - y)⟫_ℝ +
          2 * ‖nodes j - y‖ * C_S * Δt ^ 2 + M_1 ^ 2 * Δt ^ 2) / (2 * ε₂) =
        ‖nodes j - y‖ ^ 2 / (2 * ε₂) +
        2 * ⟪nodes j - y, Δt • F (nodes j) (α s) - (y' - y)⟫_ℝ / (2 * ε₂) +
        (2 * ‖nodes j - y‖ * C_S * Δt ^ 2 + M_1 ^ 2 * Δt ^ 2) / (2 * ε₂) := by ring
    have hClhs_le : C_lhs ≤ Δt * ⟪p, F (nodes j) (α s)⟫_ℝ + Δt * ℓ (nodes j) (α s) t₂ := by
      have hVm := hV_le (α s) ha; dsimp [C_lhs, M_1] at hdiv_eq ⊢; linarith
    have hdist_xγ : ‖nodes j - γ s‖ ≤ ‖nodes j - y‖ + M_F * Δt :=
      (show ‖nodes j - γ s‖ ≤ ‖nodes j - y‖ + ‖γ s - y‖ by
        rw [show nodes j - γ s = (nodes j - y) - (γ s - y) by abel]; exact norm_sub_le _ _).trans
        (add_le_add le_rfl (hγ_dist s hs))
    have hnorm_p : ‖p‖ = ‖nodes j - y‖ / ε₂ := by
      dsimp [p]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hε₂)]; ring
    have hF_diff : ⟪p, F (nodes j) (α s)⟫_ℝ ≤ ⟪p, F (γ s) (α s)⟫_ℝ +
        L_F * ‖nodes j - y‖ / ε₂ * (‖nodes j - y‖ + M_F * Δt) := by
      have h1 := real_inner_le_norm p (F (nodes j) (α s) - F (γ s) (α s))
      rw [inner_sub_right, hnorm_p] at h1
      have h3 := mul_le_mul_of_nonneg_left
        ((hF_lip (nodes j) hx (γ s) (hαγ s hs).2 (α s) ha).trans
          (mul_le_mul_of_nonneg_left hdist_xγ hLF))
        (div_nonneg (norm_nonneg (nodes j - y)) hε₂.le)
      linarith [show ‖nodes j - y‖ / ε₂ * (L_F * (‖nodes j - y‖ + M_F * Δt)) =
        L_F * ‖nodes j - y‖ / ε₂ * (‖nodes j - y‖ + M_F * Δt) by ring]
    have hℓ_diff : ℓ (nodes j) (α s) t₂ ≤ ℓ (γ s) (α s) s +
        L_ℓ * (‖nodes j - y‖ + M_F * Δt) + L_ℓ * Δt := by
      have h1 := (abs_le.mp (hℓ_lip (γ s) (hαγ s hs).2 (α s) ha s hs)).2
      have hst : |t₂ - s| ≤ Δt := by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1]
      nlinarith [hdist_xγ, hLℓ]
    rw [div_le_iff₀ hΔt]
    have hcomb_s : ⟪p, F (nodes j) (α s)⟫_ℝ + ℓ (nodes j) (α s) t₂ ≤
        ⟪p, F (γ s) (α s)⟫_ℝ + ℓ (γ s) (α s) s + B_err := by dsimp [B_err]; linarith
    linarith [mul_le_mul_of_nonneg_left hcomb_s hΔt.le]
  have hF_int := (hγ_int t₂ ⟨ht_le, le_rfl⟩).1
  have hinner_int : IntervalIntegrable (fun τ ↦ ⟪p, F (γ τ) (α τ)⟫_ℝ)
      MeasureTheory.volume t₁ t₂ :=
    ⟨(innerSL ℝ p).integrable_comp hF_int.1, (innerSL ℝ p).integrable_comp hF_int.2⟩
  have hinner_eq : (∫ τ in t₁..t₂, ⟪p, F (γ τ) (α τ)⟫_ℝ) = ⟪p, y' - y⟫_ℝ := by
    have hy'_eq : y' - y = ∫ τ in t₁..t₂, F (γ τ) (α τ) := by
      dsimp [y']; rw [(hγ_int t₂ ⟨ht_le, le_rfl⟩).2]; abel
    have hcomm := (innerSL ℝ p).intervalIntegral_comp_comm hF_int
    simpa only [innerSL_apply_apply, ← hy'_eq] using hcomm
  have hmono := intervalIntegral.integral_mono_on ht_le intervalIntegrable_const
    ((hinner_int.add hℓ_int).add intervalIntegrable_const) hs_le
  rw [intervalIntegral.integral_const, smul_eq_mul, htdiff, mul_div_cancel₀ _ hΔt.ne',
    intervalIntegral.integral_add (hinner_int.add hℓ_int) intervalIntegrable_const,
    intervalIntegral.integral_add hinner_int hℓ_int, hinner_eq,
    intervalIntegral.integral_const, smul_eq_mul, htdiff] at hmono
  have halg := kruzkov_step_alg (d := ‖nodes j - y‖) (Δx := Δx) (C_I := C_I) (L_ℓ := L_ℓ)
    hε₁ hε₂ hΔt hΔtT hMF hLF hCS hstep_eps
  dsimp [C_lhs, B_err, M_1] at hmono; linarith

private lemma kruzkov_lower_step {ι κ U : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} {nodes : κ → EuclideanSpace ℝ ι}
    {F : EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι}
    {step : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι}
    {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ}
    {ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ}
    {v : EuclideanSpace ℝ ι → ℝ → ℝ} {W_next : κ → ℝ}
    {t₁ t₂ Δt T Δx C_I M_F L_F C_S L_ℓ ε₁ ε₂ B_next : ℝ}
    (hΔt : 0 < Δt) (htdiff : t₂ - t₁ = Δt) (hΔtT : Δt ≤ T)
    (hMF : 0 ≤ M_F) (hLF : 0 ≤ L_F) (hCS : 0 ≤ C_S) (hLℓ : 0 ≤ L_ℓ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hstep_eps : ε₂ = ε₁ * Real.exp ((C_S + 2 * L_F + L_F * M_F + 1) * Δt))
    (hI : IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp)
    {j : κ} {y : EuclideanSpace ℝ ι} {a : U}
    (hF_bnd : ∀ z ∈ D, ‖F z a‖ ≤ M_F)
    (hF_lip : ∀ z ∈ D, ‖F (nodes j) a - F z a‖ ≤ L_F * ‖nodes j - z‖)
    (hstep_mem : step Δt (nodes j) a ∈ D)
    (hstep_cons : ‖step Δt (nodes j) a - (nodes j + Δt • F (nodes j) a)‖ ≤ C_S * Δt ^ 2)
    (hℓ_lip : ∀ z ∈ D, ∀ s ∈ Set.Icc t₁ t₂,
      |ℓ z a s - ℓ (nodes j) a t₂| ≤ L_ℓ * (‖z - nodes j‖ + |s - t₂|))
    (hih : ∀ j' : κ, ∀ y' ∈ D, v y' t₂ - W_next j' - ‖nodes j' - y'‖ ^ 2 / (2 * ε₂) ≤ B_next)
    {γ : ℝ → EuclideanSpace ℝ ι} (hγ_D : ∀ s ∈ Set.Icc t₁ t₂, γ s ∈ D)
    (hγ_int : ∀ s ∈ Set.Icc t₁ t₂,
      IntervalIntegrable (fun τ ↦ F (γ τ) a) MeasureTheory.volume t₁ s ∧
      γ s = y + ∫ τ in t₁..s, F (γ τ) a)
    (hℓ_int : IntervalIntegrable (fun τ ↦ ℓ (γ τ) a τ) MeasureTheory.volume t₁ t₂)
    (hdpp : v y t₁ ≤ (∫ s in t₁..t₂, ℓ (γ s) a s) + v (γ t₂) t₂) :
    v y t₁ - ‖nodes j - y‖ ^ 2 / (2 * ε₁) - (B_next +
      (((2 * M_F + C_S * T) ^ 2 + (C_S + L_F * M_F) * T) * Δt ^ 2 + C_I * Δx ^ 2) / (2 * ε₂) +
      Δt * (L_ℓ ^ 2 * ε₂ / 2 + L_ℓ * (M_F + 1) * Δt)) ≤
      interp W_next (step Δt (nodes j) a) + Δt * ℓ (nodes j) a t₂ := by
  have hx : nodes j ∈ D := hI.2.1 j
  have ht_le : t₁ ≤ t₂ := by linarith
  let y' := γ t₂
  have hy'_D : y' ∈ D := hγ_D t₂ ⟨ht_le, le_rfl⟩
  have hγ_dist : ∀ s ∈ Set.Icc t₁ t₂, ‖γ s - y‖ ≤ M_F * Δt := fun s hs ↦ by
    rw [show γ s - y = ∫ τ in t₁..s, F (γ τ) a by rw [(hγ_int s hs).2]; abel]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := s) (C := M_F)
      (f := fun τ ↦ F (γ τ) a) fun τ hτ ↦ by
        rw [Set.uIoc_of_le hs.1] at hτ
        exact hF_bnd (γ τ) (hγ_D τ ⟨hτ.1.le, hτ.2.trans hs.2⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hMF)
  have hinterp_ge : v y' t₂ - B_next - ‖step Δt (nodes j) a - y'‖ ^ 2 / (2 * ε₂) -
      C_I * Δx ^ 2 / (2 * ε₂) ≤ interp W_next (step Δt (nodes j) a) := by
    have hW_ge : ∀ j' : κ, (-(1 / (2 * ε₂))) * ‖nodes j' - y'‖ ^ 2 + (v y' t₂ - B_next) ≤
        W_next j' := fun j' ↦ by
      linarith [hih j' y' hy'_D,
        show -(1 / (2 * ε₂)) * ‖nodes j' - y'‖ ^ 2 = -(‖nodes j' - y'‖ ^ 2 / (2 * ε₂)) by ring]
    have h1 := hI.2.2.1 hW_ge (step Δt (nodes j) a) hstep_mem
    rw [hI.2.2.2.1 (-(1 / (2 * ε₂))) (v y' t₂ - B_next) _ _ hstep_mem] at h1
    have h3 := div_le_div_of_nonneg_right
      (abs_le.mp (hI.2.2.2.2 y' (step Δt (nodes j) a) hstep_mem)).2
      (by positivity : (0 : ℝ) ≤ 2 * ε₂)
    linarith [show -(1 / (2 * ε₂)) * interp (fun i ↦ ‖nodes i - y'‖ ^ 2) (step Δt (nodes j) a) =
        -(interp (fun i ↦ ‖nodes i - y'‖ ^ 2) (step Δt (nodes j) a) / (2 * ε₂)) by ring,
      show (interp (fun i ↦ ‖nodes i - y'‖ ^ 2) (step Δt (nodes j) a) -
          ‖step Δt (nodes j) a - y'‖ ^ 2) / (2 * ε₂) =
        interp (fun i ↦ ‖nodes i - y'‖ ^ 2) (step Δt (nodes j) a) / (2 * ε₂) -
          ‖step Δt (nodes j) a - y'‖ ^ 2 / (2 * ε₂) by ring]
  have hgeom := kruzkov_quad_geom hΔt hΔtT hMF hCS (hF_bnd (nodes j) hx) hstep_cons
    (hγ_dist t₂ ⟨ht_le, le_rfl⟩)
  have hF_int := (hγ_int t₂ ⟨ht_le, le_rfl⟩).1
  have hnorm_diff_F : ‖Δt • F (nodes j) a - (y' - y)‖ ≤
      L_F * (‖nodes j - y‖ + M_F * Δt) * Δt := by
    have hy'_eq : y' - y = ∫ τ in t₁..t₂, F (γ τ) a := by
      dsimp [y']; rw [(hγ_int t₂ ⟨ht_le, le_rfl⟩).2]; abel
    have hdiff_F : Δt • F (nodes j) a - (y' - y) = ∫ τ in t₁..t₂, (F (nodes j) a - F (γ τ) a) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hF_int,
        intervalIntegral.integral_const, htdiff, hy'_eq]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
      (C := L_F * (‖nodes j - y‖ + M_F * Δt)) (f := fun τ ↦ F (nodes j) a - F (γ τ) a) fun s hs ↦ by
        rw [Set.uIoc_of_le ht_le] at hs
        have hs' : s ∈ Set.Icc t₁ t₂ := ⟨hs.1.le, hs.2⟩
        have hdist_xγ : ‖nodes j - γ s‖ ≤ ‖nodes j - y‖ + M_F * Δt :=
          (show ‖nodes j - γ s‖ ≤ ‖nodes j - y‖ + ‖γ s - y‖ by
            rw [show nodes j - γ s = (nodes j - y) - (γ s - y) by abel]
            exact norm_sub_le _ _).trans (add_le_add le_rfl (hγ_dist s hs'))
        exact (hF_lip (γ s) (hγ_D s hs')).trans (mul_le_mul_of_nonneg_left hdist_xγ hLF)
    rw [abs_of_nonneg (sub_nonneg.mpr ht_le), htdiff] at h1
    rwa [hdiff_F]
  have hinner_F : 2 * ⟪nodes j - y, Δt • F (nodes j) a - (y' - y)⟫_ℝ / (2 * ε₂) ≤
      Δt * (L_F * ‖nodes j - y‖ / ε₂ * (‖nodes j - y‖ + M_F * Δt)) := by
    have h1 := (real_inner_le_norm (nodes j - y) (Δt • F (nodes j) a - (y' - y))).trans
      (mul_le_mul_of_nonneg_left hnorm_diff_F (norm_nonneg _))
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
      (by positivity : (0 : ℝ) ≤ 2 * ε₂)
    have hne : ε₂ ≠ 0 := hε₂.ne'
    linarith [show 2 * (‖nodes j - y‖ * (L_F * (‖nodes j - y‖ + M_F * Δt) * Δt)) / (2 * ε₂) =
      Δt * (L_F * ‖nodes j - y‖ / ε₂ * (‖nodes j - y‖ + M_F * Δt)) by field_simp]
  have hℓ_int_le : (∫ s in t₁..t₂, ℓ (γ s) a s) - Δt * ℓ (nodes j) a t₂ ≤
      Δt * (L_ℓ * (‖nodes j - y‖ + M_F * Δt) + L_ℓ * Δt) := by
    rw [show (∫ s in t₁..t₂, ℓ (γ s) a s) - Δt * ℓ (nodes j) a t₂ =
        ∫ s in t₁..t₂, (ℓ (γ s) a s - ℓ (nodes j) a t₂) by
      rw [intervalIntegral.integral_sub hℓ_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, htdiff]]
    have hmono := intervalIntegral.integral_mono_on ht_le (hℓ_int.sub intervalIntegrable_const)
      intervalIntegrable_const (g := fun _ ↦ L_ℓ * (‖nodes j - y‖ + M_F * Δt) + L_ℓ * Δt)
      fun s hs ↦ by
        have h1 := (abs_le.mp (hℓ_lip (γ s) (hγ_D s hs) s hs)).2
        have hdist_γx : ‖γ s - nodes j‖ ≤ ‖nodes j - y‖ + M_F * Δt := by
          rw [norm_sub_rev, show nodes j - γ s = (nodes j - y) - (γ s - y) by abel]
          exact (norm_sub_le _ _).trans (add_le_add le_rfl (hγ_dist s hs))
        have hst : |s - t₂| ≤ Δt := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1]
        nlinarith [hdist_γx, hLℓ]
    rwa [intervalIntegral.integral_const, smul_eq_mul, htdiff] at hmono
  have hdiv := div_le_div_of_nonneg_right hgeom (by positivity : (0 : ℝ) ≤ 2 * ε₂)
  have hdiv_eq : (‖nodes j - y‖ ^ 2 + 2 * ⟪nodes j - y, Δt • F (nodes j) a - (y' - y)⟫_ℝ +
        2 * ‖nodes j - y‖ * C_S * Δt ^ 2 + (2 * M_F + C_S * T) ^ 2 * Δt ^ 2) / (2 * ε₂) =
      ‖nodes j - y‖ ^ 2 / (2 * ε₂) + 2 * ⟪nodes j - y, Δt • F (nodes j) a - (y' - y)⟫_ℝ / (2 * ε₂) +
      (2 * ‖nodes j - y‖ * C_S * Δt ^ 2 + (2 * M_F + C_S * T) ^ 2 * Δt ^ 2) / (2 * ε₂) := by ring
  have halg := kruzkov_step_alg (d := ‖nodes j - y‖) (Δx := Δx) (C_I := C_I) (L_ℓ := L_ℓ)
    hε₁ hε₂ hΔt hΔtT hMF hLF hCS hstep_eps
  have hlin2 : Δt * ((L_F * ‖nodes j - y‖ / ε₂ + L_ℓ) * (‖nodes j - y‖ + M_F * Δt) + L_ℓ * Δt) =
      Δt * (L_F * ‖nodes j - y‖ / ε₂ * (‖nodes j - y‖ + M_F * Δt)) +
      Δt * (L_ℓ * (‖nodes j - y‖ + M_F * Δt) + L_ℓ * Δt) := by ring
  linarith

private lemma kruzkov_final_bound {T Δt Δx nBar_r C_quad C_I L_ℓ M_F L_φ E_T ε₀ ε_end steps : ℝ}
    (hT : 0 < T) (hΔt : 0 < Δt) (hΔtT : Δt ≤ T) (hΔx : 0 < Δx)
    (hCquad : 0 ≤ C_quad) (hCI : 0 ≤ C_I) (hLℓ : 0 ≤ L_ℓ) (hMF : 0 ≤ M_F) (hET : 0 ≤ E_T)
    (hsteps : steps ≤ nBar_r) (hnΔt : nBar_r * Δt = T)
    (hε₀ : ε₀ = Real.sqrt Δt + Δx / Real.sqrt Δt) (hε_end : ε_end ≤ ε₀ * E_T) :
    L_φ ^ 2 * ε_end / 2 + steps *
      ((2 * C_quad * Δt ^ 2 + C_I * Δx ^ 2) / (2 * ε₀) +
        Δt * (L_ℓ ^ 2 * (ε₀ * E_T) / 2 + L_ℓ * (M_F + 1) * Δt)) ≤
      (L_φ ^ 2 * E_T / 2 + T * (C_quad + C_I / 2 + L_ℓ ^ 2 * E_T / 2 +
        L_ℓ * (M_F + 1) * Real.sqrt T) + 1) * ε₀ := by
  have hsqrt : 0 < Real.sqrt Δt := Real.sqrt_pos.mpr hΔt
  have hε₀_pos : 0 < ε₀ := by rw [hε₀]; positivity
  have hQ_nn : 0 ≤ (2 * C_quad * Δt ^ 2 + C_I * Δx ^ 2) / (2 * ε₀) +
      Δt * (L_ℓ ^ 2 * (ε₀ * E_T) / 2 + L_ℓ * (M_F + 1) * Δt) := by positivity
  have h1 : L_φ ^ 2 * ε_end / 2 ≤ (L_φ ^ 2 * E_T / 2) * ε₀ := by
    have := mul_le_mul_of_nonneg_left hε_end (sq_nonneg L_φ)
    linarith [show (L_φ ^ 2 * E_T / 2) * ε₀ = L_φ ^ 2 * (ε₀ * E_T) / 2 by ring]
  have h2 := mul_le_mul_of_nonneg_right hsteps hQ_nn
  have hΔt_div : Δt / ε₀ ≤ ε₀ := by
    have hsq : Δt / ε₀ ≤ Real.sqrt Δt := (div_le_iff₀ hε₀_pos).mpr <|
      (Real.mul_self_sqrt hΔt.le).symm.trans_le <| mul_le_mul_of_nonneg_left
        (by rw [hε₀]; linarith [div_pos hΔx hsqrt]) hsqrt.le
    exact hsq.trans (by rw [hε₀]; linarith [div_pos hΔx hsqrt])
  have hΔx_div : Δx ^ 2 / (Δt * ε₀) ≤ ε₀ := by
    rw [show Δx ^ 2 / (Δt * ε₀) = (Δx / Real.sqrt Δt) ^ 2 / ε₀ by
      rw [div_pow, Real.sq_sqrt hΔt.le, div_div], div_le_iff₀ hε₀_pos]
    nlinarith [div_pos hΔx hsqrt, show Δx / Real.sqrt Δt ≤ ε₀ by rw [hε₀]; linarith]
  have hΔt_sqrtT : Δt ≤ Real.sqrt T * ε₀ :=
    (Real.mul_self_sqrt hΔt.le).symm.trans_le <| mul_le_mul (Real.sqrt_le_sqrt hΔtT)
      (by rw [hε₀]; linarith [div_pos hΔx hsqrt]) hsqrt.le (Real.sqrt_nonneg T)
  have hnQ : nBar_r * ((2 * C_quad * Δt ^ 2 + C_I * Δx ^ 2) / (2 * ε₀) +
        Δt * (L_ℓ ^ 2 * (ε₀ * E_T) / 2 + L_ℓ * (M_F + 1) * Δt)) =
      T * (C_quad * (Δt / ε₀) + (C_I / 2) * (Δx ^ 2 / (Δt * ε₀)) +
        (L_ℓ ^ 2 * E_T / 2) * ε₀ + L_ℓ * (M_F + 1) * Δt) := by
    rw [show nBar_r = T / Δt by rw [eq_div_iff hΔt.ne', hnΔt]]
    have hne1 : ε₀ ≠ 0 := hε₀_pos.ne'
    have hne2 : Δt ≠ 0 := hΔt.ne'
    field_simp; ring
  have hinner : C_quad * (Δt / ε₀) + (C_I / 2) * (Δx ^ 2 / (Δt * ε₀)) +
        (L_ℓ ^ 2 * E_T / 2) * ε₀ + L_ℓ * (M_F + 1) * Δt ≤
      (C_quad + C_I / 2 + L_ℓ ^ 2 * E_T / 2 + L_ℓ * (M_F + 1) * Real.sqrt T) * ε₀ :=
    (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hΔt_div hCquad)
      (mul_le_mul_of_nonneg_left hΔx_div (by positivity))) le_rfl)
      (mul_le_mul_of_nonneg_left hΔt_sqrtT (by positivity))).trans_eq (by ring)
  have hnQ_le := hnQ.trans_le (mul_le_mul_of_nonneg_left hinner hT.le)
  have hsum := add_le_add h1 (h2.trans hnQ_le)
  linarith [show (L_φ ^ 2 * E_T / 2 + T * (C_quad + C_I / 2 + L_ℓ ^ 2 * E_T / 2 +
      L_ℓ * (M_F + 1) * Real.sqrt T) + 1) * ε₀ =
    (L_φ ^ 2 * E_T / 2) * ε₀ +
      T * ((C_quad + C_I / 2 + L_ℓ ^ 2 * E_T / 2 + L_ℓ * (M_F + 1) * Real.sqrt T) * ε₀) + ε₀ by
      ring]

/-- **$O(\sqrt{\Delta t} + \Delta x / \sqrt{\Delta t})$ Semi-Lagrangian Bellman convergence via
spatial Kružkov doubling** (under standard Lean axioms): for bounded Lipschitz dynamics `F` and
any invariant $O(\Delta t^2)$-consistent scheme `step`, and any value function `v` satisfying the
terminal condition and one-step Carathéodory Dynamic Programming Principle on `D`, there exists
`C > 0` independent of `nBar` (`1 ≤ nBar`), `Δx` (`0 < Δx`), the grid `nodes`, and the monotone
quadratic-accurate interpolator `interp` such that
`|v (nodes i) (t₀ + n * Δt) - slBellmanGrid ... n i| ≤ C * (√Δt + Δx / √Δt)`. -/
theorem slBellmanGrid_error_le {ι U : Type*} [Fintype ι]
    {t₀ tf : ℝ} (ht : t₀ < tf)
    {D : Set (EuclideanSpace ℝ ι)} {A : Set U} (hA : A.Nonempty)
    {F : EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι}
    {step : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ ι}
    {ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → ℝ → ℝ}
    {C_I M_F L_F C_S M_ℓ L_ℓ M_φ L_φ : ℝ}
    (hCI : 0 ≤ C_I) (hMF : 0 ≤ M_F) (hLF : 0 ≤ L_F) (hCS : 0 ≤ C_S)
    (hLℓ : 0 ≤ L_ℓ)
    (hF_bnd : ∀ x ∈ D, ∀ a ∈ A, ‖F x a‖ ≤ M_F)
    (hF_lip : ∀ x ∈ D, ∀ y ∈ D, ∀ a ∈ A, ‖F x a - F y a‖ ≤ L_F * ‖x - y‖)
    (hstep_mem : ∀ Δt ∈ Set.Ioc 0 (tf - t₀), ∀ x ∈ D, ∀ a ∈ A, step Δt x a ∈ D)
    (hstep_cons : ∀ Δt ∈ Set.Ioc 0 (tf - t₀), ∀ x ∈ D, ∀ a ∈ A,
      ‖step Δt x a - (x + Δt • F x a)‖ ≤ C_S * Δt ^ 2)
    (hℓ_bnd : ∀ x ∈ D, ∀ a ∈ A, ∀ t ∈ Set.Icc t₀ tf, |ℓ x a t| ≤ M_ℓ)
    (hℓ_lip : ∀ x ∈ D, ∀ y ∈ D, ∀ a ∈ A, ∀ s ∈ Set.Icc t₀ tf, ∀ t ∈ Set.Icc t₀ tf,
      |ℓ x a s - ℓ y a t| ≤ L_ℓ * (‖x - y‖ + |s - t|))
    (hφ_bnd : ∀ x ∈ D, |φ x| ≤ M_φ)
    (hφ_lip : ∀ x ∈ D, ∀ y ∈ D, |φ x - φ y| ≤ L_φ * ‖x - y‖)
    (hv_term : ∀ y ∈ D, v y tf = φ y)
    (hv_dpp_upper : ∀ t₁ ∈ Set.Icc t₀ tf, ∀ t₂ ∈ Set.Icc t₀ tf, t₁ < t₂ → ∀ y ∈ D, ∀ a ∈ A,
      ∃ γ : ℝ → EuclideanSpace ℝ ι,
        (∀ s ∈ Set.Icc t₁ t₂, γ s ∈ D) ∧
        (∀ s ∈ Set.Icc t₁ t₂,
          IntervalIntegrable (fun τ ↦ F (γ τ) a) MeasureTheory.volume t₁ s ∧
          γ s = y + ∫ τ in t₁..s, F (γ τ) a) ∧
        IntervalIntegrable (fun τ ↦ ℓ (γ τ) a τ) MeasureTheory.volume t₁ t₂ ∧
        v y t₁ ≤ (∫ s in t₁..t₂, ℓ (γ s) a s) + v (γ t₂) t₂)
    (hv_dpp_lower : ∀ t₁ ∈ Set.Icc t₀ tf, ∀ t₂ ∈ Set.Icc t₀ tf, t₁ < t₂ → ∀ y ∈ D, ∀ η > 0,
      ∃ (α : ℝ → U) (γ : ℝ → EuclideanSpace ℝ ι),
        (∀ s ∈ Set.Icc t₁ t₂, α s ∈ A ∧ γ s ∈ D) ∧
        (∀ s ∈ Set.Icc t₁ t₂,
          IntervalIntegrable (fun τ ↦ F (γ τ) (α τ)) MeasureTheory.volume t₁ s ∧
          γ s = y + ∫ τ in t₁..s, F (γ τ) (α τ)) ∧
        IntervalIntegrable (fun τ ↦ ℓ (γ τ) (α τ) τ) MeasureTheory.volume t₁ t₂ ∧
        (∫ s in t₁..t₂, ℓ (γ s) (α s) s) + v (γ t₂) t₂ ≤ v y t₁ + η) :
    ∃ C > 0, ∀ {nBar : ℕ} (_hnBar : 1 ≤ nBar) {Δx : ℝ} (_hΔx : 0 < Δx)
      {κ : Type*} {nodes : κ → EuclideanSpace ℝ ι}
      {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ}
      (_hI : IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp)
      {n : ℕ} (_hn : n ≤ nBar) (i : κ),
      let Δt := (tf - t₀) / (nBar : ℝ)
      |v (nodes i) (t₀ + (n : ℝ) * Δt) -
        slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ n i| ≤
        C * (Real.sqrt Δt + Δx / Real.sqrt Δt) := by
  let T := tf - t₀
  have hT_pos : 0 < T := sub_pos.mpr ht
  let K := C_S + 2 * L_F + L_F * M_F + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let E_T := Real.exp (K * T)
  let M_1 := 2 * M_F + C_S * T
  let C_quad := (M_1 ^ 2 + (C_S + L_F * M_F) * T) / 2
  let C_total := L_φ ^ 2 * E_T / 2 + T * (C_quad + C_I / 2 + L_ℓ ^ 2 * E_T / 2 +
    L_ℓ * (M_F + 1) * Real.sqrt T) + 1
  refine ⟨C_total, by dsimp [C_total, C_quad, M_1, E_T]; positivity, ?_⟩
  intro nBar hnBar Δx hΔx κ nodes interp hI n hn i
  let Δt := T / (nBar : ℝ)
  have hnBar_pos : (0 : ℝ) < (nBar : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔt_pos : 0 < Δt := div_pos hT_pos hnBar_pos
  have hΔt_le_T : Δt ≤ T := div_le_self hT_pos.le (by exact_mod_cast hnBar)
  have hΔt_mem : Δt ∈ Set.Ioc 0 T := ⟨hΔt_pos, hΔt_le_T⟩
  have hnBar_Δt : (nBar : ℝ) * Δt = T := mul_div_cancel₀ T hnBar_pos.ne'
  let V := slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ
  let ε₀ := Real.sqrt Δt + Δx / Real.sqrt Δt
  have hsqrt_pos : 0 < Real.sqrt Δt := Real.sqrt_pos.mpr hΔt_pos
  have hε₀_pos : 0 < ε₀ := add_pos hsqrt_pos (div_pos hΔx hsqrt_pos)
  let tGrid : ℕ → ℝ := fun m ↦ t₀ + (m : ℝ) * Δt
  let ε : ℕ → ℝ := fun m ↦ ε₀ * Real.exp (K * ((m : ℝ) * Δt))
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ mul_pos hε₀_pos (Real.exp_pos _)
  have hε_ge : ∀ m, ε₀ ≤ ε m := fun m ↦ by
    nlinarith [Real.one_le_exp (show 0 ≤ K * ((m : ℝ) * Δt) by positivity)]
  have hε_le : ∀ {m}, m ≤ nBar → ε m ≤ ε₀ * E_T := fun {m} hm ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hΔt_pos.le).trans_eq hnBar_Δt) hK_pos.le)
      hε₀_pos.le
  have hε_step : ∀ m, ε (m + 1) = ε m * Real.exp (K * Δt) := fun m ↦ by
    dsimp [ε]; push_cast; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have htGrid_mem : ∀ {m}, m ≤ nBar → tGrid m ∈ Set.Icc t₀ tf := fun {m} hm ↦ by
    have hmul := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hΔt_pos.le).trans_eq hnBar_Δt
    exact ⟨by dsimp [tGrid]; linarith [mul_nonneg (Nat.cast_nonneg m) hΔt_pos.le],
      by dsimp [tGrid, T] at hmul ⊢; linarith⟩
  have htGrid_term : tGrid nBar = tf := by dsimp [tGrid]; rw [hnBar_Δt]; dsimp [T]; ring
  let Q_step := (((M_1 ^ 2 + (C_S + L_F * M_F) * T) * Δt ^ 2 + C_I * Δx ^ 2) / (2 * ε₀)) +
    Δt * (L_ℓ ^ 2 * (ε₀ * E_T) / 2 + L_ℓ * (M_F + 1) * Δt)
  let B : ℕ → ℝ := fun m ↦ L_φ ^ 2 * ε nBar / 2 + ((nBar - m : ℕ) : ℝ) * Q_step
  have hQ_bound : ∀ {m}, m ≤ nBar →
      (((M_1 ^ 2 + (C_S + L_F * M_F) * T) * Δt ^ 2 + C_I * Δx ^ 2) / (2 * ε m)) +
        Δt * (L_ℓ ^ 2 * ε m / 2 + L_ℓ * (M_F + 1) * Δt) ≤ Q_step := fun {m} hm ↦ by
    have h1 := div_le_div_of_nonneg_left
      (show 0 ≤ (M_1 ^ 2 + (C_S + L_F * M_F) * T) * Δt ^ 2 + C_I * Δx ^ 2 by
        dsimp [M_1]; positivity)
      (by positivity) (mul_le_mul_of_nonneg_left (hε_ge m) zero_le_two)
    have h2 : L_ℓ ^ 2 * ε m / 2 ≤ L_ℓ ^ 2 * (ε₀ * E_T) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hε_le hm) (sq_nonneg L_ℓ)) zero_le_two
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (L_ℓ * (M_F + 1) * Δt)))
      hΔt_pos.le
    dsimp [Q_step]; linarith
  have hV_bdd : ∀ {m}, m ≤ nBar → ∀ j : κ,
      |V m j| ≤ M_φ + ((nBar - m : ℕ) : ℝ) * Δt * M_ℓ := fun {m} hm j ↦
    abs_slBellmanGrid_le ht hnBar hA hI (fun x hx a ha ↦ hstep_mem Δt hΔt_mem x hx a ha)
      hℓ_bnd hφ_bnd hm j
  have hind : ∀ k ≤ nBar, ∀ (j : κ) (y : EuclideanSpace ℝ ι), y ∈ D →
      V (nBar - k) j - v y (tGrid (nBar - k)) - ‖nodes j - y‖ ^ 2 / (2 * ε (nBar - k)) ≤
        B (nBar - k) ∧
      v y (tGrid (nBar - k)) - V (nBar - k) j - ‖nodes j - y‖ ^ 2 / (2 * ε (nBar - k)) ≤
        B (nBar - k) := by
    intro k; induction k with
    | zero =>
      intro _ j y hy
      have hBnBar : B (nBar - 0) = L_φ ^ 2 * ε nBar / 2 := by dsimp [B]; simp
      rw [hBnBar, Nat.sub_zero, htGrid_term, hv_term y hy]
      change slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ nBar j - φ y - _ ≤ _ ∧
        φ y - slBellmanGrid t₀ tf nBar A nodes step interp ℓ φ nBar j - _ ≤ _
      rw [slBellmanGrid_terminal]
      have hsq : 0 ≤ (‖nodes j - y‖ - L_φ * ε nBar) ^ 2 / (2 * ε nBar) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hexp2 : L_φ ^ 2 * ε nBar / 2 + ‖nodes j - y‖ ^ 2 / (2 * ε nBar) - L_φ * ‖nodes j - y‖ =
          (‖nodes j - y‖ - L_φ * ε nBar) ^ 2 / (2 * ε nBar) := by
        have hne : ε nBar ≠ 0 := (hε_pos nBar).ne'; field_simp; ring
      have hlip := hφ_lip (nodes j) (hI.2.1 j) y hy
      exact ⟨by linarith [le_abs_self (φ (nodes j) - φ y)],
        by linarith [neg_le_abs (φ (nodes j) - φ y)]⟩
    | succ k ih =>
      intro hk j y hy
      let m := nBar - (k + 1)
      have hm_lt : m < nBar := by dsimp [m]; omega
      have hm1 : m + 1 = nBar - k := by dsimp [m]; omega
      have hm1_le : m + 1 ≤ nBar := by omega
      have htm_mem : tGrid m ∈ Set.Icc t₀ tf := htGrid_mem (by omega)
      have htm1_mem : tGrid (m + 1) ∈ Set.Icc t₀ tf := htGrid_mem hm1_le
      have htm_lt : tGrid m < tGrid (m + 1) := by dsimp [tGrid]; push_cast; linarith
      have htm_diff : tGrid (m + 1) - tGrid m = Δt := by dsimp [tGrid]; push_cast; ring
      have hB_step : B m = B (m + 1) + Q_step := by
        dsimp [B]; rw [show nBar - m = (nBar - (m + 1)) + 1 by dsimp [m]; omega]
        push_cast; ring
      have hx : nodes j ∈ D := hI.2.1 j
      have hih_m1 := fun j' y' hy' ↦ hm1 ▸ ih (by omega) j' y' hy'
      have hQb := hQ_bound hm1_le
      constructor
      · refine le_of_forall_pos_le_add fun η hη ↦ ?_
        obtain ⟨α, γ, hαγ, hγ_int, hℓ_int, hdpp⟩ :=
          hv_dpp_lower (tGrid m) htm_mem (tGrid (m + 1)) htm1_mem htm_lt y hy η hη
        have hS_bdd : BddBelow ((fun a ↦ interp (V (m + 1)) (step Δt (nodes j) a) +
            Δt * ℓ (nodes j) a (tGrid (m + 1))) '' A) := by
          let Bv := M_φ + ((nBar - (m + 1) : ℕ) : ℝ) * Δt * M_ℓ
          refine ⟨-(Bv + Δt * M_ℓ), ?_⟩
          rintro _ ⟨a, ha, rfl⟩
          have h1 := (abs_le.mp (hI.abs_interp_le (hV_bdd hm1_le)
            (hstep_mem Δt hΔt_mem (nodes j) hx a ha))).1
          have h2 : -(Δt * M_ℓ) ≤ Δt * ℓ (nodes j) a (tGrid (m + 1)) := by
            nlinarith [(abs_le.mp (hℓ_bnd (nodes j) hx a ha (tGrid (m + 1)) htm1_mem)).1]
          change -(Bv + Δt * M_ℓ) ≤ interp (V (m + 1)) (step Δt (nodes j) a) +
            Δt * ℓ (nodes j) a (tGrid (m + 1))
          dsimp [Bv]; linarith
        have hup := kruzkov_upper_step (V_cur := V m j) hΔt_pos htm_diff hΔt_le_T hMF hLF hCS hLℓ
          (hε_pos m) (hε_pos (m + 1)) (hε_step m) hI hF_bnd hF_lip
          (fun a ha ↦ hstep_mem Δt hΔt_mem (nodes j) hx a ha)
          (fun a ha ↦ hstep_cons Δt hΔt_mem (nodes j) hx a ha)
          (fun z hz a ha s hs ↦ hℓ_lip (nodes j) hx z hz a ha (tGrid (m + 1)) htm1_mem s
            ⟨htm_mem.1.trans hs.1, hs.2.trans htm1_mem.2⟩)
          (fun a ha ↦ by dsimp only [V]; rw [slBellmanGrid_step t₀ tf hm_lt]
                         exact csInf_le hS_bdd ⟨a, ha, rfl⟩)
          (fun j' y' hy' ↦ (hih_m1 j' y' hy').1) hαγ hγ_int hℓ_int hdpp
        dsimp [M_1] at hQb; linarith
      · dsimp only [V]; rw [slBellmanGrid_step t₀ tf hm_lt]
        obtain ⟨a₀, ha₀⟩ := hA
        have hgoal : v y (tGrid m) - ‖nodes j - y‖ ^ 2 / (2 * ε m) - B m ≤
            sInf ((fun a ↦ interp (V (m + 1)) (step Δt (nodes j) a) +
              Δt * ℓ (nodes j) a (tGrid (m + 1))) '' A) := by
          refine le_csInf ⟨_, a₀, ha₀, rfl⟩ ?_
          rintro _ ⟨a, ha, rfl⟩
          obtain ⟨γ, hγ_D, hγ_int, hℓ_int, hdpp⟩ :=
            hv_dpp_upper (tGrid m) htm_mem (tGrid (m + 1)) htm1_mem htm_lt y hy a ha
          have hlo := kruzkov_lower_step hΔt_pos htm_diff hΔt_le_T hMF hLF hCS hLℓ
            (hε_pos m) (hε_pos (m + 1)) (hε_step m) hI
            (fun z hz ↦ hF_bnd z hz a ha) (fun z hz ↦ hF_lip (nodes j) hx z hz a ha)
            (hstep_mem Δt hΔt_mem (nodes j) hx a ha) (hstep_cons Δt hΔt_mem (nodes j) hx a ha)
            (fun z hz s hs ↦ hℓ_lip z hz (nodes j) hx a ha s
              ⟨htm_mem.1.trans hs.1, hs.2.trans htm1_mem.2⟩ (tGrid (m + 1)) htm1_mem)
            (fun j' y' hy' ↦ (hih_m1 j' y' hy').2) hγ_D hγ_int hℓ_int hdpp
          dsimp [M_1] at hQb; linarith
        linarith
  have hpair := hind (nBar - n) (Nat.sub_le _ _) i (nodes i) (hI.2.1 i)
  rw [show nBar - (nBar - n) = n by omega, sub_self, norm_zero, zero_pow two_ne_zero, zero_div,
    sub_zero] at hpair
  have hBn_le : B n ≤ C_total * ε₀ := by
    have hCquad_nn : 0 ≤ C_quad := by dsimp [C_quad, M_1]; positivity
    have h2Cq : 2 * C_quad = M_1 ^ 2 + (C_S + L_F * M_F) * T := by dsimp [C_quad]; ring
    have hres := kruzkov_final_bound (L_φ := L_φ) hT_pos hΔt_pos hΔt_le_T hΔx hCquad_nn hCI hLℓ
      hMF (Real.exp_pos _).le (Nat.cast_le.mpr (Nat.sub_le nBar n)) hnBar_Δt rfl (hε_le le_rfl)
    simpa only [h2Cq] using hres
  exact abs_le.mpr ⟨by linarith [hpair.1], by linarith [hpair.2]⟩

/-- **$O(\sqrt{\Delta t} + \Delta x / \sqrt{\Delta t})$ convergence for the Modified Patankar
Semi-Lagrangian (MPSL) scheme on `subsimplex ι M`** (under standard Lean axioms). -/
theorem mpslGrid_error_le {ι U : Type*} [Fintype ι] [DecidableEq ι]
    {t₀ tf M : ℝ} (ht : t₀ < tf) (hM : 0 ≤ M)
    {A : Set U} (hA : A.Nonempty)
    {P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Pc Dc : U → Matrix ι ι ℝ}
    {ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → ℝ → ℝ}
    {C_I L_P M_c M_ℓ L_ℓ M_φ L_φ : ℝ}
    (hCI : 0 ≤ C_I) (hLP : 0 ≤ L_P) (hMc : 0 ≤ M_c)
    (hLℓ : 0 ≤ L_ℓ)
    (hP_nonneg : ∀ x ∈ subsimplex ι M, (P x).IsEntrywiseNonneg)
    (hP_diag : ∀ x ∈ subsimplex ι M, ∀ i, P x i i = 0)
    (hPD : ∀ x ∈ subsimplex ι M, P x = (D x)ᵀ)
    (hP_zero : ∀ x ∈ subsimplex ι M, ∀ i j, x j = 0 → P x i j = 0)
    (hP_lip : ∀ x ∈ subsimplex ι M, ∀ y ∈ subsimplex ι M, ∀ i j,
      |P x i j - P y i j| ≤ L_P * ‖x - y‖)
    (hPc_nonneg : ∀ a ∈ A, (Pc a).IsEntrywiseNonneg)
    (hPcDc : ∀ a ∈ A, Pc a = (Dc a)ᵀ)
    (hPc_bnd : ∀ a ∈ A, ∀ i j, |Pc a i j| ≤ M_c)
    (hℓ_bnd : ∀ x ∈ subsimplex ι M, ∀ a ∈ A, ∀ t ∈ Set.Icc t₀ tf, |ℓ x a t| ≤ M_ℓ)
    (hℓ_lip : ∀ x ∈ subsimplex ι M, ∀ y ∈ subsimplex ι M, ∀ a ∈ A,
      ∀ s ∈ Set.Icc t₀ tf, ∀ t ∈ Set.Icc t₀ tf,
      |ℓ x a s - ℓ y a t| ≤ L_ℓ * (‖x - y‖ + |s - t|))
    (hφ_bnd : ∀ x ∈ subsimplex ι M, |φ x| ≤ M_φ)
    (hφ_lip : ∀ x ∈ subsimplex ι M, ∀ y ∈ subsimplex ι M, |φ x - φ y| ≤ L_φ * ‖x - y‖)
    (hv_term : ∀ y ∈ subsimplex ι M, v y tf = φ y)
    (hv_dpp_upper : ∀ t₁ ∈ Set.Icc t₀ tf, ∀ t₂ ∈ Set.Icc t₀ tf, t₁ < t₂ →
      ∀ y ∈ subsimplex ι M, ∀ a ∈ A,
      ∃ γ : ℝ → EuclideanSpace ℝ ι,
        (∀ s ∈ Set.Icc t₁ t₂, γ s ∈ subsimplex ι M) ∧
        (∀ s ∈ Set.Icc t₁ t₂,
          IntervalIntegrable (fun τ ↦ WithLp.toLp 2 (cpdsFlux (P (γ τ)) (D (γ τ)) (Pc a) (Dc a)))
            MeasureTheory.volume t₁ s ∧
          γ s = y + ∫ τ in t₁..s, WithLp.toLp 2 (cpdsFlux (P (γ τ)) (D (γ τ)) (Pc a) (Dc a))) ∧
        IntervalIntegrable (fun τ ↦ ℓ (γ τ) a τ) MeasureTheory.volume t₁ t₂ ∧
        v y t₁ ≤ (∫ s in t₁..t₂, ℓ (γ s) a s) + v (γ t₂) t₂)
    (hv_dpp_lower : ∀ t₁ ∈ Set.Icc t₀ tf, ∀ t₂ ∈ Set.Icc t₀ tf, t₁ < t₂ →
      ∀ y ∈ subsimplex ι M, ∀ η > 0,
      ∃ (α : ℝ → U) (γ : ℝ → EuclideanSpace ℝ ι),
        (∀ s ∈ Set.Icc t₁ t₂, α s ∈ A ∧ γ s ∈ subsimplex ι M) ∧
        (∀ s ∈ Set.Icc t₁ t₂,
          IntervalIntegrable
            (fun τ ↦ WithLp.toLp 2 (cpdsFlux (P (γ τ)) (D (γ τ)) (Pc (α τ)) (Dc (α τ))))
            MeasureTheory.volume t₁ s ∧
          γ s = y + ∫ τ in t₁..s,
            WithLp.toLp 2 (cpdsFlux (P (γ τ)) (D (γ τ)) (Pc (α τ)) (Dc (α τ)))) ∧
        IntervalIntegrable (fun τ ↦ ℓ (γ τ) (α τ) τ) MeasureTheory.volume t₁ t₂ ∧
        (∫ s in t₁..t₂, ℓ (γ s) (α s) s) + v (γ t₂) t₂ ≤ v y t₁ + η) :
    ∃ C > 0, ∀ {nBar : ℕ} (_hnBar : 1 ≤ nBar) {Δx : ℝ} (_hΔx : 0 < Δx)
      {κ : Type*} {nodes : κ → EuclideanSpace ℝ ι}
      {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ}
      (_hI : IsMonotoneQuadraticInterpolatorOn (subsimplex ι M) nodes Δx C_I interp)
      {n : ℕ} (_hn : n ≤ nBar) (i : κ),
      let Δt := (tf - t₀) / (nBar : ℝ)
      |v (nodes i) (t₀ + (n : ℝ) * Δt) -
        mpslGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ n i| ≤
        C * (Real.sqrt Δt + Δx / Real.sqrt Δt) := by
  let K := L_P * M_c
  let M_F := 2 * (Fintype.card ι : ℝ) * K * M
  let L_F := 2 * (Fintype.card ι : ℝ) ^ 2 * K
  let C_S := 2 * (Fintype.card ι : ℝ) * K * M_F
  have hK : 0 ≤ K := mul_nonneg hLP hMc
  have hP_dom : ∀ x ∈ subsimplex ι M, ∀ i j, |P x i j| ≤ L_P * |x j| := fun x hx i j ↦
    abs_le_mul_abs_coord_of_subsimplex j (fun y hy hyj ↦ hP_zero y hy i j hyj)
      (fun y₁ hy₁ y₂ hy₂ ↦ hP_lip y₁ hy₁ y₂ hy₂ i j) hx
  have hPc_dom : ∀ x ∈ subsimplex ι M, ∀ a ∈ A, ∀ i j, |(P x ⊙ Pc a) i j| ≤ K * |x j| :=
    fun x hx a ha i j ↦ by
      rw [Matrix.hadamard_apply, abs_mul]
      exact (mul_le_mul (hP_dom x hx i j) (hPc_bnd a ha i j) (abs_nonneg _)
        (by positivity)).trans_eq (by dsimp [K]; ring)
  have hDc_dom : ∀ x ∈ subsimplex ι M, ∀ a ∈ A, ∀ i j, |(D x ⊙ Dc a) i j| ≤ K * |x i| :=
    fun x hx a ha i j ↦ by
      rw [Matrix.hadamard_apply, show D x i j = P x j i by rw [hPD x hx, Matrix.transpose_apply],
        show Dc a i j = Pc a j i by rw [hPcDc a ha, Matrix.transpose_apply], abs_mul]
      exact (mul_le_mul (hP_dom x hx j i) (hPc_bnd a ha j i) (abs_nonneg _)
        (by positivity)).trans_eq (by dsimp [K]; ring)
  have hflux_l1 : ∀ x ∈ subsimplex ι M, ∀ a ∈ A,
      ∑ i, |cpdsFlux (P x) (D x) (Pc a) (Dc a) i| ≤ M_F := fun x hx a ha ↦ by
    have hsum_abs : ∑ i, |x i| ≤ M := by
      simpa only [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx.1 i)] using hx.2
    calc ∑ i, |cpdsFlux (P x) (D x) (Pc a) (Dc a) i|
        ≤ ∑ i : ι, ∑ j : ι, (K * |x j| + K * |x i|) := Finset.sum_le_sum fun i _ ↦ by
          rw [cpdsFlux_apply]
          exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
            (abs_sub _ _).trans (add_le_add (hPc_dom x hx a ha i j) (hDc_dom x hx a ha i j))
      _ = 2 * (Fintype.card ι : ℝ) * K * ∑ i, |x i| := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ M_F := mul_le_mul_of_nonneg_left hsum_abs (by positivity)
  have hF_lip : ∀ x ∈ subsimplex ι M, ∀ y ∈ subsimplex ι M, ∀ a ∈ A,
      ‖WithLp.toLp 2 (cpdsFlux (P x) (D x) (Pc a) (Dc a)) -
        WithLp.toLp 2 (cpdsFlux (P y) (D y) (Pc a) (Dc a))‖ ≤ L_F * ‖x - y‖ :=
    fun x hx y hy a ha ↦ (norm_le_sum_abs _).trans <| by
      calc ∑ i, |(WithLp.toLp 2 (cpdsFlux (P x) (D x) (Pc a) (Dc a)) -
              WithLp.toLp 2 (cpdsFlux (P y) (D y) (Pc a) (Dc a))) i|
          ≤ ∑ _i : ι, ∑ _j : ι, (2 * K * ‖x - y‖) := Finset.sum_le_sum fun i _ ↦ by
            change |cpdsFlux (P x) (D x) (Pc a) (Dc a) i -
              cpdsFlux (P y) (D y) (Pc a) (Dc a) i| ≤ _
            rw [cpdsFlux_apply, cpdsFlux_apply, ← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
            have hsplit : (P x i j * Pc a i j - D x i j * Dc a i j) -
                (P y i j * Pc a i j - D y i j * Dc a i j) =
                (P x i j - P y i j) * Pc a i j - (P x j i - P y j i) * Pc a j i := by
              rw [show D x i j = P x j i by rw [hPD x hx, Matrix.transpose_apply],
                show D y i j = P y j i by rw [hPD y hy, Matrix.transpose_apply],
                show Dc a i j = Pc a j i by rw [hPcDc a ha, Matrix.transpose_apply]]; ring
            rw [hsplit]
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul (hP_lip x hx y hy i j) (hPc_bnd a ha i j) (abs_nonneg _)
              (by positivity)
            have h2 := mul_le_mul (hP_lip x hx y hy j i) (hPc_bnd a ha j i) (abs_nonneg _)
              (by positivity)
            dsimp [K]; linarith
        _ = L_F * ‖x - y‖ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, L_F]; ring
  have hhad_nonneg : ∀ x ∈ subsimplex ι M, ∀ a ∈ A, (P x ⊙ Pc a).IsEntrywiseNonneg :=
    fun x hx a ha i j ↦ mul_nonneg (hP_nonneg x hx i j) (hPc_nonneg a ha i j)
  have hstep_cons : ∀ Δt ∈ Set.Ioc 0 (tf - t₀), ∀ x ∈ subsimplex ι M, ∀ a ∈ A,
      ‖eucMpeStep Δt (P x ⊙ Pc a) (D x ⊙ Dc a) x -
        (x + Δt • WithLp.toLp 2 (cpdsFlux (P x) (D x) (Pc a) (Dc a)))‖ ≤ C_S * Δt ^ 2 :=
    fun Δt hΔt x hx a ha ↦ by
      have hres := norm_eucMpeStep_sub_euler_le hΔt.1.le (hhad_nonneg x hx a ha)
        (colBalance_hadamard_of_transpose (hPD x hx) (hPcDc a ha)) hx.1
        (fun i ↦ by rw [Matrix.hadamard_apply, hP_diag x hx i, zero_mul]) hK
        (hPc_dom x hx a ha) (hDc_dom x hx a ha)
      rw [← cpdsFlux_eq_pdsFlux_hadamard] at hres
      have hfactor : ∑ i, |Δt * cpdsFlux (P x) (D x) (Pc a) (Dc a) i| =
          Δt * ∑ i, |cpdsFlux (P x) (D x) (Pc a) (Dc a) i| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_pos hΔt.1]
      have hpre : 0 ≤ 2 * (Fintype.card ι : ℝ) * K * Δt * Δt :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK) hΔt.1.le) hΔt.1.le
      have hle := mul_le_mul_of_nonneg_left (hflux_l1 x hx a ha) hpre
      rw [hfactor] at hres; dsimp [C_S]; linarith
  have hMF_nn : 0 ≤ M_F := by dsimp [M_F]; positivity
  have hLF_nn : 0 ≤ L_F := by dsimp [L_F]; positivity
  have hCS_nn : 0 ≤ C_S := mul_nonneg (mul_nonneg (by positivity) hK) hMF_nn
  exact slBellmanGrid_error_le ht hA hCI hMF_nn hLF_nn hCS_nn hLℓ
    (fun x hx a ha ↦ (norm_le_sum_abs _).trans (hflux_l1 x hx a ha)) hF_lip
    (fun Δt hΔt x hx a ha ↦ eucMpeStep_mem_subsimplex hΔt.1.le (hhad_nonneg x hx a ha)
      (colBalance_hadamard_of_transpose (hPD x hx) (hPcDc a ha)) hx)
    hstep_cons hℓ_bnd hℓ_lip hφ_bnd hφ_lip hv_term hv_dpp_upper hv_dpp_lower

end SemiLagrangianConvergence

/-! ### 4. Discrete finite-control MPSL and MPE optimal control-trajectory reconstruction -/

section DiscreteReconstruction

section DiscreteMPSL

/-- Auxiliary backward-time step recursion for `NumericalAnalysis.discreteMPSLGrid`. -/
noncomputable def discreteMPSLGridGo {ι κ U : Type*}
    (t₀ tf : ℝ) (nBar : ℕ)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty) (nodes : κ → EuclideanSpace ℝ ι)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ)
    [Finite ι] : ℕ → κ → ℝ
  | 0, j => φ (nodes j)
  | k + 1, j =>
      let _ : Fintype ι := Fintype.ofFinite ι
      let _ : DecidableEq ι := Classical.decEq ι
      let Δt := (tf - t₀) / (nBar : ℝ)
      ctrlGrid.inf' hCtrl fun a ↦
        interp (discreteMPSLGridGo t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ k)
          (eucMpeStep Δt (P (nodes j) ⊙ Pc a) (D (nodes j) ⊙ Dc a) (nodes j)) +
        Δt * ℓ (nodes j) a (t₀ + ((nBar - k : ℕ) : ℝ) * Δt)

/-- Fully discrete backward-in-time MPSL Bellman iteration over a finite nonempty control grid
`ctrlGrid : Finset U` (Algorithm 1), minimizing directly over `ctrlGrid` via `Finset.inf'`. -/
noncomputable def discreteMPSLGrid {ι κ U : Type*}
    (t₀ tf : ℝ) (nBar : ℕ)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty) (nodes : κ → EuclideanSpace ℝ ι)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ)
    [Finite ι] (n : ℕ) (i : κ) : ℝ :=
  discreteMPSLGridGo t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ (nBar - n) i

/-- Terminal value `discreteMPSLGrid ... nBar i = φ (nodes i)`. -/
@[simp, grind =]
theorem discreteMPSLGrid_terminal {ι κ U : Type*}
    (t₀ tf : ℝ) (nBar : ℕ)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty) (nodes : κ → EuclideanSpace ℝ ι)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ)
    [Finite ι] (i : κ) :
    discreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ nBar i = φ (nodes i) := by
  simp [discreteMPSLGrid, discreteMPSLGridGo]

/-- Backward dynamic-programming step for `discreteMPSLGrid` at any `n < nBar`. -/
theorem discreteMPSLGrid_step {ι κ U : Type*} [Fintype ι] [DecidableEq ι]
    (t₀ tf : ℝ) {nBar n : ℕ} (hn : n < nBar)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty) (nodes : κ → EuclideanSpace ℝ ι)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ) (i : κ) :
    let Δt := (tf - t₀) / (nBar : ℝ)
    discreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ n i =
      ctrlGrid.inf' hCtrl fun a ↦
        interp (discreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ (n + 1))
          (eucMpeStep Δt (P (nodes i) ⊙ Pc a) (D (nodes i) ⊙ Dc a) (nodes i)) +
        Δt * ℓ (nodes i) a (t₀ + ((n + 1 : ℕ) : ℝ) * Δt) := by
  have h1 : nBar - n = (nBar - (n + 1)) + 1 := by omega
  have h2 : nBar - (nBar - (n + 1)) = n + 1 := by omega
  dsimp only [discreteMPSLGrid]
  rw [h1, discreteMPSLGridGo, h2]
  refine congrArg (ctrlGrid.inf' hCtrl) (funext fun a ↦ congrArg (· + _) (congrArg _ ?_))
  convert rfl

/-- Spatial parallelizability (`parfor` independence): given the next-time slice `W = V (n + 1)`,
the Bellman update at node `i` depends solely on `W`, `nodes i`, and `ctrlGrid`, with no mutual
coupling between distinct spatial nodes `i ≠ j` at the same time level `n`. -/
theorem discreteMPSLGrid_node_indep {ι κ U : Type*}
    (t₀ tf : ℝ) {nBar n : ℕ} (hn : n < nBar)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    {nodes₁ nodes₂ : κ → EuclideanSpace ℝ ι}
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ)
    [Finite ι] {i : κ} (hnode : nodes₁ i = nodes₂ i)
    (hnext : discreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes₁ P D Pc Dc interp ℓ φ (n + 1) =
      discreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes₂ P D Pc Dc interp ℓ φ (n + 1)) :
    discreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes₁ P D Pc Dc interp ℓ φ n i =
      discreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes₂ P D Pc Dc interp ℓ φ n i := by
  classical
  have := Fintype.ofFinite ι
  rw [discreteMPSLGrid_step t₀ tf hn, discreteMPSLGrid_step t₀ tf hn, hnode, hnext]

variable {ι κ U : Type*} [Fintype ι] [DecidableEq ι]

/-- One-step MPE feedback control selector `mpeFeedbackControl`: chooses a minimizer in the finite
nonempty control grid `ctrlGrid` for `a ↦ interp Vn (eucMpeStep Δt ... y) + Δt * ℓ y a tn`. -/
noncomputable def mpeFeedbackControl (Δt tn : ℝ)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (Vn : κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (y : EuclideanSpace ℝ ι) : U :=
  Classical.choose <| Finset.exists_min_image ctrlGrid
    (fun a ↦ interp Vn (eucMpeStep Δt (P y ⊙ Pc a) (D y ⊙ Dc a) y) + Δt * ℓ y a tn) hCtrl

/-- The control chosen by `mpeFeedbackControl` belongs to `ctrlGrid`. -/
theorem mpeFeedbackControl_mem (Δt tn : ℝ)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (Vn : κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (y : EuclideanSpace ℝ ι) :
    mpeFeedbackControl Δt tn ctrlGrid hCtrl P D Pc Dc interp Vn ℓ y ∈ ctrlGrid :=
  (Classical.choose_spec <| Finset.exists_min_image ctrlGrid
    (fun a ↦ interp Vn (eucMpeStep Δt (P y ⊙ Pc a) (D y ⊙ Dc a) y) + Δt * ℓ y a tn) hCtrl).1

/-- Optimality of `mpeFeedbackControl` over `ctrlGrid`. -/
theorem mpeFeedbackControl_isMin (Δt tn : ℝ)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (Vn : κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (y : EuclideanSpace ℝ ι) {a : U} (ha : a ∈ ctrlGrid) :
    let aStar := mpeFeedbackControl Δt tn ctrlGrid hCtrl P D Pc Dc interp Vn ℓ y
    interp Vn (eucMpeStep Δt (P y ⊙ Pc aStar) (D y ⊙ Dc aStar) y) + Δt * ℓ y aStar tn ≤
      interp Vn (eucMpeStep Δt (P y ⊙ Pc a) (D y ⊙ Dc a) y) + Δt * ℓ y a tn :=
  (Classical.choose_spec <| Finset.exists_min_image ctrlGrid
    (fun b ↦ interp Vn (eucMpeStep Δt (P y ⊙ Pc b) (D y ⊙ Dc b) y) + Δt * ℓ y b tn) hCtrl).2 a ha

/-- Forward-in-time MPE optimal trajectory reconstruction (Algorithm 2): starts from `y₀` and
advances at step `n` by `eucMpeStep Δt (P yⁿ ⊙ Pc aⁿ) (D yⁿ ⊙ Dc aⁿ) yⁿ` where `aⁿ` is selected
by `mpeFeedbackControl` from `V n` over `ctrlGrid`. -/
noncomputable def mpeFeedbackTrajectory (t₀ Δt : ℝ)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (V : ℕ → κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (y₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => y₀
  | n + 1 =>
      let yn := mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n
      let an := mpeFeedbackControl Δt (t₀ + (n : ℝ) * Δt) ctrlGrid hCtrl P D Pc Dc interp (V n) ℓ yn
      eucMpeStep Δt (P yn ⊙ Pc an) (D yn ⊙ Dc an) yn

/-- Initial value of `mpeFeedbackTrajectory`. -/
@[simp, grind =]
theorem mpeFeedbackTrajectory_zero (t₀ Δt : ℝ)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (V : ℕ → κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (y₀ : EuclideanSpace ℝ ι) :
    mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ 0 = y₀ := rfl

/-- Forward step recursion of `mpeFeedbackTrajectory`. -/
theorem mpeFeedbackTrajectory_succ (t₀ Δt : ℝ)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (V : ℕ → κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (y₀ : EuclideanSpace ℝ ι) (n : ℕ) :
    let yn := mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n
    let an := mpeFeedbackControl Δt (t₀ + (n : ℝ) * Δt) ctrlGrid hCtrl P D Pc Dc interp (V n) ℓ yn
    mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ (n + 1) =
      eucMpeStep Δt (P yn ⊙ Pc an) (D yn ⊙ Dc an) yn := rfl

/-- Unconditional coordinatewise nonnegativity of the reconstructed MPE feedback trajectory. -/
theorem mpeFeedbackTrajectory_nonneg {t₀ Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    {P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Pc Dc : U → Matrix ι ι ℝ}
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (V : ℕ → κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) {y₀ : EuclideanSpace ℝ ι} (hy₀ : ∀ k, 0 ≤ y₀ k)
    (hP : ∀ x, (∀ k, 0 ≤ x k) → (P x).IsEntrywiseNonneg)
    (hPD : ∀ x, (∀ k, 0 ≤ x k) → P x = (D x)ᵀ)
    (hPc : ∀ a ∈ ctrlGrid, (Pc a).IsEntrywiseNonneg)
    (hPcDc : ∀ a ∈ ctrlGrid, Pc a = (Dc a)ᵀ) (n : ℕ) (k : ι) :
    0 ≤ mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n k := by
  induction n generalizing k with
  | zero => exact hy₀ k
  | succ n ih =>
    rw [mpeFeedbackTrajectory_succ]
    set yn := mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n
    set an := mpeFeedbackControl Δt (t₀ + (n : ℝ) * Δt) ctrlGrid hCtrl P D Pc Dc interp (V n) ℓ yn
    have han : an ∈ ctrlGrid := mpeFeedbackControl_mem ..
    have hhad : (P yn ⊙ Pc an).IsEntrywiseNonneg := fun i j ↦
      mul_nonneg (hP yn ih i j) (hPc an han i j)
    exact eucMpeStep_nonneg hΔt hhad (colBalance_hadamard_of_transpose (hPD yn ih) (hPcDc an han))
      ih k

/-- Unconditional strict positivity preservation of the reconstructed MPE feedback trajectory. -/
theorem mpeFeedbackTrajectory_pos {t₀ Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    {P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Pc Dc : U → Matrix ι ι ℝ}
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (V : ℕ → κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) {y₀ : EuclideanSpace ℝ ι} (hy₀ : ∀ k, 0 < y₀ k)
    (hP : ∀ x, (∀ k, 0 ≤ x k) → (P x).IsEntrywiseNonneg)
    (hPD : ∀ x, (∀ k, 0 ≤ x k) → P x = (D x)ᵀ)
    (hPc : ∀ a ∈ ctrlGrid, (Pc a).IsEntrywiseNonneg)
    (hPcDc : ∀ a ∈ ctrlGrid, Pc a = (Dc a)ᵀ) (n : ℕ) (k : ι) :
    0 < mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n k := by
  induction n generalizing k with
  | zero => exact hy₀ k
  | succ n ih =>
    rw [mpeFeedbackTrajectory_succ]
    set yn := mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n
    set an := mpeFeedbackControl Δt (t₀ + (n : ℝ) * Δt) ctrlGrid hCtrl P D Pc Dc interp (V n) ℓ yn
    have han : an ∈ ctrlGrid := mpeFeedbackControl_mem ..
    have hyn0 : ∀ j, 0 ≤ yn j := fun j ↦ (ih j).le
    have hhad : (P yn ⊙ Pc an).IsEntrywiseNonneg := fun i j ↦
      mul_nonneg (hP yn hyn0 i j) (hPc an han i j)
    exact eucMpeStep_pos hΔt hhad (colBalance_hadamard_of_transpose (hPD yn hyn0) (hPcDc an han))
      ih k

/-- Exact mass conservation `∑ k, y^{*, n} k = ∑ k, y₀ k` along `mpeFeedbackTrajectory`. -/
theorem sum_mpeFeedbackTrajectory {t₀ Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    {P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Pc Dc : U → Matrix ι ι ℝ}
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (V : ℕ → κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) {y₀ : EuclideanSpace ℝ ι} (hy₀ : ∀ k, 0 ≤ y₀ k)
    (hP : ∀ x, (∀ k, 0 ≤ x k) → (P x).IsEntrywiseNonneg)
    (hPD : ∀ x, (∀ k, 0 ≤ x k) → P x = (D x)ᵀ)
    (hPc : ∀ a ∈ ctrlGrid, (Pc a).IsEntrywiseNonneg)
    (hPcDc : ∀ a ∈ ctrlGrid, Pc a = (Dc a)ᵀ) (n : ℕ) :
    ∑ k, mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n k = ∑ k, y₀ k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mpeFeedbackTrajectory_succ]
    set yn := mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n
    set an := mpeFeedbackControl Δt (t₀ + (n : ℝ) * Δt) ctrlGrid hCtrl P D Pc Dc interp (V n) ℓ yn
    have han : an ∈ ctrlGrid := mpeFeedbackControl_mem ..
    have hyn0 : ∀ k, 0 ≤ yn k := mpeFeedbackTrajectory_nonneg hΔt ctrlGrid hCtrl interp V ℓ hy₀
      hP hPD hPc hPcDc n
    have hhad : (P yn ⊙ Pc an).IsEntrywiseNonneg := fun i j ↦
      mul_nonneg (hP yn hyn0 i j) (hPc an han i j)
    exact (sum_eucMpeStep hΔt hhad
      (colBalance_hadamard_of_transpose (hPD yn hyn0) (hPcDc an han)) hyn0).trans ih

/-- Confinement of `mpeFeedbackTrajectory` to `subsimplex ι (∑ k, y₀ k)`. -/
theorem mpeFeedbackTrajectory_mem_subsimplex {t₀ Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    {P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Pc Dc : U → Matrix ι ι ℝ}
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (V : ℕ → κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) {y₀ : EuclideanSpace ℝ ι} (hy₀ : ∀ k, 0 ≤ y₀ k)
    (hP : ∀ x, (∀ k, 0 ≤ x k) → (P x).IsEntrywiseNonneg)
    (hPD : ∀ x, (∀ k, 0 ≤ x k) → P x = (D x)ᵀ)
    (hPc : ∀ a ∈ ctrlGrid, (Pc a).IsEntrywiseNonneg)
    (hPcDc : ∀ a ∈ ctrlGrid, Pc a = (Dc a)ᵀ) (n : ℕ) :
    mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n ∈
      subsimplex ι (∑ k, y₀ k) :=
  ⟨mpeFeedbackTrajectory_nonneg hΔt ctrlGrid hCtrl interp V ℓ hy₀ hP hPD hPc hPcDc n,
    (sum_mpeFeedbackTrajectory hΔt ctrlGrid hCtrl interp V ℓ hy₀ hP hPD hPc hPcDc n).le⟩

/-- Confinement of `mpeFeedbackTrajectory` to `omegaBox ι (∑ k, y₀ k)`. -/
theorem mpeFeedbackTrajectory_mem_omegaBox {t₀ Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    {P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Pc Dc : U → Matrix ι ι ℝ}
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (V : ℕ → κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) {y₀ : EuclideanSpace ℝ ι} (hy₀ : ∀ k, 0 ≤ y₀ k)
    (hP : ∀ x, (∀ k, 0 ≤ x k) → (P x).IsEntrywiseNonneg)
    (hPD : ∀ x, (∀ k, 0 ≤ x k) → P x = (D x)ᵀ)
    (hPc : ∀ a ∈ ctrlGrid, (Pc a).IsEntrywiseNonneg)
    (hPcDc : ∀ a ∈ ctrlGrid, Pc a = (Dc a)ᵀ) (n : ℕ) :
    mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n ∈
      omegaBox ι (∑ k, y₀ k) :=
  subsimplex_subset_omegaBox ι (∑ k, y₀ k)
    (mpeFeedbackTrajectory_mem_subsimplex hΔt ctrlGrid hCtrl interp V ℓ hy₀ hP hPD hPc hPcDc n)

/-- Forward rollout driven by a cached feedback policy `policy : ℕ → EuclideanSpace ℝ ι → U`. -/
noncomputable def mpeCachedTrajectory (Δt : ℝ)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (policy : ℕ → EuclideanSpace ℝ ι → U) (y₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => y₀
  | n + 1 =>
      let yn := mpeCachedTrajectory Δt P D Pc Dc policy y₀ n
      let an := policy n yn
      eucMpeStep Δt (P yn ⊙ Pc an) (D yn ⊙ Dc an) yn

/-- Equivalence between cached-argmin feedback rollout and re-evaluating `mpeFeedbackControl` from
`V` when both use the same finite control grid `ctrlGrid`. -/
theorem mpeFeedbackTrajectory_cached_eq (t₀ Δt : ℝ)
    (ctrlGrid : Finset U) (hCtrl : ctrlGrid.Nonempty)
    (P D : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (Pc Dc : U → Matrix ι ι ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) (V : ℕ → κ → ℝ)
    (ℓ : EuclideanSpace ℝ ι → U → ℝ → ℝ) (y₀ : EuclideanSpace ℝ ι) (n : ℕ) :
    mpeCachedTrajectory Δt P D Pc Dc
        (fun k y ↦ mpeFeedbackControl Δt (t₀ + (k : ℝ) * Δt) ctrlGrid hCtrl P D Pc Dc interp
          (V k) ℓ y) y₀ n =
      mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mpeCachedTrajectory, mpeFeedbackTrajectory_succ, ih]

end DiscreteMPSL

/-! ### 5. Concrete `Fin 2` and `Fin 3` witnesses -/

section Witnesses

/-- Concrete `Fin 2` joint non-vacuity witness for `mpslGrid_error_le` and `kuhnSimplexInterp` on
`subsimplex (Fin 2) 1` with zero dynamics, running cost `ℓ ≡ 1`, terminal cost `φ(x) = x 0`, and
exact value function `v(x, t) = (1 - t) + x 0`: verifies all hypotheses of `mpslGrid_error_le`
together with the $O(\sqrt{\Delta t} + \Delta x / \sqrt{\Delta t})$ error bound on the Kuhn
simplicial grid. -/
theorem mpsl_finTwo_exact_convergence_witness :
    ∃ C > 0, ∀ {nBar : ℕ} (_hnBar : 1 ≤ nBar) {m : ℕ} (_hm : 1 ≤ m)
      {n : ℕ} (_hn : n ≤ nBar) (k : SimplexGridIndex (Fin 2) m),
      let Δt := (1 : ℝ) / (nBar : ℝ)
      let xk := simplexGridNode (Fin 2) 1 m k
      |(1 - (n : ℝ) * Δt + xk 0) -
        mpslGrid 0 1 nBar ({(0 : ℝ)} : Set ℝ) (simplexGridNode (Fin 2) 1 m)
          (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          (kuhnSimplexInterp 1 m) (fun _ _ _ ↦ 1) (fun x ↦ x 0) n k| ≤
        C * (Real.sqrt Δt + (1 / (m : ℝ)) / Real.sqrt Δt) := by
  have hconv := mpslGrid_error_le (ι := Fin 2) (U := ℝ) (t₀ := 0) (tf := 1) (M := 1)
    zero_lt_one zero_le_one (A := {(0 : ℝ)}) ⟨0, rfl⟩
    (P := fun _ ↦ 0) (D := fun _ ↦ 0) (Pc := fun _ ↦ 0) (Dc := fun _ ↦ 0)
    (ℓ := fun _ _ _ ↦ 1) (φ := fun x ↦ x 0) (v := fun x t ↦ 1 - t + x 0)
    (C_I := 2) (L_P := 0) (M_c := 0) (M_ℓ := 1) (L_ℓ := 0) (M_φ := 1) (L_φ := 1)
    (by norm_num) le_rfl le_rfl le_rfl
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ by ext i j; simp)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ ↦ by ext i j; simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ _ ↦ by norm_num) (fun _ _ _ _ _ _ _ _ _ _ ↦ by simp)
    (fun x hx ↦ by
      rw [abs_of_nonneg (hx.1 0)]
      exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ 0)).trans hx.2)
    (fun x _ y _ ↦ by
      rw [one_mul, ← Real.norm_eq_abs, ← PiLp.sub_apply]
      exact PiLp.norm_apply_le (x - y) (0 : Fin 2))
    (fun y _ ↦ by ring)
    (fun t₁ _ t₂ _ _ y hy _ _ ↦ ⟨fun _ ↦ y, fun _ _ ↦ hy,
      fun s _ ↦ ⟨intervalIntegrable_const, by
        have h0 : WithLp.toLp 2 (cpdsFlux (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0) = 0 := by
          ext i; simp
        simp [h0]⟩,
      intervalIntegrable_const, by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith⟩)
    (fun t₁ _ t₂ _ _ y hy _ _hη ↦ ⟨fun _ ↦ 0, fun _ ↦ y, fun _ _ ↦ ⟨rfl, hy⟩,
      fun s _ ↦ ⟨intervalIntegrable_const, by
        have h0 : WithLp.toLp 2 (cpdsFlux (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0) = 0 := by
          ext i; simp
        simp [h0]⟩,
      intervalIntegrable_const, by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith⟩)
  obtain ⟨C, hC, hbound⟩ := hconv
  refine ⟨C, hC, fun {nBar} hnBar {m} hm {n} hn k ↦ ?_⟩
  have hI : IsMonotoneQuadraticInterpolatorOn (subsimplex (Fin 2) 1)
      (simplexGridNode (Fin 2) 1 m) (1 / (m : ℝ)) 2 (kuhnSimplexInterp 1 m) := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      isMonotoneQuadraticInterpolatorOn_kuhnSimplexInterp (ι := Fin 2) (M := 1) zero_lt_one hm
  have hΔx : (0 : ℝ) < 1 / (m : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
  have hb := hbound hnBar hΔx hI hn k
  dsimp only at hb ⊢
  rwa [sub_zero, zero_add] at hb

/-- Concrete `Fin 3` witness for `mpeFeedbackTrajectory` on a 3-compartment Michaelis–Menten-like
controlled PDS over a 2-point control grid `Fin 2`: verifies unconditional strict positivity,
exact mass conservation (`∑ k, y^{*, n} k = 1`), confinement to `subsimplex (Fin 3) 1` and
`omegaBox (Fin 3) 1`, and cached-argmin equivalence at all time steps `n`. -/
theorem mpsl_finThree_feedback_witness :
    ∃ (P D : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (Pc Dc : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (y₀ : EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < y₀ k) ∧ ∑ k, y₀ k = 1 ∧
      let ctrl : Finset (Fin 2) := Finset.univ
      have hCtrl : ctrl.Nonempty := Finset.univ_nonempty
      let V : ℕ → SimplexGridIndex (Fin 3) 2 → ℝ := fun _ k ↦ (simplexGridNode (Fin 3) 1 2 k) 2
      let traj := mpeFeedbackTrajectory 0 1 ctrl hCtrl P D Pc Dc
        (kuhnSimplexInterp 1 2) V (fun _ a _ ↦ ((a : ℕ) : ℝ) + 1) y₀
      (∀ n k, 0 < traj n k) ∧
      (∀ n, ∑ k, traj n k = 1) ∧
      (∀ n, traj n ∈ subsimplex (Fin 3) 1) ∧
      (∀ n, traj n ∈ omegaBox (Fin 3) 1) ∧
      (∀ n, mpeCachedTrajectory 1 P D Pc Dc
        (fun k y ↦ mpeFeedbackControl 1 (0 + (k : ℝ) * 1) ctrl hCtrl P D Pc Dc
          (kuhnSimplexInterp 1 2) (V k) (fun _ a _ ↦ ((a : ℕ) : ℝ) + 1) y) y₀ n = traj n) := by
  let P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦
    Matrix.of ![![0, x 1 / 4, 0], ![x 0 / 2, 0, 0], ![0, x 1 / 4, 0]]
  let D : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ (P x)ᵀ
  let Pc : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun a ↦ Matrix.of fun _ _ ↦ ((a : ℕ) : ℝ) + 1
  let Dc : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun a ↦ (Pc a)ᵀ
  let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![7 / 10, 1 / 5, 1 / 10]
  have hy₀_pos : ∀ k, 0 < y₀ k := fun k ↦ by fin_cases k <;> norm_num [y₀]
  have hy₀_nn : ∀ k, 0 ≤ y₀ k := fun k ↦ (hy₀_pos k).le
  have hy₀_sum : ∑ k, y₀ k = 1 := by simp [Fin.sum_univ_three, y₀]; norm_num
  have hP_nn : ∀ x, (∀ k, 0 ≤ x k) → (P x).IsEntrywiseNonneg := fun x hx i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [P] <;> linarith [hx 0, hx 1]
  have hPc_nn : ∀ a ∈ (Finset.univ : Finset (Fin 2)), (Pc a).IsEntrywiseNonneg := fun a _ i j ↦ by
    fin_cases a <;> norm_num [Pc]
  let V : ℕ → SimplexGridIndex (Fin 3) 2 → ℝ := fun _ k ↦ (simplexGridNode (Fin 3) 1 2 k) 2
  let ctrl : Finset (Fin 2) := Finset.univ
  have hCtrl : ctrl.Nonempty := Finset.univ_nonempty
  refine ⟨P, D, Pc, Dc, y₀, hy₀_pos, hy₀_sum, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k
    exact mpeFeedbackTrajectory_pos (t₀ := 0) zero_le_one ctrl hCtrl
      (kuhnSimplexInterp 1 2) V (fun _ a _ ↦ ((a : ℕ) : ℝ) + 1) hy₀_pos hP_nn (fun _ _ ↦ rfl)
      hPc_nn (fun _ _ ↦ rfl) n k
  · intro n
    exact (sum_mpeFeedbackTrajectory (t₀ := 0) zero_le_one ctrl hCtrl
      (kuhnSimplexInterp 1 2) V (fun _ a _ ↦ ((a : ℕ) : ℝ) + 1) hy₀_nn hP_nn (fun _ _ ↦ rfl)
      hPc_nn (fun _ _ ↦ rfl) n).trans hy₀_sum
  · intro n
    have hmem := mpeFeedbackTrajectory_mem_subsimplex (t₀ := 0) zero_le_one ctrl hCtrl
      (kuhnSimplexInterp 1 2) V (fun _ a _ ↦ ((a : ℕ) : ℝ) + 1) hy₀_nn hP_nn
      (fun _ _ ↦ rfl) hPc_nn (fun _ _ ↦ rfl) n
    rwa [hy₀_sum] at hmem
  · intro n
    have hmem := mpeFeedbackTrajectory_mem_omegaBox (t₀ := 0) zero_le_one ctrl hCtrl
      (kuhnSimplexInterp 1 2) V (fun _ a _ ↦ ((a : ℕ) : ℝ) + 1) hy₀_nn hP_nn
      (fun _ _ ↦ rfl) hPc_nn (fun _ _ ↦ rfl) n
    rwa [hy₀_sum] at hmem
  · intro n
    exact mpeFeedbackTrajectory_cached_eq 0 1 ctrl hCtrl P D Pc Dc
      (kuhnSimplexInterp 1 2) V (fun _ a _ ↦ ((a : ℕ) : ℝ) + 1) y₀ n

end Witnesses

end DiscreteReconstruction

end NumericalAnalysis

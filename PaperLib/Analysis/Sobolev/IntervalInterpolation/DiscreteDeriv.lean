module

public import PaperLib.Analysis.Sobolev.IntervalInterpolation.Basic
public import PaperLib.Analysis.Sobolev.IntervalInterpolation.Pointwise

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Discrete `H¹`-Seminorm Bounds from Grid Suprema and `H^m` Energy, and Witnesses

Establishes the discrete `H¹`-seminorm bound (`Sobolev.exists_discreteH1Deriv_le`) for `C^m`
Banach-valued functions on bounded closed intervals `Set.Icc a b` (`a < b`), together with
non-vacuity witnesses and the constant-mode sharpness counterexample showing that the
`+ 4 * gridAvgNormSq` term in `Sobolev.exists_norm_sq_uniformGridNode_le` cannot be omitted.

## Main declarations

* `Sobolev.discreteH1Deriv_le_sobolevDerivEnergySq`: universal bound showing the discrete
  `H¹`-seminorm is at most `sobolevDerivEnergySq m u a b` for `1 ≤ m` and `1 ≤ M`.
* `Sobolev.exists_discreteH1Deriv_le`: for `m ≥ 1` and `a < b`, there exists `C ≥ 0` depending
  only on `m`, `a`, and `b` such that if `‖u (uniformGridNode a b M j)‖ ^ 2 ≤ Θ`, then
  `∑ j : Fin M, h * ‖h⁻¹ • (u (s j.succ) - u (s j.castSucc))‖ ^ 2 ≤`
  `C * Θ ^ (1 - 1 / m) * (sobolevDerivEnergy m u a b) ^ (2 / m)`.
* `Sobolev.gridAvgNormSq_sq_witness`, `Sobolev.sobolevDerivEnergy_sq_witness`,
  `Sobolev.pointwiseGridBound_witness`, `Sobolev.discreteH1Deriv_witness`: explicit non-vacuity
  witnesses on `E = ℝ`, `[a, b] = [0, 1]`, `m = 2`, `M = 4`, `u(t) = t^2`.
* `Sobolev.not_exists_norm_sq_uniformGridNode_le_without_avg`: sharpness witness on any
  `[Nontrivial E]` showing `+ 4 * gridAvgNormSq u a b M` cannot be omitted from
  `Sobolev.exists_norm_sq_uniformGridNode_le`.
-/

@[expose] public section

noncomputable section

namespace Sobolev

open MeasureTheory Set

/-! ### 4. Discrete `H¹`-Seminorm Bound -/

section DiscreteH1Bound

/-- Universal bound: for `1 ≤ m`, `a < b`, and `1 ≤ M`, the discrete `H¹`-seminorm of
`u ∈ C^m([a, b]; E)` is bounded above by `sobolevDerivEnergySq m u a b`. -/
theorem discreteH1Deriv_le_sobolevDerivEnergySq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b)
    {M : ℕ} (hM : 1 ≤ M) {u : ℝ → E} (hu : ContDiffOn ℝ m u (Set.Icc a b)) :
    let h : ℝ := (b - a) / M
    ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
        u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤
      sobolevDerivEnergySq m u a b := by
  intro h
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hu1 : ContDiffOn ℝ 1 u (Set.Icc a b) := hu.of_le (by exact_mod_cast hm)
  have hcont_g : ContinuousOn (fun τ ↦ ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2)
      (Set.Icc a b) :=
    (continuousOn_iteratedDerivWithin_Icc le_rfl hab hu1).norm.pow 2
  have hstep : ∀ j : Fin M,
      h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) - u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤
        ∫ τ in uniformGridNode a b M j.castSucc..uniformGridNode a b M j.succ,
          ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2 := fun j ↦ by
    have hsub_eq : uniformGridNode a b M j.succ - uniformGridNode a b M j.castSucc = h :=
      uniformGridNode_succ_sub hM j
    have hle : uniformGridNode a b M j.castSucc ≤ uniformGridNode a b M j.succ := by
      linarith [hh_pos]
    have hosc := norm_sub_sq_le_abs_sub_mul_integral hab hu1
      (uniformGridNode_mem_Icc hab.le M j.castSucc) (uniformGridNode_mem_Icc hab.le M j.succ)
    rw [min_eq_left hle, max_eq_right hle, hsub_eq, abs_of_pos hh_pos] at hosc
    calc h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
            u (uniformGridNode a b M j.castSucc))‖ ^ 2
        = h⁻¹ * ‖u (uniformGridNode a b M j.succ) - u (uniformGridNode a b M j.castSucc)‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos), mul_pow]
          field_simp [hh_pos.ne']
      _ ≤ h⁻¹ * (h * ∫ τ in uniformGridNode a b M j.castSucc..uniformGridNode a b M j.succ,
            ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hosc (inv_pos.mpr hh_pos).le
      _ = ∫ τ in uniformGridNode a b M j.castSucc..uniformGridNode a b M j.succ,
            ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hh_pos.ne', one_mul]
  have hsum_le : ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
        u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤
      ∑ j : Fin M, ∫ τ in uniformGridNode a b M ⟨0 + (j : ℕ) * 1, by omega⟩..
        uniformGridNode a b M ⟨0 + ((j : ℕ) + 1) * 1, by omega⟩,
          ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (hstep j).trans_eq (by congr 2 <;> exact Fin.ext (by simp))
  have htel := intervalIntegral_sum_uniformGridNode hab.le (M := M) hcont_g
    (B := 1) (j₀ := 0) (k := M) (by simp)
  have h0 : (⟨0, by omega⟩ : Fin (M + 1)) = 0 := Fin.ext rfl
  have hM_fin : (⟨0 + M * 1, by omega⟩ : Fin (M + 1)) = Fin.last M := Fin.ext (by simp)
  rw [htel, h0, hM_fin, uniformGridNode_zero, uniformGridNode_last hM] at hsum_le
  exact hsum_le.trans (integral_iteratedDerivWithin_norm_sq_le_sobolevDerivEnergySq u hab.le
    le_rfl hm)

private lemma exists_derivBasisSum_natNodes_bound (n : ℕ) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ σ ∈ Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ),
      ∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ
        (fun r : Fin (n + 2) ↦ (r : ℝ)) i).derivative.eval σ| ≤ M' := by
  let g : ℝ → ℝ := fun σ ↦
    ∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ
      (fun r : Fin (n + 2) ↦ (r : ℝ)) i).derivative.eval σ|
  have hg_cont : Continuous g := by
    change Continuous (fun σ ↦ ∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ
      (fun r : Fin (n + 2) ↦ (r : ℝ)) i).derivative.eval σ|)
    have hsum : ∀ {k : ℕ} (f : Fin k → ℝ → ℝ), (∀ i, Continuous (f i)) →
        Continuous (fun x ↦ ∑ i : Fin k, f i x) := by
      intro k; induction k with
      | zero => intro _ _; simpa using continuous_const
      | succ k ih =>
        intro f hf
        simp_rw [Fin.sum_univ_succ]
        exact (hf 0).add (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)
    exact hsum _ fun i ↦ (Polynomial.continuous _).abs
  have hne : (Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ)).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
  obtain ⟨σ₀, hσ₀_mem, hσ₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont.continuousOn
  exact ⟨g σ₀, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun σ hσ ↦ hσ₀_max hσ⟩

private lemma discreteH1Deriv_block_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {a b Θ M' : ℝ} (hab : a < b) (hΘ : 0 ≤ Θ)
    (hM' : ∀ σ ∈ Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ),
      ∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ
        (fun r : Fin (n + 2) ↦ (r : ℝ)) i).derivative.eval σ| ≤ M')
    {M : ℕ} (hM : 1 ≤ M) {u : ℝ → E} (hu : ContDiffOn ℝ (n + 2 : ℕ) u (Set.Icc a b))
    (hu_bd : ∀ j : Fin (M + 1), ‖u (uniformGridNode a b M j)‖ ^ 2 ≤ Θ)
    {k j₀ : ℕ} (hk : 1 ≤ k) (hjk : j₀ + (n + 1) * k ≤ M) :
    let B : ℕ := (n + 1) * k
    let h : ℝ := (b - a) / M
    let Δ : ℝ := (B : ℝ) * h
    let K'_sq : ℝ := M' ^ 2 / ((n.factorial : ℝ) ^ 2 * (2 * n + 3))
    ∑ r : Fin B, h * ‖h⁻¹ • (u (uniformGridNode a b M ⟨j₀ + ((r : ℕ) + 1) * 1, by omega⟩) -
        u (uniformGridNode a b M ⟨j₀ + (r : ℕ) * 1, by omega⟩))‖ ^ 2 ≤
      2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ) +
        2 * K'_sq * Δ ^ (2 * n + 2) *
          ∫ t in uniformGridNode a b M ⟨j₀, by omega⟩..
            uniformGridNode a b M ⟨j₀ + B, by omega⟩,
            ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 := by
  intro B h Δ K'_sq
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hB1 : 1 ≤ B := Nat.mul_pos (Nat.succ_pos n) hk
  have hB_pos : (0 : ℝ) < B := by positivity
  have hΔ_pos : 0 < Δ := mul_pos hB_pos hh_pos
  set t₀ : ℝ := uniformGridNode a b M ⟨j₀, by omega⟩
  set t₁ : ℝ := uniformGridNode a b M ⟨j₀ + B, by omega⟩
  set dt : ℝ := (k : ℝ) * h
  have hdt_pos : 0 < dt := mul_pos hk_pos hh_pos
  have hΔ_eq : Δ = (n + 1 : ℝ) * dt := by dsimp [Δ, dt, B]; push_cast; ring
  have ht₁_eq : t₁ = t₀ + Δ := by
    dsimp [t₀, t₁, Δ]
    rw [uniformGridNode_eq_add_mul_step hM, uniformGridNode_eq_add_mul_step hM]
    push_cast; ring
  have ht₀_ab : t₀ ∈ Set.Icc a b := uniformGridNode_mem_Icc hab.le M _
  have ht₁_ab : t₁ ∈ Set.Icc a b := uniformGridNode_mem_Icc hab.le M _
  have ht₀₁ : t₀ ≤ t₁ := by linarith [ht₁_eq, hΔ_pos]
  let ξ : Fin (n + 2) → ℝ := fun i ↦ uniformGridNode a b M ⟨j₀ + (i : ℕ) * k, by
    have : (i : ℕ) ≤ n + 1 := Nat.lt_succ_iff.mp i.isLt
    calc j₀ + (i : ℕ) * k ≤ j₀ + (n + 1) * k := Nat.add_le_add_left (Nat.mul_le_mul_right k this) j₀
      _ ≤ M := hjk
      _ < M + 1 := Nat.lt_succ_self M⟩
  have hξ_aff : ξ = fun i : Fin (n + 2) ↦ t₀ + dt * (i : ℝ) := by
    ext i; dsimp [ξ, t₀, dt]
    rw [uniformGridNode_eq_add_mul_step hM, uniformGridNode_eq_add_mul_step hM]
    push_cast; ring
  have hξ_inj : Function.Injective ξ := by
    rw [hξ_aff]
    exact fun i₁ i₂ h12 ↦ Fin.ext (Nat.cast_injective
      (mul_left_cancel₀ hdt_pos.ne' (add_left_cancel h12)))
  have hξ_t₀₁ : ∀ i : Fin (n + 2), ξ i ∈ Set.Icc t₀ t₁ := fun i ↦ by
    rw [hξ_aff, ht₁_eq, hΔ_eq]
    have hi : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    exact ⟨by nlinarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ i), hdt_pos.le],
      by nlinarith [hdt_pos.le]⟩
  let P : ℝ → E := Lagrange.nodalReconstruct ξ (fun i ↦ u (ξ i))
  have hM'_nn : 0 ≤ M' := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hM' 0 (Set.left_mem_Icc.mpr (by positivity)))
  have hderiv_sum_bd : ∀ τ ∈ Set.Icc t₀ t₁,
      ∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ ξ i).derivative.eval τ| ≤
        (n + 1 : ℝ) * M' / Δ := fun τ hτ ↦ by
    set σ : ℝ := (τ - t₀) / dt
    have hσ_mem : σ ∈ Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by
      have hτ₁ : τ ≤ t₀ + (n + 1 : ℝ) * dt := by linarith [hτ.2, ht₁_eq, hΔ_eq]
      exact ⟨div_nonneg (sub_nonneg.mpr hτ.1) hdt_pos.le,
        (div_le_iff₀ hdt_pos).mpr (by push_cast; linarith)⟩
    have hτ_eq : τ = t₀ + dt * σ := by dsimp [σ]; field_simp [hdt_pos.ne']; ring
    have heq_sum : ∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ ξ i).derivative.eval τ| =
        dt⁻¹ * ∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ
          (fun r : Fin (n + 2) ↦ (r : ℝ)) i).derivative.eval σ| := by
      rw [hξ_aff, hτ_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Lagrange.eval_derivative_basis_affine hdt_pos.ne' i σ, abs_mul,
        abs_of_pos (inv_pos.mpr hdt_pos)]
    rw [heq_sum]
    calc dt⁻¹ * ∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ
            (fun r : Fin (n + 2) ↦ (r : ℝ)) i).derivative.eval σ|
        ≤ dt⁻¹ * M' := mul_le_mul_of_nonneg_left (hM' σ hσ_mem) (inv_pos.mpr hdt_pos).le
      _ = (n + 1 : ℝ) * M' / Δ := by rw [hΔ_eq]; field_simp [hdt_pos.ne']
  have hP_deriv_cont : Continuous (deriv P) := by
    have hfn : deriv P = fun τ ↦ ∑ i : Fin (n + 2),
        (Lagrange.basis Finset.univ ξ i).derivative.eval τ • u (ξ i) :=
      funext fun τ ↦ (Lagrange.hasDerivAt_nodalReconstruct ξ _ τ).deriv
    rw [hfn]
    have hsum : ∀ {k : ℕ} (f : Fin k → ℝ → E), (∀ i, Continuous (f i)) →
        Continuous (fun x ↦ ∑ i : Fin k, f i x) := by
      intro k; induction k with
      | zero => intro _ _; simpa using continuous_const
      | succ k ih =>
        intro f hf
        simp_rw [Fin.sum_univ_succ]
        exact (hf 0).add (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)
    exact hsum _ fun i ↦ (Polynomial.continuous _).smul continuous_const
  have hu1 : ContDiffOn ℝ 1 u (Set.Icc a b) :=
    hu.of_le (by exact_mod_cast (by omega : 1 ≤ n + 2))
  have hu'_cont : ContinuousOn (iteratedDerivWithin 1 u (Set.Icc a b)) (Set.Icc a b) :=
    continuousOn_iteratedDerivWithin_Icc le_rfl hab hu1
  have hP_bd : ∫ τ in t₀..t₁, ‖deriv P τ‖ ^ 2 ≤ (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ) := by
    have hpt : ∀ τ ∈ Set.Icc t₀ t₁, ‖deriv P τ‖ ^ 2 ≤ ((n + 1 : ℝ) * M' / Δ) ^ 2 * Θ :=
      fun τ hτ ↦ by
        have htri : ‖deriv P τ‖ ≤
            (∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ ξ i).derivative.eval τ|) *
              Real.sqrt Θ := by
          rw [(Lagrange.hasDerivAt_nodalReconstruct ξ _ τ).deriv, Finset.sum_mul]
          calc ‖∑ i : Fin (n + 2), (Lagrange.basis Finset.univ ξ i).derivative.eval τ • u (ξ i)‖
              ≤ ∑ i : Fin (n + 2),
                  ‖(Lagrange.basis Finset.univ ξ i).derivative.eval τ • u (ξ i)‖ :=
                norm_sum_le _ _
            _ = ∑ i : Fin (n + 2),
                  |(Lagrange.basis Finset.univ ξ i).derivative.eval τ| * ‖u (ξ i)‖ :=
                Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ i : Fin (n + 2),
                  |(Lagrange.basis Finset.univ ξ i).derivative.eval τ| * Real.sqrt Θ := by
                gcongr with i; exact Real.le_sqrt_of_sq_le (hu_bd _)
        have htri2 : ‖deriv P τ‖ ≤ ((n + 1 : ℝ) * M' / Δ) * Real.sqrt Θ :=
          htri.trans (mul_le_mul_of_nonneg_right (hderiv_sum_bd τ hτ) (Real.sqrt_nonneg _))
        calc ‖deriv P τ‖ ^ 2
            ≤ (((n + 1 : ℝ) * M' / Δ) * Real.sqrt Θ) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri2 2
          _ = ((n + 1 : ℝ) * M' / Δ) ^ 2 * Θ := by rw [mul_pow, Real.sq_sqrt hΘ]
    calc ∫ τ in t₀..t₁, ‖deriv P τ‖ ^ 2
        ≤ ∫ _τ in t₀..t₁, ((n + 1 : ℝ) * M' / Δ) ^ 2 * Θ := by
          refine intervalIntegral.integral_mono_on ht₀₁
            ((hP_deriv_cont.norm.pow 2).intervalIntegrable _ _)
            (continuousOn_const.intervalIntegrable) hpt
      _ = Δ * (((n + 1 : ℝ) * M' / Δ) ^ 2 * Θ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, show t₁ - t₀ = Δ by linarith [ht₁_eq]]
      _ = (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ) := by field_simp [hΔ_pos.ne']
  have herr_bd : ∫ τ in t₀..t₁, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2 ≤
      K'_sq * Δ ^ (2 * n + 2) *
        ∫ t in t₀..t₁, ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 := by
    let I_blk : ℝ := ∫ t in t₀..t₁, ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2
    have hI_nn : 0 ≤ I_blk := intervalIntegral.integral_nonneg ht₀₁ fun _ _ ↦ sq_nonneg _
    have hpt : ∀ τ ∈ Set.Icc t₀ t₁,
        ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2 ≤
          K'_sq * Δ ^ (2 * n + 1) * I_blk := fun τ hτ ↦ by
      have herr := norm_derivWithin_sub_deriv_nodalReconstruct_sq_le (n := n + 1) (by omega)
        hab hu ht₀_ab ht₁_ab ht₀₁ hξ_inj hξ_t₀₁ hτ
      have hfac_eq : ((n + 1 : ℝ) * M' / Δ) ^ 2 *
          (Δ ^ (2 * (n + 1) + 1) / (((n + 1).factorial : ℝ) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1))) =
          K'_sq * Δ ^ (2 * n + 1) := by
        rw [Nat.factorial_succ, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
        push_cast
        dsimp [K'_sq]
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hΔ_pos.ne', hn1, hfac]
        ring
      have hsum_sq : (∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ ξ i).derivative.eval τ|) ^ 2 ≤
          ((n + 1 : ℝ) * M' / Δ) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hderiv_sum_bd τ hτ) 2
      calc ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2
          ≤ (∑ i : Fin (n + 2), |(Lagrange.basis Finset.univ ξ i).derivative.eval τ|) ^ 2 *
              ((t₁ - t₀) ^ (2 * (n + 1) + 1) /
                (((n + 1).factorial : ℝ) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1))) * I_blk := by
            simpa only [Nat.cast_add, Nat.cast_one] using herr
        _ ≤ ((n + 1 : ℝ) * M' / Δ) ^ 2 *
              (Δ ^ (2 * (n + 1) + 1) /
                (((n + 1).factorial : ℝ) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1))) * I_blk := by
            rw [show t₁ - t₀ = Δ by linarith [ht₁_eq]]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsum_sq (by positivity)) hI_nn
        _ = K'_sq * Δ ^ (2 * n + 1) * I_blk := by rw [hfac_eq]
    have hcont_err : ContinuousOn
        (fun τ ↦ ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2) (Set.Icc t₀ t₁) :=
      (((hu'_cont.mono (Set.Icc_subset_Icc ht₀_ab.1 ht₁_ab.2)).sub
        hP_deriv_cont.continuousOn).norm.pow 2)
    calc ∫ τ in t₀..t₁, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2
        ≤ ∫ _τ in t₀..t₁, K'_sq * Δ ^ (2 * n + 1) * I_blk :=
          intervalIntegral.integral_mono_on ht₀₁ (hcont_err.intervalIntegrable_of_Icc ht₀₁)
            (continuousOn_const.intervalIntegrable) hpt
      _ = Δ * (K'_sq * Δ ^ (2 * n + 1) * I_blk) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, show t₁ - t₀ = Δ by linarith [ht₁_eq]]
      _ = K'_sq * Δ ^ (2 * n + 2) * I_blk := by ring
  have hstep_r : ∀ r : Fin B,
      h * ‖h⁻¹ • (u (uniformGridNode a b M ⟨j₀ + ((r : ℕ) + 1) * 1, by omega⟩) -
          u (uniformGridNode a b M ⟨j₀ + (r : ℕ) * 1, by omega⟩))‖ ^ 2 ≤
        2 * (∫ τ in uniformGridNode a b M ⟨j₀ + (r : ℕ) * 1, by omega⟩..
            uniformGridNode a b M ⟨j₀ + ((r : ℕ) + 1) * 1, by omega⟩, ‖deriv P τ‖ ^ 2) +
          2 * (∫ τ in uniformGridNode a b M ⟨j₀ + (r : ℕ) * 1, by omega⟩..
            uniformGridNode a b M ⟨j₀ + ((r : ℕ) + 1) * 1, by omega⟩,
            ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2) := fun r ↦ by
    set a_r : ℝ := uniformGridNode a b M ⟨j₀ + (r : ℕ) * 1, by omega⟩
    set b_r : ℝ := uniformGridNode a b M ⟨j₀ + ((r : ℕ) + 1) * 1, by omega⟩
    have hab_r : b_r - a_r = h := by
      dsimp [a_r, b_r]
      rw [uniformGridNode_eq_add_mul_step hM, uniformGridNode_eq_add_mul_step hM]
      push_cast; ring
    have hle_r : a_r ≤ b_r := by linarith [hab_r, hh_pos]
    have ha_ab : a_r ∈ Set.Icc a b := uniformGridNode_mem_Icc hab.le M _
    have hb_ab : b_r ∈ Set.Icc a b := uniformGridNode_mem_Icc hab.le M _
    have hosc := norm_sub_sq_le_abs_sub_mul_integral hab hu1 ha_ab hb_ab
    rw [min_eq_left hle_r, max_eq_right hle_r, hab_r, abs_of_pos hh_pos] at hosc
    have hpt_split : ∀ τ ∈ Set.Icc a_r b_r,
        ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2 ≤
          2 * ‖deriv P τ‖ ^ 2 + 2 * ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2 :=
      fun τ _ ↦ norm_sq_le_two_mul_add _ _
    have hsub_ab : Set.Icc a_r b_r ⊆ Set.Icc a b := Set.Icc_subset_Icc ha_ab.1 hb_ab.2
    have hi1 : IntervalIntegrable (fun τ ↦ ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2)
        volume a_r b_r :=
      ((hu'_cont.mono hsub_ab).norm.pow 2).intervalIntegrable_of_Icc hle_r
    have hi2 : IntervalIntegrable (fun τ ↦ ‖deriv P τ‖ ^ 2) volume a_r b_r :=
      (hP_deriv_cont.norm.pow 2).intervalIntegrable _ _
    have hi3 : IntervalIntegrable
        (fun τ ↦ ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2) volume a_r b_r :=
      let hc3 := ((hu'_cont.mono hsub_ab).sub hP_deriv_cont.continuousOn).norm.pow 2
      hc3.intervalIntegrable_of_Icc hle_r
    have hint_split : ∫ τ in a_r..b_r, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2 ≤
        2 * (∫ τ in a_r..b_r, ‖deriv P τ‖ ^ 2) +
          2 * (∫ τ in a_r..b_r, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2) := by
      calc ∫ τ in a_r..b_r, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2
          ≤ ∫ τ in a_r..b_r, (2 * ‖deriv P τ‖ ^ 2 +
              2 * ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2) :=
            intervalIntegral.integral_mono_on hle_r hi1 ((hi2.const_mul 2).add (hi3.const_mul 2))
              hpt_split
        _ = 2 * (∫ τ in a_r..b_r, ‖deriv P τ‖ ^ 2) +
              2 * (∫ τ in a_r..b_r, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2) := by
            rw [intervalIntegral.integral_add (hi2.const_mul 2) (hi3.const_mul 2),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    calc h * ‖h⁻¹ • (u b_r - u a_r)‖ ^ 2
        = h⁻¹ * ‖u b_r - u a_r‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos), mul_pow]
          field_simp [hh_pos.ne']
      _ ≤ h⁻¹ * (h * ∫ τ in a_r..b_r, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hosc (inv_pos.mpr hh_pos).le
      _ = ∫ τ in a_r..b_r, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hh_pos.ne', one_mul]
      _ ≤ 2 * (∫ τ in a_r..b_r, ‖deriv P τ‖ ^ 2) +
            2 * (∫ τ in a_r..b_r, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2) :=
          hint_split
  have hjB : j₀ + B * 1 ≤ M := by dsimp [B]; omega
  have htel1 := intervalIntegral_sum_uniformGridNode hab.le (M := M)
    (f := fun τ ↦ ‖deriv P τ‖ ^ 2) (hP_deriv_cont.norm.pow 2).continuousOn
    (B := 1) (j₀ := j₀) (k := B) hjB
  have htel2 := intervalIntegral_sum_uniformGridNode hab.le (M := M)
    (f := fun τ ↦ ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2)
    (((hu'_cont.sub hP_deriv_cont.continuousOn).norm.pow 2)) (B := 1) (j₀ := j₀) (k := B) hjB
  simp only [mul_one] at htel1 htel2
  calc ∑ r : Fin B, h * ‖h⁻¹ • (u (uniformGridNode a b M ⟨j₀ + ((r : ℕ) + 1) * 1, by omega⟩) -
          u (uniformGridNode a b M ⟨j₀ + (r : ℕ) * 1, by omega⟩))‖ ^ 2
      ≤ ∑ r : Fin B, (2 * (∫ τ in uniformGridNode a b M ⟨j₀ + (r : ℕ) * 1, by omega⟩..
            uniformGridNode a b M ⟨j₀ + ((r : ℕ) + 1) * 1, by omega⟩, ‖deriv P τ‖ ^ 2) +
          2 * (∫ τ in uniformGridNode a b M ⟨j₀ + (r : ℕ) * 1, by omega⟩..
            uniformGridNode a b M ⟨j₀ + ((r : ℕ) + 1) * 1, by omega⟩,
            ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2)) :=
        Finset.sum_le_sum fun r _ ↦ hstep_r r
    _ = 2 * (∫ τ in t₀..t₁, ‖deriv P τ‖ ^ 2) +
          2 * (∫ τ in t₀..t₁, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ - deriv P τ‖ ^ 2) := by
        simp only [mul_one]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel1, htel2]
    _ ≤ 2 * ((n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ)) +
          2 * (K'_sq * Δ ^ (2 * n + 2) *
            ∫ t in t₀..t₁, ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hP_bd (by norm_num : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left herr_bd (by norm_num : (0 : ℝ) ≤ 2))
    _ = 2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ) +
          2 * K'_sq * Δ ^ (2 * n + 2) *
            ∫ t in uniformGridNode a b M ⟨j₀, by omega⟩..
              uniformGridNode a b M ⟨j₀ + B, by omega⟩,
              ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 := by dsimp [t₀, t₁]; ring

/-- **Discrete `H¹`-Seminorm Bound from Grid Suprema and `H^m` Energy.**
For every `m ≥ 1` and `a < b`, there exists a constant `C ≥ 0` depending only on `m`, `a`, and
`b` (independent of the Banach space `E`, the grid size `M`, the amplitude bound `Θ`, and the
function `u`) such that for every `M : ℕ` (`1 ≤ M`), `Θ ≥ 0`, and `u ∈ C^m([a, b]; E)`
satisfying `‖u (uniformGridNode a b M j)‖ ^ 2 ≤ Θ` for all `j`,
`∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -`
`u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤ C * Θ ^ (1 - 1 / m) *`
`(sobolevDerivEnergy m u a b) ^ (2 / m)` where `h = (b - a) / M`. -/
theorem exists_discreteH1Deriv_le {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b) :
    ∃ C ≥ 0, ∀ {E : Type*} (M : ℕ) (Θ : ℝ) (u : ℝ → E)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      1 ≤ M → 0 ≤ Θ → ContDiffOn ℝ m u (Set.Icc a b) →
      (∀ j : Fin (M + 1), ‖u (uniformGridNode a b M j)‖ ^ 2 ≤ Θ) →
      let h : ℝ := (b - a) / M
      ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
          u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤
        C * Θ ^ (1 - 1 / (m : ℝ)) * (sobolevDerivEnergy m u a b) ^ (2 / (m : ℝ)) := by
  set L : ℝ := b - a
  have hL_pos : 0 < L := sub_pos.mpr hab
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨1, zero_le_one, fun M Θ u _ _ _ hM hΘ hu _ ↦ ?_⟩
    have huniv := discreteH1Deriv_le_sobolevDerivEnergySq le_rfl hab hM hu
    rw [← sq_sobolevDerivEnergy 1 u hab.le] at huniv
    have hr1 : Θ ^ (1 - 1 / ((1 : ℕ) : ℝ)) = 1 := by simp
    have hr2 : sobolevDerivEnergy 1 u a b ^ (2 / ((1 : ℕ) : ℝ)) =
        sobolevDerivEnergy 1 u a b ^ 2 := by
      rw [Nat.cast_one, div_one, Real.rpow_two]
    simpa [hr1, hr2, one_mul] using huniv
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
    obtain ⟨M', hM'_nn, hM'_bd⟩ := exists_derivBasisSum_natNodes_bound n
    let K'_sq : ℝ := M' ^ 2 / ((n.factorial : ℝ) ^ 2 * (2 * n + 3))
    let C : ℝ := max (4 * ((n : ℝ) + 1) ^ 2 * L)
      (max ((2 * ((n : ℝ) + 1) / L) ^ (2 * n + 2))
        (16 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * L + 4 * K'_sq))
    have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
    refine ⟨C, hC_nn, fun M Θ u _ _ _ hM hΘ hu hu_bd ↦ ?_⟩
    intro h
    have hh_pos : 0 < h := div_pos hL_pos (by positivity)
    set D : ℝ := sobolevDerivEnergy (n + 2) u a b
    have huniv : ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
          u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤ D ^ 2 := by
      dsimp [D]; rw [sq_sobolevDerivEnergy (n + 2) u hab.le]
      exact discreteH1Deriv_le_sobolevDerivEnergySq (by omega) hab hM hu
    have hcoarse : ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
          u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤ 4 * L * Θ / h ^ 2 := by
      have hterm : ∀ j : Fin M,
          h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
            u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤ 4 * Θ / h := fun j ↦ by
        have hdiff' : ‖u (uniformGridNode a b M j.succ) -
            u (uniformGridNode a b M j.castSucc)‖ ^ 2 ≤ 4 * Θ := by
          have ha := norm_sub_le (u (uniformGridNode a b M j.succ))
            (u (uniformGridNode a b M j.castSucc))
          have hb : ‖u (uniformGridNode a b M j.succ) -
              u (uniformGridNode a b M j.castSucc)‖ ^ 2 ≤
              (‖u (uniformGridNode a b M j.succ)‖ +
                ‖u (uniformGridNode a b M j.castSucc)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ha 2
          have h2 : ‖u (uniformGridNode a b M j.succ) -
              u (uniformGridNode a b M j.castSucc)‖ ^ 2 ≤
              2 * ‖u (uniformGridNode a b M j.succ)‖ ^ 2 +
                2 * ‖u (uniformGridNode a b M j.castSucc)‖ ^ 2 := by
            nlinarith [sq_nonneg (‖u (uniformGridNode a b M j.succ)‖ -
              ‖u (uniformGridNode a b M j.castSucc)‖)]
          linarith [hu_bd j.succ, hu_bd j.castSucc]
        calc h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
                u (uniformGridNode a b M j.castSucc))‖ ^ 2
            = h⁻¹ * ‖u (uniformGridNode a b M j.succ) -
                u (uniformGridNode a b M j.castSucc)‖ ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos), mul_pow]
              field_simp [hh_pos.ne']
          _ ≤ h⁻¹ * (4 * Θ) := mul_le_mul_of_nonneg_left hdiff' (inv_pos.mpr hh_pos).le
          _ = 4 * Θ / h := by ring
      calc ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
              u (uniformGridNode a b M j.castSucc))‖ ^ 2
          ≤ ∑ _j : Fin M, (4 * Θ / h) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (M : ℝ) * (4 * Θ / h) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 4 * L * Θ / h ^ 2 := by
            dsimp [h]; field_simp [hh_pos.ne', (by positivity : (M : ℝ) ≠ 0)]
    rcases hΘ.eq_or_lt with rfl | hΘ_pos
    · have hzero : ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
            u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤ 0 := by simpa using hcoarse
      have hnn : 0 ≤ C * (0 : ℝ) ^ (1 - 1 / ((n + 2 : ℕ) : ℝ)) * D ^ (2 / ((n + 2 : ℕ) : ℝ)) :=
        mul_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg le_rfl _))
          (Real.rpow_nonneg (sobolevDerivEnergy_nonneg _ _ _ _) _)
      exact hzero.trans hnn
    · rcases (sobolevDerivEnergy_nonneg (n + 2) u a b).eq_or_lt with hD0 | hD_pos
      · have hzero : ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
              u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤ 0 := by
          simpa [D, ← hD0] using huniv
        have hnn : 0 ≤ C * Θ ^ (1 - 1 / ((n + 2 : ℕ) : ℝ)) * D ^ (2 / ((n + 2 : ℕ) : ℝ)) :=
          mul_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg hΘ_pos.le _))
            (Real.rpow_nonneg (sobolevDerivEnergy_nonneg _ _ _ _) _)
        exact hzero.trans hnn
      · obtain ⟨hδ_pos, hδ_pow, _, hδ_rat⟩ :=
          rpow_scale_identities (m := n + 2) (by omega) hΘ_pos hD_pos
        set δ : ℝ := (Θ / D ^ 2) ^ (1 / (2 * ((n + 2 : ℕ) : ℝ)))
        have hDδ : D ^ 2 * δ ^ (2 * n + 4) = Θ := by
          dsimp [δ, D]; rw [show 2 * n + 4 = 2 * (n + 2) by ring, hδ_pow]
          field_simp [hD_pos.ne']
        have hD_term : D ^ 2 * δ ^ (2 * n + 2) = Θ / δ ^ 2 :=
          eq_div_of_mul_eq (sq_pos_of_pos hδ_pos).ne' (by rw [mul_assoc, ← hDδ]; ring)
        have hC_step : ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
              u (uniformGridNode a b M j.castSucc))‖ ^ 2 ≤ C * (Θ / δ ^ 2) := by
          by_cases hδ_big : L / (2 * ((n : ℝ) + 1)) < δ
          · have hpow_lt : (L / (2 * ((n : ℝ) + 1))) ^ (2 * n + 2) < δ ^ (2 * n + 2) :=
              pow_lt_pow_left₀ hδ_big (by positivity) (by positivity)
            have hD_lt : D ^ 2 < (2 * ((n : ℝ) + 1) / L) ^ (2 * n + 2) * (Θ / δ ^ 2) := by
              rw [← hD_term, mul_comm (D ^ 2)]
              have hinv_lt : (δ ^ (2 * n + 2))⁻¹ < ((L / (2 * ((n : ℝ) + 1))) ^ (2 * n + 2))⁻¹ :=
                (inv_lt_inv₀ (pow_pos hδ_pos _) (by positivity)).mpr hpow_lt
              calc D ^ 2 = (δ ^ (2 * n + 2) * D ^ 2) * (δ ^ (2 * n + 2))⁻¹ := by
                    field_simp [(pow_pos hδ_pos (2 * n + 2)).ne']
                _ < (δ ^ (2 * n + 2) * D ^ 2) *
                      ((L / (2 * ((n : ℝ) + 1))) ^ (2 * n + 2))⁻¹ :=
                    mul_lt_mul_of_pos_left hinv_lt
                      (mul_pos (pow_pos hδ_pos _) (sq_pos_of_pos hD_pos))
                _ = (2 * ((n : ℝ) + 1) / L) ^ (2 * n + 2) * (δ ^ (2 * n + 2) * D ^ 2) := by
                    rw [← inv_pow, inv_div]; ring
            have hC_ge : (2 * ((n : ℝ) + 1) / L) ^ (2 * n + 2) ≤ C :=
              le_trans (le_max_left _ _) (le_max_right _ _)
            exact huniv.trans (hD_lt.le.trans (mul_le_mul_of_nonneg_right hC_ge
              (div_pos hΘ_pos (sq_pos_of_pos hδ_pos)).le))
          · have hδ_le : δ ≤ L / (2 * ((n : ℝ) + 1)) := not_lt.mp hδ_big
            by_cases hδ_small : δ < ((n : ℝ) + 1) * h
            · have hh_inv : 1 / h ^ 2 ≤ ((n : ℝ) + 1) ^ 2 / δ ^ 2 := by
                rw [div_le_div_iff₀ (sq_pos_of_pos hh_pos) (sq_pos_of_pos hδ_pos), one_mul]
                calc δ ^ 2 ≤ (((n : ℝ) + 1) * h) ^ 2 :=
                      pow_le_pow_left₀ hδ_pos.le hδ_small.le 2
                  _ = ((n : ℝ) + 1) ^ 2 * h ^ 2 := by ring
              have hC_ge : 4 * ((n : ℝ) + 1) ^ 2 * L ≤ C := le_max_left _ _
              calc ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
                      u (uniformGridNode a b M j.castSucc))‖ ^ 2
                  ≤ 4 * L * Θ / h ^ 2 := hcoarse
                _ = 4 * L * Θ * (1 / h ^ 2) := by ring
                _ ≤ 4 * L * Θ * (((n : ℝ) + 1) ^ 2 / δ ^ 2) :=
                    mul_le_mul_of_nonneg_left hh_inv (by positivity)
                _ = (4 * ((n : ℝ) + 1) ^ 2 * L) * (Θ / δ ^ 2) := by ring
                _ ≤ C * (Θ / δ ^ 2) :=
                    mul_le_mul_of_nonneg_right hC_ge (div_pos hΘ_pos (sq_pos_of_pos hδ_pos)).le
            · have hnh_le : ((n : ℝ) + 1) * h ≤ δ := not_lt.mp hδ_small
              have hnh_pos : (0 : ℝ) < ((n : ℝ) + 1) * h := by positivity
              set k : ℕ := Nat.floor (δ / (((n : ℝ) + 1) * h))
              have hk1 : 1 ≤ k :=
                (Nat.le_floor_iff (div_nonneg hδ_pos.le hnh_pos.le)).mpr
                  (by simpa using (one_le_div hnh_pos).mpr hnh_le)
              set B : ℕ := (n + 1) * k
              have hB1 : 1 ≤ B := Nat.mul_pos (Nat.succ_pos n) hk1
              have hB_pos_nat : 0 < B := Nat.lt_of_lt_of_le Nat.zero_lt_one hB1
              set Δ : ℝ := (B : ℝ) * h
              have hΔ_pos : 0 < Δ := mul_pos (by positivity) hh_pos
              have hΔ_le : Δ ≤ δ := by
                have hk_le := Nat.floor_le
                  (div_nonneg hδ_pos.le (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * h))
                calc Δ = (k : ℝ) * (((n : ℝ) + 1) * h) := by dsimp [Δ, B]; push_cast; ring
                  _ ≤ (δ / (((n : ℝ) + 1) * h)) * (((n : ℝ) + 1) * h) :=
                      mul_le_mul_of_nonneg_right hk_le (by positivity)
                  _ = δ := div_mul_cancel₀ _ (by positivity)
              have hδ_lt_2Δ : δ < 2 * Δ := by
                have hk_lt : δ / (((n : ℝ) + 1) * h) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
                have hk2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
                  have : k + 1 ≤ 2 * k := by omega
                  exact_mod_cast this
                have hlt2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * h)).mp
                  (lt_of_lt_of_le hk_lt hk2)
                calc δ < 2 * (k : ℝ) * (((n : ℝ) + 1) * h) := hlt2
                  _ = 2 * Δ := by dsimp [Δ, B]; push_cast; ring
              have h2B_le_M : 2 * B ≤ M := by
                have hΔ_half : Δ ≤ L / 2 := hΔ_le.trans (hδ_le.trans (by
                  exact div_le_div_of_nonneg_left hL_pos.le (by positivity)
                    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])))
                have h2B_real : (2 * (B : ℝ)) ≤ (M : ℝ) := by
                  calc (2 * (B : ℝ)) = 2 * Δ / h := by dsimp [Δ]; field_simp [hh_pos.ne']
                    _ ≤ 2 * (L / 2) / h := div_le_div_of_nonneg_right (by linarith) hh_pos.le
                    _ = M := by dsimp [h]; field_simp [hL_pos.ne', (by positivity : (M : ℝ) ≠ 0)]
                exact_mod_cast (by push_cast; exact h2B_real : ((2 * B : ℕ) : ℝ) ≤ (M : ℝ))
              set q : ℕ := M / B
              have hq1 : 1 ≤ q := Nat.div_pos (by omega) hB_pos_nat
              have hqB_le : q * B ≤ M := Nat.div_mul_le_self M B
              have hM_lt_q1B : M - B < q * B := by
                have hrem : M % B < B := Nat.mod_lt M hB_pos_nat
                have hdiv := Nat.div_add_mod M B
                rw [mul_comm B (M / B)] at hdiv
                change q * B + M % B = M at hdiv
                omega
              have hcB_add : ∀ (c : Fin q), (c : ℕ) * B + B ≤ M := fun c ↦ by
                have hc : (c : ℕ) + 1 ≤ q := c.isLt
                calc (c : ℕ) * B + B = ((c : ℕ) + 1) * B := by ring
                  _ ≤ q * B := Nat.mul_le_mul_right B hc
                  _ ≤ M := hqB_le
              have hcBr_lt : ∀ (c : Fin q) (r : Fin B), (c : ℕ) * B + (r : ℕ) < q * B :=
                fun c r ↦ by
                  have hc : (c : ℕ) + 1 ≤ q := c.isLt
                  calc (c : ℕ) * B + (r : ℕ) < (c : ℕ) * B + B := Nat.add_lt_add_left r.isLt _
                    _ = ((c : ℕ) + 1) * B := by ring
                    _ ≤ q * B := Nat.mul_le_mul_right B hc
              let term : Fin M → ℝ := fun j ↦
                h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
                  u (uniformGridNode a b M j.castSucc))‖ ^ 2
              have hterm_nn : ∀ j, 0 ≤ term j := fun j ↦ mul_nonneg hh_pos.le (sq_nonneg _)
              have hsplit_sum : ∑ j : Fin M, term j =
                  ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < q * B), term j +
                    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ ¬((j : ℕ) < q * B)), term j :=
                (Finset.sum_filter_add_sum_filter_not Finset.univ _ term).symm
              have hmain_part :
                  ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < q * B), term j =
                    ∑ c : Fin q, ∑ r : Fin B,
                      term ⟨(c : ℕ) * B + (r : ℕ), (hcBr_lt c r).trans_le hqB_le⟩ := by
                rw [← Fintype.sum_prod_type']
                refine Finset.sum_bij
                  (fun j hj ↦ (⟨(j : ℕ) / B, (Nat.div_lt_iff_lt_mul hB_pos_nat).mpr
                    (Finset.mem_filter.mp hj).2⟩,
                    ⟨(j : ℕ) % B, Nat.mod_lt _ hB_pos_nat⟩))
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun j₁ _ j₂ _ heq ↦ Fin.ext (by
                    have hd := congrArg (fun p : Fin q × Fin B ↦ (p.1 : ℕ)) heq
                    have hm := congrArg (fun p : Fin q × Fin B ↦ (p.2 : ℕ)) heq
                    simp only at hd hm
                    rw [← Nat.div_add_mod (j₁ : ℕ) B, ← Nat.div_add_mod (j₂ : ℕ) B, hd, hm,
                      mul_comm]))
                  (fun ⟨c, r⟩ _ ↦ ⟨⟨(c : ℕ) * B + (r : ℕ), (hcBr_lt c r).trans_le hqB_le⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcBr_lt c r⟩,
                    Prod.ext (Fin.ext (by
                      simp only
                      rw [mul_comm _ B, Nat.mul_add_div hB_pos_nat,
                        Nat.div_eq_of_lt r.isLt, add_zero]))
                      (Fin.ext (by
                        simp only
                        rw [mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]))⟩)
                  (fun j hj ↦ by
                    congr 1; apply Fin.ext; simp only
                    rw [mul_comm, Nat.div_add_mod])
              have htail_part :
                  ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ ¬((j : ℕ) < q * B)), term j ≤
                    ∑ r : Fin B, term ⟨(M - B) + (r : ℕ), by
                      have := r.isLt; omega⟩ := by
                let s_tail := Finset.univ.filter (fun j : Fin M ↦ ¬((j : ℕ) < q * B))
                let f_tail : Fin M → Fin B := fun j ↦ ⟨(j : ℕ) - (M - B), by omega⟩
                have hinj : Set.InjOn f_tail (s_tail : Set (Fin M)) :=
                  fun j₁ hj₁ j₂ hj₂ heq ↦ by
                    have h1 : M - B ≤ (j₁ : ℕ) := by
                      have := (Finset.mem_filter.mp hj₁).2; omega
                    have h2 : M - B ≤ (j₂ : ℕ) := by
                      have := (Finset.mem_filter.mp hj₂).2; omega
                    have hv := congrArg Fin.val heq
                    dsimp [f_tail] at hv
                    exact Fin.ext (by omega)
                calc ∑ j ∈ s_tail, term j
                    = ∑ j ∈ s_tail, term ⟨(M - B) + (f_tail j : ℕ), by
                        have := (f_tail j).isLt; omega⟩ := by
                      refine Finset.sum_congr rfl fun j hj ↦ ?_
                      have h1 : M - B ≤ (j : ℕ) := by
                        have := (Finset.mem_filter.mp hj).2; omega
                      congr 1; apply Fin.ext; dsimp [f_tail]; omega
                  _ = ∑ r ∈ s_tail.image f_tail, term ⟨(M - B) + (r : ℕ), by
                        have := r.isLt; omega⟩ := by
                      rw [Finset.sum_image
                        (f := fun r : Fin B ↦ term ⟨(M - B) + (r : ℕ), by
                          have := r.isLt; omega⟩)
                        (g := f_tail) hinj]
                  _ ≤ ∑ r : Fin B, term ⟨(M - B) + (r : ℕ), by
                        have := r.isLt; omega⟩ :=
                      Finset.sum_le_univ_sum_of_nonneg fun r ↦ hterm_nn _
              have hblock_c : ∀ c : Fin q,
                  ∑ r : Fin B, term ⟨(c : ℕ) * B + (r : ℕ), (hcBr_lt c r).trans_le hqB_le⟩ ≤
                    2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ) +
                      2 * K'_sq * Δ ^ (2 * n + 2) *
                        ∫ t in uniformGridNode a b M
                            ⟨(c : ℕ) * B, Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ B)
                              (hcB_add c))⟩..
                          uniformGridNode a b M ⟨(c : ℕ) * B + B, Nat.lt_succ_of_le (hcB_add c)⟩,
                          ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 := fun c ↦ by
                have hc_le : (c : ℕ) * B + (n + 1) * k ≤ M := hcB_add c
                have hblk := discreteH1Deriv_block_le hab hΘ hM'_bd hM hu hu_bd hk1 hc_le
                refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans_le hblk
                dsimp [term]
                have h1 : (⟨(c : ℕ) * B + (r : ℕ) + 1, by
                      have := (hcBr_lt c r).trans_le hqB_le; omega⟩ : Fin (M + 1)) =
                    ⟨(c : ℕ) * B + ((r : ℕ) + 1) * 1, by
                      have := r.isLt; have := hcB_add c; omega⟩ :=
                  Fin.ext (by simp [add_assoc])
                have h2 : (⟨(c : ℕ) * B + (r : ℕ), by
                      have := (hcBr_lt c r).trans_le hqB_le; omega⟩ : Fin (M + 1)) =
                    ⟨(c : ℕ) * B + (r : ℕ) * 1, by
                      have := r.isLt; have := hcB_add c; omega⟩ :=
                  Fin.ext (by simp)
                rw [h1, h2]
              have hblock_tail :
                  ∑ r : Fin B, term ⟨(M - B) + (r : ℕ), by have := r.isLt; omega⟩ ≤
                    2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ) +
                      2 * K'_sq * Δ ^ (2 * n + 2) *
                        ∫ t in uniformGridNode a b M ⟨M - B, by omega⟩..
                          uniformGridNode a b M ⟨(M - B) + B, by omega⟩,
                          ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 := by
                have htail_le : (M - B) + (n + 1) * k ≤ M := by dsimp [B]; omega
                have hblk := discreteH1Deriv_block_le hab hΘ hM'_bd hM hu hu_bd hk1 htail_le
                refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans_le hblk
                dsimp [term]
                have h1 : (⟨(M - B) + (r : ℕ) + 1, by have := r.isLt; omega⟩ : Fin (M + 1)) =
                    ⟨(M - B) + ((r : ℕ) + 1) * 1, by
                      have := r.isLt; dsimp [B] at *; omega⟩ :=
                  Fin.ext (by simp [add_assoc])
                have h2 : (⟨(M - B) + (r : ℕ), by have := r.isLt; omega⟩ : Fin (M + 1)) =
                    ⟨(M - B) + (r : ℕ) * 1, by
                      have := r.isLt; dsimp [B] at *; omega⟩ :=
                  Fin.ext (by simp)
                rw [h1, h2]
              have hcont_m : ContinuousOn
                  (fun t ↦ ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2) (Set.Icc a b) :=
                (continuousOn_iteratedDerivWithin_Icc le_rfl hab hu).norm.pow 2
              have hint_m : IntervalIntegrable
                  (fun t ↦ ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2) volume a b :=
                intervalIntegrable_norm_iteratedDerivWithin_sq le_rfl hab hu
                  (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
              have hsum_int_q :
                  ∑ c : Fin q, ∫ t in uniformGridNode a b M
                      ⟨(c : ℕ) * B, Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ B)
                        (hcB_add c))⟩..
                      uniformGridNode a b M ⟨(c : ℕ) * B + B, Nat.lt_succ_of_le (hcB_add c)⟩,
                        ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 ≤ D ^ 2 := by
                have htel_q := intervalIntegral_sum_uniformGridNode hab.le (M := M) hcont_m
                  (B := B) (j₀ := 0) (k := q) (by simpa using hqB_le)
                have heq_sum :
                    ∑ c : Fin q, ∫ t in uniformGridNode a b M
                        ⟨(c : ℕ) * B, Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ B)
                          (hcB_add c))⟩..
                        uniformGridNode a b M ⟨(c : ℕ) * B + B, Nat.lt_succ_of_le (hcB_add c)⟩,
                          ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 =
                      ∫ t in uniformGridNode a b M ⟨0, by omega⟩..
                        uniformGridNode a b M ⟨0 + q * B, by simpa using hqB_le⟩,
                        ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 := by
                  rw [← htel_q]
                  refine Finset.sum_congr rfl fun c _ ↦ ?_
                  simp only [zero_add, add_mul, one_mul]
                rw [heq_sum]; dsimp [D]; rw [sq_sobolevDerivEnergy (n + 2) u hab.le]
                have hle_qB : uniformGridNode a b M ⟨0, by omega⟩ ≤
                    uniformGridNode a b M ⟨0 + q * B, by simpa using hqB_le⟩ := by
                  rw [uniformGridNode_eq_add_mul_step hM, uniformGridNode_eq_add_mul_step hM]
                  simp only [CharP.cast_eq_zero, zero_mul, add_zero, zero_add]
                  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)
                have hmono := intervalIntegral_mono_sub hab.le hle_qB
                  (uniformGridNode_mem_Icc hab.le M _).1 (uniformGridNode_mem_Icc hab.le M _).2
                  (fun _ ↦ sq_nonneg _) hint_m
                exact hmono.trans (integral_iteratedDerivWithin_norm_sq_le_sobolevDerivEnergySq u
                  hab.le (by omega) le_rfl)
              have htail_int : ∫ t in uniformGridNode a b M ⟨M - B, by omega⟩..
                    uniformGridNode a b M ⟨(M - B) + B, by omega⟩,
                    ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2 ≤ D ^ 2 := by
                dsimp [D]; rw [sq_sobolevDerivEnergy (n + 2) u hab.le]
                have hle_t : uniformGridNode a b M ⟨M - B, by omega⟩ ≤
                    uniformGridNode a b M ⟨(M - B) + B, by omega⟩ := by
                  rw [uniformGridNode_eq_add_mul_step hM, uniformGridNode_eq_add_mul_step hM]
                  gcongr; exact_mod_cast Nat.le_add_right (M - B) B
                exact (intervalIntegral_mono_sub hab.le hle_t
                  (uniformGridNode_mem_Icc hab.le M _).1 (uniformGridNode_mem_Icc hab.le M _).2
                  (fun _ ↦ sq_nonneg _) hint_m).trans
                  (integral_iteratedDerivWithin_norm_sq_le_sobolevDerivEnergySq u
                    hab.le (by omega) le_rfl)
              have hq1_le : (q : ℝ) + 1 ≤ 2 * (L / Δ) := by
                have hq_le : (q : ℝ) ≤ L / Δ := by
                  have hqB_real : (q : ℝ) * (B : ℝ) ≤ (M : ℝ) := by exact_mod_cast hqB_le
                  calc (q : ℝ) ≤ (M : ℝ) / (B : ℝ) := (le_div_iff₀ (by positivity)).mpr hqB_real
                    _ = L / Δ := by
                        dsimp [Δ, h]
                        field_simp [hL_pos.ne', (by positivity : (B : ℝ) ≠ 0),
                          (by positivity : (M : ℝ) ≠ 0)]
                have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq1
                linarith
              have hΔ_inv : 1 / Δ ^ 2 ≤ 4 / δ ^ 2 := by
                rw [div_le_div_iff₀ (sq_pos_of_pos hΔ_pos) (sq_pos_of_pos hδ_pos)]
                nlinarith [hδ_lt_2Δ, hδ_pos]
              have hΘ_bd : ((q : ℝ) + 1) * (2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ)) ≤
                  16 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * L * (Θ / δ ^ 2) := by
                calc ((q : ℝ) + 1) * (2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ))
                    ≤ (2 * (L / Δ)) * (2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ)) :=
                      mul_le_mul_of_nonneg_right hq1_le (by positivity)
                  _ = 4 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * L * Θ * (1 / Δ ^ 2) := by
                      field_simp [hΔ_pos.ne']; ring
                  _ ≤ 4 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * L * Θ * (4 / δ ^ 2) :=
                      mul_le_mul_of_nonneg_left hΔ_inv (by positivity)
                  _ = 16 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * L * (Θ / δ ^ 2) := by ring
              have hD_bd : 2 * K'_sq * Δ ^ (2 * n + 2) * (D ^ 2 + D ^ 2) ≤
                  4 * K'_sq * (Θ / δ ^ 2) := by
                have hpow_le : Δ ^ (2 * n + 2) ≤ δ ^ (2 * n + 2) :=
                  pow_le_pow_left₀ hΔ_pos.le hΔ_le _
                have hK_nn : 0 ≤ K'_sq := by dsimp [K'_sq]; positivity
                calc 2 * K'_sq * Δ ^ (2 * n + 2) * (D ^ 2 + D ^ 2)
                    = 4 * K'_sq * Δ ^ (2 * n + 2) * D ^ 2 := by ring
                  _ ≤ 4 * K'_sq * δ ^ (2 * n + 2) * D ^ 2 :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by norm_num) hK_nn))
                        (sq_nonneg D)
                  _ = 4 * K'_sq * (D ^ 2 * δ ^ (2 * n + 2)) := by ring
                  _ = 4 * K'_sq * (Θ / δ ^ 2) := by rw [hD_term]
              have hC_ge : 16 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * L + 4 * K'_sq ≤ C :=
                le_trans (le_max_right _ _) (le_max_right _ _)
              calc ∑ j : Fin M, term j
                  = ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < q * B), term j +
                      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ ¬((j : ℕ) < q * B)), term j :=
                    hsplit_sum
                _ ≤ (∑ c : Fin q, (2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ) +
                        2 * K'_sq * Δ ^ (2 * n + 2) *
                          ∫ t in uniformGridNode a b M
                              ⟨(c : ℕ) * B, Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ B)
                                (hcB_add c))⟩..
                            uniformGridNode a b M ⟨(c : ℕ) * B + B, Nat.lt_succ_of_le (hcB_add c)⟩,
                            ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2)) +
                      (2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ) +
                        2 * K'_sq * Δ ^ (2 * n + 2) *
                          ∫ t in uniformGridNode a b M ⟨M - B, by omega⟩..
                            uniformGridNode a b M ⟨(M - B) + B, by omega⟩,
                            ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2) := by
                    refine add_le_add ?_ (htail_part.trans hblock_tail)
                    rw [hmain_part]; exact Finset.sum_le_sum fun c _ ↦ hblock_c c
                _ = ((q : ℝ) + 1) * (2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ)) +
                      2 * K'_sq * Δ ^ (2 * n + 2) *
                        ((∑ c : Fin q, ∫ t in uniformGridNode a b M
                              ⟨(c : ℕ) * B, Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ B)
                                (hcB_add c))⟩..
                            uniformGridNode a b M ⟨(c : ℕ) * B + B, Nat.lt_succ_of_le (hcB_add c)⟩,
                              ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2) +
                          ∫ t in uniformGridNode a b M ⟨M - B, by omega⟩..
                            uniformGridNode a b M ⟨(M - B) + B, by omega⟩,
                            ‖iteratedDerivWithin (n + 2) u (Set.Icc a b) t‖ ^ 2) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
                _ ≤ ((q : ℝ) + 1) * (2 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * (Θ / Δ)) +
                      2 * K'_sq * Δ ^ (2 * n + 2) * (D ^ 2 + D ^ 2) := by
                    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
                      (add_le_add hsum_int_q htail_int) (by dsimp [K'_sq]; positivity))
                _ ≤ (16 * (n + 1 : ℝ) ^ 2 * M' ^ 2 * L + 4 * K'_sq) * (Θ / δ ^ 2) := by
                    linarith [hΘ_bd, hD_bd]
                _ ≤ C * (Θ / δ ^ 2) :=
                    mul_le_mul_of_nonneg_right hC_ge (div_pos hΘ_pos (sq_pos_of_pos hδ_pos)).le
        calc ∑ j : Fin M, h * ‖h⁻¹ • (u (uniformGridNode a b M j.succ) -
                u (uniformGridNode a b M j.castSucc))‖ ^ 2
            ≤ C * (Θ / δ ^ 2) := hC_step
          _ = C * Θ ^ (1 - 1 / ((n + 2 : ℕ) : ℝ)) * D ^ (2 / ((n + 2 : ℕ) : ℝ)) := by
              dsimp [δ, D]; rw [hδ_rat, mul_assoc]

end DiscreteH1Bound

/-! ### 5. Non-Vacuity and Constant-Mode Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity computation: for `u(t) = t ^ 2` on `[0, 1]` with `M = 4`,
`gridAvgNormSq u 0 1 4 = 177 / 640 > 0`. -/
theorem gridAvgNormSq_sq_witness :
    gridAvgNormSq (fun t : ℝ ↦ t ^ 2) 0 1 4 = 177 / 640 := by
  rw [gridAvgNormSq_def, Fin.sum_univ_five]
  simp only [uniformGridNode_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- Non-vacuity computation: for `u(t) = t ^ 2` on `[0, 1]` and `m = 2`,
`sobolevDerivEnergy 2 u 0 1 = Real.sqrt (16 / 3) > 0`. -/
theorem sobolevDerivEnergy_sq_witness :
    sobolevDerivEnergy 2 (fun t : ℝ ↦ t ^ 2) 0 1 = Real.sqrt (16 / 3) := by
  rw [sobolevDerivEnergy_def, sobolevDerivEnergySq_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 1) t = 2 * t := fun t ht ↦ by
    rw [iteratedDerivWithin_one]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 1) t = 2 := fun t ht ↦ by
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
    have hcongr : Set.EqOn (derivWithin (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 1)) (fun s ↦ 2 * s)
        (Set.Icc 0 1) := fun s hs ↦ by
      rw [← iteratedDerivWithin_one]; exact hderiv1 s hs
    rw [derivWithin_congr hcongr (hcongr ht)]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hint1 : ∫ t in (0 : ℝ)..1,
      ‖iteratedDerivWithin 1 (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 1) t‖ ^ 2 = 4 / 3 := by
    have hcongr : Set.EqOn
        (fun t ↦ ‖iteratedDerivWithin 1 (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 1) t‖ ^ 2)
        (fun t : ℝ ↦ 4 * t ^ 2) (Set.uIcc 0 1) := fun t ht ↦ by
      dsimp only
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [hderiv1 t ht, Real.norm_eq_abs, sq_abs]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hint2 : ∫ t in (0 : ℝ)..1,
      ‖iteratedDerivWithin 2 (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 1) t‖ ^ 2 = 4 := by
    have hcongr : Set.EqOn
        (fun t ↦ ‖iteratedDerivWithin 2 (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 1) t‖ ^ 2)
        (fun _ : ℝ ↦ (4 : ℝ)) (Set.uIcc 0 1) := fun t ht ↦ by
      dsimp only
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [hderiv2 t ht, Real.norm_eq_abs, sq_abs]; norm_num
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hint1, hint2]
  norm_num

/-- Non-vacuity witness for `Sobolev.exists_norm_sq_uniformGridNode_le`: on `E = ℝ`, `[0, 1]`,
`m = 2`, `M = 4`, and `u(t) = t ^ 2`, both the left-hand side at `j = Fin.last 4` (`= 1`) and the
right-hand side of the bound are strictly positive. -/
theorem pointwiseGridBound_witness :
    ∃ C ≥ 0,
      0 < ‖(fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 (Fin.last 4))‖ ^ 2 ∧
      ‖(fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 (Fin.last 4))‖ ^ 2 ≤
        C * (gridAvgNormSq (fun t : ℝ ↦ t ^ 2) 0 1 4) ^ (1 - 1 / (2 * (2 : ℝ))) *
          (sobolevDerivEnergy 2 (fun t : ℝ ↦ t ^ 2) 0 1) ^ (1 / (2 : ℝ)) +
          4 * gridAvgNormSq (fun t : ℝ ↦ t ^ 2) 0 1 4 := by
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_sq_uniformGridNode_le (m := 2) (by decide) zero_lt_one
  refine ⟨C, hC_nn, ?_, hC 4 (fun t : ℝ ↦ t ^ 2) (by fun_prop) (Fin.last 4)⟩
  rw [uniformGridNode_last (by decide)]
  norm_num

/-- Non-vacuity witness for `Sobolev.exists_discreteH1Deriv_le`: on `E = ℝ`, `[0, 1]`, `m = 2`,
`M = 4`, `Θ = 1`, and `u(t) = t ^ 2`, the discrete `H¹`-seminorm is strictly positive and satisfies
the `O(Θ^{1/2} D)` bound. -/
theorem discreteH1Deriv_witness :
    ∃ C ≥ 0,
      let h : ℝ := (1 - 0 : ℝ) / 4
      0 < ∑ j : Fin 4, h * ‖h⁻¹ • ((fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 j.succ) -
          (fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 j.castSucc))‖ ^ 2 ∧
      ∑ j : Fin 4, h * ‖h⁻¹ • ((fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 j.succ) -
          (fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 j.castSucc))‖ ^ 2 ≤
        C * (1 : ℝ) ^ (1 - 1 / (2 : ℝ)) *
          (sobolevDerivEnergy 2 (fun t : ℝ ↦ t ^ 2) 0 1) ^ (2 / (2 : ℝ)) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_discreteH1Deriv_le (m := 2) (by decide) zero_lt_one
  have hu_bd : ∀ j : Fin 5, ‖(fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 j)‖ ^ 2 ≤ 1 := fun j ↦ by
    have hmem := uniformGridNode_mem_Icc zero_le_one 4 j
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
    have h01 : uniformGridNode 0 1 4 j ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
    nlinarith [h01, sq_nonneg (uniformGridNode 0 1 4 j)]
  refine ⟨C, hC_nn, ?_, hC 4 1 (fun t : ℝ ↦ t ^ 2) (by decide) zero_le_one (by fun_prop) hu_bd⟩
  have hterm0 : 0 < ((1 - 0 : ℝ) / 4) * ‖((1 - 0 : ℝ) / 4)⁻¹ •
      ((fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 (0 : Fin 4).succ) -
       (fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 (0 : Fin 4).castSucc))‖ ^ 2 := by
    simp only [uniformGridNode_apply, Fin.val_succ, Fin.val_castSucc, Fin.val_zero]
    norm_num
  exact lt_of_lt_of_le hterm0
    (Finset.single_le_sum
      (f := fun j : Fin 4 ↦ ((1 - 0 : ℝ) / 4) * ‖((1 - 0 : ℝ) / 4)⁻¹ •
        ((fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 j.succ) -
         (fun t : ℝ ↦ t ^ 2) (uniformGridNode 0 1 4 j.castSucc))‖ ^ 2)
      (fun j _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
      (Finset.mem_univ (0 : Fin 4)))

/-- **Constant-mode sharpness counterexample:** on any nontrivial Banach space `E`, no constant
`C : ℝ` can make `Sobolev.exists_norm_sq_uniformGridNode_le` hold without the additive term
`+ 4 * gridAvgNormSq u a b M`. Testing on a nonzero constant mode `u ≡ v₀ ≠ 0` gives
`sobolevDerivEnergy m u a b = 0`, so the leading product vanishes while
`‖u (uniformGridNode a b M j)‖ ^ 2 = ‖v₀‖ ^ 2 > 0`. -/
theorem not_exists_norm_sq_uniformGridNode_le_without_avg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} :
    ¬ ∃ C : ℝ, ∀ (M : ℕ) (u : ℝ → E), ContDiffOn ℝ m u (Set.Icc a b) →
      ∀ j : Fin (M + 1),
        ‖u (uniformGridNode a b M j)‖ ^ 2 ≤
          C * (gridAvgNormSq u a b M) ^ (1 - 1 / (2 * (m : ℝ))) *
            (sobolevDerivEnergy m u a b) ^ (1 / (m : ℝ)) := by
  rintro ⟨C, hC⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hle := hC 0 (fun _ ↦ v₀) contDiffOn_const 0
  have hm_ne : (1 / (m : ℝ)) ≠ 0 := one_div_ne_zero (by positivity)
  rw [sobolevDerivEnergy_const, Real.zero_rpow hm_ne, mul_zero] at hle
  have hpos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  linarith

end Witnesses

end Sobolev

end

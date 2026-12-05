/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.QuantumWalk.ContinuousWalk
public import PaperLib.Combinatorics.QuantumWalk.GaloisIntegrality
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Combinatorics.QuantumWalk.TwinVertices
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Period Lattices, Exact Minimum Periods, and Fractional Revival

Period lattice of a continuous-time quantum walk on a real symmetric matrix, exact minimum
period formulas and Godsil's ratio condition, equivalence of PST and PGST at periodic vertices,
parallelism and trigonometric parameterization of fractional revival, and rational/irrational angle
corollaries.

## Main declarations

- **Period lattice & PST time structure**: `Matrix.IsPeriodicAt.exp_sub_eq_one`,
  `Matrix.isPeriodicAt_iff_forall_exp_sub_eq_one`, `Matrix.minPeriod_pos`,
  `Matrix.quantumWalk_mulVec_single_of_eigenvalueSupport_eq_singleton`,
  `Matrix.isPeriodic_of_card_eigenvalueSupport_eq_one`,
  `Matrix.minPeriod_eq_zero_of_card_eigenvalueSupport_eq_one`,
  `Matrix.isPeriodicAt_minPeriod`, `Matrix.isPeriodicAt_iff_exists_nat_mul_minPeriod`,
  `Matrix.period_mem_zmultiples_minPeriod`, `Matrix.HasPerfectStateTransfer.areStronglyCospectral`,
  `Matrix.AreStronglyCospectral.card_eigenvalueSupport_ge_two`,
  `Matrix.HasPerfectStateTransferAt.areStronglyCospectral`,
  `Matrix.HasPerfectStateTransfer.card_eigenvalueSupport_ge_two`,
  `Matrix.HasPerfectStateTransfer.isPeriodic`, `Matrix.AreCospectral.isPeriodicAt_iff`,
  `Matrix.AreCospectral.minPeriod_eq`, `Matrix.HasPerfectStateTransfer.minPeriod_eq`,
  `Matrix.hasPerfectStateTransferAt_iff_odd_mul_minPeriod_div_two`,
  `Matrix.HasPerfectStateTransfer.minPSTTime_eq_minPeriod_div_two`,
  `Matrix.HasPerfectStateTransfer.minPSTTime_pos`.
- **Godsil's ratio condition & exact minimum periods**:
  `Matrix.isPeriodic_iff_satisfiesRatioCondition`, `Matrix.minPeriod_eq_two_pi_div_of_card_eq_two`,
  `Matrix.minPeriod_eq_two_pi_mul_lcm_div`, `Matrix.four_pi_div_le_minPeriod_of_three_le`,
  `Matrix.minPeriod_eq_two_pi_div_gcd_sqrt_of_quadratic`,
  `Matrix.exists_sqrt_minPeriod_of_isPeriodic_of_rat`.
- **Periodic PGST and PST**:
  `Matrix.IsPeriodic.hasPrettyGoodStateTransfer_iff_hasPerfectStateTransfer`.
- **Fractional revival & angle corollaries**:
  `Matrix.HasProperFractionalRevivalWithAt.areParallel`,
  `Matrix.HasProperFractionalRevivalAt.areParallel`,
  `Matrix.hasFractionalRevivalWithAt_cos_sin_of_areCospectral`,
  `Matrix.areStronglyCospectral_of_hasFractionalRevivalWithAt_cos_sin`,
  `Matrix.quantumWalk_mul_pow_of_fr_cos_sin`,
  `Matrix.HasFractionalRevivalWithAt.isPeriodicAt_of_rat_pi`,
  `Matrix.HasFractionalRevivalWithAt.hasPrettyGoodStateTransfer_of_irrational_div_pi`.
- **Concrete `[Nontrivial]` witnesses**: `Matrix.minPeriod_weightedComplete_two_zero_one`,
  `Matrix.minPSTTime_weightedComplete_two_zero_one`, `Matrix.minPeriod_pathGraph_three_zero`,
  `Matrix.hasPerfectStateTransferAt_pathGraph_three_zero_two`, `Matrix.nonPeriodicFrMatrix3`,
  `Matrix.minPSTTime_pathGraph_three_zero_two`, `Matrix.nonPeriodicFrMatrix3_isHermitian`,
  `Matrix.not_hasProperFractionalRevival_pathGraph_three_zero_one`,
  `Matrix.not_hasProperFractionalRevival_weightedComplete_three_zero_one`,
  `Matrix.nonPeriodicFrMatrix3_not_isPeriodic`, `Matrix.nonPeriodicFrMatrix3_hasProperPGST`.
-/

@[expose] public section

open scoped Matrix Polynomial Topology

namespace Matrix

/-! ### 1. Private Helpers -/

private lemma complex_eq_one_or_neg_one {z : ℂ} (hnorm : ‖z‖ = 1) (him : z.im = 0) :
    z = 1 ∨ z = -1 := by
  have hsq : z.re ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq, hnorm, one_pow] at h; exact h
  exact (sq_eq_one_iff.mp hsq).imp (fun h ↦ Complex.ext h him)
    fun h ↦ Complex.ext (by simpa using h) (by simpa using him)

private lemma norm_exp_I_mul_real (t θ : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (θ : ℂ) = ((t * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_fr_cos_sin (ζ γ : ℝ) :
    ‖Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ)‖ ^ 2 +
      ‖Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)‖ ^ 2 = 1 := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    show Complex.I * (ζ : ℂ) = (ζ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I,
    one_mul, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.cos_sq_add_sin_sq]

private lemma norm_quantumWalk_diag_eq_one_iff_forall_exp_sub_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian) (u : V) (t : ℝ) :
    ‖M.quantumWalk t u u‖ = 1 ↔
      ∀ θ₁ ∈ M.eigenvalueSupport u, ∀ θ₂ ∈ M.eigenvalueSupport u,
        Complex.exp (Complex.I * (t : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ)) = 1 := by
  constructor
  · intro hnorm; let γ : ℂ := M.quantumWalk t u u
    have hmul := (quantumWalk_mulVec_single_eq_smul_iff hM t u u γ).mpr ⟨rfl, hnorm⟩
    have hexp_eq : ∀ θ ∈ M.eigenvalueSupport u,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) = γ := fun θ hθ ↦ by
      have hproj := congrArg (fun x ↦ ((M.realSpectralProj θ).map Complex.ofRealHom *ᵥ x) u) hmul
      rw [Matrix.mulVec_mulVec, M.realSpectralProj_map_mul_quantumWalk hM, Matrix.smul_mulVec,
        Matrix.mulVec_smul] at hproj
      simp only [Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, smul_eq_mul] at hproj
      exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr
        ((M.mem_eigenvalueSupport_iff_realSpectralProj_diag_ne_zero u θ).mp hθ)) hproj
    have hγ_ne : γ ≠ 0 := fun h0 ↦ by
      have hn := hnorm; change ‖γ‖ = 1 at hn; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    intro θ₁ h₁ θ₂ h₂
    rw [show Complex.I * (t : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ) = Complex.I * (t : ℂ) * (θ₁ : ℂ) -
        Complex.I * (t : ℂ) * (θ₂ : ℂ) by push_cast; ring, Complex.exp_sub, hexp_eq θ₁ h₁,
      hexp_eq θ₂ h₂, div_self hγ_ne]
  · intro hexp; obtain ⟨θ₀, hθ₀⟩ := M.eigenvalueSupport_nonempty hM u
    let γ : ℂ := Complex.exp (Complex.I * (t : ℂ) * (θ₀ : ℂ))
    have heq : ∀ θ ∈ M.eigenvalueSupport u,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) = γ := fun θ hθ ↦ by
      have hsub := hexp θ hθ θ₀ hθ₀
      rw [show Complex.I * (t : ℂ) * ((θ - θ₀ : ℝ) : ℂ) = Complex.I * (t : ℂ) * (θ : ℂ) -
          Complex.I * (t : ℂ) * (θ₀ : ℂ) by push_cast; ring,
        Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at hsub; exact hsub
    have hwalk : M.quantumWalk t u u = γ := by
      rw [quantumWalk_apply_eq_sum_eigenvalueSupport hM, Finset.sum_congr rfl fun θ hθ ↦ by
          rw [show Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) * (M.realSpectralProj θ u u : ℂ) =
            γ * (M.realSpectralProj θ u u : ℂ) by rw [heq θ hθ]],
        ← Finset.mul_sum, show ∑ θ ∈ M.eigenvalueSupport u, (M.realSpectralProj θ u u : ℂ) =
          ((∑ θ ∈ M.eigenvalueSupport u, M.realSpectralProj θ u u : ℝ) : ℂ) by push_cast; rfl,
        sum_realSpectralProj_eigenvalueSupport_diag hM u, Complex.ofReal_one, mul_one]
    rw [hwalk]; exact norm_exp_I_mul_real t θ₀

private lemma exp_sub_eq_one_iff_exists_int_mul_two_pi (t θ₁ θ₂ : ℝ) :
    Complex.exp (Complex.I * (t : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ)) = 1 ↔
      ∃ k : ℤ, t * (θ₁ - θ₂) = (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [mul_assoc] using congrArg Complex.im hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, Complex.ext (by simp [mul_assoc]) (by simpa [mul_assoc] using hk)⟩⟩

private lemma isPeriodicAt_of_forall_sub_eq_int_mul_two_pi {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V} (lam₁ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hmul : ∀ θ ∈ M.eigenvalueSupport u, ∃ k : ℤ, τ * (lam₁ - θ) = (k : ℝ) * (2 * Real.pi)) :
    M.IsPeriodicAt u τ := by
  rw [isPeriodicAt_iff_norm_eq_one hM, norm_quantumWalk_diag_eq_one_iff_forall_exp_sub_eq_one hM]
  refine ⟨hτ, fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := hmul θ₁ h₁; obtain ⟨k₂, hk₂⟩ := hmul θ₂ h₂
  exact (exp_sub_eq_one_iff_exists_int_mul_two_pi τ θ₁ θ₂).mpr ⟨k₂ - k₁, by
    rw [show τ * (θ₁ - θ₂) = τ * (lam₁ - θ₂) - τ * (lam₁ - θ₁) by ring, hk₂, hk₁]; push_cast; ring⟩

private lemma periodLowerBound_of_lt {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u : V} {lam₁ lam₂ : ℝ} (h₁ : lam₁ ∈ M.eigenvalueSupport u)
    (h₂ : lam₂ ∈ M.eigenvalueSupport u) (hlt : lam₂ < lam₁) {τ : ℝ} (hτ : M.IsPeriodicAt u τ) :
    2 * Real.pi / (lam₁ - lam₂) ≤ τ := by
  obtain ⟨k, hk⟩ := (exp_sub_eq_one_iff_exists_int_mul_two_pi τ lam₁ lam₂).mp
    ((norm_quantumWalk_diag_eq_one_iff_forall_exp_sub_eq_one hM u τ).mp
      ((isPeriodicAt_iff_norm_eq_one hM u τ).mp hτ).2 lam₁ h₁ lam₂ h₂)
  have hdiff_pos : 0 < lam₁ - lam₂ := sub_pos.mpr hlt
  have hk_pos : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left
    (hk ▸ mul_pos hτ.1 hdiff_pos : 0 < (k : ℝ) * (2 * Real.pi)) (by positivity))
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
  rw [div_le_iff₀ hdiff_pos]; nlinarith [Real.pi_pos, hk]

private lemma periodSubgroup_carrier {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (u : V) :
    ∃ P : AddSubgroup ℝ, ∀ t : ℝ, t ∈ P ↔ ‖M.quantumWalk t u u‖ = 1 := by
  refine ⟨
    { carrier := {t : ℝ | ‖M.quantumWalk t u u‖ = 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, norm_quantumWalk_diag_eq_one_iff_forall_exp_sub_eq_one hM] at ha hb ⊢
        intro θ₁ h₁ θ₂ h₂
        rw [show Complex.I * ((a + b : ℝ) : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ) = Complex.I * (a : ℂ) *
            ((θ₁ - θ₂ : ℝ) : ℂ) + Complex.I * (b : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, ha θ₁ h₁ θ₂ h₂, hb θ₁ h₁ θ₂ h₂, mul_one]
      neg_mem' := fun {a} ha ↦ by
        rw [Set.mem_ofPred_eq] at ha ⊢
        simpa [Matrix.conjTranspose_apply, Complex.star_def, ha] using
          (congrArg (fun N : Matrix V V ℂ ↦ ‖N u u‖) (M.quantumWalk_conjTranspose hM a)).symm },
    fun _ ↦ Iff.rfl⟩

private lemma realSpectralProj_mulVec_eq_smul_of_complex_mul {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {u v : V} {θ : ℝ} {a b : ℂ} (hb : b ≠ 0)
    (hcoord : ∀ x : V, a * ((M.realSpectralProj θ *ᵥ Pi.single u 1) x : ℂ) =
      b * ((M.realSpectralProj θ *ᵥ Pi.single v 1) x : ℂ)) :
    (M.realSpectralProj θ *ᵥ Pi.single u 1 = 0 ∧ M.realSpectralProj θ *ᵥ Pi.single v 1 = 0) ∨
      (M.realSpectralProj θ *ᵥ Pi.single u 1 ≠ 0 ∧ (a / b).im = 0 ∧
        M.realSpectralProj θ *ᵥ Pi.single v 1 =
          (a / b).re • (M.realSpectralProj θ *ᵥ Pi.single u 1)) := by
  by_cases hu0 : M.realSpectralProj θ *ᵥ Pi.single u 1 = 0
  · left; refine ⟨hu0, funext fun w ↦ ?_⟩
    have hw := hcoord w
    rw [show (M.realSpectralProj θ *ᵥ Pi.single u 1) w = 0 from congrFun hu0 w, Complex.ofReal_zero,
      mul_zero] at hw
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hw.symm).resolve_left hb)
  · right
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, (M.realSpectralProj θ *ᵥ Pi.single u 1) w₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu0 (funext hall)
    have hmul (w : V) : (a / b) * ((M.realSpectralProj θ *ᵥ Pi.single u 1) w : ℂ) =
        ((M.realSpectralProj θ *ᵥ Pi.single v 1) w : ℂ) := by
      rw [div_mul_eq_mul_div, hcoord w, mul_div_cancel_left₀ _ hb]
    have him : (a / b).im = 0 := by
      have h0 := congrArg Complex.im (hmul w₀)
      simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hw₀
    refine ⟨hu0, him, funext fun w ↦ (Complex.ofReal_inj.mp (by
      have hw := hmul w
      rw [show a / b = ((a / b).re : ℂ) from Complex.ext rfl him, ← Complex.ofReal_mul] at hw
      exact hw)).symm⟩

private lemma realSpectralProj_mulVec_fr_apply {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V} {α β : ℂ} {τ : ℝ}
    (hvec : M.quantumWalk τ *ᵥ Pi.single u 1 = α • Pi.single u 1 + β • Pi.single v 1)
    (θ : ℝ) (x : V) :
    (Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) - α) *
        ((M.realSpectralProj θ *ᵥ Pi.single u 1) x : ℂ) =
      β * ((M.realSpectralProj θ *ᵥ Pi.single v 1) x : ℂ) := by
  have hproj := congrArg (fun y ↦ ((M.realSpectralProj θ).map Complex.ofRealHom *ᵥ y) x) hvec
  rw [Matrix.mulVec_mulVec, M.realSpectralProj_map_mul_quantumWalk hM, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hproj
  have hcol (z : V) : ((M.realSpectralProj θ).map Complex.ofRealHom *ᵥ Pi.single z 1) x =
      ((M.realSpectralProj θ *ᵥ Pi.single z 1) x : ℂ) := by simp
  rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hcol u, hcol v, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at hproj; linear_combination hproj

/-! ### 2. Period Lattice and PST Time Structure -/

section PeriodLattice
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Periodicity at `u` with period `τ` yields `exp (i τ (θ₁ - θ₂)) = 1` on `M.eigenvalueSupport u`.
-/
theorem IsPeriodicAt.exp_sub_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V} {τ : ℝ}
    (h : M.IsPeriodicAt u τ) {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ M.eigenvalueSupport u)
    (h₂ : θ₂ ∈ M.eigenvalueSupport u) :
    Complex.exp (Complex.I * (τ : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ)) = 1 :=
  (norm_quantumWalk_diag_eq_one_iff_forall_exp_sub_eq_one hM u τ).mp
    ((isPeriodicAt_iff_norm_eq_one hM u τ).mp h).2 θ₁ h₁ θ₂ h₂

/-- Spectral phase characterization of periodicity at `u` for real Hermitian `M`. -/
theorem isPeriodicAt_iff_forall_exp_sub_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian) (u : V)
    (τ : ℝ) :
    M.IsPeriodicAt u τ ↔
      0 < τ ∧ ∀ θ₁ ∈ M.eigenvalueSupport u, ∀ θ₂ ∈ M.eigenvalueSupport u,
        Complex.exp (Complex.I * (τ : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ)) = 1 := by
  rw [isPeriodicAt_iff_norm_eq_one hM, norm_quantumWalk_diag_eq_one_iff_forall_exp_sub_eq_one hM]

/-- When `M.eigenvalueSupport u = {θ}`, `U_M(t) e_u = exp (i t θ) e_u` for every `t : ℝ`. -/
theorem quantumWalk_mulVec_single_of_eigenvalueSupport_eq_singleton {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u : V} {θ : ℝ} (hsupp : M.eigenvalueSupport u = {θ}) (t : ℝ) :
    M.quantumWalk t *ᵥ Pi.single u 1 =
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) • Pi.single u 1 := by
  rw [quantumWalk_mulVec_single_eq_smul_iff hM]
  refine ⟨?_, norm_exp_I_mul_real t θ⟩
  have h1 : M.realSpectralProj θ u u = 1 := by
    simpa [hsupp] using sum_realSpectralProj_eigenvalueSupport_diag hM u
  rw [quantumWalk_apply_eq_sum_eigenvalueSupport hM, hsupp, Finset.sum_singleton, h1,
    Complex.ofReal_one, mul_one]

/-- If `|σ_u(M)| = 1`, then vertex `u` is periodic. -/
theorem isPeriodic_of_card_eigenvalueSupport_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u : V} (hcard : (M.eigenvalueSupport u).card = 1) : M.IsPeriodic u := by
  obtain ⟨θ, hsupp⟩ := Finset.card_eq_one.mp hcard
  exact ⟨1, one_pos, Complex.exp (Complex.I * (1 : ℂ) * (θ : ℂ)), norm_exp_I_mul_real 1 θ,
    quantumWalk_mulVec_single_of_eigenvalueSupport_eq_singleton hM hsupp 1⟩

/-- If `|σ_u(M)| = 1`, then `M.minPeriod u = 0`. -/
theorem minPeriod_eq_zero_of_card_eigenvalueSupport_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u : V} (hcard : (M.eigenvalueSupport u).card = 1) : M.minPeriod u = 0 := by
  obtain ⟨θ, hsupp⟩ := Finset.card_eq_one.mp hcard
  have hset : {τ : ℝ | M.IsPeriodicAt u τ} = Set.Ioi 0 := Set.ext fun τ ↦ by
    simp only [Set.mem_ofPred_eq, isPeriodicAt_def, Set.mem_Ioi]
    exact ⟨fun h ↦ h.1, fun hτ ↦ ⟨hτ, Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)),
      norm_exp_I_mul_real τ θ,
      quantumWalk_mulVec_single_of_eigenvalueSupport_eq_singleton hM hsupp τ⟩⟩
  rw [minPeriod_def, hset, csInf_Ioi]

/-- When `|σ_u(M)| ≥ 2` and `u` is periodic, `0 < M.minPeriod u`. -/
theorem minPeriod_pos {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V}
    (hcard : 2 ≤ (M.eigenvalueSupport u).card) (hper : M.IsPeriodic u) : 0 < M.minPeriod u := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.succ_le_iff.mp hcard)
  rw [minPeriod_def]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact (div_pos (mul_pos two_pos Real.pi_pos) (sub_pos.mpr hlt)).trans_le
      (le_csInf hper fun τ hτ ↦ periodLowerBound_of_lt hM hb ha hlt hτ)
  · exact (div_pos (mul_pos two_pos Real.pi_pos) (sub_pos.mpr hlt)).trans_le
      (le_csInf hper fun τ hτ ↦ periodLowerBound_of_lt hM ha hb hlt hτ)

/-- When `|σ_u(M)| ≥ 2` and `u` is periodic, `M.minPeriod u` is itself a period of `u`. -/
theorem isPeriodicAt_minPeriod {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V}
    (hcard : 2 ≤ (M.eigenvalueSupport u).card) (hper : M.IsPeriodic u) :
    M.IsPeriodicAt u (M.minPeriod u) := by
  have hρ_pos := minPeriod_pos hM hcard hper; obtain ⟨P, hP⟩ := periodSubgroup_carrier hM u
  by_contra hnot
  have hbd : BddBelow {τ : ℝ | M.IsPeriodicAt u τ} := ⟨0, fun _ hx ↦ hx.1.le⟩
  obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := (csInf_lt_iff hbd hper).mp (by
    rw [← minPeriod_def]; linarith : sInf {τ : ℝ | M.IsPeriodicAt u τ} < 2 * M.minPeriod u)
  have ht₁_gt := lt_of_le_of_ne (minPeriod_le_of_isPeriodicAt ht₁_mem) (fun h ↦ hnot (h ▸ ht₁_mem))
  obtain ⟨t₂, ht₂_mem, ht₂_lt⟩ := (csInf_lt_iff hbd hper).mp (by rw [← minPeriod_def]; exact ht₁_gt)
  have hdiff : M.IsPeriodicAt u (t₁ - t₂) := (isPeriodicAt_iff_norm_eq_one hM _ _).mpr
    ⟨sub_pos.mpr ht₂_lt, (hP _).mp (P.sub_mem
      ((hP _).mpr ((isPeriodicAt_iff_norm_eq_one hM u t₁).mp ht₁_mem).2)
      ((hP _).mpr ((isPeriodicAt_iff_norm_eq_one hM u t₂).mp ht₂_mem).2))⟩
  linarith [minPeriod_le_of_isPeriodicAt hdiff, minPeriod_le_of_isPeriodicAt ht₂_mem]

/-- When `|σ_u(M)| ≥ 2` and `u` is periodic, `‖U_M(t)_{u, u}‖ = 1` iff
`t ∈ AddSubgroup.zmultiples (M.minPeriod u)`. -/
theorem period_mem_zmultiples_minPeriod {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V}
    (hcard : 2 ≤ (M.eigenvalueSupport u).card) (hper : M.IsPeriodic u) (t : ℝ) :
    ‖M.quantumWalk t u u‖ = 1 ↔ t ∈ AddSubgroup.zmultiples (M.minPeriod u) := by
  obtain ⟨P, hP⟩ := periodSubgroup_carrier hM u; have hρ_pos := minPeriod_pos hM hcard hper
  have hρ_mem : M.minPeriod u ∈ P :=
    (hP _).mpr ((isPeriodicAt_iff_norm_eq_one hM u _).mp (isPeriodicAt_minPeriod hM hcard hper)).2
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · let k : ℤ := ⌊t / M.minPeriod u⌋; let r : ℝ := t - (k : ℝ) * M.minPeriod u
    have hmul_le := mul_le_mul_of_nonneg_right (Int.floor_le (t / M.minPeriod u)) hρ_pos.le
    have hmul_lt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / M.minPeriod u)) hρ_pos
    rw [div_mul_cancel₀ _ hρ_pos.ne'] at hmul_le hmul_lt
    have hr_mem : r ∈ P := by
      rw [show r = t - k • M.minPeriod u by simp [r, zsmul_eq_mul]]
      exact P.sub_mem ((hP t).mpr ht) (P.zsmul_mem hρ_mem k)
    have hr_zero : r = 0 := by
      by_contra hr_ne
      exact (not_le_of_gt (by dsimp [r]; linarith : r < M.minPeriod u))
        (minPeriod_le_of_isPeriodicAt ((isPeriodicAt_iff_norm_eq_one hM u r).mpr
          ⟨lt_of_le_of_ne (by dsimp [r]; linarith) (Ne.symm hr_ne), (hP r).mp hr_mem⟩))
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by
      have : t = (k : ℝ) * M.minPeriod u := by dsimp [r] at hr_zero; linarith
      simpa [zsmul_eq_mul] using this.symm⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht; exact (hP _).mp (P.zsmul_mem hρ_mem k)

/-- When `|σ_u(M)| ≥ 2` and `u` is periodic, `τ` is a period of `u` iff `τ = k * M.minPeriod u`
for some `0 < k : ℕ`. -/
theorem isPeriodicAt_iff_exists_nat_mul_minPeriod {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V}
    (hcard : 2 ≤ (M.eigenvalueSupport u).card) (hper : M.IsPeriodic u) (τ : ℝ) :
    M.IsPeriodicAt u τ ↔ ∃ k : ℕ, 0 < k ∧ τ = (k : ℝ) * M.minPeriod u := by
  have hρ_pos := minPeriod_pos hM hcard hper
  rw [isPeriodicAt_iff_norm_eq_one hM, period_mem_zmultiples_minPeriod hM hcard hper,
    AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨hτ, k, hk⟩ ↦ ?_, fun ⟨k, hk, hτ⟩ ↦ ?_⟩
  · have hmul : (k : ℝ) * M.minPeriod u = τ := by simpa [zsmul_eq_mul] using hk
    have hk_pos : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left (hmul ▸ hτ) hρ_pos.le)
    exact ⟨k.toNat, Int.lt_toNat.mpr hk_pos, by
      rw [← hmul]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm⟩
  · subst hτ; exact ⟨mul_pos (Nat.cast_pos.mpr hk) hρ_pos, (k : ℤ), by simp [zsmul_eq_mul]⟩

/-- Distinct strongly cospectral vertices `u ≠ v` of a real Hermitian matrix have `|σ_u(M)| ≥ 2`.
-/
theorem AreStronglyCospectral.card_eigenvalueSupport_ge_two {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V} (hsc : M.AreStronglyCospectral u v) (hne : u ≠ v) :
    2 ≤ (M.eigenvalueSupport u).card := by
  have hdisj := M.disjoint_posEigenvalueSupport_negEigenvalueSupport u v
  have hunion := posEigenvalueSupport_union_negEigenvalueSupport hsc
  have hsum_u := M.sum_realSpectralProj_eigenvalueSupport_mulVec_single hM u
  have hsum_v := M.sum_realSpectralProj_eigenvalueSupport_mulVec_single hM v
  rw [← hsc.eigenvalueSupport_eq] at hsum_v
  have hpos_ne : (M.posEigenvalueSupport u v).Nonempty := by
    by_contra hpe; rw [Finset.not_nonempty_iff_eq_empty] at hpe
    rw [hpe, Finset.empty_union] at hunion
    have heq : (Pi.single u 1 : V → ℝ) = -(Pi.single v 1) := by
      rw [← hsum_u, ← hsum_v, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun θ hθ ↦ ((M.mem_negEigenvalueSupport_iff u v θ).mp
        (hunion ▸ hθ)).2
    have hu0 := congrFun heq u; simp [hne] at hu0
  have hneg_ne : (M.negEigenvalueSupport u v).Nonempty := by
    by_contra hne_e; rw [Finset.not_nonempty_iff_eq_empty] at hne_e
    rw [hne_e, Finset.union_empty] at hunion
    have heq : (Pi.single u 1 : V → ℝ) = Pi.single v 1 := by
      rw [← hsum_u, ← hsum_v]
      exact Finset.sum_congr rfl fun θ hθ ↦ ((M.mem_posEigenvalueSupport_iff u v θ).mp
        (hunion ▸ hθ)).2
    have hu0 := congrFun heq u; simp [hne] at hu0
  rw [← hunion, Finset.card_union_of_disjoint hdisj]
  exact Nat.add_le_add (Finset.card_pos.mpr hpos_ne) (Finset.card_pos.mpr hneg_ne)

/-- PST between `u` and `v` at `τ` forces strong cospectrality for real Hermitian `M`. -/
theorem HasPerfectStateTransferAt.areStronglyCospectral {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V} {τ : ℝ} (h : M.HasPerfectStateTransferAt u v τ) : M.AreStronglyCospectral u v := by
  obtain ⟨_, _, γ, hγ, hmul⟩ := h
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ
  intro θ
  have hcoord (w : V) : Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) *
      ((M.realSpectralProj θ *ᵥ Pi.single u 1) w : ℂ) =
      γ * ((M.realSpectralProj θ *ᵥ Pi.single v 1) w : ℂ) := by
    have hproj := congrArg (fun x ↦ ((M.realSpectralProj θ).map Complex.ofRealHom *ᵥ x) w) hmul
    rw [Matrix.mulVec_mulVec, M.realSpectralProj_map_mul_quantumWalk hM, Matrix.smul_mulVec,
      Matrix.mulVec_smul] at hproj; simpa [Matrix.mulVec_single_one] using hproj
  rcases realSpectralProj_mulVec_eq_smul_of_complex_mul hγ_ne hcoord with ⟨hu0, hv0⟩ | ⟨_, him, hvu⟩
  · left; rw [hu0, hv0]
  · have hnorm : ‖Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) / γ‖ = 1 := by
      rw [norm_div, norm_exp_I_mul_real, hγ, div_one]
    rcases complex_eq_one_or_neg_one hnorm him with h1 | hneg
    · left; rw [hvu, h1, Complex.one_re, one_smul]
    · right; rw [hvu, hneg, Complex.neg_re, Complex.one_re, neg_one_smul, neg_neg]

/-- PST between `u` and `v` forces strong cospectrality for real Hermitian `M`. -/
theorem HasPerfectStateTransfer.areStronglyCospectral {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V} (hpst : M.HasPerfectStateTransfer u v) : M.AreStronglyCospectral u v :=
  let ⟨_, hτ⟩ := hpst; hτ.areStronglyCospectral hM

/-- PST between `u` and `v` forces `2 ≤ (M.eigenvalueSupport u).card`. -/
theorem HasPerfectStateTransfer.card_eigenvalueSupport_ge_two {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u v : V} (hpst : M.HasPerfectStateTransfer u v) :
    2 ≤ (M.eigenvalueSupport u).card :=
  let ⟨_, hτ⟩ := hpst; (hτ.areStronglyCospectral hM).card_eigenvalueSupport_ge_two hM hτ.1

/-- PST between `u` and `v` implies that `u` is periodic. -/
theorem HasPerfectStateTransfer.isPeriodic {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V}
    (hpst : M.HasPerfectStateTransfer u v) : M.IsPeriodic u :=
  let ⟨τ, hτ⟩ := hpst; ⟨2 * τ, hτ.isPeriodicAt_two_mul hM⟩

/-- Cospectral vertices have identical periodic times. -/
theorem AreCospectral.isPeriodicAt_iff {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V}
    (hcos : M.AreCospectral u v) (τ : ℝ) : M.IsPeriodicAt u τ ↔ M.IsPeriodicAt v τ := by
  rw [isPeriodicAt_iff_forall_exp_sub_eq_one hM, isPeriodicAt_iff_forall_exp_sub_eq_one hM,
    hcos.eigenvalueSupport_eq]

/-- Cospectral vertices have identical minimum periods. -/
theorem AreCospectral.minPeriod_eq {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V}
    (hcos : M.AreCospectral u v) : M.minPeriod u = M.minPeriod v := by
  simp only [minPeriod_def]; exact congrArg sInf (Set.ext (hcos.isPeriodicAt_iff hM))

/-- PST between `u` and `v` forces `M.minPeriod u = M.minPeriod v`. -/
theorem HasPerfectStateTransfer.minPeriod_eq {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V}
    (hpst : M.HasPerfectStateTransfer u v) : M.minPeriod u = M.minPeriod v :=
  (hpst.areStronglyCospectral hM).areCospectral.minPeriod_eq hM

/-- When PST occurs between `u` and `v`, the PST times are precisely `(2 * k + 1) * ρ_M(u) / 2`
for `k : ℕ`. -/
theorem hasPerfectStateTransferAt_iff_odd_mul_minPeriod_div_two {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u v : V} (hpst : M.HasPerfectStateTransfer u v) (τ : ℝ) :
    M.HasPerfectStateTransferAt u v τ ↔
      ∃ k : ℕ, τ = (2 * (k : ℝ) + 1) * M.minPeriod u / 2 := by
  have hcard := hpst.card_eigenvalueSupport_ge_two hM; have hper := hpst.isPeriodic hM
  have hρ_pos := minPeriod_pos hM hcard hper; obtain ⟨τ₀, hτ₀⟩ := hpst
  have forward : ∀ {t : ℝ}, M.HasPerfectStateTransferAt u v t →
      ∃ k : ℕ, t = (2 * (k : ℝ) + 1) * M.minPeriod u / 2 := fun {t} ht ↦ by
    obtain ⟨m, hm_pos, hm_eq⟩ := (isPeriodicAt_iff_exists_nat_mul_minPeriod hM hcard hper _).mp
      (ht.isPeriodicAt_two_mul hM)
    have hm_odd : m % 2 = 1 := by
      by_contra hmod
      have hm_cast : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (m / 2) = m).symm
      have ht_eq : t = ((m / 2 : ℕ) : ℝ) * M.minPeriod u := by rw [hm_cast] at hm_eq; linarith
      have hdiag := ((isPeriodicAt_iff_norm_eq_one hM u t).mp
        ((isPeriodicAt_iff_exists_nat_mul_minPeriod hM hcard hper t).mpr
          ⟨m / 2, by omega, ht_eq⟩)).2
      have hoff := ((hasPerfectStateTransferAt_iff_norm_eq_one hM u v t).mp ht).2.2
      have hpair : ‖M.quantumWalk t u u‖ ^ 2 + ‖M.quantumWalk t u v‖ ^ 2 ≤ 1 := by
        rw [← sum_norm_sq_quantumWalk_eq_one hM t u]
        simpa [Finset.sum_pair ht.1] using Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({u, v} : Finset V)) (fun w _ _ ↦ sq_nonneg (‖M.quantumWalk t u w‖))
      rw [hdiag, hoff] at hpair; norm_num at hpair
    exact ⟨m / 2, by
      rw [show (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + 1 from by
        exact_mod_cast (by omega : 2 * (m / 2) + 1 = m).symm] at hm_eq; linarith⟩
  refine ⟨forward, fun ⟨k, hτ⟩ ↦ ?_⟩
  subst hτ; obtain ⟨k₀, hk₀⟩ := forward hτ₀; let n : ℤ := (k : ℤ) - (k₀ : ℤ)
  have hτ_eq : (2 * (k : ℝ) + 1) * M.minPeriod u / 2 = τ₀ + (n : ℝ) * M.minPeriod u := by
    rw [hk₀]; dsimp [n]; push_cast; ring
  have hn_norm : ‖M.quantumWalk ((n : ℝ) * M.minPeriod u) u u‖ = 1 :=
    (period_mem_zmultiples_minPeriod hM hcard hper _).mpr
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp [zsmul_eq_mul]⟩)
  let μ : ℂ := M.quantumWalk ((n : ℝ) * M.minPeriod u) u u
  have hμ_vec := (quantumWalk_mulVec_single_eq_smul_iff hM _ u u μ).mpr ⟨rfl, hn_norm⟩
  obtain ⟨hne, _, γ, hγ, hγ_vec⟩ := hτ₀
  refine ⟨hne, div_pos (mul_pos (by positivity) hρ_pos) two_pos, γ * μ,
    by rw [norm_mul, hγ, one_mul]; exact hn_norm, ?_⟩
  rw [hτ_eq, M.quantumWalk_add, ← Matrix.mulVec_mulVec, hμ_vec, Matrix.mulVec_smul, hγ_vec,
    smul_smul, mul_comm γ μ]

/-- When PST occurs between `u` and `v`, `M.minPSTTime u v = M.minPeriod u / 2`. -/
theorem HasPerfectStateTransfer.minPSTTime_eq_minPeriod_div_two {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u v : V} (hpst : M.HasPerfectStateTransfer u v) :
    M.minPSTTime u v = M.minPeriod u / 2 := by
  refine le_antisymm (minPSTTime_le_of_hasPerfectStateTransferAt
    ((hasPerfectStateTransferAt_iff_odd_mul_minPeriod_div_two hM hpst _).mpr ⟨0, by simp⟩)) ?_
  rw [minPSTTime_def]; refine le_csInf hpst fun τ hτ ↦ ?_
  obtain ⟨k, rfl⟩ := (hasPerfectStateTransferAt_iff_odd_mul_minPeriod_div_two hM hpst τ).mp hτ
  have h1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith [minPeriod_nonneg M u]

/-- When PST occurs between `u` and `v`, `0 < M.minPSTTime u v`. -/
theorem HasPerfectStateTransfer.minPSTTime_pos {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V}
    (hpst : M.HasPerfectStateTransfer u v) : 0 < M.minPSTTime u v :=
  (hpst.minPSTTime_eq_minPeriod_div_two hM).symm ▸
    div_pos (minPeriod_pos hM (hpst.card_eigenvalueSupport_ge_two hM) (hpst.isPeriodic hM))
      two_pos
end PeriodLattice

/-! ### 3. Godsil's Ratio Condition and Exact Minimum Period Formulas -/

section RatioAndMinPeriod
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Godsil's ratio condition**: `u` is periodic iff `M.eigenvalueSupport u` satisfies the ratio
condition. -/
theorem isPeriodic_iff_satisfiesRatioCondition {M : Matrix V V ℝ} (hM : M.IsHermitian) (u : V) :
    M.IsPeriodic u ↔ SatisfiesRatioCondition (M.eigenvalueSupport u) := by
  constructor
  · rintro ⟨τ, hτ⟩ θ₁ h₁ θ₂ h₂ θ₃ h₃ θ₄ h₄ hne
    obtain ⟨m, hm⟩ := (exp_sub_eq_one_iff_exists_int_mul_two_pi τ θ₁ θ₂).mp
      (hτ.exp_sub_eq_one hM h₁ h₂)
    obtain ⟨n, hn⟩ := (exp_sub_eq_one_iff_exists_int_mul_two_pi τ θ₃ θ₄).mp
      (hτ.exp_sub_eq_one hM h₃ h₄)
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ.1
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hn_ne : (n : ℝ) ≠ 0 := fun hn0 ↦ sub_ne_zero.mpr hne
      ((mul_eq_zero.mp (by rw [hn, hn0, zero_mul] : τ * (θ₃ - θ₄) = 0)).resolve_left hτ_ne)
    exact ⟨(m : ℚ) / (n : ℚ), by
      push_cast; rw [← mul_div_mul_right _ _ hpi_ne, ← hm, ← hn, mul_div_mul_left _ _ hτ_ne]⟩
  · intro hrat
    by_cases hcard : (M.eigenvalueSupport u).card < 2
    · have hpos := Finset.Nonempty.card_pos (M.eigenvalueSupport_nonempty hM u)
      exact isPeriodic_of_card_eigenvalueSupport_eq_one hM (by omega)
    · have hex : ∃ lam₁ ∈ M.eigenvalueSupport u, ∃ lam₂ ∈ M.eigenvalueSupport u, lam₂ < lam₁ := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
          (by omega : 1 < (M.eigenvalueSupport u).card)
        exact (lt_or_gt_of_ne hab).elim (fun h ↦ ⟨b, hb, a, ha, h⟩) (fun h ↦ ⟨a, ha, b, hb, h⟩)
      obtain ⟨lam₁, h₁, lam₂, h₂, hlt⟩ := hex
      have hr_ex : ∀ θ ∈ M.eigenvalueSupport u, ∃ r : ℚ, (r : ℝ) = (lam₁ - θ) / (lam₁ - lam₂) :=
        fun θ hθ ↦ hrat lam₁ h₁ θ hθ lam₁ h₁ lam₂ h₂ hlt.ne'
      classical
      let r : ℝ → ℚ := fun θ ↦ if hθ : θ ∈ M.eigenvalueSupport u then (hr_ex θ hθ).choose else 0
      have hr_spec : ∀ θ ∈ M.eigenvalueSupport u, (r θ : ℝ) = (lam₁ - θ) / (lam₁ - lam₂) :=
        fun θ hθ ↦ by dsimp [r]; split_ifs; exact (hr_ex θ hθ).choose_spec
      let D : ℕ := (M.eigenvalueSupport u).prod fun θ ↦ (r θ).den
      have hD_pos : 0 < D := Finset.prod_pos fun θ _ ↦ (r θ).pos
      let τ : ℝ := 2 * Real.pi * (D : ℝ) / (lam₁ - lam₂)
      refine ⟨τ, isPeriodicAt_of_forall_sub_eq_int_mul_two_pi hM lam₁ (div_pos
        (mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hD_pos)) (sub_pos.mpr hlt))
        fun θ hθ ↦ ?_⟩
      have hDq : (D : ℝ) = ((D / (r θ).den : ℕ) : ℝ) * ((r θ).den : ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hθ)).symm
      have hcast : ((r θ : ℚ) : ℝ) = ((r θ).num : ℝ) / ((r θ).den : ℝ) := by
        rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
      refine ⟨((D / (r θ).den : ℕ) : ℤ) * (r θ).num, ?_⟩
      rw [show τ * (lam₁ - θ) = (2 * Real.pi * (D : ℝ)) * ((lam₁ - θ) / (lam₁ - lam₂)) by
          dsimp [τ]; ring, ← hr_spec θ hθ, hcast, hDq]
      field_simp [Nat.cast_ne_zero.mpr (r θ).den_nz]; rw [Int.cast_mul, Int.cast_natCast]

/-- When `|σ_u(M)| = 2` with eigenvalues `lam₂ < lam₁`, `u` is periodic with exact minimum period
`2 * π / (lam₁ - lam₂)`. -/
theorem minPeriod_eq_two_pi_div_of_card_eq_two {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V}
    (hcard : (M.eigenvalueSupport u).card = 2) {lam₁ lam₂ : ℝ}
    (h₁ : lam₁ ∈ M.eigenvalueSupport u) (h₂ : lam₂ ∈ M.eigenvalueSupport u) (hlt : lam₂ < lam₁) :
    M.IsPeriodic u ∧ M.minPeriod u = 2 * Real.pi / (lam₁ - lam₂) := by
  have hpair_sub : {lam₁, lam₂} ⊆ M.eigenvalueSupport u := fun θ hθ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl <;> assumption
  have hsupp : M.eigenvalueSupport u = {lam₁, lam₂} :=
    (Finset.eq_of_subset_of_card_le hpair_sub (by rw [hcard, Finset.card_pair hlt.ne'])).symm
  let τ : ℝ := 2 * Real.pi / (lam₁ - lam₂); have hdiff_pos : 0 < lam₁ - lam₂ := sub_pos.mpr hlt
  have hper_at : M.IsPeriodicAt u τ :=
    isPeriodicAt_of_forall_sub_eq_int_mul_two_pi hM lam₁
      (div_pos (mul_pos two_pos Real.pi_pos) hdiff_pos) fun θ hθ ↦ by
      rw [hsupp] at hθ
      rcases Finset.mem_insert.mp hθ with hθ1 | hθ'
      · rw [hθ1]; exact ⟨0, by simp⟩
      · rw [Finset.mem_singleton.mp hθ']
        exact ⟨1, by dsimp [τ]; push_cast; field_simp [hdiff_pos.ne']⟩
  have hper : M.IsPeriodic u := ⟨τ, hper_at⟩
  exact ⟨hper, le_antisymm (minPeriod_le_of_isPeriodicAt hper_at)
    (periodLowerBound_of_lt hM h₁ h₂ hlt (isPeriodicAt_minPeriod hM (by omega) hper))⟩

/-- Exact minimum period formula via reduced rational ratios and `Finset.lcm` when `u` is
periodic and `lam₂ < lam₁` lie in `M.eigenvalueSupport u`. -/
theorem minPeriod_eq_two_pi_mul_lcm_div {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V}
    (hper : M.IsPeriodic u) {lam₁ lam₂ : ℝ} (h₁ : lam₁ ∈ M.eigenvalueSupport u)
    (h₂ : lam₂ ∈ M.eigenvalueSupport u) (hlt : lam₂ < lam₁) {p q : ℝ → ℤ}
    (hq_pos : ∀ θ ∈ ((M.eigenvalueSupport u).erase lam₁).erase lam₂, 0 < q θ)
    (hcop : ∀ θ ∈ ((M.eigenvalueSupport u).erase lam₁).erase lam₂, Int.gcd (p θ) (q θ) = 1)
    (hrat : ∀ θ ∈ ((M.eigenvalueSupport u).erase lam₁).erase lam₂,
      (lam₁ - θ) / (lam₁ - lam₂) = (p θ : ℝ) / (q θ : ℝ)) :
    M.minPeriod u =
      2 * Real.pi * (((((M.eigenvalueSupport u).erase lam₁).erase lam₂).lcm q : ℤ) : ℝ) /
        (lam₁ - lam₂) := by
  let S_rem : Finset ℝ := ((M.eigenvalueSupport u).erase lam₁).erase lam₂
  let Q : ℤ := S_rem.lcm q
  have hQ_pos : 0 < Q := lt_of_le_of_ne ((Int.nonneg_iff_normalize_eq_self Q).mp
    Finset.normalize_lcm) ((Finset.lcm_ne_zero_iff).mpr fun θ hθ ↦ ne_of_gt (hq_pos θ hθ)).symm
  have hdiff_pos : 0 < lam₁ - lam₂ := sub_pos.mpr hlt
  let τ : ℝ := 2 * Real.pi * (Q : ℝ) / (lam₁ - lam₂)
  have hper_at : M.IsPeriodicAt u τ :=
    isPeriodicAt_of_forall_sub_eq_int_mul_two_pi hM lam₁ (div_pos
      (mul_pos (mul_pos two_pos Real.pi_pos) (Int.cast_pos.mpr hQ_pos)) hdiff_pos) fun θ hθ ↦ by
      by_cases hθ1 : θ = lam₁
      · rw [hθ1]; exact ⟨0, by simp⟩
      · by_cases hθ2 : θ = lam₂
        · rw [hθ2]; exact ⟨Q, by dsimp [τ]; field_simp [hdiff_pos.ne']⟩
        · have hmem : θ ∈ S_rem := Finset.mem_erase.mpr ⟨hθ2, Finset.mem_erase.mpr ⟨hθ1, hθ⟩⟩
          have hQ_cast : (Q : ℝ) = ((Q / q θ : ℤ) : ℝ) * (q θ : ℝ) :=
            by exact_mod_cast (Int.ediv_mul_cancel (Finset.dvd_lcm hmem)).symm
          have hq_ne : (q θ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (hq_pos θ hmem))
          refine ⟨(Q / q θ) * p θ, ?_⟩
          rw [show τ * (lam₁ - θ) = (2 * Real.pi * (Q : ℝ)) * ((lam₁ - θ) / (lam₁ - lam₂)) by
              dsimp [τ]; ring, hrat θ hmem, hQ_cast]; field_simp [hq_ne]; push_cast; ring
  have hcard2 : 2 ≤ (M.eigenvalueSupport u).card := by
    have hsub : {lam₁, lam₂} ⊆ M.eigenvalueSupport u := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    simpa [Finset.card_pair hlt.ne'] using Finset.card_le_card hsub
  have hmin_at := isPeriodicAt_minPeriod hM hcard2 hper
  obtain ⟨k, hk⟩ := (exp_sub_eq_one_iff_exists_int_mul_two_pi (M.minPeriod u) lam₁ lam₂).mp
    (hmin_at.exp_sub_eq_one hM h₁ h₂)
  have hk_pos : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left
    (hk ▸ mul_pos hmin_at.1 hdiff_pos : 0 < (k : ℝ) * (2 * Real.pi)) (by positivity))
  have hQ_dvd : Q ∣ k := Finset.lcm_dvd fun θ hθ ↦ by
    obtain ⟨m, hm⟩ := (exp_sub_eq_one_iff_exists_int_mul_two_pi (M.minPeriod u) lam₁ θ).mp
      (hmin_at.exp_sub_eq_one hM h₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hθ)))
    have hkm : (k : ℝ) * ((lam₁ - θ) / (lam₁ - lam₂)) = (m : ℝ) := by
      apply mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      calc (k : ℝ) * ((lam₁ - θ) / (lam₁ - lam₂)) * (2 * Real.pi)
          = ((k : ℝ) * (2 * Real.pi)) * ((lam₁ - θ) / (lam₁ - lam₂)) := by ring
        _ = M.minPeriod u * (lam₁ - θ) := by rw [← hk]; field_simp [hdiff_pos.ne']
        _ = (m : ℝ) * (2 * Real.pi) := hm
    rw [hrat θ hθ] at hkm
    have hint_eq : k * p θ = m * q θ := Int.cast_injective (α := ℝ) (by
      push_cast; field_simp [Int.cast_ne_zero.mpr (ne_of_gt (hq_pos θ hθ))] at hkm; linarith)
    exact (Int.isCoprime_iff_gcd_eq_one.mpr
      (by rw [Int.gcd_comm]; exact hcop θ hθ)).dvd_of_dvd_mul_right ⟨m, by linarith⟩
  have hQ_le : (Q : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr (Int.le_of_dvd hk_pos hQ_dvd)
  refine le_antisymm (minPeriod_le_of_isPeriodicAt hper_at) ?_
  change 2 * Real.pi * (Q : ℝ) / (lam₁ - lam₂) ≤ M.minPeriod u
  rw [div_le_iff₀ hdiff_pos, hk]; nlinarith [Real.pi_pos]

/-- When `|σ_u(M)| ≥ 3` and `u` is periodic, letting `λ = max σ_u(M)` and `μ = min σ_u(M)`,
we have `4 * π / (λ - μ) ≤ M.minPeriod u` and `2 * π / (λ - μ) < M.minPeriod u`. -/
theorem four_pi_div_le_minPeriod_of_three_le {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V}
    (hcard : 3 ≤ (M.eigenvalueSupport u).card) (hper : M.IsPeriodic u) :
    4 * Real.pi / ((M.eigenvalueSupport u).max' (M.eigenvalueSupport_nonempty hM u) -
        (M.eigenvalueSupport u).min' (M.eigenvalueSupport_nonempty hM u)) ≤ M.minPeriod u ∧
      2 * Real.pi / ((M.eigenvalueSupport u).max' (M.eigenvalueSupport_nonempty hM u) -
        (M.eigenvalueSupport u).min' (M.eigenvalueSupport_nonempty hM u)) < M.minPeriod u := by
  let S := M.eigenvalueSupport u; let hne := M.eigenvalueSupport_nonempty hM u
  let lam := S.max' hne; let mu := S.min' hne
  have hlam : lam ∈ S := Finset.max'_mem S hne; have hmu : mu ∈ S := Finset.min'_mem S hne
  have hS_card : 3 ≤ S.card := hcard
  have hmu_lt : mu < lam := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact (lt_or_gt_of_ne hxy).elim
      (fun h ↦ (Finset.min'_le S x hx).trans_lt (lt_of_lt_of_le h (Finset.le_max' S y hy)))
      (fun h ↦ (Finset.min'_le S y hy).trans_lt (lt_of_lt_of_le h (Finset.le_max' S x hx)))
  obtain ⟨θ, hθ_rem⟩ : ((S.erase lam).erase mu).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmu_lt.ne, hmu⟩),
      Finset.card_erase_of_mem hlam]; omega)
  have hθ : θ ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hθ_rem)
  have hlt1 : mu < θ := lt_of_le_of_ne (Finset.min'_le S θ hθ) (Finset.ne_of_mem_erase hθ_rem).symm
  have hlt2 : θ < lam :=
    lt_of_le_of_ne (Finset.le_max' S θ hθ) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hθ_rem))
  have hmin_at := isPeriodicAt_minPeriod hM (by omega : 2 ≤ S.card) hper
  obtain ⟨a, ha⟩ := (exp_sub_eq_one_iff_exists_int_mul_two_pi (M.minPeriod u) lam θ).mp
    (hmin_at.exp_sub_eq_one hM hlam hθ)
  obtain ⟨b, hb⟩ := (exp_sub_eq_one_iff_exists_int_mul_two_pi (M.minPeriod u) θ mu).mp
    (hmin_at.exp_sub_eq_one hM hθ hmu)
  have ha_pos := Int.cast_pos.mp (pos_of_mul_pos_left
    (ha ▸ mul_pos hmin_at.1 (sub_pos.mpr hlt2) : 0 < (a : ℝ) * (2 * Real.pi)) (by positivity))
  have hb_pos := Int.cast_pos.mp (pos_of_mul_pos_left
    (hb ▸ mul_pos hmin_at.1 (sub_pos.mpr hlt1) : 0 < (b : ℝ) * (2 * Real.pi)) (by positivity))
  have h2_le : (2 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ a + b)
  have hdiff_pos : 0 < lam - mu := sub_pos.mpr hmu_lt
  have h4 : 4 * Real.pi / (lam - mu) ≤ M.minPeriod u := by
    rw [div_le_iff₀ hdiff_pos, show M.minPeriod u * (lam - mu) = M.minPeriod u * (lam - θ) +
      M.minPeriod u * (θ - mu) by ring, ha, hb]; nlinarith [Real.pi_pos]
  exact ⟨h4, (by rw [div_lt_div_iff_of_pos_right hdiff_pos]; linarith [Real.pi_pos] :
    2 * Real.pi / (lam - mu) < 4 * Real.pi / (lam - mu)).trans_le h4⟩

private lemma gcd_natAbs_mul_eq_int {S : Finset ℝ} {b : ℝ → ℤ} {x : ℝ}
    (hx : ∀ θ ∈ S, ∃ k : ℤ, (b θ : ℝ) * x = (k : ℝ)) :
    ∃ m : ℤ, ((S.gcd fun θ ↦ (b θ).natAbs : ℕ) : ℝ) * x = (m : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨m_t, hm_t⟩ := ih fun θ hθ ↦ hx θ (Finset.mem_insert_of_mem hθ)
    obtain ⟨k_a, hk_a⟩ := hx a (Finset.mem_insert_self a t)
    let u : ℕ := (b a).natAbs; let v : ℕ := t.gcd fun θ ↦ (b θ).natAbs
    obtain ⟨k_u, hku⟩ : ∃ k_u : ℤ, (u : ℝ) * x = (k_u : ℝ) := by
      rcases le_total 0 (b a) with h | h
      · exact ⟨k_a, by rw [show (u : ℝ) = (b a : ℝ) from by
          dsimp [u]; rw [← Int.cast_natCast, Int.natAbs_of_nonneg h], hk_a]⟩
      · exact ⟨-k_a, by rw [show (u : ℝ) = -(b a : ℝ) from by
          dsimp [u]; rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h]; push_cast; ring,
          neg_mul, hk_a]; push_cast; ring⟩
    have hbez : ((Nat.gcd u v : ℕ) : ℝ) =
        (u : ℝ) * (Nat.gcdA u v : ℝ) + (v : ℝ) * (Nat.gcdB u v : ℝ) := by
      exact_mod_cast Nat.gcd_eq_gcd_ab u v
    refine ⟨k_u * Nat.gcdA u v + m_t * Nat.gcdB u v, ?_⟩
    rw [Finset.gcd_insert, show GCDMonoid.gcd u v = Nat.gcd u v from rfl, hbez, add_mul,
      mul_right_comm (u : ℝ) _ x, hku, mul_right_comm (v : ℝ) _ x, hm_t]; push_cast; ring

/-- Exact minimum period formula in the quadratic-integer regime `lam₁ - θ = b(θ) √Δ` (`0 < Δ`). -/
theorem minPeriod_eq_two_pi_div_gcd_sqrt_of_quadratic {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u : V} (hcard : 2 ≤ (M.eigenvalueSupport u).card) (hper : M.IsPeriodic u)
    {lam₁ : ℝ} (h₁ : lam₁ ∈ M.eigenvalueSupport u) {Δ : ℕ} (hΔ : 0 < Δ) {b : ℝ → ℤ}
    (hb : ∀ θ ∈ M.eigenvalueSupport u, lam₁ - θ = (b θ : ℝ) * Real.sqrt Δ) :
    0 < ((M.eigenvalueSupport u).erase lam₁).gcd (fun θ ↦ (b θ).natAbs) ∧
      M.minPeriod u = 2 * Real.pi /
        (((((M.eigenvalueSupport u).erase lam₁).gcd (fun θ ↦ (b θ).natAbs) : ℕ) : ℝ) *
          Real.sqrt Δ) := by
  let S_rem := (M.eigenvalueSupport u).erase lam₁; let g : ℕ := S_rem.gcd fun θ ↦ (b θ).natAbs
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hΔ)
  obtain ⟨θ₀, hθ₀⟩ : S_rem.Nonempty := Finset.card_pos.mp (by
    change 0 < ((M.eigenvalueSupport u).erase lam₁).card; rw [Finset.card_erase_of_mem h₁]; omega)
  have hg_pos : 0 < g := by
    by_contra hg0
    have hb0 := Int.natAbs_eq_zero.mp ((Finset.gcd_eq_zero_iff.mp (by omega : g = 0)) θ₀ hθ₀)
    have hdiff := hb θ₀ (Finset.mem_of_mem_erase hθ₀); rw [hb0, Int.cast_zero, zero_mul] at hdiff
    exact Finset.ne_of_mem_erase hθ₀ (sub_eq_zero.mp hdiff).symm
  let τ : ℝ := 2 * Real.pi / ((g : ℝ) * Real.sqrt Δ)
  have hper_at : M.IsPeriodicAt u τ :=
    isPeriodicAt_of_forall_sub_eq_int_mul_two_pi hM lam₁
      (div_pos (mul_pos two_pos Real.pi_pos) (mul_pos (Nat.cast_pos.mpr hg_pos) hsqrt_pos))
      fun θ hθ ↦ by
      by_cases hθ1 : θ = lam₁
      · rw [hθ1]; exact ⟨0, by simp⟩
      · obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr
          (Finset.gcd_dvd (Finset.mem_erase.mpr ⟨hθ1, hθ⟩) : g ∣ (b θ).natAbs)
        have hk_eq : (b θ : ℝ) = (g : ℝ) * (k : ℝ) := by exact_mod_cast hk
        refine ⟨k, ?_⟩; rw [hb θ hθ, hk_eq]; dsimp [τ]
        field_simp [Nat.cast_ne_zero.mpr hg_pos.ne', hsqrt_pos.ne']
  have hmin_at := isPeriodicAt_minPeriod hM hcard hper
  let x : ℝ := M.minPeriod u * Real.sqrt Δ / (2 * Real.pi)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  obtain ⟨m, hm⟩ := gcd_natAbs_mul_eq_int (S := S_rem) (b := b) (x := x) fun θ hθ ↦ by
    obtain ⟨k, hk⟩ := (exp_sub_eq_one_iff_exists_int_mul_two_pi (M.minPeriod u) lam₁ θ).mp
      (hmin_at.exp_sub_eq_one hM h₁ (Finset.mem_of_mem_erase hθ))
    refine ⟨k, mul_right_cancel₀ h2pi ?_⟩
    rw [show (b θ : ℝ) * x * (2 * Real.pi) = M.minPeriod u * ((b θ : ℝ) * Real.sqrt Δ) by
      dsimp [x]; field_simp [h2pi], ← hb θ (Finset.mem_of_mem_erase hθ), hk]
  have hm_pos : 0 < m := Int.cast_pos.mp (hm ▸ mul_pos (Nat.cast_pos.mpr hg_pos)
    (div_pos (mul_pos hmin_at.1 hsqrt_pos) (mul_pos two_pos Real.pi_pos)))
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
  refine ⟨hg_pos, le_antisymm (minPeriod_le_of_isPeriodicAt hper_at) ?_⟩
  change 2 * Real.pi / ((g : ℝ) * Real.sqrt Δ) ≤ M.minPeriod u
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hg_pos) hsqrt_pos)]
  have heq : M.minPeriod u * ((g : ℝ) * Real.sqrt Δ) = (m : ℝ) * (2 * Real.pi) := by
    have hm' := congrArg (· * (2 * Real.pi)) hm; dsimp [g, x] at hm' ⊢
    rw [show M.minPeriod u * ((g : ℝ) * Real.sqrt Δ) =
      (g : ℝ) * (M.minPeriod u * Real.sqrt Δ / (2 * Real.pi)) * (2 * Real.pi) by
      field_simp [h2pi], hm']
  rw [heq]; nlinarith [Real.pi_pos]

/-- Combining Godsil's quadratic-integer criterion with the quadratic-integer minimum period
formula for rational symmetric matrices with integral characteristic polynomial. -/
theorem exists_sqrt_minPeriod_of_isPeriodic_of_rat {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hM_rat : ∀ i j, M i j ∈ Set.range ((↑) : ℚ → ℝ))
    (hp : ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = M.charpoly) {u : V}
    (hcard : 2 ≤ (M.eigenvalueSupport u).card) (hper : M.IsPeriodic u)
    {lam₁ : ℝ} (h₁ : lam₁ ∈ M.eigenvalueSupport u) :
    ∃ (Δ : ℕ) (b : ℝ → ℤ), 1 ≤ Δ ∧ Squarefree Δ ∧
      (∀ θ ∈ M.eigenvalueSupport u, lam₁ - θ = (b θ : ℝ) * Real.sqrt Δ) ∧
      0 < ((M.eigenvalueSupport u).erase lam₁).gcd (fun θ ↦ (b θ).natAbs) ∧
      M.minPeriod u = 2 * Real.pi /
        (((((M.eigenvalueSupport u).erase lam₁).gcd (fun θ ↦ (b θ).natAbs) : ℕ) : ℝ) *
          Real.sqrt Δ) := by
  have hrat := (isPeriodic_iff_satisfiesRatioCondition hM u).mp hper
  obtain ⟨_, hcases⟩ := godsil_quadratic_integer_criterion_eigenvalueSupport hM hM_rat hp u hrat
  rcases hcases with hint | ⟨_, _, a, Δ, hΔ_gt, hΔ_sf, c, hc⟩
  · classical
    let z : ℝ → ℤ := fun θ ↦ if hθ : θ ∈ M.eigenvalueSupport u then (hint θ hθ).choose else 0
    have hz : ∀ θ ∈ M.eigenvalueSupport u, (z θ : ℝ) = θ := fun θ hθ ↦ by
      dsimp [z]; split_ifs; exact (hint θ hθ).choose_spec
    let b : ℝ → ℤ := fun θ ↦ z lam₁ - z θ
    have hb : ∀ θ ∈ M.eigenvalueSupport u, lam₁ - θ = (b θ : ℝ) * Real.sqrt (1 : ℕ) :=
      fun θ hθ ↦ by simp [b, hz lam₁ h₁, hz θ hθ]
    obtain ⟨hg_pos, hmin⟩ :=
      minPeriod_eq_two_pi_div_gcd_sqrt_of_quadratic hM hcard hper h₁ one_pos hb
    exact ⟨1, b, le_rfl, squarefree_one, hb, hg_pos, hmin⟩
  · let b : ℝ → ℤ := fun θ ↦ (c lam₁ - c θ) / 2
    have hb : ∀ θ ∈ M.eigenvalueSupport u, lam₁ - θ = (b θ : ℝ) * Real.sqrt Δ := fun θ hθ ↦
      (sub_eq_div_two_mul_sqrt_of_quadratic hc h₁ hθ).2
    obtain ⟨hg_pos, hmin⟩ :=
      minPeriod_eq_two_pi_div_gcd_sqrt_of_quadratic hM hcard hper h₁ (by omega : 0 < Δ) hb
    exact ⟨Δ, b, by omega, hΔ_sf, hb, hg_pos, hmin⟩

end RatioAndMinPeriod

/-! ### 4. Equivalence of PGST and PST for Periodic Vertices -/

section PeriodicPGST
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a periodic vertex `u`, PGST between `u` and `v` occurs iff PST occurs. -/
theorem IsPeriodic.hasPrettyGoodStateTransfer_iff_hasPerfectStateTransfer {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u v : V} (hper : M.IsPeriodic u) :
    M.HasPrettyGoodStateTransfer u v ↔ M.HasPerfectStateTransfer u v := by
  refine ⟨fun hpgst ↦ ?_, fun hpst ↦ hpst.hasPrettyGoodStateTransfer hM⟩
  obtain ⟨γ, t, hne, hγ, htend⟩ := hpgst
  have hcard : 2 ≤ (M.eigenvalueSupport u).card := by
    by_contra hlt
    have hpos := Finset.Nonempty.card_pos (M.eigenvalueSupport_nonempty hM u)
    obtain ⟨θ, hsupp⟩ := Finset.card_eq_one.mp (by omega : (M.eigenvalueSupport u).card = 1)
    have hzero (s : ℝ) : M.quantumWalk s u v = 0 := by
      have hvec :=
        congrFun (quantumWalk_mulVec_single_of_eigenvalueSupport_eq_singleton hM hsupp s) v
      simpa [Matrix.mulVec_single_one, Matrix.col_apply, quantumWalk_apply_comm hM s v u,
        Pi.single_eq_of_ne hne.symm] using hvec
    have hγ0 : γ = 0 := tendsto_nhds_unique htend (by simp_rw [hzero]; exact tendsto_const_nhds)
    simp [hγ0] at hγ
  have hρ_pos := minPeriod_pos hM hcard hper; let ρ : ℝ := M.minPeriod u
  have hnorm_shift : ∀ n : ℕ, ∃ s ∈ Set.Icc (0 : ℝ) ρ,
      ‖M.quantumWalk s u v‖ = ‖M.quantumWalk (t n) u v‖ := fun n ↦ by
    let k : ℤ := ⌊t n / ρ⌋; let s : ℝ := t n - (k : ℝ) * ρ
    have hmul_le := mul_le_mul_of_nonneg_right (Int.floor_le (t n / ρ)) hρ_pos.le
    have hmul_lt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t n / ρ)) hρ_pos
    rw [div_mul_cancel₀ _ hρ_pos.ne'] at hmul_le hmul_lt
    refine ⟨s, ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, ?_⟩
    have hper_k : ‖M.quantumWalk ((k : ℝ) * ρ) u u‖ = 1 :=
      (period_mem_zmultiples_minPeriod hM hcard hper _).mpr
        (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp [zsmul_eq_mul, ρ]⟩)
    let μ : ℂ := M.quantumWalk ((k : ℝ) * ρ) u u
    have hμ_vec := (quantumWalk_mulVec_single_eq_smul_iff hM _ u u μ).mpr ⟨rfl, hper_k⟩
    have hentry : M.quantumWalk (t n) u v = μ * M.quantumWalk s u v := by
      have hcoord := congrFun (show M.quantumWalk (t n) *ᵥ Pi.single u 1 =
          μ • (M.quantumWalk s *ᵥ Pi.single u 1) by
        rw [show t n = s + (k : ℝ) * ρ by dsimp [s]; ring, M.quantumWalk_add,
          ← Matrix.mulVec_mulVec, hμ_vec, Matrix.mulVec_smul]) v
      simpa [Matrix.mulVec_single_one, Matrix.col_apply,
        quantumWalk_apply_comm hM _ v u] using hcoord
    rw [hentry, norm_mul, hper_k, one_mul]
  choose s hs_mem hs_norm using hnorm_shift
  obtain ⟨s₀, hs₀_mem, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hs_mem
  have hnorm_eq_one : ‖M.quantumWalk s₀ u v‖ = 1 :=
    tendsto_nhds_unique (((M.quantumWalk_continuous u v).norm.tendsto s₀).comp hφ_tend)
      (by simpa [Function.comp_def, hs_norm, hγ] using (htend.norm).comp hφ_mono.tendsto_atTop)
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun h0 ↦ by
    rw [← h0, M.quantumWalk_zero, Matrix.one_apply_ne hne, norm_zero] at hnorm_eq_one
    exact zero_ne_one hnorm_eq_one
  exact ⟨s₀, (hasPerfectStateTransferAt_iff_norm_eq_one hM u v s₀).mpr ⟨hne, hs₀_pos, hnorm_eq_one⟩⟩

end PeriodicPGST

/-! ### 5. Fractional Revival Structure and Angle Corollaries -/

section FractionalRevival
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Proper `(α, β)`-fractional revival from `u` to `v` forces `u` and `v` to be parallel. -/
theorem HasProperFractionalRevivalWithAt.areParallel {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V} {α β : ℂ} {τ : ℝ} (h : M.HasProperFractionalRevivalWithAt u v α β τ) :
    M.AreParallel u v := by
  obtain ⟨⟨_, _, hnorm, hvec⟩, hβ⟩ := h; intro θ
  rcases realSpectralProj_mulVec_eq_smul_of_complex_mul hβ
      (realSpectralProj_mulVec_fr_apply hM hvec θ) with ⟨hu0, hv0⟩ | ⟨_, him, hvu⟩
  · rw [hu0, hv0]; exact ⟨⟨0, (smul_zero _).symm⟩, ⟨0, (smul_zero _).symm⟩⟩
  · have hc_ne : (Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) - α) / β ≠ 0 := fun h0 ↦ by
      have hα_norm : ‖α‖ = 1 :=
        (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hβ)).symm ▸ norm_exp_I_mul_real τ θ
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hβ), hnorm,
        show ‖α‖ ^ 2 = 1 by rw [hα_norm, one_pow]]
    exact ⟨⟨_, by rw [hvu, smul_smul, inv_mul_cancel₀ (fun hre ↦ hc_ne (Complex.ext hre him)),
      one_smul]⟩, ⟨_, hvu⟩⟩

/-- Proper fractional revival at `τ` forces `u` and `v` to be parallel. -/
theorem HasProperFractionalRevivalAt.areParallel {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V}
    {τ : ℝ} (h : M.HasProperFractionalRevivalAt u v τ) : M.AreParallel u v :=
  let ⟨_, _, hfr⟩ := h; hfr.areParallel hM

private lemma hasFractionalRevivalWithAt_symm_of_areCospectral {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u v : V} {α β : ℂ} {τ : ℝ}
    (hfr : M.HasFractionalRevivalWithAt u v α β τ) (hcos : M.AreCospectral u v) :
    M.HasFractionalRevivalWithAt v u α β τ := by
  rw [hasFractionalRevivalWithAt_iff_entries hM] at hfr ⊢; obtain ⟨hne, hτ, huu, huv, hnorm⟩ := hfr
  refine ⟨hne.symm, hτ, ?_, by rw [quantumWalk_apply_comm hM, huv], hnorm⟩
  rw [quantumWalk_apply_eq_sum_realSpectralProj hM, ← huu,
    quantumWalk_apply_eq_sum_realSpectralProj hM]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [hcos θ]

private lemma exists_cos_sin_of_norm_sq_add_and_re_conj_mul_eq_zero {α β : ℂ} (hβ : β ≠ 0)
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (hperp : (star α * β).re = 0) :
    ∃ ζ γ : ℝ, α = Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ) ∧
      β = Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ) ∧
      Real.sin γ ≠ 0 := by
  by_cases hα : α = 0
  · subst hα
    have hβ_norm : ‖β‖ = 1 := by
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add] at hnorm; nlinarith [norm_nonneg β]
    let ζ : ℝ := (-Complex.I * β).arg
    have harg : Complex.exp (Complex.I * (ζ : ℂ)) = -Complex.I * β := by
      have h := Complex.norm_mul_exp_arg_mul_I (-Complex.I * β)
      rwa [show ‖-Complex.I * β‖ = 1 by simp [hβ_norm], Complex.ofReal_one, one_mul, mul_comm] at h
    refine ⟨ζ, Real.pi / 2, by simp, ?_, by simp⟩
    rw [Real.sin_pi_div_two, Complex.ofReal_one, mul_one, harg, ← mul_assoc]; simp
  · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα; let ζ : ℝ := α.arg
    have hα_exp : α = Complex.exp (Complex.I * (ζ : ℂ)) * (‖α‖ : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I α
      rw [mul_comm (‖α‖ : ℂ) _, mul_comm (ζ : ℂ) Complex.I] at h; exact h.symm
    let w : ℂ := β * Complex.exp (-(Complex.I * (ζ : ℂ)))
    have hβ_eq : β = Complex.exp (Complex.I * (ζ : ℂ)) * w := by
      dsimp [w]; rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have hw_re : w.re = 0 := by
      have hstar_α : star α = (‖α‖ : ℂ) * Complex.exp (-(Complex.I * (ζ : ℂ))) := by
        rw [hα_exp]; simp [← Complex.exp_conj, mul_comm]
      have hprod : star α * β = (‖α‖ : ℂ) * w := by
        rw [hstar_α, hβ_eq, ← mul_assoc, mul_assoc (‖α‖ : ℂ), ← Complex.exp_add, neg_add_cancel,
          Complex.exp_zero, mul_one]
      rw [hprod] at hperp
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hperp
      exact (mul_eq_zero.mp hperp).resolve_left hα_pos.ne'
    have hw_norm : ‖w‖ = ‖β‖ := by
      dsimp [w]; rw [norm_mul, show -(Complex.I * (ζ : ℂ)) = ((-ζ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw_eq : w = Complex.I * (w.im : ℂ) := Complex.ext (by simp [hw_re]) (by simp)
    have hsq_sum : ‖α‖ ^ 2 + w.im ^ 2 = 1 := by
      have hns : Complex.normSq w = w.im ^ 2 := by rw [Complex.normSq_apply, hw_re]; ring
      rw [← hns, Complex.normSq_eq_norm_sq, hw_norm, hnorm]
    let z : ℂ := (‖α‖ : ℂ) + Complex.I * (w.im : ℂ)
    have hz_norm : ‖z‖ = 1 := by
      have hz_sq : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, one_mul, zero_add]; nlinarith [hsq_sum]
      nlinarith [norm_nonneg z]
    have hz_exp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
      simpa [hz_norm] using Complex.norm_mul_exp_arg_mul_I z
    have hcos_eq : Real.cos z.arg = ‖α‖ := by
      simpa [z, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hz_exp
    have hsin_eq : Real.sin z.arg = w.im := by
      simpa [z, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im hz_exp
    refine ⟨ζ, z.arg, hcos_eq ▸ hα_exp, ?_, fun h0 ↦ ?_⟩
    · rw [hsin_eq, hβ_eq]; nth_rw 1 [hw_eq]; ring
    · rw [hsin_eq] at h0; rw [h0, Complex.ofReal_zero, mul_zero] at hw_eq
      rw [hw_eq, norm_zero] at hw_norm; exact hβ (norm_eq_zero.mp hw_norm.symm)

/-- Proper `(α, β)`-fractional revival between cospectral vertices forces strong cospectrality,
two-sided FR, and `(e^{iζ} cos γ, i e^{iζ} sin γ)` with `sin γ ≠ 0`. -/
theorem hasFractionalRevivalWithAt_cos_sin_of_areCospectral {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V} {α β : ℂ} {τ : ℝ} (hfr : M.HasProperFractionalRevivalWithAt u v α β τ)
    (hcos : M.AreCospectral u v) :
    M.AreStronglyCospectral u v ∧ M.HasFractionalRevivalWithAt v u α β τ ∧
      ∃ ζ γ : ℝ, α = Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ) ∧
        β = Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ) ∧
        Real.sin γ ≠ 0 := by
  have hsc : M.AreStronglyCospectral u v :=
    (areStronglyCospectral_iff_areCospectral_and_areParallel M u v).mpr ⟨hcos, hfr.areParallel hM⟩
  have hfr_v := hasFractionalRevivalWithAt_symm_of_areCospectral hM hfr.1 hcos
  obtain ⟨hne, _, hnorm, hvec_u⟩ := hfr.1; have ⟨_, _, _, hvec_v⟩ := hfr_v
  have hunitary := congrArg (fun N : Matrix V V ℂ ↦ N u v) (quantumWalk_conjTranspose_mul hM τ)
  rw [Matrix.one_apply_ne hne, Matrix.mul_apply] at hunitary
  have hcol_u (w : V) :
      M.quantumWalk τ w u = (α • (Pi.single u 1 : V → ℂ) + β • (Pi.single v 1 : V → ℂ)) w := by
    simpa [Matrix.mulVec_single_one] using congrFun hvec_u w
  have hcol_v (w : V) :
      M.quantumWalk τ w v = (β • (Pi.single u 1 : V → ℂ) + α • (Pi.single v 1 : V → ℂ)) w := by
    simpa [Matrix.mulVec_single_one, add_comm] using congrFun hvec_v w
  have hsum_uv : ∑ w : V, (M.quantumWalk τ)ᴴ u w * M.quantumWalk τ w v =
      star α * β + star β * α := by
    rw [show (∑ w : V, (M.quantumWalk τ)ᴴ u w * M.quantumWalk τ w v) =
        ∑ w ∈ ({u, v} : Finset V), (M.quantumWalk τ)ᴴ u w * M.quantumWalk τ w v from
      (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [Matrix.conjTranspose_apply, hcol_u w, Ne.symm hw.1, Ne.symm hw.2]).symm,
      Finset.sum_pair hne]
    simp [Matrix.conjTranspose_apply, hcol_u, hcol_v, hne, hne.symm]
  have hperp : (star α * β).re = 0 := by
    have hre := congrArg Complex.re (hsum_uv.symm.trans hunitary)
    rw [Complex.add_re, show (star β * α).re = (star α * β).re by simp [mul_comm],
      Complex.zero_re] at hre; linarith
  exact ⟨hsc, hfr_v, exists_cos_sin_of_norm_sq_add_and_re_conj_mul_eq_zero hfr.2 hnorm hperp⟩

/-- One-sided `(e^{iζ} cos γ, i e^{iζ} sin γ)`-fractional revival with `sin γ ≠ 0` forces
`u` and `v` to be strongly cospectral and yields two-sided fractional revival. -/
theorem areStronglyCospectral_of_hasFractionalRevivalWithAt_cos_sin {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u v : V} {ζ γ τ : ℝ}
    (hfr : M.HasFractionalRevivalWithAt u v
      (Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ))
      (Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)) τ)
    (hsin : Real.sin γ ≠ 0) :
    M.AreStronglyCospectral u v ∧
      M.HasFractionalRevivalWithAt v u
        (Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ))
        (Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)) τ := by
  let α : ℂ := Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ)
  let β : ℂ := Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)
  have hβ_ne : β ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr hsin)
  have hsc : M.AreStronglyCospectral u v := fun θ ↦ by
    rcases realSpectralProj_mulVec_eq_smul_of_complex_mul hβ_ne
        (realSpectralProj_mulVec_fr_apply hM hfr.2.2.2 θ) with ⟨hu0, hv0⟩ | ⟨_, him, hvu⟩
    · left; rw [hu0, hv0]
    · let φ : ℝ := τ * θ - ζ
      have hc'_eq : (Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) - α) / β =
          ((Real.sin φ / Real.sin γ : ℝ) : ℂ) +
            Complex.I * (((Real.cos γ - Real.cos φ) / Real.sin γ : ℝ) : ℂ) := by
        have hexp_fac : Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) - α =
            Complex.exp (Complex.I * (ζ : ℂ)) *
              (Complex.exp ((φ : ℂ) * Complex.I) - (Real.cos γ : ℂ)) := by
          dsimp [α, φ]; rw [mul_sub, ← Complex.exp_add]; congr 2; push_cast; ring
        have hS_ne : (Real.sin γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
        have hI_sin : (Complex.I : ℂ) * (Real.sin γ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hS_ne
        have h_re_im : Complex.exp ((φ : ℂ) * Complex.I) =
            (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        dsimp [β]
        rw [hexp_fac, show Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ) =
            Complex.exp (Complex.I * (ζ : ℂ)) * (Complex.I * (Real.sin γ : ℂ)) by ring,
          mul_div_mul_left _ _ (Complex.exp_ne_zero _), div_eq_iff hI_sin, h_re_im,
          Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_sub]
        field_simp [hS_ne]; ring_nf; rw [Complex.I_sq]; ring
      have him_zero : (Real.cos γ - Real.cos φ) / Real.sin γ = 0 := by
        have him' := congrArg Complex.im hc'_eq
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
          Complex.I_im, one_mul, mul_zero, Complex.ofReal_re] at him'; linarith [him]
      have hcos_eq : Real.cos φ = Real.cos γ := by
        linarith [(div_eq_zero_iff.mp him_zero).resolve_right hsin]
      have hsin_sq : Real.sin φ ^ 2 = Real.sin γ ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq φ; rw [hcos_eq] at h1; linarith [Real.sin_sq_add_cos_sq γ]
      have hre : ((Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) - α) / β).re =
          Real.sin φ / Real.sin γ := by
        have hre' := congrArg Complex.re hc'_eq
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero] at hre'; exact hre'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hpos | hneg
      · left; rw [hvu, hre, hpos, div_self hsin, one_smul]
      · right; rw [hvu, hre, hneg, neg_div, div_self hsin, neg_one_smul, neg_neg]
  exact ⟨hsc, hasFractionalRevivalWithAt_symm_of_areCospectral hM hfr hsc.areCospectral⟩

private lemma fr_cos_sin_add (ζ₁ γ₁ ζ₂ γ₂ : ℝ) :
    ((Complex.exp (Complex.I * (ζ₁ : ℂ)) * (Real.cos γ₁ : ℂ)) *
        (Complex.exp (Complex.I * (ζ₂ : ℂ)) * (Real.cos γ₂ : ℂ)) +
      (Complex.I * Complex.exp (Complex.I * (ζ₁ : ℂ)) * (Real.sin γ₁ : ℂ)) *
        (Complex.I * Complex.exp (Complex.I * (ζ₂ : ℂ)) * (Real.sin γ₂ : ℂ)) =
      Complex.exp (Complex.I * ((ζ₁ + ζ₂ : ℝ) : ℂ)) * (Real.cos (γ₁ + γ₂) : ℂ)) ∧
    ((Complex.exp (Complex.I * (ζ₁ : ℂ)) * (Real.cos γ₁ : ℂ)) *
        (Complex.I * Complex.exp (Complex.I * (ζ₂ : ℂ)) * (Real.sin γ₂ : ℂ)) +
      (Complex.I * Complex.exp (Complex.I * (ζ₁ : ℂ)) * (Real.sin γ₁ : ℂ)) *
        (Complex.exp (Complex.I * (ζ₂ : ℂ)) * (Real.cos γ₂ : ℂ)) =
      Complex.I * Complex.exp (Complex.I * ((ζ₁ + ζ₂ : ℝ) : ℂ)) * (Real.sin (γ₁ + γ₂) : ℂ)) := by
  have hexp : Complex.exp (Complex.I * (ζ₁ : ℂ)) * Complex.exp (Complex.I * (ζ₂ : ℂ)) =
      Complex.exp (Complex.I * ((ζ₁ + ζ₂ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  constructor
  · rw [Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    calc _ = (Complex.exp (Complex.I * (ζ₁ : ℂ)) * Complex.exp (Complex.I * (ζ₂ : ℂ))) *
          ((Real.cos γ₁ : ℂ) * (Real.cos γ₂ : ℂ) +
            (Complex.I * Complex.I) * ((Real.sin γ₁ : ℂ) * (Real.sin γ₂ : ℂ))) := by ring
      _ = _ := by rw [hexp, Complex.I_mul_I]; ring
  · rw [Real.sin_add, Complex.ofReal_add (Real.sin γ₁ * Real.cos γ₂), Complex.ofReal_mul,
      Complex.ofReal_mul]
    calc _ = Complex.I * (Complex.exp (Complex.I * (ζ₁ : ℂ)) * Complex.exp (Complex.I * (ζ₂ : ℂ))) *
          ((Real.sin γ₁ : ℂ) * (Real.cos γ₂ : ℂ) + (Real.cos γ₁ : ℂ) * (Real.sin γ₂ : ℂ)) := by ring
      _ = _ := by rw [hexp]

private lemma quantumWalk_mul_nat_of_fr_cos_sin {M : Matrix V V ℝ} {u v : V} {ζ γ τ : ℝ}
    (hfr_u : M.HasFractionalRevivalWithAt u v
      (Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ))
      (Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)) τ)
    (hfr_v : M.HasFractionalRevivalWithAt v u
      (Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ))
      (Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)) τ)
    (m : ℕ) :
    M.quantumWalk ((m : ℝ) * τ) *ᵥ Pi.single u 1 =
        (Complex.exp (Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ)) * (Real.cos ((m : ℝ) * γ) : ℂ)) •
            Pi.single u 1 +
          (Complex.I * Complex.exp (Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ)) *
            (Real.sin ((m : ℝ) * γ) : ℂ)) • Pi.single v 1 ∧
      M.quantumWalk ((m : ℝ) * τ) *ᵥ Pi.single v 1 =
        (Complex.I * Complex.exp (Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ)) *
            (Real.sin ((m : ℝ) * γ) : ℂ)) • Pi.single u 1 +
          (Complex.exp (Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ)) * (Real.cos ((m : ℝ) * γ) : ℂ)) •
            Pi.single v 1 := by
  let α : ℂ := Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ)
  let β : ℂ := Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)
  have hstep : ∀ (x y : V) (m : ℕ),
      M.quantumWalk ((m : ℝ) * τ) *ᵥ Pi.single x 1 =
        (Complex.exp (Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ)) * (Real.cos ((m : ℝ) * γ) : ℂ)) •
            Pi.single x 1 + (Complex.I * Complex.exp (Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ)) *
            (Real.sin ((m : ℝ) * γ) : ℂ)) • Pi.single y 1 →
      M.quantumWalk ((m : ℝ) * τ) *ᵥ Pi.single y 1 =
        (Complex.I * Complex.exp (Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ)) *
            (Real.sin ((m : ℝ) * γ) : ℂ)) • Pi.single x 1 + (Complex.exp (Complex.I *
            (((m : ℝ) * ζ : ℝ) : ℂ)) * (Real.cos ((m : ℝ) * γ) : ℂ)) • Pi.single y 1 →
      M.quantumWalk τ *ᵥ Pi.single x 1 = α • Pi.single x 1 + β • Pi.single y 1 →
      M.quantumWalk τ *ᵥ Pi.single y 1 = β • Pi.single x 1 + α • Pi.single y 1 →
      M.quantumWalk (((m + 1 : ℕ) : ℝ) * τ) *ᵥ Pi.single x 1 =
        (Complex.exp (Complex.I * ((((m + 1 : ℕ) : ℝ) * ζ : ℝ) : ℂ)) *
            (Real.cos (((m + 1 : ℕ) : ℝ) * γ) : ℂ)) • Pi.single x 1 + (Complex.I * Complex.exp
            (Complex.I * ((((m + 1 : ℕ) : ℝ) * ζ : ℝ) : ℂ)) *
            (Real.sin (((m + 1 : ℕ) : ℝ) * γ) : ℂ)) • Pi.single y 1 := by
    intro x y m ihx ihy hx hy
    rw [show (((m + 1 : ℕ) : ℝ) * τ) = τ + (m : ℝ) * τ by push_cast; ring, M.quantumWalk_add,
      ← Matrix.mulVec_mulVec, ihx, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hx, hy]
    obtain ⟨hcos, hsin⟩ := fr_cos_sin_add ((m : ℝ) * ζ) ((m : ℝ) * γ) ζ γ
    rw [show (m : ℝ) * ζ + ζ = ((m + 1 : ℕ) : ℝ) * ζ by push_cast; ring,
      show (m : ℝ) * γ + γ = ((m + 1 : ℕ) : ℝ) * γ by push_cast; ring] at hcos hsin
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_add_add_comm,
      ← add_smul, ← add_smul, hcos, hsin]
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, M.quantumWalk_zero, Matrix.one_mulVec, Matrix.one_mulVec]; simp
  | succ m ih =>
    have hv : M.quantumWalk τ *ᵥ Pi.single v 1 = β • Pi.single u 1 + α • Pi.single v 1 := by
      rw [add_comm]; exact hfr_v.2.2.2
    have hu : M.quantumWalk τ *ᵥ Pi.single u 1 = β • Pi.single v 1 + α • Pi.single u 1 := by
      rw [add_comm (β • Pi.single v 1)]; exact hfr_u.2.2.2
    have ih2 := ih.2; have ih1 := ih.1
    rw [add_comm ((Complex.I * _ * _) • _)] at ih2
    rw [add_comm ((Complex.exp _ * _) • _)] at ih1
    refine ⟨hstep u v m ih.1 ih.2 hfr_u.2.2.2 hv, ?_⟩
    rw [add_comm ((Complex.I * _ * _) • Pi.single u 1)]
    exact hstep v u m ih2 ih1 hfr_v.2.2.2 hu

/-- Power law for two-sided `(e^{iζ} cos γ, i e^{iζ} sin γ)`-fractional revival: for `m ≥ 1`,
FR occurs at `m * τ` with parameters `(e^{i m ζ} cos (m γ), i e^{i m ζ} sin (m γ))`. -/
theorem quantumWalk_mul_pow_of_fr_cos_sin {M : Matrix V V ℝ} {u v : V} {ζ γ τ : ℝ}
    (hfr_u : M.HasFractionalRevivalWithAt u v
      (Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ))
      (Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)) τ)
    (hfr_v : M.HasFractionalRevivalWithAt v u
      (Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ))
      (Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)) τ)
    {m : ℕ} (hm : 1 ≤ m) :
    M.HasFractionalRevivalWithAt u v
      (Complex.exp (Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ)) * (Real.cos ((m : ℝ) * γ) : ℂ))
      (Complex.I * Complex.exp (Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ)) *
        (Real.sin ((m : ℝ) * γ) : ℂ)) ((m : ℝ) * τ) :=
  (hasFractionalRevivalWithAt_def M u v _ _ _).mpr ⟨hfr_u.1,
    mul_pos (Nat.cast_pos.mpr (by omega)) hfr_u.2.1, norm_fr_cos_sin ((m : ℝ) * ζ) ((m : ℝ) * γ),
    (quantumWalk_mul_nat_of_fr_cos_sin hfr_u hfr_v m).1⟩

/-- Rational-angle corollary for `(e^{iζ} cos γ, i e^{iζ} sin γ)`-fractional revival: if
`γ = (p / q) * π` in lowest terms (`0 < q`), then `u` and `v` are periodic at `q * τ`, and if `q`
is even then PST occurs between `u` and `v` at `q * τ / 2`. -/
theorem HasFractionalRevivalWithAt.isPeriodicAt_of_rat_pi {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V} {ζ γ τ : ℝ}
    (hfr : M.HasFractionalRevivalWithAt u v
      (Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ))
      (Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)) τ)
    (hsc : M.AreStronglyCospectral u v) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.gcd p.natAbs q = 1) (hγ : γ = ((p : ℝ) / (q : ℝ)) * Real.pi) :
    M.IsPeriodicAt u ((q : ℝ) * τ) ∧ M.IsPeriodicAt v ((q : ℝ) * τ) ∧
      (Even q → M.HasPerfectStateTransferAt u v ((q : ℝ) * τ / 2)) := by
  have hfr_v := hasFractionalRevivalWithAt_symm_of_areCospectral hM hfr hsc.areCospectral
  have hq_mul_γ : (q : ℝ) * γ = (p : ℝ) * Real.pi := by
    rw [hγ]; field_simp [Nat.cast_ne_zero.mpr hq.ne']
  have hnorm_q :
      ‖Complex.exp (Complex.I * (((q : ℝ) * ζ : ℝ) : ℂ)) * (Real.cos ((q : ℝ) * γ) : ℂ)‖ = 1 := by
    rw [norm_mul, show Complex.I * (((q : ℝ) * ζ : ℝ) : ℂ) = (((q : ℝ) * ζ : ℝ) : ℂ) * Complex.I by
        ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hq_mul_γ,
      Real.abs_cos_int_mul_pi]
  refine ⟨(isPeriodicAt_def M u _).mpr ⟨(quantumWalk_mul_pow_of_fr_cos_sin hfr hfr_v hq).2.1, _,
      hnorm_q, by simpa [hq_mul_γ, Real.sin_int_mul_pi] using
        (quantumWalk_mul_pow_of_fr_cos_sin hfr hfr_v hq).2.2.2⟩,
    (isPeriodicAt_def M v _).mpr ⟨(quantumWalk_mul_pow_of_fr_cos_sin hfr_v hfr hq).2.1, _,
      hnorm_q, by simpa [hq_mul_γ, Real.sin_int_mul_pi] using
        (quantumWalk_mul_pow_of_fr_cos_sin hfr_v hfr hq).2.2.2⟩,
    fun ⟨m, hm⟩ ↦ ?_⟩
  have hfr_m := quantumWalk_mul_pow_of_fr_cos_sin hfr hfr_v (by omega : 1 ≤ m)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p = 2 * k + 1 := by
    have hnot2 : ¬ (2 : ℤ) ∣ p := fun h ↦ by
      have hdvd : 2 ∣ Nat.gcd p.natAbs q := Nat.dvd_gcd (Int.natCast_dvd.mp h) ⟨m, by omega⟩
      rw [hcop] at hdvd; omega
    exact ⟨p / 2, by omega⟩
  have hm_mul_γ : (m : ℝ) * γ = (k : ℝ) * Real.pi + Real.pi / 2 := by
    rw [hγ, show q = 2 * m by omega, hk]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
  have hnorm_m : ‖Complex.I * Complex.exp (Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ)) *
      (Real.sin ((m : ℝ) * γ) : ℂ)‖ = 1 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul,
      show Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ) = (((m : ℝ) * ζ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hm_mul_γ,
      Real.sin_add_pi_div_two, Real.abs_cos_int_mul_pi]
  rw [show (q : ℝ) * τ / 2 = (m : ℝ) * τ by rw [show q = 2 * m by omega]; push_cast; ring]
  exact (hasPerfectStateTransferAt_def M u v _).mpr ⟨hfr.1, hfr_m.2.1, _, hnorm_m, by
    simpa [hm_mul_γ, Real.cos_add_pi_div_two, Real.sin_int_mul_pi] using hfr_m.2.2.2⟩

/-- Irrational-angle corollary for `(e^{iζ} cos γ, i e^{iζ} sin γ)`-fractional revival: if
`γ / π` is irrational, then PGST occurs between `u` and `v`. -/
theorem HasFractionalRevivalWithAt.hasPrettyGoodStateTransfer_of_irrational_div_pi
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V} {ζ γ τ : ℝ}
    (hfr : M.HasFractionalRevivalWithAt u v
      (Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ))
      (Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)) τ)
    (hirr : Irrational (γ / Real.pi)) : M.HasPrettyGoodStateTransfer u v := by
  have hsin : Real.sin γ ≠ 0 := fun h0 ↦ by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
    exact hirr ⟨(n : ℚ), by push_cast; rw [← hn, mul_div_cancel_right₀ _ Real.pi_ne_zero]⟩
  have hfr_v := (areStronglyCospectral_of_hasFractionalRevivalWithAt_cos_sin hM hfr hsin).2
  rw [hasPrettyGoodStateTransfer_iff_forall_lt_norm hM]; refine ⟨hfr.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (Real.continuous_sin.abs).continuousAt ε hε
  obtain ⟨x, hx_mem, hx_ball⟩ := (dense_addSubgroupClosure_pair_iff.mpr hirr).exists_mem_open
    Metric.isOpen_ball ⟨Real.pi / 2, Metric.mem_ball_self
      (lt_min hδ₁_pos (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)))⟩
  obtain ⟨k, n, hkn⟩ := AddSubgroup.mem_closure_pair.mp hx_mem
  have hx_eq : (k : ℝ) * γ + (n : ℝ) * Real.pi = x := by simpa [zsmul_eq_mul] using hkn
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    rw [hk0, Int.cast_zero, zero_mul, zero_add] at hx_eq
    have hdist : |(n : ℝ) * Real.pi - Real.pi / 2| < Real.pi / 4 := by
      rw [hx_eq, ← Real.dist_eq]; exact (Metric.mem_ball.mp hx_ball).trans_le (min_le_right _ _)
    have hdiv : |(n : ℝ) - 1 / 2| < 1 / 4 := by
      have h1 : |(n : ℝ) * Real.pi - Real.pi / 2| = |(n : ℝ) - 1 / 2| * Real.pi := by
        rw [show (n : ℝ) * Real.pi - Real.pi / 2 = ((n : ℝ) - 1 / 2) * Real.pi by ring,
          abs_mul, abs_of_pos Real.pi_pos]
      rw [h1] at hdist; nlinarith [Real.pi_pos]
    have h2 : |((2 * n - 1 : ℤ) : ℝ)| < 1 / 2 := by
      push_cast; rw [show 2 * (n : ℝ) - 1 = 2 * ((n : ℝ) - 1 / 2) by ring, abs_mul]
      norm_num; linarith
    have hzi : (2 * n - 1) ^ 2 < 1 := (Int.cast_lt (R := ℝ)).mp (by
      have hmul := mul_self_lt_mul_self (abs_nonneg ((2 * n - 1 : ℤ) : ℝ)) h2
      rw [← sq, sq_abs] at hmul; push_cast at hmul ⊢; linarith)
    have h0 : 2 * n - 1 = 0 := by nlinarith
    omega
  let m : ℕ := k.natAbs
  have hfr_m := quantumWalk_mul_pow_of_fr_cos_sin hfr hfr_v (Int.natAbs_pos.mpr hk_ne)
  have hentry : ‖M.quantumWalk ((m : ℝ) * τ) u v‖ = |Real.sin ((m : ℝ) * γ)| := by
    have hv := ((hasFractionalRevivalWithAt_iff_entries hM u v _ _ _).mp hfr_m).2.2.2.1
    rw [hv, norm_mul, norm_mul, Complex.norm_I, one_mul,
      show Complex.I * (((m : ℝ) * ζ : ℝ) : ℂ) = (((m : ℝ) * ζ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsin_eq : |Real.sin ((m : ℝ) * γ)| = |Real.sin x| := by
    have hsin_k : |Real.sin ((m : ℝ) * γ)| = |Real.sin ((k : ℝ) * γ)| := by
      rcases le_total 0 k with hk0 | hk0
      · rw [show (m : ℝ) = (k : ℝ) by dsimp [m]; rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk0]]
      · rw [show (m : ℝ) = -(k : ℝ) by
          dsimp [m]; rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hk0]; push_cast; ring,
          neg_mul, Real.sin_neg, abs_neg]
    rw [hsin_k, ← hx_eq]; simp [Real.sin_add_int_mul_pi]
  have hlt_eps : dist |Real.sin x| |Real.sin (Real.pi / 2)| < ε :=
    hδ₁ ((Metric.mem_ball.mp hx_ball).trans_le (min_le_left _ _))
  rw [Real.sin_pi_div_two, abs_one, Real.dist_eq] at hlt_eps
  refine ⟨(m : ℝ) * τ, ?_⟩
  rw [hentry, hsin_eq]; linarith [neg_le_abs (|Real.sin x| - 1), abs_sub_comm |Real.sin x| 1]

end FractionalRevival

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Exact minimum period of `RealWeightedGraph.weightedComplete 2 0 1` (`K₂`) at `0` is `π`. -/
theorem minPeriod_weightedComplete_two_zero_one :
    (RealWeightedGraph.weightedComplete 2 0 1).adjMatrix.IsPeriodic 0 ∧
      (RealWeightedGraph.weightedComplete 2 0 1).adjMatrix.minPeriod 0 = Real.pi := by
  let A := (RealWeightedGraph.weightedComplete 2 0 1).adjMatrix
  have hsupp : A.eigenvalueSupport 0 = {1, -1} := by
    rw [← posEigenvalueSupport_union_negEigenvalueSupport (by
        simpa [A, RealWeightedGraph.weightedComplete_two_adjMatrix] using
          areStronglyCospectral_weightedK2 0 one_ne_zero),
      show A.posEigenvalueSupport 0 1 = {1} by
        simpa [A, RealWeightedGraph.weightedComplete_two_adjMatrix] using
          posEigenvalueSupport_weightedK2 0 one_ne_zero,
      show A.negEigenvalueSupport 0 1 = {-1} by
        simpa [A, RealWeightedGraph.weightedComplete_two_adjMatrix] using
          negEigenvalueSupport_weightedK2 0 one_ne_zero]
    ext θ; simp
  obtain ⟨hper, hmin⟩ := minPeriod_eq_two_pi_div_of_card_eq_two
    (RealWeightedGraph.weightedComplete 2 0 1).adjMatrix_isHermitian
    (by rw [hsupp, Finset.card_pair (by norm_num)])
    (by rw [hsupp]; simp) (by rw [hsupp]; simp) (by norm_num : (-1 : ℝ) < 1)
  exact ⟨hper, by rw [hmin]; norm_num⟩

/-- Exact minimum PST time of `RealWeightedGraph.weightedComplete 2 0 1` between `0` and `1` is
`π / 2`. -/
theorem minPSTTime_weightedComplete_two_zero_one :
    (RealWeightedGraph.weightedComplete 2 0 1).adjMatrix.minPSTTime 0 1 = Real.pi / 2 := by
  have hpst : (RealWeightedGraph.weightedComplete 2 0 1).adjMatrix.HasPerfectStateTransfer 0 1 :=
    ⟨Real.pi / (2 * |(1 : ℝ)|),
      RealWeightedGraph.hasPerfectStateTransferAt_weightedComplete_two 0 one_ne_zero⟩
  rw [HasPerfectStateTransfer.minPSTTime_eq_minPeriod_div_two
      (RealWeightedGraph.weightedComplete 2 0 1).adjMatrix_isHermitian hpst,
    minPeriod_weightedComplete_two_zero_one.2]

/-- On `SimpleGraph.pathGraph 3`, vertex `0` is periodic with exact minimum period `π * √2`. -/
theorem minPeriod_pathGraph_three_zero :
    ((SimpleGraph.pathGraph 3).adjMatrix ℝ).IsPeriodic 0 ∧
      ((SimpleGraph.pathGraph 3).adjMatrix ℝ).minPeriod 0 = Real.pi * Real.sqrt 2 := by
  let A := (SimpleGraph.pathGraph 3).adjMatrix ℝ
  have hA : A.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.pathGraph 3).isSymm_adjMatrix
  have hper : A.IsPeriodic 0 := (isPeriodic_iff_satisfiesRatioCondition hA 0).mpr
    satisfiesRatioCondition_eigenvalueSupport_adjMatrix_pathGraph_three_zero
  have hsupp := eigenvalueSupport_adjMatrix_pathGraph_three_zero
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcard : 2 ≤ (A.eigenvalueSupport 0).card := by
    rw [hsupp, Finset.card_insert_of_notMem (by simp [hsqrt_pos.ne, hsqrt_pos.ne']),
      Finset.card_pair (by linarith)]; omega
  let b : ℝ → ℤ := fun θ ↦ if θ = Real.sqrt 2 then 0 else if θ = 0 then 1 else 2
  have hb_s : b (Real.sqrt 2) = 0 := by simp [b]
  have hb_0 : b 0 = 1 := by simp [b, hsqrt_pos.ne]
  have hb_ns : b (-Real.sqrt 2) = 2 := by
    simp [b, neg_ne_zero.mpr hsqrt_pos.ne', show -Real.sqrt 2 ≠ Real.sqrt 2 by linarith]
  have hb : ∀ θ ∈ A.eigenvalueSupport 0, Real.sqrt 2 - θ = (b θ : ℝ) * Real.sqrt 2 := fun θ hθ ↦ by
    rw [hsupp] at hθ; simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl <;> simp [hb_0, hb_ns, hb_s]; ring
  obtain ⟨_, hmin⟩ := minPeriod_eq_two_pi_div_gcd_sqrt_of_quadratic hA hcard hper
    (by rw [hsupp]; simp) (by decide : 0 < (2 : ℕ)) hb
  have hrem : (A.eigenvalueSupport 0).erase (Real.sqrt 2) = {0, -Real.sqrt 2} := by
    rw [hsupp]; ext θ; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim Or.inl (fun h2 ↦ h2.elim Or.inr (absurd · hne)), fun h ↦ h.elim
      (fun e ↦ ⟨e ▸ hsqrt_pos.ne, Or.inl e⟩) (fun e ↦ ⟨by linarith, Or.inr (Or.inl e)⟩)⟩
  have hgcd : ((A.eigenvalueSupport 0).erase (Real.sqrt 2)).gcd (fun θ ↦ (b θ).natAbs) = 1 := by
    rw [hrem, Finset.gcd_insert, Finset.gcd_singleton, hb_0, hb_ns]; decide
  rw [hgcd, Nat.cast_one, one_mul] at hmin
  refine ⟨hper, ?_⟩
  rw [hmin]; push_cast; rw [div_eq_mul_inv, show (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 by
    field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt (by norm_num)]]; ring

/-- `SimpleGraph.pathGraph 3` exhibits PST between `0` and `2` at time `π / √2`. -/
theorem hasPerfectStateTransferAt_pathGraph_three_zero_two :
    ((SimpleGraph.pathGraph 3).adjMatrix ℝ).HasPerfectStateTransferAt 0 2
      (Real.pi / Real.sqrt 2) := by
  let A := (SimpleGraph.pathGraph 3).adjMatrix ℝ
  have hA : A.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.pathGraph 3).isSymm_adjMatrix
  have hsc := areStronglyCospectral_adjMatrix_pathGraph_three_zero_two
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hval : A.quantumWalk (Real.pi / Real.sqrt 2) 0 2 = -1 := by
    rw [quantumWalk_apply_eq_sum_eigenvalueSupport hA,
      eigenvalueSupport_adjMatrix_pathGraph_three_zero,
      Finset.sum_insert (by simp [hsqrt_pos.ne, hsqrt_pos.ne']), Finset.sum_pair (by linarith)]
    have h0_neg : A.realSpectralProj 0 0 2 = -A.realSpectralProj 0 0 0 :=
      (A.realSpectralProj_mulVec_single_eq_neg_iff_apply_eq_neg hsc.areCospectral 0).mp
        ((A.mem_negEigenvalueSupport_iff 0 2 0).mp
          (negEigenvalueSupport_adjMatrix_pathGraph_three_zero_two ▸ Finset.mem_singleton_self 0)).2
    have hm_pos : A.realSpectralProj (-Real.sqrt 2) 0 2 = A.realSpectralProj (-Real.sqrt 2) 0 0 :=
      (A.realSpectralProj_mulVec_single_eq_iff_apply_eq hsc.areCospectral _).mp
        ((A.mem_posEigenvalueSupport_iff 0 2 (-Real.sqrt 2)).mp
          (posEigenvalueSupport_adjMatrix_pathGraph_three_zero_two ▸ by simp)).2
    have hp_pos : A.realSpectralProj (Real.sqrt 2) 0 2 = A.realSpectralProj (Real.sqrt 2) 0 0 :=
      (A.realSpectralProj_mulVec_single_eq_iff_apply_eq hsc.areCospectral _).mp
        ((A.mem_posEigenvalueSupport_iff 0 2 (Real.sqrt 2)).mp
          (posEigenvalueSupport_adjMatrix_pathGraph_three_zero_two ▸ by simp)).2
    have hexpp : Complex.exp (Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) *
        (Real.sqrt 2 : ℂ)) = -1 := by
      rw [show Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) =
          (Real.pi : ℂ) * Complex.I by push_cast; field_simp [hsqrt_pos.ne'], Complex.exp_pi_mul_I]
    have hexpm : Complex.exp (Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) *
        ((-Real.sqrt 2 : ℝ) : ℂ)) = -1 := by
      rw [show Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) * ((-Real.sqrt 2 : ℝ) : ℂ) =
          -((Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hsqrt_pos.ne'],
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hsum_diag := sum_realSpectralProj_eigenvalueSupport_diag hA 0
    rw [eigenvalueSupport_adjMatrix_pathGraph_three_zero, Finset.sum_insert
      (by simp [hsqrt_pos.ne, hsqrt_pos.ne']), Finset.sum_pair (by linarith)] at hsum_diag
    have hsum_C : (A.realSpectralProj 0 0 0 : ℂ) + (A.realSpectralProj (-Real.sqrt 2) 0 0 : ℂ) +
        (A.realSpectralProj (Real.sqrt 2) 0 0 : ℂ) = 1 := by
      simpa [add_assoc] using congrArg ((↑) : ℝ → ℂ) hsum_diag
    rw [h0_neg, hm_pos, hp_pos, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexpp, hexpm]
    push_cast; linear_combination -hsum_C
  rw [hasPerfectStateTransferAt_iff_norm_eq_one hA]
  exact ⟨by decide, div_pos Real.pi_pos hsqrt_pos, by rw [hval, norm_neg, norm_one]⟩

/-- Exact minimum PST time between `0` and `2` in `SimpleGraph.pathGraph 3` is `π / √2`. -/
theorem minPSTTime_pathGraph_three_zero_two :
    ((SimpleGraph.pathGraph 3).adjMatrix ℝ).minPSTTime 0 2 = Real.pi / Real.sqrt 2 := by
  have hA : ((SimpleGraph.pathGraph 3).adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.pathGraph 3).isSymm_adjMatrix
  have hpst : ((SimpleGraph.pathGraph 3).adjMatrix ℝ).HasPerfectStateTransfer 0 2 :=
    ⟨Real.pi / Real.sqrt 2, hasPerfectStateTransferAt_pathGraph_three_zero_two⟩
  rw [hpst.minPSTTime_eq_minPeriod_div_two hA, minPeriod_pathGraph_three_zero.2]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; rw [Real.sq_sqrt (by norm_num)]

/-- Negative witness: `0` and `1` of `SimpleGraph.pathGraph 3` do not exhibit proper FR. -/
theorem not_hasProperFractionalRevival_pathGraph_three_zero_one :
    ¬ ((SimpleGraph.pathGraph 3).adjMatrix ℝ).HasProperFractionalRevival 0 1 := by
  rintro ⟨τ, hτ⟩
  have hA : ((SimpleGraph.pathGraph 3).adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.pathGraph 3).isSymm_adjMatrix
  have h0 : (0 : ℝ) ∈ ((SimpleGraph.pathGraph 3).adjMatrix ℝ).eigenvalueSupport 0 := by
    rw [eigenvalueSupport_adjMatrix_pathGraph_three_zero]; simp
  rw [(hτ.areParallel hA).eigenvalueSupport_eq, SimpleGraph.adjMatrix_eigenvalueSupport] at h0
  exact SimpleGraph.zero_notMem_eigenvalueSupport_pathGraph_three_one h0

/-- Negative witness: `0` and `1` of `RealWeightedGraph.weightedComplete 3 0 1` do not exhibit
proper FR. -/
theorem not_hasProperFractionalRevival_weightedComplete_three_zero_one :
    ¬ (RealWeightedGraph.weightedComplete 3 0 1).adjMatrix.HasProperFractionalRevival 0 1 := by
  rintro ⟨τ, hτ⟩
  exact RealWeightedGraph.not_areStronglyCospectral_weightedComplete_three_zero_one.2.1
    (hτ.areParallel (RealWeightedGraph.weightedComplete 3 0 1).adjMatrix_isHermitian)

/-- Explicit `3 × 3` symmetric real matrix with eigenvalues `{0, 2π, √2 π}` at vertex `0`
exhibiting non-periodic `(cos(-√2 π / 2), i sin(-√2 π / 2))`-fractional revival (hence proper
PGST) between `0` and `1`. -/
noncomputable def nonPeriodicFrMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (2 * Real.pi / 6) * ((![1, 1, -2] : Fin 3 → ℝ) i * (![1, 1, -2] : Fin 3 → ℝ) j) +
      (Real.sqrt 2 * Real.pi / 2) * ((![1, -1, 0] : Fin 3 → ℝ) i * (![1, -1, 0] : Fin 3 → ℝ) j)

/-- `nonPeriodicFrMatrix3` is real Hermitian (symmetric). -/
theorem nonPeriodicFrMatrix3_isHermitian : nonPeriodicFrMatrix3.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nonPeriodicFrMatrix3]

private lemma nonPeriodicFrMatrix3_eigs :
    nonPeriodicFrMatrix3 *ᵥ (![1, 1, 1] : Fin 3 → ℝ) = (0 : ℝ) • ![1, 1, 1] ∧
      nonPeriodicFrMatrix3 *ᵥ (![1, 1, -2] : Fin 3 → ℝ) = (2 * Real.pi) • ![1, 1, -2] ∧
      nonPeriodicFrMatrix3 *ᵥ (![1, -1, 0] : Fin 3 → ℝ) =
        (Real.sqrt 2 * Real.pi) • ![1, -1, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (funext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
     fin_cases i <;> simp [nonPeriodicFrMatrix3] <;> ring)

/-- Negative witness: vertex `0` of `nonPeriodicFrMatrix3` is not periodic. -/
theorem nonPeriodicFrMatrix3_not_isPeriodic : ¬ nonPeriodicFrMatrix3.IsPeriodic 0 := by
  rw [isPeriodic_iff_satisfiesRatioCondition nonPeriodicFrMatrix3_isHermitian]; intro hrat
  obtain ⟨q, hq⟩ := hrat _ (nonPeriodicFrMatrix3.mem_eigenvalueSupport_of_mulVec
      nonPeriodicFrMatrix3_eigs.2.1 (u := 0) (by simp))
    _ (nonPeriodicFrMatrix3.mem_eigenvalueSupport_of_mulVec
      nonPeriodicFrMatrix3_eigs.1 (u := 0) (by simp))
    _ (nonPeriodicFrMatrix3.mem_eigenvalueSupport_of_mulVec
      nonPeriodicFrMatrix3_eigs.2.2 (u := 0) (by simp))
    _ (nonPeriodicFrMatrix3.mem_eigenvalueSupport_of_mulVec
      nonPeriodicFrMatrix3_eigs.1 (u := 0) (by simp))
    (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' Real.pi_ne_zero)
  rw [show (2 * Real.pi - 0) / (Real.sqrt 2 * Real.pi - 0) = 2 / Real.sqrt 2 by
    simp only [sub_zero]; field_simp [Real.pi_ne_zero]] at hq
  have hq_ne : (q : ℝ) ≠ 0 := fun hq0 ↦ div_ne_zero two_ne_zero
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' (by rw [← hq, hq0])
  exact irrational_sqrt_two ⟨2 / q, by push_cast; rw [hq]; field_simp [hq_ne]⟩

/-- Positive witness: `nonPeriodicFrMatrix3` exhibits proper PGST (non-periodic fractional revival
with irrational angle `γ / π = -√2 / 2`) between `0` and `1`. -/
theorem nonPeriodicFrMatrix3_hasProperPGST : nonPeriodicFrMatrix3.HasProperPGST 0 1 := by
  let w1C : Fin 3 → ℂ := ![1, 1, 1]; let w2C : Fin 3 → ℂ := ![1, 1, -2]
  let w3C : Fin 3 → ℂ := ![1, -1, 0]
  have hw1 : nonPeriodicFrMatrix3.map Complex.ofRealHom *ᵥ w1C = (0 : ℂ) • w1C := by
    funext i; have hi := congrArg ((↑) : ℝ → ℂ) (congrFun nonPeriodicFrMatrix3_eigs.1 i)
    fin_cases i <;> simpa [w1C, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  have hw2 : nonPeriodicFrMatrix3.map Complex.ofRealHom *ᵥ w2C =
      ((2 * Real.pi : ℝ) : ℂ) • w2C := by
    funext i; have hi := congrArg ((↑) : ℝ → ℂ) (congrFun nonPeriodicFrMatrix3_eigs.2.1 i)
    fin_cases i <;> simpa [w2C, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  have hw3 : nonPeriodicFrMatrix3.map Complex.ofRealHom *ᵥ w3C =
      ((Real.sqrt 2 * Real.pi : ℝ) : ℂ) • w3C := by
    funext i; have hi := congrArg ((↑) : ℝ → ℂ) (congrFun nonPeriodicFrMatrix3_eigs.2.2 i)
    fin_cases i <;> simpa [w3C, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  have hq1 := (nonPeriodicFrMatrix3.quantumWalk_mulVec_eq_exp_iff_forall w1C (0 : ℂ)).mpr hw1 1
  have hq2 := (nonPeriodicFrMatrix3.quantumWalk_mulVec_eq_exp_iff_forall w2C _).mpr hw2 1
  have hq3 := (nonPeriodicFrMatrix3.quantumWalk_mulVec_eq_exp_iff_forall w3C _).mpr hw3 1
  have hu_decomp : (Pi.single (0 : Fin 3) (1 : ℂ)) =
      ((1 / 3 : ℝ) : ℂ) • w1C + ((1 / 6 : ℝ) : ℂ) • w2C + ((1 / 2 : ℝ) : ℂ) • w3C := by
    funext i; fin_cases i <;> simp [w1C, w2C, w3C] <;> norm_num
  have hexp2 : Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((1 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  let ζ : ℝ := Real.sqrt 2 * Real.pi / 2; let γ : ℝ := -(Real.sqrt 2 * Real.pi / 2)
  have hexp_ζ : Complex.exp (Complex.I * (ζ : ℂ)) =
      (Real.cos ζ : ℂ) + (Real.sin ζ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (ζ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_2ζ : Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((Real.sqrt 2 * Real.pi : ℝ) : ℂ)) =
      ((2 * Real.cos ζ ^ 2 - 1 : ℝ) : ℂ) + ((2 * Real.sin ζ * Real.cos ζ : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * ((1 : ℝ) : ℂ) * ((Real.sqrt 2 * Real.pi : ℝ) : ℂ) =
        ((2 * ζ : ℝ) : ℂ) * Complex.I by dsimp [ζ]; push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul, Real.sin_two_mul]
  have hcos_eq : Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ) =
      (1 + Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((Real.sqrt 2 * Real.pi : ℝ) : ℂ))) / 2 := by
    rw [show γ = -ζ from rfl, Real.cos_neg, hexp_ζ, hexp_2ζ]; push_cast; ring
  have hsin_eq : Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ) =
      (1 - Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((Real.sqrt 2 * Real.pi : ℝ) : ℂ))) / 2 := by
    rw [show γ = -ζ from rfl, Real.sin_neg, Complex.ofReal_neg, hexp_ζ, hexp_2ζ]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    linear_combination (by exact_mod_cast Real.cos_sq_add_sin_sq ζ :
      (Real.cos ζ : ℂ) ^ 2 + (Real.sin ζ : ℂ) ^ 2 = 1) -
      (Real.sin ζ : ℂ) ^ 2 * (Complex.I_mul_I : Complex.I * Complex.I = -1)
  have hfr_vec : nonPeriodicFrMatrix3.quantumWalk 1 *ᵥ Pi.single 0 1 =
      (Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ)) • Pi.single 0 1 +
        (Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)) • Pi.single 1 1 := by
    have hq2' : nonPeriodicFrMatrix3.quantumWalk 1 *ᵥ w2C = w2C := by rw [hq2, hexp2, one_smul]
    rw [hu_decomp, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hq1, hq2', hq3]
    funext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      w1C, w2C, w3C, Complex.exp_zero, Fin.isValue, mul_zero] <;>
      [rw [hcos_eq]; rw [hsin_eq]; skip] <;> push_cast <;> ring
  have hfr := (hasFractionalRevivalWithAt_def nonPeriodicFrMatrix3 0 1 _ _ _).mpr
    ⟨by decide, one_pos, norm_fr_cos_sin ζ γ, hfr_vec⟩
  have hirr : Irrational (γ / Real.pi) := by
    have hmul : Irrational ((((-1 / 2 : ℚ) : ℝ)) * Real.sqrt 2) := by
      simpa using irrational_sqrt_two.ratCast_mul (show (-1 / 2 : ℚ) ≠ 0 by norm_num)
    rwa [show (((-1 / 2 : ℚ) : ℝ)) * Real.sqrt 2 = γ / Real.pi by
      dsimp [γ]; push_cast; field_simp [Real.pi_ne_zero]] at hmul
  exact ⟨hfr.hasPrettyGoodStateTransfer_of_irrational_div_pi nonPeriodicFrMatrix3_isHermitian hirr,
    nonPeriodicFrMatrix3_not_isPeriodic⟩

end ConcreteWitnesses

end Matrix

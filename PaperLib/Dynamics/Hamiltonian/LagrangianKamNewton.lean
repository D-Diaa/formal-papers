module

public import PaperLib.Dynamics.Hamiltonian.KamTorusIdentities

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Direct Lagrangian-Graph KAM Newton Iteration and Quadratic Convergence

This module implements the single Newton step (`kam_newton_step`) and quadratic convergence
iteration (`kam_newton_converge`) for the direct Lagrangian-graph KAM scheme on complex strips
`complexStrip ι s`, building on the symplectic and vanishing-mean identities in
`PaperLib.Dynamics.Hamiltonian.KamTorusIdentities`.
-/

@[expose] public section

namespace Dynamics

noncomputable section

open Complex Filter Set Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### Part 1 — Single direct Lagrangian-graph KAM Newton step -/

section KamNewtonStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Exponent of `1 / σ` appearing in a single direct Lagrangian-graph KAM Newton step. -/
def kamStepExp (τ : ℝ) (d : ℕ) : ℕ :=
  4 * (Nat.ceil τ + d) + 1

/-- The Newton step exponent is strictly positive. -/
@[simp]
lemma kamStepExp_pos (τ : ℝ) (d : ℕ) : 0 < kamStepExp τ d := by
  unfold kamStepExp; omega

/-- Multiplicative constant appearing in a single direct Lagrangian-graph KAM Newton step. -/
def kamStepConst (γ τ : ℝ) (d : ℕ) (derivBound κ : ℝ) : ℝ :=
  70000 * (2 : ℝ) ^ (Nat.ceil τ + d) * (d : ℝ) ^ 6 * derivBound ^ 5 * κ ^ 2 *
    (homologicalConst γ τ d) ^ 4

private lemma one_le_kamStepConst {γ τ derivBound κ : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hL : 1 ≤ derivBound) (hκ : 1 ≤ κ) :
    1 ≤ kamStepConst γ τ d derivBound κ := by
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil τ + d) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 6 := one_le_pow₀ hd_r
  have h3 : (1 : ℝ) ≤ derivBound ^ 5 := one_le_pow₀ hL
  have h4 : (1 : ℝ) ≤ κ ^ 2 := one_le_pow₀ hκ
  have h5 : (1 : ℝ) ≤ (homologicalConst γ τ d) ^ 4 := one_le_pow₀ (one_le_homologicalConst γ τ d)
  have hall := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2)
      (one_le_mul_of_one_le_of_one_le h3 h4)) h5
  unfold kamStepConst
  linarith

private lemma solve_homological_vec (P : KamEnv ι) {s σ M : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσs : σ < s) (hM : 0 ≤ M)
    {g : (ι → ℂ) → (ι → ℂ)}
    (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_real : IsRealVecOnReal g)
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M)
    (hg0 : ∀ i : ι, stripFourierCoeff (fun z ↦ g z i) 0 = 0) :
    let w : (ι → ℂ) → (ι → ℂ) := fun z i ↦ stripHomologicalSol P.ω (fun y ↦ g y i) z
    DifferentiableOn ℂ w (complexStrip ι (s - σ)) ∧
    IsTwoPiPeriodicOnC w (complexStrip ι (s - σ)) ∧
    IsRealVecOnReal w ∧
    (∀ z ∈ complexStrip ι (s - σ),
      ‖w z‖ ≤ homologicalConst P.γ P.τ (Fintype.card ι) *
        (1 / σ) ^ (Nat.ceil P.τ + Fintype.card ι) * M) ∧
    (∀ z ∈ complexStrip ι (s - σ), fderiv ℂ w z (ofRealVec P.ω) = g z) := by
  intro w
  have hspec : ∀ i : ι,
      AnalyticOnNhd ℂ (fun z ↦ w z i) (complexStrip ι (s - σ)) ∧
      IsTwoPiPeriodicOnC (fun z ↦ w z i) (complexStrip ι (s - σ)) ∧
      (∀ z ∈ complexStrip ι (s - σ),
        ‖w z i‖ ≤ P.γ⁻¹ * M * (2 * P.τ / (Real.exp 1 * σ)) ^ P.τ *
          (1 + 4 / σ) ^ Fintype.card ι) ∧
      (∀ z ∈ complexStrip ι (s - σ), fderiv ℂ (fun y ↦ w y i) z (ofRealVec P.ω) = g z i) ∧
      stripFourierCoeff (fun z ↦ w z i) 0 = 0 ∧
      (IsRealOnReal (fun z ↦ g z i) → IsRealOnReal (fun z ↦ w z i)) := fun i ↦
    stripHomologicalSol_spec P.hω hσ hσs hM
      ((differentiableOn_pi.mp hg_diff) i)
      (fun z hz k ↦ congrFun (hg_per z hz k) i)
      (fun z hz ↦ (norm_le_pi_norm (g z) i).trans (hg_bd z hz))
      (hg0 i)
  have hw_diff : DifferentiableOn ℂ w (complexStrip ι (s - σ)) :=
    differentiableOn_pi.mpr fun i ↦ (hspec i).1.differentiableOn
  have hw_per : IsTwoPiPeriodicOnC w (complexStrip ι (s - σ)) := fun z hz k ↦
    funext fun i ↦ (hspec i).2.1 z hz k
  have hw_real : IsRealVecOnReal w := fun i ↦ (hspec i).2.2.2.2.2 (hg_real i)
  have hnat := homological_bound_nat_pow P.hω.1 P.hω.2.1 hσ hσ1 hM (d := Fintype.card ι)
  have hw_bd : ∀ z ∈ complexStrip ι (s - σ),
      ‖w z‖ ≤ homologicalConst P.γ P.τ (Fintype.card ι) *
        (1 / σ) ^ (Nat.ceil P.τ + Fintype.card ι) * M := by
    intro z hz
    have hCh := homologicalConst_pos P.γ P.τ (Fintype.card ι)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    exact ((hspec i).2.2.1 z hz).trans hnat
  have hw_dir : ∀ z ∈ complexStrip ι (s - σ), fderiv ℂ w z (ofRealVec P.ω) = g z := by
    intro z hz
    have hw_at : DifferentiableAt ℂ w z :=
      (hw_diff z hz).differentiableAt ((isOpen_complexStrip (s - σ)).mem_nhds hz)
    ext i
    have hpi := fderiv_apply hw_at i
    have hev : fderiv ℂ w z (ofRealVec P.ω) i = fderiv ℂ (fun y ↦ w y i) z (ofRealVec P.ω) := by
      rw [hpi]; rfl
    rw [hev]
    exact (hspec i).2.2.2.1 z hz
  exact ⟨hw_diff, hw_per, hw_real, hw_bd, hw_dir⟩

omit [Nonempty ι] in
private lemma kam_step_algebra_E₂
    {A B Ainv H_tt H_ti H_it H_ii JE1 JE2 Ω dA dB : Matrix ι ι ℂ}
    {E1 E2 η ξ G R : ι → ℂ}
    (hA_mul : A * Ainv = 1)
    (hHit : H_itᵀ = H_ti) (hHii : H_iiᵀ = H_ii)
    (hΩ : Ω = Aᵀ * B - Bᵀ * A)
    (hdA : dA = H_it * A + H_ii * B + JE1)
    (hdB : dB = -(H_tt * A + H_ti * B) + JE2)
    (hR : R = -(Aᵀ *ᵥ E2 - Bᵀ *ᵥ E1))
    (hG : G = (Ainv * H_ii * Ainvᵀ) *ᵥ η - Ainv *ᵥ E1) :
    E2 + (dB *ᵥ ξ + B *ᵥ G) + (-(Ainvᵀ * dAᵀ * Ainvᵀ) *ᵥ η + Ainvᵀ *ᵥ R) +
        (H_tt *ᵥ (A *ᵥ ξ) + H_ti *ᵥ (B *ᵥ ξ + Ainvᵀ *ᵥ η)) =
      JE2 *ᵥ ξ - (Ainvᵀ * JE1ᵀ * Ainvᵀ) *ᵥ η + (Ainvᵀ * Ω) *ᵥ G := by
  have hAinvT_AT : Ainvᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, hA_mul, Matrix.transpose_one]
  have hAinvT_BT : Ainvᵀ * Bᵀ = B * Ainv - Ainvᵀ * Ω * Ainv := by
    have h1 : Ainvᵀ * Ω * Ainv = B * Ainv - Ainvᵀ * Bᵀ := by
      rw [hΩ, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Ainvᵀ Aᵀ B,
        hAinvT_AT, Matrix.one_mul, Matrix.mul_assoc Ainvᵀ (Bᵀ * A) Ainv,
        Matrix.mul_assoc Bᵀ A Ainv, hA_mul, Matrix.mul_one]
    rw [h1]
    abel_nf
  have hS_η : (Ainv * H_ii * Ainvᵀ) *ᵥ η = G + Ainv *ᵥ E1 := by
    rw [hG]; abel
  have hdAT : Ainvᵀ * dAᵀ * Ainvᵀ =
      H_ti * Ainvᵀ + Ainvᵀ * Bᵀ * H_ii * Ainvᵀ + Ainvᵀ * JE1ᵀ * Ainvᵀ := by
    rw [hdA, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, hHit, hHii]
    calc
      Ainvᵀ * (Aᵀ * H_ti + Bᵀ * H_ii + JE1ᵀ) * Ainvᵀ
          = (Ainvᵀ * Aᵀ) * H_ti * Ainvᵀ + Ainvᵀ * Bᵀ * H_ii * Ainvᵀ +
              Ainvᵀ * JE1ᵀ * Ainvᵀ := by noncomm_ring
      _ = H_ti * Ainvᵀ + Ainvᵀ * Bᵀ * H_ii * Ainvᵀ + Ainvᵀ * JE1ᵀ * Ainvᵀ := by
            rw [hAinvT_AT, Matrix.one_mul]
  have hmid : (Ainvᵀ * Bᵀ * H_ii * Ainvᵀ) *ᵥ η =
      B *ᵥ G + (Ainvᵀ * Bᵀ) *ᵥ E1 - (Ainvᵀ * Ω) *ᵥ G := by
    have hsplit : Ainvᵀ * Bᵀ * H_ii * Ainvᵀ =
        B * (Ainv * H_ii * Ainvᵀ) - (Ainvᵀ * Ω) * (Ainv * H_ii * Ainvᵀ) := by
      rw [hAinvT_BT]
      noncomm_ring
    rw [hsplit, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec η B,
      ← Matrix.mulVec_mulVec η (Ainvᵀ * Ω), hS_η,
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hE1 : (B * Ainv) *ᵥ E1 - (Ainvᵀ * Ω * Ainv) *ᵥ E1 = (Ainvᵀ * Bᵀ) *ᵥ E1 := by
      rw [← Matrix.sub_mulVec, ← hAinvT_BT]
    rw [← hE1]
    abel
  have hAinvT_R : Ainvᵀ *ᵥ R = -E2 + (Ainvᵀ * Bᵀ) *ᵥ E1 := by
    rw [hR, Matrix.mulVec_neg, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hAinvT_AT, Matrix.one_mulVec]
    abel
  have hdB_ξ : dB *ᵥ ξ = -(H_tt *ᵥ (A *ᵥ ξ)) - H_ti *ᵥ (B *ᵥ ξ) + JE2 *ᵥ ξ := by
    rw [hdB, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    abel
  have hterm3 : -(Ainvᵀ * dAᵀ * Ainvᵀ) *ᵥ η =
      -(H_ti *ᵥ (Ainvᵀ *ᵥ η)) - (B *ᵥ G + (Ainvᵀ * Bᵀ) *ᵥ E1 - (Ainvᵀ * Ω) *ᵥ G) -
        (Ainvᵀ * JE1ᵀ * Ainvᵀ) *ᵥ η := by
    rw [hdAT, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hmid,
      ← Matrix.mulVec_mulVec]
    abel
  rw [hdB_ξ, hterm3, hAinvT_R, Matrix.mulVec_add]
  abel

private lemma fderiv_AinvT_dir {P : KamEnv ι} (T : TorusApprox P)
    {z : ι → ℂ} (hz : z ∈ complexStrip ι T.s) :
    fderiv ℂ (fun w ↦ (Ring.inverse (T.A w))ᵀ) z (ofRealVec P.ω) =
      -((Ring.inverse (T.A z))ᵀ * (fderiv ℂ T.A z (ofRealVec P.ω))ᵀ *
        (Ring.inverse (T.A z))ᵀ) := by
  have hopen := isOpen_complexStrip (ι := ι) T.s
  have hA_at : DifferentiableAt ℂ T.A z := (T.diff_A z hz).differentiableAt (hopen.mem_nhds hz)
  have hAinv_at : DifferentiableAt ℂ (fun w ↦ Ring.inverse (T.A w)) z :=
    (T.diff_Ainv z hz).differentiableAt (hopen.mem_nhds hz)
  rw [fderiv_mat_transpose_apply hAinv_at,
    fderiv_comp_ringInverse_apply hA_at (T.isUnit_A hz)]
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_assoc]

omit [DecidableEq ι] [Nonempty ι] in
private lemma isRealVec_mulVec_const {M : Matrix ι ι ℂ} {v : ι → ℂ}
    (hM : IsRealMatrix M) (hv : ∀ i, (v i).im = 0) :
    ∀ i, ((M *ᵥ v) i).im = 0 := by
  intro i
  simp only [Matrix.mulVec, dotProduct, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Complex.mul_im, hM i j, hv j]
  ring

private lemma kam_step_unit_le {K_exp d N : ℕ} {L_H κ C_h invσ : ℝ}
    (hd1 : (1 : ℝ) ≤ d) (hL1 : 1 ≤ L_H) (hκ1 : 1 ≤ κ) (hCh1 : 1 ≤ C_h) (h1σ : 1 ≤ invσ)
    (a b c1 c2 c3 e1 : ℕ) (ha : a ≤ 1) (hb : b ≤ 6) (hc1 : c1 ≤ 5) (hc2 : c2 ≤ 2)
    (hc3 : c3 ≤ 4) (he1 : e1 ≤ N) :
    (2 : ℝ) ^ (a * K_exp) * (d : ℝ) ^ b * L_H ^ c1 * κ ^ c2 * C_h ^ c3 * invσ ^ e1 ≤
      (2 : ℝ) ^ K_exp * (d : ℝ) ^ 6 * L_H ^ 5 * κ ^ 2 * C_h ^ 4 * invσ ^ N := by
  have m1 := mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith : a * K_exp ≤ K_exp))
    (pow_le_pow_right₀ hd1 hb) (by positivity) (by positivity)
  have m2 := mul_le_mul m1 (pow_le_pow_right₀ hL1 hc1) (by positivity) (by positivity)
  have m3 := mul_le_mul m2 (pow_le_pow_right₀ hκ1 hc2) (by positivity) (by positivity)
  have m4 := mul_le_mul m3 (pow_le_pow_right₀ hCh1 hc3) (by positivity) (by positivity)
  exact mul_le_mul m4 (pow_le_pow_right₀ h1σ he1) (by positivity) (by positivity)

omit [Nonempty ι] in
private lemma kam_step_jexi_le {K_exp d N : ℕ} {L_H κ C_h invσ e : ℝ}
    (hd1 : (1 : ℝ) ≤ d) (hL1 : 1 ≤ L_H) (hκ1 : 1 ≤ κ) (hCh1 : 1 ≤ C_h) (h1σ : 1 ≤ invσ)
    (hN : 2 * K_exp + 1 ≤ N) (he : 0 ≤ e)
    {JE : Matrix ι ι ℂ} {ξ : ι → ℂ} (hJE : ‖JE‖ ≤ invσ * e)
    (hξ : ‖ξ‖ ≤ 126 * (d : ℝ) ^ 3 * L_H ^ 2 * κ * C_h ^ 2 * invσ ^ (2 * K_exp) * e) :
    ‖JE *ᵥ ξ‖ ≤ 126 * ((2 : ℝ) ^ K_exp * (d : ℝ) ^ 6 * L_H ^ 5 * κ ^ 2 * C_h ^ 4 *
      invσ ^ N) * e ^ 2 := by
  have hmul : ‖JE *ᵥ ξ‖ ≤ 126 * ((2 : ℝ) ^ (0 * K_exp) * (d : ℝ) ^ 3 * L_H ^ 2 * κ ^ 1 *
      C_h ^ 2 * invσ ^ (2 * K_exp + 1)) * e ^ 2 := by
    calc
      ‖JE *ᵥ ξ‖ ≤ ‖JE‖ * ‖ξ‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ (invσ * e) * (126 * (d : ℝ) ^ 3 * L_H ^ 2 * κ * C_h ^ 2 * invσ ^ (2 * K_exp) * e) :=
        mul_le_mul hJE hξ (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ, pow_one, zero_mul, pow_zero, one_mul]; ring
  have hb := kam_step_unit_le (K_exp := K_exp) (N := N) hd1 hL1 hκ1 hCh1 h1σ
    0 3 2 1 2 (2 * K_exp + 1) (by omega) (by omega) (by omega) (by omega) (by omega) hN
  exact hmul.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (sq_nonneg _))

private lemma kam_step_taylor_le {K_exp d N : ℕ} {L_H κ C_h invσ e : ℝ}
    (hd1 : (1 : ℝ) ≤ d) (hL1 : 1 ≤ L_H) (hκ1 : 1 ≤ κ) (hCh1 : 1 ≤ C_h) (h1σ : 1 ≤ invσ)
    (hN : 4 * K_exp ≤ N) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 252 * (d : ℝ) ^ 3 * L_H ^ 2 * κ * C_h ^ 2 * invσ ^ (2 * K_exp) * e) :
    L_H * r ^ 2 ≤ 63504 * ((2 : ℝ) ^ K_exp * (d : ℝ) ^ 6 * L_H ^ 5 * κ ^ 2 * C_h ^ 4 *
      invσ ^ N) * e ^ 2 := by
  have hp : (invσ ^ (2 * K_exp)) ^ 2 = invσ ^ (4 * K_exp) := by
    rw [← pow_mul]; congr 1; ring
  have hsq : L_H * r ^ 2 ≤ 63504 * ((2 : ℝ) ^ (0 * K_exp) * (d : ℝ) ^ 6 * L_H ^ 5 * κ ^ 2 *
      C_h ^ 4 * invσ ^ (4 * K_exp)) * e ^ 2 := by
    calc
      L_H * r ^ 2 ≤ L_H * (252 * (d : ℝ) ^ 3 * L_H ^ 2 * κ * C_h ^ 2 *
            invσ ^ (2 * K_exp) * e) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr 2) (by positivity)
      _ = 63504 * ((d : ℝ) ^ 6 * L_H ^ 5 * κ ^ 2 * C_h ^ 4 *
            (invσ ^ (2 * K_exp)) ^ 2) * e ^ 2 := by ring
      _ = _ := by rw [hp, zero_mul, pow_zero, one_mul]
  have hb := kam_step_unit_le (K_exp := K_exp) (N := N) hd1 hL1 hκ1 hCh1 h1σ
    0 6 5 2 4 (4 * K_exp) (by omega) (by omega) (by omega) (by omega) (by omega) hN
  exact hsq.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (sq_nonneg _))

private lemma kam_step_res_E₁ {P : KamEnv ι} (T : TorusApprox P) {σ : ℝ}
    (hσ : 0 < σ) (h3σ : 3 * σ < T.s) {η G ξ : (ι → ℂ) → (ι → ℂ)}
    (hG_def : ∀ z, G z = T.S z *ᵥ η z - Ring.inverse (T.A z) *ᵥ T.E₁ z)
    (hξ_diff : DifferentiableOn ℂ ξ (complexStrip ι (T.s - 2 * σ)))
    (hξ_dir : ∀ z ∈ complexStrip ι (T.s - 2 * σ), fderiv ℂ ξ z (ofRealVec P.ω) = G z)
    (hξ_bd : ∀ z ∈ complexStrip ι (T.s - 2 * σ),
      ‖ξ z‖ ≤ 126 * (Fintype.card ι : ℝ) ^ 3 * P.derivBound ^ 2 * P.κ *
        (homologicalConst P.γ P.τ (Fintype.card ι)) ^ 2 *
        (1 / σ) ^ (2 * (Nat.ceil P.τ + Fintype.card ι)) * T.e)
    (hΔu_diff : DifferentiableOn ℂ (fun z ↦ T.A z *ᵥ ξ z) (complexStrip ι (T.s - 2 * σ)))
    (hΔu_bd : ∀ z ∈ complexStrip ι (T.s - 2 * σ),
      ‖T.A z *ᵥ ξ z‖ ≤ 252 * (Fintype.card ι : ℝ) ^ 3 * P.derivBound ^ 2 * P.κ *
        (homologicalConst P.γ P.τ (Fintype.card ι)) ^ 2 *
        (1 / σ) ^ (2 * (Nat.ceil P.τ + Fintype.card ι)) * T.e)
    (hΔv_bd : ∀ z ∈ complexStrip ι (T.s - 2 * σ),
      ‖T.B z *ᵥ ξ z + (Ring.inverse (T.A z))ᵀ *ᵥ η z‖ ≤
        252 * (Fintype.card ι : ℝ) ^ 3 * P.derivBound ^ 2 * P.κ *
        (homologicalConst P.γ P.τ (Fintype.card ι)) ^ 2 *
        (1 / σ) ^ (2 * (Nat.ceil P.τ + Fintype.card ι)) * T.e)
    (hmem_q : ∀ z ∈ complexStrip ι (T.s - 3 * σ),
      (z + (T.u z + T.A z *ᵥ ξ z),
        ofRealVec P.y₀ + (T.v z + (T.B z *ᵥ ξ z + (Ring.inverse (T.A z))ᵀ *ᵥ η z))) ∈ P.U1)
    (hJE1_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ), ‖jac T.E₁ z‖ ≤ (1 / σ) * T.e) :
    ∀ z ∈ complexStrip ι (T.s - 3 * σ),
      ‖fderiv ℂ (fun w ↦ T.u w + T.A w *ᵥ ξ w) z (ofRealVec P.ω) + ofRealVec P.ω -
        gradAction P.H (z + (T.u z + T.A z *ᵥ ξ z),
          ofRealVec P.y₀ + (T.v z + (T.B z *ᵥ ξ z + (Ring.inverse (T.A z))ᵀ *ᵥ η z)))‖ ≤
        kamStepConst P.γ P.τ (Fintype.card ι) P.derivBound P.κ *
          (1 / σ) ^ kamStepExp P.τ (Fintype.card ι) * T.e ^ 2 := by
  set d : ℕ := Fintype.card ι
  set K_exp : ℕ := Nat.ceil P.τ + d
  set N : ℕ := kamStepExp P.τ d
  set C_h : ℝ := homologicalConst P.γ P.τ d
  set L_H : ℝ := P.derivBound
  set U_unit : ℝ := (2 : ℝ) ^ K_exp * (d : ℝ) ^ 6 * L_H ^ 5 * P.κ ^ 2 * C_h ^ 4 * (1 / σ) ^ N
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have h1σ : 1 ≤ 1 / σ := by rw [le_div_iff₀ hσ, one_mul]; linarith [T.hs_le, P.hs₁_le]
  have hCh1 : 1 ≤ C_h := one_le_homologicalConst P.γ P.τ d
  have hC_eq : kamStepConst P.γ P.τ d L_H P.κ * (1 / σ) ^ N = 70000 * U_unit := by
    simp only [kamStepConst, U_unit, K_exp, d, C_h]; ring
  intro z hz
  have hzs : z ∈ complexStrip ι T.s := complexStrip_mono (by linarith) hz
  have hz2 : z ∈ complexStrip ι (T.s - 2 * σ) := complexStrip_mono (by linarith) hz
  have hopen2 := isOpen_complexStrip (ι := ι) (T.s - 2 * σ)
  have hopenS := isOpen_complexStrip (ι := ι) T.s
  have hu_at : DifferentiableAt ℂ T.u z := (T.hu_diff z hzs).differentiableAt (hopenS.mem_nhds hzs)
  have hΔu_at : DifferentiableAt ℂ (fun w ↦ T.A w *ᵥ ξ w) z :=
    (hΔu_diff z hz2).differentiableAt (hopen2.mem_nhds hz2)
  have hA_at : DifferentiableAt ℂ T.A z := (T.diff_A z hzs).differentiableAt (hopenS.mem_nhds hzs)
  have hξ_at : DifferentiableAt ℂ ξ z := (hξ_diff z hz2).differentiableAt (hopen2.mem_nhds hz2)
  let Δu : (ι → ℂ) → (ι → ℂ) := fun w ↦ T.A w *ᵥ ξ w
  let Δv : (ι → ℂ) → (ι → ℂ) := fun w ↦ T.B w *ᵥ ξ w + (Ring.inverse (T.A w))ᵀ *ᵥ η w
  let p := T.K z
  let q := (z + (T.u z + Δu z), ofRealVec P.y₀ + (T.v z + Δv z))
  let T₁ := gradAction P.H q - gradAction P.H p -
    (hessIT P.H p *ᵥ Δu z + hessII P.H p *ᵥ Δv z)
  have hqp : q - p = (Δu z, Δv z) := by
    simp only [q, p, TorusApprox.K_def, Prod.mk_sub_mk]
    exact Prod.ext (by abel_nf) (by abel_nf)
  have hfd_add : fderiv ℂ (fun w ↦ T.u w + Δu w) z (ofRealVec P.ω) =
      fderiv ℂ T.u z (ofRealVec P.ω) + fderiv ℂ Δu z (ofRealVec P.ω) := by
    rw [(hu_at.hasFDerivAt.fun_add hΔu_at.hasFDerivAt).fderiv, add_apply]
  have hfd_Δu : fderiv ℂ Δu z (ofRealVec P.ω) =
      hessIT P.H p *ᵥ Δu z + hessII P.H p *ᵥ Δv z + jac T.E₁ z *ᵥ ξ z - T.E₁ z := by
    change fderiv ℂ (fun w ↦ T.A w *ᵥ ξ w) z (ofRealVec P.ω) = _
    rw [fderiv_mat_mulVec_apply hA_at hξ_at, (kam_identity_one T hzs).1, hξ_dir z hz2]
    have hAG : T.A z *ᵥ G z =
        hessII P.H p *ᵥ ((Ring.inverse (T.A z))ᵀ *ᵥ η z) - T.E₁ z := by
      rw [hG_def z, TorusApprox.S_def, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h1 : T.A z * (Ring.inverse (T.A z) * hessII P.H p * (Ring.inverse (T.A z))ᵀ) =
          hessII P.H p * (Ring.inverse (T.A z))ᵀ := by
        rw [← Matrix.mul_assoc (T.A z) (Ring.inverse (T.A z) * hessII P.H p),
          ← Matrix.mul_assoc (T.A z) (Ring.inverse (T.A z)),
          Ring.mul_inverse_cancel _ (T.isUnit_A hzs), Matrix.one_mul]
      rw [h1, Ring.mul_inverse_cancel _ (T.isUnit_A hzs), Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [hAG]
    simp only [Δu, Δv, p, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel_nf
  have hres : fderiv ℂ (fun w ↦ T.u w + Δu w) z (ofRealVec P.ω) + ofRealVec P.ω -
      gradAction P.H q = jac T.E₁ z *ᵥ ξ z - T₁ := by
    rw [hfd_add, hfd_Δu]; simp only [T₁, TorusApprox.E₁_def, p]; abel_nf
  rw [hres]
  have h1 := kam_step_jexi_le (K_exp := K_exp) (N := N) hd1 P.hderivBound P.hκ_ge hCh1 h1σ
    (by simp only [N, kamStepExp, K_exp]; omega) T.he_nonneg (hJE1_bd z hz) (hξ_bd z hz2)
  have h2 : ‖T₁‖ ≤ 63504 * U_unit * T.e ^ 2 := by
    have htay : ‖T₁‖ ≤ L_H * ‖q - p‖ ^ 2 := by
      have h := P.htay_act p (T.mem_U1 hzs) q (hmem_q z hz)
      have hq1 : q.1 - p.1 = Δu z := by simpa using congrArg Prod.fst hqp
      have hq2 : q.2 - p.2 = Δv z := by simpa using congrArg Prod.snd hqp
      rw [hq1, hq2] at h; exact h
    refine htay.trans (kam_step_taylor_le (K_exp := K_exp) (N := N) hd1 P.hderivBound P.hκ_ge hCh1
      h1σ (by simp only [N, kamStepExp, K_exp]; omega) (norm_nonneg _) ?_)
    rw [hqp, Prod.norm_def]; exact max_le (hΔu_bd z hz2) (hΔv_bd z hz2)
  have hL0 : 0 ≤ L_H := by linarith [P.hderivBound]
  have hκ0 : 0 ≤ P.κ := by linarith [P.hκ_ge]
  have hCh0 : 0 ≤ C_h := by linarith [hCh1]
  have hU0 : 0 ≤ U_unit * T.e ^ 2 := by positivity
  rw [hC_eq]
  exact (norm_sub_le _ _).trans (by linarith)

private lemma kam_step_res_E₂ {P : KamEnv ι} (T : TorusApprox P) {σ : ℝ}
    (hσ : 0 < σ) (h3σ : 3 * σ < T.s) {η G ξ : (ι → ℂ) → (ι → ℂ)}
    (hG_def : ∀ z, G z = T.S z *ᵥ η z - Ring.inverse (T.A z) *ᵥ T.E₁ z)
    (hη_diff : DifferentiableOn ℂ η (complexStrip ι (T.s - σ)))
    (hη_dir : ∀ z ∈ complexStrip ι (T.s - σ),
      fderiv ℂ η z (ofRealVec P.ω) = -((T.A z)ᵀ *ᵥ T.E₂ z - (T.B z)ᵀ *ᵥ T.E₁ z))
    (hη_bd : ∀ z ∈ complexStrip ι (T.s - σ),
      ‖η z‖ ≤ 31 * (Fintype.card ι : ℝ) ^ 2 * P.derivBound * P.κ *
        homologicalConst P.γ P.τ (Fintype.card ι) *
        (1 / σ) ^ (Nat.ceil P.τ + Fintype.card ι) * T.e)
    (hG_bd : ∀ z ∈ complexStrip ι (T.s - σ),
      ‖G z‖ ≤ 126 * (Fintype.card ι : ℝ) ^ 3 * P.derivBound ^ 2 * P.κ *
        homologicalConst P.γ P.τ (Fintype.card ι) *
        (1 / σ) ^ (Nat.ceil P.τ + Fintype.card ι) * T.e)
    (hξ_diff : DifferentiableOn ℂ ξ (complexStrip ι (T.s - 2 * σ)))
    (hξ_dir : ∀ z ∈ complexStrip ι (T.s - 2 * σ), fderiv ℂ ξ z (ofRealVec P.ω) = G z)
    (hξ_bd : ∀ z ∈ complexStrip ι (T.s - 2 * σ),
      ‖ξ z‖ ≤ 126 * (Fintype.card ι : ℝ) ^ 3 * P.derivBound ^ 2 * P.κ *
        (homologicalConst P.γ P.τ (Fintype.card ι)) ^ 2 *
        (1 / σ) ^ (2 * (Nat.ceil P.τ + Fintype.card ι)) * T.e)
    (hΔv_diff : DifferentiableOn ℂ (fun w ↦ T.B w *ᵥ ξ w + (Ring.inverse (T.A w))ᵀ *ᵥ η w)
      (complexStrip ι (T.s - 2 * σ)))
    (hΔu_bd : ∀ z ∈ complexStrip ι (T.s - 2 * σ),
      ‖T.A z *ᵥ ξ z‖ ≤ 252 * (Fintype.card ι : ℝ) ^ 3 * P.derivBound ^ 2 * P.κ *
        (homologicalConst P.γ P.τ (Fintype.card ι)) ^ 2 *
        (1 / σ) ^ (2 * (Nat.ceil P.τ + Fintype.card ι)) * T.e)
    (hΔv_bd : ∀ z ∈ complexStrip ι (T.s - 2 * σ),
      ‖T.B z *ᵥ ξ z + (Ring.inverse (T.A z))ᵀ *ᵥ η z‖ ≤
        252 * (Fintype.card ι : ℝ) ^ 3 * P.derivBound ^ 2 * P.κ *
        (homologicalConst P.γ P.τ (Fintype.card ι)) ^ 2 *
        (1 / σ) ^ (2 * (Nat.ceil P.τ + Fintype.card ι)) * T.e)
    (hmem_q : ∀ z ∈ complexStrip ι (T.s - 3 * σ),
      (z + (T.u z + T.A z *ᵥ ξ z),
        ofRealVec P.y₀ + (T.v z + (T.B z *ᵥ ξ z + (Ring.inverse (T.A z))ᵀ *ᵥ η z))) ∈ P.U1)
    (hJE1_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ), ‖jac T.E₁ z‖ ≤ (1 / σ) * T.e)
    (hJE2_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ), ‖jac T.E₂ z‖ ≤ (1 / σ) * T.e) :
    ∀ z ∈ complexStrip ι (T.s - 3 * σ),
      ‖fderiv ℂ (fun w ↦ T.v w + (T.B w *ᵥ ξ w + (Ring.inverse (T.A w))ᵀ *ᵥ η w)) z
          (ofRealVec P.ω) +
        gradTheta P.H (z + (T.u z + T.A z *ᵥ ξ z),
          ofRealVec P.y₀ + (T.v z + (T.B z *ᵥ ξ z + (Ring.inverse (T.A z))ᵀ *ᵥ η z)))‖ ≤
        kamStepConst P.γ P.τ (Fintype.card ι) P.derivBound P.κ *
          (1 / σ) ^ kamStepExp P.τ (Fintype.card ι) * T.e ^ 2 := by
  set d : ℕ := Fintype.card ι
  set K_exp : ℕ := Nat.ceil P.τ + d
  set N : ℕ := kamStepExp P.τ d
  set C_h : ℝ := homologicalConst P.γ P.τ d
  set L_H : ℝ := P.derivBound
  set U_unit : ℝ := (2 : ℝ) ^ K_exp * (d : ℝ) ^ 6 * L_H ^ 5 * P.κ ^ 2 * C_h ^ 4 * (1 / σ) ^ N
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have h1σ : 1 ≤ 1 / σ := by rw [le_div_iff₀ hσ, one_mul]; linarith [T.hs_le, P.hs₁_le]
  have hCh1 : 1 ≤ C_h := one_le_homologicalConst P.γ P.τ d
  have hL0 : 0 ≤ L_H := by linarith [P.hderivBound]
  have hκ0 : 0 ≤ P.κ := by linarith [P.hκ_ge]
  have hCh0 : 0 ≤ C_h := by linarith [hCh1]
  have he0 : 0 ≤ T.e := T.he_nonneg
  have hC_eq : kamStepConst P.γ P.τ d L_H P.κ * (1 / σ) ^ N = 70000 * U_unit := by
    simp only [kamStepConst, U_unit, K_exp, d, C_h]; ring
  have hsub21 : complexStrip ι (T.s - 2 * σ) ⊆ complexStrip ι (T.s - σ) :=
    complexStrip_mono (by linarith)
  have hsub2 : complexStrip ι (T.s - 2 * σ) ⊆ complexStrip ι T.s := complexStrip_mono (by linarith)
  intro z hz
  have hzs : z ∈ complexStrip ι T.s := complexStrip_mono (by linarith) hz
  have hz1 : z ∈ complexStrip ι (T.s - σ) := complexStrip_mono (by linarith) hz
  have hz2 : z ∈ complexStrip ι (T.s - 2 * σ) := complexStrip_mono (by linarith) hz
  have hopen1 := isOpen_complexStrip (ι := ι) (T.s - σ)
  have hopen2 := isOpen_complexStrip (ι := ι) (T.s - 2 * σ)
  have hopenS := isOpen_complexStrip (ι := ι) T.s
  have hv_at : DifferentiableAt ℂ T.v z := (T.hv_diff z hzs).differentiableAt (hopenS.mem_nhds hzs)
  have hB_at : DifferentiableAt ℂ T.B z := (T.diff_B z hzs).differentiableAt (hopenS.mem_nhds hzs)
  have hξ_at : DifferentiableAt ℂ ξ z := (hξ_diff z hz2).differentiableAt (hopen2.mem_nhds hz2)
  have hAinvT_at : DifferentiableAt ℂ (fun w ↦ (Ring.inverse (T.A w))ᵀ) z :=
    (T.diff_AinvT z hzs).differentiableAt (hopenS.mem_nhds hzs)
  have hη_at : DifferentiableAt ℂ η z := (hη_diff z hz1).differentiableAt (hopen1.mem_nhds hz1)
  let Δu : (ι → ℂ) → (ι → ℂ) := fun w ↦ T.A w *ᵥ ξ w
  let Δv : (ι → ℂ) → (ι → ℂ) := fun w ↦ T.B w *ᵥ ξ w + (Ring.inverse (T.A w))ᵀ *ᵥ η w
  have hΔv_at : DifferentiableAt ℂ Δv z := (hΔv_diff z hz2).differentiableAt (hopen2.mem_nhds hz2)
  let p := T.K z
  let q := (z + (T.u z + Δu z), ofRealVec P.y₀ + (T.v z + Δv z))
  let T₂ := gradTheta P.H q - gradTheta P.H p -
    (hessTT P.H p *ᵥ Δu z + hessTI P.H p *ᵥ Δv z)
  have hqp : q - p = (Δu z, Δv z) := by
    simp only [q, p, TorusApprox.K_def, Prod.mk_sub_mk]
    exact Prod.ext (by abel_nf) (by abel_nf)
  have hfd_add : fderiv ℂ (fun w ↦ T.v w + Δv w) z (ofRealVec P.ω) =
      fderiv ℂ T.v z (ofRealVec P.ω) + fderiv ℂ Δv z (ofRealVec P.ω) := by
    rw [(hv_at.hasFDerivAt.fun_add hΔv_at.hasFDerivAt).fderiv, add_apply]
  have hfd_Δv : fderiv ℂ Δv z (ofRealVec P.ω) =
      (fderiv ℂ T.B z (ofRealVec P.ω) *ᵥ ξ z + T.B z *ᵥ G z) +
        (-((Ring.inverse (T.A z))ᵀ * (fderiv ℂ T.A z (ofRealVec P.ω))ᵀ *
          (Ring.inverse (T.A z))ᵀ) *ᵥ η z +
          (Ring.inverse (T.A z))ᵀ *ᵥ -((T.A z)ᵀ *ᵥ T.E₂ z - (T.B z)ᵀ *ᵥ T.E₁ z)) := by
    have h1_at : DifferentiableAt ℂ (fun w ↦ T.B w *ᵥ ξ w) z :=
      (differentiableOn_mat_mulVec (T.diff_B.mono hsub2) hξ_diff z hz2).differentiableAt
        (hopen2.mem_nhds hz2)
    have h2_at : DifferentiableAt ℂ (fun w ↦ (Ring.inverse (T.A w))ᵀ *ᵥ η w) z :=
      (differentiableOn_mat_mulVec (T.diff_AinvT.mono hsub2) (hη_diff.mono hsub21) z
        hz2).differentiableAt (hopen2.mem_nhds hz2)
    rw [(h1_at.hasFDerivAt.fun_add h2_at.hasFDerivAt).fderiv, add_apply,
      fderiv_mat_mulVec_apply hB_at hξ_at, hξ_dir z hz2,
      fderiv_mat_mulVec_apply hAinvT_at hη_at, fderiv_AinvT_dir T hzs, hη_dir z hz1]
  have halg : T.E₂ z + fderiv ℂ Δv z (ofRealVec P.ω) +
      (hessTT P.H p *ᵥ Δu z + hessTI P.H p *ᵥ Δv z) =
      jac T.E₂ z *ᵥ ξ z -
        ((Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ) *ᵥ η z +
        ((Ring.inverse (T.A z))ᵀ * T.Ω z) *ᵥ G z := by
    rw [hfd_Δv, ← add_assoc (T.E₂ z)]
    dsimp only [p, Δu, Δv]
    have hHit : (hessIT P.H (T.K z))ᵀ = hessTI P.H (T.K z) := by
      have h := hessTI_transpose P.isOpen_U1 P.hH_an (T.mem_U1 hzs)
      rw [← h, Matrix.transpose_transpose]
    have hHii : (hessII P.H (T.K z))ᵀ = hessII P.H (T.K z) :=
      hessII_transpose P.isOpen_U1 P.hH_an (T.mem_U1 hzs)
    have ⟨hdA, hdB⟩ := kam_identity_one T hzs
    have hGz : G z =
        (Ring.inverse (T.A z) * hessII P.H (T.K z) * (Ring.inverse (T.A z))ᵀ) *ᵥ η z -
        Ring.inverse (T.A z) *ᵥ T.E₁ z := by
      rw [hG_def z, TorusApprox.S_def]
    exact kam_step_algebra_E₂ (E2 := T.E₂ z) (ξ := ξ z)
      (Ring.mul_inverse_cancel _ (T.isUnit_A hzs))
      hHit hHii (T.Ω_def z) hdA hdB rfl hGz
  have hres : fderiv ℂ (fun w ↦ T.v w + Δv w) z (ofRealVec P.ω) + gradTheta P.H q =
      jac T.E₂ z *ᵥ ξ z -
        ((Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ) *ᵥ η z +
        ((Ring.inverse (T.A z))ᵀ * T.Ω z) *ᵥ G z + T₂ := by
    have hsum : fderiv ℂ (fun w ↦ T.v w + Δv w) z (ofRealVec P.ω) + gradTheta P.H q =
        (T.E₂ z + fderiv ℂ Δv z (ofRealVec P.ω) +
          (hessTT P.H p *ᵥ Δu z + hessTI P.H p *ᵥ Δv z)) + T₂ := by
      rw [hfd_add]; simp only [T₂, TorusApprox.E₂_def, p]; abel_nf
    rw [hsum, halg]
  rw [hres]
  have h1 := kam_step_jexi_le (K_exp := K_exp) (N := N) hd1 P.hderivBound P.hκ_ge hCh1 h1σ
    (by simp only [N, kamStepExp, K_exp]; omega) T.he_nonneg (hJE2_bd z hz) (hξ_bd z hz2)
  have h2 : ‖((Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ) *ᵥ η z‖ ≤
      124 * U_unit * T.e ^ 2 := by
    have htr : ‖(jac T.E₁ z)ᵀ‖ ≤ (d : ℝ) * ((1 / σ) * T.e) :=
      (norm_transpose_le _).trans (mul_le_mul_of_nonneg_left (hJE1_bd z hz) (Nat.cast_nonneg _))
    have hmat : ‖(Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ‖ ≤
        4 * (d : ℝ) ^ 3 * (1 / σ) * T.e := by
      calc
        ‖(Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ‖
            ≤ (‖(Ring.inverse (T.A z))ᵀ‖ * ‖(jac T.E₁ z)ᵀ‖) * ‖(Ring.inverse (T.A z))ᵀ‖ :=
              (Matrix.linfty_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ ((2 * (d : ℝ)) * ((d : ℝ) * ((1 / σ) * T.e))) * (2 * (d : ℝ)) :=
              mul_le_mul (mul_le_mul (T.norm_AinvT_le hzs) htr (norm_nonneg _) (by positivity))
                (T.norm_AinvT_le hzs) (norm_nonneg _) (by positivity)
        _ = 4 * (d : ℝ) ^ 3 * (1 / σ) * T.e := by ring
    have hmul : ‖((Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ) *ᵥ η z‖ ≤
        124 * ((2 : ℝ) ^ (0 * K_exp) * (d : ℝ) ^ 5 * L_H ^ 1 * P.κ ^ 1 * C_h ^ 1 *
          (1 / σ) ^ (K_exp + 1)) * T.e ^ 2 := by
      calc
        ‖((Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ) *ᵥ η z‖
            ≤ ‖(Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ‖ * ‖η z‖ :=
              Matrix.linfty_opNorm_mulVec _ _
        _ ≤ (4 * (d : ℝ) ^ 3 * (1 / σ) * T.e) *
            (31 * (d : ℝ) ^ 2 * L_H * P.κ * C_h * (1 / σ) ^ K_exp * T.e) :=
              mul_le_mul hmat (hη_bd z hz1) (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ, pow_one, pow_one, pow_one, zero_mul, pow_zero, one_mul]; ring
    have hb := kam_step_unit_le (K_exp := K_exp) (N := N) hd1 P.hderivBound P.hκ_ge hCh1 h1σ
      0 5 1 1 1 (K_exp + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [N, kamStepExp, K_exp]; omega)
    exact hmul.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (sq_nonneg _))
  have h3 : ‖((Ring.inverse (T.A z))ᵀ * T.Ω z) *ᵥ G z‖ ≤ 3024 * U_unit * T.e ^ 2 := by
    have hΩ_bd := kam_omega_bound T hσ (by linarith) z hz1
    have hmul : ‖((Ring.inverse (T.A z))ᵀ * T.Ω z) *ᵥ G z‖ ≤
        3024 * ((2 : ℝ) ^ (1 * K_exp) * (d : ℝ) ^ 6 * L_H ^ 2 * P.κ ^ 1 * C_h ^ 2 *
          (1 / σ) ^ (2 * K_exp + 1)) * T.e ^ 2 := by
      calc
        ‖((Ring.inverse (T.A z))ᵀ * T.Ω z) *ᵥ G z‖
            ≤ (‖(Ring.inverse (T.A z))ᵀ‖ * ‖T.Ω z‖) * ‖G z‖ :=
              (Matrix.linfty_opNorm_mulVec _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ ((2 * (d : ℝ)) * (12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ K_exp * C_h *
              (1 / σ) ^ (K_exp + 1) * T.e)) *
            (126 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h * (1 / σ) ^ K_exp * T.e) :=
            mul_le_mul (mul_le_mul (T.norm_AinvT_le hzs) hΩ_bd (norm_nonneg _) (by positivity))
              (hG_bd z hz1) (norm_nonneg _) (by positivity)
        _ = _ := by rw [one_mul, pow_one, pow_succ, two_mul, pow_add, pow_succ]; ring
    have hb := kam_step_unit_le (K_exp := K_exp) (N := N) hd1 P.hderivBound P.hκ_ge hCh1 h1σ
      1 6 2 1 2 (2 * K_exp + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [N, kamStepExp, K_exp]; omega)
    exact hmul.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (sq_nonneg _))
  have h4 : ‖T₂‖ ≤ 63504 * U_unit * T.e ^ 2 := by
    have htay : ‖T₂‖ ≤ L_H * ‖q - p‖ ^ 2 := by
      have h := P.htay_ang p (T.mem_U1 hzs) q (hmem_q z hz)
      have hq1 : q.1 - p.1 = Δu z := by simpa using congrArg Prod.fst hqp
      have hq2 : q.2 - p.2 = Δv z := by simpa using congrArg Prod.snd hqp
      rw [hq1, hq2] at h; exact h
    refine htay.trans (kam_step_taylor_le (K_exp := K_exp) (N := N) hd1 P.hderivBound P.hκ_ge hCh1
      h1σ (by simp only [N, kamStepExp, K_exp]; omega) (norm_nonneg _) ?_)
    rw [hqp, Prod.norm_def]; exact max_le (hΔu_bd z hz2) (hΔv_bd z hz2)
  have hU0 : 0 ≤ U_unit * T.e ^ 2 := by positivity
  have ht1 := norm_add_le (jac T.E₂ z *ᵥ ξ z -
    ((Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ) *ᵥ η z +
    ((Ring.inverse (T.A z))ᵀ * T.Ω z) *ᵥ G z) T₂
  have ht2 := norm_add_le (jac T.E₂ z *ᵥ ξ z -
    ((Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ) *ᵥ η z)
    (((Ring.inverse (T.A z))ᵀ * T.Ω z) *ᵥ G z)
  have ht3 := norm_sub_le (jac T.E₂ z *ᵥ ξ z)
    (((Ring.inverse (T.A z))ᵀ * (jac T.E₁ z)ᵀ * (Ring.inverse (T.A z))ᵀ) *ᵥ η z)
  rw [hC_eq]
  linarith

private lemma kam_newton_step {P : KamEnv ι} (T : TorusApprox P)
    {σ : ℝ} (hσ : 0 < σ) (h3σ : 3 * σ < T.s)
    (hstep : T.ρ + kamStepConst P.γ P.τ (Fintype.card ι) P.derivBound P.κ *
      (1 / σ) ^ kamStepExp P.τ (Fintype.card ι) * T.e ≤ P.ρStar) :
    let C := kamStepConst P.γ P.τ (Fintype.card ι) P.derivBound P.κ
    let N := kamStepExp P.τ (Fintype.card ι)
    ∃ T' : TorusApprox P,
      T'.s = T.s - 3 * σ ∧
      T'.e = C * (1 / σ) ^ N * T.e ^ 2 ∧
      T'.ρ = T.ρ + C * (1 / σ) ^ N * T.e ∧
      (∀ z ∈ complexStrip ι (T.s - 3 * σ),
        ‖T'.u z - T.u z‖ ≤ C * (1 / σ) ^ N * T.e ∧
        ‖T'.v z - T.v z‖ ≤ C * (1 / σ) ^ N * T.e ∧
        ‖jac T'.u z - jac T.u z‖ ≤ C * (1 / σ) ^ N * T.e ∧
        ‖jac T'.v z - jac T.v z‖ ≤ C * (1 / σ) ^ N * T.e) := by
  intro C N
  set d : ℕ := Fintype.card ι
  set K_exp : ℕ := Nat.ceil P.τ + d
  set C_h : ℝ := homologicalConst P.γ P.τ d
  set L_H : ℝ := P.derivBound
  set δ_step : ℝ := C * (1 / σ) ^ N * T.e
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hL1 : 1 ≤ L_H := P.hderivBound
  have hκ1 : 1 ≤ P.κ := P.hκ_ge
  have hCh1 : 1 ≤ C_h := one_le_homologicalConst P.γ P.τ d
  have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K_exp := one_le_pow₀ (by norm_num)
  have hσ1 : σ ≤ 1 := by linarith [T.hs_le, P.hs₁_le]
  have h1σ : 1 ≤ 1 / σ := by rw [le_div_iff₀ hσ, one_mul]; exact hσ1
  have he0 : 0 ≤ T.e := T.he_nonneg
  have hρ0 : 0 ≤ T.ρ := T.hρ_nonneg
  have hC1 : 1 ≤ C := one_le_kamStepConst Fintype.card_pos hL1 hκ1
  have hC0 : 0 ≤ C := by linarith
  have hδ0 : 0 ≤ δ_step := by positivity
  have hs1_pos : 0 < T.s - σ := by linarith
  have hs2_pos : 0 < T.s - 2 * σ := by linarith
  have hs3_pos : 0 < T.s - 3 * σ := by linarith
  have hsub1 : complexStrip ι (T.s - σ) ⊆ complexStrip ι T.s := complexStrip_mono (by linarith)
  have hsub21 : complexStrip ι (T.s - 2 * σ) ⊆ complexStrip ι (T.s - σ) :=
    complexStrip_mono (by linarith)
  have hsub2 : complexStrip ι (T.s - 2 * σ) ⊆ complexStrip ι T.s := hsub21.trans hsub1
  have hsub32 : complexStrip ι (T.s - 3 * σ) ⊆ complexStrip ι (T.s - 2 * σ) :=
    complexStrip_mono (by linarith)
  have hsub31 : complexStrip ι (T.s - 3 * σ) ⊆ complexStrip ι (T.s - σ) := hsub32.trans hsub21
  have hsub3 : complexStrip ι (T.s - 3 * σ) ⊆ complexStrip ι T.s := hsub31.trans hsub1
  have hE1_bd : ∀ z ∈ complexStrip ι T.s, ‖T.E₁ z‖ ≤ T.e := fun z hz ↦ by
    rw [TorusApprox.E₁_def, TorusApprox.K_def]; exact T.hE₁_bd z hz
  have hE2_bd : ∀ z ∈ complexStrip ι T.s, ‖T.E₂ z‖ ≤ T.e := fun z hz ↦ by
    rw [TorusApprox.E₂_def, TorusApprox.K_def]; exact T.hE₂_bd z hz
  -- Step 1: R = -(Aᵀ E₂ - Bᵀ E₁) on s
  let R : (ι → ℂ) → (ι → ℂ) := fun z ↦ -((T.A z)ᵀ *ᵥ T.E₂ z - (T.B z)ᵀ *ᵥ T.E₁ z)
  have hR_diff : DifferentiableOn ℂ R (complexStrip ι T.s) :=
    ((differentiableOn_mat_mulVec (differentiableOn_mat_transpose T.diff_A) T.diff_E₂).sub
      (differentiableOn_mat_mulVec (differentiableOn_mat_transpose T.diff_B) T.diff_E₁)).neg
  have hR_per : IsTwoPiPeriodicOnC R (complexStrip ι T.s) := fun z hz k ↦ by
    simp only [R, T.per_A z hz k, T.per_B z hz k, T.per_E₁ z hz k, T.per_E₂ z hz k]
  have hR_real : IsRealVecOnReal R :=
    isRealVecOnReal_neg (isRealVecOnReal_sub
      (isRealVecOnReal_mulVec (isRealMatOnReal_transpose T.real_A) T.real_E₂)
      (isRealVecOnReal_mulVec (isRealMatOnReal_transpose T.real_B) T.real_E₁))
  have hR_bd : ∀ z ∈ complexStrip ι T.s, ‖R z‖ ≤ 3 * (d : ℝ) * T.e := by
    intro z hz
    have h1 : ‖(T.A z)ᵀ *ᵥ T.E₂ z‖ ≤ 2 * (d : ℝ) * T.e := by
      calc
        ‖(T.A z)ᵀ *ᵥ T.E₂ z‖ ≤ ‖(T.A z)ᵀ‖ * ‖T.E₂ z‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ ((d : ℝ) * 2) * T.e :=
          mul_le_mul ((norm_transpose_le _).trans
            (mul_le_mul_of_nonneg_left (T.norm_A_le hz) (Nat.cast_nonneg _)))
            (hE2_bd z hz) (norm_nonneg _) (by positivity)
        _ = 2 * (d : ℝ) * T.e := by ring
    have h2 : ‖(T.B z)ᵀ *ᵥ T.E₁ z‖ ≤ (d : ℝ) * T.e := by
      calc
        ‖(T.B z)ᵀ *ᵥ T.E₁ z‖ ≤ ‖(T.B z)ᵀ‖ * ‖T.E₁ z‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ ((d : ℝ) * 1) * T.e :=
          mul_le_mul ((norm_transpose_le _).trans
            (mul_le_mul_of_nonneg_left (T.norm_B_le hz) (Nat.cast_nonneg _)))
            (hE1_bd z hz) (norm_nonneg _) (by positivity)
        _ = (d : ℝ) * T.e := by ring
    simp only [R, norm_neg]
    exact (norm_sub_le _ _).trans (by linarith)
  have hR_zero : ∀ j : ι, stripFourierCoeff (fun z ↦ R z j) 0 = 0 := fun j ↦
    kam_rhs_zero_mean T j
  -- Step 2: solve ∂_ω η₀ = R on s - σ
  let η₀ : (ι → ℂ) → (ι → ℂ) := fun z i ↦ stripHomologicalSol P.ω (fun w ↦ R w i) z
  have ⟨hη₀_diff, hη₀_per, hη₀_real, hη₀_bd_raw, hη₀_dir⟩ :=
    solve_homological_vec P hσ hσ1 (by linarith) (by positivity)
      hR_diff hR_per hR_real hR_bd hR_zero
  change DifferentiableOn ℂ η₀ (complexStrip ι (T.s - σ)) at hη₀_diff
  change IsTwoPiPeriodicOnC η₀ (complexStrip ι (T.s - σ)) at hη₀_per
  change IsRealVecOnReal η₀ at hη₀_real
  have hη₀_bd : ∀ z ∈ complexStrip ι (T.s - σ),
      ‖η₀ z‖ ≤ 3 * (d : ℝ) * C_h * (1 / σ) ^ K_exp * T.e := fun z hz ↦
    (hη₀_bd_raw z hz).trans_eq (by ring)
  -- Step 3: F_η = S *ᵥ η₀ - A⁻¹ *ᵥ E₁ on s - σ
  let F_η : (ι → ℂ) → (ι → ℂ) := fun z ↦ T.S z *ᵥ η₀ z - Ring.inverse (T.A z) *ᵥ T.E₁ z
  have hF_diff : DifferentiableOn ℂ F_η (complexStrip ι (T.s - σ)) :=
    (differentiableOn_mat_mulVec (T.diff_S.mono hsub1) hη₀_diff).sub
      (differentiableOn_mat_mulVec (T.diff_Ainv.mono hsub1) (T.diff_E₁.mono hsub1))
  have hF_per : IsTwoPiPeriodicOnC F_η (complexStrip ι (T.s - σ)) := fun z hz k ↦ by
    have hzs := hsub1 hz
    simp only [F_η, T.per_S z hzs k, hη₀_per z hz k, T.per_Ainv z hzs k, T.per_E₁ z hzs k]
  have hF_real : IsRealVecOnReal F_η :=
    isRealVecOnReal_sub (isRealVecOnReal_mulVec T.real_S hη₀_real)
      (isRealVecOnReal_mulVec T.real_Ainv T.real_E₁)
  have hF_bd : ∀ z ∈ complexStrip ι (T.s - σ),
      ‖F_η z‖ ≤ 14 * (d : ℝ) ^ 2 * L_H * C_h * (1 / σ) ^ K_exp * T.e := by
    intro z hz
    have hzs := hsub1 hz
    have h1 : ‖T.S z *ᵥ η₀ z‖ ≤ 12 * (d : ℝ) ^ 2 * L_H * C_h * (1 / σ) ^ K_exp * T.e := by
      calc
        ‖T.S z *ᵥ η₀ z‖ ≤ ‖T.S z‖ * ‖η₀ z‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ (4 * (d : ℝ) * L_H) * (3 * (d : ℝ) * C_h * (1 / σ) ^ K_exp * T.e) :=
          mul_le_mul (T.norm_S_le hzs) (hη₀_bd z hz) (norm_nonneg _) (by positivity)
        _ = 12 * (d : ℝ) ^ 2 * L_H * C_h * (1 / σ) ^ K_exp * T.e := by ring
    have hfac1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * L_H * C_h * (1 / σ) ^ K_exp :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hL1) hCh1)
        (one_le_pow₀ h1σ)
    have h2 : ‖Ring.inverse (T.A z) *ᵥ T.E₁ z‖ ≤
        2 * (d : ℝ) ^ 2 * L_H * C_h * (1 / σ) ^ K_exp * T.e := by
      calc
        ‖Ring.inverse (T.A z) *ᵥ T.E₁ z‖ ≤ ‖Ring.inverse (T.A z)‖ * ‖T.E₁ z‖ :=
          Matrix.linfty_opNorm_mulVec _ _
        _ ≤ 2 * T.e := mul_le_mul (T.norm_Ainv_le hzs) (hE1_bd z hzs) (norm_nonneg _) (by norm_num)
        _ = 2 * 1 * T.e := by ring
        _ ≤ 2 * ((d : ℝ) ^ 2 * L_H * C_h * (1 / σ) ^ K_exp) * T.e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac1 (by norm_num)) he0
        _ = 2 * (d : ℝ) ^ 2 * L_H * C_h * (1 / σ) ^ K_exp * T.e := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  -- Step 4: mean adjustment c = -(avg S)⁻¹ *ᵥ avg F_η, η = η₀ + c
  have ⟨hS_unit, hS_inv, hS_real⟩ := kam_avgS_isUnit T
  let c : ι → ℂ := -(Ring.inverse (matAvg T.S) *ᵥ vecAvg F_η)
  have hF_cont : Continuous fun x : ι → ℝ ↦ F_η (ofRealVec (fun i ↦ 2 * Real.pi * x i)) :=
    continuous_realStrip_eval hs1_pos hF_diff.continuousOn
  have havgF_bd : ‖vecAvg F_η‖ ≤ 14 * (d : ℝ) ^ 2 * L_H * C_h * (1 / σ) ^ K_exp * T.e :=
    norm_vecAvg_le (by positivity) hF_cont (fun x ↦ hF_bd _ (ofRealVec_mem_complexStrip hs1_pos x))
  have hc_bd : ‖c‖ ≤ 28 * (d : ℝ) ^ 2 * L_H * P.κ * C_h * (1 / σ) ^ K_exp * T.e := by
    simp only [c, norm_neg]
    calc
      ‖Ring.inverse (matAvg T.S) *ᵥ vecAvg F_η‖
          ≤ ‖Ring.inverse (matAvg T.S)‖ * ‖vecAvg F_η‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ (2 * P.κ) * (14 * (d : ℝ) ^ 2 * L_H * C_h * (1 / σ) ^ K_exp * T.e) :=
        mul_le_mul hS_inv havgF_bd (norm_nonneg _) (by positivity)
      _ = 28 * (d : ℝ) ^ 2 * L_H * P.κ * C_h * (1 / σ) ^ K_exp * T.e := by ring
  have hc_real : ∀ i : ι, (c i).im = 0 := fun i ↦ by
    simp only [c, Pi.neg_apply, Complex.neg_im,
      isRealVec_mulVec_const hS_real (isRealVec_vecAvg hF_real) i, neg_zero]
  let η : (ι → ℂ) → (ι → ℂ) := fun z ↦ η₀ z + c
  have hη_diff : DifferentiableOn ℂ η (complexStrip ι (T.s - σ)) :=
    hη₀_diff.add (differentiableOn_const c)
  have hη_per : IsTwoPiPeriodicOnC η (complexStrip ι (T.s - σ)) := fun z hz k ↦ by
    simp only [η, hη₀_per z hz k]
  have hη_real : IsRealVecOnReal η :=
    isRealVecOnReal_add hη₀_real (fun i _ ↦ hc_real i)
  have hη_dir : ∀ z ∈ complexStrip ι (T.s - σ), fderiv ℂ η z (ofRealVec P.ω) = R z := by
    intro z hz
    have heq : fderiv ℂ η z = fderiv ℂ η₀ z := fderiv_add_const c
    rw [heq, hη₀_dir z hz]
  have hη_bd : ∀ z ∈ complexStrip ι (T.s - σ),
      ‖η z‖ ≤ 31 * (d : ℝ) ^ 2 * L_H * P.κ * C_h * (1 / σ) ^ K_exp * T.e := by
    intro z hz
    have hfac : (1 : ℝ) ≤ (d : ℝ) * L_H * P.κ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 hL1) hκ1
    have h1 : 3 * (d : ℝ) * C_h * (1 / σ) ^ K_exp * T.e ≤
        3 * (d : ℝ) ^ 2 * L_H * P.κ * C_h * (1 / σ) ^ K_exp * T.e := by
      calc
        3 * (d : ℝ) * C_h * (1 / σ) ^ K_exp * T.e
            = 1 * (3 * (d : ℝ) * C_h * (1 / σ) ^ K_exp * T.e) := (one_mul _).symm
        _ ≤ ((d : ℝ) * L_H * P.κ) * (3 * (d : ℝ) * C_h * (1 / σ) ^ K_exp * T.e) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = 3 * (d : ℝ) ^ 2 * L_H * P.κ * C_h * (1 / σ) ^ K_exp * T.e := by ring
    exact (norm_add_le _ _).trans (by linarith [hη₀_bd z hz, hc_bd])
  -- Step 5: G = S *ᵥ η - A⁻¹ *ᵥ E₁ has zero mean on s - σ
  let G : (ι → ℂ) → (ι → ℂ) := fun z ↦ T.S z *ᵥ η z - Ring.inverse (T.A z) *ᵥ T.E₁ z
  have hG_eq : G = fun z ↦ F_η z + T.S z *ᵥ c := by
    ext z i
    simp only [G, F_η, η, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply]
    ring
  have hG_diff : DifferentiableOn ℂ G (complexStrip ι (T.s - σ)) :=
    (differentiableOn_mat_mulVec (T.diff_S.mono hsub1) hη_diff).sub
      (differentiableOn_mat_mulVec (T.diff_Ainv.mono hsub1) (T.diff_E₁.mono hsub1))
  have hG_per : IsTwoPiPeriodicOnC G (complexStrip ι (T.s - σ)) := fun z hz k ↦ by
    have hzs := hsub1 hz
    simp only [G, T.per_S z hzs k, hη_per z hz k, T.per_Ainv z hzs k, T.per_E₁ z hzs k]
  have hG_real : IsRealVecOnReal G :=
    isRealVecOnReal_sub (isRealVecOnReal_mulVec T.real_S hη_real)
      (isRealVecOnReal_mulVec T.real_Ainv T.real_E₁)
  have hG_zero : ∀ j : ι, stripFourierCoeff (fun z ↦ G z j) 0 = 0 := by
    have hS_cont : Continuous fun x : ι → ℝ ↦ T.S (ofRealVec (fun i ↦ 2 * Real.pi * x i)) :=
      continuous_realStrip_eval T.hs_pos T.diff_S.continuousOn
    have hSc_cont : Continuous fun x : ι → ℝ ↦
        T.S (ofRealVec (fun i ↦ 2 * Real.pi * x i)) *ᵥ c :=
      (mulVecCLM (ι := ι)).continuous₂.comp (hS_cont.prodMk continuous_const)
    have havgG : vecAvg G = 0 := by
      rw [hG_eq, vecAvg_add hF_cont hSc_cont, vecAvg_mat_mulVec_const c hS_cont]
      simp only [c, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Ring.mul_inverse_cancel _ hS_unit, Matrix.one_mulVec, add_neg_cancel]
    intro j
    rw [← vecAvg_apply, havgG, Pi.zero_apply]
  have hG_bd : ∀ z ∈ complexStrip ι (T.s - σ),
      ‖G z‖ ≤ 126 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h * (1 / σ) ^ K_exp * T.e := by
    intro z hz
    have hzs := hsub1 hz
    have h1 : ‖T.S z *ᵥ η z‖ ≤
        124 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h * (1 / σ) ^ K_exp * T.e := by
      calc
        ‖T.S z *ᵥ η z‖ ≤ ‖T.S z‖ * ‖η z‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ (4 * (d : ℝ) * L_H) *
            (31 * (d : ℝ) ^ 2 * L_H * P.κ * C_h * (1 / σ) ^ K_exp * T.e) :=
          mul_le_mul (T.norm_S_le hzs) (hη_bd z hz) (norm_nonneg _) (by positivity)
        _ = 124 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h * (1 / σ) ^ K_exp * T.e := by ring
    have hfac : (1 : ℝ) ≤ (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h * (1 / σ) ^ K_exp :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1)
            (one_le_pow₀ hL1)) hκ1) hCh1) (one_le_pow₀ h1σ)
    have h2 : ‖Ring.inverse (T.A z) *ᵥ T.E₁ z‖ ≤
        2 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h * (1 / σ) ^ K_exp * T.e := by
      calc
        ‖Ring.inverse (T.A z) *ᵥ T.E₁ z‖ ≤ ‖Ring.inverse (T.A z)‖ * ‖T.E₁ z‖ :=
          Matrix.linfty_opNorm_mulVec _ _
        _ ≤ 2 * T.e := mul_le_mul (T.norm_Ainv_le hzs) (hE1_bd z hzs) (norm_nonneg _) (by norm_num)
        _ = 2 * 1 * T.e := by ring
        _ ≤ 2 * ((d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h * (1 / σ) ^ K_exp) * T.e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by norm_num)) he0
        _ = 2 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h * (1 / σ) ^ K_exp * T.e := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  -- Step 6: solve ∂_ω ξ = G on s - 2 * σ
  let ξ : (ι → ℂ) → (ι → ℂ) := fun z i ↦ stripHomologicalSol P.ω (fun w ↦ G w i) z
  have hs2_eq : (T.s - σ) - σ = T.s - 2 * σ := by ring
  have ⟨hξ_diff', hξ_per', hξ_real, hξ_bd', hξ_dir'⟩ :=
    solve_homological_vec P hσ hσ1 (by linarith : σ < T.s - σ) (by positivity)
      hG_diff hG_per hG_real hG_bd hG_zero
  rw [hs2_eq] at hξ_diff' hξ_per' hξ_bd' hξ_dir'
  change DifferentiableOn ℂ ξ (complexStrip ι (T.s - 2 * σ)) at hξ_diff'
  change IsTwoPiPeriodicOnC ξ (complexStrip ι (T.s - 2 * σ)) at hξ_per'
  change IsRealVecOnReal ξ at hξ_real
  have hξ_bd : ∀ z ∈ complexStrip ι (T.s - 2 * σ),
      ‖ξ z‖ ≤ 126 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h ^ 2 * (1 / σ) ^ (2 * K_exp) * T.e := by
    intro z hz
    refine (hξ_bd' z hz).trans_eq ?_
    rw [two_mul, pow_add]
    ring
  -- Step 7: Δu = A *ᵥ ξ, Δv = B *ᵥ ξ + A⁻ᵀ *ᵥ η on s - 2 * σ
  let Δu : (ι → ℂ) → (ι → ℂ) := fun z ↦ T.A z *ᵥ ξ z
  let Δv : (ι → ℂ) → (ι → ℂ) := fun z ↦ T.B z *ᵥ ξ z + (Ring.inverse (T.A z))ᵀ *ᵥ η z
  have hΔu_diff : DifferentiableOn ℂ Δu (complexStrip ι (T.s - 2 * σ)) :=
    differentiableOn_mat_mulVec (T.diff_A.mono hsub2) hξ_diff'
  have hΔv_diff : DifferentiableOn ℂ Δv (complexStrip ι (T.s - 2 * σ)) :=
    (differentiableOn_mat_mulVec (T.diff_B.mono hsub2) hξ_diff').add
      (differentiableOn_mat_mulVec (T.diff_AinvT.mono hsub2) (hη_diff.mono hsub21))
  have hΔu_per : IsTwoPiPeriodicOnC Δu (complexStrip ι (T.s - 2 * σ)) := fun z hz k ↦ by
    simp only [Δu, T.per_A z (hsub2 hz) k, hξ_per' z hz k]
  have hΔv_per : IsTwoPiPeriodicOnC Δv (complexStrip ι (T.s - 2 * σ)) := fun z hz k ↦ by
    simp only [Δv, T.per_B z (hsub2 hz) k, hξ_per' z hz k, T.per_Ainv z (hsub2 hz) k,
      hη_per z (hsub21 hz) k]
  have hΔu_real : IsRealVecOnReal Δu := isRealVecOnReal_mulVec T.real_A hξ_real
  have hΔv_real : IsRealVecOnReal Δv :=
    isRealVecOnReal_add (isRealVecOnReal_mulVec T.real_B hξ_real)
      (isRealVecOnReal_mulVec (isRealMatOnReal_transpose T.real_Ainv) hη_real)
  set C_Δ : ℝ := 252 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h ^ 2
  have hΔu_bd : ∀ z ∈ complexStrip ι (T.s - 2 * σ),
      ‖Δu z‖ ≤ C_Δ * (1 / σ) ^ (2 * K_exp) * T.e := by
    intro z hz
    calc
      ‖Δu z‖ ≤ ‖T.A z‖ * ‖ξ z‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ 2 * (126 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h ^ 2 * (1 / σ) ^ (2 * K_exp) * T.e) :=
        mul_le_mul (T.norm_A_le (hsub2 hz)) (hξ_bd z hz) (norm_nonneg _) (by norm_num)
      _ = C_Δ * (1 / σ) ^ (2 * K_exp) * T.e := by simp only [C_Δ]; ring
  have hΔv_bd : ∀ z ∈ complexStrip ι (T.s - 2 * σ),
      ‖Δv z‖ ≤ C_Δ * (1 / σ) ^ (2 * K_exp) * T.e := by
    intro z hz
    have h1 : ‖T.B z *ᵥ ξ z‖ ≤
        126 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h ^ 2 * (1 / σ) ^ (2 * K_exp) * T.e := by
      calc
        ‖T.B z *ᵥ ξ z‖ ≤ ‖T.B z‖ * ‖ξ z‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ 1 * (126 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h ^ 2 * (1 / σ) ^ (2 * K_exp) * T.e) :=
          mul_le_mul (T.norm_B_le (hsub2 hz)) (hξ_bd z hz) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hfac2 : (1 : ℝ) ≤ L_H * C_h * (1 / σ) ^ K_exp :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1 hCh1) (one_le_pow₀ h1σ)
    have h2 : ‖(Ring.inverse (T.A z))ᵀ *ᵥ η z‖ ≤
        62 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h ^ 2 * (1 / σ) ^ (2 * K_exp) * T.e := by
      calc
        ‖(Ring.inverse (T.A z))ᵀ *ᵥ η z‖ ≤ ‖(Ring.inverse (T.A z))ᵀ‖ * ‖η z‖ :=
          Matrix.linfty_opNorm_mulVec _ _
        _ ≤ (2 * (d : ℝ)) * (31 * (d : ℝ) ^ 2 * L_H * P.κ * C_h * (1 / σ) ^ K_exp * T.e) :=
          mul_le_mul (T.norm_AinvT_le (hsub2 hz)) (hη_bd z (hsub21 hz)) (norm_nonneg _)
            (by positivity)
        _ = 1 * (62 * (d : ℝ) ^ 3 * L_H * P.κ * C_h * (1 / σ) ^ K_exp * T.e) := by ring
        _ ≤ (L_H * C_h * (1 / σ) ^ K_exp) *
            (62 * (d : ℝ) ^ 3 * L_H * P.κ * C_h * (1 / σ) ^ K_exp * T.e) :=
          mul_le_mul_of_nonneg_right hfac2 (by positivity)
        _ = 62 * (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h ^ 2 * (1 / σ) ^ (2 * K_exp) * T.e := by
          rw [two_mul, pow_add]; ring
    have hpos_rhs : 0 ≤ (d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h ^ 2 * (1 / σ) ^ (2 * K_exp) * T.e := by
      positivity
    refine (norm_add_le _ _).trans ?_
    simp only [C_Δ]
    linarith
  -- Bounds on jac Δu, jac Δv on s - 3 * σ
  have hs3_eq : (T.s - 2 * σ) - σ = T.s - 3 * σ := by ring
  have hJΔu_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ),
      ‖jac Δu z‖ ≤ C_Δ * (1 / σ) ^ (2 * K_exp + 1) * T.e := by
    intro z hz
    rw [norm_jac]
    have hz' : z ∈ complexStrip ι ((T.s - 2 * σ) - σ) := by rwa [hs3_eq]
    have h := norm_fderiv_le_of_complexStrip hσ (by positivity) hΔu_diff hΔu_bd hz'
    refine h.trans_eq ?_
    rw [pow_succ]; ring
  have hJΔv_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ),
      ‖jac Δv z‖ ≤ C_Δ * (1 / σ) ^ (2 * K_exp + 1) * T.e := by
    intro z hz
    rw [norm_jac]
    have hz' : z ∈ complexStrip ι ((T.s - 2 * σ) - σ) := by rwa [hs3_eq]
    have h := norm_fderiv_le_of_complexStrip hσ (by positivity) hΔv_diff hΔv_bd hz'
    refine h.trans_eq ?_
    rw [pow_succ]; ring
  -- Comparison C_Δ * (1/σ)^(2*K_exp) ≤ C_Δ * (1/σ)^(2*K_exp+1) ≤ C * (1/σ)^N
  have hCΔ_le_C : C_Δ * (1 / σ) ^ (2 * K_exp + 1) ≤ C * (1 / σ) ^ N := by
    have hpow : (1 / σ) ^ (2 * K_exp + 1) ≤ (1 / σ) ^ N :=
      pow_le_pow_right₀ h1σ (by simp only [N, kamStepExp, K_exp]; omega)
    have hbase : C_Δ ≤ C := by
      have hfac : (1 : ℝ) ≤ (2 : ℝ) ^ K_exp * (d : ℝ) ^ 3 * L_H ^ 3 * P.κ * C_h ^ 2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2K1
              (one_le_pow₀ hd1)) (one_le_pow₀ hL1)) hκ1) (one_le_pow₀ hCh1)
      calc
        C_Δ = 252 * 1 * ((d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h ^ 2) := by simp only [C_Δ]; ring
        _ ≤ 70000 * ((2 : ℝ) ^ K_exp * (d : ℝ) ^ 3 * L_H ^ 3 * P.κ * C_h ^ 2) *
            ((d : ℝ) ^ 3 * L_H ^ 2 * P.κ * C_h ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by norm_num) hfac zero_le_one (by norm_num)) (by positivity)
        _ = C := by simp only [C, kamStepConst, K_exp, d, C_h]; ring
    exact mul_le_mul hbase hpow (by positivity) hC0
  have hΔ_le_δ : C_Δ * (1 / σ) ^ (2 * K_exp) * T.e ≤ δ_step := by
    have hpow : (1 / σ) ^ (2 * K_exp) ≤ (1 / σ) ^ (2 * K_exp + 1) :=
      pow_le_pow_right₀ h1σ (Nat.le_succ _)
    calc
      C_Δ * (1 / σ) ^ (2 * K_exp) * T.e
          ≤ C_Δ * (1 / σ) ^ (2 * K_exp + 1) * T.e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) he0
      _ ≤ C * (1 / σ) ^ N * T.e := mul_le_mul_of_nonneg_right hCΔ_le_C he0
  have hJΔ_le_δ : C_Δ * (1 / σ) ^ (2 * K_exp + 1) * T.e ≤ δ_step :=
    mul_le_mul_of_nonneg_right hCΔ_le_C he0
  -- Step 8: new maps u_new, v_new on s - 3 * σ
  let u_new : (ι → ℂ) → (ι → ℂ) := fun z ↦ T.u z + Δu z
  let v_new : (ι → ℂ) → (ι → ℂ) := fun z ↦ T.v z + Δv z
  have hu_new_diff : DifferentiableOn ℂ u_new (complexStrip ι (T.s - 3 * σ)) :=
    (T.hu_diff.mono hsub3).add (hΔu_diff.mono hsub32)
  have hv_new_diff : DifferentiableOn ℂ v_new (complexStrip ι (T.s - 3 * σ)) :=
    (T.hv_diff.mono hsub3).add (hΔv_diff.mono hsub32)
  have hu_new_per : IsTwoPiPeriodicOnC u_new (complexStrip ι (T.s - 3 * σ)) := fun z hz k ↦ by
    simp only [u_new, T.hu_per z (hsub3 hz) k, hΔu_per z (hsub32 hz) k]
  have hv_new_per : IsTwoPiPeriodicOnC v_new (complexStrip ι (T.s - 3 * σ)) := fun z hz k ↦ by
    simp only [v_new, T.hv_per z (hsub3 hz) k, hΔv_per z (hsub32 hz) k]
  have hu_new_real : IsRealVecOnReal u_new := isRealVecOnReal_add T.hu_real hΔu_real
  have hv_new_real : IsRealVecOnReal v_new := isRealVecOnReal_add T.hv_real hΔv_real
  have hu_new_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ), ‖u_new z‖ ≤ T.ρ + δ_step := fun z hz ↦
    (norm_add_le _ _).trans
      (add_le_add (T.hu_bd z (hsub3 hz)) ((hΔu_bd z (hsub32 hz)).trans hΔ_le_δ))
  have hv_new_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ), ‖v_new z‖ ≤ T.ρ + δ_step := fun z hz ↦
    (norm_add_le _ _).trans
      (add_le_add (T.hv_bd z (hsub3 hz)) ((hΔv_bd z (hsub32 hz)).trans hΔ_le_δ))
  have hopen3 := isOpen_complexStrip (ι := ι) (T.s - 3 * σ)
  have hjac_u_new : ∀ z ∈ complexStrip ι (T.s - 3 * σ), jac u_new z = jac T.u z + jac Δu z := by
    intro z hz
    exact jac_add ((T.hu_diff.mono hsub3 z hz).differentiableAt (hopen3.mem_nhds hz))
      ((hΔu_diff.mono hsub32 z hz).differentiableAt (hopen3.mem_nhds hz))
  have hjac_v_new : ∀ z ∈ complexStrip ι (T.s - 3 * σ), jac v_new z = jac T.v z + jac Δv z := by
    intro z hz
    exact jac_add ((T.hv_diff.mono hsub3 z hz).differentiableAt (hopen3.mem_nhds hz))
      ((hΔv_diff.mono hsub32 z hz).differentiableAt (hopen3.mem_nhds hz))
  have hDu_new_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ), ‖jac u_new z‖ ≤ T.ρ + δ_step := by
    intro z hz
    rw [hjac_u_new z hz]
    exact (norm_add_le _ _).trans
      (add_le_add (T.hDu_bd z (hsub3 hz)) ((hJΔu_bd z hz).trans hJΔ_le_δ))
  have hDv_new_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ), ‖jac v_new z‖ ≤ T.ρ + δ_step := by
    intro z hz
    rw [hjac_v_new z hz]
    exact (norm_add_le _ _).trans
      (add_le_add (T.hDv_bd z (hsub3 hz)) ((hJΔv_bd z hz).trans hJΔ_le_δ))
  -- Step 9: Quadratic error bounds for E₁_new and E₂_new on s - 3 * σ
  have hmem_q : ∀ z ∈ complexStrip ι (T.s - 3 * σ),
      (z + u_new z, ofRealVec P.y₀ + v_new z) ∈ P.U1 := by
    intro z hz
    rw [KamEnv.U1_def]
    refine ⟨fun i ↦ ?_, ?_⟩
    · change |(z i + u_new z i).im| < P.s₁
      have hu_im : |(u_new z i).im| ≤ T.ρ + δ_step :=
        (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm (u_new z) i).trans (hu_new_bd z hz))
      have htri : |(z i + u_new z i).im| ≤ |(z i).im| + |(u_new z i).im| := by
        rw [Complex.add_im]; exact abs_add_le _ _
      have hzi : |(z i).im| < T.s - 3 * σ := hz i
      linarith [T.hs_le, hstep, P.hρStar_s, P.hs₁_pos]
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc
        ‖v_new z‖ ≤ T.ρ + δ_step := hv_new_bd z hz
        _ ≤ P.ρStar := hstep
        _ ≤ P.r₁ / 2 := P.hρStar_r
        _ < P.r₁ := half_lt_self P.hr₁_pos
  have hJE1_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ), ‖jac T.E₁ z‖ ≤ (1 / σ) * T.e := by
    intro z hz
    rw [norm_jac]
    have h := norm_fderiv_le_of_complexStrip hσ he0 T.diff_E₁ hE1_bd (hsub31 hz)
    refine h.trans_eq ?_; ring
  have hJE2_bd : ∀ z ∈ complexStrip ι (T.s - 3 * σ), ‖jac T.E₂ z‖ ≤ (1 / σ) * T.e := by
    intro z hz
    rw [norm_jac]
    have h := norm_fderiv_le_of_complexStrip hσ he0 T.diff_E₂ hE2_bd (hsub31 hz)
    refine h.trans_eq ?_; ring
  have hE₁_new_bd := kam_step_res_E₁ T hσ h3σ (fun _ ↦ rfl) hξ_diff' hξ_dir' hξ_bd
    hΔu_diff hΔu_bd hΔv_bd hmem_q hJE1_bd
  have hE₂_new_bd := kam_step_res_E₂ T hσ h3σ (fun _ ↦ rfl) hη_diff hη_dir hη_bd hG_bd
    hξ_diff' hξ_dir' hξ_bd hΔv_diff hΔu_bd hΔv_bd hmem_q hJE1_bd hJE2_bd
  refine ⟨⟨T.s - 3 * σ, C * (1 / σ) ^ N * T.e ^ 2, T.ρ + δ_step, hs3_pos,
    by linarith [T.hs_le], by positivity, by positivity, hstep,
    u_new, v_new, hu_new_diff, hv_new_diff, hu_new_per, hv_new_per,
    hu_new_real, hv_new_real, hu_new_bd, hv_new_bd, hDu_new_bd, hDv_new_bd,
    hE₁_new_bd, hE₂_new_bd⟩, rfl, rfl, rfl, fun z hz ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : u_new z - T.u z = Δu z := by simp only [u_new, add_sub_cancel_left]
    rw [hsub]; exact (hΔu_bd z (hsub32 hz)).trans hΔ_le_δ
  · have hsub : v_new z - T.v z = Δv z := by simp only [v_new, add_sub_cancel_left]
    rw [hsub]; exact (hΔv_bd z (hsub32 hz)).trans hΔ_le_δ
  · rw [hjac_u_new z hz, add_sub_cancel_left]
    exact (hJΔu_bd z hz).trans hJΔ_le_δ
  · rw [hjac_v_new z hz, add_sub_cancel_left]
    exact (hJΔv_bd z hz).trans hJΔ_le_δ

end KamNewtonStep

/-! ### Part 2 — Quadratic convergence of the KAM Newton iteration -/

section KamConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Sufficient initial invariance-residual threshold for the direct Lagrangian-graph KAM Newton
iteration to converge quadratically to an exact invariant analytic torus on the complex strip
`complexStrip ι (s₁ / 4)`. -/
def kamThreshold (γ τ : ℝ) (d : ℕ) (s₁ derivBound κ ρStar : ℝ) : ℝ :=
  min (1 / 2) (ρStar / 4) /
    (kamStepConst γ τ d derivBound κ * (24 / s₁) ^ kamStepExp τ d *
      (2 : ℝ) ^ kamStepExp τ d)

/-- The KAM convergence threshold is strictly positive under the standard positivity hypotheses. -/
theorem kamThreshold_pos {γ τ s₁ derivBound κ ρStar : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hs₁ : 0 < s₁) (hL : 1 ≤ derivBound) (hκ : 1 ≤ κ) (hρ : 0 < ρStar) :
    0 < kamThreshold γ τ d s₁ derivBound κ ρStar := by
  have hC : 1 ≤ kamStepConst γ τ d derivBound κ := one_le_kamStepConst hd hL hκ
  have hnum : 0 < min (1 / 2 : ℝ) (ρStar / 4) := lt_min (by norm_num) (by linarith)
  unfold kamThreshold
  positivity

private lemma nat_succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega

private lemma exists_tendstoUniformlyOn_of_le_geometric
    {α F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {U : Set α} {f : ℕ → α → F} {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ m : ℕ, ∀ x ∈ U, ‖f (m + 1) x - f m x‖ ≤ C * (1 / 2 : ℝ) ^ m) :
    ∃ g : α → F,
      TendstoUniformlyOn f g atTop U ∧
      (∀ x ∈ U, Tendsto (fun m ↦ f m x) atTop (𝓝 (g x))) ∧
      (∀ x ∈ U, ‖g x - f 0 x‖ ≤ 2 * C) := by
  have htel : ∀ m k : ℕ, ∀ x ∈ U,
      ‖f (m + k) x - f m x‖ ≤ 2 * C * (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ k) := by
    intro m k
    induction k with
    | zero =>
        intro x _
        simp only [add_zero, sub_self, norm_zero, pow_zero, mul_zero, le_refl]
    | succ k ih =>
        intro x hx
        have h1 : f (m + (k + 1)) x - f m x =
            (f (m + k + 1) x - f (m + k) x) + (f (m + k) x - f m x) := by abel_nf
        rw [h1]
        have hst := hstep (m + k) x hx
        have hih := ih x hx
        rw [pow_add] at hst
        rw [pow_succ]
        exact (norm_add_le _ _).trans (by linarith)
  have hbound : ∀ m n : ℕ, m ≤ n → ∀ x ∈ U,
      ‖f n x - f m x‖ ≤ 2 * C * (1 / 2 : ℝ) ^ m := by
    intro m n hmn x hx
    have hnk : m + (n - m) = n := Nat.add_sub_of_le hmn
    rw [← hnk]
    refine (htel m (n - m) x hx).trans ?_
    have hle1 : 1 - (1 / 2 : ℝ) ^ (n - m) ≤ 1 := by
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (n - m) := by positivity
      linarith
    have hpre : 0 ≤ 2 * C * (1 / 2 : ℝ) ^ m := by positivity
    simpa [mul_one] using mul_le_mul_of_nonneg_left hle1 hpre
  have htend0 : Tendsto (fun m : ℕ ↦ 2 * C * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using h0.const_mul (2 * C)
  have hexN : ∀ ε > 0, ∃ N : ℕ, 2 * C * (1 / 2 : ℝ) ^ N < ε := by
    intro ε hε
    rcases (Metric.tendsto_atTop.mp htend0) ε hε with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hcauchy : ∀ x ∈ U, CauchySeq (fun m ↦ f m x) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hexN (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 : ‖f m x - f N x‖ ≤ 2 * C * (1 / 2 : ℝ) ^ N := hbound N m hm x hx
    have h2 : ‖f n x - f N x‖ ≤ 2 * C * (1 / 2 : ℝ) ^ N := hbound N n hn x hx
    have htri : dist (f m x) (f n x) ≤ ‖f m x - f N x‖ + ‖f n x - f N x‖ := by
      rw [dist_eq_norm]
      have heq : f m x - f n x = (f m x - f N x) - (f n x - f N x) := by abel_nf
      rw [heq]
      exact norm_sub_le _ _
    linarith
  have hlim : ∀ x : α, ∃ y : F, x ∈ U → Tendsto (fun m ↦ f m x) atTop (𝓝 y) := by
    intro x
    by_cases hx : x ∈ U
    · rcases cauchySeq_tendsto_of_complete (hcauchy x hx) with ⟨y, hy⟩
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  let g : α → F := fun x ↦ Classical.choose (hlim x)
  have hg_lim : ∀ x ∈ U, Tendsto (fun m ↦ f m x) atTop (𝓝 (g x)) :=
    fun x hx ↦ Classical.choose_spec (hlim x) hx
  have hg_tail : ∀ m : ℕ, ∀ x ∈ U, ‖g x - f m x‖ ≤ 2 * C * (1 / 2 : ℝ) ^ m := by
    intro m x hx
    have hconv : Tendsto (fun n ↦ ‖f n x - f m x‖) atTop (𝓝 ‖g x - f m x‖) :=
      ((hg_lim x hx).sub tendsto_const_nhds).norm
    exact le_of_tendsto hconv
      (Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦ hbound m n hmn x hx⟩)
  have hg_unif : TendstoUniformlyOn f g atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases hexN ε hε with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm x hx ↦ ?_⟩
    rw [dist_eq_norm]
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hle : 2 * C * (1 / 2 : ℝ) ^ m ≤ 2 * C * (1 / 2 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    exact (hg_tail m x hx).trans_lt (hle.trans_lt hN)
  refine ⟨g, hg_unif, hg_lim, fun x hx ↦ ?_⟩
  simpa only [pow_zero, mul_one] using hg_tail 0 x hx

/-- Direct Lagrangian-graph KAM convergence theorem on a complex strip: if the initial invariance
residuals on `complexStrip ι (P.s₁ / 2)` are bounded by `kamThreshold`, then the quadratic Newton
iteration converges to an exact real-analytic `2π`-periodic isotropic invariant torus
parameterization `(u, v)` on `complexStrip ι (P.s₁ / 4)`. -/
theorem kam_newton_converge (P : KamEnv ι)
    (hinit₁ : ∀ z ∈ complexStrip ι (P.s₁ / 2),
      ‖ofRealVec P.ω - gradAction P.H (z, ofRealVec P.y₀)‖ ≤
        kamThreshold P.γ P.τ (Fintype.card ι) P.s₁ P.derivBound P.κ P.ρStar)
    (hinit₂ : ∀ z ∈ complexStrip ι (P.s₁ / 2),
      ‖gradTheta P.H (z, ofRealVec P.y₀)‖ ≤
        kamThreshold P.γ P.τ (Fintype.card ι) P.s₁ P.derivBound P.κ P.ρStar) :
    ∃ u v : (ι → ℂ) → (ι → ℂ),
      AnalyticOnNhd ℂ u (complexStrip ι (P.s₁ / 4)) ∧
      AnalyticOnNhd ℂ v (complexStrip ι (P.s₁ / 4)) ∧
      IsTwoPiPeriodicOnC u (complexStrip ι (P.s₁ / 4)) ∧
      IsTwoPiPeriodicOnC v (complexStrip ι (P.s₁ / 4)) ∧
      IsRealVecOnReal u ∧
      IsRealVecOnReal v ∧
      (∀ z ∈ complexStrip ι (P.s₁ / 4),
        ‖u z‖ ≤ P.ρStar ∧ ‖v z‖ ≤ P.ρStar ∧
        ‖jac u z‖ ≤ P.ρStar ∧ ‖jac v z‖ ≤ P.ρStar) ∧
      (∀ z ∈ complexStrip ι (P.s₁ / 4),
        fderiv ℂ u z (ofRealVec P.ω) + ofRealVec P.ω =
          gradAction P.H (z + u z, ofRealVec P.y₀ + v z) ∧
        fderiv ℂ v z (ofRealVec P.ω) =
          -gradTheta P.H (z + u z, ofRealVec P.y₀ + v z)) ∧
      (∀ z ∈ complexStrip ι (P.s₁ / 4),
        (1 + jac u z)ᵀ * jac v z - (jac v z)ᵀ * (1 + jac u z) = 0) := by
  set d : ℕ := Fintype.card ι
  set N : ℕ := kamStepExp P.τ d
  set C : ℝ := kamStepConst P.γ P.τ d P.derivBound P.κ
  set M : ℝ := C * (24 / P.s₁) ^ N
  set B_step : ℝ := (2 : ℝ) ^ N
  set lam : ℝ := min (1 / 2) (P.ρStar / 4)
  set U_inf : Set (ι → ℂ) := complexStrip ι (P.s₁ / 4)
  have hd1 : 1 ≤ d := Fintype.card_pos
  have hC1 : 1 ≤ C := one_le_kamStepConst hd1 P.hderivBound P.hκ_ge
  have h24 : 1 ≤ 24 / P.s₁ := by
    rw [le_div_iff₀ P.hs₁_pos, one_mul]; linarith [P.hs₁_le]
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ h24)
  have hB1 : 1 ≤ B_step := one_le_pow₀ (by norm_num)
  have hM_pos : 0 < M := by linarith
  have hB_pos : 0 < B_step := by linarith
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by linarith [P.hρStar_pos])
  have hlam_half : lam ≤ 1 / 2 := min_le_left _ _
  have hlam_ρ : 2 * lam ≤ P.ρStar := by
    have h : lam ≤ P.ρStar / 4 := min_le_right _ _
    linarith [P.hρStar_pos]
  let sSeq : ℕ → ℝ := fun m ↦ P.s₁ / 4 + P.s₁ / (4 * (2 : ℝ) ^ m)
  let σSeq : ℕ → ℝ := fun m ↦ P.s₁ / (24 * (2 : ℝ) ^ m)
  let η : ℕ → ℝ := fun m ↦ lam ^ (2 ^ m) / (M * B_step ^ (m + 1))
  let ρSeq : ℕ → ℝ := fun m ↦ 2 * lam * (1 - (1 / 2 : ℝ) ^ m)
  have hs_pos_inf : 0 < P.s₁ / 4 := by linarith [P.hs₁_pos]
  have hs0 : sSeq 0 = P.s₁ / 2 := by simp only [sSeq, pow_zero, mul_one]; ring
  have hσ_pos : ∀ m : ℕ, 0 < σSeq m := fun m ↦ div_pos P.hs₁_pos (by positivity)
  have hs_step : ∀ m : ℕ, sSeq m - 3 * σSeq m = sSeq (m + 1) := fun m ↦ by
    simp only [sSeq, σSeq, pow_succ]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp; ring
  have hs_gt_inf : ∀ m : ℕ, P.s₁ / 4 < sSeq m := fun m ↦ by
    have hpos : 0 < P.s₁ / (4 * (2 : ℝ) ^ m) := div_pos P.hs₁_pos (by positivity)
    simp only [sSeq]; linarith
  have h3σ_lt : ∀ m : ℕ, 3 * σSeq m < sSeq m := fun m ↦ by
    linarith [hs_gt_inf (m + 1), hs_step m]
  have hscale : ∀ m : ℕ, C * (1 / σSeq m) ^ N = M * B_step ^ m := fun m ↦ by
    have hdiv : 1 / σSeq m = (24 / P.s₁) * (2 : ℝ) ^ m := by
      simp only [σSeq]
      have hs : P.s₁ ≠ 0 := P.hs₁_pos.ne'
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
    rw [hdiv, mul_pow, ← mul_assoc]
    have hp : ((2 : ℝ) ^ m) ^ N = B_step ^ m := by simp only [B_step, ← pow_mul, mul_comm]
    rw [hp]
  have hη0 : η 0 = kamThreshold P.γ P.τ d P.s₁ P.derivBound P.κ P.ρStar := by
    simp only [η, pow_zero, pow_one, zero_add, kamThreshold, lam, M, B_step, C, N]
  have hη_step : ∀ m : ℕ, C * (1 / σSeq m) ^ N * (η m) ^ 2 = η (m + 1) := fun m ↦ by
    rw [hscale m]
    simp only [η]
    have hM0 : M ≠ 0 := hM_pos.ne'
    have hB0 : B_step ≠ 0 := hB_pos.ne'
    have hBm0 : B_step ^ m ≠ 0 := pow_ne_zero m hB0
    have hlam_sq : (lam ^ (2 ^ m)) ^ 2 = lam ^ (2 ^ (m + 1)) := by rw [← pow_mul, pow_succ]
    rw [div_pow, hlam_sq, mul_pow]
    have hBpow : (B_step ^ (m + 1)) ^ 2 = B_step ^ m * B_step ^ (m + 1 + 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hBpow]
    field_simp
  have hlam_pow_le : ∀ m : ℕ, lam ^ (2 ^ m) ≤ lam * (1 / 2 : ℝ) ^ m := fun m ↦ by
    have hsub : 2 ^ m = 1 + (2 ^ m - 1) := (Nat.add_sub_of_le Nat.one_le_two_pow).symm
    have hm_le : m ≤ 2 ^ m - 1 := by have h := nat_succ_le_two_pow m; omega
    conv_lhs => rw [hsub]
    rw [pow_add, pow_one]
    refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
    exact (pow_le_pow_left₀ hlam_pos.le hlam_half _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le)
  have hδ_le : ∀ m : ℕ, C * (1 / σSeq m) ^ N * η m ≤ lam * (1 / 2 : ℝ) ^ m := fun m ↦ by
    rw [hscale m]
    have hEq : M * B_step ^ m * η m = lam ^ (2 ^ m) / B_step := by
      simp only [η, pow_succ]
      have hM0 : M ≠ 0 := hM_pos.ne'
      have hB0 : B_step ≠ 0 := hB_pos.ne'
      have hBm0 : B_step ^ m ≠ 0 := pow_ne_zero m hB0
      field_simp
    rw [hEq]
    exact (div_le_self (by positivity) hB1).trans (hlam_pow_le m)
  have hρ_step : ∀ m : ℕ, ρSeq m + lam * (1 / 2 : ℝ) ^ m = ρSeq (m + 1) := fun m ↦ by
    simp only [ρSeq, pow_succ]; ring
  have hρ_le_star : ∀ m : ℕ, ρSeq m ≤ P.ρStar := fun m ↦ by
    have h1 : 1 - (1 / 2 : ℝ) ^ m ≤ 1 := by
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
      linarith
    have h2 : ρSeq m ≤ 2 * lam := by
      simpa only [ρSeq, mul_one] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * lam)
    exact h2.trans hlam_ρ
  have hη_tend0 : Tendsto η atTop (𝓝 0) := by
    have htop : Tendsto (fun m : ℕ ↦ lam * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero] using h0.const_mul lam
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun m ↦ by simp only [η]; positivity) (fun m ↦ ?_)
    have hden : 1 ≤ M * B_step ^ (m + 1) := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hB1)
    exact (div_le_self (by positivity) hden).trans (hlam_pow_le m)
  -- Initial approximation T₀ with u = 0, v = 0
  let T₀ : TorusApprox P :=
    { s := P.s₁ / 2, e := η 0, ρ := 0
      hs_pos := half_pos P.hs₁_pos, hs_le := le_rfl
      he_nonneg := by simp only [η]; positivity
      hρ_nonneg := le_rfl, hρ_le := P.hρStar_pos.le
      u := fun _ ↦ 0, v := fun _ ↦ 0
      hu_diff := differentiableOn_const 0, hv_diff := differentiableOn_const 0
      hu_per := fun _ _ _ ↦ rfl, hv_per := fun _ _ _ ↦ rfl
      hu_real := fun _ _ ↦ Complex.zero_im, hv_real := fun _ _ ↦ Complex.zero_im
      hu_bd := fun _ _ ↦ by simp, hv_bd := fun _ _ ↦ by simp
      hDu_bd := fun z _ ↦ by rw [jac_zero, norm_zero]
      hDv_bd := fun z _ ↦ by rw [jac_zero, norm_zero]
      hE₁_bd := fun z hz ↦ by
        rw [fderiv_const_apply (0 : ι → ℂ), zero_apply, zero_add,
          add_zero, add_zero, hη0]
        exact hinit₁ z hz
      hE₂_bd := fun z hz ↦ by
        rw [fderiv_const_apply (0 : ι → ℂ), zero_apply, zero_add,
          add_zero, add_zero, hη0]
        exact hinit₂ z hz }
  -- Inductive sequence of TorusApprox P
  let State (m : ℕ) := { T : TorusApprox P // T.s = sSeq m ∧ T.e = η m ∧ T.ρ ≤ ρSeq m }
  have hstep_ok : ∀ (m : ℕ) (x : State m),
      ∃ T' : TorusApprox P,
        T'.s = x.1.s - 3 * σSeq m ∧
        T'.e = C * (1 / σSeq m) ^ N * x.1.e ^ 2 ∧
        T'.ρ = x.1.ρ + C * (1 / σSeq m) ^ N * x.1.e ∧
        (∀ z ∈ complexStrip ι (x.1.s - 3 * σSeq m),
          ‖T'.u z - x.1.u z‖ ≤ C * (1 / σSeq m) ^ N * x.1.e ∧
          ‖T'.v z - x.1.v z‖ ≤ C * (1 / σSeq m) ^ N * x.1.e ∧
          ‖jac T'.u z - jac x.1.u z‖ ≤ C * (1 / σSeq m) ^ N * x.1.e ∧
          ‖jac T'.v z - jac x.1.v z‖ ≤ C * (1 / σSeq m) ^ N * x.1.e) := by
    intro m x
    have h3 : 3 * σSeq m < x.1.s := by rw [x.2.1]; exact h3σ_lt m
    have hbd : x.1.ρ + C * (1 / σSeq m) ^ N * x.1.e ≤ P.ρStar := by
      rw [x.2.2.1]
      exact (add_le_add x.2.2.2 (hδ_le m)).trans ((hρ_step m).le.trans (hρ_le_star (m + 1)))
    exact kam_newton_step x.1 (hσ_pos m) h3 hbd
  let seq : (m : ℕ) → State m :=
    Nat.rec
      ⟨T₀, hs0.symm, rfl, by simp only [T₀, ρSeq, pow_zero, sub_self, mul_zero, le_rfl]⟩
      fun m prev ↦
        let h := Classical.choose_spec (hstep_ok m prev)
        ⟨Classical.choose (hstep_ok m prev),
          by rw [h.1, prev.2.1, hs_step m],
          by rw [h.2.1, prev.2.2.1, hη_step m],
          by
            rw [h.2.2.1, prev.2.2.1]
            exact (add_le_add prev.2.2.2 (hδ_le m)).trans_eq (hρ_step m)⟩
  let uSeq : ℕ → (ι → ℂ) → (ι → ℂ) := fun m ↦ (seq m).1.u
  let vSeq : ℕ → (ι → ℂ) → (ι → ℂ) := fun m ↦ (seq m).1.v
  let DuSeq : ℕ → (ι → ℂ) → ((ι → ℂ) →L[ℂ] (ι → ℂ)) := fun m z ↦ fderiv ℂ (uSeq m) z
  let DvSeq : ℕ → (ι → ℂ) → ((ι → ℂ) →L[ℂ] (ι → ℂ)) := fun m z ↦ fderiv ℂ (vSeq m) z
  have hU_sub : ∀ m : ℕ, U_inf ⊆ complexStrip ι (seq m).1.s := fun m ↦ by
    rw [(seq m).2.1]
    exact complexStrip_mono (hs_gt_inf m).le
  have hstep_bd : ∀ m : ℕ, ∀ z ∈ U_inf,
      ‖uSeq (m + 1) z - uSeq m z‖ ≤ lam * (1 / 2 : ℝ) ^ m ∧
      ‖vSeq (m + 1) z - vSeq m z‖ ≤ lam * (1 / 2 : ℝ) ^ m ∧
      ‖DuSeq (m + 1) z - DuSeq m z‖ ≤ lam * (1 / 2 : ℝ) ^ m ∧
      ‖DvSeq (m + 1) z - DvSeq m z‖ ≤ lam * (1 / 2 : ℝ) ^ m := by
    intro m z hz
    have hsp := Classical.choose_spec (hstep_ok m (seq m))
    have hz' : z ∈ complexStrip ι ((seq m).1.s - 3 * σSeq m) := by
      rw [(seq m).2.1, hs_step m]
      exact complexStrip_mono (hs_gt_inf (m + 1)).le hz
    have h4 := hsp.2.2.2 z hz'
    have heq_e : C * (1 / σSeq m) ^ N * (seq m).1.e ≤ lam * (1 / 2 : ℝ) ^ m := by
      rw [(seq m).2.2.1]; exact hδ_le m
    have hnorm_fd : ∀ f g : (ι → ℂ) → (ι → ℂ),
        ‖fderiv ℂ f z - fderiv ℂ g z‖ = ‖jac f z - jac g z‖ := fun f g ↦ by
      rw [← Matrix.linfty_opNorm_toMatrix (fderiv ℂ f z - fderiv ℂ g z)]
      have h : LinearMap.toMatrix' (fderiv ℂ f z - fderiv ℂ g z).toLinearMap =
          jac f z - jac g z := by
        rw [← toMatrixCLM_apply, map_sub]; rfl
      rw [h]
    refine ⟨h4.1.trans heq_e, h4.2.1.trans heq_e, ?_, ?_⟩
    · rw [hnorm_fd]; exact h4.2.2.1.trans heq_e
    · rw [hnorm_fd]; exact h4.2.2.2.trans heq_e
  -- Uniform convergence of uSeq, vSeq, DuSeq, DvSeq on U_inf
  rcases exists_tendstoUniformlyOn_of_le_geometric hlam_pos.le
      (fun m z hz ↦ (hstep_bd m z hz).1) with ⟨u, _, hu_lim, hu_bd0⟩
  rcases exists_tendstoUniformlyOn_of_le_geometric hlam_pos.le
      (fun m z hz ↦ (hstep_bd m z hz).2.1) with ⟨v, _, hv_lim, hv_bd0⟩
  rcases exists_tendstoUniformlyOn_of_le_geometric hlam_pos.le
      (fun m z hz ↦ (hstep_bd m z hz).2.2.1) with ⟨Du, hDu_unif, hDu_lim, hDu_bd0⟩
  rcases exists_tendstoUniformlyOn_of_le_geometric hlam_pos.le
      (fun m z hz ↦ (hstep_bd m z hz).2.2.2) with ⟨Dv, hDv_unif, hDv_lim, hDv_bd0⟩
  have hopen_inf : IsOpen U_inf := isOpen_complexStrip (P.s₁ / 4)
  have hu_fderiv : ∀ z ∈ U_inf, HasFDerivAt u (Du z) z := fun z hz ↦
    hasFDerivAt_of_tendstoUniformlyOn hopen_inf hDu_unif
      (fun m w hw ↦ ((seq m).1.hu_diff w (hU_sub m hw)).differentiableAt
        ((isOpen_complexStrip (seq m).1.s).mem_nhds (hU_sub m hw)) |>.hasFDerivAt)
      hu_lim hz
  have hv_fderiv : ∀ z ∈ U_inf, HasFDerivAt v (Dv z) z := fun z hz ↦
    hasFDerivAt_of_tendstoUniformlyOn hopen_inf hDv_unif
      (fun m w hw ↦ ((seq m).1.hv_diff w (hU_sub m hw)).differentiableAt
        ((isOpen_complexStrip (seq m).1.s).mem_nhds (hU_sub m hw)) |>.hasFDerivAt)
      hv_lim hz
  have hu_diff : DifferentiableOn ℂ u U_inf :=
    fun z hz ↦ (hu_fderiv z hz).differentiableAt.differentiableWithinAt
  have hv_diff : DifferentiableOn ℂ v U_inf :=
    fun z hz ↦ (hv_fderiv z hz).differentiableAt.differentiableWithinAt
  have hper_lim : ∀ (fSeq : ℕ → (ι → ℂ) → (ι → ℂ)) (f : (ι → ℂ) → (ι → ℂ)),
      (∀ z ∈ U_inf, Tendsto (fun m ↦ fSeq m z) atTop (𝓝 (f z))) →
      (∀ m, IsTwoPiPeriodicOnC (fSeq m) (complexStrip ι (seq m).1.s)) →
      IsTwoPiPeriodicOnC f U_inf := fun fSeq f hlim hper z hz k ↦ by
    have hz' : z + twoPiLatticeComplex k ∈ U_inf := add_twoPiLatticeComplex_mem_complexStrip hz k
    have h2 : Tendsto (fun m ↦ fSeq m (z + twoPiLatticeComplex k)) atTop (𝓝 (f z)) := by
      have heq : (fun m ↦ fSeq m (z + twoPiLatticeComplex k)) = fun m ↦ fSeq m z :=
        funext fun m ↦ hper m z (hU_sub m hz) k
      rw [heq]; exact hlim z hz
    exact tendsto_nhds_unique (hlim _ hz') h2
  have hreal_lim : ∀ (fSeq : ℕ → (ι → ℂ) → (ι → ℂ)) (f : (ι → ℂ) → (ι → ℂ)),
      (∀ z ∈ U_inf, Tendsto (fun m ↦ fSeq m z) atTop (𝓝 (f z))) →
      (∀ m, IsRealVecOnReal (fSeq m)) → IsRealVecOnReal f := fun fSeq f hlim hreal i x ↦ by
    have hx : ofRealVec x ∈ U_inf := ofRealVec_mem_complexStrip hs_pos_inf x
    have h1 : Tendsto (fun m ↦ (fSeq m (ofRealVec x) i).im) atTop (𝓝 ((f (ofRealVec x) i).im)) :=
      Complex.continuous_im.continuousAt.tendsto.comp
        ((continuous_apply i).continuousAt.tendsto.comp (hlim (ofRealVec x) hx))
    have h2 : (fun m ↦ (fSeq m (ofRealVec x) i).im) = fun _ ↦ (0 : ℝ) :=
      funext fun m ↦ hreal m i x
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hu_per : IsTwoPiPeriodicOnC u U_inf := hper_lim uSeq u hu_lim (fun m ↦ (seq m).1.hu_per)
  have hv_per : IsTwoPiPeriodicOnC v U_inf := hper_lim vSeq v hv_lim (fun m ↦ (seq m).1.hv_per)
  have hu_real : IsRealVecOnReal u := hreal_lim uSeq u hu_lim (fun m ↦ (seq m).1.hu_real)
  have hv_real : IsRealVecOnReal v := hreal_lim vSeq v hv_lim (fun m ↦ (seq m).1.hv_real)
  have hu_bd : ∀ z ∈ U_inf, ‖u z‖ ≤ P.ρStar := fun z hz ↦ by
    have h1 := hu_bd0 z hz; change ‖u z - 0‖ ≤ _ at h1; rw [sub_zero] at h1; exact h1.trans hlam_ρ
  have hv_bd : ∀ z ∈ U_inf, ‖v z‖ ≤ P.ρStar := fun z hz ↦ by
    have h1 := hv_bd0 z hz; change ‖v z - 0‖ ≤ _ at h1; rw [sub_zero] at h1; exact h1.trans hlam_ρ
  have hDu_bd : ∀ z ∈ U_inf, ‖jac u z‖ ≤ P.ρStar := fun z hz ↦ by
    rw [norm_jac, (hu_fderiv z hz).fderiv]
    have h0 : DuSeq 0 z = 0 := fderiv_const_apply (0 : ι → ℂ)
    have h1 := hDu_bd0 z hz; rw [h0, sub_zero] at h1; exact h1.trans hlam_ρ
  have hDv_bd : ∀ z ∈ U_inf, ‖jac v z‖ ≤ P.ρStar := fun z hz ↦ by
    rw [norm_jac, (hv_fderiv z hz).fderiv]
    have h0 : DvSeq 0 z = 0 := fderiv_const_apply (0 : ι → ℂ)
    have h1 := hDv_bd0 z hz; rw [h0, sub_zero] at h1; exact h1.trans hlam_ρ
  have hK_mem : ∀ z ∈ U_inf, (z + u z, ofRealVec P.y₀ + v z) ∈ P.U1 := fun z hz ↦ by
    rw [KamEnv.U1_def]
    refine ⟨fun i ↦ ?_, ?_⟩
    · change |(z i + u z i).im| < P.s₁
      have hu_im : |(u z i).im| ≤ P.ρStar :=
        (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm (u z) i).trans (hu_bd z hz))
      have htri : |(z i + u z i).im| ≤ |(z i).im| + |(u z i).im| := by
        rw [Complex.add_im]; exact abs_add_le _ _
      have hzi : |(z i).im| < P.s₁ / 4 := (mem_complexStrip_iff.mp hz) i
      linarith [P.hρStar_s, P.hs₁_pos]
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (hv_bd z hz).trans_lt (P.hρStar_r.trans_lt (half_lt_self P.hr₁_pos))
  -- Exact invariance equations E₁ = 0 and E₂ = 0 on U_inf
  have hE_zero : ∀ z ∈ U_inf,
      fderiv ℂ u z (ofRealVec P.ω) + ofRealVec P.ω -
        gradAction P.H (z + u z, ofRealVec P.y₀ + v z) = 0 ∧
      fderiv ℂ v z (ofRealVec P.ω) +
        gradTheta P.H (z + u z, ofRealVec P.y₀ + v z) = 0 := by
    intro z hz
    have hK_lim : Tendsto (fun m ↦ (z + uSeq m z, ofRealVec P.y₀ + vSeq m z)) atTop
        (𝓝 (z + u z, ofRealVec P.y₀ + v z)) :=
      (tendsto_const_nhds.add (hu_lim z hz)).prodMk_nhds (tendsto_const_nhds.add (hv_lim z hz))
    have hga_cont : ContinuousAt (gradAction P.H) (z + u z, ofRealVec P.y₀ + v z) :=
      (analyticOnNhd_gradAction P.isOpen_U1 P.hH_an _ (hK_mem z hz)).continuousAt
    have hgt_cont : ContinuousAt (gradTheta P.H) (z + u z, ofRealVec P.y₀ + v z) :=
      (analyticOnNhd_gradTheta P.isOpen_U1 P.hH_an _ (hK_mem z hz)).continuousAt
    let evω := ContinuousLinearMap.apply ℂ (ι → ℂ) (ofRealVec P.ω)
    have hdu_ω : Tendsto (fun m ↦ DuSeq m z (ofRealVec P.ω)) atTop
        (𝓝 (fderiv ℂ u z (ofRealVec P.ω))) := by
      rw [(hu_fderiv z hz).fderiv]
      exact evω.continuous.continuousAt.tendsto.comp (hDu_lim z hz)
    have hdv_ω : Tendsto (fun m ↦ DvSeq m z (ofRealVec P.ω)) atTop
        (𝓝 (fderiv ℂ v z (ofRealVec P.ω))) := by
      rw [(hv_fderiv z hz).fderiv]
      exact evω.continuous.continuousAt.tendsto.comp (hDv_lim z hz)
    have h1_le : ‖fderiv ℂ u z (ofRealVec P.ω) + ofRealVec P.ω -
        gradAction P.H (z + u z, ofRealVec P.y₀ + v z)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto
        ((hdu_ω.add tendsto_const_nhds).sub (hga_cont.tendsto.comp hK_lim)).norm
        hη_tend0 (Filter.Eventually.of_forall fun m ↦ by
          rw [← (seq m).2.2.1]; exact (seq m).1.hE₁_bd z (hU_sub m hz))
    have h2_le : ‖fderiv ℂ v z (ofRealVec P.ω) +
        gradTheta P.H (z + u z, ofRealVec P.y₀ + v z)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto (hdv_ω.add (hgt_cont.tendsto.comp hK_lim)).norm
        hη_tend0 (Filter.Eventually.of_forall fun m ↦ by
          rw [← (seq m).2.2.1]; exact (seq m).1.hE₂_bd z (hU_sub m hz))
    exact ⟨norm_le_zero_iff.mp h1_le, norm_le_zero_iff.mp h2_le⟩
  -- Build exact limit TorusApprox with e = 0 to deduce analyticity and exact isotropy Ω = 0
  let T_inf : TorusApprox P :=
    { s := P.s₁ / 4, e := 0, ρ := P.ρStar
      hs_pos := hs_pos_inf, hs_le := by linarith [P.hs₁_pos]
      he_nonneg := le_rfl, hρ_nonneg := P.hρStar_pos.le, hρ_le := le_rfl
      u := u, v := v, hu_diff := hu_diff, hv_diff := hv_diff
      hu_per := hu_per, hv_per := hv_per, hu_real := hu_real, hv_real := hv_real
      hu_bd := hu_bd, hv_bd := hv_bd, hDu_bd := hDu_bd, hDv_bd := hDv_bd
      hE₁_bd := fun z hz ↦ by rw [(hE_zero z hz).1, norm_zero]
      hE₂_bd := fun z hz ↦ by rw [(hE_zero z hz).2, norm_zero] }
  have hΩ_zero : ∀ z ∈ U_inf,
      (1 + jac u z)ᵀ * jac v z - (jac v z)ᵀ * (1 + jac u z) = 0 := by
    intro z hz
    let M_im : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ |(z i).im|)
    have hM_im_lt : M_im < P.s₁ / 4 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (mem_complexStrip_iff.mp hz) i
    have hM_im_nn : 0 ≤ M_im := by
      rcases Finset.univ_nonempty (α := ι) with ⟨i₀, hi₀⟩
      exact (abs_nonneg _).trans (Finset.le_sup' (fun i : ι ↦ |(z i).im|) hi₀)
    let σ : ℝ := (P.s₁ / 4 - M_im) / 2
    have hσ_pos' : 0 < σ := by simp only [σ]; linarith
    have hσ_lt' : σ < T_inf.s := by change σ < P.s₁ / 4; simp only [σ]; linarith
    have hz' : z ∈ complexStrip ι (T_inf.s - σ) := by
      rw [mem_complexStrip_iff]
      intro i
      have hi : |(z i).im| ≤ M_im := Finset.le_sup' (fun j : ι ↦ |(z j).im|) (Finset.mem_univ i)
      change |(z i).im| < P.s₁ / 4 - σ
      simp only [σ]; linarith
    have hbd := kam_omega_bound T_inf hσ_pos' hσ_lt' z hz'
    change ‖T_inf.Ω z‖ ≤ _ * (0 : ℝ) at hbd
    rw [mul_zero] at hbd
    have hzero : T_inf.Ω z = 0 := norm_le_zero_iff.mp hbd
    simpa only [TorusApprox.Ω_def, TorusApprox.A_def, TorusApprox.B_def] using hzero
  refine ⟨u, v, T_inf.hu_an, T_inf.hv_an, hu_per, hv_per, hu_real, hv_real,
    fun z hz ↦ ⟨hu_bd z hz, hv_bd z hz, hDu_bd z hz, hDv_bd z hz⟩,
    fun z hz ↦ ⟨sub_eq_zero.mp (hE_zero z hz).1, eq_neg_of_add_eq_zero_left (hE_zero z hz).2⟩,
    hΩ_zero⟩

end KamConvergence

end

end Dynamics

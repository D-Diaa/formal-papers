module

public import PaperLib.Analysis.PDE.Vlasov.GravitationalExitTimes
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Dynamics.Flow.Variational

/-!
# Gravitational Velocity-to-Boundary-Time Change of Variables
`C¹` regularity of gravitational boundary exit times, variational contraction estimates along
parabolic arches, two-sided Jacobian determinant bounds, local diffeomorphism and global
injectivity of the velocity-to-boundary-time maps on the universal cover, and Lebesgue and Bochner
integral change-of-variables inequalities on lattice-indexed and cycle-truncated velocity branches.

## Main declarations
- Coordinates, maps, branches, symmetry: `KineticTransport.bdryTimeEquiv`,
  `KineticTransport.gravVelToBdryTime`, `KineticTransport.gravVelToFwdBdryTime`,
  `KineticTransport.gravVelBranch`, `KineticTransport.gravFwdVelBranch`,
  `KineticTransport.gravCycleVelBranch`, `KineticTransport.gravCharFlow_neg_time_rev`.
- Regularity, variational bounds, determinants: `KineticTransport.contDiffAt_gravBackwardExitTime`,
  `KineticTransport.contDiffAt_gravVelToBdryTime`, `KineticTransport.arch_exp_integral_le`,
  `KineticTransport.fderiv_gravCharPos_vel_perturbation_le`,
  `KineticTransport.det_fderiv_gravVelToBdryTime`,
  `KineticTransport.abs_det_fderiv_gravVelToBdryTime_bounds`.
- Bijectivity, COV inequalities, non-vacuity: `KineticTransport.gravVelToBdryTime_local_bijective`,
  `KineticTransport.gravVelToBdryTime_injOn`, `KineticTransport.gravVelBranch_cov_lintegral_le`,
  `KineticTransport.gravVelBranch_cov_integral_le`,
  `KineticTransport.gravFwdVelBranch_cov_lintegral_le`,
  `KineticTransport.gravCycleVelBranch_cov_pullback_lintegral_le`,
  `KineticTransport.exists_isGravPotential_small_perturbation`.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology Real ENNReal

namespace KineticTransport
variable {g ϱ₁ ϱ₂ ϱ₃ : ℝ} {φ : Pos3 → ℝ}

/-! ### 1. Boundary-Time Coordinates, Maps, and Velocity Branches -/

/-- Canonical linear equivalence identifying `(Fin 2 → ℝ) × ℝ` with `Vel3`. -/
noncomputable def bdryTimeEquiv : ((Fin 2 → ℝ) × ℝ) ≃L[ℝ] Vel3 :=
  ({ toFun := fun p ↦ WithLp.toLp 2 ![p.1 0, p.1 1, p.2]
     invFun := fun v ↦ (fun i : Fin 2 ↦ v ⟨i.1, by omega⟩, v 2)
     map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
     map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
     left_inv := fun p ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl
     right_inv := fun v ↦ by ext i; fin_cases i <;> rfl } :
    ((Fin 2 → ℝ) × ℝ) ≃ₗ[ℝ] Vel3).toContinuousLinearEquiv
theorem bdryTimeEquiv_def :
    (bdryTimeEquiv : (Fin 2 → ℝ) × ℝ → Vel3) = fun p ↦ WithLp.toLp 2 ![p.1 0, p.1 1, p.2] := by rfl
@[simp] theorem bdryTimeEquiv_apply (p : (Fin 2 → ℝ) × ℝ) (i : Fin 3) :
    bdryTimeEquiv p i = (![p.1 0, p.1 1, p.2] : Fin 3 → ℝ) i := by rfl
@[simp] theorem bdryTimeEquiv_symm_apply (v : Vel3) :
    bdryTimeEquiv.symm v = (fun i : Fin 2 ↦ v ⟨i.1, by omega⟩, v 2) := by rfl

/-- `bdryTimeEquiv` preserves Lebesgue volume between `(Fin 2 → ℝ) × ℝ` and `Vel3`. -/
theorem measurePreserving_bdryTimeEquiv : MeasurePreserving bdryTimeEquiv volume volume := by
  have hcomp := ((PiLp.volume_preserving_toLp (Fin 3)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure (Fin 2 → ℝ))) (ν := volume))
  rwa [show (((@WithLp.toLp 2 (Fin 3 → ℝ)) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm) ∘ Prod.swap) = bdryTimeEquiv by
    funext p; ext i; fin_cases i <;> simp [Fin.insertNth, Fin.succAboveCases]] at hcomp
section WithPotential
variable (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)

/-- Backward velocity-to-boundary-time map `v ↦ (x_{b, 0}, x_{b, 1}, t_b)` on the cover. -/
noncomputable def gravVelToBdryTime (x : Pos3) (v : Vel3) : (Fin 2 → ℝ) × ℝ :=
  (fun i ↦ gravXbCover hφ x v ⟨i.1, by omega⟩, gravBackwardExitTime hφ x v)
theorem gravVelToBdryTime_def (x : Pos3) : gravVelToBdryTime hφ x =
    fun v ↦ (fun i ↦ gravXbCover hφ x v ⟨i.1, by omega⟩, gravBackwardExitTime hφ x v) := by rfl
@[simp] theorem gravVelToBdryTime_apply (x : Pos3) (v : Vel3) : gravVelToBdryTime hφ x v =
    (fun i ↦ gravXbCover hφ x v ⟨i.1, by omega⟩, gravBackwardExitTime hφ x v) := by rfl
/-- Forward velocity-to-boundary-time map `v ↦ (x_{f, 0}, x_{f, 1}, t_f)` on the cover. -/
noncomputable def gravVelToFwdBdryTime (x : Pos3) (v : Vel3) : (Fin 2 → ℝ) × ℝ :=
  (fun i ↦ gravXfCover hφ x v ⟨i.1, by omega⟩, gravForwardExitTime hφ x v)
theorem gravVelToFwdBdryTime_def (x : Pos3) : gravVelToFwdBdryTime hφ x =
    fun v ↦ (fun i ↦ gravXfCover hφ x v ⟨i.1, by omega⟩, gravForwardExitTime hφ x v) := by rfl
@[simp] theorem gravVelToFwdBdryTime_apply (x : Pos3) (v : Vel3) : gravVelToFwdBdryTime hφ x v =
    (fun i ↦ gravXfCover hφ x v ⟨i.1, by omega⟩, gravForwardExitTime hφ x v) := by rfl
/-- Lattice-indexed backward velocity branch whose lifted backward hit lies in `[m,m+1)×[n,n+1)`. -/
def gravVelBranch (x : Pos3) (m n : ℤ) : Set Vel3 :=
  {v ∈ outgoingVelSet |
    (fun i : Fin 2 ↦ gravXbCover hφ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈ unitSquare}
theorem gravVelBranch_def (x : Pos3) (m n : ℤ) : gravVelBranch hφ x m n = {v ∈ outgoingVelSet |
    (fun i : Fin 2 ↦ gravXbCover hφ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈
      unitSquare} := by rfl
@[simp] theorem mem_gravVelBranch_iff (x : Pos3) (m n : ℤ) (v : Vel3) :
    v ∈ gravVelBranch hφ x m n ↔ v ∈ outgoingVelSet ∧
      (fun i : Fin 2 ↦ gravXbCover hφ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈
        unitSquare := by rfl
theorem gravVelBranch_subset_outgoingVelSet (x : Pos3) (m n : ℤ) :
    gravVelBranch hφ x m n ⊆ outgoingVelSet := fun _ hv ↦ hv.1
/-- Lattice-indexed forward velocity branch whose lifted forward hit lies in `[m,m+1)×[n,n+1)`. -/
def gravFwdVelBranch (x : Pos3) (m n : ℤ) : Set Vel3 :=
  {v ∈ incomingVelSet |
    (fun i : Fin 2 ↦ gravXfCover hφ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈ unitSquare}
theorem gravFwdVelBranch_def (x : Pos3) (m n : ℤ) : gravFwdVelBranch hφ x m n =
    {v ∈ incomingVelSet | (fun i : Fin 2 ↦ gravXfCover hφ x v ⟨i.1, by omega⟩ -
      ![(m : ℝ), (n : ℝ)] i) ∈ unitSquare} := by rfl
@[simp] theorem mem_gravFwdVelBranch_iff (x : Pos3) (m n : ℤ) (v : Vel3) :
    v ∈ gravFwdVelBranch hφ x m n ↔ v ∈ incomingVelSet ∧
      (fun i : Fin 2 ↦ gravXfCover hφ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈
        unitSquare := by rfl
theorem gravFwdVelBranch_subset_incomingVelSet (x : Pos3) (m n : ℤ) :
    gravFwdVelBranch hφ x m n ⊆ incomingVelSet := fun _ hv ↦ hv.1
/-- Cycle-truncated backward velocity branch restricting exit times strictly below `t_j`. -/
def gravCycleVelBranch (x : Pos3) (t_j : ℝ) (m n : ℤ) : Set Vel3 :=
  {v ∈ gravVelBranch hφ x m n | gravBackwardExitTime hφ x v < t_j}
theorem gravCycleVelBranch_def (x : Pos3) (t_j : ℝ) (m n : ℤ) : gravCycleVelBranch hφ x t_j m n =
    {v ∈ gravVelBranch hφ x m n | gravBackwardExitTime hφ x v < t_j} := by rfl
@[simp] theorem mem_gravCycleVelBranch_iff (x : Pos3) (t_j : ℝ) (m n : ℤ) (v : Vel3) :
    v ∈ gravCycleVelBranch hφ x t_j m n ↔
      v ∈ gravVelBranch hφ x m n ∧ gravBackwardExitTime hφ x v < t_j := by rfl
theorem gravCycleVelBranch_subset_gravVelBranch (x : Pos3) (t_j : ℝ) (m n : ℤ) :
    gravCycleVelBranch hφ x t_j m n ⊆ gravVelBranch hφ x m n := fun _ hv ↦ hv.1
/-! ### 2. Time-Reversal Symmetry of Gravitational Characteristics -/
/-- Exact time-reversal symmetry of the gravitational Hamiltonian flow. -/
theorem gravCharFlow_neg_time_rev (τ : ℝ) (x : Pos3) (v : Vel3) :
    gravCharFlow hφ (-τ) (x, -v) =
      ((gravCharFlow hφ τ (x, v)).1, -(gravCharFlow hφ τ (x, v)).2) := by
  let γ : ℝ → Pos3 × Vel3 := fun s ↦
    ((gravCharFlow hφ (-s) (x, -v)).1, -(gravCharFlow hφ (-s) (x, -v)).2)
  have hγ : ∀ s : ℝ, HasDerivAt γ (gravPhaseField g φ (γ s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ (gravCharFlow hφ (-r) (x, -v)).1)
        (-(gravCharFlow hφ (-s) (x, -v)).2) s := by
      simpa only [Function.comp_def, gravCharPos_apply, gravCharVel_apply, sub_zero, neg_smul,
        one_smul] using (hasDerivAt_gravCharPos hφ 0 x (-v) (-s)).scomp s (hasDerivAt_neg s)
    have h2 : HasDerivAt (fun r ↦ -(gravCharFlow hφ (-r) (x, -v)).2)
        (-gradient (totalGravPotential g φ) (gravCharFlow hφ (-s) (x, -v)).1) s := by
      simpa only [Pi.neg_def, Function.comp_def, gravCharPos_apply, gravCharVel_apply, sub_zero,
        neg_smul, one_smul, neg_neg] using
        ((hasDerivAt_gravCharVel hφ 0 x (-v) (-s)).scomp s (hasDerivAt_neg s)).neg
    simpa only [γ, gravPhaseField_apply] using h1.prodMk h2
  have heq := TauCeti.eq_flowOfLipschitz (lipschitzWith_gravPhaseField hφ) hγ τ
  rw [show γ 0 = (x, v) by simp [γ, gravCharFlow_zero],
    (gravCharFlow_apply hφ τ (x, v)).symm] at heq
  exact Prod.ext (by simpa [γ] using congrArg Prod.fst heq)
    (neg_eq_iff_eq_neg.mp (by simpa [γ] using congrArg Prod.snd heq))
theorem gravCharPos_neg_vel (τ : ℝ) (x : Pos3) (v : Vel3) :
    gravCharPos hφ (-τ) 0 x (-v) = gravCharPos hφ τ 0 x v := by
  simpa [gravCharPos_apply] using congrArg Prod.fst (gravCharFlow_neg_time_rev hφ τ x v)
theorem gravCharVel_neg_vel (τ : ℝ) (x : Pos3) (v : Vel3) :
    gravCharVel hφ (-τ) 0 x (-v) = -gravCharVel hφ τ 0 x v := by
  simpa [gravCharVel_apply] using congrArg Prod.snd (gravCharFlow_neg_time_rev hφ τ x v)
theorem gravForwardExitTime_eq_backward_neg (x : Pos3) (v : Vel3) :
    gravForwardExitTime hφ x v = gravBackwardExitTime hφ x (-v) := by
  rw [gravForwardExitTime_apply, gravBackwardExitTime_apply]; congr 1; ext s
  simp only [mem_ofPred_eq]
  exact ⟨fun ⟨hs, h⟩ ↦ ⟨hs, fun τ hτ ↦ by rw [gravCharPos_neg_vel]; exact h τ hτ⟩,
    fun ⟨hs, h⟩ ↦ ⟨hs, fun τ hτ ↦ by rw [← gravCharPos_neg_vel]; exact h τ hτ⟩⟩
theorem gravXfCover_eq_xb_neg (x : Pos3) (v : Vel3) :
    gravXfCover hφ x v = gravXbCover hφ x (-v) := by
  rw [gravXfCover_apply, gravXbCover_apply, ← gravForwardExitTime_eq_backward_neg,
    gravCharPos_neg_vel]
theorem gravVfCover_eq_neg_vb_neg (x : Pos3) (v : Vel3) :
    gravVfCover hφ x v = -gravVbCover hφ x (-v) := by
  rw [gravVfCover_apply, gravVbCover_apply, ← gravForwardExitTime_eq_backward_neg,
    gravCharVel_neg_vel, neg_neg]
theorem gravVelToFwdBdryTime_eq_neg (x : Pos3) (v : Vel3) :
    gravVelToFwdBdryTime hφ x v = gravVelToBdryTime hφ x (-v) := by
  rw [gravVelToFwdBdryTime_apply, gravVelToBdryTime_apply, gravForwardExitTime_eq_backward_neg]
  congr 1; ext i; rw [gravXfCover_eq_xb_neg]
theorem gravFwdVelBranch_eq_preimage_neg (x : Pos3) (m n : ℤ) :
    gravFwdVelBranch hφ x m n = Neg.neg ⁻¹' gravVelBranch hφ x m n := by
  ext v; simp only [mem_preimage, mem_gravFwdVelBranch_iff, mem_gravVelBranch_iff,
    mem_incomingVelSet_iff, mem_outgoingVelSet_iff, PiLp.neg_apply, Left.neg_neg_iff]
  rw [gravXfCover_eq_xb_neg]

/-! ### 3. `C¹` Regularity of Exit Times and Boundary-Time Maps -/

private lemma contDiff_backwardPos :
    ContDiff ℝ 1 (fun q : (Pos3 × Vel3) × ℝ ↦ gravCharPos hφ (-q.2) 0 q.1.1 q.1.2) := by
  have hcomp := contDiff_fst.comp
    ((contDiff_gravCharFlow hφ).comp (contDiff_fst.prodMk contDiff_snd.neg))
  rwa [show Prod.fst ∘ (fun p : (Pos3 × Vel3) × ℝ ↦ gravCharFlow hφ p.2 p.1) ∘
      (fun q : (Pos3 × Vel3) × ℝ ↦ (q.1, -q.2)) =
      fun q : (Pos3 × Vel3) × ℝ ↦ gravCharPos hφ (-q.2) 0 q.1.1 q.1.2 by
    funext q; simp [gravCharPos_apply]] at hcomp
private lemma continuous_gravCharPos_neg (x : Pos3) (v : Vel3) :
    Continuous fun s : ℝ ↦ gravCharPos hφ (-s) 0 x v :=
  (contDiff_backwardPos hφ).continuous.comp ((continuous_const (y := (x, v))).prodMk continuous_id)
private lemma exists_local_contDiffAt_gravBackwardExitTime
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    ∃ τ : Pos3 × Vel3 → ℝ, ContDiffAt ℝ 1 τ (x, v) ∧ τ (x, v) = gravBackwardExitTime hφ x v ∧
      (∀ᶠ p in 𝓝 (x, v), 0 ≤ p.1 2 → gravBackwardExitTime hφ p.1 p.2 = τ p) ∧
      HasStrictFDerivAt τ ((gravVbCover hφ x v 2)⁻¹ •
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ
          (fun p : Pos3 × Vel3 ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 p.1 p.2) (x, v))))
        (x, v) := by
  set t₀ := gravBackwardExitTime hφ x v
  set F : (Pos3 × Vel3) × ℝ → ℝ := fun q ↦ gravCharPos hφ (-q.2) 0 q.1.1 q.1.2 2
  have ht₀_pos : 0 < t₀ := gravBackwardExitTime_pos hφ hxv
  have hvb2_pos : 0 < gravVbCover hφ x v 2 :=
    (mem_incomingVelSet_iff _).mp (gravVbCover_mem_incoming hφ hxv)
  have hF_cd : ContDiffAt ℝ 1 F ((x, v), t₀) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (contDiff_backwardPos hφ)).contDiffAt
  have hF_val : F ((x, v), t₀) = 0 := by
    simpa [F, gravXbCover_apply, t₀] using gravXbCover_third_eq_zero hφ hxv
  have hF_s : HasDerivAt (fun r ↦ F ((x, v), r)) (-gravVbCover hφ x v 2) t₀ := by
    simpa only [F, Function.comp_def, gravVbCover_apply, t₀, mul_neg_one] using
      (hasDerivAt_gravCharPos_third hφ 0 x v (-t₀)).comp t₀ (hasDerivAt_neg t₀)
  have hF_inr : fderiv ℝ F ((x, v), t₀) ∘L ContinuousLinearMap.inr ℝ (Pos3 × Vel3) ℝ =
      (-gravVbCover hφ x v 2) • ContinuousLinearMap.id ℝ ℝ := by
    have h := ((hF_cd.differentiableAt one_ne_zero).hasFDerivAt.comp t₀
      ((hasFDerivAt_const (x, v) t₀).prodMk (hasFDerivAt_id t₀))).unique hF_s.hasFDerivAt
    ext; simpa using DFunLike.congr_fun h 1
  have hinv_neg : (-gravVbCover hφ x v 2) ≠ 0 := by linarith
  let g_inv : ℝ →L[ℝ] ℝ := (-gravVbCover hφ x v 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hfg : (fderiv ℝ F ((x, v), t₀) ∘L ContinuousLinearMap.inr ℝ (Pos3 × Vel3) ℝ) ∘L g_inv =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [hF_inr]; ext; simp only [g_inv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc]
    rw [mul_inv_cancel₀ hinv_neg, one_mul]
  have hgf : g_inv ∘L (fderiv ℝ F ((x, v), t₀) ∘L ContinuousLinearMap.inr ℝ (Pos3 × Vel3) ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [hF_inr]; ext; simp only [g_inv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc]
    rw [inv_mul_cancel₀ hinv_neg, one_mul]
  have hif₂ := ContinuousLinearMap.IsInvertible.of_inverse hfg hgf
  let τ := hF_cd.implicitFunction (by decide : (1 : WithTop ℕ∞) ≠ 0) hif₂
  have hτ_cd : ContDiffAt ℝ 1 τ (x, v) := hF_cd.contDiffAt_implicitFunction (by decide) hif₂
  have hτ_self : τ (x, v) = t₀ := hF_cd.implicitFunction_apply_self (by decide) hif₂
  have hτ_agree : ∀ᶠ p in 𝓝 (x, v), 0 ≤ p.1 2 → gravBackwardExitTime hφ p.1 p.2 = τ p := by
    filter_upwards [hF_cd.eventually_apply_implicitFunction (by decide) hif₂,
      hτ_cd.continuousAt.eventually (Ioi_mem_nhds (hτ_self.symm ▸ ht₀_pos))] with p hp_hit hp hge
    rw [hF_val] at hp_hit; exact (gravBackwardExitTime_eq_of_hit hφ hge hp hp_hit).1
  have hF_inl : fderiv ℝ F ((x, v), t₀) ∘L ContinuousLinearMap.inl ℝ (Pos3 × Vel3) ℝ =
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
        (fderiv ℝ (fun p : Pos3 × Vel3 ↦ gravCharPos hφ (-t₀) 0 p.1 p.2) (x, v)) :=
    ((hF_cd.differentiableAt one_ne_zero).hasFDerivAt.comp (x, v)
      ((hasFDerivAt_id (x, v)).prodMk (hasFDerivAt_const t₀ (x, v)))).unique
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp (x, v)
        ((((contDiff_backwardPos hφ).comp
          (contDiff_id.prodMk contDiff_const)).contDiffAt).differentiableAt
          one_ne_zero).hasFDerivAt)
  have hτ_sfd := hF_cd.hasStrictFDerivAt_implicitFunction (by decide) hif₂
  rw [ContinuousLinearMap.inverse_eq hfg hgf, hF_inl] at hτ_sfd
  have hder : -g_inv ∘L ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
        (fderiv ℝ (fun p : Pos3 × Vel3 ↦ gravCharPos hφ (-t₀) 0 p.1 p.2) (x, v))) =
      (gravVbCover hφ x v 2)⁻¹ • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
        (fderiv ℝ (fun p : Pos3 × Vel3 ↦ gravCharPos hφ (-t₀) 0 p.1 p.2) (x, v))) := by
    apply ContinuousLinearMap.ext; intro p; simp [g_inv]
  exact ⟨τ, hτ_cd, hτ_self, hτ_agree, hder ▸ hτ_sfd⟩

/-- `C¹` regularity of `(x, v) ↦ gravBackwardExitTime hφ x v` on `{p | 0 < p.1 2}`. -/
theorem contDiffAt_gravBackwardExitTime_uncurry {x : Pos3} {v : Vel3} (hx : 0 < x 2) :
    ContDiffAt ℝ 1 (fun p : Pos3 × Vel3 ↦ gravBackwardExitTime hφ p.1 p.2) (x, v) := by
  obtain ⟨τ, hτ_cd, _, hτ_agree, _⟩ := exists_local_contDiffAt_gravBackwardExitTime hφ (Or.inl hx)
  refine hτ_cd.congr_of_eventuallyEq ?_
  filter_upwards [hτ_agree, ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
    continuous_fst).continuousAt.eventually (Ioi_mem_nhds hx)] with p hp hpos using hp hpos.le

/-- `C¹` regularity of `v ↦ gravBackwardExitTime hφ x v` for fixed `x`. -/
theorem contDiffAt_gravBackwardExitTime {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    ContDiffAt ℝ 1 (fun w ↦ gravBackwardExitTime hφ x w) v := by
  obtain ⟨τ, hτ_cd, _, hτ_agree, _⟩ := exists_local_contDiffAt_gravBackwardExitTime hφ hxv
  have hx0 : 0 ≤ x 2 := by rcases hxv with h | ⟨h, _⟩ <;> linarith
  have hpair : ContDiffAt ℝ 1 (fun w : Vel3 ↦ (x, w)) v := contDiffAt_const.prodMk contDiffAt_id
  refine (hτ_cd.comp v hpair).congr_of_eventuallyEq ?_
  filter_upwards [hpair.continuousAt.eventually hτ_agree] with w hw using hw hx0

/-- Strict Fréchet differentiability of `v ↦ gravBackwardExitTime hφ x v` with its explicit
derivative formula `D_v t_b(x, v)(w) = (D_v X(-t_b; 0, x, v) w)_2 / v_{b, 2}`. -/
theorem hasStrictFDerivAt_gravBackwardExitTime {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    HasStrictFDerivAt (fun w ↦ gravBackwardExitTime hφ x w)
      ((gravVbCover hφ x v 2)⁻¹ • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
        (fderiv ℝ (fun w ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x w) v))) v := by
  obtain ⟨τ, _, _, hτ_agree, hτ_sfd⟩ := exists_local_contDiffAt_gravBackwardExitTime hφ hxv
  have hx0 : 0 ≤ x 2 := by rcases hxv with h | ⟨h, _⟩ <;> linarith
  have hpair : HasStrictFDerivAt (fun w : Vel3 ↦ (x, w)) (ContinuousLinearMap.inr ℝ Pos3 Vel3) v :=
    (hasStrictFDerivAt_const x v).prodMk (hasStrictFDerivAt_id v)
  have hfderiv_eq : fderiv ℝ (fun p : Pos3 × Vel3 ↦
        gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 p.1 p.2) (x, v) ∘L
        ContinuousLinearMap.inr ℝ Pos3 Vel3 =
      fderiv ℝ (fun w ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x w) v :=
    ((((contDiff_backwardPos hφ).comp (contDiff_id.prodMk
      (contDiff_const (c := gravBackwardExitTime hφ x v)))).contDiffAt.differentiableAt
        one_ne_zero).hasFDerivAt.comp v hpair.hasFDerivAt).fderiv.symm
  have hcomp := hτ_sfd.comp v hpair
  rw [show _ ∘L ContinuousLinearMap.inr ℝ Pos3 Vel3 =
      (gravVbCover hφ x v 2)⁻¹ • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
        (fderiv ℝ (fun w ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x w) v)) by
    ext w; change (gravVbCover hφ x v 2)⁻¹ * ((fderiv ℝ (fun p : Pos3 × Vel3 ↦
      gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 p.1 p.2) (x, v) ∘L
      ContinuousLinearMap.inr ℝ Pos3 Vel3) w) 2 = _; rw [hfderiv_eq]; rfl] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hpair.continuousAt.eventually hτ_agree] with w hw using (hw hx0).symm
theorem fderiv_gravBackwardExitTime_apply {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) (w : Vel3) :
    fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v w =
      (fderiv ℝ (fun u ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x u) v w) 2 /
        gravVbCover hφ x v 2 := by
  rw [(hasStrictFDerivAt_gravBackwardExitTime hφ hxv).hasFDerivAt.fderiv]; simp [div_eq_inv_mul]

/-- `C¹` regularity of `v ↦ gravXbCover hφ x v`. -/
theorem contDiffAt_gravXbCover {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    ContDiffAt ℝ 1 (fun w ↦ gravXbCover hφ x w) v :=
  ((contDiff_backwardPos hφ).contDiffAt.comp v (((contDiffAt_const (c := x)).prodMk
    contDiffAt_id).prodMk (contDiffAt_gravBackwardExitTime hφ hxv))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [gravXbCover_apply])

/-- Strict Fréchet derivative of `v ↦ gravXbCover hφ x v`. -/
theorem hasStrictFDerivAt_gravXbCover {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    HasStrictFDerivAt (fun w ↦ gravXbCover hφ x w)
      (fderiv ℝ (fun u ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x u) v -
        (fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v).smulRight (gravVbCover hφ x v)) v := by
  set t₀ := gravBackwardExitTime hφ x v
  set G : Vel3 × ℝ → Pos3 := fun q ↦ gravCharPos hφ (-q.2) 0 x q.1
  have hG_sfd : HasStrictFDerivAt G (fderiv ℝ G (v, t₀)) (v, t₀) :=
    ((contDiff_backwardPos hφ).comp ((contDiff_const.prodMk contDiff_fst).prodMk
      contDiff_snd)).contDiffAt.hasStrictFDerivAt_fderiv (by decide)
  have hG_inl : fderiv ℝ G (v, t₀) ∘L ContinuousLinearMap.inl ℝ Vel3 ℝ =
      fderiv ℝ (fun u ↦ gravCharPos hφ (-t₀) 0 x u) v :=
    (hG_sfd.hasFDerivAt.comp v ((hasFDerivAt_id v).prodMk (hasFDerivAt_const t₀ v) :
      HasFDerivAt (fun w : Vel3 ↦ (w, t₀)) (ContinuousLinearMap.inl ℝ Vel3 ℝ) v)).fderiv.symm
  have hG_inr : fderiv ℝ G (v, t₀) ∘L ContinuousLinearMap.inr ℝ Vel3 ℝ =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (-gravVbCover hφ x v) :=
    (hG_sfd.hasFDerivAt.comp t₀ ((hasFDerivAt_const v t₀).prodMk (hasFDerivAt_id t₀))).unique
      (show HasDerivAt (fun r ↦ G (v, r)) (-gravVbCover hφ x v) t₀ by
        simpa only [G, Function.comp_def, gravVbCover_apply, t₀, neg_smul, one_smul] using
          (hasDerivAt_gravCharPos hφ 0 x v (-t₀)).scomp t₀ (hasDerivAt_neg t₀)).hasFDerivAt
  have hcomp := hG_sfd.comp v ((hasStrictFDerivAt_id v).prodMk
    ((contDiffAt_gravBackwardExitTime hφ hxv).hasStrictFDerivAt_fderiv (by decide)))
  rwa [show (fun w ↦ G (id w, gravBackwardExitTime hφ x w)) = fun w ↦ gravXbCover hφ x w by
      ext w i; simp [G, gravXbCover_apply],
    show fderiv ℝ G (v, t₀) ∘L (ContinuousLinearMap.id ℝ Vel3).prod
        (fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v) =
      fderiv ℝ (fun u ↦ gravCharPos hφ (-t₀) 0 x u) v -
        (fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v).smulRight (gravVbCover hφ x v) by
      ext w i
      have hdecomp : (w, fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v w) =
          ContinuousLinearMap.inl ℝ Vel3 ℝ w + ContinuousLinearMap.inr ℝ Vel3 ℝ
            (fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v w) := by ext <;> simp
      change (fderiv ℝ G (v, t₀) (w, fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v w)) i = _
      rw [hdecomp, map_add]
      have hL1 := congrArg (fun T : Vel3 →L[ℝ] Pos3 ↦ T w i) hG_inl
      have hL2 := congrArg (fun T : ℝ →L[ℝ] Pos3 ↦
        T (fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v w) i) hG_inr
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul] at hL1 hL2 ⊢; linarith] at hcomp
theorem fderiv_gravXbCover_apply {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) (w : Vel3) (i : Fin 3) :
    fderiv ℝ (fun u ↦ gravXbCover hφ x u) v w i =
      fderiv ℝ (fun u ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x u) v w i -
        gravVbCover hφ x v i * fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v w := by
  rw [(hasStrictFDerivAt_gravXbCover hφ hxv).hasFDerivAt.fderiv]; simp [mul_comm]

/-- `C¹` regularity and strict Fréchet differentiability of `v ↦ gravVelToBdryTime hφ x v`. -/
theorem contDiffAt_gravVelToBdryTime {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    ContDiffAt ℝ 1 (gravVelToBdryTime hφ x) v :=
  (contDiffAt_pi.mpr fun i : Fin 2 ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin 3)).contDiff.contDiffAt.comp v
      (contDiffAt_gravXbCover hφ hxv)).prodMk (contDiffAt_gravBackwardExitTime hφ hxv)
theorem hasStrictFDerivAt_gravVelToBdryTime {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    HasStrictFDerivAt (gravVelToBdryTime hφ x) (fderiv ℝ (gravVelToBdryTime hφ x) v) v :=
  (contDiffAt_gravVelToBdryTime hφ hxv).hasStrictFDerivAt_fderiv (by decide)
private lemma neg_mem_outgoing_of_incoming {v : Vel3} (hv : v ∈ incomingVelSet) :
    -v ∈ outgoingVelSet := by simpa [mem_outgoingVelSet_iff, mem_incomingVelSet_iff] using hv

/-- `C¹` regularity and strict Fréchet differentiability of `v ↦ gravForwardExitTime hφ x v`. -/
theorem contDiffAt_gravForwardExitTime {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet)) :
    ContDiffAt ℝ 1 (fun w ↦ gravForwardExitTime hφ x w) v :=
  ((contDiffAt_gravBackwardExitTime hφ
      (hxv.imp_right fun ⟨hx, hv⟩ ↦ ⟨hx, neg_mem_outgoing_of_incoming hv⟩)).comp v
    contDiffAt_id.neg).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ gravForwardExitTime_eq_backward_neg hφ x w)
theorem hasStrictFDerivAt_gravForwardExitTime {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet)) :
    HasStrictFDerivAt (fun w ↦ gravForwardExitTime hφ x w)
      (fderiv ℝ (fun w ↦ gravForwardExitTime hφ x w) v) v :=
  (contDiffAt_gravForwardExitTime hφ hxv).hasStrictFDerivAt_fderiv (by decide)

/-- `C¹` regularity and strict Fréchet differentiability of `v ↦ gravVelToFwdBdryTime hφ x v`. -/
theorem contDiffAt_gravVelToFwdBdryTime {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet)) :
    ContDiffAt ℝ 1 (gravVelToFwdBdryTime hφ x) v :=
  ((contDiffAt_gravVelToBdryTime hφ
      (hxv.imp_right fun ⟨hx, hv⟩ ↦ ⟨hx, neg_mem_outgoing_of_incoming hv⟩)).comp v
    contDiffAt_id.neg).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ gravVelToFwdBdryTime_eq_neg hφ x w)
theorem hasStrictFDerivAt_gravVelToFwdBdryTime {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet)) :
    HasStrictFDerivAt (gravVelToFwdBdryTime hφ x) (fderiv ℝ (gravVelToFwdBdryTime hφ x) v) v :=
  (contDiffAt_gravVelToFwdBdryTime hφ hxv).hasStrictFDerivAt_fderiv (by decide)
private lemma measurableSet_inter_preimage_Ico_of_continuousOn {U : Set Vel3} (hU : IsOpen U)
    {f : Vel3 → ℝ} (hf : ContinuousOn f U) (a b : ℝ) :
    MeasurableSet {v ∈ U | a ≤ f v ∧ f v < b} := by
  rw [show {v ∈ U | a ≤ f v ∧ f v < b} = (U ∩ f ⁻¹' Iio b) \ (U ∩ f ⁻¹' Iio a) by
    ext v; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_Iio]
    exact ⟨fun ⟨h, ha, hb⟩ ↦ ⟨⟨h, hb⟩, fun k ↦ not_lt.mpr ha k.2⟩,
      fun ⟨⟨h, hb⟩, k⟩ ↦ ⟨h, not_lt.mp (fun c ↦ k ⟨h, c⟩), hb⟩⟩]
  exact (hf.isOpen_inter_preimage hU isOpen_Iio).measurableSet.diff
    (hf.isOpen_inter_preimage hU isOpen_Iio).measurableSet

/-- Measurability of the lattice-indexed and cycle-truncated velocity branches. -/
theorem measurableSet_gravVelBranch {x : Pos3} (hx : x 2 = 0) (m n : ℤ) :
    MeasurableSet (gravVelBranch hφ x m n) := by
  have hcont : ContinuousOn (fun w ↦ gravXbCover hφ x w) outgoingVelSet :=
    fun v hv ↦ (contDiffAt_gravXbCover hφ (Or.inr ⟨hx, hv⟩)).continuousAt.continuousWithinAt
  rw [show gravVelBranch hφ x m n =
      {v ∈ outgoingVelSet | 0 ≤ gravXbCover hφ x v 0 - (m : ℝ) ∧
        gravXbCover hφ x v 0 - (m : ℝ) < 1} ∩
      {v ∈ outgoingVelSet | 0 ≤ gravXbCover hφ x v 1 - (n : ℝ) ∧
        gravXbCover hφ x v 1 - (n : ℝ) < 1} by
    ext v; simp only [mem_gravVelBranch_iff, mem_unitSquare_iff, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hv, hsq⟩ ↦ ⟨⟨hv, by simpa using hsq 0⟩, ⟨hv, by simpa using hsq 1⟩⟩,
      fun ⟨⟨hv, h0⟩, ⟨_, h1⟩⟩ ↦ ⟨hv, fun i ↦ by
        fin_cases i <;> first | simpa using h0 | simpa using h1⟩⟩]
  exact (measurableSet_inter_preimage_Ico_of_continuousOn isOpen_outgoingVelSet
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hcont).sub
        continuousOn_const) 0 1).inter
    (measurableSet_inter_preimage_Ico_of_continuousOn isOpen_outgoingVelSet
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hcont).sub
        continuousOn_const) 0 1)
theorem measurableSet_gravFwdVelBranch {x : Pos3} (hx : x 2 = 0) (m n : ℤ) :
    MeasurableSet (gravFwdVelBranch hφ x m n) := by
  rw [gravFwdVelBranch_eq_preimage_neg]
  exact (measurableSet_gravVelBranch hφ hx m n).preimage measurable_neg
theorem measurableSet_gravCycleVelBranch {x : Pos3} (hx : x 2 = 0) (t_j : ℝ) (m n : ℤ) :
    MeasurableSet (gravCycleVelBranch hφ x t_j m n) := by
  have hcont : ContinuousOn (fun w ↦ gravBackwardExitTime hφ x w) outgoingVelSet := fun v hv ↦
    (contDiffAt_gravBackwardExitTime hφ (Or.inr ⟨hx, hv⟩)).continuousAt.continuousWithinAt
  rw [show gravCycleVelBranch hφ x t_j m n = gravVelBranch hφ x m n ∩
      (outgoingVelSet ∩ (fun w ↦ gravBackwardExitTime hφ x w) ⁻¹' Iio t_j) by
    ext v; simp only [mem_gravCycleVelBranch_iff, mem_inter_iff, mem_preimage, mem_Iio]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩]
  exact (measurableSet_gravVelBranch hφ hx m n).inter
    (hcont.isOpen_inter_preimage isOpen_outgoingVelSet isOpen_Iio).measurableSet

/-! ### 4. Arch Integral Bound and Variational Contraction Estimates -/

/-- Exponential arch integral bound along a backward gravitational characteristic from `x 2 = 0`
with outgoing velocity `v ∈ outgoingVelSet`. -/
theorem arch_exp_integral_le {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    ∫ τ in (0 : ℝ)..(gravBackwardExitTime hφ x v),
      (gravBackwardExitTime hφ x v - τ) * Real.exp (-ϱ₁ * gravCharPos hφ (-τ) 0 x v 2) ≤
      24 / (ϱ₁ * g) := by
  set T := gravBackwardExitTime hφ x v; set a := ϱ₁ * g * T / 12
  have hT : 0 < T := gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hv⟩)
  have hg := hφ.g_pos; have hϱ₁ := hφ.ϱ₁_pos; have ha : 0 < a := by positivity
  have hcont_f : Continuous fun τ : ℝ ↦ (T - τ) * Real.exp (-ϱ₁ * gravCharPos hφ (-τ) 0 x v 2) :=
    (continuous_const.sub continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (continuous_gravCharPos_neg hφ x v))))
  have hexp_b : ∀ τ ∈ Icc (0 : ℝ) T,
      Real.exp (-ϱ₁ * gravCharPos hφ (-τ) 0 x v 2) ≤ Real.exp (-a * min τ (T - τ)) := fun τ hτ ↦
    Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left (gravCharPos_arch_lower_bound hφ hx hv hτ) hϱ₁.le
      have : a * min τ (T - τ) = ϱ₁ * (g / 12 * T * min τ (T - τ)) := by simp [a]; ring
      linarith)
  have hcont_e : Continuous fun u : ℝ ↦ Real.exp (-a * u) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hexp_int : ∫ u in (0 : ℝ)..(T / 2), Real.exp (-a * u) ≤ 1 / a := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u (_ : u ∈ uIcc 0 (T / 2)) ↦ by
      convert (((hasDerivAt_id' u).const_mul (-a)).exp).const_mul (-(1 / a)) using 1
      field_simp [ha.ne']) (hcont_e.intervalIntegrable _ _)
    have : 0 ≤ (1 / a) * Real.exp (-a * (T / 2)) := by positivity
    simp only [mul_zero, Real.exp_zero, mul_one] at hint; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ))
    (b := T / 2) (c := T) (hcont_f.intervalIntegrable _ _) (hcont_f.intervalIntegrable _ _)]
  have hleft : ∫ τ in (0 : ℝ)..(T / 2), (T - τ) * Real.exp (-ϱ₁ * gravCharPos hφ (-τ) 0 x v 2) ≤
      T * (1 / a) := by
    have hmono : ∫ τ in (0 : ℝ)..(T / 2), (T - τ) * Real.exp (-ϱ₁ * gravCharPos hφ (-τ) 0 x v 2) ≤
        ∫ τ in (0 : ℝ)..(T / 2), T * Real.exp (-a * τ) :=
      intervalIntegral.integral_mono_on (by linarith) (hcont_f.intervalIntegrable _ _)
        ((continuous_const.mul hcont_e).intervalIntegrable _ _) fun τ hτ ↦ by
          have hm := hexp_b τ ⟨hτ.1, by linarith [hτ.2]⟩
          rw [min_eq_left (by linarith [hτ.2])] at hm
          exact mul_le_mul (by linarith [hτ.1]) hm (Real.exp_nonneg _) hT.le
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hexp_int hT.le)
  have hright : ∫ τ in (T / 2)..T, (T - τ) * Real.exp (-ϱ₁ * gravCharPos hφ (-τ) 0 x v 2) ≤
      (T / 2) * (1 / a) := by
    have hcg : Continuous fun τ : ℝ ↦ (T / 2) * Real.exp (-a * (T - τ)) :=
      continuous_const.mul (hcont_e.comp (continuous_const.sub continuous_id))
    have hmono : ∫ τ in (T / 2)..T, (T - τ) * Real.exp (-ϱ₁ * gravCharPos hφ (-τ) 0 x v 2) ≤
        ∫ τ in (T / 2)..T, (T / 2) * Real.exp (-a * (T - τ)) :=
      intervalIntegral.integral_mono_on (by linarith) (hcont_f.intervalIntegrable _ _)
        (hcg.intervalIntegrable _ _) fun τ hτ ↦ by
          have hm := hexp_b τ ⟨by linarith [hτ.1], hτ.2⟩
          rw [min_eq_right (by linarith [hτ.1])] at hm
          exact mul_le_mul (by linarith [hτ.1]) hm (Real.exp_nonneg _) (by linarith)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (-a * u)) T,
      sub_self, show T - T / 2 = T / 2 by ring] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hexp_int (by linarith))
  have hval : T * (1 / a) + (T / 2) * (1 / a) = 18 / (ϱ₁ * g) := by
    simp only [a]; field_simp [hT.ne', hg.ne', hϱ₁.ne']; ring
  linarith [show 18 / (ϱ₁ * g) ≤ 24 / (ϱ₁ * g) by gcongr; norm_num]
private lemma fderiv_gravPhaseField_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (p q : Pos3 × Vel3) :
    fderiv ℝ (gravPhaseField g φ) p q = (q.2, -(fderiv ℝ (gradient φ) p.1 q.1)) := by
  have hgrad : HasFDerivAt (fun y : Pos3 ↦ -gradient (totalGravPotential g φ) y)
      (-(fderiv ℝ (gradient φ) p.1)) p.1 := by
    have h1 := ((hasFDerivAt_const (WithLp.toLp 2 ![0, 0, g] : Pos3) p.1).add
      ((hφ.contDiff_gradient.contDiffAt (x := p.1)).differentiableAt one_ne_zero).hasFDerivAt).neg
    rw [zero_add] at h1
    rwa [show -((fun _ : Pos3 ↦ WithLp.toLp 2 ![0, 0, g]) + gradient φ) =
      fun y ↦ -gradient (totalGravPotential g φ) y by
      funext y; simp only [Pi.neg_apply, Pi.add_apply, gradient_totalGravPotential hφ y]] at h1
  have hpair : HasFDerivAt (fun r : Pos3 × Vel3 ↦ (r.2, -gradient (totalGravPotential g φ) r.1))
      ((ContinuousLinearMap.snd ℝ Pos3 Vel3).prod
        (-(fderiv ℝ (gradient φ) p.1) ∘L ContinuousLinearMap.fst ℝ Pos3 Vel3)) p :=
    (hasFDerivAt_snd (p := p)).prodMk (hgrad.comp p (hasFDerivAt_fst (p := p)))
  rw [show (fun r : Pos3 × Vel3 ↦ (r.2, -gradient (totalGravPotential g φ) r.1)) =
    gravPhaseField g φ by funext r; exact (gravPhaseField_apply g φ r).symm] at hpair
  rw [hpair.fderiv]; rfl
private lemma hasFDerivAt_gravCharFlow_vel (τ : ℝ) (x : Pos3) (v : Vel3) :
    HasFDerivAt (fun w : Vel3 ↦ gravCharFlow hφ (-τ) (x, w))
      (fderiv ℝ (gravCharFlow hφ (-τ)) (x, v) ∘L ContinuousLinearMap.inr ℝ Pos3 Vel3) v :=
  ((((contDiff_gravCharFlow hφ).comp (contDiff_id.prodMk (contDiff_const (c := -τ)))).contDiffAt
    (x := (x, v))).differentiableAt one_ne_zero).hasFDerivAt.comp v
    ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
private lemma fderiv_gravCharPos_vel_eq (τ : ℝ) (x : Pos3) (v : Vel3) :
    fderiv ℝ (fun w ↦ gravCharPos hφ (-τ) 0 x w) v = (ContinuousLinearMap.fst ℝ Pos3 Vel3) ∘L
      (fderiv ℝ (gravCharFlow hφ (-τ)) (x, v) ∘L ContinuousLinearMap.inr ℝ Pos3 Vel3) :=
  ((show (Prod.fst ∘ fun w : Vel3 ↦ gravCharFlow hφ (-τ) (x, w)) =
    fun w ↦ gravCharPos hφ (-τ) 0 x w by funext w; simp [gravCharPos_apply]) ▸
    (hasFDerivAt_fst (p := gravCharFlow hφ (-τ) (x, v))).comp v
      (hasFDerivAt_gravCharFlow_vel hφ τ x v)).fderiv
private lemma fderiv_gravCharVel_vel_eq (τ : ℝ) (x : Pos3) (v : Vel3) :
    fderiv ℝ (fun w ↦ gravCharVel hφ (-τ) 0 x w) v = (ContinuousLinearMap.snd ℝ Pos3 Vel3) ∘L
      (fderiv ℝ (gravCharFlow hφ (-τ)) (x, v) ∘L ContinuousLinearMap.inr ℝ Pos3 Vel3) :=
  ((show (Prod.snd ∘ fun w : Vel3 ↦ gravCharFlow hφ (-τ) (x, w)) =
    fun w ↦ gravCharVel hφ (-τ) 0 x w by funext w; simp [gravCharVel_apply]) ▸
    (hasFDerivAt_snd (p := gravCharFlow hφ (-τ) (x, v))).comp v
      (hasFDerivAt_gravCharFlow_vel hφ τ x v)).fderiv
private lemma hasDerivAt_fderiv_gravCharFlow_vel (x : Pos3) (v : Vel3) (τ : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (gravCharFlow hφ (-s)) (x, v) ∘L
        ContinuousLinearMap.inr ℝ Pos3 Vel3)
      (-(fderiv ℝ (gravPhaseField g φ) (gravCharFlow hφ (-τ) (x, v)) ∘L
        (fderiv ℝ (gravCharFlow hφ (-τ)) (x, v) ∘L ContinuousLinearMap.inr ℝ Pos3 Vel3))) τ := by
  let R : ((Pos3 × Vel3) →L[ℝ] (Pos3 × Vel3)) →L[ℝ] (Vel3 →L[ℝ] (Pos3 × Vel3)) :=
    (ContinuousLinearMap.compL ℝ Vel3 (Pos3 × Vel3) (Pos3 × Vel3)).flip
      (ContinuousLinearMap.inr ℝ Pos3 Vel3)
  have hcomp := R.hasFDerivAt.comp_hasDerivAt τ ((TauCeti.hasDerivAt_fderiv_flowOfLipschitz
    (lipschitzWith_gravPhaseField hφ) (contDiff_gravPhaseField hφ) (x, v) (-τ)).scomp τ
    (hasDerivAt_neg τ))
  have hflow_eq : ∀ s : ℝ, TauCeti.flowOfLipschitz (gravPhaseField g φ)
      (lipschitzWith_gravPhaseField hφ) s = gravCharFlow hφ s :=
    fun s ↦ funext fun p ↦ (gravCharFlow_apply hφ s p).symm
  rw [show (R ∘ (fun r ↦ fderiv ℝ (TauCeti.flowOfLipschitz (gravPhaseField g φ)
      (lipschitzWith_gravPhaseField hφ) r) (x, v)) ∘ Neg.neg) =
      fun s ↦ fderiv ℝ (gravCharFlow hφ (-s)) (x, v) ∘L ContinuousLinearMap.inr ℝ Pos3 Vel3 by
    funext s; simp only [comp_apply, R, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]; rw [hflow_eq (-s)]] at hcomp
  convert hcomp using 1; apply ContinuousLinearMap.ext; intro w
  simp only [R, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, neg_apply, neg_smul, one_smul]; rw [hflow_eq (-τ)]

/-- First variational equation: `d/dτ (D_v X(-τ; 0, x, v)) = -D_v V(-τ; 0, x, v)`. -/
theorem hasDerivAt_fderiv_gravCharPos_vel (x : Pos3) (v : Vel3) (τ : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun w ↦ gravCharPos hφ (-s) 0 x w) v)
      (-(fderiv ℝ (fun w ↦ gravCharVel hφ (-τ) 0 x w) v)) τ := by
  have hcomp := (ContinuousLinearMap.compL ℝ Vel3 (Pos3 × Vel3) Pos3
    (ContinuousLinearMap.fst ℝ Pos3 Vel3)).hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_fderiv_gravCharFlow_vel hφ x v τ)
  simp only [Function.comp_def, ContinuousLinearMap.compL_apply, ← fderiv_gravCharPos_vel_eq hφ]
    at hcomp
  convert hcomp using 1; ext w i; rw [fderiv_gravCharVel_vel_eq hφ τ x v]
  exact (congrArg (fun p : Pos3 × Vel3 ↦ -(p.1 i)) (fderiv_gravPhaseField_apply hφ
    (gravCharFlow hφ (-τ) (x, v)) (fderiv ℝ (gravCharFlow hφ (-τ)) (x, v) (0, w)))).symm

/-- Second variational equation:
`d/dτ (D_v V(-τ; 0, x, v)) = D(∇φ)(X(-τ; 0, x, v)) ∘ D_v X(-τ; 0, x, v)`. -/
theorem hasDerivAt_fderiv_gravCharVel_vel (x : Pos3) (v : Vel3) (τ : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun w ↦ gravCharVel hφ (-s) 0 x w) v)
      ((fderiv ℝ (gradient φ) (gravCharPos hφ (-τ) 0 x v)).comp
        (fderiv ℝ (fun w ↦ gravCharPos hφ (-τ) 0 x w) v)) τ := by
  have hcomp := (ContinuousLinearMap.compL ℝ Vel3 (Pos3 × Vel3) Vel3
    (ContinuousLinearMap.snd ℝ Pos3 Vel3)).hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_fderiv_gravCharFlow_vel hφ x v τ)
  simp only [Function.comp_def, ContinuousLinearMap.compL_apply, ← fderiv_gravCharVel_vel_eq hφ]
    at hcomp
  convert hcomp using 1; ext w i
  rw [fderiv_gravCharPos_vel_eq hφ τ x v, gravCharPos_apply, sub_zero]
  change (fderiv ℝ (gradient φ) (gravCharFlow hφ (-τ) (x, v)).1
      (fderiv ℝ (gravCharFlow hφ (-τ)) (x, v) (0, w)).1) i =
    -((fderiv ℝ (gravPhaseField g φ) (gravCharFlow hφ (-τ) (x, v))
      (fderiv ℝ (gravCharFlow hφ (-τ)) (x, v) (0, w))).2 i)
  simpa only [PiLp.neg_apply, neg_neg] using (congrArg (fun p : Pos3 × Vel3 ↦ -(p.2 i))
    (fderiv_gravPhaseField_apply hφ (gravCharFlow hφ (-τ) (x, v))
      (fderiv ℝ (gravCharFlow hφ (-τ)) (x, v) (0, w)))).symm

/-- Exact integral representation for the velocity-derivative deviation
`D_v X(-τ; 0, x, v) + τ • id`. -/
theorem fderiv_gravCharPos_vel_add_smul_id_eq (x : Pos3) (v : Vel3) (τ : ℝ) :
    fderiv ℝ (fun w ↦ gravCharPos hφ (-τ) 0 x w) v + τ • ContinuousLinearMap.id ℝ Vel3 =
      -∫ s in (0 : ℝ)..τ, (τ - s) • ((fderiv ℝ (gradient φ) (gravCharPos hφ (-s) 0 x v)).comp
        (fderiv ℝ (fun w ↦ gravCharPos hφ (-s) 0 x w) v)) := by
  set A : ℝ → (Vel3 →L[ℝ] Pos3) := fun s ↦ fderiv ℝ (fun w ↦ gravCharPos hφ (-s) 0 x w) v
  set B : ℝ → (Vel3 →L[ℝ] Vel3) := fun s ↦ fderiv ℝ (fun w ↦ gravCharVel hφ (-s) 0 x w) v
  set H : ℝ → (Vel3 →L[ℝ] Pos3) := fun s ↦
    (fderiv ℝ (gradient φ) (gravCharPos hφ (-s) 0 x v)).comp (A s)
  have hA0 : A 0 = 0 := by
    rw [show A 0 = fderiv ℝ (fun w ↦ gravCharPos hφ (-0) 0 x w) v from rfl,
      show (fun w ↦ gravCharPos hφ (-0) 0 x w) = fun _ ↦ x by
        funext w; rw [neg_zero, gravCharPos_self], fderiv_const_apply]
  have hB0 : B 0 = ContinuousLinearMap.id ℝ Vel3 := by
    rw [show B 0 = fderiv ℝ (fun w ↦ gravCharVel hφ (-0) 0 x w) v from rfl,
      show (fun w ↦ gravCharVel hφ (-0) 0 x w) = id by
        funext w; rw [neg_zero, gravCharVel_self]; rfl, fderiv_id]
  have hcont_H : Continuous H := (ContinuousLinearMap.compL ℝ Vel3 Pos3 Pos3).continuous₂.comp₂
    ((hφ.contDiff_gradient.continuous_fderiv one_ne_zero).comp (continuous_gravCharPos_neg hφ x v))
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_fderiv_gravCharPos_vel hφ x v s).continuousAt)
  have hd : ∀ s ∈ uIcc 0 τ,
      HasDerivAt (fun r ↦ A r - (τ - r) • B r) (-((τ - s) • H s)) s := fun s _ ↦ by
    have hsub := (hasDerivAt_fderiv_gravCharPos_vel hφ x v s).sub
      (((hasDerivAt_const s τ).sub (hasDerivAt_id s)).smul
        (hasDerivAt_fderiv_gravCharVel_vel hφ x v s))
    refine hsub.congr_deriv ?_; ext w i
    simp only [H, A, Pi.sub_apply, id_eq, neg_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub continuous_id).smul hcont_H).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, sub_self, zero_smul, sub_zero, sub_zero, hA0, hB0, zero_sub,
    sub_neg_eq_add] at hint_eq
  exact hint_eq.symm
private lemma norm_fderiv_gravCharPos_vel_add_le
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) {M : ℝ} (hM : 0 ≤ M)
    (hA_le : ∀ s ∈ Icc (0 : ℝ) (gravBackwardExitTime hφ x v),
      ‖fderiv ℝ (fun w ↦ gravCharPos hφ (-s) 0 x w) v‖ ≤ M)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (gravBackwardExitTime hφ x v)) :
    ‖fderiv ℝ (fun w ↦ gravCharPos hφ (-τ) 0 x w) v + τ • ContinuousLinearMap.id ℝ Vel3‖ ≤
      M * ϱ₂ * (24 / (ϱ₁ * g)) := by
  set T := gravBackwardExitTime hφ x v; set X : ℝ → Pos3 := fun s ↦ gravCharPos hφ (-s) 0 x v
  set A : ℝ → (Vel3 →L[ℝ] Pos3) := fun s ↦ fderiv ℝ (fun w ↦ gravCharPos hφ (-s) 0 x w) v
  have hT : 0 < T := gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hv⟩)
  rw [fderiv_gravCharPos_vel_add_smul_id_eq hφ x v τ, norm_neg]
  have hcont_pos : Continuous X := continuous_gravCharPos_neg hφ x v
  have hcont_lhs : Continuous fun s : ℝ ↦ ‖(τ - s) • ((fderiv ℝ (gradient φ) (X s)).comp (A s))‖ :=
    continuous_norm.comp ((continuous_const.sub continuous_id).smul
      ((ContinuousLinearMap.compL ℝ Vel3 Pos3 Pos3).continuous₂.comp₂
        ((hφ.contDiff_gradient.continuous_fderiv one_ne_zero).comp hcont_pos)
        (continuous_iff_continuousAt.mpr fun s ↦
          (hasDerivAt_fderiv_gravCharPos_vel hφ x v s).continuousAt)))
  have hcont_rhs : Continuous fun s : ℝ ↦ (M * ϱ₂) * ((T - s) * Real.exp (-ϱ₁ * X s 2)) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul (Real.continuous_exp.comp
      (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hcont_pos))))
  have hmono1 : ∫ s in (0 : ℝ)..τ, ‖(τ - s) • ((fderiv ℝ (gradient φ) (X s)).comp (A s))‖ ≤
      ∫ s in (0 : ℝ)..τ, (M * ϱ₂) * ((T - s) * Real.exp (-ϱ₁ * X s 2)) := by
    refine intervalIntegral.integral_mono_on hτ.1 (hcont_lhs.intervalIntegrable _ _)
      (hcont_rhs.intervalIntegrable _ _) fun s hs ↦ ?_
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hτ.2⟩
    have hX3 : 0 ≤ X s 2 := by
      have := gravCharPos_arch_lower_bound hφ hx hv hsT
      have := hφ.g_pos; nlinarith [mul_nonneg hT.le (le_min hsT.1 (sub_nonneg.mpr hsT.2))]
    have hhess : ‖fderiv ℝ (gradient φ) (X s)‖ ≤ ϱ₂ * Real.exp (-ϱ₁ * X s 2) := by
      rw [show -ϱ₁ * X s 2 = -(ϱ₁ * X s 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith [hφ.hess_decay hX3])
    have hnorm1 : ‖(τ - s) • ((fderiv ℝ (gradient φ) (X s)).comp (A s))‖ ≤
        (τ - s) * (‖fderiv ℝ (gradient φ) (X s)‖ * ‖A s‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (sub_nonneg.mpr hs.2)
    have hle1 := hnorm1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hhess (hA_le s hsT)
      (norm_nonneg _) (mul_nonneg hφ.ϱ₂_nonneg (Real.exp_nonneg _))) (sub_nonneg.mpr hs.2))
    have hle2 := hle1.trans (mul_le_mul_of_nonneg_right (by linarith [hτ.2] : τ - s ≤ T - s)
      (mul_nonneg (mul_nonneg hφ.ϱ₂_nonneg (Real.exp_nonneg _)) hM))
    linarith
  have hmono2 : ∫ s in (0 : ℝ)..τ, (M * ϱ₂) * ((T - s) * Real.exp (-ϱ₁ * X s 2)) ≤
      (M * ϱ₂) * ∫ s in (0 : ℝ)..T, (T - s) * Real.exp (-ϱ₁ * X s 2) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := τ)
        (c := T) (hcont_rhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _)]
    have htail : 0 ≤ ∫ s in τ..T, (M * ϱ₂) * ((T - s) * Real.exp (-ϱ₁ * X s 2)) :=
      intervalIntegral.integral_nonneg hτ.2 fun s hs ↦ mul_nonneg (mul_nonneg hM hφ.ϱ₂_nonneg)
        (mul_nonneg (sub_nonneg.mpr hs.2) (Real.exp_nonneg _))
    linarith
  exact (intervalIntegral.norm_integral_le_integral_norm (μ := volume) hτ.1).trans
    (hmono1.trans (hmono2.trans (mul_le_mul_of_nonneg_left (arch_exp_integral_le hφ hx hv)
      (mul_nonneg hM hφ.ϱ₂_nonneg))))

/-- Sup-norm bound `‖D_v X(-τ; 0, x, v)‖ ≤ 2 t_b` for `τ ∈ [0, t_b]` under `ϱ₂ ≤ ϱ₁ * g / 480`. -/
theorem fderiv_gravCharPos_vel_norm_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} {v : Vel3}
    (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    ∀ τ ∈ Icc (0 : ℝ) (gravBackwardExitTime hφ x v),
      ‖fderiv ℝ (fun w ↦ gravCharPos hφ (-τ) 0 x w) v‖ ≤ 2 * gravBackwardExitTime hφ x v := by
  set T := gravBackwardExitTime hφ x v
  set A : ℝ → (Vel3 →L[ℝ] Pos3) := fun s ↦ fderiv ℝ (fun w ↦ gravCharPos hφ (-s) 0 x w) v
  have hT : 0 < T := gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hv⟩)
  have hcont_A : Continuous fun s : ℝ ↦ ‖A s‖ := continuous_norm.comp
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_fderiv_gravCharPos_vel hφ x v s).continuousAt)
  obtain ⟨τ₀, hτ₀_mem, hτ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hcont_A.continuousOn
  have hbound := norm_fderiv_gravCharPos_vel_add_le hφ hx hv (norm_nonneg _)
    (fun s hs ↦ hτ₀_max hs) hτ₀_mem
  have htri : ‖A τ₀‖ ≤ ‖A τ₀ + τ₀ • ContinuousLinearMap.id ℝ Vel3‖ +
      ‖τ₀ • ContinuousLinearMap.id ℝ Vel3‖ := by
    simpa using norm_sub_le (A τ₀ + τ₀ • ContinuousLinearMap.id ℝ Vel3)
      (τ₀ • ContinuousLinearMap.id ℝ Vel3)
  have hsmul : ‖τ₀ • ContinuousLinearMap.id ℝ Vel3‖ ≤ T := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ₀_mem.1]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hτ₀_mem.1).trans
      (by linarith [hτ₀_mem.2])
  have hsmall : ϱ₂ * (24 / (ϱ₁ * g)) ≤ 1 / 20 := by
    rw [mul_div_assoc', div_le_iff₀ (mul_pos hφ.ϱ₁_pos hφ.g_pos)]; linarith
  have := mul_le_mul_of_nonneg_left hsmall (norm_nonneg (A τ₀))
  intro τ hτ; exact (hτ₀_max hτ).trans (by linarith)

/-- Perturbation bound at the exit time:
`‖D_v X(-t_b; 0, x, v) + t_b • id‖ ≤ (1 / 10) * t_b` under `ϱ₂ ≤ ϱ₁ * g / 480`. -/
theorem fderiv_gravCharPos_vel_perturbation_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} {v : Vel3}
    (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    ‖fderiv ℝ (fun w ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x w) v +
      gravBackwardExitTime hφ x v • ContinuousLinearMap.id ℝ Vel3‖ ≤
      (1 / 10) * gravBackwardExitTime hφ x v := by
  set T := gravBackwardExitTime hφ x v
  have hT : 0 < T := gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hv⟩)
  have hdev := norm_fderiv_gravCharPos_vel_add_le hφ hx hv (by positivity)
    (fderiv_gravCharPos_vel_norm_le hφ hϱ₂ hx hv) ⟨hT.le, le_rfl⟩
  have hsmall : 48 * ϱ₂ / (ϱ₁ * g) ≤ 1 / 10 := by
    rw [div_le_iff₀ (mul_pos hφ.ϱ₁_pos hφ.g_pos)]; linarith
  rw [show 2 * T * ϱ₂ * (24 / (ϱ₁ * g)) = (48 * ϱ₂ / (ϱ₁ * g)) * T by ring] at hdev
  exact hdev.trans (mul_le_mul_of_nonneg_right hsmall hT.le)

/-! ### 5. Jacobian Determinant Formula and Two-Sided Bounds -/

/-- Exact Jacobian determinant identity for `gravVelToBdryTime hφ x`:
`det(D_v (x_{b,0}, x_{b,1}, t_b)) = det(D_v X(-t_b; 0, x, v)) / v_{b,2}`. -/
theorem det_fderiv_gravVelToBdryTime {x : Pos3} {v : Vel3}
    (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    (bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) v).det =
      (fderiv ℝ (fun w ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x w) v).det /
        gravVbCover hφ x v 2 := by
  set vb := gravVbCover hφ x v
  set A := fderiv ℝ (fun w ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x w) v
  let L : Vel3 →L[ℝ] Vel3 := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        WithLp.toLp 2 ![u 0 - (vb 0 / vb 2) * u 2, u 1 - (vb 1 / vb 2) * u 2, (vb 2)⁻¹ * u 2]
      map_add' := fun u w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hfac :
      bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) v = L ∘L A := by
    have hxb := (hasStrictFDerivAt_gravXbCover hφ hxv).hasFDerivAt
    have htb := (hasStrictFDerivAt_gravBackwardExitTime hφ hxv).hasFDerivAt
    have hpair : HasFDerivAt (gravVelToBdryTime hφ x)
        ((ContinuousLinearMap.pi fun i : Fin 2 ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin 3)).comp
            (fderiv ℝ (fun u ↦ gravXbCover hφ x u) v)).prod
          (fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v)) v :=
      (hasFDerivAt_pi.mpr fun i : Fin 2 ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin 3)).hasFDerivAt.comp v
          (hxb.fderiv ▸ hxb)).prodMk (htb.fderiv ▸ htb)
    rw [hpair.fderiv]; ext w i; fin_cases i
    · change fderiv ℝ (fun u ↦ gravXbCover hφ x u) v w 0 = A w 0 - (vb 0 / vb 2) * A w 2
      rw [fderiv_gravXbCover_apply hφ hxv w 0, fderiv_gravBackwardExitTime_apply hφ hxv w]; ring
    · change fderiv ℝ (fun u ↦ gravXbCover hφ x u) v w 1 = A w 1 - (vb 1 / vb 2) * A w 2
      rw [fderiv_gravXbCover_apply hφ hxv w 1, fderiv_gravBackwardExitTime_apply hφ hxv w]; ring
    · change fderiv ℝ (fun u ↦ gravBackwardExitTime hφ x u) v w = (vb 2)⁻¹ * A w 2
      rw [fderiv_gravBackwardExitTime_apply hφ hxv w]; ring
  have hdetL : L.det = (vb 2)⁻¹ := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, -(vb 0 / vb 2)], ![0, 1, -(vb 1 / vb 2)], ![0, 0, (vb 2)⁻¹]]
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b
      L.toLinearMap = M by ext i j; fin_cases i <;> fin_cases j <;> simp [b, L, M,
        LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr],
      Matrix.det_fin_three]; simp [M]
  rw [hfac, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, hdetL, div_eq_inv_mul]
private lemma abs_det_neg_id_add_bounds {E : Vel3 →L[ℝ] Vel3} (hE : ‖E‖ ≤ 1 / 10) :
    1 / 2 ≤ |(-ContinuousLinearMap.id ℝ Vel3 + E).det| ∧
      |(-ContinuousLinearMap.id ℝ Vel3 + E).det| ≤ 3 / 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b E.toLinearMap
  have hM : ∀ i j : Fin 3, |M i j| ≤ 1 / 10 := fun i j ↦ by
    rw [show M i j = (E (EuclideanSpace.basisFun (Fin 3) ℝ j)) i by
      simp [M, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]]
    have h1 := PiLp.norm_apply_le (E (EuclideanSpace.basisFun (Fin 3) ℝ j)) i
    have h2 := E.le_opNorm (EuclideanSpace.basisFun (Fin 3) ℝ j)
    rw [Real.norm_eq_abs] at h1
    rw [(EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 j, mul_one] at h2; linarith
  have hdet_eq : (-ContinuousLinearMap.id ℝ Vel3 + E).det = (-1 + M).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]; congr 1; ext i j
    fin_cases i <;> fin_cases j <;> simp [M, b, LinearMap.toMatrix_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  set D : ℝ := (-1 + M 0 0) * (-1 + M 1 1) * (-1 + M 2 2) + M 0 1 * M 1 2 * M 2 0 +
    M 0 2 * M 1 0 * M 2 1 - (-1 + M 0 0) * M 1 2 * M 2 1 -
    M 0 1 * M 1 0 * (-1 + M 2 2) - M 0 2 * (-1 + M 1 1) * M 2 0
  rw [hdet_eq, show (-1 + M).det = D by rw [Matrix.det_fin_three]; simp only [D, Matrix.add_apply,
    Matrix.neg_apply, Matrix.one_apply, Fin.isValue]; norm_num; ring]
  have h1 : ∀ i : Fin 3, 9 / 10 ≤ 1 - M i i ∧ 1 - M i i ≤ 11 / 10 := fun i ↦ by
    have := abs_le.mp (hM i i); constructor <;> linarith
  have h3 : -1331 / 1000 ≤ (-1 + M 0 0) * (-1 + M 1 1) * (-1 + M 2 2) ∧
      (-1 + M 0 0) * (-1 + M 1 1) * (-1 + M 2 2) ≤ -729 / 1000 := by
    have h01_lo : 81 / 100 ≤ (1 - M 0 0) * (1 - M 1 1) :=
      (mul_le_mul (h1 0).1 (h1 1).1 (by norm_num) (by linarith [(h1 0).1])).trans_eq' (by norm_num)
    have h01_hi : (1 - M 0 0) * (1 - M 1 1) ≤ 121 / 100 :=
      (mul_le_mul (h1 0).2 (h1 1).2 (by linarith [(h1 1).1]) (by norm_num)).trans_eq (by norm_num)
    have h012_lo : 729 / 1000 ≤ (1 - M 0 0) * (1 - M 1 1) * (1 - M 2 2) :=
      (mul_le_mul h01_lo (h1 2).1 (by norm_num) (by linarith)).trans_eq' (by norm_num)
    have h012_hi : (1 - M 0 0) * (1 - M 1 1) * (1 - M 2 2) ≤ 1331 / 1000 :=
      (mul_le_mul h01_hi (h1 2).2 (by linarith [(h1 2).1]) (by norm_num)).trans_eq (by norm_num)
    have hneg : (-1 + M 0 0) * (-1 + M 1 1) * (-1 + M 2 2) =
        -((1 - M 0 0) * (1 - M 1 1) * (1 - M 2 2)) := by ring
    rw [hneg]; constructor <;> linarith
  have hq : ∀ {a b c : ℝ}, |a| ≤ 1 / 10 → |b| ≤ 1 / 10 → |c| ≤ 11 / 10 →
      |a * b * c| ≤ 11 / 1000 := fun {a b c} ha hb hc' ↦ by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul ha hb (abs_nonneg b) (by norm_num)) hc' (abs_nonneg c)
      (by norm_num)).trans_eq (by norm_num)
  have hm : ∀ i : Fin 3, |-1 + M i i| ≤ 11 / 10 := fun i ↦ by
    rw [show -1 + M i i = -(1 - M i i) by ring, abs_neg, abs_of_nonneg (by linarith [(h1 i).1])]
    exact (h1 i).2
  have h110 : ∀ {a : ℝ}, |a| ≤ 1 / 10 → |a| ≤ 11 / 10 := fun ha ↦ ha.trans (by norm_num)
  have hD : -3 / 2 ≤ D ∧ D ≤ -1 / 2 := by
    have t1 := abs_le.mp (hq (hM 0 1) (hM 1 2) (h110 (hM 2 0)))
    have t2 := abs_le.mp (hq (hM 0 2) (hM 1 0) (h110 (hM 2 1)))
    have t3 := abs_le.mp (hq (hM 1 2) (hM 2 1) (hm 0))
    have t4 := abs_le.mp (hq (hM 0 1) (hM 1 0) (hm 2))
    have t5 := abs_le.mp (hq (hM 0 2) (hM 2 0) (hm 1))
    have hD_eq : D = (-1 + M 0 0) * (-1 + M 1 1) * (-1 + M 2 2) + M 0 1 * M 1 2 * M 2 0 +
        M 0 2 * M 1 0 * M 2 1 - M 1 2 * M 2 1 * (-1 + M 0 0) -
        M 0 1 * M 1 0 * (-1 + M 2 2) - M 0 2 * M 2 0 * (-1 + M 1 1) := by simp only [D]; ring
    rw [hD_eq]; constructor <;>
      linarith [h3.1, h3.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]
  rw [abs_of_neg (by linarith)]; constructor <;> linarith
private lemma abs_inner_gravVbCover_pos {x : Pos3} {v : Vel3} (hx : x 2 = 0)
    (hv : v ∈ outgoingVelSet) : 0 < |inner ℝ outwardNormal3 (gravVbCover hφ x v)| := by
  have hpos := (mem_incomingVelSet_iff _).mp (gravVbCover_mem_incoming hφ (Or.inr ⟨hx, hv⟩))
  rwa [inner_outwardNormal3, abs_neg, abs_of_pos hpos]

/-- Two-sided Jacobian determinant bounds for `gravVelToBdryTime hφ x`. -/
theorem abs_det_fderiv_gravVelToBdryTime_bounds (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} {v : Vel3}
    (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    (gravBackwardExitTime hφ x v) ^ 3 / (2 * |inner ℝ outwardNormal3 (gravVbCover hφ x v)|) ≤
      |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) v).det| ∧
    |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) v).det| ≤
      3 * (gravBackwardExitTime hφ x v) ^ 3 /
        (2 * |inner ℝ outwardNormal3 (gravVbCover hφ x v)|) := by
  set T := gravBackwardExitTime hφ x v; set A := fderiv ℝ (fun w ↦ gravCharPos hφ (-T) 0 x w) v
  have hT : 0 < T := gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hv⟩)
  have hvb2 : 0 < gravVbCover hφ x v 2 :=
    (mem_incomingVelSet_iff _).mp (gravVbCover_mem_incoming hφ (Or.inr ⟨hx, hv⟩))
  rw [det_fderiv_gravVelToBdryTime hφ (Or.inr ⟨hx, hv⟩), inner_outwardNormal3, abs_neg,
    abs_of_pos hvb2, abs_div, abs_of_pos hvb2]
  set E : Vel3 →L[ℝ] Vel3 := T⁻¹ • (A + T • ContinuousLinearMap.id ℝ Vel3)
  have hpert : ‖A + T • ContinuousLinearMap.id ℝ Vel3‖ ≤ 1 / 10 * T :=
    fderiv_gravCharPos_vel_perturbation_le hφ hϱ₂ hx hv
  have hE : ‖E‖ ≤ 1 / 10 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
    exact (mul_le_mul_of_nonneg_left hpert (inv_nonneg.mpr hT.le)).trans_eq (by field_simp [hT.ne'])
  have hA_eq : A = T • (-ContinuousLinearMap.id ℝ Vel3 + E) := by
    ext w i; simp only [E, smul_apply, add_apply, neg_apply, ContinuousLinearMap.id_apply,
      PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]; field_simp [hT.ne']; ring
  rw [show |A.det| = T ^ 3 * |(-ContinuousLinearMap.id ℝ Vel3 + E).det| by
    rw [hA_eq, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      finrank_euclideanSpace_fin, abs_mul, abs_of_pos (pow_pos hT 3)]]
  obtain ⟨hlo, hhi⟩ := abs_det_neg_id_add_bounds hE
  refine ⟨(show T ^ 3 / (2 * gravVbCover hφ x v 2) = (T ^ 3 * (1 / 2)) / gravVbCover hφ x v 2 by
      ring) ▸ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (pow_nonneg hT.le 3))
        hvb2.le,
    (show 3 * T ^ 3 / (2 * gravVbCover hφ x v 2) = (T ^ 3 * (3 / 2)) / gravVbCover hφ x v 2 by
      ring) ▸ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (pow_nonneg hT.le 3))
        hvb2.le⟩
theorem abs_det_fderiv_gravVelToBdryTime_ge (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} {v : Vel3}
    (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    (gravBackwardExitTime hφ x v) ^ 3 / (2 * |inner ℝ outwardNormal3 (gravVbCover hφ x v)|) ≤
      |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) v).det| :=
  (abs_det_fderiv_gravVelToBdryTime_bounds hφ hϱ₂ hx hv).1
theorem abs_det_fderiv_gravVelToBdryTime_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} {v : Vel3}
    (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) v).det| ≤
      3 * (gravBackwardExitTime hφ x v) ^ 3 /
        (2 * |inner ℝ outwardNormal3 (gravVbCover hφ x v)|) :=
  (abs_det_fderiv_gravVelToBdryTime_bounds hφ hϱ₂ hx hv).2

/-- Two-sided Jacobian determinant bounds for the forward map `gravVelToFwdBdryTime hφ x`. -/
theorem abs_det_fderiv_gravVelToFwdBdryTime_bounds (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} {v : Vel3}
    (hx : x 2 = 0) (hv : v ∈ incomingVelSet) :
    (gravForwardExitTime hφ x v) ^ 3 / (2 * |inner ℝ outwardNormal3 (gravVfCover hφ x v)|) ≤
      |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToFwdBdryTime hφ x) v).det| ∧
    |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToFwdBdryTime hφ x) v).det| ≤
      3 * (gravForwardExitTime hφ x v) ^ 3 /
        (2 * |inner ℝ outwardNormal3 (gravVfCover hφ x v)|) := by
  have hv' := neg_mem_outgoing_of_incoming hv
  have hcomp : HasFDerivAt (gravVelToFwdBdryTime hφ x)
      (fderiv ℝ (gravVelToBdryTime hφ x) (-v) ∘L (-ContinuousLinearMap.id ℝ Vel3)) v := by
    have h1 := (hasStrictFDerivAt_gravVelToBdryTime hφ (Or.inr ⟨hx, hv'⟩)).hasFDerivAt.comp v
      (hasFDerivAt_id v).neg
    rwa [show (gravVelToBdryTime hφ x ∘ Neg.neg) = gravVelToFwdBdryTime hφ x by
      funext w; exact (gravVelToFwdBdryTime_eq_neg hφ x w).symm] at h1
  have hdet_eq :
      |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToFwdBdryTime hφ x) v).det| =
      |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) (-v)).det| := by
    rw [hcomp.fderiv, ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ← ContinuousLinearMap.det,
      ← ContinuousLinearMap.det, show (-ContinuousLinearMap.id ℝ Vel3).det = -1 by
        rw [ContinuousLinearMap.det, show (-ContinuousLinearMap.id ℝ Vel3).toLinearMap =
          (-1 : ℝ) • LinearMap.id by ext; simp, LinearMap.det_smul, LinearMap.det_id,
          finrank_euclideanSpace_fin]; norm_num, mul_neg_one, abs_neg]
  rw [hdet_eq, gravForwardExitTime_eq_backward_neg, gravVfCover_eq_neg_vb_neg, inner_neg_right,
    abs_neg]
  exact abs_det_fderiv_gravVelToBdryTime_bounds hφ hϱ₂ hx hv'
theorem abs_det_fderiv_gravVelToFwdBdryTime_ge (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} {v : Vel3}
    (hx : x 2 = 0) (hv : v ∈ incomingVelSet) :
    (gravForwardExitTime hφ x v) ^ 3 / (2 * |inner ℝ outwardNormal3 (gravVfCover hφ x v)|) ≤
      |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToFwdBdryTime hφ x) v).det| :=
  (abs_det_fderiv_gravVelToFwdBdryTime_bounds hφ hϱ₂ hx hv).1
theorem abs_det_fderiv_gravVelToFwdBdryTime_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} {v : Vel3}
    (hx : x 2 = 0) (hv : v ∈ incomingVelSet) :
    |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToFwdBdryTime hφ x) v).det| ≤
      3 * (gravForwardExitTime hφ x v) ^ 3 /
        (2 * |inner ℝ outwardNormal3 (gravVfCover hφ x v)|) :=
  (abs_det_fderiv_gravVelToFwdBdryTime_bounds hφ hϱ₂ hx hv).2

/-! ### 6. Local Bijectivity and Global Injectivity -/

/-- Local bijectivity (local diffeomorphism) of `gravVelToBdryTime hφ x` at every outgoing
velocity `v ∈ outgoingVelSet`. -/
theorem gravVelToBdryTime_local_bijective (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} {v : Vel3}
    (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    ∃ U : Set Vel3, ∃ V : Set ((Fin 2 → ℝ) × ℝ), IsOpen U ∧ IsOpen V ∧ v ∈ U ∧
      U ⊆ outgoingVelSet ∧ BijOn (gravVelToBdryTime hφ x) U V := by
  set F : Vel3 → Vel3 := bdryTimeEquiv ∘ gravVelToBdryTime hφ x
  set DF : Vel3 →L[ℝ] Vel3 :=
    bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) v
  have hF_sfd : HasStrictFDerivAt F DF v := bdryTimeEquiv.hasStrictFDerivAt.comp v
    (hasStrictFDerivAt_gravVelToBdryTime hφ (Or.inr ⟨hx, hv⟩))
  have hdet_ne : DF.det ≠ 0 := by
    have hT := gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hv⟩)
    have hvb2 := abs_inner_gravVbCover_pos hφ hx hv
    exact abs_pos.mp ((by positivity : 0 < (gravBackwardExitTime hφ x v) ^ 3 /
      (2 * |inner ℝ outwardNormal3 (gravVbCover hφ x v)|)).trans_le
        (abs_det_fderiv_gravVelToBdryTime_ge hφ hϱ₂ hx hv))
  have hbij : Bijective DF.toLinearMap := (Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_isUnit_det DF.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet_ne))
  let e : Vel3 ≃L[ℝ] Vel3 := (LinearEquiv.ofBijective DF.toLinearMap hbij).toContinuousLinearEquiv
  have hF_e : HasStrictFDerivAt F (e : Vel3 →L[ℝ] Vel3) v :=
    (show (e : Vel3 →L[ℝ] Vel3) = DF by ext w; rfl) ▸ hF_sfd
  let ψ := hF_e.toOpenPartialHomeomorph F
  have hψ_coe : (ψ : Vel3 → Vel3) = F := hF_e.toOpenPartialHomeomorph_coe
  refine ⟨ψ.source ∩ outgoingVelSet, bdryTimeEquiv ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' outgoingVelSet),
    ψ.open_source.inter isOpen_outgoingVelSet,
    (ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target isOpen_outgoingVelSet).preimage
      bdryTimeEquiv.continuous, ⟨hF_e.mem_toOpenPartialHomeomorph_source, hv⟩, inter_subset_right,
    fun u hu ↦ ⟨by simpa [hψ_coe, F] using ψ.map_source hu.1, by
      rw [mem_preimage, show ψ.symm (bdryTimeEquiv (gravVelToBdryTime hφ x u)) = u by
        simpa [hψ_coe, F] using ψ.left_inv hu.1]; exact hu.2⟩,
    fun u₁ hu₁ u₂ hu₂ heq ↦ ψ.injOn hu₁.1 hu₂.1 (by simp only [hψ_coe, F, comp_apply, heq]),
    fun p hp ↦ ⟨ψ.symm (bdryTimeEquiv p), ⟨ψ.map_target hp.1, hp.2⟩, bdryTimeEquiv.injective
      (by simpa only [hψ_coe, F, comp_apply] using ψ.right_inv hp.1)⟩⟩

/-- Local bijectivity of the forward map `gravVelToFwdBdryTime hφ x` at every incoming velocity. -/
theorem gravVelToFwdBdryTime_local_bijective (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} {v : Vel3}
    (hx : x 2 = 0) (hv : v ∈ incomingVelSet) :
    ∃ U : Set Vel3, ∃ V : Set ((Fin 2 → ℝ) × ℝ), IsOpen U ∧ IsOpen V ∧ v ∈ U ∧
      U ⊆ incomingVelSet ∧ BijOn (gravVelToFwdBdryTime hφ x) U V := by
  obtain ⟨U, V, hU, hV, hmem, hsub, hbij⟩ :=
    gravVelToBdryTime_local_bijective hφ hϱ₂ hx (neg_mem_outgoing_of_incoming hv)
  refine ⟨Neg.neg ⁻¹' U, V, hU.preimage continuous_neg, hV, hmem,
    fun w hw ↦ by simpa [mem_outgoingVelSet_iff, mem_incomingVelSet_iff] using hsub hw,
    fun w hw ↦ by rw [gravVelToFwdBdryTime_eq_neg]; exact hbij.mapsTo hw,
    fun w₁ hw₁ w₂ hw₂ heq ↦ neg_injective (hbij.injOn hw₁ hw₂ (by
      rwa [gravVelToFwdBdryTime_eq_neg, gravVelToFwdBdryTime_eq_neg] at heq)),
    fun p hp ↦ by
      obtain ⟨u, hu, rfl⟩ := hbij.surjOn hp
      exact ⟨-u, by simpa using hu, by rw [gravVelToFwdBdryTime_eq_neg, neg_neg]⟩⟩
private lemma sq_norm_intervalIntegral_le {f : ℝ → Vel3} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) : ‖∫ r in a..b, f r‖ ^ 2 ≤ (b - a) * ∫ r in a..b, ‖f r‖ ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  set I := ∫ r in a..b, ‖f r‖; set J := ∫ r in a..b, ‖f r‖ ^ 2; set c := I / (b - a)
  have h1 : Continuous fun r ↦ ‖f r‖ := continuous_norm.comp hf
  have h2 : Continuous fun r ↦ ‖f r‖ ^ 2 := h1.pow 2
  have hnn : 0 ≤ ∫ r in a..b, (‖f r‖ - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun r _ ↦ sq_nonneg _
  rw [intervalIntegral.integral_congr (g := fun r ↦ ‖f r‖ ^ 2 - 2 * c * ‖f r‖ + c ^ 2)
      (fun r _ ↦ by ring),
    intervalIntegral.integral_add (f := fun r ↦ ‖f r‖ ^ 2 - 2 * c * ‖f r‖) (g := fun _ ↦ c ^ 2)
      ((h2.sub (continuous_const.mul h1)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun r ↦ ‖f r‖ ^ 2) (g := fun r ↦ 2 * c * ‖f r‖)
      (h2.intervalIntegrable _ _) ((continuous_const.mul h1).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hcs : I ^ 2 ≤ (b - a) * J := by
    have : -2 * c * I + c ^ 2 * (b - a) = -(I ^ 2 / (b - a)) := by
      simp only [c]; field_simp [hba.ne']; ring
    exact ((div_le_iff₀ hba).mp (by linarith)).trans_eq (mul_comm _ _)
  exact (sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg
      (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)]
    exact intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab)).trans hcs
private lemma arch_min_exp_integral_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∫ s in (0 : ℝ)..T, min s (T - s) * Real.exp (-c * T * min s (T - s)) ≤ 1 / c := by
  set a := c * T; have ha : 0 < a := mul_pos hc hT
  have hcont : Continuous fun s : ℝ ↦ min s (T - s) * Real.exp (-a * min s (T - s)) :=
    (continuous_id.min (continuous_const.sub continuous_id)).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.min (continuous_const.sub continuous_id))))
  have hcont_u : Continuous fun u : ℝ ↦ u * Real.exp (-a * u) :=
    continuous_id'.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  set J := ∫ u in (0 : ℝ)..(T / 2), u * Real.exp (-a * u)
  have hJ_nn : 0 ≤ J :=
    intervalIntegral.integral_nonneg (by linarith) fun u hu ↦ mul_nonneg hu.1 (Real.exp_nonneg _)
  have hsplit : ∫ s in (0 : ℝ)..T, min s (T - s) * Real.exp (-a * min s (T - s)) = 2 * J := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ))
      (b := T / 2) (c := T) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_congr (a := (0 : ℝ)) (b := T / 2)
        (g := fun s ↦ s * Real.exp (-a * s)) (fun s hs ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hs; rw [min_eq_left (by linarith [hs.2])]),
      intervalIntegral.integral_congr (a := T / 2) (b := T)
        (g := fun s ↦ (T - s) * Real.exp (-a * (T - s))) (fun s hs ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hs; rw [min_eq_right (by linarith [hs.1])]),
      intervalIntegral.integral_comp_sub_left (fun u ↦ u * Real.exp (-a * u)) T]
    simp only [sub_self, show T - T / 2 = T / 2 by ring, J]; ring
  have hB1 : 2 * J ≤ T ^ 2 / 4 := by
    have hle : J ≤ ∫ u in (0 : ℝ)..(T / 2), u := intervalIntegral.integral_mono_on (by linarith)
      (hcont_u.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _) fun u hu ↦ by
        have := Real.exp_le_one_iff.mpr (show -a * u ≤ 0 by nlinarith [hu.1]); nlinarith [hu.1]
    rw [integral_id] at hle; linarith
  have hB2 : 2 * J ≤ 2 / a ^ 2 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ -((a * r + 1) / a ^ 2) * Real.exp (-a * r))
      (fun u (_ : u ∈ uIcc 0 (T / 2)) ↦ by
        have h1 : HasDerivAt (fun r ↦ -((a * r + 1) / a ^ 2)) (-(1 / a)) u := by
          convert ((((hasDerivAt_id' u).const_mul a).add_const 1).div_const (a ^ 2)).neg using 1
          field_simp [ha.ne']
        have h2 : HasDerivAt (fun r ↦ Real.exp (-a * r)) (-a * Real.exp (-a * u)) u := by
          convert ((hasDerivAt_id' u).const_mul (-a)).exp using 1; ring
        convert h1.mul h2 using 1; field_simp [ha.ne']; ring) (hcont_u.intervalIntegrable _ _)
    change J = _ at hint
    have : 0 ≤ ((a * (T / 2) + 1) / a ^ 2) * Real.exp (-a * (T / 2)) := by positivity
    simp only [mul_zero, zero_add, Real.exp_zero, mul_one] at hint
    rw [neg_mul, sub_neg_eq_add] at hint
    have hJ_le : J ≤ 1 / a ^ 2 := by linarith
    linarith [show 2 * (1 / a ^ 2) = 2 / a ^ 2 by ring]
  rw [show -c * T = -a by simp [a], hsplit]
  have hsq : (2 * J) ^ 2 ≤ (1 / c) ^ 2 := by
    have := mul_le_mul hB1 hB2 (by linarith) (by positivity)
    have : (T ^ 2 / 4) * (2 / a ^ 2) = 1 / (2 * c ^ 2) := by
      simp only [a]; field_simp [hT.ne', hc.ne']; ring
    have : 1 / (2 * c ^ 2) ≤ (1 / c) ^ 2 := by
      rw [show (1 / c) ^ 2 = 1 / c ^ 2 by ring]; field_simp [hc.ne']; linarith
    nlinarith
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)] at habs

/-- Global injectivity of `gravVelToBdryTime hφ x` on `outgoingVelSet` under `ϱ₂ ≤ ϱ₁ * g / 480`. -/
theorem gravVelToBdryTime_injOn (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} (hx : x 2 = 0) :
    InjOn (gravVelToBdryTime hφ x) outgoingVelSet := by
  intro v₁ hv₁ v₂ hv₂ heq
  have hT_eq : gravBackwardExitTime hφ x v₁ = gravBackwardExitTime hφ x v₂ := congrArg Prod.snd heq
  set T := gravBackwardExitTime hφ x v₁
  have hT : 0 < T := gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hv₁⟩)
  have hxb_eq : gravXbCover hφ x v₁ = gravXbCover hφ x v₂ := by
    ext i; fin_cases i
    · exact congrFun (congrArg Prod.fst heq) 0
    · exact congrFun (congrArg Prod.fst heq) 1
    · exact (gravXbCover_third_eq_zero hφ (Or.inr ⟨hx, hv₁⟩)).trans
        (gravXbCover_third_eq_zero hφ (Or.inr ⟨hx, hv₂⟩)).symm
  set Δ : ℝ → Pos3 := fun s ↦ gravCharPos hφ (-s) 0 x v₁ - gravCharPos hφ (-s) 0 x v₂
  set Δ' : ℝ → Vel3 := fun s ↦ -(gravCharVel hφ (-s) 0 x v₁ - gravCharVel hφ (-s) 0 x v₂)
  set Δ'' : ℝ → Vel3 := fun s ↦
    -(gradient φ (gravCharPos hφ (-s) 0 x v₁) - gradient φ (gravCharPos hφ (-s) 0 x v₂))
  have hΔ0 : Δ 0 = 0 := by simp [Δ]
  have hΔT : Δ T = 0 := by
    dsimp only [Δ]; rw [← gravXbCover_apply hφ x v₁, hT_eq, ← gravXbCover_apply, hxb_eq, sub_self]
  have hdΔ : ∀ s : ℝ, HasDerivAt Δ (Δ' s) s := fun s ↦ by
    have hsub := ((hasDerivAt_gravCharPos hφ 0 x v₁ (-s)).scomp s (hasDerivAt_neg s)).sub
      ((hasDerivAt_gravCharPos hφ 0 x v₂ (-s)).scomp s (hasDerivAt_neg s))
    change HasDerivAt Δ _ s at hsub
    convert hsub using 1; dsimp only [Δ']; rw [neg_smul, one_smul, neg_smul, one_smul]; abel
  have hdΔ' : ∀ s : ℝ, HasDerivAt Δ' (Δ'' s) s := fun s ↦ by
    have hsub := (((hasDerivAt_gravCharVel hφ 0 x v₁ (-s)).scomp s (hasDerivAt_neg s)).sub
      ((hasDerivAt_gravCharVel hφ 0 x v₂ (-s)).scomp s (hasDerivAt_neg s))).neg
    change HasDerivAt Δ' _ s at hsub; convert hsub using 1
    dsimp only [Δ'']; simp only [neg_smul, one_smul, neg_neg, gradient_totalGravPotential hφ]; abel
  have hcont_Δ : Continuous Δ := continuous_iff_continuousAt.mpr fun s ↦ (hdΔ s).continuousAt
  have hcont_Δ' : Continuous Δ' := continuous_iff_continuousAt.mpr fun s ↦ (hdΔ' s).continuousAt
  have hcont_Δ'' : Continuous Δ'' :=
    ((hφ.contDiff_gradient.continuous.comp (continuous_gravCharPos_neg hφ x v₁)).sub
      (hφ.contDiff_gradient.continuous.comp (continuous_gravCharPos_neg hφ x v₂))).neg
  have hcont_sq : Continuous fun r : ℝ ↦ ‖Δ' r‖ ^ 2 := (continuous_norm.comp hcont_Δ').pow 2
  set E := ∫ s in (0 : ℝ)..T, ‖Δ' s‖ ^ 2
  have hE_nn : 0 ≤ E := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have henergy : E = -∫ s in (0 : ℝ)..T, inner ℝ (Δ s) (Δ'' s) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s ∈ uIcc 0 T) ↦
        (hdΔ s).inner ℝ (hdΔ' s))
      (((hcont_Δ.inner hcont_Δ'').add (hcont_Δ'.inner hcont_Δ')).intervalIntegrable _ _)
    rw [hΔT, hΔ0, inner_zero_left, inner_zero_left, sub_self,
      intervalIntegral.integral_add ((hcont_Δ.inner hcont_Δ'').intervalIntegrable _ _)
        ((hcont_Δ'.inner hcont_Δ').intervalIntegrable _ _),
      intervalIntegral.integral_congr (g := fun s ↦ ‖Δ' s‖ ^ 2)
        (fun s _ ↦ real_inner_self_eq_norm_sq (Δ' s))] at hftc
    linarith
  have hΔ_sq : ∀ s ∈ Icc (0 : ℝ) T, ‖Δ s‖ ^ 2 ≤ min s (T - s) * E := fun s hs ↦ by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ))
      (b := s) (c := T) (hcont_sq.intervalIntegrable _ _) (hcont_sq.intervalIntegrable _ _)).symm
    have hL : ‖Δ s‖ ^ 2 ≤ s * E := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hdΔ r)
        (hcont_Δ'.intervalIntegrable (a := 0) (b := s))
      rw [hΔ0, sub_zero] at h1; rw [← h1]
      have hsub : ∫ r in (0 : ℝ)..s, ‖Δ' r‖ ^ 2 ≤ E := by
        linarith [hsplit,
          intervalIntegral.integral_nonneg (μ := volume) hs.2 fun r _ ↦ sq_nonneg ‖Δ' r‖]
      simpa [sub_zero] using (sq_norm_intervalIntegral_le hcont_Δ' hs.1).trans
        (mul_le_mul_of_nonneg_left hsub (by linarith [hs.1]))
    have hR : ‖Δ s‖ ^ 2 ≤ (T - s) * E := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hdΔ r)
        (hcont_Δ'.intervalIntegrable (a := s) (b := T))
      rw [hΔT, zero_sub] at h1; rw [← norm_neg, ← h1]
      have hsub : ∫ r in s..T, ‖Δ' r‖ ^ 2 ≤ E := by
        linarith [hsplit,
          intervalIntegral.integral_nonneg (μ := volume) hs.1 fun r _ ↦ sq_nonneg ‖Δ' r‖]
      exact (sq_norm_intervalIntegral_le hcont_Δ' hs.2).trans
        (mul_le_mul_of_nonneg_left hsub (sub_nonneg.mpr hs.2))
    rw [min_mul_of_nonneg _ _ hE_nn]; exact le_min hL hR
  set c := ϱ₁ * g / 12
  have hc : 0 < c := by have := hφ.ϱ₁_pos; have := hφ.g_pos; positivity
  have hE_le : E ≤ E * ϱ₂ * (1 / c) := by
    have hcont_w : Continuous fun s : ℝ ↦
        (E * ϱ₂) * (min s (T - s) * Real.exp (-c * T * min s (T - s))) :=
      continuous_const.mul ((continuous_id.min (continuous_const.sub continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.min (continuous_const.sub continuous_id)))))
    have hstep1 : E ≤ ∫ s in (0 : ℝ)..T,
        (E * ϱ₂) * (min s (T - s) * Real.exp (-c * T * min s (T - s))) := by
      conv_lhs => rw [henergy, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_mono_on hT.le
        ((hcont_Δ.inner hcont_Δ'').neg.intervalIntegrable _ _)
        (hcont_w.intervalIntegrable _ _) fun s hs ↦ ?_
      have hcs_in : -inner ℝ (Δ s) (Δ'' s) ≤ ‖Δ s‖ * ‖Δ'' s‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-Δ s) (Δ'' s)
      set x₁ := gravCharPos hφ (-s) 0 x v₁; set x₂ := gravCharPos hφ (-s) 0 x v₂
      set m := (g / 12) * T * min s (T - s)
      have hΔ''_le : ‖Δ'' s‖ ≤ ϱ₂ * Real.exp (-c * T * min s (T - s)) * ‖Δ s‖ := by
        have harch1 : m ≤ x₁ 2 := gravCharPos_arch_lower_bound hφ hx hv₁ hs
        have harch2 : m ≤ x₂ 2 := by
          have := gravCharPos_arch_lower_bound hφ hx hv₂ (hT_eq ▸ hs); rwa [← hT_eq] at this
        have hseg : ∀ z ∈ segment ℝ x₂ x₁,
            ‖fderiv ℝ (gradient φ) z‖ ≤ ϱ₂ * Real.exp (-c * T * min s (T - s)) := by
          rintro z ⟨a, b, ha, hb, hab, rfl⟩
          have hz2 : m ≤ (a • x₂ + b • x₁) 2 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have : (a + b) * m = m := by rw [hab, one_mul]
            linarith [mul_le_mul_of_nonneg_left harch2 ha, mul_le_mul_of_nonneg_left harch1 hb]
          have hz2_nn : 0 ≤ (a • x₂ + b • x₁) 2 := by
            have hm_nn : 0 ≤ m := mul_nonneg (mul_nonneg (by linarith [hφ.g_pos]) hT.le)
              (le_min hs.1 (sub_nonneg.mpr hs.2)); linarith
          have hexp_le : Real.exp (c * T * min s (T - s)) ≤ Real.exp (ϱ₁ * (a • x₂ + b • x₁) 2) :=
            Real.exp_le_exp.mpr (by
              have := mul_le_mul_of_nonneg_left hz2 hφ.ϱ₁_pos.le
              have : c * T * min s (T - s) = ϱ₁ * m := by simp [c, m]; ring
              linarith)
          have := (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans (hφ.hess_decay hz2_nn)
          rw [show -c * T * min s (T - s) = -(c * T * min s (T - s)) by ring, Real.exp_neg,
            ← div_eq_mul_inv]; exact (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
        simpa only [Δ'', Δ, norm_neg] using Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ (hφ.contDiff_gradient.contDiffAt (x := z)).differentiableAt one_ne_zero)
          hseg (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      have h1 := hcs_in.trans (mul_le_mul_of_nonneg_left hΔ''_le (norm_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left (hΔ_sq s hs)
        (mul_nonneg hφ.ϱ₂_nonneg (Real.exp_nonneg (-c * T * min s (T - s))))
      linarith
    rw [intervalIntegral.integral_const_mul] at hstep1
    exact hstep1.trans (mul_le_mul_of_nonneg_left (arch_min_exp_integral_le hc hT)
      (mul_nonneg hE_nn hφ.ϱ₂_nonneg))
  have hsmall : ϱ₂ * (1 / c) ≤ 1 / 40 := by
    simp only [c, one_div, inv_div]; rw [mul_div_assoc', div_le_iff₀ (mul_pos hφ.ϱ₁_pos hφ.g_pos)]
    linarith
  have hE0 : E = 0 := by have := mul_le_mul_of_nonneg_left hsmall hE_nn; linarith
  have hΔ'0 : Δ' 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖Δ' 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_sq.continuousAt
      (‖Δ' 0‖ ^ 2 / 2) (by linarith)
    set d := min T (δ / 2); have hd_pos : 0 < d := lt_min hT (by linarith)
    have hlb : (‖Δ' 0‖ ^ 2 / 2) * d ≤ ∫ s in (0 : ℝ)..d, ‖Δ' s‖ ^ 2 := by
      rw [show (‖Δ' 0‖ ^ 2 / 2) * d = ∫ _ in (0 : ℝ)..d, (‖Δ' 0‖ ^ 2 / 2) by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]]
      refine intervalIntegral.integral_mono_on hd_pos.le (continuous_const.intervalIntegrable _ _)
        (hcont_sq.intervalIntegrable _ _) fun s hs ↦ ?_
      have hclose := hδ (show dist s 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt (hs.2.trans (min_le_right _ _)) (by linarith))
      rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).1]
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ))
      (b := d) (c := T) (hcont_sq.intervalIntegrable _ _) (hcont_sq.intervalIntegrable _ _)).symm
    have : ∫ s in (0 : ℝ)..d, ‖Δ' s‖ ^ 2 ≤ E := by
      linarith [hsp, intervalIntegral.integral_nonneg (μ := volume) (min_le_left T (δ / 2))
        fun s _ ↦ sq_nonneg ‖Δ' s‖]
    nlinarith
  simpa only [Δ', neg_zero, gravCharVel_self, neg_eq_zero, sub_eq_zero] using hΔ'0

/-- Global injectivity of `gravVelToFwdBdryTime hφ x` on `incomingVelSet`. -/
theorem gravVelToFwdBdryTime_injOn (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} (hx : x 2 = 0) :
    InjOn (gravVelToFwdBdryTime hφ x) incomingVelSet := by
  intro v₁ hv₁ v₂ hv₂ heq
  rw [gravVelToFwdBdryTime_eq_neg, gravVelToFwdBdryTime_eq_neg] at heq
  exact neg_injective (gravVelToBdryTime_injOn hφ hϱ₂ hx (neg_mem_outgoing_of_incoming hv₁)
    (neg_mem_outgoing_of_incoming hv₂) heq)

/-! ### 7. Integral Change-of-Variables Bounds and Non-Vacuity -/

private lemma hasFDerivWithinAt_bdryTimeEquiv_comp
    {x : Pos3} (hx : x 2 = 0) {s : Set Vel3} (hs_sub : s ⊆ outgoingVelSet) :
    ∀ v ∈ s, HasFDerivWithinAt (bdryTimeEquiv ∘ gravVelToBdryTime hφ x)
      (bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) v) s v :=
  fun v hv ↦ (bdryTimeEquiv.hasFDerivAt.comp v
    (hasStrictFDerivAt_gravVelToBdryTime hφ (Or.inr ⟨hx, hs_sub hv⟩)).hasFDerivAt).hasFDerivWithinAt
private lemma preimage_bdryTimeEquiv_image (x : Pos3) (s : Set Vel3) :
    bdryTimeEquiv ⁻¹' ((bdryTimeEquiv ∘ gravVelToBdryTime hφ x) '' s) =
      (gravVelToBdryTime hφ x) '' s := by
  ext p; simp only [mem_preimage, mem_image, comp_apply]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, bdryTimeEquiv.injective h⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨v, hv, congrArg bdryTimeEquiv h⟩⟩
private lemma grav_jacobian_cancel {T a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    2 * (T ^ 3 / (2 * a)) * (T ^ (-3 : ℤ) * a) = 1 := by
  rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]; field_simp [hT.ne', ha.ne']

/-- Exact Lebesgue integral change-of-variables identity for `gravVelToBdryTime hφ x` on any
measurable subset `s ⊆ outgoingVelSet`. -/
theorem lintegral_image_gravVelToBdryTime (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} (hx : x 2 = 0)
    {s : Set Vel3} (hs : MeasurableSet s) (hs_sub : s ⊆ outgoingVelSet)
    (G : (Fin 2 → ℝ) × ℝ → ℝ≥0∞) :
    ∫⁻ p in (gravVelToBdryTime hφ x) '' s, G p = ∫⁻ v in s, ENNReal.ofReal
      |(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) v).det| *
      G (gravVelToBdryTime hφ x v) := by
  set F : Vel3 → Vel3 := bdryTimeEquiv ∘ gravVelToBdryTime hφ x
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (hasFDerivWithinAt_bdryTimeEquiv_comp hφ hx hs_sub)
    (bdryTimeEquiv.injective.comp_injOn ((gravVelToBdryTime_injOn hφ hϱ₂ hx).mono hs_sub))
    (fun y ↦ G (bdryTimeEquiv.symm y))
  have hlhs : ∫⁻ y in F '' s, G (bdryTimeEquiv.symm y) =
      ∫⁻ p in (gravVelToBdryTime hφ x) '' s, G p := by
    rw [← measurePreserving_bdryTimeEquiv.setLIntegral_comp_preimage_emb
      bdryTimeEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun y ↦ G (bdryTimeEquiv.symm y)) (F '' s), preimage_bdryTimeEquiv_image]; simp
  rw [← hlhs, hjac]; exact setLIntegral_congr_fun hs fun v _ ↦ by simp
private lemma gravSet_cov_lintegral_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} (hx : x 2 = 0)
    {s : Set Vel3} (hs : MeasurableSet s) (hs_sub : s ⊆ outgoingVelSet) (ψ : Vel3 → ℝ≥0∞) :
    ∫⁻ v in s, ψ v ≤ 2 * ∫⁻ p in (gravVelToBdryTime hφ x) '' s,
      ψ (invFunOn (gravVelToBdryTime hφ x) s p) * ENNReal.ofReal (p.2 ^ (-3 : ℤ) *
        |inner ℝ outwardNormal3 (gravVbCover hφ x (invFunOn (gravVelToBdryTime hφ x) s p))|) := by
  have hinj := (gravVelToBdryTime_injOn hφ hϱ₂ hx).mono hs_sub
  set G : (Fin 2 → ℝ) × ℝ → ℝ≥0∞ := fun p ↦ ψ (invFunOn (gravVelToBdryTime hφ x) s p) *
    ENNReal.ofReal (p.2 ^ (-3 : ℤ) *
      |inner ℝ outwardNormal3 (gravVbCover hφ x (invFunOn (gravVelToBdryTime hφ x) s p))|)
  rw [lintegral_image_gravVelToBdryTime hφ hϱ₂ hx hs hs_sub G, ← lintegral_const_mul' 2 _ (by simp)]
  refine setLIntegral_mono_ae' hs (Eventually.of_forall fun v hv ↦ ?_)
  set T := gravBackwardExitTime hφ x v; set a := |inner ℝ outwardNormal3 (gravVbCover hφ x v)|
  have hT := gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hs_sub hv⟩)
  have ha := abs_inner_gravVbCover_pos hφ hx (hs_sub hv)
  have hdet := abs_det_fderiv_gravVelToBdryTime_ge hφ hϱ₂ hx (hs_sub hv)
  have hmul : ENNReal.ofReal 2 * ENNReal.ofReal (T ^ 3 / (2 * a)) *
      ENNReal.ofReal (T ^ (-3 : ℤ) * a) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      grav_jacobian_cancel hT ha, ENNReal.ofReal_one]
  rw [show G (gravVelToBdryTime hφ x v) = ψ v * ENNReal.ofReal (T ^ (-3 : ℤ) * a) by
    dsimp only [G]; rw [hinj.leftInvOn_invFunOn hv]; rfl]
  calc ψ v = 1 * ψ v := (one_mul _).symm
    _ = 2 * (ENNReal.ofReal (T ^ 3 / (2 * a)) * (ψ v * ENNReal.ofReal (T ^ (-3 : ℤ) * a))) := by
        rw [← hmul, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]; ring
    _ ≤ _ := by gcongr
private lemma gravSet_cov_pullback_lintegral_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} (hx : x 2 = 0)
    (m n : ℤ) {s : Set Vel3} (hs : MeasurableSet s) (hs_sub : s ⊆ outgoingVelSet) {I : Set ℝ}
    (himg_sub : (gravVelToBdryTime hφ x) '' s ⊆
      (fun p : (Fin 2 → ℝ) × ℝ ↦ (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) ''
        (unitSquare ×ˢ I))
    (ψ : (Fin 2 → ℝ) × ℝ → ℝ≥0∞) :
    ∫⁻ v in s, ψ (gravVelToBdryTime hφ x v) * ENNReal.ofReal ((gravBackwardExitTime hφ x v) ^ 3 /
        (2 * |inner ℝ outwardNormal3 (gravVbCover hφ x v)|)) ≤
      ∫⁻ p in unitSquare ×ˢ I, ψ (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2) := by
  let shift : (Fin 2 → ℝ) × ℝ → (Fin 2 → ℝ) × ℝ :=
    fun p ↦ (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)
  have hmp : MeasurePreserving shift volume volume :=
    (measurePreserving_add_right volume ![(m : ℝ), (n : ℝ)]).prod (MeasurePreserving.id _)
  have hemb : MeasurableEmbedding shift := ((Homeomorph.addRight ![(m : ℝ), (n : ℝ)]).prodCongr
    (Homeomorph.refl ℝ)).toMeasurableEquiv.measurableEmbedding
  calc _ ≤ ∫⁻ p in (gravVelToBdryTime hφ x) '' s, ψ p := by
        rw [lintegral_image_gravVelToBdryTime hφ hϱ₂ hx hs hs_sub ψ]
        refine setLIntegral_mono_ae' hs (Eventually.of_forall fun v hv ↦ ?_)
        rw [mul_comm]; have := abs_det_fderiv_gravVelToBdryTime_ge hφ hϱ₂ hx (hs_sub hv); gcongr
    _ ≤ ∫⁻ p in shift '' (unitSquare ×ˢ I), ψ p := lintegral_mono_set himg_sub
    _ = ∫⁻ p in unitSquare ×ˢ I, ψ (shift p) := by
        rw [← hmp.setLIntegral_comp_preimage_emb hemb ψ, hemb.injective.preimage_image]

/-- Change-of-variables Lebesgue integral bound on `gravVelBranch hφ x m n`. -/
theorem gravVelBranch_cov_lintegral_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} (hx : x 2 = 0)
    (m n : ℤ) (ψ : Vel3 → ℝ≥0∞) :
    ∫⁻ v in gravVelBranch hφ x m n, ψ v ≤
      2 * ∫⁻ p in (gravVelToBdryTime hφ x) '' (gravVelBranch hφ x m n),
        ψ (invFunOn (gravVelToBdryTime hφ x) (gravVelBranch hφ x m n) p) *
          ENNReal.ofReal (p.2 ^ (-3 : ℤ) * |inner ℝ outwardNormal3 (gravVbCover hφ x
            (invFunOn (gravVelToBdryTime hφ x) (gravVelBranch hφ x m n) p))|) :=
  gravSet_cov_lintegral_le hφ hϱ₂ hx (measurableSet_gravVelBranch hφ hx m n)
    (gravVelBranch_subset_outgoingVelSet hφ x m n) ψ

/-- Pullback Lebesgue integral change-of-variables bound over `unitSquare ×ˢ Set.Ioi (0 : ℝ)`. -/
theorem gravVelBranch_cov_pullback_lintegral_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3}
    (hx : x 2 = 0) (m n : ℤ) (ψ : (Fin 2 → ℝ) × ℝ → ℝ≥0∞) :
    ∫⁻ v in gravVelBranch hφ x m n, ψ (gravVelToBdryTime hφ x v) *
        ENNReal.ofReal ((gravBackwardExitTime hφ x v) ^ 3 /
          (2 * |inner ℝ outwardNormal3 (gravVbCover hφ x v)|)) ≤
      ∫⁻ p in unitSquare ×ˢ Ioi (0 : ℝ), ψ (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2) := by
  refine gravSet_cov_pullback_lintegral_le hφ hϱ₂ hx m n (measurableSet_gravVelBranch hφ hx m n)
    (gravVelBranch_subset_outgoingVelSet hφ x m n) (fun p hp ↦ ?_) ψ
  rcases hp with ⟨v, hv, rfl⟩
  exact ⟨(fun i : Fin 2 ↦ gravXbCover hφ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i,
    gravBackwardExitTime hφ x v), ⟨hv.2, gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hv.1⟩)⟩,
    Prod.ext (funext fun i ↦ by simp) rfl⟩

/-- Bochner integral change-of-variables bound on `gravVelBranch hφ x m n` for nonnegative `ψ`. -/
theorem gravVelBranch_cov_integral_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} (hx : x 2 = 0)
    (m n : ℤ) {ψ : Vel3 → ℝ} (hψ_nn : ∀ v ∈ gravVelBranch hφ x m n, 0 ≤ ψ v)
    (hψ_int : IntegrableOn (fun p : (Fin 2 → ℝ) × ℝ ↦
        ψ (invFunOn (gravVelToBdryTime hφ x) (gravVelBranch hφ x m n) p) * (p.2 ^ (-3 : ℤ) *
          |inner ℝ outwardNormal3 (gravVbCover hφ x
            (invFunOn (gravVelToBdryTime hφ x) (gravVelBranch hφ x m n) p))|))
      ((gravVelToBdryTime hφ x) '' (gravVelBranch hφ x m n))) :
    ∫ v in gravVelBranch hφ x m n, ψ v ≤
      2 * ∫ p in (gravVelToBdryTime hφ x) '' (gravVelBranch hφ x m n),
        ψ (invFunOn (gravVelToBdryTime hφ x) (gravVelBranch hφ x m n) p) * (p.2 ^ (-3 : ℤ) *
          |inner ℝ outwardNormal3 (gravVbCover hφ x
            (invFunOn (gravVelToBdryTime hφ x) (gravVelBranch hφ x m n) p))|) := by
  set s := gravVelBranch hφ x m n; set F : Vel3 → Vel3 := bdryTimeEquiv ∘ gravVelToBdryTime hφ x
  have hs := measurableSet_gravVelBranch hφ hx m n
  have hs_sub := gravVelBranch_subset_outgoingVelSet hφ x m n
  have hinj := (gravVelToBdryTime_injOn hφ hϱ₂ hx).mono hs_sub
  have hF_deriv := hasFDerivWithinAt_bdryTimeEquiv_comp hφ hx hs_sub
  have hF_inj : InjOn F s := bdryTimeEquiv.injective.comp_injOn hinj
  set g_rhs : (Fin 2 → ℝ) × ℝ → ℝ := fun p ↦
    ψ (invFunOn (gravVelToBdryTime hφ x) s p) * (p.2 ^ (-3 : ℤ) *
      |inner ℝ outwardNormal3 (gravVbCover hφ x (invFunOn (gravVelToBdryTime hφ x) s p))|)
  have hemb := bdryTimeEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have htrans : ∫ p in (gravVelToBdryTime hφ x) '' s, g_rhs p =
      ∫ y in F '' s, g_rhs (bdryTimeEquiv.symm y) := by
    rw [← measurePreserving_bdryTimeEquiv.setIntegral_preimage_emb hemb
      (fun y ↦ g_rhs (bdryTimeEquiv.symm y)) (F '' s), preimage_bdryTimeEquiv_image]; simp
  have hint_y : IntegrableOn (fun y ↦ g_rhs (bdryTimeEquiv.symm y)) (F '' s) volume := by
    have h := measurePreserving_bdryTimeEquiv.integrableOn_comp_preimage hemb
      (f := fun y ↦ g_rhs (bdryTimeEquiv.symm y)) (s := F '' s)
    rw [preimage_bdryTimeEquiv_image, show ((fun y ↦ g_rhs (bdryTimeEquiv.symm y)) ∘
      bdryTimeEquiv) = g_rhs by funext p; exact congrArg g_rhs (bdryTimeEquiv.symm_apply_apply p)]
      at h; exact h.mp hψ_int
  have hint_pull := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hF_deriv
    hF_inj (fun y ↦ g_rhs (bdryTimeEquiv.symm y))).mp hint_y
  rw [htrans, integral_image_eq_integral_abs_det_fderiv_smul volume hs hF_deriv hF_inj
    (fun y ↦ g_rhs (bdryTimeEquiv.symm y)), ← integral_const_mul]
  have hpt : ∀ v ∈ s, ψ v ≤
      2 * (|(bdryTimeEquiv.toContinuousLinearMap ∘L fderiv ℝ (gravVelToBdryTime hφ x) v).det| •
        g_rhs (bdryTimeEquiv.symm (F v))) := fun v hv ↦ by
    set T := gravBackwardExitTime hφ x v; set a := |inner ℝ outwardNormal3 (gravVbCover hφ x v)|
    have hT : 0 < T := gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hs_sub hv⟩)
    have ha : 0 < a := abs_inner_gravVbCover_pos hφ hx (hs_sub hv)
    rw [smul_eq_mul, show g_rhs (bdryTimeEquiv.symm (F v)) = ψ v * (T ^ (-3 : ℤ) * a) by
      simp only [F, comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      dsimp only [g_rhs]; rw [hinj.leftInvOn_invFunOn hv]; rfl]
    have hle := mul_le_mul_of_nonneg_right
      (abs_det_fderiv_gravVelToBdryTime_ge hφ hϱ₂ hx (hs_sub hv))
      (mul_nonneg (hψ_nn v hv) (mul_nonneg (zpow_nonneg hT.le (-3 : ℤ)) ha.le))
    have hfac := grav_jacobian_cancel hT ha
    have heq : 2 * (T ^ 3 / (2 * a) * (ψ v * (T ^ (-3 : ℤ) * a))) = ψ v := by
      linear_combination ψ v * hfac
    linarith
  by_cases hint_ψ : IntegrableOn ψ s volume
  · exact setIntegral_mono_on hint_ψ (hint_pull.const_mul 2) hs hpt
  · rw [integral_undef hint_ψ]; exact setIntegral_nonneg hs fun v hv ↦ (hψ_nn v hv).trans (hpt v hv)

/-- Forward change-of-variables Lebesgue integral bound on `gravFwdVelBranch hφ x m n`. -/
theorem gravFwdVelBranch_cov_lintegral_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} (hx : x 2 = 0)
    (m n : ℤ) (ψ : Vel3 → ℝ≥0∞) :
    ∫⁻ v in gravFwdVelBranch hφ x m n, ψ v ≤
      2 * ∫⁻ p in (gravVelToFwdBdryTime hφ x) '' (gravFwdVelBranch hφ x m n),
        ψ (invFunOn (gravVelToFwdBdryTime hφ x) (gravFwdVelBranch hφ x m n) p) *
          ENNReal.ofReal (p.2 ^ (-3 : ℤ) * |inner ℝ outwardNormal3 (gravVfCover hφ x
            (invFunOn (gravVelToFwdBdryTime hφ x) (gravFwdVelBranch hφ x m n) p))|) := by
  set s := gravVelBranch hφ x m n; set sf := gravFwdVelBranch hφ x m n
  have hlhs : ∫⁻ v in sf, ψ v = ∫⁻ u in s, ψ (-u) := by
    rw [show sf = Neg.neg ⁻¹' s from gravFwdVelBranch_eq_preimage_neg hφ x m n]
    simpa only [neg_neg] using (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
      (Homeomorph.neg Vel3).toMeasurableEquiv.measurableEmbedding (fun u ↦ ψ (-u)) s
  have himg : (gravVelToFwdBdryTime hφ x) '' sf = (gravVelToBdryTime hφ x) '' s := by
    ext p; simp only [mem_image, show sf = Neg.neg ⁻¹' s from gravFwdVelBranch_eq_preimage_neg ..,
      mem_preimage]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨-v, hv, by rwa [gravVelToFwdBdryTime_eq_neg] at h⟩, fun ⟨u, hu, h⟩ ↦
      ⟨-u, by simpa using hu, by rw [gravVelToFwdBdryTime_eq_neg, neg_neg]; exact h⟩⟩
  rw [hlhs, himg]
  refine (gravVelBranch_cov_lintegral_le hφ hϱ₂ hx m n (fun u ↦ ψ (-u))).trans_eq ?_
  have hs_sub := gravVelBranch_subset_outgoingVelSet hφ x m n
  have hinj := (gravVelToBdryTime_injOn hφ hϱ₂ hx).mono hs_sub
  congr 1; refine setLIntegral_congr_fun ?_ fun p hp ↦ ?_
  · have hm := measurable_image_of_fderivWithin (measurableSet_gravVelBranch hφ hx m n)
      (hasFDerivWithinAt_bdryTimeEquiv_comp hφ hx hs_sub) (bdryTimeEquiv.injective.comp_injOn hinj)
    rw [← preimage_bdryTimeEquiv_image]; exact hm.preimage bdryTimeEquiv.continuous.measurable
  · rcases hp with ⟨u, hu, rfl⟩
    have hinv2 : invFunOn (gravVelToFwdBdryTime hφ x) sf (gravVelToBdryTime hφ x u) = -u := by
      rw [show gravVelToBdryTime hφ x u = gravVelToFwdBdryTime hφ x (-u) by
        rw [gravVelToFwdBdryTime_eq_neg, neg_neg]]
      exact ((gravVelToFwdBdryTime_injOn hφ hϱ₂ hx).mono
        (gravFwdVelBranch_subset_incomingVelSet hφ x m n)).leftInvOn_invFunOn
          (by rw [gravFwdVelBranch_eq_preimage_neg]; simpa using hu)
    rw [hinj.leftInvOn_invFunOn hu, hinv2, gravVfCover_eq_neg_vb_neg, neg_neg, inner_neg_right,
      abs_neg]

/-- Forward pullback change-of-variables bound over `unitSquare ×ˢ Set.Ioi (0 : ℝ)`. -/
theorem gravFwdVelBranch_cov_pullback_lintegral_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3}
    (hx : x 2 = 0) (m n : ℤ) (ψ : (Fin 2 → ℝ) × ℝ → ℝ≥0∞) :
    ∫⁻ v in gravFwdVelBranch hφ x m n, ψ (gravVelToFwdBdryTime hφ x v) *
        ENNReal.ofReal ((gravForwardExitTime hφ x v) ^ 3 /
          (2 * |inner ℝ outwardNormal3 (gravVfCover hφ x v)|)) ≤
      ∫⁻ p in unitSquare ×ˢ Ioi (0 : ℝ), ψ (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2) := by
  refine le_trans (le_of_eq ?_) (gravVelBranch_cov_pullback_lintegral_le hφ hϱ₂ hx m n ψ)
  rw [gravFwdVelBranch_eq_preimage_neg,
    ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
      (Homeomorph.neg Vel3).toMeasurableEquiv.measurableEmbedding
      (fun u ↦ ψ (gravVelToBdryTime hφ x u) *
        ENNReal.ofReal ((gravBackwardExitTime hφ x u) ^ 3 /
          (2 * |inner ℝ outwardNormal3 (gravVbCover hφ x u)|))) (gravVelBranch hφ x m n)]
  exact setLIntegral_congr_fun ((measurableSet_gravVelBranch hφ hx m n).preimage measurable_neg)
    fun v _ ↦ by rw [gravVelToFwdBdryTime_eq_neg, gravForwardExitTime_eq_backward_neg,
      gravVfCover_eq_neg_vb_neg, inner_neg_right, abs_neg]

/-- Cycle-indexed change-of-variables bound restricting `t_b ∈ (0, t_j)` on
`gravCycleVelBranch hφ x t_j m n`. -/
theorem gravCycleVelBranch_cov_lintegral_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3} (hx : x 2 = 0)
    (t_j : ℝ) (m n : ℤ) (ψ : Vel3 → ℝ≥0∞) :
    ∫⁻ v in gravCycleVelBranch hφ x t_j m n, ψ v ≤
      2 * ∫⁻ p in (gravVelToBdryTime hφ x) '' (gravCycleVelBranch hφ x t_j m n),
        ψ (invFunOn (gravVelToBdryTime hφ x) (gravCycleVelBranch hφ x t_j m n) p) *
          ENNReal.ofReal (p.2 ^ (-3 : ℤ) * |inner ℝ outwardNormal3 (gravVbCover hφ x
            (invFunOn (gravVelToBdryTime hφ x) (gravCycleVelBranch hφ x t_j m n) p))|) :=
  gravSet_cov_lintegral_le hφ hϱ₂ hx (measurableSet_gravCycleVelBranch hφ hx t_j m n)
    ((gravCycleVelBranch_subset_gravVelBranch hφ x t_j m n).trans
      (gravVelBranch_subset_outgoingVelSet hφ x m n)) ψ

/-- Cycle-indexed pullback change-of-variables bound over `unitSquare ×ˢ Set.Ioo (0 : ℝ) t_j`. -/
theorem gravCycleVelBranch_cov_pullback_lintegral_le (hϱ₂ : ϱ₂ ≤ ϱ₁ * g / 480) {x : Pos3}
    (hx : x 2 = 0) (t_j : ℝ) (m n : ℤ) (ψ : (Fin 2 → ℝ) × ℝ → ℝ≥0∞) :
    ∫⁻ v in gravCycleVelBranch hφ x t_j m n, ψ (gravVelToBdryTime hφ x v) *
        ENNReal.ofReal ((gravBackwardExitTime hφ x v) ^ 3 /
          (2 * |inner ℝ outwardNormal3 (gravVbCover hφ x v)|)) ≤
      ∫⁻ p in unitSquare ×ˢ Ioo (0 : ℝ) t_j, ψ (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2) := by
  refine gravSet_cov_pullback_lintegral_le hφ hϱ₂ hx m n
    (measurableSet_gravCycleVelBranch hφ hx t_j m n)
    ((gravCycleVelBranch_subset_gravVelBranch hφ x t_j m n).trans
      (gravVelBranch_subset_outgoingVelSet hφ x m n)) (fun p hp ↦ ?_) ψ
  rcases hp with ⟨v, hv, rfl⟩
  exact ⟨(fun i : Fin 2 ↦ gravXbCover hφ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i,
    gravBackwardExitTime hφ x v), ⟨hv.1.2, gravBackwardExitTime_pos hφ (Or.inr ⟨hx, hv.1.1⟩), hv.2⟩,
    Prod.ext (funext fun i ↦ by simp) rfl⟩
end WithPotential

/-- Non-vacuity witness: there exists a nontrivial admissible gravitational perturbation satisfying
the smallness condition `ϱ₂ ≤ ϱ₁ * g / 480`. -/
theorem exists_isGravPotential_small_perturbation :
    ∃ ε > 0, IsGravPotential 10 2 (1 / 1000) (1 / 1000) (sampleGravPerturbation ε) ∧
      (1 / 1000 : ℝ) ≤ 2 * 10 / 480 ∧ sampleGravPerturbation ε ≠ 0 := by
  obtain ⟨ε, hε, hφ, hne⟩ := exists_isGravPotential_sampleGravPerturbation
  exact ⟨ε, hε, hφ, by norm_num, hne⟩
end KineticTransport

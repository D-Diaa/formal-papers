/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RotationalWaterWaves.SolitaryResolvent

/-!
# Physical-Space Strip Resolvent Equations and Exponential Weight Consistency

This module establishes the physical-space PDE, boundary conditions, and principal-eigenmode
orthogonality satisfied by the lifted strip resolvent (`IsStripPhysSol`, `isStripPhysSol_res`,
and its tuple projection `res_phys_pde`), together with Phragmén--Lindelöf energy-convexity
uniqueness for homogeneous physical-space strip solutions (`IsStripHomPhysSol`,
`eq_zero_of_isStripHomPhysSol`) and exponential weight consistency for arbitrary weight pairs
`σ₁, σ₂ ∈ [0, 3/2] \ {1}` (`ResWeightConsistent`, `resWeightConsistent_of_mem`, and the
`σ = 0` vs. `σ = 3/2` specialization `res_weight_consistent`).
-/

public section

open Set MeasureTheory Filter ContinuousLinearMap

namespace WaterWave

namespace StripBackground

variable (S : StripBackground)

/-! ### Physical-Space PDE, Boundary Conditions, and Orthogonality -/

/-- Physical-space strip PDE, boundary conditions, and principal-eigenmode orthogonality at
horizontal position `X : ℝ` for `(u, w)` with horizontal derivatives `(u', u'')` and forcing
`(N₁, M₂)` (where `M₂'` is the horizontal derivative of `M₂`). -/
structure IsStripPhysSol (u u' u'' w N₁ M₂ M₂' : ℝ → StripSlice) (X : ℝ) : Prop where
  hasDerivAt_u : HasDerivAt u (u' X) X
  hasDerivAt_u' : HasDerivAt u' (u'' X) X
  hasDerivAt_M₂ : HasDerivAt M₂ (M₂' X) X
  hasDerivWithinAt_u_vert : ∀ p ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (evalClamped (u X))
      (((S.a p ^ 3 : ℝ) : ℂ) * (evalClamped (w X) p - evalClamped (N₁ X) p))
      (Icc (0 : ℝ) 1) p
  hasDerivWithinAt_w_vert : ∀ p ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (evalClamped (w X))
      (-(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (u'' X) p -
        (S.lam : ℂ) * evalClamped (M₂' X) p +
        (((S.M1Val : ℝ) : ℂ)⁻¹ *
          (-S.intPhiDerivCLM (N₁ X) + (S.lam : ℂ) * S.intPhiCLM (M₂' X))) *
          (((S.φ p / S.a p : ℝ) : ℂ)))
      (Icc (0 : ℝ) 1) p
  bc_bottom : evalClamped (u X) 0 = 0
  bc_top : evalClamped (w X) 1 = evalClamped (u X) 1
  orth_phi : (∫ p in (0 : ℝ)..1, ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (u X) p) = 0

/-- Homogeneous physical-space strip PDE, boundary conditions, and principal-eigenmode
orthogonality at horizontal position `X : ℝ` (zero forcing). -/
structure IsStripHomPhysSol (u u' u'' w : ℝ → StripSlice) (X : ℝ) : Prop where
  hasDerivAt_u : HasDerivAt u (u' X) X
  hasDerivAt_u' : HasDerivAt u' (u'' X) X
  hasDerivWithinAt_u_vert : ∀ p ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (evalClamped (u X))
      (((S.a p ^ 3 : ℝ) : ℂ) * evalClamped (w X) p)
      (Icc (0 : ℝ) 1) p
  hasDerivWithinAt_w_vert : ∀ p ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (evalClamped (w X))
      (-(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (u'' X) p)
      (Icc (0 : ℝ) 1) p
  bc_bottom : evalClamped (u X) 0 = 0
  bc_top : evalClamped (w X) 1 = evalClamped (u X) 1
  orth_phi : (∫ p in (0 : ℝ)..1, ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (u X) p) = 0

/-- The difference of two physical-space strip solutions whose forcing `(N₁, M₂')` agrees at `X`
satisfies the homogeneous physical-space strip PDE, boundary conditions, and orthogonality. -/
theorem isStripHomPhysSol_sub
    {u₁ u₁' u₁'' w₁ N₁₁ M₂₁ M₂₁' u₂ u₂' u₂'' w₂ N₁₂ M₂₂ M₂₂' : ℝ → StripSlice} {X : ℝ}
    (h₂ : S.IsStripPhysSol u₂ u₂' u₂'' w₂ N₁₂ M₂₂ M₂₂' X)
    (h₁ : S.IsStripPhysSol u₁ u₁' u₁'' w₁ N₁₁ M₂₁ M₂₁' X)
    (hN : N₁₂ X = N₁₁ X) (hM' : M₂₂' X = M₂₁' X) :
    S.IsStripHomPhysSol (fun t ↦ u₂ t - u₁ t) (fun t ↦ u₂' t - u₁' t)
      (fun t ↦ u₂'' t - u₁'' t) (fun t ↦ w₂ t - w₁ t) X where
  hasDerivAt_u := h₂.hasDerivAt_u.sub h₁.hasDerivAt_u
  hasDerivAt_u' := h₂.hasDerivAt_u'.sub h₁.hasDerivAt_u'
  hasDerivWithinAt_u_vert := fun p hp ↦ by
    refine ((h₂.hasDerivWithinAt_u_vert p hp).sub
      (h₁.hasDerivWithinAt_u_vert p hp)).congr_deriv ?_
    rw [hN]
    simp only [evalClamped_def, ContinuousMap.sub_apply]
    ring
  hasDerivWithinAt_w_vert := fun p hp ↦ by
    refine ((h₂.hasDerivWithinAt_w_vert p hp).sub
      (h₁.hasDerivWithinAt_w_vert p hp)).congr_deriv ?_
    rw [hN, hM']
    simp only [evalClamped_def, ContinuousMap.sub_apply]
    ring
  bc_bottom := by
    change evalClamped (u₂ X) 0 - evalClamped (u₁ X) 0 = 0
    rw [h₂.bc_bottom, h₁.bc_bottom, sub_self]
  bc_top := by
    change evalClamped (w₂ X) 1 - evalClamped (w₁ X) 1 =
      evalClamped (u₂ X) 1 - evalClamped (u₁ X) 1
    rw [h₂.bc_top, h₁.bc_top]
  orth_phi := by
    have hi : ∀ f : StripSlice, IntervalIntegrable
        (fun p ↦ ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped f p) volume 0 1 := fun f ↦
      ((Complex.continuous_ofReal.comp_continuousOn (S.hprinc.robin.continuousOn_phi.div
        S.ha_cont fun _ hp ↦ S.ha_ne hp)).mul
        (continuous_evalClamped f).continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hsub : (∫ p in (0 : ℝ)..1,
        ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (u₂ X - u₁ X) p) =
        (∫ p in (0 : ℝ)..1, ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (u₂ X) p) -
        ∫ p in (0 : ℝ)..1, ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (u₁ X) p := by
      rw [← intervalIntegral.integral_sub (hi _) (hi _)]
      exact intervalIntegral.integral_congr fun p _ ↦ by
        simp only [evalClamped_def, ContinuousMap.sub_apply, mul_sub]
    rw [hsub, h₂.orth_phi, h₁.orth_phi, sub_self]

/-- Physical-space exponential rescaling `X ↦ e^{-σ X} • wfInv f X` and its first two horizontal
derivatives for `f ∈ W_{m + 3}(StripSlice)`. -/
private lemma hasDerivAt_exp_neg_smul_wfInv (σ : ℝ) {m : ℕ}
    (f : WeightedFourier StripSlice (m + 3)) (X : ℝ) :
    let u : ℝ → StripSlice := fun t ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ) • wfInv f t
    let u' : ℝ → StripSlice := fun t ↦
      ((Real.exp (-(σ * t)) : ℝ) : ℂ) •
        (wfInv (wfMulFreq (m + 2) f) t - (σ : ℂ) • wfInv f t)
    let u'' : ℝ → StripSlice := fun t ↦
      ((Real.exp (-(σ * t)) : ℝ) : ℂ) •
        (wfInv (wfMulFreq (m + 1) (wfMulFreq (m + 2) f)) t -
          (2 * σ : ℂ) • wfInv (wfMulFreq (m + 2) f) t +
          (σ ^ 2 : ℂ) • wfInv f t)
    HasDerivAt u (u' X) X ∧ HasDerivAt u' (u'' X) X := by
  intro u u' u''
  have hd1 : HasDerivAt (wfInv f) (wfInv (wfMulFreq (m + 2) f) X) X :=
    hasDerivAt_wfInv f X
  have hd2 : HasDerivAt (wfInv (wfMulFreq (m + 2) f))
      (wfInv (wfMulFreq (m + 1) (wfMulFreq (m + 2) f)) X) X :=
    hasDerivAt_wfInv (wfMulFreq (m + 2) f) X
  have hexp : HasDerivAt (fun t : ℝ ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ))
      ((-(σ : ℂ)) * ((Real.exp (-(σ * X)) : ℝ) : ℂ)) X := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(σ * t)) (-σ) X := by
      have h : HasDerivAt (fun t : ℝ ↦ (-σ) * t) (-σ) X := by
        simpa [mul_one] using (hasDerivAt_id X).const_mul (-σ)
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(σ * t)))
        ((-σ) * Real.exp (-(σ * X))) X := by
      simpa [mul_comm] using h1.exp
    refine h2.ofReal_comp.congr_deriv ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
  constructor
  · refine (hexp.smul hd1).congr_deriv ?_
    dsimp only [u']
    ext p
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    ring
  · refine (hexp.smul (hd2.sub (hd1.const_smul (σ : ℂ)))).congr_deriv ?_
    dsimp only [u'']
    ext p
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- The lifted strip resolvent `(resV, resW2)`, after exponential rescaling by `e^{-σ X}`,
satisfies the physical-space strip PDE, boundary conditions, and principal-eigenmode
orthogonality for every `σ ∈ [0, 3/2] \ {1}` and `(n₁, m₂) ∈ W_3(StripSlice)^2`. -/
theorem isStripPhysSol_res {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) (X : ℝ) :
    S.IsStripPhysSol
      (fun t ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ) • wfInv (S.resV hσ hσ1 n₁ m₂) t)
      (fun t ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ) •
        (wfInv (wfMulFreq 2 (S.resV hσ hσ1 n₁ m₂)) t -
          (σ : ℂ) • wfInv (S.resV hσ hσ1 n₁ m₂) t))
      (fun t ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ) •
        (wfInv (wfMulFreq 1 (wfMulFreq 2 (S.resV hσ hσ1 n₁ m₂))) t -
          (2 * σ : ℂ) • wfInv (wfMulFreq 2 (S.resV hσ hσ1 n₁ m₂)) t +
          (σ ^ 2 : ℂ) • wfInv (S.resV hσ hσ1 n₁ m₂) t))
      (fun t ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ) • wfInv (S.resW2 hσ hσ1 n₁ m₂) t)
      (fun t ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ) • wfInv n₁ t)
      (fun t ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ) • wfInv m₂ t)
      (fun t ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ) •
        (wfInv (wfMulFreq 2 m₂) t - (σ : ℂ) • wfInv m₂ t))
      X := by
  set V := S.resV hσ hσ1 n₁ m₂
  set W := S.resW2 hσ hσ1 n₁ m₂
  set e : ℝ → ℂ := fun t ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ)
  set u : ℝ → StripSlice := fun t ↦ e t • wfInv V t
  set u'' : ℝ → StripSlice := fun t ↦
    e t • (wfInv (wfMulFreq 1 (wfMulFreq 2 V)) t - (2 * σ : ℂ) • wfInv (wfMulFreq 2 V) t +
      (σ ^ 2 : ℂ) • wfInv V t)
  set w : ℝ → StripSlice := fun t ↦ e t • wfInv W t
  set N₁ : ℝ → StripSlice := fun t ↦ e t • wfInv n₁ t
  set M₂' : ℝ → StripSlice := fun t ↦
    e t • (wfInv (wfMulFreq 2 m₂) t - (σ : ℂ) • wfInv m₂ t)
  set c : ℂ := ((S.M1Val : ℝ) : ℂ)⁻¹ *
    (-S.intPhiDerivCLM (N₁ X) + (S.lam : ℂ) * S.intPhiCLM (M₂' X))
  have hdu := hasDerivAt_exp_neg_smul_wfInv σ V X
  have hdm := hasDerivAt_exp_neg_smul_wfInv σ m₂ X
  have hsol_ae : ∀ᵐ k ∂volume,
      IsStripBvpSol (vorticityPrimitive S.ω) S.s S.lam S.φ σ k (n₁ k) (m₂ k)
        (evalClamped (V k)) (evalClamped (W k)) := by
    filter_upwards [S.resV_ae_eq hσ hσ1 n₁ m₂, S.resW2_ae_eq hσ hσ1 n₁ m₂] with k hV hW
    rw [hV, hW]
    exact S.isStripBvpSol_resCLM hσ hσ1 k (n₁ k) (m₂ k)
  -- Vertical derivative of `V`: `V_p = fluxVp`.
  have hVp_d : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (wfInv V X))
        (evalClamped (wfInv (S.fluxVp hσ hσ1 n₁ m₂) X) p) (Icc (0 : ℝ) 1) p := by
    refine wfInv_hasDerivWithinAt_of_ae ?_ X
    filter_upwards [hsol_ae, S.fluxVp_ae_eq hσ hσ1 n₁ m₂, S.resW2_ae_eq hσ hσ1 n₁ m₂] with
      k hsol hfp hW
    intro p hp
    refine (hsol.1 p hp).congr_deriv ?_
    rw [hfp, S.fluxCLM_apply, ← hW]
    simp only [evalClamped_of_mem _ hp, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
      S.aCubeSlice_apply, S.a_eq]
    rfl
  have hu_p : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (u X))
        (((S.a p ^ 3 : ℝ) : ℂ) * (evalClamped (w X) p - evalClamped (N₁ X) p))
        (Icc (0 : ℝ) 1) p := fun p hp ↦ by
    have h1 : HasDerivWithinAt (fun q ↦ e X * evalClamped (wfInv V X) q)
        (e X * evalClamped (wfInv (S.fluxVp hσ hσ1 n₁ m₂) X) p) (Icc (0 : ℝ) 1) p :=
      (hVp_d p hp).const_mul (e X)
    have hfun : evalClamped (u X) = fun q ↦ e X * evalClamped (wfInv V X) q := rfl
    rw [hfun]
    refine h1.congr_deriv ?_
    rw [S.fluxVp_eq_aCube_mul, wfInv_mapCLM, wfInv_sub]
    simp only [evalClamped_of_mem _ hp, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, S.aCubeSlice_apply, smul_eq_mul, mul_apply', w, N₁]
    ring
  -- Vertical derivative of `W` in `W_1(StripSlice)`:
  set Lphi : ℂ →L[ℂ] StripSlice :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) S.phiDivASlice
  set gW : WeightedFourier StripSlice 1 :=
    wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice)
      (-((S.lam ^ 2 : ℝ) : ℂ) •
        (wfMulFreq 1 (wfMulFreq 2 V) - (2 * σ : ℂ) • wfEmbed (by omega : 1 ≤ 2) (wfMulFreq 2 V) +
          (σ ^ 2 : ℂ) • wfEmbed (by omega : 1 ≤ 3) V)) -
    (S.lam : ℂ) • (wfEmbed (by omega : 1 ≤ 2) (wfMulFreq 2 m₂) -
      (σ : ℂ) • wfEmbed (by omega : 1 ≤ 3) m₂) +
    ((S.M1Val : ℝ) : ℂ)⁻¹ •
      wfMapCLM Lphi
        (-wfMapCLM S.intPhiDerivCLM (wfEmbed (by omega : 1 ≤ 3) n₁) +
          (S.lam : ℂ) • wfMapCLM S.intPhiCLM
            (wfEmbed (by omega : 1 ≤ 2) (wfMulFreq 2 m₂) -
              (σ : ℂ) • wfEmbed (by omega : 1 ≤ 3) m₂))
  have hW_ae : ∀ᵐ k ∂volume, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (wfEmbed (by omega : 1 ≤ 3) W k))
        (evalClamped (gW k) p) (Icc (0 : ℝ) 1) p := by
    set termV := wfMulFreq 1 (wfMulFreq 2 V) -
      (2 * σ : ℂ) • wfEmbed (by omega : 1 ≤ 2) (wfMulFreq 2 V) +
      (σ ^ 2 : ℂ) • wfEmbed (by omega : 1 ≤ 3) V
    set termM := wfEmbed (by omega : 1 ≤ 2) (wfMulFreq 2 m₂) -
      (σ : ℂ) • wfEmbed (by omega : 1 ≤ 3) m₂
    set termC := -wfMapCLM S.intPhiDerivCLM (wfEmbed (by omega : 1 ≤ 3) n₁) +
      (S.lam : ℂ) • wfMapCLM S.intPhiCLM termM
    have hV_t : (fun k ↦ termV k) =ᵐ[volume]
        fun k ↦ ((2 * Real.pi * Complex.I * (k : ℂ) - (σ : ℂ)) ^ 2) • V k := by
      filter_upwards [wf_add_ae (wfMulFreq 1 (wfMulFreq 2 V) -
            (2 * σ : ℂ) • wfEmbed (by omega : 1 ≤ 2) (wfMulFreq 2 V))
          ((σ ^ 2 : ℂ) • wfEmbed (by omega : 1 ≤ 3) V),
        wf_sub_ae (wfMulFreq 1 (wfMulFreq 2 V))
          ((2 * σ : ℂ) • wfEmbed (by omega : 1 ≤ 2) (wfMulFreq 2 V)),
        wf_smul_ae (2 * σ : ℂ) (wfEmbed (by omega : 1 ≤ 2) (wfMulFreq 2 V)),
        wf_smul_ae (σ ^ 2 : ℂ) (wfEmbed (by omega : 1 ≤ 3) V),
        wfMulFreq_ae_eq (wfMulFreq 2 V), wfMulFreq_ae_eq V,
        wfEmbed_ae_eq (by omega : 1 ≤ 2) (wfMulFreq 2 V),
        wfEmbed_ae_eq (by omega : 1 ≤ 3) V] with k ha hs hsm1 hsm2 hmf1 hmf2 he1 he2
      dsimp only [termV]
      rw [ha, hs, hsm1, hsm2, he1, he2, hmf1, hmf2]
      ext p; simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        smul_eq_mul]; ring
    have hM_t : (fun k ↦ termM k) =ᵐ[volume]
        fun k ↦ (2 * Real.pi * Complex.I * (k : ℂ) - (σ : ℂ)) • m₂ k := by
      filter_upwards [wf_sub_ae (wfEmbed (by omega : 1 ≤ 2) (wfMulFreq 2 m₂))
          ((σ : ℂ) • wfEmbed (by omega : 1 ≤ 3) m₂),
        wf_smul_ae (σ : ℂ) (wfEmbed (by omega : 1 ≤ 3) m₂),
        wfEmbed_ae_eq (by omega : 1 ≤ 2) (wfMulFreq 2 m₂),
        wfEmbed_ae_eq (by omega : 1 ≤ 3) m₂, wfMulFreq_ae_eq m₂] with k hs hsm he1 he2 hmf
      dsimp only [termM]
      rw [hs, hsm, he1, he2, hmf, sub_smul]
    have hC_t : (fun k ↦ termC k) =ᵐ[volume]
        fun k ↦ -S.intPhiDerivCLM (n₁ k) +
          (Complex.I * stripFreq S.lam σ k) * S.intPhiCLM (m₂ k) := by
      filter_upwards [wf_add_ae (-wfMapCLM S.intPhiDerivCLM (wfEmbed (by omega : 1 ≤ 3) n₁))
          ((S.lam : ℂ) • wfMapCLM S.intPhiCLM termM),
        wf_neg_ae (wfMapCLM S.intPhiDerivCLM (wfEmbed (by omega : 1 ≤ 3) n₁)),
        wf_smul_ae (S.lam : ℂ) (wfMapCLM S.intPhiCLM termM),
        wfMapCLM_ae_eq S.intPhiDerivCLM (wfEmbed (by omega : 1 ≤ 3) n₁),
        wfEmbed_ae_eq (by omega : 1 ≤ 3) n₁,
        wfMapCLM_ae_eq S.intPhiCLM termM, hM_t] with k ha hn hsm h1 he1 h2 hmt
      dsimp only [termC]
      rw [ha, hn, hsm, h1, he1, h2, hmt, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      congr 2
      apply Complex.ext
      · simp
      · simp; ring
    set part1 := wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice)
      (-((S.lam ^ 2 : ℝ) : ℂ) • termV)
    set part2 := (S.lam : ℂ) • termM
    set part3 := ((S.M1Val : ℝ) : ℂ)⁻¹ • wfMapCLM Lphi termC
    filter_upwards [hsol_ae, wfEmbed_ae_eq (by omega : 1 ≤ 3) W,
      wf_add_ae (part1 - part2) part3, wf_sub_ae part1 part2,
      wfMapCLM_ae_eq (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice)
        (-((S.lam ^ 2 : ℝ) : ℂ) • termV),
      wf_smul_ae (-((S.lam ^ 2 : ℝ) : ℂ)) termV,
      wf_smul_ae (S.lam : ℂ) termM,
      wf_smul_ae ((S.M1Val : ℝ) : ℂ)⁻¹ (wfMapCLM Lphi termC),
      wfMapCLM_ae_eq Lphi termC,
      hV_t, hM_t, hC_t] with k hsol hWe ha hs hm1 hsmv hsmm hsmc hm2 hvt hmt hct
    intro p hp
    rw [hWe]
    refine (hsol.2.1 p hp).congr_deriv ?_
    change _ = evalClamped ((part1 - part2 + part3) k) p
    rw [ha, hs]
    dsimp only [part1, part2, part3]
    rw [hm1, hsmv, hsmm, hsmc, hm2, hvt, hmt, hct]
    have hζ1 : (S.lam : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) - (σ : ℂ)) =
        Complex.I * stripFreq S.lam σ k := by
      apply Complex.ext
      · simp
      · simp; ring
    have hζ2 : -(((S.lam ^ 2 : ℝ) : ℂ)) * (2 * Real.pi * Complex.I * (k : ℂ) - (σ : ℂ)) ^ 2 =
        stripFreq S.lam σ k ^ 2 := by
      have hsq := congrArg (fun z : ℂ ↦ -(z ^ 2)) hζ1
      have hi2 : -((Complex.I * stripFreq S.lam σ k) ^ 2) = stripFreq S.lam σ k ^ 2 := by
        linear_combination -(stripFreq S.lam σ k ^ 2) * Complex.I_sq
      rw [hi2] at hsq
      rw [← hsq]; push_cast; ring
    have hproj : stripProjCoeff (vorticityPrimitive S.ω) S.s S.lam S.φ σ k (n₁ k) (m₂ k) =
        ((S.M1Val : ℝ) : ℂ)⁻¹ * (-S.intPhiDerivCLM (n₁ k) +
          (Complex.I * stripFreq S.lam σ k) * S.intPhiCLM (m₂ k)) := by
      rw [stripProjCoeff_def, S.M1Val_eq, S.a_eq, S.intPhiDerivCLM_apply, S.intPhiCLM_apply]
    rw [hproj, ← S.a_eq]
    simp only [Lphi, evalClamped_of_mem _ hp, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_apply',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      S.aInvSlice_apply, S.phiDivASlice_apply, div_eq_mul_inv]
    linear_combination
      -((V k) ⟨p, hp⟩ * (S.a p : ℂ)⁻¹) * hζ2 + (m₂ k) ⟨p, hp⟩ * hζ1
  have hWp_d := wfInv_hasDerivWithinAt_of_ae hW_ae X
  have hw_p : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (w X))
        (-(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (u'' X) p -
          (S.lam : ℂ) * evalClamped (M₂' X) p +
          c * (((S.φ p / S.a p : ℝ) : ℂ)))
        (Icc (0 : ℝ) 1) p := fun p hp ↦ by
    have h1 : HasDerivWithinAt
        (fun q ↦ e X * evalClamped (wfInv (wfEmbed (by omega : 1 ≤ 3) W) X) q)
        (e X * evalClamped (wfInv gW X) p) (Icc (0 : ℝ) 1) p :=
      (hWp_d p hp).const_mul (e X)
    have hfun : evalClamped (w X) =
        fun q ↦ e X * evalClamped (wfInv (wfEmbed (by omega : 1 ≤ 3) W) X) q := by
      ext q; rw [wfInv_embed]; rfl
    rw [hfun]
    refine h1.congr_deriv ?_
    dsimp only [gW]
    rw [wfInv_add, wfInv_sub, wfInv_mapCLM, wfInv_smul, wfInv_add, wfInv_sub, wfInv_smul,
      wfInv_smul, wfInv_embed, wfInv_embed, wfInv_smul, wfInv_sub, wfInv_embed, wfInv_smul,
      wfInv_embed, wfInv_smul, wfInv_mapCLM, wfInv_add, wfInv_neg, wfInv_mapCLM, wfInv_embed,
      wfInv_smul, wfInv_mapCLM, wfInv_sub, wfInv_embed, wfInv_smul, wfInv_embed]
    simp only [Lphi, evalClamped_of_mem _ hp, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_apply',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      S.aInvSlice_apply, S.phiDivASlice_apply, c, N₁, M₂', u'', map_smul, div_eq_mul_inv]
    ring
  -- Boundary conditions `u(X, 0) = 0`, `w(X, 1) = u(X, 1)`, and orthogonality `∫ (φ/a) u = 0`:
  have hu0 : evalClamped (u X) 0 = 0 := by
    have h0 : wfMapCLM (evalPtCLM ⟨0, left_mem_Icc.mpr zero_le_one⟩) V = 0 := by
      refine wf_ext_ae ?_
      filter_upwards [wfMapCLM_ae_eq (evalPtCLM ⟨0, left_mem_Icc.mpr zero_le_one⟩) V,
        wf_zero_ae (E := ℂ) (m := 3), hsol_ae] with k h1 h2 hsol
      rw [h1, h2, evalPtCLM_apply]
      simpa [evalClamped_of_mem _ (left_mem_Icc.mpr zero_le_one)] using hsol.2.2.1
    have hX := congrArg (fun h ↦ wfInv h X) h0
    rw [wfInv_mapCLM, wfInv_zero, evalPtCLM_apply] at hX
    rw [evalClamped_of_mem _ (left_mem_Icc.mpr zero_le_one)]
    dsimp only [u]
    rw [ContinuousMap.smul_apply, smul_eq_mul, hX, mul_zero]
  have hw1 : evalClamped (w X) 1 = evalClamped (u X) 1 := by
    have h1 : wfMapCLM (evalPtCLM ⟨1, right_mem_Icc.mpr zero_le_one⟩) (W - V) = 0 := by
      refine wf_ext_ae ?_
      filter_upwards [wfMapCLM_ae_eq (evalPtCLM ⟨1, right_mem_Icc.mpr zero_le_one⟩) (W - V),
        wf_sub_ae W V, wf_zero_ae (E := ℂ) (m := 3), hsol_ae] with k h1 hsub hz hsol
      rw [h1, hsub, hz, evalPtCLM_apply, ContinuousMap.sub_apply]
      have hbc := hsol.2.2.2
      rw [evalClamped_of_mem _ (right_mem_Icc.mpr zero_le_one),
        evalClamped_of_mem _ (right_mem_Icc.mpr zero_le_one)] at hbc
      exact sub_eq_zero.mpr hbc
    have hX := congrArg (fun h ↦ wfInv h X) h1
    rw [wfInv_mapCLM, wfInv_sub, wfInv_zero, evalPtCLM_apply, ContinuousMap.sub_apply] at hX
    have heq : wfInv W X ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
        wfInv V X ⟨1, right_mem_Icc.mpr zero_le_one⟩ := sub_eq_zero.mp hX
    rw [evalClamped_of_mem _ (right_mem_Icc.mpr zero_le_one),
      evalClamped_of_mem _ (right_mem_Icc.mpr zero_le_one)]
    dsimp only [w, u]
    rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, heq]
  have horth : (∫ p in (0 : ℝ)..1, ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (u X) p) = 0 := by
    set Lorth : StripSlice →L[ℂ] ℂ :=
      sliceIntWeightCLM (fun p ↦ S.φ p / S.a p)
        (S.hprinc.robin.continuousOn_phi.div S.ha_cont fun _ hp ↦ S.ha_ne hp)
        (S.Cφ / S.m₀) (div_nonneg S.hCφ_pos.le S.hm₀.le) fun p hp ↦ by
          rw [abs_div, abs_of_pos (S.ha_pos hp)]
          exact div_le_div₀ S.hCφ_pos.le
            (abs_le.mpr ⟨by nlinarith [(S.hφ_bdd p hp).1, hp.1, S.hcφ, S.hCφ], (S.hφ_bdd p hp).2.1⟩)
            S.hm₀ (S.ha_lo hp)
    have h0 : wfMapCLM Lorth V = 0 := by
      refine wf_ext_ae ?_
      filter_upwards [wfMapCLM_ae_eq Lorth V, wf_zero_ae (E := ℂ) (m := 3), hsol_ae] with
        k h1 hz hsol
      rw [h1, hz, sliceIntWeightCLM_apply, S.a_eq]
      exact stripBvpSol_orth (S.Ω_eq ▸ S.hΩ_cont) S.hs S.hm₀ S.ha_bdd S.hprinc hσ.1 hσ1 hsol
    have hX := congrArg (fun h ↦ wfInv h X) h0
    rw [wfInv_mapCLM, wfInv_zero] at hX
    have hsm : Lorth (u X) = e X * Lorth (wfInv V X) := map_smul Lorth (e X) (wfInv V X)
    rw [hX, mul_zero] at hsm
    simpa only [Lorth, sliceIntWeightCLM_apply] using hsm
  exact ⟨hdu.1, hdu.2, hdm.1, hu_p, hw_p, hu0, hw1, horth⟩

/-- Complete physical-space PDE, boundary conditions, and orthogonality satisfied by
`e^{-σ X} wfInv (resV, resW2)` for any `σ ∈ [0, 3/2] \ {1}` and `(n₁, m₂) ∈ W_3(StripSlice)^2`.
This is the tuple projection of `isStripPhysSol_res`. -/
theorem res_phys_pde {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) (X : ℝ) :
    let V := S.resV hσ hσ1 n₁ m₂
    let W := S.resW2 hσ hσ1 n₁ m₂
    let e := fun t : ℝ ↦ ((Real.exp (-(σ * t)) : ℝ) : ℂ)
    let u : ℝ → StripSlice := fun t ↦ e t • wfInv V t
    let u' : ℝ → StripSlice := fun t ↦ e t • (wfInv (wfMulFreq 2 V) t - (σ : ℂ) • wfInv V t)
    let u'' : ℝ → StripSlice := fun t ↦
      e t • (wfInv (wfMulFreq 1 (wfMulFreq 2 V)) t - (2 * σ : ℂ) • wfInv (wfMulFreq 2 V) t +
        (σ ^ 2 : ℂ) • wfInv V t)
    let w : ℝ → StripSlice := fun t ↦ e t • wfInv W t
    let N₁ : ℝ → StripSlice := fun t ↦ e t • wfInv n₁ t
    let M₂ : ℝ → StripSlice := fun t ↦ e t • wfInv m₂ t
    let M₂' : ℝ → StripSlice := fun t ↦
      e t • (wfInv (wfMulFreq 2 m₂) t - (σ : ℂ) • wfInv m₂ t)
    let c : ℂ := ((S.M1Val : ℝ) : ℂ)⁻¹ *
      (-S.intPhiDerivCLM (N₁ X) + (S.lam : ℂ) * S.intPhiCLM (M₂' X))
    HasDerivAt u (u' X) X ∧
    HasDerivAt u' (u'' X) X ∧
    HasDerivAt M₂ (M₂' X) X ∧
    (∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (u X))
        (((S.a p ^ 3 : ℝ) : ℂ) * (evalClamped (w X) p - evalClamped (N₁ X) p))
        (Icc (0 : ℝ) 1) p) ∧
    (∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (w X))
        (-(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (u'' X) p -
          (S.lam : ℂ) * evalClamped (M₂' X) p +
          c * (((S.φ p / S.a p : ℝ) : ℂ)))
        (Icc (0 : ℝ) 1) p) ∧
    evalClamped (u X) 0 = 0 ∧
    evalClamped (w X) 1 = evalClamped (u X) 1 ∧
    (∫ p in (0 : ℝ)..1, ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (u X) p) = 0 := by
  dsimp only
  have h := S.isStripPhysSol_res hσ hσ1 n₁ m₂ X
  exact ⟨h.hasDerivAt_u, h.hasDerivAt_u', h.hasDerivAt_M₂, h.hasDerivWithinAt_u_vert,
    h.hasDerivWithinAt_w_vert, h.bc_bottom, h.bc_top, h.orth_phi⟩

/-! ### Phragmén--Lindelöf Uniqueness and Exponential Weight Consistency -/

/-- Weighted `L²` real-bilinear energy form
`B(f, g) = ∫₀¹ Re(conj(f(p)) * g(p)) / a(p) dp` on `StripSlice`. -/
private noncomputable def energyBilin : StripSlice →L[ℝ] StripSlice →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ ∫ p in (0 : ℝ)..1,
            (star (evalClamped f p) * evalClamped g p).re / S.a p
          map_add' := fun g₁ g₂ ↦ by
            have hi : ∀ g : StripSlice, IntervalIntegrable
                (fun p ↦ (star (evalClamped f p) * evalClamped g p).re / S.a p) volume 0 1 :=
              fun g ↦ (((Complex.continuous_re.comp ((Complex.continuous_conj.comp
                (continuous_evalClamped f)).mul (continuous_evalClamped g))).continuousOn).div
                S.ha_cont fun _ hp ↦ S.ha_ne hp).intervalIntegrable_of_Icc zero_le_one
            rw [← intervalIntegral.integral_add (hi g₁) (hi g₂)]
            exact intervalIntegral.integral_congr fun p _ ↦ by
              simp only [evalClamped_def, ContinuousMap.add_apply, mul_add, Complex.add_re, add_div]
          map_smul' := fun r g ↦ by
            rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun p _ ↦ by
              simp only [evalClamped_def, ContinuousMap.smul_apply, Complex.real_smul]
              rw [show star (f (clampUnit p)) * ((r : ℂ) * g (clampUnit p)) =
                (r : ℂ) * (star (f (clampUnit p)) * g (clampUnit p)) by ring,
                Complex.re_ofReal_mul, mul_div_assoc] }
      map_add' := fun f₁ f₂ ↦ by
        ext g
        have hi : ∀ f : StripSlice, IntervalIntegrable
            (fun p ↦ (star (evalClamped f p) * evalClamped g p).re / S.a p) volume 0 1 :=
          fun f ↦ (((Complex.continuous_re.comp ((Complex.continuous_conj.comp
            (continuous_evalClamped f)).mul (continuous_evalClamped g))).continuousOn).div
            S.ha_cont fun _ hp ↦ S.ha_ne hp).intervalIntegrable_of_Icc zero_le_one
        change _ = (∫ p in (0 : ℝ)..1, (star (evalClamped f₁ p) * evalClamped g p).re / S.a p) +
          ∫ p in (0 : ℝ)..1, (star (evalClamped f₂ p) * evalClamped g p).re / S.a p
        rw [← intervalIntegral.integral_add (hi f₁) (hi f₂)]
        exact intervalIntegral.integral_congr fun p _ ↦ by
          simp only [evalClamped_def, ContinuousMap.add_apply, star_add, add_mul, Complex.add_re,
            add_div]
      map_smul' := fun r f ↦ by
        ext g
        change (∫ p in (0 : ℝ)..1,
            (star (evalClamped (r • f) p) * evalClamped g p).re / S.a p) =
          r * ∫ p in (0 : ℝ)..1, (star (evalClamped f p) * evalClamped g p).re / S.a p
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun p _ ↦ by
          simp only [evalClamped_def, ContinuousMap.smul_apply, Complex.real_smul,
            Complex.star_def, map_mul, Complex.conj_ofReal]
          rw [mul_assoc, Complex.re_ofReal_mul, mul_div_assoc] }
    (1 / S.m₀) fun f g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun p ↦ (star (evalClamped f p) * evalClamped g p).re / S.a p)
        (C := 1 / S.m₀ * ‖f‖ * ‖g‖) fun p hp ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hp
          have ha_pos := S.ha_pos ⟨hp.1.le, hp.2⟩
          rw [Real.norm_eq_abs, abs_div, abs_of_pos ha_pos]
          calc |(star (evalClamped f p) * evalClamped g p).re| / S.a p
              ≤ ‖star (evalClamped f p) * evalClamped g p‖ / S.a p :=
                div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) ha_pos.le
            _ ≤ (‖f‖ * ‖g‖) / S.m₀ := by
                rw [norm_mul, norm_star]
                exact div_le_div₀ (by positivity)
                  (mul_le_mul (norm_evalClamped_le f p) (norm_evalClamped_le g p)
                    (norm_nonneg _) (norm_nonneg _))
                  S.hm₀ (S.ha_lo ⟨hp.1.le, hp.2⟩)
            _ = 1 / S.m₀ * ‖f‖ * ‖g‖ := by ring
      simpa only [sub_zero, abs_one, mul_one] using h

private lemma energyBilin_apply (f g : StripSlice) :
    S.energyBilin f g = ∫ p in (0 : ℝ)..1, (star (evalClamped f p) * evalClamped g p).re / S.a p :=
  rfl

private lemma energyBilin_symm (f g : StripSlice) : S.energyBilin f g = S.energyBilin g f := by
  simp only [energyBilin_apply]
  refine intervalIntegral.integral_congr fun p _ ↦ ?_
  congr 1
  have h := Complex.conj_re (star (evalClamped f p) * evalClamped g p)
  simpa only [map_mul, Complex.star_def, starRingEnd_self_apply, mul_comm] using h.symm

private lemma energyBilin_diag (f : StripSlice) :
    S.energyBilin f f = ∫ p in (0 : ℝ)..1, ‖evalClamped f p‖ ^ 2 / S.a p := by
  rw [energyBilin_apply]
  refine intervalIntegral.integral_congr fun p _ ↦ ?_
  congr 1
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma energyBilin_diag_nonneg (f : StripSlice) : 0 ≤ S.energyBilin f f := by
  rw [S.energyBilin_diag]
  exact intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
    div_nonneg (sq_nonneg _) (S.ha_pos hp).le

/-- **Phragmén--Lindelöf Weight Consistency**: if the forcing pair `(n₁, m₂)` is weight-consistent
between `σ = 0` and `σ = 3/2`, then so are both `(resV, resW2)` and `(fluxVp, fluxLamVX)`. -/
theorem res_weight_consistent {n₁₀ m₂₀ n₁₃₂ m₂₃₂ : WeightedFourier StripSlice 3}
    (hn : ∀ X, wfInv n₁₃₂ X = ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv n₁₀ X)
    (hm : ∀ X, wfInv m₂₃₂ X = ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv m₂₀ X) :
    let hσ0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨le_rfl, by norm_num⟩
    let hσ32 : (3 / 2 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨by norm_num, le_rfl⟩
    let hσ32_ne : (3 / 2 : ℝ) ≠ 1 := by norm_num
    (∀ X, wfInv (S.resV hσ32 hσ32_ne n₁₃₂ m₂₃₂) X =
        ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv (S.resV hσ0 zero_ne_one n₁₀ m₂₀) X) ∧
    (∀ X, wfInv (S.resW2 hσ32 hσ32_ne n₁₃₂ m₂₃₂) X =
        ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv (S.resW2 hσ0 zero_ne_one n₁₀ m₂₀) X) ∧
    (∀ X, wfInv (S.fluxVp hσ32 hσ32_ne n₁₃₂ m₂₃₂) X =
        ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv (S.fluxVp hσ0 zero_ne_one n₁₀ m₂₀) X) ∧
    (∀ X, wfInv (S.fluxLamVX hσ32 hσ32_ne n₁₃₂ m₂₃₂) X =
        ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv (S.fluxLamVX hσ0 zero_ne_one n₁₀ m₂₀) X) := by
  intro hσ0 hσ32 hσ32_ne
  set V₀ := S.resV hσ0 zero_ne_one n₁₀ m₂₀
  set W₀ := S.resW2 hσ0 zero_ne_one n₁₀ m₂₀
  set V₃₂ := S.resV hσ32 hσ32_ne n₁₃₂ m₂₃₂
  set W₃₂ := S.resW2 hσ32 hσ32_ne n₁₃₂ m₂₃₂
  set e : ℝ → ℂ := fun t ↦ ((Real.exp (-((3 / 2) * t)) : ℝ) : ℂ)
  set D : ℝ → StripSlice := fun t ↦ e t • wfInv V₃₂ t - wfInv V₀ t
  set D' : ℝ → StripSlice := fun t ↦
    e t • (wfInv (wfMulFreq 2 V₃₂) t - (((3 / 2 : ℝ) : ℂ)) • wfInv V₃₂ t) -
      wfInv (wfMulFreq 2 V₀) t
  set D'' : ℝ → StripSlice := fun t ↦
    e t • (wfInv (wfMulFreq 1 (wfMulFreq 2 V₃₂)) t -
      (2 * ((3 / 2 : ℝ) : ℂ)) • wfInv (wfMulFreq 2 V₃₂) t +
      (((3 / 2 : ℝ) : ℂ) ^ 2) • wfInv V₃₂ t) - wfInv (wfMulFreq 1 (wfMulFreq 2 V₀)) t
  set G : ℝ → StripSlice := fun t ↦ e t • wfInv W₃₂ t - wfInv W₀ t
  have hexp_cancel : ∀ t : ℝ,
      e t * ((Real.exp ((3 / 2) * t) : ℝ) : ℂ) = 1 := fun t ↦ by
    have h : Real.exp (-((3 / 2) * t)) * Real.exp ((3 / 2) * t) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp only [e]
    rw [← Complex.ofReal_mul, h, Complex.ofReal_one]
  have hN_eq : ∀ t, e t • wfInv n₁₃₂ t = wfInv n₁₀ t := fun t ↦ by
    rw [hn t, smul_smul, hexp_cancel t, one_smul]
  have hM_eq : ∀ t, e t • wfInv m₂₃₂ t = wfInv m₂₀ t := fun t ↦ by
    rw [hm t, smul_smul, hexp_cancel t, one_smul]
  have hM'_eq : ∀ t, e t • (wfInv (wfMulFreq 2 m₂₃₂) t - (((3 / 2 : ℝ) : ℂ)) • wfInv m₂₃₂ t) =
      wfInv (wfMulFreq 2 m₂₀) t := fun t ↦ by
    have hd32 := (S.res_phys_pde hσ32 hσ32_ne n₁₃₂ m₂₃₂ t).2.2.1
    dsimp only at hd32
    have hd0 := hasDerivAt_wfInv m₂₀ t
    have hfn : (fun τ ↦ e τ • wfInv m₂₃₂ τ) = wfInv m₂₀ := funext hM_eq
    change HasDerivAt (fun τ ↦ e τ • wfInv m₂₃₂ τ)
      (e t • (wfInv (wfMulFreq 2 m₂₃₂) t - (((3 / 2 : ℝ) : ℂ)) • wfInv m₂₃₂ t)) t at hd32
    rw [hfn] at hd32
    exact hd32.unique hd0
  -- Homogeneous PDE + BCs + orthogonality for `(D, G)`:
  have hDG : ∀ t : ℝ,
      HasDerivAt D (D' t) t ∧ HasDerivAt D' (D'' t) t ∧
      (∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (evalClamped (D t)) (((S.a p ^ 3 : ℝ) : ℂ) * evalClamped (G t) p)
          (Icc (0 : ℝ) 1) p) ∧
      (∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (evalClamped (G t))
          (-(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (D'' t) p)
          (Icc (0 : ℝ) 1) p) ∧
      evalClamped (D t) 0 = 0 ∧
      evalClamped (G t) 1 = evalClamped (D t) 1 ∧
      (∫ p in (0 : ℝ)..1, ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (D t) p) = 0 := fun t ↦ by
    have h32 := S.res_phys_pde hσ32 hσ32_ne n₁₃₂ m₂₃₂ t
    have h0 := S.res_phys_pde hσ0 zero_ne_one n₁₀ m₂₀ t
    dsimp only at h32 h0
    have h0_u : (fun τ ↦ ((Real.exp (-(0 * τ)) : ℝ) : ℂ) • wfInv V₀ τ) = wfInv V₀ := by
      ext τ; simp
    have h0_u' : (fun τ ↦ ((Real.exp (-(0 * τ)) : ℝ) : ℂ) •
        (wfInv (wfMulFreq 2 V₀) τ - ((0 : ℝ) : ℂ) • wfInv V₀ τ)) = wfInv (wfMulFreq 2 V₀) := by
      ext τ; simp
    have h0_u'' : ((Real.exp (-(0 * t)) : ℝ) : ℂ) •
        (wfInv (wfMulFreq 1 (wfMulFreq 2 V₀)) t - (2 * ((0 : ℝ) : ℂ)) • wfInv (wfMulFreq 2 V₀) t +
          (((0 : ℝ) : ℂ) ^ 2) • wfInv V₀ t) = wfInv (wfMulFreq 1 (wfMulFreq 2 V₀)) t := by
      simp
    have h0_w : ((Real.exp (-(0 * t)) : ℝ) : ℂ) • wfInv W₀ t = wfInv W₀ t := by simp
    have h0_N : ((Real.exp (-(0 * t)) : ℝ) : ℂ) • wfInv n₁₀ t = wfInv n₁₀ t := by simp
    have h0_M' : ((Real.exp (-(0 * t)) : ℝ) : ℂ) •
        (wfInv (wfMulFreq 2 m₂₀) t - ((0 : ℝ) : ℂ) • wfInv m₂₀ t) = wfInv (wfMulFreq 2 m₂₀) t := by
      simp
    have h0_u_t : ((Real.exp (-(0 * t)) : ℝ) : ℂ) • wfInv V₀ t = wfInv V₀ t := by simp
    have h0_u'_t : ((Real.exp (-(0 * t)) : ℝ) : ℂ) •
        (wfInv (wfMulFreq 2 V₀) t - ((0 : ℝ) : ℂ) • wfInv V₀ t) = wfInv (wfMulFreq 2 V₀) t := by
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := h32.1
      have h2 := h0.1
      rw [h0_u, h0_u'_t] at h2
      exact h1.sub h2
    · have h1 := h32.2.1
      have h2 := h0.2.1
      rw [h0_u', h0_u''] at h2
      exact h1.sub h2
    · intro p hp
      have h1 := h32.2.2.2.1 p hp
      have h2 := h0.2.2.2.1 p hp
      rw [h0_u_t, h0_w, h0_N] at h2
      refine (h1.sub h2).congr_deriv ?_
      rw [hN_eq t]
      simp only [G, evalClamped_def, ContinuousMap.sub_apply]
      ring
    · intro p hp
      have h1 := h32.2.2.2.2.1 p hp
      have h2 := h0.2.2.2.2.1 p hp
      rw [h0_w, h0_u'', h0_N, h0_M'] at h2
      refine (h1.sub h2).congr_deriv ?_
      rw [hN_eq t, hM'_eq t]
      simp only [D'', evalClamped_def, ContinuousMap.sub_apply]
      ring
    · have h1 := h32.2.2.2.2.2.1
      have h2 := h0.2.2.2.2.2.1
      rw [h0_u_t] at h2
      change evalClamped (e t • wfInv V₃₂ t) 0 - evalClamped (wfInv V₀ t) 0 = 0
      rw [h1, h2, sub_self]
    · have h1 := h32.2.2.2.2.2.2.1
      have h2 := h0.2.2.2.2.2.2.1
      rw [h0_u_t, h0_w] at h2
      change evalClamped (e t • wfInv W₃₂ t) 1 - evalClamped (wfInv W₀ t) 1 =
        evalClamped (e t • wfInv V₃₂ t) 1 - evalClamped (wfInv V₀ t) 1
      rw [h1, h2]
    · have h1 := h32.2.2.2.2.2.2.2
      have h2 := h0.2.2.2.2.2.2.2
      rw [h0_u_t] at h2
      have hi : ∀ f : StripSlice, IntervalIntegrable
          (fun p ↦ ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped f p) volume 0 1 := fun f ↦
        ((Complex.continuous_ofReal.comp_continuousOn (S.hprinc.robin.continuousOn_phi.div
          S.ha_cont fun _ hp ↦ S.ha_ne hp)).mul
          (continuous_evalClamped f).continuousOn).intervalIntegrable_of_Icc zero_le_one
      have hsub : (∫ p in (0 : ℝ)..1, ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (D t) p) =
          (∫ p in (0 : ℝ)..1, ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (e t • wfInv V₃₂ t) p) -
          ∫ p in (0 : ℝ)..1, ((S.φ p / S.a p : ℝ) : ℂ) * evalClamped (wfInv V₀ t) p := by
        rw [← intervalIntegral.integral_sub (hi _) (hi _)]
        exact intervalIntegral.integral_congr fun p _ ↦ by
          simp only [D, evalClamped_def, ContinuousMap.sub_apply, mul_sub]
      rw [hsub, h1, h2, sub_self]
  -- Apply `eq_zero_of_second_deriv_ge` to `E(t) = S.energyBilin (D t) (D t)`.
  set E : ℝ → ℝ := fun t ↦ S.energyBilin (D t) (D t)
  set E' : ℝ → ℝ := fun t ↦ 2 * S.energyBilin (D t) (D' t)
  set E'' : ℝ → ℝ := fun t ↦ 2 * (S.energyBilin (D' t) (D' t) + S.energyBilin (D t) (D'' t))
  have hdE1 : ∀ t, HasDerivAt E (E' t) t := fun t ↦ by
    have h := (S.energyBilin.hasFDerivAt.comp_hasDerivAt t (hDG t).1).clm_apply (hDG t).1
    refine h.congr_deriv ?_
    simp only [E', Function.comp_apply]
    rw [S.energyBilin_symm (D' t) (D t)]
    ring
  have hdE2 : ∀ t, HasDerivAt E' (E'' t) t := fun t ↦ by
    have h := ((S.energyBilin.hasFDerivAt.comp_hasDerivAt t (hDG t).1).clm_apply
      (hDG t).2.1).const_mul 2
    refine h.congr_deriv ?_
    simp only [E'', Function.comp_apply]
  have hineq : ∀ t, (31 / 10 : ℝ) ^ 2 * E t ≤ E'' t := fun t ↦ by
    -- Integration by parts in `p` on `∫₀¹ Re(conj(D) * G_p) dp`:
    have hD_c : ContinuousOn (evalClamped (D t)) (Icc (0 : ℝ) 1) :=
      (continuous_evalClamped (D t)).continuousOn
    have hG_c : ContinuousOn (evalClamped (G t)) (Icc (0 : ℝ) 1) :=
      (continuous_evalClamped (G t)).continuousOn
    have hDp_c : ContinuousOn (fun p ↦ ((S.a p ^ 3 : ℝ) : ℂ) * evalClamped (G t) p)
        (Icc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp_continuousOn (S.ha_cont.pow 3)).mul hG_c
    have hGp_c : ContinuousOn
        (fun p ↦ -(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (D'' t) p)
        (Icc (0 : ℝ) 1) :=
      ((continuousOn_const.div (Complex.continuous_ofReal.comp_continuousOn S.ha_cont)
        fun _ hp ↦ Complex.ofReal_ne_zero.mpr (S.ha_ne hp)).neg).mul
        (continuous_evalClamped (D'' t)).continuousOn
    have hprod_d : ∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun q ↦ star (evalClamped (D t) q) * evalClamped (G t) q)
          (star (((S.a p ^ 3 : ℝ) : ℂ) * evalClamped (G t) p) * evalClamped (G t) p +
            star (evalClamped (D t) p) *
              (-(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (D'' t) p))
          (Icc (0 : ℝ) 1) p := fun p hp ↦ by
      have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt p
        ((hDG t).2.2.1 p hp)
      exact hconj.mul ((hDG t).2.2.2.1 p hp)
    have hftc : (∫ p in (0 : ℝ)..1,
        (star (((S.a p ^ 3 : ℝ) : ℂ) * evalClamped (G t) p) * evalClamped (G t) p +
          star (evalClamped (D t) p) *
            (-(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (D'' t) p))) =
        star (evalClamped (D t) 1) * evalClamped (G t) 1 -
          star (evalClamped (D t) 0) * evalClamped (G t) 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        ((Complex.continuous_conj.comp_continuousOn hD_c).mul hG_c)
        (fun p hp ↦ (hprod_d p ⟨hp.1.le, hp.2.le⟩).hasDerivAt (Icc_mem_nhds hp.1 hp.2)) ?_
      exact (((Complex.continuous_conj.comp_continuousOn hDp_c).mul hG_c).add
        ((Complex.continuous_conj.comp_continuousOn hD_c).mul hGp_c)).intervalIntegrable_of_Icc
        zero_le_one
    have hibp_re := congrArg Complex.re hftc
    have hi1 : IntervalIntegrable
        (fun p ↦ star (((S.a p ^ 3 : ℝ) : ℂ) * evalClamped (G t) p) * evalClamped (G t) p)
        volume 0 1 :=
      ((Complex.continuous_conj.comp_continuousOn hDp_c).mul hG_c).intervalIntegrable_of_Icc
        zero_le_one
    have hi2 : IntervalIntegrable
        (fun p ↦ star (evalClamped (D t) p) *
          (-(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (D'' t) p)) volume 0 1 :=
      ((Complex.continuous_conj.comp_continuousOn hD_c).mul hGp_c).intervalIntegrable_of_Icc
        zero_le_one
    rw [intervalIntegral.integral_add hi1 hi2, Complex.add_re,
      ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hi1,
      ← Complex.reCLM.intervalIntegral_comp_comm hi2] at hibp_re
    have hterm1 : (∫ p in (0 : ℝ)..1,
        Complex.reCLM (star (((S.a p ^ 3 : ℝ) : ℂ) * evalClamped (G t) p) * evalClamped (G t) p)) =
        ∫ p in (0 : ℝ)..1,
          ‖((S.a p ^ 3 : ℝ) : ℂ) * evalClamped (G t) p‖ ^ 2 / S.a p ^ 3 := by
      refine intervalIntegral.integral_congr fun p hp ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hp
      have ha3 : 0 < S.a p ^ 3 := pow_pos (S.ha_pos hp) 3
      rw [Complex.reCLM_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha3,
        mul_pow, Complex.star_def, map_mul, Complex.conj_ofReal, mul_assoc,
        Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      field_simp [ha3.ne']
    have hterm2 : (∫ p in (0 : ℝ)..1,
        Complex.reCLM (star (evalClamped (D t) p) *
          (-(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (D'' t) p))) =
        -(S.lam ^ 2) * S.energyBilin (D t) (D'' t) := by
      rw [energyBilin_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun p hp ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hp
      rw [Complex.reCLM_apply]
      have hrearr : star (evalClamped (D t) p) *
          (-(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) * evalClamped (D'' t) p) =
          ((-(S.lam ^ 2) / S.a p : ℝ) : ℂ) *
            (star (evalClamped (D t) p) * evalClamped (D'' t) p) := by
        simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow]; ring
      rw [hrearr, Complex.re_ofReal_mul]; ring
    have hrhs : (star (evalClamped (D t) 1) * evalClamped (G t) 1 -
        star (evalClamped (D t) 0) * evalClamped (G t) 0).re =
        ‖evalClamped (D t) 1‖ ^ 2 := by
      rw [(hDG t).2.2.2.2.1, (hDG t).2.2.2.2.2.1, star_zero, zero_mul, sub_zero,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hterm1, hterm2, hrhs] at hibp_re
    -- Apply `picone_poincare_complex` to `D t`:
    have hpp := picone_poincare_complex (S.Ω_eq ▸ S.hΩ_cont) S.hs S.hm₀ S.hcφ S.hCφ S.ha_bdd
      S.hprinc S.hφ_bdd4 (S.a_eq ▸ (hDG t).2.2.1) (S.a_eq ▸ hDp_c)
      (hDG t).2.2.2.2.1 (S.a_eq ▸ (hDG t).2.2.2.2.2.2)
    rw [← S.a_eq] at hpp
    set μstar := (S.cφ ^ 4 * S.m₀ ^ 2) / (3 * S.M₀ ^ 4 * S.Cφ ^ 4)
    set C_tr := S.M₀ + 2 * S.M₀ ^ 4
    set θ := μstar / (2 * (C_tr + μstar))
    have hμstar_pos : 0 < μstar := by
      have := S.hm₀; have := S.hM₀_pos; have := S.hcφ; have := S.hCφ_pos; positivity
    have hθ_nn : 0 ≤ θ / 2 * (∫ p in (0 : ℝ)..1,
        ‖((S.a p ^ 3 : ℝ) : ℂ) * evalClamped (G t) p‖ ^ 2 / S.a p ^ 3) := by
      have hCtr : 0 < C_tr := by have := S.hM₀_pos; positivity
      have hθ : 0 < θ := div_pos hμstar_pos (by positivity)
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
        div_nonneg (sq_nonneg _) (pow_nonneg (S.ha_pos hp).le 3))
    have hgap : (μstar / 2) * E t ≤ S.lam ^ 2 * S.energyBilin (D t) (D'' t) := by
      have hE_eq : E t = ∫ p in (0 : ℝ)..1, ‖evalClamped (D t) p‖ ^ 2 / S.a p :=
        S.energyBilin_diag (D t)
      rw [hE_eq]
      linarith
    have hlam2_pos : 0 < S.lam ^ 2 := sq_pos_of_pos S.hlam_pos
    have hlam2_le : S.lam ^ 2 ≤ μstar / 10 := S.hlam_sq.trans (min_le_left _ _)
    have h10 : 10 * E t ≤ 2 * S.energyBilin (D t) (D'' t) := by
      have h1 : 10 * S.lam ^ 2 * E t ≤ μstar * E t :=
        mul_le_mul_of_nonneg_right (by linarith) (S.energyBilin_diag_nonneg (D t))
      have h2 : S.lam ^ 2 * (10 * E t) ≤ S.lam ^ 2 * (2 * S.energyBilin (D t) (D'' t)) := by
        linarith
      exact le_of_mul_le_mul_left h2 hlam2_pos
    have hD'_nn : 0 ≤ S.energyBilin (D' t) (D' t) := S.energyBilin_diag_nonneg (D' t)
    have hE_nn : 0 ≤ E t := S.energyBilin_diag_nonneg (D t)
    dsimp only [E'']
    nlinarith
  set B : ℝ := ‖V₃₂‖ + ‖V₀‖
  have hB_nn : 0 ≤ B := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set C : ℝ := B ^ 2 / S.m₀
  have hpos_bd : ∀ t, 0 ≤ t → E t ≤ C := fun t ht ↦ by
    have hD_le : ‖D t‖ ≤ B := by
      have he1 : Real.exp (-((3 / 2) * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖D t‖ ≤ ‖e t • wfInv V₃₂ t‖ + ‖wfInv V₀ t‖ := norm_sub_le _ _
        _ = Real.exp (-((3 / 2) * t)) * ‖wfInv V₃₂ t‖ + ‖wfInv V₀ t‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 * ‖V₃₂‖ + ‖V₀‖ :=
            add_le_add (mul_le_mul he1 (norm_wfInv_le V₃₂ t) (norm_nonneg _) zero_le_one)
              (norm_wfInv_le V₀ t)
        _ = B := by ring
    dsimp only [E]
    rw [S.energyBilin_diag]
    calc (∫ p in (0 : ℝ)..1, ‖evalClamped (D t) p‖ ^ 2 / S.a p)
        ≤ ∫ _ in (0 : ℝ)..1, B ^ 2 / S.m₀ := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
            fun p hp ↦ ?_
          · exact (((continuous_evalClamped (D t)).norm.pow 2).continuousOn.div S.ha_cont
              fun _ hp ↦ S.ha_ne hp).intervalIntegrable_of_Icc zero_le_one
          · exact div_le_div₀ (sq_nonneg B)
              (pow_le_pow_left₀ (norm_nonneg _) ((norm_evalClamped_le (D t) p).trans hD_le) 2)
              S.hm₀ (S.ha_lo hp)
      _ = C := by simp [C]
  have hneg_bd : ∀ t, t ≤ 0 → E t ≤ C * Real.exp (-3 * t) := fun t ht ↦ by
    have hD_le : ‖D t‖ ≤ B * Real.exp (-((3 / 2) * t)) := by
      have he1 : 1 ≤ Real.exp (-((3 / 2) * t)) := Real.one_le_exp (by linarith)
      calc ‖D t‖ ≤ ‖e t • wfInv V₃₂ t‖ + ‖wfInv V₀ t‖ := norm_sub_le _ _
        _ = Real.exp (-((3 / 2) * t)) * ‖wfInv V₃₂ t‖ + ‖wfInv V₀ t‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (-((3 / 2) * t)) * ‖V₃₂‖ + Real.exp (-((3 / 2) * t)) * ‖V₀‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (norm_wfInv_le V₃₂ t) (Real.exp_nonneg _))
              ((norm_wfInv_le V₀ t).trans (by nlinarith [norm_nonneg V₀]))
        _ = B * Real.exp (-((3 / 2) * t)) := by ring
    have hexp_sq : Real.exp (-((3 / 2) * t)) ^ 2 = Real.exp (-3 * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp only [E]
    rw [S.energyBilin_diag]
    calc (∫ p in (0 : ℝ)..1, ‖evalClamped (D t) p‖ ^ 2 / S.a p)
        ≤ ∫ _ in (0 : ℝ)..1, C * Real.exp (-3 * t) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
            fun p hp ↦ ?_
          · exact (((continuous_evalClamped (D t)).norm.pow 2).continuousOn.div S.ha_cont
              fun _ hp ↦ S.ha_ne hp).intervalIntegrable_of_Icc zero_le_one
          · have hsq : ‖evalClamped (D t) p‖ ^ 2 ≤ B ^ 2 * Real.exp (-3 * t) := by
              calc ‖evalClamped (D t) p‖ ^ 2
                  ≤ (B * Real.exp (-((3 / 2) * t))) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) ((norm_evalClamped_le (D t) p).trans hD_le) 2
                _ = B ^ 2 * Real.exp (-3 * t) := by rw [mul_pow, hexp_sq]
            calc ‖evalClamped (D t) p‖ ^ 2 / S.a p
                ≤ (B ^ 2 * Real.exp (-3 * t)) / S.m₀ :=
                  div_le_div₀ (by positivity) hsq S.hm₀ (S.ha_lo hp)
              _ = C * Real.exp (-3 * t) := by dsimp only [C]; ring
      _ = C * Real.exp (-3 * t) := by simp
  have hE_zero : ∀ t, E t = 0 :=
    eq_zero_of_second_deriv_ge (by norm_num : (0 : ℝ) < 31 / 10) (by norm_num : (3 : ℝ) < 31 / 10)
      (fun t ↦ S.energyBilin_diag_nonneg (D t)) hdE1 hdE2 hineq hpos_bd hneg_bd
  have hD_zero : ∀ t, D t = 0 := fun t ↦ by
    set f : ℝ → ℝ := fun p ↦ ‖evalClamped (D t) p‖ ^ 2 / S.a p
    have hint0 : (∫ p in (0 : ℝ)..1, f p) = 0 := by
      rw [← S.energyBilin_diag]; exact hE_zero t
    have hcont : ContinuousOn f (Icc (0 : ℝ) 1) :=
      ((continuous_evalClamped (D t)).norm.pow 2).continuousOn.div S.ha_cont fun _ hp ↦ S.ha_ne hp
    have hnn : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ f p := fun p hp ↦
      div_nonneg (sq_nonneg _) (S.ha_pos hp).le
    have hpt_all : ∀ p ∈ Icc (0 : ℝ) 1, f p = 0 := fun p hp ↦ by
      by_contra hne
      have hpos : 0 < f p := lt_of_le_of_ne (hnn p hp) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hcont p hp) (f p / 2) (half_pos hpos)
      set l : ℝ := max 0 (p - δ / 2)
      set r : ℝ := min 1 (p + δ / 2)
      have hl0 : 0 ≤ l := le_max_left _ _
      have hr1 : r ≤ 1 := min_le_left _ _
      have hlr : l < r := lt_min_iff.mpr ⟨max_lt zero_lt_one (by linarith [hp.2]),
        max_lt (by linarith [hp.1]) (by linarith)⟩
      have hl1 : l ≤ 1 := hlr.le.trans hr1
      have hr0 : 0 ≤ r := hl0.trans hlr.le
      have hint_sub : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
          IntervalIntegrable f volume a b := fun a b ha hb ↦
        (hcont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
      have hI1 : 0 ≤ ∫ q in (0 : ℝ)..l, f q :=
        intervalIntegral.integral_nonneg hl0 fun q hq ↦ hnn q ⟨hq.1, hq.2.trans hl1⟩
      have hI3 : 0 ≤ ∫ q in r..1, f q :=
        intervalIntegral.integral_nonneg hr1 fun q hq ↦ hnn q ⟨hr0.trans hq.1, hq.2⟩
      have hI2 : (r - l) * (f p / 2) ≤ ∫ q in l..r, f q := by
        calc (r - l) * (f p / 2)
            = ∫ _ in l..r, f p / 2 := by simp [smul_eq_mul]; ring
          _ ≤ ∫ q in l..r, f q := by
              refine intervalIntegral.integral_mono_on hlr.le intervalIntegrable_const
                (hint_sub l r ⟨hl0, hl1⟩ ⟨hr0, hr1⟩) fun q hq ↦ ?_
              have hqIcc : q ∈ Icc (0 : ℝ) 1 := ⟨hl0.trans hq.1, hq.2.trans hr1⟩
              have hdist : dist q p < δ := by
                rw [Real.dist_eq, abs_lt]
                have hql : p - δ / 2 ≤ q := (le_max_right 0 (p - δ / 2)).trans hq.1
                have hqr : q ≤ p + δ / 2 := hq.2.trans (min_le_right 1 (p + δ / 2))
                constructor <;> linarith
              have hfb := hball hqIcc hdist
              rw [Real.dist_eq, abs_lt] at hfb
              linarith
      have hsplit : (∫ q in (0 : ℝ)..l, f q) + (∫ q in l..r, f q) + (∫ q in r..1, f q) =
          ∫ q in (0 : ℝ)..1, f q := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hint_sub 0 l ⟨le_rfl, zero_le_one⟩ ⟨hl0, hl1⟩)
            (hint_sub l r ⟨hl0, hl1⟩ ⟨hr0, hr1⟩),
          intervalIntegral.integral_add_adjacent_intervals
            (hint_sub 0 r ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1⟩)
            (hint_sub r 1 ⟨hr0, hr1⟩ ⟨zero_le_one, le_rfl⟩)]
      have hpos2 : 0 < (r - l) * (f p / 2) := mul_pos (sub_pos.mpr hlr) (half_pos hpos)
      linarith
    ext p
    have hval : ‖evalClamped (D t) p.1‖ ^ 2 / S.a p.1 = 0 := hpt_all p.1 p.2
    have hsq0 : ‖evalClamped (D t) p.1‖ ^ 2 = 0 :=
      (div_eq_zero_iff.mp hval).resolve_right (S.ha_ne p.2)
    have hnorm0 : ‖evalClamped (D t) p.1‖ = 0 := sq_eq_zero_iff.mp hsq0
    simpa [evalClamped_of_mem _ p.2] using norm_eq_zero.mp hnorm0
  have hG_zero : ∀ t, G t = 0 := fun t ↦ by
    ext p
    have hd := (hDG t).2.2.1 p.1 p.2
    have hzero : HasDerivWithinAt (evalClamped (D t)) 0 (Icc (0 : ℝ) 1) p.1 := by
      have hfun : evalClamped (D t) = fun _ ↦ 0 := by
        ext q; simp [evalClamped_def, hD_zero t]
      rw [hfun]; exact hasDerivWithinAt_const p.1 _ 0
    have heq : ((S.a p.1 ^ 3 : ℝ) : ℂ) * evalClamped (G t) p.1 = 0 :=
      (hd.derivWithin (uniqueDiffOn_Icc zero_lt_one p.1 p.2)).symm.trans
        (hzero.derivWithin (uniqueDiffOn_Icc zero_lt_one p.1 p.2))
    have ha3_ne : ((S.a p.1 ^ 3 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 (S.ha_ne p.2))
    have hGp0 : evalClamped (G t) p.1 = 0 := (mul_eq_zero.mp heq).resolve_left ha3_ne
    simpa [evalClamped_of_mem _ p.2] using hGp0
  have hV_cons : ∀ X, wfInv V₃₂ X = ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv V₀ X := fun X ↦ by
    have h1 : e X • wfInv V₃₂ X = wfInv V₀ X := sub_eq_zero.mp (hD_zero X)
    have h2 := congrArg (fun f : StripSlice ↦ ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • f) h1
    rw [smul_smul, mul_comm, hexp_cancel X, one_smul] at h2
    exact h2
  have hW_cons : ∀ X, wfInv W₃₂ X = ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv W₀ X := fun X ↦ by
    have h1 : e X • wfInv W₃₂ X = wfInv W₀ X := sub_eq_zero.mp (hG_zero X)
    have h2 := congrArg (fun f : StripSlice ↦ ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • f) h1
    rw [smul_smul, mul_comm, hexp_cancel X, one_smul] at h2
    exact h2
  have hVp_cons : ∀ X, wfInv (S.fluxVp hσ32 hσ32_ne n₁₃₂ m₂₃₂) X =
      ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv (S.fluxVp hσ0 zero_ne_one n₁₀ m₂₀) X := fun X ↦ by
    rw [S.fluxVp_eq_aCube_mul, S.fluxVp_eq_aCube_mul, wfInv_mapCLM, wfInv_mapCLM, wfInv_sub,
      wfInv_sub, hW_cons X, hn X, ← smul_sub, map_smul]
  have hVX_cons : ∀ X, wfInv (S.fluxLamVX hσ32 hσ32_ne n₁₃₂ m₂₃₂) X =
      ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) •
        wfInv (S.fluxLamVX hσ0 zero_ne_one n₁₀ m₂₀) X := fun X ↦ by
    have h32_d := (S.res_phys_pde hσ32 hσ32_ne n₁₃₂ m₂₃₂ X).1
    dsimp only at h32_d
    change HasDerivAt (fun τ ↦ e τ • wfInv V₃₂ τ)
      (e X • (wfInv (wfMulFreq 2 V₃₂) X - ((3 / 2 : ℝ) : ℂ) • wfInv V₃₂ X)) X at h32_d
    have h0_d := hasDerivAt_wfInv V₀ X
    have hfn : (fun τ ↦ e τ • wfInv V₃₂ τ) = wfInv V₀ := funext fun τ ↦ sub_eq_zero.mp (hD_zero τ)
    rw [hfn] at h32_d
    have hd_eq : e X • (wfInv (wfMulFreq 2 V₃₂) X - ((3 / 2 : ℝ) : ℂ) • wfInv V₃₂ X) =
        wfInv (wfMulFreq 2 V₀) X := h32_d.unique h0_d
    have hlam32 := congrArg (fun f ↦ wfInv f X) (S.fluxLamVX_embed_eq hσ32 hσ32_ne n₁₃₂ m₂₃₂)
    have hlam0 := congrArg (fun f ↦ wfInv f X) (S.fluxLamVX_embed_eq hσ0 zero_ne_one n₁₀ m₂₀)
    rw [wfInv_embed, wfInv_smul, wfInv_sub, wfInv_smul, wfInv_embed] at hlam32 hlam0
    simp only [Complex.ofReal_zero, zero_smul, sub_zero] at hlam0
    have hmul := congrArg (fun f : StripSlice ↦
        ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • ((S.lam : ℂ) • f)) hd_eq
    rw [smul_comm ((S.lam : ℂ)), smul_smul, mul_comm, hexp_cancel X, one_smul] at hmul
    rw [hlam32, hlam0]
    exact hmul
  exact ⟨hV_cons, hW_cons, hVp_cons, hVX_cons⟩

end StripBackground

end WaterWave

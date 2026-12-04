/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.ADMM.Dual

/-!
# Boyd–ADMM Lyapunov Function, Shift Invariance, Monotonicity, and Sharpness Witnesses

Primal zero-centering / shift invariance (`shiftPrimalFun`), the Boyd–ADMM Lyapunov functional
`admmLyapunov`, its exact one-step Fejér-type monotonicity inequality along any `IsADMMStep`, and
nontrivial positive and sharpness witnesses on real Hilbert spaces:

1. **Primal zero-centering / shift invariance (`shiftPrimalFun`)**:
   - Recentering `θ₁'(u) = θ₁(u + xStar) - (θ₁ xStar).toReal` and
     `θ₂'(w) = θ₂(w + zStar) - (θ₂ zStar).toReal` around a KKT triple `(xStar, zStar, lamStar)` maps
     `c` to `0` and `(xStar, zStar)` to `(0, 0)` with `θ₁' 0 = 0`, `θ₂' 0 = 0`, preserves
     `IsProper`, `InGamma0`, and `IsOperatorStronglyConvex`, preserves `IsKKT`, `IsADMMStep`, and
     `IsADMMTrajectory`, and shifts `dualObj` by `(θ₁ xStar).toReal + (θ₂ zStar).toReal` so the dual
     optimality gap at `lam` reduces to `-(dualObj θ₁' θ₂' A B 0 lam).toReal`.
2. **Boyd–ADMM Lyapunov function and monotonicity (`admmLyapunov`)**:
   - `admmLyapunov B ρ zStar lamStar z lam = (1 / (2 * ρ)) * ‖lam - lamStar‖ ^ 2 +
     (ρ / 2) * ‖B (z - zStar)‖ ^ 2`.
   - Unconditional single-step Fejér-type Lyapunov inequality (`IsADMMStep.admmLyapunov_add_sub_le`)
     from arbitrary `(z, lam)`:
     `admmLyapunov B ρ zStar lamStar zNext lamNext +
       (ρ / 2) * ‖(A xNext + B zNext - c) - B (zNext - z)‖ ^ 2 ≤
         admmLyapunov B ρ zStar lamStar z lam`,
     yielding unconditional monotonicity `IsADMMStep.admmLyapunov_le`.
   - Boyd Appendix A separated residual dissipation (`IsADMMStep.admmLyapunov_add_le_of_prev_z`,
     `IsADMMTrajectory.admmLyapunov_add_le_succ`): whenever `-B† lam ∈ ∂θ₂(z)` (which holds
     automatically at `k + 1` along any `IsADMMTrajectory`),
     `admmLyapunov B ρ zStar lamStar zNext lamNext + (ρ / 2) * ‖A xNext + B zNext - c‖ ^ 2 +
       (ρ / 2) * ‖B (zNext - z)‖ ^ 2 ≤ admmLyapunov B ρ zStar lamStar z lam`.
3. **Nontrivial positive and sharpness witnesses**:
   - `exists_strict_admmLyapunov_decrease_and_dual_smoothness`: on `[Nontrivial H]`, explicit ADMM
     instance with `IsKKT`, `IsADMMStep`, strict Lyapunov decrease `V(k + 1) < V(k)`, and global
     `HasLipschitzGrad` of `-(dualObj ·).toReal`.
   - `exists_dualObj_eq_bot_of_not_stronglyConvex`: on `[Nontrivial H]`, convex proper `Γ₀`
     instance (zero primal objectives without strong convexity) where `dualObj lam = ⊥` for every
     `lam ≠ 0` and `(0, 0, 0)` is a KKT point, witnessing sharpness of primal strong convexity for
     global finiteness and smoothness of `dualObj`.

## Main declarations

- **Primal zero-centering / shift invariance (`Optimization.ADMM`)**:
  `shiftPrimalFun` (`_def`, `_apply`, `_zero`), `isProper_shiftPrimalFun`,
  `mem_subdifferential_shiftPrimalFun_iff`, `inGamma0_shiftPrimalFun`,
  `isOperatorStronglyConvex_shiftPrimalFun`, `IsKKT.shift_to_zero`,
  `isADMMStep_shift_to_zero_iff`, `IsADMMStep.shift_to_zero`, `IsADMMTrajectory.shift_to_zero`,
  `dualObj_shift_to_zero`, `dualGap_eq_neg_toReal_shift_to_zero`.
- **Boyd–ADMM Lyapunov monotonicity & witnesses (`Optimization.ADMM`)**:
  `admmLyapunov` (`_def`, `_apply`), `admmLyapunov_nonneg`, `admmLyapunov_self`,
  `IsADMMStep.admmLyapunov_add_sub_le`, `IsADMMStep.admmLyapunov_le`,
  `IsADMMStep.admmLyapunov_add_le_of_prev_z`, `IsADMMTrajectory.admmLyapunov_add_le_succ`,
  `exists_strict_admmLyapunov_decrease_and_dual_smoothness`,
  `exists_dualObj_eq_bot_of_not_stronglyConvex`.
-/

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization.ADMM

/-! ### 1. Primal Zero-Centering / Shift Invariance -/

section ShiftInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Zero-centered primal objective `u ↦ θ (u + uStar) - ((θ uStar).toReal : EReal)`, translating
`uStar` to `0` and normalizing the value at `0` to `0` whenever `θ uStar` is finite. -/
@[expose] public def shiftPrimalFun (θ : E → EReal) (uStar : E) (u : E) : EReal :=
  θ (u + uStar) - (((θ uStar).toReal : ℝ) : EReal)

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `Optimization.ADMM.shiftPrimalFun`. -/
public theorem shiftPrimalFun_def (θ : E → EReal) (uStar : E) :
    shiftPrimalFun θ uStar = fun u ↦ θ (u + uStar) - (((θ uStar).toReal : ℝ) : EReal) := rfl

omit [InnerProductSpace ℝ E] in
/-- Pointwise evaluation of `Optimization.ADMM.shiftPrimalFun`. -/
@[simp, grind =]
public theorem shiftPrimalFun_apply (θ : E → EReal) (uStar u : E) :
    shiftPrimalFun θ uStar u = θ (u + uStar) - (((θ uStar).toReal : ℝ) : EReal) := rfl

omit [InnerProductSpace ℝ E] in
/-- At `0`, `shiftPrimalFun θ uStar 0 = 0` whenever `θ uStar` is finite. -/
public theorem shiftPrimalFun_zero {θ : E → EReal} {uStar : E}
    (hbot : θ uStar ≠ ⊥) (htop : θ uStar ≠ ⊤) :
    shiftPrimalFun θ uStar 0 = 0 := by
  rw [shiftPrimalFun_apply, zero_add]
  conv_lhs => enter [1]; rw [← EReal.coe_toReal htop hbot]
  rw [← EReal.coe_sub, sub_self, EReal.coe_zero]

private lemma ereal_sub_coe_ne_bot_iff (z : EReal) (r : ℝ) :
    z - (r : EReal) ≠ ⊥ ↔ z ≠ ⊥ := by
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  exact ⟨fun h hz ↦ h (by rw [hz, EReal.bot_add]),
    fun hz ↦ EReal.add_ne_bot_iff.mpr ⟨hz, EReal.coe_ne_bot _⟩⟩

private lemma ereal_sub_coe_ne_top_iff (z : EReal) (r : ℝ) :
    z - (r : EReal) ≠ ⊤ ↔ z ≠ ⊤ := by
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  exact ⟨fun h hz ↦ h (by rw [hz, EReal.top_add_coe]),
    fun hz ↦ EReal.add_ne_top hz (EReal.coe_ne_top _)⟩

private lemma lowerSemicontinuous_add_real_cont {X : Type*} [TopologicalSpace X] {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) {q : X → ℝ} (hq : Continuous q) :
    LowerSemicontinuous fun x ↦ φ x + (q x : EReal) :=
  hlsc.add' (continuous_coe_real_ereal.comp hq).lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

omit [InnerProductSpace ℝ E] in
/-- `shiftPrimalFun` preserves `TauCeti.IsProper`. -/
public theorem isProper_shiftPrimalFun {θ : E → EReal} (hθ : TauCeti.IsProper θ) (uStar : E) :
    TauCeti.IsProper (shiftPrimalFun θ uStar) := by
  obtain ⟨hnb, u₀, hu₀⟩ := TauCeti.isProper_iff.mp hθ
  refine TauCeti.isProper_iff.mpr ⟨fun u ↦ ?_, u₀ - uStar, ?_⟩
  · rw [shiftPrimalFun_apply, ereal_sub_coe_ne_bot_iff]; exact hnb _
  · rw [shiftPrimalFun_apply, sub_add_cancel, ereal_sub_coe_ne_top_iff]; exact hu₀

/-- Exact subdifferential invariance under `shiftPrimalFun`:
`g ∈ ∂(shiftPrimalFun θ uStar)(u) ↔ g ∈ ∂θ(u + uStar)`. -/
public theorem mem_subdifferential_shiftPrimalFun_iff {θ : E → EReal} {uStar u g : E} :
    g ∈ TauCeti.subdifferential (innerₗ E) (shiftPrimalFun θ uStar) u ↔
      g ∈ TauCeti.subdifferential (innerₗ E) θ (u + uStar) := by
  set c := (θ uStar).toReal
  simp only [TauCeti.mem_subdifferential_iff, shiftPrimalFun_apply, ereal_sub_coe_ne_bot_iff,
    ereal_sub_coe_ne_top_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hall v ↦ ?_, fun hall v ↦ ?_⟩
  · have hv := hall (v - uStar)
    rw [sub_add_cancel, show v - uStar - u = v - (u + uStar) by abel,
      EReal.sub_coe_add_eq_add_sub] at hv
    have hadd := add_le_add hv (le_refl ((c : ℝ) : EReal))
    rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at hadd
  · have hv := hall (v + uStar)
    rw [show v + uStar - (u + uStar) = v - u by abel] at hv
    rw [EReal.sub_coe_add_eq_add_sub]
    exact EReal.sub_le_sub hv le_rfl

/-- `shiftPrimalFun` preserves `TauCeti.InGamma0`. -/
public theorem inGamma0_shiftPrimalFun {θ : E → EReal} (hθ : TauCeti.InGamma0 θ) (uStar : E) :
    TauCeti.InGamma0 (shiftPrimalFun θ uStar) := by
  set c := (θ uStar).toReal
  refine TauCeti.inGamma0_iff.mpr ⟨isProper_shiftPrimalFun hθ.isProper uStar, ?_, ?_⟩
  · rintro ⟨u₁, r₁⟩ hu₁ ⟨u₂, r₂⟩ hu₂ s t hs ht hst
    simp only [mem_ofPred_eq, shiftPrimalFun_apply] at hu₁ hu₂ ⊢
    have h₁ : θ (u₁ + uStar) ≤ ((r₁ + c : ℝ) : EReal) := by
      have h := add_le_add hu₁ (le_refl (c : EReal))
      rwa [EReal.sub_add_cancel, ← EReal.coe_add] at h
    have h₂ : θ (u₂ + uStar) ≤ ((r₂ + c : ℝ) : EReal) := by
      have h := add_le_add hu₂ (le_refl (c : EReal))
      rwa [EReal.sub_add_cancel, ← EReal.coe_add] at h
    have hcomb := hθ.convex_epigraph (x := (u₁ + uStar, r₁ + c)) h₁
      (y := (u₂ + uStar, r₂ + c)) h₂ hs ht hst
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hcomb ⊢
    have hu_eq : s • u₁ + t • u₂ + uStar = s • (u₁ + uStar) + t • (u₂ + uStar) := by
      calc s • u₁ + t • u₂ + uStar
          = s • u₁ + t • u₂ + (1 : ℝ) • uStar := by rw [one_smul]
        _ = s • u₁ + t • u₂ + (s + t) • uStar := by rw [hst]
        _ = s • (u₁ + uStar) + t • (u₂ + uStar) := by module
    have hr_eq : s * (r₁ + c) + t * (r₂ + c) - c = s * r₁ + t * r₂ := by
      linear_combination c * hst
    rw [hu_eq]
    have hsub := EReal.sub_le_sub hcomb (le_refl (c : EReal))
    rwa [← EReal.coe_sub, hr_eq] at hsub
  · have hlsc₁ : LowerSemicontinuous (fun u : E ↦ θ (u + uStar)) :=
      hθ.lowerSemicontinuous.comp (continuous_id.add continuous_const)
    simpa only [shiftPrimalFun_def, sub_eq_add_neg, ← EReal.coe_neg] using
      lowerSemicontinuous_add_real_cont hlsc₁ (continuous_const : Continuous fun _ : E ↦ -c)

/-- `shiftPrimalFun` preserves `Optimization.IsOperatorStronglyConvex T μ` for any continuous
linear operator `T` and modulus `μ : ℝ`. -/
public theorem isOperatorStronglyConvex_shiftPrimalFun {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T : E →L[ℝ] F} {μ : ℝ} {θ : E → EReal}
    (hθ : Optimization.IsOperatorStronglyConvex T μ θ) (uStar : E) :
    Optimization.IsOperatorStronglyConvex T μ (shiftPrimalFun θ uStar) := by
  rw [Optimization.isOperatorStronglyConvex_iff] at hθ ⊢
  set ψ : E → EReal := fun x ↦ θ x - ((μ / 2 * ‖T x‖ ^ 2 : ℝ) : EReal)
  have hshift : TauCeti.InGamma0 (shiftPrimalFun ψ uStar) := inGamma0_shiftPrimalFun hθ uStar
  let aff : E → ℝ := fun u ↦
    μ * ⟪T u, T uStar⟫ + (μ / 2 * ‖T uStar‖ ^ 2 + (ψ uStar).toReal - (θ uStar).toReal)
  have haff_cont : Continuous aff := by
    dsimp only [aff]
    fun_prop
  have haff_conv : ConvexOn ℝ univ aff := by
    have hlin : ConvexOn ℝ univ (fun u : E ↦ μ * ⟪T u, T uStar⟫) := by
      let L : E →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦ μ * ⟪T u, T uStar⟫
          map_add' := fun u₁ u₂ ↦ by rw [map_add, inner_add_left]; ring
          map_smul' := fun r u ↦ by rw [map_smul, real_inner_smul_left, RingHom.id_apply]; ring }
      exact L.convexOn convex_univ
    exact hlin.add_const _
  have heq : (fun u : E ↦ shiftPrimalFun θ uStar u - ((μ / 2 * ‖T u‖ ^ 2 : ℝ) : EReal)) =
      fun u ↦ shiftPrimalFun ψ uStar u + ((aff u : ℝ) : EReal) := by
    ext u
    dsimp only [shiftPrimalFun, ψ, aff]
    have hnorm : μ / 2 * ‖T (u + uStar)‖ ^ 2 =
        μ / 2 * ‖T u‖ ^ 2 + μ * ⟪T u, T uStar⟫ + μ / 2 * ‖T uStar‖ ^ 2 := by
      rw [map_add, norm_add_sq_real]
      ring
    rw [hnorm]
    have htop_sub : ∀ r : ℝ, (⊤ : EReal) - (r : EReal) = ⊤ := fun r ↦ by
      rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]
    induction hθu : θ (u + uStar) with
    | bot => simp
    | top =>
      rw [htop_sub, htop_sub, htop_sub, htop_sub, EReal.top_add_coe]
    | coe r =>
      simp only [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
  rw [heq]
  refine TauCeti.inGamma0_iff.mpr ⟨?_, ?_,
    lowerSemicontinuous_add_real_cont hshift.lowerSemicontinuous haff_cont⟩
  · obtain ⟨hnb, u₀, hu₀⟩ := TauCeti.isProper_iff.mp hshift.isProper
    exact TauCeti.isProper_iff.mpr ⟨fun u ↦ EReal.add_ne_bot_iff.mpr ⟨hnb u, EReal.coe_ne_bot _⟩,
      u₀, EReal.add_ne_top hu₀ (EReal.coe_ne_top _)⟩
  · rintro ⟨u₁, r₁⟩ hu₁ ⟨u₂, r₂⟩ hu₂ s t hs ht hst
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hu₁ hu₂ ⊢
    have h₁ : shiftPrimalFun ψ uStar u₁ ≤ ((r₁ - aff u₁ : ℝ) : EReal) := by
      have h := EReal.sub_le_sub hu₁ (le_refl ((aff u₁ : ℝ) : EReal))
      rwa [EReal.add_sub_cancel_right, ← EReal.coe_sub] at h
    have h₂ : shiftPrimalFun ψ uStar u₂ ≤ ((r₂ - aff u₂ : ℝ) : EReal) := by
      have h := EReal.sub_le_sub hu₂ (le_refl ((aff u₂ : ℝ) : EReal))
      rwa [EReal.add_sub_cancel_right, ← EReal.coe_sub] at h
    have hcomb := hshift.convex_epigraph (x := (u₁, r₁ - aff u₁)) h₁
      (y := (u₂, r₂ - aff u₂)) h₂ hs ht hst
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hcomb
    have haff_le := haff_conv.2 (mem_univ u₁) (mem_univ u₂) hs ht hst
    simp only [smul_eq_mul] at haff_le
    have hadd := add_le_add hcomb (le_refl ((aff (s • u₁ + t • u₂) : ℝ) : EReal))
    rw [← EReal.coe_add] at hadd
    refine hadd.trans (EReal.coe_le_coe_iff.mpr ?_)
    linarith

end ShiftInvariance

section ADMMShiftInvariance

variable {X Z Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A KKT triple `(xStar, zStar, lamStar)` translates under `shiftPrimalFun` to a KKT triple
`(0, 0, lamStar)` with `c = 0`. -/
public theorem IsKKT.shift_to_zero {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {xStar : X} {zStar : Z} {lamStar : Y}
    (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar) :
    IsKKT (shiftPrimalFun θ₁ xStar) (shiftPrimalFun θ₂ zStar) A B 0 0 0 lamStar := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [mem_subdifferential_shiftPrimalFun_iff, zero_add]; exact hkkt.2.1
  · rw [mem_subdifferential_shiftPrimalFun_iff, zero_add]; exact hkkt.2.2

omit [CompleteSpace X] [CompleteSpace Z] [CompleteSpace Y] in
/-- Exact equivalence of `IsADMMStep` before and after primal zero-centering around any feasible
pair `(xStar, zStar)` (`A xStar + B zStar = c`). -/
public theorem isADMMStep_shift_to_zero_iff {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} (ρ : ℝ)
    {xStar : X} {zStar : Z} (hfeas : A xStar + B zStar = c)
    (z : Z) (lam : Y) (xNext : X) (zNext : Z) (lamNext : Y) :
    IsADMMStep (shiftPrimalFun θ₁ xStar) (shiftPrimalFun θ₂ zStar) A B 0 ρ
        (z - zStar) lam (xNext - xStar) (zNext - zStar) lamNext ↔
      IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext := by
  set c₁ := (θ₁ xStar).toReal
  set c₂ := (θ₂ zStar).toReal
  have hres : ∀ (u : X) (w : Z), A u + B w - 0 = A (u + xStar) + B (w + zStar) - c := fun u w ↦ by
    rw [sub_zero, map_add, map_add, ← hfeas]; abel
  have hbx : ∀ u : X, xSubproblemObj (shiftPrimalFun θ₁ xStar) A B 0 ρ (z - zStar) lam u =
      xSubproblemObj θ₁ A B c ρ z lam (u + xStar) - ((c₁ : ℝ) : EReal) := fun u ↦ by
    rw [xSubproblemObj_apply, xSubproblemObj_apply, shiftPrimalFun_apply,
      hres u (z - zStar), sub_add_cancel, EReal.sub_coe_add_eq_add_sub]
  have hbz : ∀ w : Z,
      zSubproblemObj (shiftPrimalFun θ₂ zStar) A B 0 ρ (xNext - xStar) lam w =
        zSubproblemObj θ₂ A B c ρ xNext lam (w + zStar) - ((c₂ : ℝ) : EReal) := fun w ↦ by
    rw [zSubproblemObj_apply, zSubproblemObj_apply, shiftPrimalFun_apply,
      hres (xNext - xStar) w, sub_add_cancel, EReal.sub_coe_add_eq_add_sub]
  simp only [isADMMStep_iff, shiftPrimalFun_apply, ereal_sub_coe_ne_bot_iff,
    ereal_sub_coe_ne_top_iff, isMinOn_univ_iff, hres (xNext - xStar) (zNext - zStar),
    sub_add_cancel]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_
    (and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ Iff.rfl)
  · refine ⟨fun hm x ↦ ?_, fun hm u ↦ ?_⟩
    · have hu := hm (x - xStar)
      rw [hbx (xNext - xStar), hbx (x - xStar), sub_add_cancel, sub_add_cancel] at hu
      have hadd := add_le_add hu (le_refl ((c₁ : ℝ) : EReal))
      rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at hadd
    · rw [hbx (xNext - xStar), hbx u, sub_add_cancel]
      exact EReal.sub_le_sub (hm (u + xStar)) le_rfl
  · refine ⟨fun hm z' ↦ ?_, fun hm w ↦ ?_⟩
    · have hw := hm (z' - zStar)
      rw [hbz (zNext - zStar), hbz (z' - zStar), sub_add_cancel, sub_add_cancel] at hw
      have hadd := add_le_add hw (le_refl ((c₂ : ℝ) : EReal))
      rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at hadd
    · rw [hbz (zNext - zStar), hbz w, sub_add_cancel]
      exact EReal.sub_le_sub (hm (w + zStar)) le_rfl

omit [CompleteSpace X] [CompleteSpace Z] [CompleteSpace Y] in
/-- Forward zero-centering of a single `IsADMMStep`. -/
public theorem IsADMMStep.shift_to_zero {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ}
    {xStar : X} {zStar : Z} (hfeas : A xStar + B zStar = c)
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y}
    (hstep : IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext) :
    IsADMMStep (shiftPrimalFun θ₁ xStar) (shiftPrimalFun θ₂ zStar) A B 0 ρ
      (z - zStar) lam (xNext - xStar) (zNext - zStar) lamNext :=
  (isADMMStep_shift_to_zero_iff ρ hfeas z lam xNext zNext lamNext).mpr hstep

omit [CompleteSpace X] [CompleteSpace Z] [CompleteSpace Y] in
/-- Zero-centering of an entire `IsADMMTrajectory`. -/
public theorem IsADMMTrajectory.shift_to_zero {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ}
    {xStar : X} {zStar : Z} (hfeas : A xStar + B zStar = c)
    {z₀ : Z} {lam₀ : Y} {xSeq : ℕ → X} {zSeq : ℕ → Z} {lamSeq : ℕ → Y}
    (htraj : IsADMMTrajectory θ₁ θ₂ A B c ρ z₀ lam₀ xSeq zSeq lamSeq) :
    IsADMMTrajectory (shiftPrimalFun θ₁ xStar) (shiftPrimalFun θ₂ zStar) A B 0 ρ
      (z₀ - zStar) lam₀ (fun k ↦ xSeq k - xStar) (fun k ↦ zSeq k - zStar) lamSeq :=
  ⟨by dsimp only; rw [htraj.1], htraj.2.1, fun k ↦ (htraj.2.2 k).shift_to_zero hfeas⟩

omit [CompleteSpace X] [CompleteSpace Z] [CompleteSpace Y] in
/-- Exact dual-objective shift identity under primal zero-centering around a feasible pair
`(xStar, zStar)` (`A xStar + B zStar = c`):
`dualObj (shiftPrimalFun θ₁ xStar) (shiftPrimalFun θ₂ zStar) A B 0 lam =
  dualObj θ₁ θ₂ A B c lam - (((θ₁ xStar).toReal + (θ₂ zStar).toReal : ℝ) : EReal)`. -/
public theorem dualObj_shift_to_zero (θ₁ : X → EReal) (θ₂ : Z → EReal)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) {c : Y} {xStar : X} {zStar : Z}
    (hfeas : A xStar + B zStar = c) (lam : Y) :
    dualObj (shiftPrimalFun θ₁ xStar) (shiftPrimalFun θ₂ zStar) A B 0 lam =
      dualObj θ₁ θ₂ A B c lam - (((θ₁ xStar).toReal + (θ₂ zStar).toReal : ℝ) : EReal) := by
  set S : ℝ := (θ₁ xStar).toReal + (θ₂ zStar).toReal
  have hlag : ∀ (u : X) (w : Z),
      lagrangian (shiftPrimalFun θ₁ xStar) (shiftPrimalFun θ₂ zStar) A B 0 u w lam =
        lagrangian θ₁ θ₂ A B c (u + xStar) (w + zStar) lam - ((S : ℝ) : EReal) := fun u w ↦ by
    rw [lagrangian_apply, lagrangian_apply, shiftPrimalFun_apply, shiftPrimalFun_apply]
    have hres : A u + B w - 0 = A (u + xStar) + B (w + zStar) - c := by
      rw [sub_zero, map_add, map_add, ← hfeas]; abel
    rw [hres]
    dsimp only [S]
    rw [sub_eq_add_neg (θ₁ (u + xStar)), sub_eq_add_neg (θ₂ (w + zStar)),
      sub_eq_add_neg _ ((((θ₁ xStar).toReal + (θ₂ zStar).toReal : ℝ) : EReal)),
      ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_neg, _root_.neg_add, EReal.coe_add]
    ac_rfl
  have hbij : (⨅ u : X, ⨅ w : Z, lagrangian θ₁ θ₂ A B c (u + xStar) (w + zStar) lam) =
      dualObj θ₁ θ₂ A B c lam := by
    rw [dualObj_apply]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun x ↦ le_iInf fun z ↦ ?_
      have h1 := iInf_le
        (fun u : X ↦ ⨅ w : Z, lagrangian θ₁ θ₂ A B c (u + xStar) (w + zStar) lam) (x - xStar)
      have h2 := iInf_le
        (fun w : Z ↦ lagrangian θ₁ θ₂ A B c ((x - xStar) + xStar) (w + zStar) lam) (z - zStar)
      simp only [sub_add_cancel] at h1 h2
      exact h1.trans h2
    · refine le_iInf fun u ↦ le_iInf fun w ↦ ?_
      have h1 := iInf_le (fun x : X ↦ ⨅ z : Z, lagrangian θ₁ θ₂ A B c x z lam) (u + xStar)
      have h2 := iInf_le (fun z : Z ↦ lagrangian θ₁ θ₂ A B c (u + xStar) z lam) (w + zStar)
      exact h1.trans h2
  calc dualObj (shiftPrimalFun θ₁ xStar) (shiftPrimalFun θ₂ zStar) A B 0 lam
      = ⨅ u : X, ⨅ w : Z,
          (lagrangian θ₁ θ₂ A B c (u + xStar) (w + zStar) lam - ((S : ℝ) : EReal)) := by
        simp_rw [dualObj_apply, hlag]
    _ = ⨅ u : X,
          ((⨅ w : Z, lagrangian θ₁ θ₂ A B c (u + xStar) (w + zStar) lam) -
            ((S : ℝ) : EReal)) := by
        congr 1; ext u; exact EReal.iInf_sub_coe _ S
    _ = (⨅ u : X, ⨅ w : Z, lagrangian θ₁ θ₂ A B c (u + xStar) (w + zStar) lam) -
          ((S : ℝ) : EReal) := EReal.iInf_sub_coe _ S
    _ = dualObj θ₁ θ₂ A B c lam - ((S : ℝ) : EReal) := by rw [hbij]

/-- At any multiplier `lam` where `dualObj θ₁ θ₂ A B c lam` is finite, the dual optimality gap
`(dualObj θ₁ θ₂ A B c lamStar).toReal - (dualObj θ₁ θ₂ A B c lam).toReal` relative to a KKT triple
`(xStar, zStar, lamStar)` equals `-(dualObj θ₁' θ₂' A B 0 lam).toReal`. -/
public theorem dualGap_eq_neg_toReal_shift_to_zero {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {xStar : X} {zStar : Z} {lamStar : Y}
    (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar) {lam : Y}
    (hnb : dualObj θ₁ θ₂ A B c lam ≠ ⊥) (hnt : dualObj θ₁ θ₂ A B c lam ≠ ⊤) :
    (dualObj θ₁ θ₂ A B c lamStar).toReal - (dualObj θ₁ θ₂ A B c lam).toReal =
      -(dualObj (shiftPrimalFun θ₁ xStar) (shiftPrimalFun θ₂ zStar) A B 0 lam).toReal := by
  have hstar : (dualObj θ₁ θ₂ A B c lamStar).toReal =
      (θ₁ xStar).toReal + (θ₂ zStar).toReal := by
    have hx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hkkt.2.1
    have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hkkt.2.1
    have hz_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Z) hkkt.2.2
    have hz_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Z) hkkt.2.2
    rw [hkkt.dualObj_eq]
    conv_lhs => rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot]
    rw [← EReal.coe_add, EReal.toReal_coe]
  rw [dualObj_shift_to_zero θ₁ θ₂ A B hkkt.1 lam]
  conv_rhs => enter [1, 1, 1]; rw [← EReal.coe_toReal hnt hnb]
  rw [← EReal.coe_sub, EReal.toReal_coe, hstar]
  ring

end ADMMShiftInvariance

/-! ### 2. Boyd–ADMM Lyapunov Function and One-Step Monotonicity -/

section LyapunovMonotonicity

variable {X Z Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Boyd–ADMM quadratic Lyapunov functional
`admmLyapunov B ρ zStar lamStar z lam = (1 / (2 * ρ)) * ‖lam - lamStar‖ ^ 2 +
  (ρ / 2) * ‖B (z - zStar)‖ ^ 2`. -/
@[expose] public def admmLyapunov (B : Z →L[ℝ] Y) (ρ : ℝ) (zStar : Z) (lamStar : Y)
    (z : Z) (lam : Y) : ℝ :=
  1 / (2 * ρ) * ‖lam - lamStar‖ ^ 2 + ρ / 2 * ‖B (z - zStar)‖ ^ 2

omit [CompleteSpace Z] [CompleteSpace Y] in
/-- Definitional unfolding of `Optimization.ADMM.admmLyapunov`. -/
public theorem admmLyapunov_def (B : Z →L[ℝ] Y) (ρ : ℝ) (zStar : Z) (lamStar : Y) :
    admmLyapunov B ρ zStar lamStar =
      fun z lam ↦ 1 / (2 * ρ) * ‖lam - lamStar‖ ^ 2 + ρ / 2 * ‖B (z - zStar)‖ ^ 2 := rfl

omit [CompleteSpace Z] [CompleteSpace Y] in
/-- Pointwise evaluation of `Optimization.ADMM.admmLyapunov`. -/
@[simp, grind =]
public theorem admmLyapunov_apply (B : Z →L[ℝ] Y) (ρ : ℝ) (zStar : Z) (lamStar : Y)
    (z : Z) (lam : Y) :
    admmLyapunov B ρ zStar lamStar z lam =
      1 / (2 * ρ) * ‖lam - lamStar‖ ^ 2 + ρ / 2 * ‖B (z - zStar)‖ ^ 2 := rfl

omit [CompleteSpace Z] [CompleteSpace Y] in
/-- Nonnegativity of `admmLyapunov` for `0 ≤ ρ`. -/
public theorem admmLyapunov_nonneg (B : Z →L[ℝ] Y) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (zStar : Z) (lamStar : Y) (z : Z) (lam : Y) :
    0 ≤ admmLyapunov B ρ zStar lamStar z lam := by
  rw [admmLyapunov_apply]; positivity

omit [CompleteSpace Z] [CompleteSpace Y] in
/-- At `(zStar, lamStar)`, `admmLyapunov` vanishes. -/
public theorem admmLyapunov_self (B : Z →L[ℝ] Y) (ρ : ℝ) (zStar : Z) (lamStar : Y) :
    admmLyapunov B ρ zStar lamStar zStar lamStar = 0 := by
  simp [admmLyapunov_apply]

/-- **Unconditional Boyd–ADMM single-step Lyapunov descent inequality** (`0 < ρ`): for any proper
convex `θ₁`, `θ₂`, any KKT triple `(xStar, zStar, lamStar)`, and any ADMM step
`(z, lam) ↦ (xNext, zNext, lamNext)` (from arbitrary `(z, lam)`),
`admmLyapunov B ρ zStar lamStar zNext lamNext +
  (ρ / 2) * ‖(A xNext + B zNext - c) - B (zNext - z)‖ ^ 2 ≤
    admmLyapunov B ρ zStar lamStar z lam`. -/
public theorem IsADMMStep.admmLyapunov_add_sub_le {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : X} {zStar : Z} {lamStar : Y} (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar)
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y}
    (hstep : IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext) :
    admmLyapunov B ρ zStar lamStar zNext lamNext +
        ρ / 2 * ‖(A xNext + B zNext - c) - B (zNext - z)‖ ^ 2 ≤
      admmLyapunov B ρ zStar lamStar z lam := by
  have hx_sub := hstep.neg_adjoint_mem_subdifferential_x hθ₁ hconv₁
  have hz_sub := hstep.neg_adjoint_mem_subdifferential_z hθ₂ hconv₂
  have hm₁ := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ X) hkkt.2.1 hx_sub
  have hm₂ := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ Z) hkkt.2.2 hz_sub
  set stepZ := B (zNext - z)
  have hlin₁ : -(A.adjoint lamNext) + dualResidual A B ρ z zNext =
      -(A.adjoint (lamNext - ρ • stepZ)) := by
    dsimp only [stepZ]
    rw [dualResidual_apply, ← map_smul, A.adjoint.map_sub, neg_sub]; abel
  rw [hlin₁, innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right, inner_neg_right,
    A.adjoint_inner_right, A.adjoint_inner_right] at hm₁
  rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right, inner_neg_right,
    B.adjoint_inner_right, B.adjoint_inner_right] at hm₂
  set r := A xNext + B zNext - c
  set dz := B (zNext - zStar)
  set dzPrev := B (z - zStar)
  set dlam := lam - lamStar
  set dlamNext := lamNext - lamStar
  have hr_eq : A (xNext - xStar) + dz = r := by
    dsimp only [r, dz]; simp only [map_sub, ← hkkt.1]; abel
  have hdz_prev : dzPrev = dz - stepZ := by
    dsimp only [dzPrev, dz, stepZ]; simp only [← map_sub]; congr 1; abel
  have hdlam_prev : dlam = dlamNext - ρ • r := by
    dsimp only [dlam, dlamNext, r]; rw [hstep.2.2.2.2.2.2]; abel
  have hmono : 0 ≤ -⟪dlamNext, r⟫ + ρ * ⟪r, stepZ⟫ - ρ * ⟪dz, stepZ⟫ := by
    have h1 : 0 ≤ ⟪A (xNext - xStar), lamStar - (lamNext - ρ • stepZ)⟫ := by
      rw [inner_sub_right]; linarith
    have h2 : 0 ≤ ⟪dz, lamStar - lamNext⟫ := by
      rw [inner_sub_right]; dsimp only [dz] at hm₂ ⊢; linarith
    have hsum := add_nonneg h1 h2
    have hAx : A (xNext - xStar) = r - dz := eq_sub_of_add_eq hr_eq
    have hl₁ : lamStar - (lamNext - ρ • stepZ) = -dlamNext + ρ • stepZ := by
      dsimp only [dlamNext]; abel
    have hl₂ : lamStar - lamNext = -dlamNext := by dsimp only [dlamNext]; abel
    rw [hAx, hl₁, hl₂, inner_add_right, real_inner_smul_right, inner_neg_right, inner_neg_right,
      inner_sub_left (x := r), inner_sub_left (x := r), real_inner_comm dlamNext r] at hsum
    linarith
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hnorm_lam : 1 / (2 * ρ) * ‖dlam‖ ^ 2 =
      1 / (2 * ρ) * ‖dlamNext‖ ^ 2 - ⟪dlamNext, r⟫ + ρ / 2 * ‖r‖ ^ 2 := by
    rw [hdlam_prev, norm_sub_sq_real dlamNext (ρ • r), real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
    field_simp
  have hnorm_z : ρ / 2 * ‖dzPrev‖ ^ 2 =
      ρ / 2 * ‖dz‖ ^ 2 - ρ * ⟪dz, stepZ⟫ + ρ / 2 * ‖stepZ‖ ^ 2 := by
    rw [hdz_prev, norm_sub_sq_real dz stepZ]
    ring
  have hrs_exp : ρ / 2 * ‖r - stepZ‖ ^ 2 =
      ρ / 2 * ‖r‖ ^ 2 - ρ * ⟪r, stepZ⟫ + ρ / 2 * ‖stepZ‖ ^ 2 := by
    rw [norm_sub_sq_real r stepZ]
    ring
  rw [admmLyapunov_apply, admmLyapunov_apply]
  change 1 / (2 * ρ) * ‖dlamNext‖ ^ 2 + ρ / 2 * ‖dz‖ ^ 2 + ρ / 2 * ‖r - stepZ‖ ^ 2 ≤
    1 / (2 * ρ) * ‖dlam‖ ^ 2 + ρ / 2 * ‖dzPrev‖ ^ 2
  linarith

/-- Unconditional monotonicity of `admmLyapunov` along any ADMM step (`0 < ρ`). -/
public theorem IsADMMStep.admmLyapunov_le {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : X} {zStar : Z} {lamStar : Y} (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar)
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y}
    (hstep : IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext) :
    admmLyapunov B ρ zStar lamStar zNext lamNext ≤ admmLyapunov B ρ zStar lamStar z lam := by
  have hd := hstep.admmLyapunov_add_sub_le hθ₁ hθ₂ hconv₁ hconv₂ hρ hkkt
  have hnn : 0 ≤ ρ / 2 * ‖(A xNext + B zNext - c) - B (zNext - z)‖ ^ 2 := by positivity
  linarith

/-- **Boyd Appendix A separated Lyapunov descent inequality** (`0 < ρ`): whenever `-B† lam ∈ ∂θ₂(z)`
at the current iterate (which holds automatically after one ADMM step),
`admmLyapunov B ρ zStar lamStar zNext lamNext + (ρ / 2) * ‖A xNext + B zNext - c‖ ^ 2 +
  (ρ / 2) * ‖B (zNext - z)‖ ^ 2 ≤ admmLyapunov B ρ zStar lamStar z lam`. -/
public theorem IsADMMStep.admmLyapunov_add_le_of_prev_z {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : X} {zStar : Z} {lamStar : Y} (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar)
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y}
    (hz_prev : -(B.adjoint lam) ∈ TauCeti.subdifferential (innerₗ Z) θ₂ z)
    (hstep : IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext) :
    admmLyapunov B ρ zStar lamStar zNext lamNext +
        ρ / 2 * ‖A xNext + B zNext - c‖ ^ 2 + ρ / 2 * ‖B (zNext - z)‖ ^ 2 ≤
      admmLyapunov B ρ zStar lamStar z lam := by
  have hbase := hstep.admmLyapunov_add_sub_le hθ₁ hθ₂ hconv₁ hconv₂ hρ hkkt
  have hz_sub := hstep.neg_adjoint_mem_subdifferential_z hθ₂ hconv₂
  have hm := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ Z) hz_prev hz_sub
  rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right, inner_neg_right,
    B.adjoint_inner_right, B.adjoint_inner_right] at hm
  set r := A xNext + B zNext - c
  set stepZ := B (zNext - z)
  have hcross : ρ * ⟪r, stepZ⟫ ≤ 0 := by
    have hdiff : lam - lamNext = -(ρ • r) := by
      dsimp only [r]; rw [hstep.2.2.2.2.2.2]; abel
    have h1 : 0 ≤ ⟪stepZ, lam - lamNext⟫ := by
      dsimp only [stepZ] at hm ⊢; rw [inner_sub_right]; linarith
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_comm r stepZ] at h1
    linarith
  have hexp : ρ / 2 * ‖r - stepZ‖ ^ 2 =
      ρ / 2 * ‖r‖ ^ 2 - ρ * ⟪r, stepZ⟫ + ρ / 2 * ‖stepZ‖ ^ 2 := by
    rw [norm_sub_sq_real r stepZ]; ring
  linarith

/-- Along any `IsADMMTrajectory`, for every `k : ℕ`, step `k + 1` satisfies the separated Boyd
Lyapunov descent inequality
`admmLyapunov B ρ zStar lamStar (zSeq (k + 2)) (lamSeq (k + 2)) +
  (ρ / 2) * ‖A (xSeq (k + 2)) + B (zSeq (k + 2)) - c‖ ^ 2 +
  (ρ / 2) * ‖B (zSeq (k + 2) - zSeq (k + 1))‖ ^ 2 ≤
    admmLyapunov B ρ zStar lamStar (zSeq (k + 1)) (lamSeq (k + 1))`. -/
public theorem IsADMMTrajectory.admmLyapunov_add_le_succ {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : X} {zStar : Z} {lamStar : Y} (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar)
    {z₀ : Z} {lam₀ : Y} {xSeq : ℕ → X} {zSeq : ℕ → Z} {lamSeq : ℕ → Y}
    (htraj : IsADMMTrajectory θ₁ θ₂ A B c ρ z₀ lam₀ xSeq zSeq lamSeq) (k : ℕ) :
    admmLyapunov B ρ zStar lamStar (zSeq (k + 2)) (lamSeq (k + 2)) +
        ρ / 2 * ‖A (xSeq (k + 2)) + B (zSeq (k + 2)) - c‖ ^ 2 +
        ρ / 2 * ‖B (zSeq (k + 2) - zSeq (k + 1))‖ ^ 2 ≤
      admmLyapunov B ρ zStar lamStar (zSeq (k + 1)) (lamSeq (k + 1)) :=
  (htraj.2.2 (k + 1)).admmLyapunov_add_le_of_prev_z hθ₁ hθ₂ hconv₁ hconv₂ hρ hkkt
    ((htraj.2.2 k).neg_adjoint_mem_subdifferential_z hθ₂ hconv₂)

end LyapunovMonotonicity

/-! ### 3. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Positive witness on any nontrivial real Hilbert space `H`**: for the strongly convex quadratic
consensus problem `θ₁(x) = (1 / 2) * ‖x‖ ^ 2`, `θ₂(z) = (1 / 2) * ‖z‖ ^ 2`, `A = I`, `B = -I`,
`c = 0`, `ρ = 1`:
1. `(0, 0, 0)` is a KKT point (`IsKKT`);
2. `lam ↦ -(dualObj θ₁ θ₂ A B 0 lam).toReal` is globally `2`-smooth (`HasLipschitzGrad 2`);
3. there exists an explicit non-stationary ADMM step `(z₀, 0) ↦ (x₁, z₁, lam₁)` with strict
   Lyapunov decrease `admmLyapunov B 1 0 0 z₁ lam₁ < admmLyapunov B 1 0 0 z₀ 0`. -/
public theorem exists_strict_admmLyapunov_decrease_and_dual_smoothness [Nontrivial H] :
    ∃ (θ₁ θ₂ : H → EReal) (A B : H →L[ℝ] H) (z₀ x₁ z₁ lam₁ : H) (g : H → H),
      IsKKT θ₁ θ₂ A B 0 0 0 0 ∧
      TauCeti.HasLipschitzGrad 2 (fun lam : H ↦ -(dualObj θ₁ θ₂ A B 0 lam).toReal) g ∧
      IsADMMStep θ₁ θ₂ A B 0 1 z₀ 0 x₁ z₁ lam₁ ∧
      admmLyapunov B 1 0 0 z₁ lam₁ < admmLyapunov B 1 0 0 z₀ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let θ : H → EReal := fun x ↦ ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)
  let A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let B : H →L[ℝ] H := -ContinuousLinearMap.id ℝ H
  have h0_gamma : TauCeti.InGamma0 (fun _ : H ↦ (0 : EReal)) := by
    refine TauCeti.inGamma0_iff.mpr
      ⟨TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_,
        lowerSemicontinuous_const⟩
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ s t hs ht _
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
    positivity
  have hsc : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) 1 θ := by
    rw [Optimization.isOperatorStronglyConvex_iff]
    have h0 : (fun x : H ↦ θ x - ((1 / 2 * ‖ContinuousLinearMap.id ℝ H x‖ ^ 2 : ℝ) : EReal)) =
        fun _ ↦ (0 : EReal) := by
      ext x
      dsimp only [θ, ContinuousLinearMap.id_apply]
      rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
    rwa [h0]
  have hsub0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) θ 0 := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    simp only [innerₗ_apply_apply, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    positivity
  have hkkt : IsKKT θ θ A B 0 0 0 0 := by
    refine ⟨by simp [A, B], ?_, ?_⟩
    · simpa [A] using hsub0
    · simpa [B] using hsub0
  have hsmooth_raw := hasLipschitzGrad_neg_dualObj_of_stronglyConvex
    (X := H) (Z := H) (Y := H) zero_lt_one zero_lt_one hsc hsc A B 0
  have hL_le : ‖A‖ ^ 2 / 1 + ‖B‖ ^ 2 / 1 ≤ 2 := by
    have hA_le : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [A])
    have hB_le : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [B])
    have hA2 : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
    have hB2 : ‖B‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg B]
    linarith
  have hsmooth : TauCeti.HasLipschitzGrad 2 (fun lam : H ↦ -(dualObj θ θ A B 0 lam).toReal)
      (negDualObjGrad θ θ A B 0 1 1) := by
    refine ⟨by norm_num, hsmooth_raw.hasFDerivAt, fun lam₁ lam₂ ↦ ?_⟩
    exact (hsmooth_raw.lipschitz lam₁ lam₂).trans
      (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
  let x₁ : H := (1 / 2 : ℝ) • v
  let z₁ : H := (1 / 4 : ℝ) • v
  let lam₁ : H := (1 / 4 : ℝ) • v
  have hsub_gen : ∀ u : H, u ∈ TauCeti.subdifferential (innerₗ H) θ u := fun u ↦ by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    rw [innerₗ_apply_apply]
    have hsq : 0 ≤ 1 / 2 * ‖w - u‖ ^ 2 := by positivity
    have hexp : 1 / 2 * ‖w - u‖ ^ 2 = 1 / 2 * ‖w‖ ^ 2 - 1 / 2 * ‖u‖ ^ 2 - ⟪w - u, u⟫ := by
      rw [norm_sub_sq_real w u, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    linarith
  have hadj_A : ∀ y : H, A.adjoint y = y := fun y ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [A.adjoint_inner_left]
    simp [A]
  have hadj_B : ∀ y : H, B.adjoint y = -y := fun y ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [B.adjoint_inner_left]
    simp [B]
  have hstep : IsADMMStep θ θ A B 0 1 v 0 x₁ z₁ lam₁ := by
    refine isADMMStep_of_subdifferential zero_le_one ?_ ?_ ?_
    · have hlhs : -(A.adjoint lam₁) + dualResidual A B 1 v z₁ = x₁ := by
        rw [dualResidual_apply, one_smul, hadj_A, hadj_A]
        dsimp only [B, x₁, z₁, lam₁]
        simp only [neg_apply, ContinuousLinearMap.id_apply]
        module
      rw [hlhs]
      exact hsub_gen x₁
    · have hlhs : -(B.adjoint lam₁) = z₁ := by
        rw [hadj_B, neg_neg]
      rw [hlhs]
      exact hsub_gen z₁
    · dsimp only [A, B, x₁, z₁, lam₁]
      simp only [ContinuousLinearMap.id_apply, neg_apply]
      module
  have hlt : admmLyapunov B 1 0 0 z₁ lam₁ < admmLyapunov B 1 0 0 v 0 := by
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [admmLyapunov_apply, admmLyapunov_apply]
    simp only [B, sub_zero, neg_apply, ContinuousLinearMap.id_apply, norm_neg]
    dsimp only [z₁, lam₁]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    nlinarith
  exact ⟨θ, θ, A, B, v, x₁, z₁, lam₁, negDualObjGrad θ θ A B 0 1 1, hkkt, hsmooth, hstep, hlt⟩

/-- **Sharpness / negative witness on any nontrivial real Hilbert space `H`**: for the proper convex
`Γ₀` zero primal objectives `θ₁ = 0`, `θ₂ = 0` (which are `0`-strongly convex, not `μ`-strongly
convex for any `μ > 0`), `A = I`, `B = -I`, `c = 0`:
1. `θ₁, θ₂ ∈ Γ₀(H)` and `(0, 0, 0)` is a KKT point (`IsKKT`);
2. for every `lam ≠ 0`, `dualObj θ₁ θ₂ A B 0 lam = ⊥` (so `dualObj` is infinite off `{0}`);
3. `θ₁` is not `μ`-strongly convex relative to `id` for any `μ > 0`. -/
public theorem exists_dualObj_eq_bot_of_not_stronglyConvex [Nontrivial H] :
    ∃ (θ₁ θ₂ : H → EReal) (A B : H →L[ℝ] H) (lam₀ : H),
      TauCeti.InGamma0 θ₁ ∧ TauCeti.InGamma0 θ₂ ∧
      IsKKT θ₁ θ₂ A B 0 0 0 0 ∧
      lam₀ ≠ 0 ∧
      (∀ lam : H, lam ≠ 0 → dualObj θ₁ θ₂ A B 0 lam = ⊥) ∧
      ¬ ∃ μ > 0, Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) μ θ₁ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let θ₀ : H → EReal := fun _ ↦ 0
  let A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let B : H →L[ℝ] H := -ContinuousLinearMap.id ℝ H
  have hγ : TauCeti.InGamma0 θ₀ := by
    refine TauCeti.inGamma0_iff.mpr
      ⟨TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_,
        lowerSemicontinuous_const⟩
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ s t hs ht _
    simp only [θ₀, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
    positivity
  have hsub0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) θ₀ 0 := by
    change (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun _ ↦ ((0 : ℝ) : EReal)) 0
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'; simp [innerₗ_apply_apply]
  have hkkt : IsKKT θ₀ θ₀ A B 0 0 0 0 := by
    refine ⟨by simp [A, B], ?_, ?_⟩
    · simpa [A] using hsub0
    · simpa [B] using hsub0
  have hbot : ∀ lam : H, lam ≠ 0 → dualObj θ₀ θ₀ A B 0 lam = ⊥ := fun lam hlam ↦ by
    rw [eq_bot_iff]
    refine le_of_forall_gt_imp_ge_of_dense fun w hw ↦ ?_
    induction w with
    | bot => exact absurd hw (lt_irrefl _)
    | top => exact le_top
    | coe r =>
      have hlam_sq : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlam)
      set t : ℝ := (|r| + 1) / ‖lam‖ ^ 2
      have hle := dualObj_le_lagrangian θ₀ θ₀ A B 0 ((-t) • lam) 0 lam
      refine hle.trans ?_
      simp only [lagrangian_apply, θ₀, A, B, ContinuousLinearMap.id_apply, map_zero,
        add_zero, sub_zero, zero_add, real_inner_smul_right,
        real_inner_self_eq_norm_sq, EReal.coe_le_coe_iff]
      have hmul : (-t) * ‖lam‖ ^ 2 = -(|r| + 1) := by
        dsimp only [t]; field_simp [hlam_sq.ne']
      rw [hmul]
      linarith [neg_abs_le r]
  have hnsc : ¬ ∃ μ > 0, Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ H) μ θ₀ :=
    by
      rintro ⟨μ, hμ, hsc⟩
      rw [Optimization.isOperatorStronglyConvex_iff] at hsc
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      have h1 : (fun x : H ↦ θ₀ x - ((μ / 2 * ‖ContinuousLinearMap.id ℝ H x‖ ^ 2 : ℝ) : EReal)) v ≤
          ((- (μ / 2 * ‖v‖ ^ 2) : ℝ) : EReal) := by
        dsimp only [θ₀, ContinuousLinearMap.id_apply]
        rw [zero_sub, EReal.coe_neg]
      have h2 : (fun x : H ↦ θ₀ x - ((μ / 2 * ‖ContinuousLinearMap.id ℝ H x‖ ^ 2 : ℝ) : EReal))
          (-v) ≤ ((- (μ / 2 * ‖v‖ ^ 2) : ℝ) : EReal) := by
        dsimp only [θ₀, ContinuousLinearMap.id_apply]
        rw [norm_neg, zero_sub, EReal.coe_neg]
      have hmid := hsc.convex_epigraph (x := (v, -(μ / 2 * ‖v‖ ^ 2))) h1
        (y := (-v, -(μ / 2 * ‖v‖ ^ 2))) h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num)
      simp only [θ₀, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq,
        show (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 by module, ContinuousLinearMap.id_apply,
        norm_zero] at hmid
      have hmid' : ((0 : ℝ) : EReal) ≤ ((-(μ / 2 * ‖v‖ ^ 2) : ℝ) : EReal) := by
        convert hmid using 1
        · simp
        · congr 1; ring
      rw [EReal.coe_le_coe_iff] at hmid'
      nlinarith
  exact ⟨θ₀, θ₀, A, B, v, hγ, hγ, hkkt, hv, hbot, hnsc⟩

end Witnesses

end Optimization.ADMM

end

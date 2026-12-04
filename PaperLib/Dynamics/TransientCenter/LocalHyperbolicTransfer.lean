module

public import PaperLib.Dynamics.TransientCenter.HyperbolicTransfer
public import PaperLib.Dynamics.TransientCenter.LocalStructure

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Local-Flow Hyperbolic Equilibrium Transfer of Transient Centers

This module extends the hyperbolic equilibrium transfer theorem (Theorem 5.8 of Liu et al.) from
global flows `Flow ℝ E` to canonical open-domain maximal local flows `Dynamics.localFlow` of vector
fields `f : E → E` on finite-dimensional real inner product spaces. Requiring only `ContDiffAt ℝ 1 f
0` (with `f 0 = 0`, hyperbolic `Df(0)`, and `Df(0)† (∇v(0)) ∉ (Eᵘ)⊥`), we cut off `f` on a ball
inside `regDomain f` via a smooth radial bump to obtain a globally Lipschitz `C¹` vector field
generating a global flow `φCut`, confine the discrete Hartman--Grobman shadow orbits and backward
unstable manifold segment inside the cutoff ball, transfer `IsLocalTransientCenter` to a late
tail point `xp = localFlow f Tx xStar`, and pull back along `[0, Tx]` via
`Dynamics.IsLocalTransientCenter.of_localFlow_nonneg`.

## Main declarations

- `Dynamics.exists_contDiff_cutoff_flow_closedBall`: smooth radial bump cutoff extending `f` from
  `closedBall 0 r ⊂ ball 0 R` to a globally `C¹` vector field with global flow `φCut`.
- `Dynamics.isLocalTransientCenter_of_tendsto_hyperbolic_zero`,
  `Dynamics.isLocalTransientCenter_zero_of_hyperbolic`,
  `Dynamics.isLocalTransientCenter_zero_and_of_tendsto_hyperbolic_zero`: local-flow hyperbolic
  equilibrium transfer theorems without global smoothness or completeness of `f`.
- `Dynamics.exists_nontrivial_local_hyperbolic_transfer_blowup`,
  `Dynamics.not_isLocalTransientCenter_hyperbolic_of_ortho_unstable`: concrete active blow-up
  saddle witness `(x + x^2, -y)` on `ℝ²` (admitting no global `Flow ℝ ℝ²`) and orthogonal
  sharpness witness under standard Lean axioms.
-/

@[expose] public section

open Filter Function Metric NormedSpace Set
open PaperLib.Dynamics
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Dynamics

section CutoffFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth radial cutoff global flow**: if `0 < r < R` and `f : E → E` is `C¹` on `ball 0 R`,
there exist a globally `C¹` vector field `fCut : E → E` and a global flow `φCut : Flow ℝ E` with
`IsFlowOf φCut fCut` and `EqOn fCut f (closedBall 0 r)`. -/
theorem exists_contDiff_cutoff_flow_closedBall {f : E → E} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : ContDiffOn ℝ 1 f (ball (0 : E) R)) :
    ∃ (fCut : E → E) (φCut : Flow ℝ E),
      ContDiff ℝ 1 fCut ∧ IsFlowOf φCut fCut ∧ EqOn fCut f (closedBall (0 : E) r) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let R₁ : ℝ := (r + R) / 2
  let b : ContDiffBump (0 : E) := ⟨r, R₁, hr, by dsimp [R₁]; linarith⟩
  let fCut : E → E := fun x ↦ b x • f x
  have hfCut_cd : ContDiff ℝ 1 fCut := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ ball (0 : E) R
    · exact (b.contDiff (n := 1)).contDiffAt.smul (hf.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hgt : R₁ < ‖x‖ := by rw [mem_ball_zero_iff] at hx; dsimp [R₁]; linarith
      have hev : fCut =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        simp only [fCut, b.zero_of_le_dist (by simpa only [dist_zero_right] using le_of_lt hy),
          zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : E) R₁).exists_isMaxOn
    (nonempty_closedBall.mpr (by dsimp [R₁]; linarith))
    ((hfCut_cd.continuous_fderiv one_ne_zero).nnNorm).continuousOn
  have hfCut_lip : LipschitzWith ‖fderiv ℝ fCut z₀‖₊ fCut :=
    lipschitzWith_of_nnNorm_fderiv_le (hfCut_cd.differentiable one_ne_zero) fun x ↦ by
      by_cases hx : ‖x‖ ≤ R₁
      · exact hz₀ (mem_closedBall_zero_iff.mpr hx)
      · have hopen := (isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hx)
        have hev : fCut =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
          filter_upwards [hopen] with y hy
          simp only [fCut, b.zero_of_le_dist (by simpa only [dist_zero_right] using le_of_lt hy),
            zero_smul]
        rw [hev.fderiv_eq, fderiv_const_apply, nnNorm_zero]; exact bot_le
  exact ⟨fCut, TauCeti.flowOfLipschitz fCut hfCut_lip, hfCut_cd,
    fun x t ↦ TauCeti.hasDerivAt_flowOfLipschitz hfCut_lip x t,
    fun x hx ↦ by simp only [fCut, b.one_of_mem_closedBall hx, one_smul]⟩

private lemma mem_localFlowInterval_and_eq_of_mapsTo_ball
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f fCut : F → F} {φCut : Flow ℝ F} {r T : ℝ} {ξ : F}
    (hball_reg : ball (0 : F) r ⊆ regDomain f) (hφCut : IsFlowOf φCut fCut)
    (hfCut_eq : EqOn fCut f (closedBall (0 : F) r)) (hT : 0 ≤ T)
    (hmaps : ∀ s ∈ Icc 0 T, φCut s ξ ∈ ball (0 : F) r) :
    T ∈ localFlowInterval f ξ ∧ localFlow f T ξ = φCut T ξ := by
  have hcont : Continuous (fun s : ℝ ↦ φCut s ξ) := φCut.continuous continuous_id continuous_const
  obtain ⟨ε, hε, hball_T⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hmaps T ⟨hT, le_rfl⟩)))
  have hmaps_ext : ∀ s ∈ Ico 0 (T + ε), φCut s ξ ∈ ball (0 : F) r := fun s hs ↦ by
    by_cases hsT : s ≤ T
    · exact hmaps s ⟨hs.1, hsT⟩
    · push Not at hsT; refine hball_T ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsT)]; linarith [hs.2]
  have hIco := Ico_subset_and_eqOn_localFlow (f := f) (x := ξ) (T := T + ε)
    (γ := fun s ↦ φCut s ξ) (by linarith) (φCut.map_zero_apply ξ) fun s hs ↦
      ⟨hball_reg (hmaps_ext s hs), by
        rw [← hfCut_eq (ball_subset_closedBall (hmaps_ext s hs))]
        exact (isFlowOf_iff.mp hφCut ξ s).hasDerivWithinAt⟩
  exact ⟨hIco.1 ⟨hT, by linarith⟩, hIco.2 ⟨hT, by linarith⟩⟩

private lemma eq_cutoff_flow_of_mapsTo_closedBall_Ici
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f fCut : F → F} {φCut : Flow ℝ F} {r : ℝ} {xp : F}
    (hφCut : IsFlowOf φCut fCut) (hfCut_cd : ContDiff ℝ 1 fCut)
    (hfCut_eq : EqOn fCut f (closedBall (0 : F) r)) (hIci : Ici 0 ⊆ localFlowInterval f xp)
    (hmaps : ∀ s ≥ 0, localFlow f s xp ∈ closedBall (0 : F) r) :
    ∀ s ≥ 0, φCut s xp = localFlow f s xp := by
  have hIci_cut := Ici_subset_and_eqOn_localFlow (f := fCut) (x := xp)
    (γ := fun s ↦ localFlow f s xp) (localFlow_zero f xp) fun s hs ↦
      ⟨mem_regDomain_iff.mpr hfCut_cd.contDiffAt, by
        rw [hfCut_eq (hmaps s hs)]; exact (hasDerivAt_localFlow (hIci hs)).hasDerivWithinAt⟩
  intro s hs
  rw [← localFlow_eq_of_isFlowOf hφCut hfCut_cd s xp]; exact hIci_cut.2 hs

end CutoffFlow

/-! ### Local-flow hyperbolic equilibrium transfer theorems -/

section LocalHyperbolicTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local-flow hyperbolic equilibrium transfer theorem**: if `0` is a hyperbolic equilibrium of a
vector field `f` that is `C¹` at `0` (`f 0 = 0`), `v` is a `C¹` observable with
`Df(0)† (∇v(0)) ∉ (Eᵘ)⊥`, and `xStar` has a global forward maximal trajectory on `[0, ∞)` along
which `orbitalDeriv f v` vanishes and `localFlow f t xStar → 0` as `t → +∞`, then `xStar` is a
local `v`-transient center for `f`. -/
theorem isLocalTransientCenter_of_tendsto_hyperbolic_zero {f : E → E} {v : E → ℝ} {xStar : E}
    (hf : ContDiffAt ℝ 1 f 0) (hv : ContDiff ℝ 1 v) (hf0 : f 0 = 0)
    (hhyp : ∀ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ f 0 : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    (hIci : Ici 0 ⊆ localFlowInterval f xStar)
    (hzero : ∀ t ≥ 0, orbitalDeriv f v (localFlow f t xStar) = 0)
    (hnt : ∃ w ∈ (fderiv ℝ f 0).unstableSubspace,
      ⟪(fderiv ℝ f 0).adjoint (gradient v 0), w⟫_ℝ ≠ 0)
    (htend : Tendsto (fun t : ℝ ↦ localFlow f t xStar) atTop (𝓝 0)) :
    IsLocalTransientCenter f v xStar := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨R₀, hR₀_pos, hR₀_reg⟩ :=
    Metric.isOpen_iff.mp (isOpen_regDomain f) 0 (mem_regDomain_iff.mpr hf)
  let r_cut : ℝ := R₀ / 2
  have hr_cut : 0 < r_cut := half_pos hR₀_pos
  have hr_lt_R₀ : r_cut < R₀ := half_lt_self hR₀_pos
  obtain ⟨fCut, φCut, hfCut_cd, hφCut, hfCut_eq⟩ :=
    exists_contDiff_cutoff_flow_closedBall hr_cut hr_lt_R₀ ((contDiffOn_regDomain f).mono hR₀_reg)
  have hball_reg : ball (0 : E) r_cut ⊆ regDomain f :=
    (ball_subset_ball hr_lt_R₀.le).trans hR₀_reg
  have hfCut0 : fCut 0 = 0 := (hfCut_eq (mem_closedBall_self hr_cut.le)).trans hf0
  have hfCut_deriv0 : fderiv ℝ fCut 0 = fderiv ℝ f 0 :=
    (eventuallyEq_of_mem (closedBall_mem_nhds 0 hr_cut) hfCut_eq).fderiv_eq
  set A : E →L[ℝ] E := fderiv ℝ f 0
  obtain ⟨P, hP, hAP, K, α, _, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_charpoly hhyp
  obtain ⟨w, hw_u, hw_nontriv⟩ := hnt
  have hw_ker : P w = 0 := by
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
      (mem_ker_dichotomy_iff_mem_unstableSubspace hP hAP hα hs hu).mpr hw_u
  have hAP' : Commute (fderiv ℝ fCut 0) P := hfCut_deriv0 ▸ hAP
  have hs' : ∀ t : ℝ, 0 ≤ t → ∀ z : E,
      ‖exp (t • fderiv ℝ fCut 0) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖ := by
    simpa only [hfCut_deriv0] using hs
  have hu' : ∀ t : ℝ, t ≤ 0 → ∀ z : E,
      ‖exp (t • fderiv ℝ fCut 0) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖ := by
    simpa only [hfCut_deriv0] using hu
  have hw_nontriv' : ⟪(fderiv ℝ fCut 0).adjoint (gradient v 0), w⟫_ℝ ≠ 0 := by
    rwa [hfCut_deriv0]
  obtain ⟨z₀, hDv_cut_ne, hz₀_bwd, hz₀_tend⟩ :=
    exists_unstable_point_orbitalDeriv_ne_zero_mem_closedBall hφCut hfCut_cd hv hfCut0 hP hAP' hα
      (half_pos hr_cut) hs' hu' hw_ker hw_nontriv'
  have hz₀_ball : z₀ ∈ closedBall (0 : E) r_cut :=
    closedBall_subset_closedBall (half_le_self hr_cut.le)
      (by simpa only [Flow.map_zero_apply] using hz₀_bwd 0 le_rfl)
  have hDv_ne : orbitalDeriv f v z₀ ≠ 0 := by
    rwa [orbitalDeriv_def, ← hfCut_eq hz₀_ball, ← orbitalDeriv_def]
  obtain ⟨ρ, H, hρ_pos, hH0, hconj', hball_in⟩ :=
    exists_local_hartmanGrobman_timeOne hφCut hfCut_cd hfCut0 hP hAP' hα hs' hu'
  set T : E ≃L[ℝ] E := ContinuousLinearMap.expEquiv ((1 : ℝ) • A)
  have hconj : ∀ x : E, H x ∈ closedBall (0 : E) ρ → H (T x) = φCut 1 (H x) := by
    simpa only [T, hfCut_deriv0] using hconj'
  have hHsymm0 : H.symm 0 = 0 := (congrArg H.symm hH0.symm).trans (H.symm_apply_apply 0)
  have hφCut0 : ∀ s : ℝ, φCut s 0 = 0 := fun s ↦
    (localFlow_eq_of_isFlowOf hφCut hfCut_cd s 0).symm.trans
      ((localFlow_eq_of_equilibrium hfCut_cd.contDiffAt hfCut0).2 s)
  have hΩ1_open : IsOpen {p : E × ℝ | φCut p.2 p.1 ∈ ball (0 : E) (r_cut / 2)} :=
    isOpen_ball.preimage (φCut.continuous continuous_snd continuous_fst)
  have hsub1 : ({(0 : E)} : Set E) ×ˢ Icc (0 : ℝ) 1 ⊆
      {p : E × ℝ | φCut p.2 p.1 ∈ ball (0 : E) (r_cut / 2)} := by
    rintro ⟨y, s⟩ ⟨hy, _⟩
    have hy0 : y = 0 := mem_singleton_iff.mp hy
    change φCut s y ∈ ball (0 : E) (r_cut / 2)
    rw [hy0, hφCut0 s]; exact mem_ball_self (half_pos hr_cut)
  obtain ⟨V_flow, _, hVf_open, -, h0_Vf, hIcc_Vf, hVf_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hΩ1_open hsub1
  have hVf_nhds : V_flow ∈ 𝓝 (H 0) := by rw [hH0]; exact hVf_open.mem_nhds (h0_Vf rfl)
  obtain ⟨δ_H, hδ_H_pos, hδ_H_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((H.continuous.tendsto 0).eventually hVf_nhds)
  let ρ₁ : ℝ := min ρ (2 * δ_H)
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ_pos (by positivity)
  have hρ₁_le : ρ₁ ≤ ρ := min_le_left _ _
  have hH_Vf : ∀ y : E, ‖y‖ ≤ ρ₁ / 2 → H y ∈ V_flow := fun y hy ↦
    hδ_H_sub (mem_closedBall_zero_iff.mpr (hy.trans (by linarith [min_le_right ρ (2 * δ_H)])))
  have hT := hasDiscreteDichotomyWith_expEquiv hP hAP hα zero_lt_one hs hu
  set C : ℝ := max 1 (K : ℝ)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hT.one_le_const
  have hrad_pos : 0 < ρ₁ / (4 * C) := by positivity
  have hsmall_z₀ : ∀ᶠ t : ℝ in atBot,
      φCut t z₀ ∈ closedBall (0 : E) ρ ∧ ‖H.symm (φCut t z₀)‖ < ρ₁ / (4 * C) := by
    have hHsymm_tend : Tendsto (fun t : ℝ ↦ H.symm (φCut t z₀)) atBot (𝓝 0) := by
      simpa only [Function.comp_def, hHsymm0] using (H.symm.continuous.tendsto 0).comp hz₀_tend
    exact (hz₀_tend.eventually (closedBall_mem_nhds 0 hρ_pos)).and <|
      (hHsymm_tend.eventually (ball_mem_nhds 0 hrad_pos)).mono fun _ ht ↦ by
        simpa only [mem_ball, dist_zero_right] using ht
  obtain ⟨t_bwd, ht_bwd⟩ := eventually_atBot.mp hsmall_z₀
  obtain ⟨N, hN⟩ := exists_nat_gt (-t_bwd)
  set zN : E := φCut (-(N : ℝ)) z₀; set yq : E := H.symm zN
  have hyq_norm : ‖yq‖ < ρ₁ / (4 * C) := (ht_bwd (-(N : ℝ)) (by linarith)).2
  have hyq_ker : P yq = 0 :=
    mem_ker_of_tendsto_zero_atBot_conj hT hH0 hconj
      (fun j ↦ by
        rw [← φCut.map_add]; exact (ht_bwd _ (by linarith [Nat.cast_nonneg (α := ℝ) j])).1)
      (by
        rw [show (fun j : ℕ ↦ φCut (-(j : ℝ)) zN) = fun j : ℕ ↦ φCut (-(j : ℝ) - N) z₀ from
          funext fun j ↦ by simp only [zN, ← φCut.map_add, sub_eq_add_neg]]
        exact hz₀_tend.comp (tendsto_atBot_add_const_right atTop (-(N : ℝ))
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
  have hΩN_open : IsOpen {p : E × ℝ | φCut p.2 p.1 ∈ ball (0 : E) r_cut} :=
    isOpen_ball.preimage (φCut.continuous continuous_snd continuous_fst)
  have hsubN : ({zN} : Set E) ×ˢ Icc (0 : ℝ) (N : ℝ) ⊆
      {p : E × ℝ | φCut p.2 p.1 ∈ ball (0 : E) r_cut} := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    have hyN : y = zN := mem_singleton_iff.mp hy
    change φCut s y ∈ ball (0 : E) r_cut
    rw [hyN]; dsimp only [zN]; rw [← φCut.map_add]
    exact closedBall_subset_ball (half_lt_self hr_cut) (hz₀_bwd _ (by linarith [hs.2]))
  obtain ⟨V_zN, _, hVzN_open, -, hzN_V, hIccN_V, hVzN_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hΩN_open hsubN
  have hsmall_x : ∀ᶠ t : ℝ in atTop,
      localFlow f t xStar ∈ closedBall (0 : E) (min ρ r_cut) ∧
        ‖H.symm (localFlow f t xStar)‖ < ρ₁ / (4 * C) := by
    have hHsymm_tend : Tendsto (fun t : ℝ ↦ H.symm (localFlow f t xStar)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hHsymm0] using (H.symm.continuous.tendsto 0).comp htend
    exact (htend.eventually (closedBall_mem_nhds 0 (lt_min hρ_pos hr_cut))).and <|
      (hHsymm_tend.eventually (ball_mem_nhds 0 hrad_pos)).mono fun _ ht ↦ by
        simpa only [mem_ball, dist_zero_right] using ht
  obtain ⟨t_fwd, ht_fwd⟩ := eventually_atTop.mp hsmall_x
  let Tx : ℝ := max t_fwd 0
  have hTx0 : 0 ≤ Tx := le_max_right _ _
  have hTxJ : Tx ∈ localFlowInterval f xStar := hIci hTx0
  set xp : E := localFlow f Tx xStar; set yp : E := H.symm xp
  have hyp_norm : ‖yp‖ < ρ₁ / (4 * C) := (ht_fwd Tx (le_max_left _ _)).2
  have hxp_Ici : Ici 0 ⊆ localFlowInterval f xp := fun s hs ↦
    (mem_localFlowInterval_localFlow_iff hTxJ).mpr (hIci (add_nonneg hTx0 hs))
  have hxp_eq : ∀ s ≥ 0, localFlow f s xp = localFlow f (Tx + s) xStar := fun s hs ↦
    (localFlow_add hTxJ (hIci (add_nonneg hTx0 hs))).symm
  have hxp_zero : ∀ s ≥ 0, orbitalDeriv f v (localFlow f s xp) = 0 := fun s hs ↦ by
    rw [hxp_eq s hs]; exact hzero _ (add_nonneg hTx0 hs)
  have hxp_cut : ∀ s ≥ 0, φCut s xp = localFlow f s xp :=
    eq_cutoff_flow_of_mapsTo_closedBall_Ici hφCut hfCut_cd hfCut_eq hxp_Ici fun s hs ↦ by
      rw [hxp_eq s hs]
      exact closedBall_subset_closedBall (min_le_right _ _)
        (ht_fwd (Tx + s) (by linarith [le_max_left t_fwd 0])).1
  have hyp_range : yp ∈ LinearMap.range (P : E →ₗ[ℝ] E) :=
    mem_range_of_tendsto_zero_atTop_conj hT hH0 hconj
      (fun j ↦ by
        rw [hxp_cut _ (Nat.cast_nonneg j), hxp_eq _ (Nat.cast_nonneg j)]
        exact closedBall_subset_closedBall (min_le_left _ _)
          (ht_fwd _ (by linarith [Nat.cast_nonneg (α := ℝ) j, le_max_left t_fwd 0])).1)
      (by
        have heq : (fun j : ℕ ↦ φCut (j : ℝ) xp) = fun j : ℕ ↦ localFlow f ((j : ℝ) + Tx) xStar :=
          funext fun j ↦ by
            rw [hxp_cut _ (Nat.cast_nonneg j), hxp_eq _ (Nat.cast_nonneg j), add_comm]
        rw [heq]
        exact htend.comp (tendsto_atTop_add_const_right atTop Tx tendsto_natCast_atTop_atTop))
  have hPyp : P yp = yp := by
    obtain ⟨u, hu_eq⟩ := hyp_range; have hu_eq' : P u = yp := hu_eq
    rw [← hu_eq', ← mul_apply_eq_comp, hP.eq]
  have hxp_tc : IsLocalTransientCenter f v xp := by
    refine isLocalTransientCenter_of_forall_nhds_localSlowExitTime_lt_top hxp_Ici hxp_zero
      (fun z hz ↦ continuousAt_orbitalDeriv_of_mem_regDomain hv hz)
      (half_pos (abs_pos.mpr hDv_ne)) fun U hU ↦ ?_
    let yInit : ℕ → E := fun k ↦ yp + (T.symm ^ k) yq
    let ξSeq : ℕ → E := fun k ↦ H (yInit k)
    have hξ_tend : Tendsto ξSeq atTop (𝓝 xp) := by
      have h1 : Tendsto yInit atTop (𝓝 yp) := by
        simpa only [add_zero] using tendsto_const_nhds.add
          (hT.tendsto_symm_pow_zero_of_mem_ker_proj
            (by simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hyq_ker))
      simpa only [Function.comp_def, yp, H.apply_symm_apply] using (H.continuous.tendsto yp).comp h1
    have hnorm_j : ∀ k j : ℕ, j ≤ k → ‖(T ^ j) (yInit k)‖ ≤ ρ₁ / 2 := fun k j hjk ↦
      discrete_shadow_orbit_norm_le hT hPyp hyq_ker hyp_norm hyq_norm k j hjk
    have hflow_conj : ∀ k j : ℕ, j ≤ k → φCut (j : ℝ) (ξSeq k) = H ((T ^ j) (yInit k)) := by
      intro k j hjk; induction j with
      | zero => rw [Nat.cast_zero, Flow.map_zero_apply, pow_zero]; rfl
      | succ m ih =>
        have hm_le : m ≤ k := Nat.le_of_succ_le hjk
        rw [pow_succ']; change φCut ((m + 1 : ℕ) : ℝ) (ξSeq k) = H (T ((T ^ m) (yInit k)))
        rw [hconj _ (hball_in _ ((hnorm_j k m hm_le).trans (by linarith))), ← ih hm_le,
          ← φCut.map_add]
        congr 1; push_cast; ring
    have hmaps_k : ∀ k : ℕ, ∀ s ∈ Icc (0 : ℝ) (k : ℝ), φCut s (ξSeq k) ∈ ball (0 : E) r_cut := by
      intro k s hs
      let j : ℕ := ⌊s⌋₊
      have hj_le : j ≤ k := Nat.floor_le_of_le hs.2
      have hsub_Icc : s - (j : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Nat.floor_le hs.1), sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one s).le⟩
      have hsplit : φCut s (ξSeq k) = φCut (s - (j : ℝ)) (φCut (j : ℝ) (ξSeq k)) := by
        rw [← φCut.map_add, sub_add_cancel]
      rw [hsplit, hflow_conj k j hj_le]
      exact ball_subset_ball (half_le_self hr_cut.le)
        (hVf_sub (mk_mem_prod (hH_Vf _ (hnorm_j k j hj_le)) (hIcc_Vf hsub_Icc)))
    have hpow_symm : ∀ (k : ℕ) (u : E), (T ^ k) ((T.symm ^ k) u) = u := fun k u ↦ by
      induction k generalizing u with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ]; change T ((T ^ m) ((T.symm ^ m) (T.symm u))) = u
        rw [ih, T.apply_symm_apply]
    have hk_tend_zN : Tendsto (fun k : ℕ ↦ φCut (k : ℝ) (ξSeq k)) atTop (𝓝 zN) := by
      have h1 : Tendsto (fun k : ℕ ↦ (T ^ k) yp + yq) atTop (𝓝 yq) := by
        simpa only [zero_add] using
          (hT.tendsto_pow_zero_of_mem_range_proj hyp_range).add tendsto_const_nhds
      have h2 : Tendsto (fun k : ℕ ↦ H ((T ^ k) yp + yq)) atTop (𝓝 zN) := by
        simpa only [Function.comp_def, yq, H.apply_symm_apply] using
          (H.continuous.tendsto yq).comp h1
      refine h2.congr fun k ↦ ?_
      rw [hflow_conj k k le_rfl]; congr 1; dsimp only [yInit]; rw [map_add, hpow_symm k yq]
    have hfinal_tend :
        Tendsto (fun k : ℕ ↦ φCut ((k : ℝ) + (N : ℝ)) (ξSeq k)) atTop (𝓝 z₀) := by
      have hzN_eq : φCut (N : ℝ) zN = z₀ := by
        simp only [zN, ← φCut.map_add, add_neg_cancel, Flow.map_zero_apply]
      have h3 : Tendsto (fun k : ℕ ↦ φCut (N : ℝ) (φCut (k : ℝ) (ξSeq k))) atTop (𝓝 z₀) := by
        simpa only [Function.comp_def, hzN_eq] using
          ((φCut.continuous_toFun (N : ℝ)).tendsto zN).comp hk_tend_zN
      exact h3.congr fun k ↦ by rw [← φCut.map_add, add_comm]
    have hz₀_reg : z₀ ∈ regDomain f :=
      hball_reg (closedBall_subset_ball (half_lt_self hr_cut)
        (by simpa only [Flow.map_zero_apply] using hz₀_bwd 0 le_rfl))
    have hDv_gt : ∀ᶠ k : ℕ in atTop, |orbitalDeriv f v z₀| / 2 <
        |orbitalDeriv f v (φCut ((k : ℝ) + (N : ℝ)) (ξSeq k))| :=
      (((continuousAt_orbitalDeriv_of_mem_regDomain hv hz₀_reg).abs).tendsto.comp
        hfinal_tend).eventually (Ioi_mem_nhds (by linarith [abs_pos.mpr hDv_ne]))
    obtain ⟨k, ⟨hk_U, hk_VzN⟩, hk_gt⟩ :=
      (((hξ_tend.eventually hU).and (hk_tend_zN.eventually (hVzN_open.mem_nhds (hzN_V rfl)))).and
        hDv_gt).exists
    have hmaps_all : ∀ s ∈ Icc (0 : ℝ) ((k : ℝ) + (N : ℝ)),
        φCut s (ξSeq k) ∈ ball (0 : E) r_cut := fun s hs ↦ by
      by_cases hsk : s ≤ (k : ℝ)
      · exact hmaps_k k s ⟨hs.1, hsk⟩
      · push Not at hsk
        have hsplit : φCut s (ξSeq k) = φCut (s - (k : ℝ)) (φCut (k : ℝ) (ξSeq k)) := by
          rw [← φCut.map_add, sub_add_cancel]
        rw [hsplit]
        exact hVzN_sub (mk_mem_prod hk_VzN (hIccN_V ⟨by linarith, by linarith [hs.2]⟩))
    obtain ⟨hkNJ, hkN_eq⟩ := mem_localFlowInterval_and_eq_of_mapsTo_ball hball_reg hφCut hfCut_eq
      (by positivity : 0 ≤ (k : ℝ) + (N : ℝ)) hmaps_all
    refine ⟨ξSeq k, hk_U, (localSlowExitTime_lt_top_iff _ _ _ _).mpr
      ⟨(k : ℝ) + (N : ℝ), by positivity, hkNJ, ?_⟩⟩
    rwa [hkN_eq]
  exact IsLocalTransientCenter.of_localFlow_nonneg hTx0 hTxJ (fun u hu ↦ hzero u hu.1)
    (fun z hz ↦ continuousAt_orbitalDeriv_of_mem_regDomain hv hz) hxp_tc

/-- **Local-flow hyperbolic equilibrium transient center theorem**: if `0` is a hyperbolic
equilibrium of a vector field `f` that is `C¹` at `0` (`f 0 = 0`), `v` is a `C¹` observable, and
`Df(0)† (∇v(0)) ∉ (Eᵘ)⊥`, then `0` is a local `v`-transient center for `f`. -/
theorem isLocalTransientCenter_zero_of_hyperbolic {f : E → E} {v : E → ℝ}
    (hf : ContDiffAt ℝ 1 f 0) (hv : ContDiff ℝ 1 v) (hf0 : f 0 = 0)
    (hhyp : ∀ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ f 0 : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    (hnt : ∃ w ∈ (fderiv ℝ f 0).unstableSubspace,
      ⟪(fderiv ℝ f 0).adjoint (gradient v 0), w⟫_ℝ ≠ 0) :
    IsLocalTransientCenter f v 0 := by
  obtain ⟨huniv0, hflow0⟩ := localFlow_eq_of_equilibrium hf hf0
  refine isLocalTransientCenter_of_tendsto_hyperbolic_zero hf hv hf0 hhyp
    (fun t _ ↦ huniv0 ▸ mem_univ t)
    (fun t _ ↦ by rw [hflow0 t, orbitalDeriv_def, hf0, map_zero]) hnt
    (tendsto_const_nhds.congr fun t ↦ (hflow0 t).symm)

/-- **Combined local-flow hyperbolic equilibrium transfer theorem**: under the hypotheses of
`isLocalTransientCenter_of_tendsto_hyperbolic_zero`, both `0` and `xStar` are local `v`-transient
centers for `f`. -/
theorem isLocalTransientCenter_zero_and_of_tendsto_hyperbolic_zero {f : E → E} {v : E → ℝ}
    {xStar : E}
    (hf : ContDiffAt ℝ 1 f 0) (hv : ContDiff ℝ 1 v) (hf0 : f 0 = 0)
    (hhyp : ∀ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ f 0 : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    (hIci : Ici 0 ⊆ localFlowInterval f xStar)
    (hzero : ∀ t ≥ 0, orbitalDeriv f v (localFlow f t xStar) = 0)
    (hnt : ∃ w ∈ (fderiv ℝ f 0).unstableSubspace,
      ⟪(fderiv ℝ f 0).adjoint (gradient v 0), w⟫_ℝ ≠ 0)
    (htend : Tendsto (fun t : ℝ ↦ localFlow f t xStar) atTop (𝓝 0)) :
    IsLocalTransientCenter f v 0 ∧ IsLocalTransientCenter f v xStar :=
  ⟨isLocalTransientCenter_zero_of_hyperbolic hf hv hf0 hhyp hnt,
    isLocalTransientCenter_of_tendsto_hyperbolic_zero hf hv hf0 hhyp hIci hzero hnt htend⟩

end LocalHyperbolicTransfer

/-! ### Active Blow-Up Saddle and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Active genuine local-flow witness on `EuclideanSpace ℝ (Fin 2)`: the planar quadratic blow-up
saddle `f(x, y) = (x + x^2, -y)` generates **no** global flow `Flow ℝ (EuclideanSpace ℝ (Fin 2))`,
yet `0` is a hyperbolic equilibrium and the nonzero stable-axis point `xStar = (0, 1)` satisfies
`localFlow f t xStar → 0`, so both `0` and `xStar` are local `v`-transient centers for `v(x, y) =
x`. -/
theorem exists_nontrivial_local_hyperbolic_transfer_blowup :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (v : EuclideanSpace ℝ (Fin 2) → ℝ) (xStar : EuclideanSpace ℝ (Fin 2)),
      xStar ≠ 0 ∧ (¬ ∃ φ : Flow ℝ (EuclideanSpace ℝ (Fin 2)), IsFlowOf φ f) ∧
      ContDiffAt ℝ 1 f 0 ∧ ContDiff ℝ 1 v ∧ f 0 = 0 ∧
      xStar ∈ localCandidateSet f v ∧
      Tendsto (fun t : ℝ ↦ localFlow f t xStar) atTop (𝓝 0) ∧
      IsLocalTransientCenter f v 0 ∧ IsLocalTransientCenter f v xStar := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), (-1 : ℝ)]
  let A : E₂ →L[ℝ] E₂ := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  have hA0 : ∀ p : E₂, A p 0 = p 0 := fun p ↦ by
    change Matrix.mulVec M p.ofLp 0 = p.ofLp 0; simp [M, Matrix.mulVec_diagonal]
  have hA1 : ∀ p : E₂, A p 1 = -p 1 := fun p ↦ by
    change Matrix.mulVec M p.ofLp 1 = -p.ofLp 1; simp [M, Matrix.mulVec_diagonal]
  let pr0 : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hpr0 : ∀ p : E₂, pr0 p = p.ofLp 0 := fun _ ↦ rfl
  let e₀ : E₂ := WithLp.toLp 2 ![1, 0]
  let f : E₂ → E₂ := fun p ↦ A p + (pr0 p ^ 2) • e₀
  have hf_val0 : ∀ p : E₂, (f p).ofLp 0 = p.ofLp 0 + p.ofLp 0 ^ 2 := fun p ↦ by
    change (A p).ofLp 0 + p.ofLp 0 ^ 2 * (1 : ℝ) = _; rw [hA0]; ring
  have hf_val1 : ∀ p : E₂, (f p).ofLp 1 = -p.ofLp 1 := fun p ↦ by
    change (A p).ofLp 1 + p.ofLp 0 ^ 2 * (0 : ℝ) = _; rw [hA1]; ring
  have hf_cd : ContDiff ℝ 1 f :=
    A.contDiff.add ((pr0.contDiff.pow 2).smul contDiff_const)
  have hf0 : f 0 = 0 := by simp [f]
  have hfderiv0 : fderiv ℝ f 0 = A := by
    have h1 := ((hasDerivAt_pow 2 (pr0 0)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2))
      pr0.hasFDerivAt).smul_const e₀
    have h2 := ((A.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).fun_add h1).fderiv
    simpa [f, Function.comp_def] using h2
  have hno_flow : ¬ ∃ φ : Flow ℝ E₂, IsFlowOf φ f := by
    rintro ⟨φ, hφ⟩
    let γ : ℝ → ℝ := fun t ↦ pr0 (φ t e₀)
    have hγ0 : γ 0 = 1 := by simp [γ, hpr0, e₀]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (γ t + γ t ^ 2) t := fun t ↦ by
      have hd := pr0.hasFDerivAt.comp_hasDerivAt t (isFlowOf_iff.mp hφ e₀ t)
      have hval : pr0 (f (φ t e₀)) = γ t + γ t ^ 2 := by
        rw [hpr0, hf_val0]; rfl
      rwa [hval] at hd
    have hγ_pos : ∀ t ≥ 0, (1 / 2 : ℝ) < γ t := by
      by_contra hnot; push Not at hnot
      obtain ⟨t₁, ht₁, hle₁⟩ := hnot
      let B : Set ℝ := {t : ℝ | 0 ≤ t ∧ γ t ≤ 1 / 2}
      have hB_ne : B.Nonempty := ⟨t₁, ht₁, hle₁⟩
      have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1⟩
      let τ : ℝ := sInf B
      have hτ0 : 0 ≤ τ := le_csInf hB_ne fun _ ht ↦ ht.1
      have hγτ_le : γ τ ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
          ((hγ_deriv τ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt))
        obtain ⟨t, htB, ht_lt⟩ := exists_lt_of_csInf_lt hB_ne (by linarith : τ < τ + δ)
        have hdist : dist t τ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hB_bdd htB))]; linarith
        have : (1 / 2 : ℝ) < γ t := hball hdist
        linarith [htB.2]
      have hmono : MonotoneOn γ (Icc 0 τ) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
          (fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hγ_deriv s).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [interior_Icc] at hs
            have hgt : (1 / 2 : ℝ) < γ s := by
              by_contra hle; push Not at hle
              exact not_lt_of_ge (csInf_le hB_bdd ⟨hs.1.le, hle⟩) hs.2
            rw [(hγ_deriv s).deriv]; positivity
      have := hmono ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
      linarith
    let u : ℝ → ℝ := fun t ↦ -t - (γ t)⁻¹
    have hu_deriv : ∀ s ≥ 0, HasDerivAt u (-1 - -(γ s ^ 2)⁻¹ * (γ s + γ s ^ 2)) s := fun s hs ↦ by
      have hpos : 0 < γ s := by linarith [hγ_pos s hs]
      exact (hasDerivAt_neg s).sub ((hasDerivAt_inv hpos.ne').comp s (hγ_deriv s))
    have hu_mono : MonotoneOn u (Icc 0 2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
        (fun s hs ↦ (hu_deriv s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hu_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          have hpos : 0 < γ s := by linarith [hγ_pos s hs.1.le]
          have hrew : -1 - -(γ s ^ 2)⁻¹ * (γ s + γ s ^ 2) = (γ s + γ s ^ 2) / γ s ^ 2 - 1 := by
            ring
          rw [(hu_deriv s hs.1.le).deriv, hrew, sub_nonneg, one_le_div (sq_pos_of_pos hpos)]
          linarith
    have hu_le : u 0 ≤ u 2 := hu_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hu0 : u 0 = -1 := by simp [u, hγ0]
    have hu2_lt : u 2 < -2 := by
      dsimp only [u]; linarith [inv_pos.mpr (by linarith [hγ_pos 2 (by norm_num)] : 0 < γ 2)]
    linarith
  let xStar : E₂ := WithLp.toLp 2 ![0, 1]
  have hxStar_ne : xStar ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun p : E₂ ↦ p 1) h; norm_num [xStar] at h1
  let δ : ℝ → E₂ := fun t ↦ WithLp.toLp 2 ![0, Real.exp (-t)]
  have hδ0 : δ 0 = xStar := by ext i; fin_cases i <;> simp [δ, xStar]
  have hδ_deriv : ∀ t : ℝ, HasDerivAt δ (f (δ t)) t := fun t ↦ by
    have hcoord : ∀ i : Fin 2, HasDerivAt (fun s : ℝ ↦ (δ s).ofLp i) ((f (δ t)).ofLp i) t :=
      fun i ↦ by
        fin_cases i
        · change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((f (δ t)).ofLp 0) t
          have h0 : (f (δ t)).ofLp 0 = 0 := by rw [hf_val0]; simp [δ]
          rw [h0]; exact hasDerivAt_const t 0
        · change HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) ((f (δ t)).ofLp 1) t
          rw [hf_val1]; change HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t
          simpa only [Function.comp_def, mul_neg_one, neg_mul, one_mul] using
            (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv).hasFDerivAt
      |>.comp_hasDerivAt t (hasDerivAt_pi.mpr hcoord)
  obtain ⟨huniv_x, hflow_x⟩ := localFlowInterval_eq_univ_and_eq_of_hasDerivAt hδ0 fun t ↦
    ⟨mem_regDomain_iff.mpr hf_cd.contDiffAt, hδ_deriv t⟩
  have hxStar_cand : xStar ∈ localCandidateSet f pr0 := mem_localCandidateSet_iff.mpr
    ⟨huniv_x, fun t ↦ by
      rw [hflow_x t, orbitalDeriv_def, pr0.hasFDerivAt.fderiv, hpr0, hf_val0]
      simp [δ]⟩
  have htend : Tendsto (fun t : ℝ ↦ localFlow f t xStar) atTop (𝓝 0) := by
    have hpi : Tendsto (fun t : ℝ ↦ fun i : Fin 2 ↦ (δ t).ofLp i)
        atTop (𝓝 (fun _ : Fin 2 ↦ 0)) := tendsto_pi_nhds.mpr fun i ↦ by
      fin_cases i
      · simp [δ]
      · change Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0)
        exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    exact (((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto _).comp hpi).congr fun t ↦
      (hflow_x t).symm
  have hhyp : ∀ z : ℂ,
      Polynomial.aeval z ((fderiv ℝ f 0 : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly = 0 →
      z.re ≠ 0 := by
    intro z hz; rw [hfderiv0] at hz
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hcp : ((A : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
      rw [← LinearMap.charpoly_toMatrix _ b]
      change (LinearMap.toMatrix b b (Matrix.toLin b b M)).charpoly = _
      rw [LinearMap.toMatrix_toLin, Matrix.charpoly_diagonal]
      simp [Fin.prod_univ_two, sub_neg_eq_add]
    rw [hcp, map_mul, map_sub, map_add, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at hz
    rcases hz with h1 | h2
    · simp [sub_eq_zero.mp h1]
    · simp [eq_neg_of_add_eq_zero_left h2]
  have hnt : ∃ w ∈ (fderiv ℝ f 0).unstableSubspace,
      ⟪(fderiv ℝ f 0).adjoint (gradient (fun p ↦ pr0 p) 0), w⟫_ℝ ≠ 0 := by
    have hAe₀ : A e₀ = (1 : ℝ) • e₀ := by
      ext i; fin_cases i
      · change A e₀ 0 = _; rw [hA0]; simp [e₀]
      · change A e₀ 1 = _; rw [hA1]; simp [e₀]
    refine ⟨e₀, ?_, ?_⟩
    · rw [hfderiv0, ContinuousLinearMap.mem_unstableSubspace]
      have hexp : ∀ t : ℝ, exp (t • A) e₀ = Real.exp t • e₀ := fun t ↦ by
        simpa only [Real.exp_eq_exp_ℝ] using ContinuousLinearMap.exp_apply_of_apply_eq_smul
          (t • A) (by rw [smul_apply, hAe₀, one_smul])
      simp only [hexp]; simpa only [zero_smul] using Real.tendsto_exp_atBot.smul_const e₀
    · rw [ContinuousLinearMap.adjoint_inner_left, hfderiv0, hAe₀, one_smul,
        ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      change fderiv ℝ (fun p ↦ pr0 p) 0 e₀ ≠ 0
      rw [pr0.hasFDerivAt.fderiv]; change (1 : ℝ) ≠ 0; norm_num
  obtain ⟨h0, hx⟩ := isLocalTransientCenter_zero_and_of_tendsto_hyperbolic_zero
    hf_cd.contDiffAt pr0.contDiff hf0 hhyp (fun t _ ↦ hxStar_cand.1 ▸ mem_univ t)
    (fun t _ ↦ hxStar_cand.2 t) hnt htend
  exact ⟨f, pr0, xStar, hxStar_ne, hno_flow, hf_cd.contDiffAt, pr0.contDiff, hf0,
    hxStar_cand, htend, h0, hx⟩

/-- Hypothesis-sharpness negative witness: for the hyperbolic local-flow vector field `x' = x` on
`ℝ` and constant observable `v = 0` (`Df(0)† (∇v(0)) = 0 ⊥ Eᵘ`), `0` is not a local transient
center. -/
theorem not_isLocalTransientCenter_hyperbolic_of_ortho_unstable :
    ContDiffAt ℝ 1 (fun x : ℝ ↦ x) 0 ∧ ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) ∧
      (fun x : ℝ ↦ x) 0 = 0 ∧
      (∀ z : ℂ, Polynomial.aeval z
        ((fderiv ℝ (fun x : ℝ ↦ x) 0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly = 0 → z.re ≠ 0) ∧
      ¬ IsLocalTransientCenter (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (0 : ℝ)) 0 := by
  obtain ⟨hflow, hcd, hv, hf0, hhyp, hnot⟩ := not_isTransientCenter_hyperbolic_of_ortho_unstable
  refine ⟨hcd.contDiffAt, hv, hf0, hhyp, ?_⟩
  rwa [isLocalTransientCenter_iff_isTransientCenter hflow hcd]

end Witnesses

end Dynamics

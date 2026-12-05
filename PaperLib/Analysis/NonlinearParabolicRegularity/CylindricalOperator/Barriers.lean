module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Cylindrical Waves, Axial Fife–McLeod Barriers, Right-Cap Extensions, and Witnesses

Under standard Lean axioms, barrier lifting, planar wave lifting, piecewise right-cap extension by
`1`, and concrete
positive and negative witnesses on Euclidean cylinders `D(Ω) = ℝ × Ω ⊆ ℝⁿ`: uniform continuity of
invading bistable wave profiles, `planarCylWave`, `axialSubBarrier`, `axialSuperBarrier`,
`extendRightByOne`, and nontrivial cubic, drift, and exponential super-barrier witnesses.

## Main declarations

* `TauCeti.PDE.planarCylWave`, `TauCeti.PDE.axialSubBarrier`, `TauCeti.PDE.axialSuperBarrier`,
  `TauCeti.PDE.uniformContinuous_of_isPosInvadingBistableWave`,
  `TauCeti.PDE.isEntireCylSol_planarCylWave`,
  `TauCeti.PDE.radiatesFromWaveAtBot_planarCylWave`,
  `TauCeti.PDE.convergesToShiftedWaveAtTop_planarCylWave`,
  `TauCeti.PDE.isPositiveLocusCylSubsol_axialSubBarrier`,
  `TauCeti.PDE.isSubUnitLocusCylSupersol_axialSuperBarrier`,
  `TauCeti.PDE.asymptoticallyDominatedByWave_axialSubBarrier`,
  `TauCeti.PDE.asymptoticallyDominatesWave_axialSuperBarrier`.
* `TauCeti.PDE.extendRightByOne`, `TauCeti.PDE.extendRightByOne_mem_Icc`,
  `TauCeti.PDE.isInterfaceStationarySupersol_extendRightByOne`,
  `TauCeti.PDE.asymptoticallyDominatesWave_extendRightByOne`.
* `TauCeti.PDE.isAdmissibleInvadingBistable_cubic_quarter`,
  `TauCeti.PDE.not_isAdmissibleInvadingBistable_cubic_threeQuarters`,
  `TauCeti.PDE.hasLocalizedCylDrift_zero_fin2`,
  `TauCeti.PDE.not_hasLocalizedCylDrift_const_nonzero_fin2`,
  `TauCeti.PDE.isSubUnitLocusCylSupersol_expSuperBarrier_fin2`,
  `TauCeti.PDE.not_isPositiveLocusCylSubsol_const_two_fin2`,
  `TauCeti.PDE.not_isSubUnitLocusCylSupersol_const_negOne_fin2`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Set Topology

/-! ### Planar cylindrical waves and axial Fife–McLeod barrier calculus -/
section AxialBarriersAndPlanarWaves
variable {n : ℕ}

/-- Planar cylindrical lift `u(t, x) := φ(axialCoord x + c * t)` on `ℝ × ℝⁿ`. -/
def planarCylWave (φ : ℝ → ℝ) (c : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  φ (axialCoord x + c * t)

/-- One-dimensional axial Fife–McLeod cylindrical lower barrier `φ(axialCoord x + ξ t) - q t`. -/
def axialSubBarrier (φ ξ q : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  φ (axialCoord x + ξ t) - q t

/-- One-dimensional axial Fife–McLeod cylindrical upper barrier `φ(axialCoord x + ξ t) + q t`. -/
def axialSuperBarrier (φ ξ q : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  φ (axialCoord x + ξ t) + q t

/-- Definitional equation for `planarCylWave`. -/
theorem planarCylWave_def (φ : ℝ → ℝ) (c : ℝ) :
    planarCylWave (n := n) φ c = fun t x ↦ φ (axialCoord x + c * t) := by
  ext t x; rw [planarCylWave]

/-- Pointwise evaluation formula for `planarCylWave φ c t x`. -/
@[simp, grind =] theorem planarCylWave_apply (φ : ℝ → ℝ) (c : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : planarCylWave φ c t x = φ (axialCoord x + c * t) := by
  rw [planarCylWave]

/-- Definitional equation for `axialSubBarrier`. -/
theorem axialSubBarrier_def (φ ξ q : ℝ → ℝ) :
    axialSubBarrier (n := n) φ ξ q = fun t x ↦ φ (axialCoord x + ξ t) - q t := by
  ext t x; rw [axialSubBarrier]

/-- Pointwise evaluation formula for `axialSubBarrier φ ξ q t x`. -/
@[simp, grind =] theorem axialSubBarrier_apply (φ ξ q : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : axialSubBarrier φ ξ q t x = φ (axialCoord x + ξ t) - q t := by
  rw [axialSubBarrier]

/-- Definitional equation for `axialSuperBarrier`. -/
theorem axialSuperBarrier_def (φ ξ q : ℝ → ℝ) :
    axialSuperBarrier (n := n) φ ξ q = fun t x ↦ φ (axialCoord x + ξ t) + q t := by
  ext t x; rw [axialSuperBarrier]

/-- Pointwise evaluation formula for `axialSuperBarrier φ ξ q t x`. -/
@[simp, grind =] theorem axialSuperBarrier_apply (φ ξ q : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    axialSuperBarrier φ ξ q t x = φ (axialCoord x + ξ t) + q t := by rw [axialSuperBarrier]

private lemma contDiff_two_of_isPosInvadingBistableWave {f φ : ℝ → ℝ} {c : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hφ : IsPosInvadingBistableWave f φ c) :
    ContDiff ℝ 2 φ := by
  obtain ⟨_, hφd, hdφd, hode, hmem, _, _, _⟩ := isPosInvadingBistableWave_iff.mp hφ
  have hd2_cont : Continuous (deriv (deriv φ)) := by
    rw [show deriv (deriv φ) = fun z ↦ c * deriv φ z - f (φ z) from
      funext fun z ↦ by linarith [hode z]]
    exact (continuous_const.mul hdφd.continuous).sub
      (hf_cont.comp_continuous hφd.continuous fun z ↦ ⟨(hmem z).1.le, (hmem z).2.le⟩)
  have hcd1 : ContDiff ℝ 1 (deriv φ) :=
    contDiff_succ_iff_deriv.mpr ⟨hdφd, fun h ↦ by simp at h, contDiff_zero.mpr hd2_cont⟩
  exact contDiff_succ_iff_deriv.mpr ⟨hφd, fun h ↦ by simp at h, hcd1⟩

/-- Every positively invading bistable wave profile `φ` is uniformly continuous on `ℝ`. -/
theorem uniformContinuous_of_isPosInvadingBistableWave {f φ : ℝ → ℝ} {c : ℝ}
    (hφ : IsPosInvadingBistableWave f φ c) : UniformContinuous φ := by
  obtain ⟨_, hφd, _, _, _, _, hbot, htop⟩ := isPosInvadingBistableWave_iff.mp hφ
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_
  obtain ⟨A₀, hA₀⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 1 (half_pos hε)))
  let A : ℝ := min A₀ 0; let B : ℝ := max B₀ 0
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (A - 1) (B + 1))
      hφd.continuous.continuousOn) ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, fun z₁ z₂ hz ↦ ?_⟩
  have hz_1 : |z₁ - z₂| < 1 := by simpa [Real.dist_eq] using hz.trans_le (min_le_right _ _)
  by_cases hleft : z₁ ≤ A ∧ z₂ ≤ A
  · calc dist (φ z₁) (φ z₂) ≤ dist (φ z₁) 0 + dist (φ z₂) 0 := by
          simpa [dist_comm (0 : ℝ)] using dist_triangle (φ z₁) 0 (φ z₂)
      _ < ε / 2 + ε / 2 := add_lt_add (hA₀ z₁ (hleft.1.trans (min_le_left _ _)))
          (hA₀ z₂ (hleft.2.trans (min_le_left _ _)))
      _ = ε := add_halves ε
  · by_cases hright : B ≤ z₁ ∧ B ≤ z₂
    · calc dist (φ z₁) (φ z₂) ≤ dist (φ z₁) 1 + dist (φ z₂) 1 := by
            simpa [dist_comm (1 : ℝ)] using dist_triangle (φ z₁) 1 (φ z₂)
        _ < ε / 2 + ε / 2 := add_lt_add (hB₀ z₁ ((le_max_left _ _).trans hright.1))
            (hB₀ z₂ ((le_max_left _ _).trans hright.2))
        _ = ε := add_halves ε
    · have hAB : A ≤ B := (min_le_right A₀ 0).trans (le_max_right B₀ 0)
      have hz₁_mem : z₁ ∈ Icc (A - 1) (B + 1) := by
        constructor <;> by_contra! hlt
        · exact hleft ⟨by linarith, by linarith [(abs_lt.mp hz_1).1]⟩
        · exact hright ⟨by linarith, by linarith [(abs_lt.mp hz_1).2]⟩
      have hz₂_mem : z₂ ∈ Icc (A - 1) (B + 1) := by
        constructor <;> by_contra! hlt
        · exact hleft ⟨by linarith [(abs_lt.mp hz_1).2], by linarith⟩
        · exact hright ⟨by linarith [(abs_lt.mp hz_1).1], by linarith⟩
      exact hδ₁ z₁ hz₁_mem z₂ hz₂_mem (hz.trans_le (min_le_left _ _))

private def axialShift (φ ξ r : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  φ (axialCoord x + ξ t) + r t

private lemma hasDerivAt_time_axialShift {φ ξ r : ℝ → ℝ} {t : ℝ}
    (hφ : Differentiable ℝ φ) (hξ : DifferentiableAt ℝ ξ t) (hr : DifferentiableAt ℝ r t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ axialShift φ ξ r s x)
      (deriv φ (axialCoord x + ξ t) * deriv ξ t + deriv r t) t :=
  ((hφ (axialCoord x + ξ t)).hasDerivAt.comp t
    (by simpa using hξ.hasDerivAt.const_add (axialCoord x))).add hr.hasDerivAt

private lemma fderiv_axialShift (hn : 0 < n) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (ξ r : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (axialShift φ ξ r t) x =
      deriv φ (axialCoord x + ξ t) • (EuclideanSpace.proj (𝕜 := ℝ) ⟨0, hn⟩) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ L y + ξ t) L x := by
    simpa using (L.hasFDerivAt (x := x)).add_const (ξ t)
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (L y + ξ t) + r t)
      (deriv φ (L x + ξ t) • L) x := by
    simpa using ((hφ (L x + ξ t)).hasDerivAt.comp_hasFDerivAt x hinner).add_const (r t)
  rw [show axialShift (n := n) φ ξ r t = fun y ↦ φ (L y + ξ t) + r t from
    funext fun y ↦ by simp [axialShift, L, hn], hcomp.fderiv]; simp [L, hn]

private lemma gradient_axialShift (hn : 0 < n) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (ξ r : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (axialShift φ ξ r t) x =
      deriv φ (axialCoord x + ξ t) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_axialShift hn hφ ξ r t x,
    inner_smul_left, EuclideanSpace.inner_single_left]; simp

private lemma inner_grad_cylLiftNormal_axialShift (hn : 0 < n) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (ξ r : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ν' : EuclideanSpace ℝ (Fin (n - 1))) :
    inner ℝ (gradient (axialShift φ ξ r t) x) (cylLiftNormal ν') = 0 := by
  rw [gradient_axialShift hn hφ ξ r t x, inner_smul_left, EuclideanSpace.inner_single_left]
  have h0 : (cylLiftNormal ν') ⟨0, hn⟩ = 0 := by
    rw [← axialCoord_of_pos hn, axialCoord_cylLiftNormal]
  simp [h0]

private lemma deriv_add_stationaryDriftOp_axialShift (hn : 0 < n)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ ξ r : ℝ → ℝ} {t : ℝ}
    (hφ : Differentiable ℝ φ) (hdφ : Differentiable ℝ (deriv φ))
    (hξ : DifferentiableAt ℝ ξ t) (hr : DifferentiableAt ℝ r t) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ axialShift φ ξ r s x) t + stationaryDriftOp k (axialShift φ ξ r t) x =
      deriv φ (axialCoord x + ξ t) * deriv ξ t + deriv r t -
        deriv (deriv φ) (axialCoord x + ξ t) +
        axialCoord (k x) * deriv φ (axialCoord x + ξ t) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ L y + ξ t) L x := by
    simpa using (L.hasFDerivAt (x := x)).add_const (ξ t)
  have h2 : HasFDerivAt (fderiv ℝ (axialShift φ ξ r t))
      ((deriv (deriv φ) (L x + ξ t) • L).smulRight L) x := by
    rw [show fderiv ℝ (axialShift φ ξ r t) = fun y ↦ deriv φ (L y + ξ t) • L from
      funext fun y ↦ by simpa [L, hn] using fderiv_axialShift hn hφ ξ r t y]
    exact ((hdφ (L x + ξ t)).hasDerivAt.comp_hasFDerivAt x hinner).smul_const L
  have hlap : Laplacian.laplacian (axialShift φ ξ r t) x =
      deriv (deriv φ) (axialCoord x + ξ t) := by
    rw [← sum_diag_hessianMatrix_eq_laplacian]
    have hterm : ∀ i : Fin n, hessianMatrix (axialShift φ ξ r t) x i i =
        if i = ⟨0, hn⟩ then deriv (deriv φ) (axialCoord x + ξ t) else 0 := fun i ↦ by
      rw [hessianMatrix_apply, h2.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp [L, hn]
      · simp [L, hi, Ne.symm hi]
    simp_rw [hterm]; simp
  have hdrift : inner ℝ (k x) (gradient (axialShift φ ξ r t) x) =
      axialCoord (k x) * deriv φ (axialCoord x + ξ t) := by
    rw [gradient_axialShift hn hφ ξ r t x, inner_smul_right, EuclideanSpace.inner_single_right]
    simp [hn, mul_comm]
  rw [(hasDerivAt_time_axialShift hφ hξ hr x).deriv, stationaryDriftOp_apply, hlap, hdrift]; ring

private lemma radiatesFromWaveAtBot_axialShift
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) {φ ξ r : ℝ → ℝ} {c : ℝ}
    (hφ_uc : UniformContinuous φ) (hξ : Tendsto (fun t ↦ ξ t - c * t) atBot (𝓝 0))
    (hr : Tendsto r atBot (𝓝 0)) : RadiatesFromWaveAtBot Ω φ c (axialShift φ ξ r) := by
  refine radiatesFromWaveAtBot_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hφ_uc (ε / 2) (half_pos hε)
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp (hξ.eventually (Metric.ball_mem_nhds 0 hδ_pos))
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp (hr.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  refine ⟨min T₁ T₂, fun t ht x _ ↦ ?_⟩
  have hφ_lt : |φ (axialCoord x + ξ t) - φ (axialCoord x + c * t)| < ε / 2 := by
    simpa [Real.dist_eq] using hδ (show dist (axialCoord x + ξ t) (axialCoord x + c * t) < δ by
      simpa [Real.dist_eq] using hT₁ t (ht.trans (min_le_left _ _)))
  have hr_lt : |r t| < ε / 2 := by simpa [Real.dist_eq] using hT₂ t (ht.trans (min_le_right _ _))
  have htri : |axialShift φ ξ r t x - φ (axialCoord x + c * t)| ≤
      |φ (axialCoord x + ξ t) - φ (axialCoord x + c * t)| + |r t| := by
    simpa [axialShift, add_sub_right_comm] using
      abs_add_le (φ (axialCoord x + ξ t) - φ (axialCoord x + c * t)) (r t)
  linarith

private lemma axialShift_regularity (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin (n - 1))))
    {φ ξ r : ℝ → ℝ} (hφ_c2 : ContDiff ℝ 2 φ) (hξ : Differentiable ℝ ξ) (hr : Differentiable ℝ r) :
    ContinuousOn (Function.uncurry (axialShift (n := n) φ ξ r)) (univ ×ˢ closure (cylDomain Ω)) ∧
    (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ axialShift φ ξ r s x) t) ∧
    (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (axialShift φ ξ r t) x) ∧
    (∀ t : ℝ, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (axialShift φ ξ r t) x) := by
  have hc2 : ∀ t : ℝ, ContDiff ℝ 2 (axialShift (n := n) φ ξ r t) := fun t ↦ by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
    rw [show axialShift (n := n) φ ξ r t = fun y ↦ φ (L y + ξ t) + r t from
      funext fun y ↦ by simp [axialShift, L, hn]]
    exact (hφ_c2.comp (L.contDiff.add contDiff_const)).add contDiff_const
  exact ⟨((hφ_c2.continuous.comp ((continuous_axialCoord.comp continuous_snd).add
      (hξ.continuous.comp continuous_fst))).add (hr.continuous.comp continuous_fst)).continuousOn,
    fun t x _ ↦ (hasDerivAt_time_axialShift (hφ_c2.differentiable (by decide))
      (hξ t) (hr t) x).differentiableAt,
    fun t x _ ↦ ((hc2 t).of_le one_le_two).contDiffAt, fun t x _ ↦ (hc2 t).contDiffAt⟩

private lemma differentiable_deriv_of_contDiff_two {φ : ℝ → ℝ} (hφ_c2 : ContDiff ℝ 2 φ) :
    Differentiable ℝ (deriv φ) :=
  (contDiff_succ_iff_deriv.mp (hφ_c2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) φ)).2.2.differentiable
    one_ne_zero

private lemma cylEmpty_of_not_pos {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hn : ¬ 0 < n) :
    cylDomain Ω = ∅ ∧ cylLateralBoundary Ω = ∅ :=
  ⟨by ext x; simp [hn], by ext x; simp [hn]⟩

/-- For any positively invading bistable wave `(φ, c)` of a reaction `f` continuous on `[0, 1]`
and any drift `k` with vanishing axial component on `cylDomain Ω`, `planarCylWave φ c` is a
classical entire cylindrical solution on `ℝ × D(Ω)`. -/
theorem isEntireCylSol_planarCylWave {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f φ : ℝ → ℝ} {c : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hφ : IsPosInvadingBistableWave f φ c)
    (hk : ∀ x ∈ cylDomain Ω, axialCoord (k x) = 0) :
    IsEntireCylSol Ω k f (planarCylWave φ c) := by
  rw [show planarCylWave (n := n) φ c = axialShift φ (fun t ↦ c * t) (fun _ ↦ 0) from
    funext₂ fun t x ↦ by simp [planarCylWave_apply, axialShift]]
  obtain ⟨_, hφd, hdφd, hode, _, _, _, _⟩ := isPosInvadingBistableWave_iff.mp hφ
  have hξd : Differentiable ℝ (fun t : ℝ ↦ c * t) := fun t ↦
    ((hasDerivAt_id t).const_mul c).differentiableAt
  by_cases hn : 0 < n
  · obtain ⟨hcont, hdt, hc1, hc2⟩ := axialShift_regularity hn Ω
      (contDiff_two_of_isPosInvadingBistableWave hf_cont hφ) hξd (differentiable_const 0)
    refine isEntireCylSol_iff.mpr ⟨hcont, hdt, hc1, hc2, fun t x hx ↦ ?_,
      fun t x _ ν' _ ↦ inner_grad_cylLiftNormal_axialShift hn hφd _ _ t x ν'⟩
    have hdξ : deriv (fun s : ℝ ↦ c * s) t = c := by simp
    rw [deriv_add_stationaryDriftOp_axialShift hn hφd hdφd (hξd t) (differentiableAt_const 0) x,
      hk x hx, deriv_const, hdξ]
    dsimp only [axialShift]; simp only [add_zero]; linarith [hode (axialCoord x + c * t)]
  · obtain ⟨h1, h2⟩ := cylEmpty_of_not_pos (Ω := Ω) hn
    refine isEntireCylSol_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2]

/-- `planarCylWave φ c` radiates from `(φ, c)` as `t → -∞` on `closure (cylDomain Ω)`. -/
theorem radiatesFromWaveAtBot_planarCylWave (Ω : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (φ : ℝ → ℝ) (c : ℝ) : RadiatesFromWaveAtBot Ω φ c (planarCylWave φ c) :=
  radiatesFromWaveAtBot_iff.mpr fun ε hε ↦ ⟨0, fun t _ x _ ↦ by simp [hε]⟩

/-- `planarCylWave φ c` converges as `t → +∞` to the unshifted wave `(φ, c, 0)`. -/
theorem convergesToShiftedWaveAtTop_planarCylWave (Ω : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (φ : ℝ → ℝ) (c : ℝ) : ConvergesToShiftedWaveAtTop Ω φ c 0 (planarCylWave φ c) :=
  convergesToShiftedWaveAtTop_iff.mpr fun ε hε ↦ ⟨0, fun t _ x _ ↦ by simp [hε]⟩

/-- General 1D axial sub-barrier lifting: if `φ ∈ C²(ℝ)` with `φ ≤ 1` and `ξ_sub, q_sub` are
differentiable with `q_sub ≥ 0`, the 1D subsolution differential inequality on
`{φ(x₁ + ξ_sub t) - q_sub t > 0}` lifts `axialSubBarrier` to `IsPositiveLocusCylSubsol`. -/
theorem isPositiveLocusCylSubsol_axialSubBarrier {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f φ ξ_sub q_sub : ℝ → ℝ}
    (hφ_c2 : ContDiff ℝ 2 φ) (hφ_le1 : ∀ z : ℝ, φ z ≤ 1)
    (hξ : Differentiable ℝ ξ_sub) (hq : Differentiable ℝ q_sub) (hq_nonneg : ∀ t : ℝ, 0 ≤ q_sub t)
    (hpde : ∀ t : ℝ, ∀ x ∈ cylDomain Ω, 0 < φ (axialCoord x + ξ_sub t) - q_sub t →
      deriv φ (axialCoord x + ξ_sub t) * deriv ξ_sub t - deriv q_sub t -
        deriv (deriv φ) (axialCoord x + ξ_sub t) +
        axialCoord (k x) * deriv φ (axialCoord x + ξ_sub t) ≤
        f (φ (axialCoord x + ξ_sub t) - q_sub t)) :
    IsPositiveLocusCylSubsol Ω k f (axialSubBarrier φ ξ_sub q_sub) := by
  rw [show axialSubBarrier (n := n) φ ξ_sub q_sub = axialShift φ ξ_sub (-q_sub) from
    funext₂ fun s y ↦ sub_eq_add_neg _ _]
  have hφ_diff : Differentiable ℝ φ := hφ_c2.differentiable (by decide)
  by_cases hn : 0 < n
  · obtain ⟨hcont, hdt, hc1, hc2⟩ := axialShift_regularity hn Ω hφ_c2 hξ hq.neg
    refine isPositiveLocusCylSubsol_iff.mpr ⟨hcont, hdt, hc1, hc2, fun t x _ ↦ by
        dsimp only [axialShift, Pi.neg_apply]
        linarith [hφ_le1 (axialCoord x + ξ_sub t), hq_nonneg t], fun t x hx hpos ↦ ?_,
      fun t x _ _ ν' _ ↦ (inner_grad_cylLiftNormal_axialShift hn hφ_diff _ _ t x ν').symm.le⟩
    rw [deriv_add_stationaryDriftOp_axialShift hn hφ_diff
        (differentiable_deriv_of_contDiff_two hφ_c2) (hξ t) (hq t).neg x,
      (hq t).hasDerivAt.neg.deriv]
    dsimp only [axialShift, Pi.neg_apply] at hpos ⊢; simp_rw [← sub_eq_add_neg] at hpos ⊢
    linarith [hpde t x hx hpos]
  · obtain ⟨h1, h2⟩ := cylEmpty_of_not_pos (Ω := Ω) hn
    refine isPositiveLocusCylSubsol_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2]

/-- General 1D axial super-barrier lifting: if `φ ∈ C²(ℝ)` with `0 ≤ φ` and `ξ_sup, q_sup` are
differentiable with `q_sup ≥ 0`, the 1D supersolution differential inequality on
`{φ(x₁ + ξ_sup t) + q_sup t < 1}` lifts `axialSuperBarrier` to `IsSubUnitLocusCylSupersol`. -/
theorem isSubUnitLocusCylSupersol_axialSuperBarrier {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f φ ξ_sup q_sup : ℝ → ℝ}
    (hφ_c2 : ContDiff ℝ 2 φ) (hφ_nonneg : ∀ z : ℝ, 0 ≤ φ z)
    (hξ : Differentiable ℝ ξ_sup) (hq : Differentiable ℝ q_sup) (hq_nonneg : ∀ t : ℝ, 0 ≤ q_sup t)
    (hpde : ∀ t : ℝ, ∀ x ∈ cylDomain Ω, φ (axialCoord x + ξ_sup t) + q_sup t < 1 →
      f (φ (axialCoord x + ξ_sup t) + q_sup t) ≤
        deriv φ (axialCoord x + ξ_sup t) * deriv ξ_sup t + deriv q_sup t -
          deriv (deriv φ) (axialCoord x + ξ_sup t) +
          axialCoord (k x) * deriv φ (axialCoord x + ξ_sup t)) :
    IsSubUnitLocusCylSupersol Ω k f (axialSuperBarrier φ ξ_sup q_sup) := by
  have heq : axialSuperBarrier (n := n) φ ξ_sup q_sup = axialShift φ ξ_sup q_sup := rfl
  have hφ_diff : Differentiable ℝ φ := hφ_c2.differentiable (by decide)
  rw [heq]; by_cases hn : 0 < n
  · obtain ⟨hcont, hdt, hc1, hc2⟩ := axialShift_regularity hn Ω hφ_c2 hξ hq
    refine isSubUnitLocusCylSupersol_iff.mpr
      ⟨hcont, hdt, hc1, hc2, fun t x _ ↦ add_nonneg (hφ_nonneg _) (hq_nonneg t),
        fun t x hx hlt1 ↦ ?_,
        fun t x _ _ ν' _ ↦ (inner_grad_cylLiftNormal_axialShift hn hφ_diff _ _ t x ν').le⟩
    rw [deriv_add_stationaryDriftOp_axialShift hn hφ_diff
      (differentiable_deriv_of_contDiff_two hφ_c2) (hξ t) (hq t) x]
    exact hpde t x hx hlt1
  · obtain ⟨h1, h2⟩ := cylEmpty_of_not_pos (Ω := Ω) hn
    refine isSubUnitLocusCylSupersol_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2]

/-- Backward asymptotic domination of `axialSubBarrier` by `(φ, c)` as `t → -∞`. -/
theorem asymptoticallyDominatedByWave_axialSubBarrier
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) {φ ξ_sub q_sub : ℝ → ℝ} {c : ℝ}
    (hφ_uc : UniformContinuous φ) (hξ : Tendsto (fun t ↦ ξ_sub t - c * t) atBot (𝓝 0))
    (hq : Tendsto q_sub atBot (𝓝 0)) :
    AsymptoticallyDominatedByWave Ω φ c (axialSubBarrier φ ξ_sub q_sub) := by
  rw [show axialSubBarrier (n := n) φ ξ_sub q_sub = axialShift φ ξ_sub (fun t ↦ -q_sub t) from
    funext₂ fun s y ↦ sub_eq_add_neg _ _]
  exact asymptoticallyDominatedByWave_of_radiatesFromWaveAtBot
    (radiatesFromWaveAtBot_axialShift Ω hφ_uc hξ (by simpa using hq.neg))

/-- Backward asymptotic dominance over `(φ, c)` by `axialSuperBarrier` as `t → -∞`. -/
theorem asymptoticallyDominatesWave_axialSuperBarrier
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) {φ ξ_sup q_sup : ℝ → ℝ} {c : ℝ}
    (hφ_uc : UniformContinuous φ) (hξ : Tendsto (fun t ↦ ξ_sup t - c * t) atBot (𝓝 0))
    (hq : Tendsto q_sup atBot (𝓝 0)) :
    AsymptoticallyDominatesWave Ω φ c (axialSuperBarrier φ ξ_sup q_sup) :=
  asymptoticallyDominatesWave_of_radiatesFromWaveAtBot
    (radiatesFromWaveAtBot_axialShift Ω hφ_uc hξ hq)
end AxialBarriersAndPlanarWaves

/-! ### Piecewise right-cap extension by `1` -/
section RightCapExtension
variable {n : ℕ}

/-- Piecewise right-cap extension equal to `w_inf x` for `axialCoord x ≤ a` and `1` for
`a < axialCoord x`. -/
def extendRightByOne (a : ℝ) (w_inf : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := if axialCoord x ≤ a then w_inf x else 1

/-- Definitional equation for `extendRightByOne`. -/
theorem extendRightByOne_def (a : ℝ) (w_inf : EuclideanSpace ℝ (Fin n) → ℝ) :
    extendRightByOne a w_inf = fun x ↦ if axialCoord x ≤ a then w_inf x else 1 := by
  ext x; rw [extendRightByOne]

/-- Pointwise evaluation formula for `extendRightByOne a w_inf x`. -/
@[simp, grind =] theorem extendRightByOne_apply (a : ℝ) (w_inf : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    extendRightByOne a w_inf x = if axialCoord x ≤ a then w_inf x else 1 := by rw [extendRightByOne]

/-- Evaluation of `extendRightByOne` on `{axialCoord x ≤ a}`. -/
theorem extendRightByOne_of_le {a : ℝ} (w_inf : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : axialCoord x ≤ a) :
    extendRightByOne a w_inf x = w_inf x := by rw [extendRightByOne_apply]; simp [hx]

/-- Evaluation of `extendRightByOne` on `{a < axialCoord x}`. -/
theorem extendRightByOne_of_gt {a : ℝ} (w_inf : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : a < axialCoord x) :
    extendRightByOne a w_inf x = 1 := by rw [extendRightByOne_apply]; simp [not_le.mpr hx]

/-- `extendRightByOne` preserves confinement to `[0, 1]` on `closure (cylDomain Ω)`. -/
theorem extendRightByOne_mem_Icc {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {a : ℝ}
    {w_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ∀ x ∈ closure (cylDomain Ω), axialCoord x ≤ a → w_inf x ∈ Icc 0 1) :
    ∀ x ∈ closure (cylDomain Ω), extendRightByOne a w_inf x ∈ Icc 0 1 := fun x hx ↦ by
  by_cases hxa : axialCoord x ≤ a
  · rw [extendRightByOne_of_le w_inf hxa]; exact hb x hx hxa
  · push Not at hxa; rw [extendRightByOne_of_gt w_inf hxa]; exact ⟨zero_le_one, le_rfl⟩

/-- Extending a classical stationary cylindrical solution `w_inf` on `Iio a` with cap value `1`
at `axialCoord x = a` and upper bound `w_inf ≤ 1` by `1` for `a < axialCoord x` yields an
admissible `a`-interface stationary supersolution whenever `f 1 ≤ 0`. -/
theorem isInterfaceStationarySupersol_extendRightByOne
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {a : ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ} (hf1 : f 1 ≤ 0)
    {w_inf : EuclideanSpace ℝ (Fin n) → ℝ} (hsol : IsStationaryCylSol Ω (Iio a) k f w_inf)
    (hcont : ContinuousOn w_inf
      {x : EuclideanSpace ℝ (Fin n) | x ∈ closure (cylDomain Ω) ∧ axialCoord x ≤ a})
    (hdiff_cap : ∀ x ∈ cylDomain Ω, axialCoord x = a → DifferentiableAt ℝ w_inf x)
    (hle1 : ∀ x ∈ closure (cylDomain Ω), axialCoord x ≤ a → w_inf x ≤ 1)
    (hcap1 : ∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_inf x = 1) :
    IsInterfaceStationarySupersol Ω a k f (extendRightByOne a w_inf) := by
  obtain ⟨hc2, hc1, hpde, hbc⟩ := isStationaryCylSol_iff.mp hsol
  have hev_lt : ∀ {z : EuclideanSpace ℝ (Fin n)}, axialCoord z < a →
      extendRightByOne a w_inf =ᶠ[𝓝 z] w_inf := fun hz ↦ by
    filter_upwards [(isOpen_lt continuous_axialCoord continuous_const).mem_nhds hz] with y hy
    exact extendRightByOne_of_le w_inf hy.le
  have hev_gt : ∀ {z : EuclideanSpace ℝ (Fin n)}, a < axialCoord z →
      extendRightByOne a w_inf =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := fun hz ↦ by
    filter_upwards [(isOpen_lt continuous_const continuous_axialCoord).mem_nhds hz] with y hy
    exact extendRightByOne_of_gt w_inf hy
  have hgrad_lt : ∀ {z}, axialCoord z < a →
      gradient (extendRightByOne a w_inf) z = gradient w_inf z :=
    fun hz ↦ by simp [gradient, (hev_lt hz).fderiv_eq]
  have hgrad_gt : ∀ {z}, a < axialCoord z →
      gradient (extendRightByOne a w_inf) z = 0 :=
    fun hz ↦ by simp [gradient, (hev_gt hz).fderiv_eq]
  refine isInterfaceStationarySupersol_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; by_cases hlt : axialCoord x < a
    · have hnhd : {z : EuclideanSpace ℝ (Fin n) | axialCoord z < a} ∈ 𝓝 x :=
        (isOpen_lt continuous_axialCoord continuous_const).mem_nhds hlt
      have hcw := (hcont x ⟨hx, hlt.le⟩).mono
        (show {z | axialCoord z < a} ∩ closure (cylDomain Ω) ⊆
          {z | z ∈ closure (cylDomain Ω) ∧ axialCoord z ≤ a} from fun z hz ↦ ⟨hz.2, hz.1.le⟩)
      have hcw' : ContinuousWithinAt w_inf (closure (cylDomain Ω)) x := by
        rwa [ContinuousWithinAt, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hnhd)] at hcw
      exact hcw'.congr_of_eventuallyEq ((hev_lt hlt).filter_mono nhdsWithin_le_nhds)
        (extendRightByOne_of_le w_inf hlt.le)
    · push Not at hlt; rcases lt_or_eq_of_le hlt with hgt | heq
      · exact continuousWithinAt_const.congr_of_eventuallyEq
          ((hev_gt hgt).filter_mono nhdsWithin_le_nhds) (extendRightByOne_of_gt w_inf hgt)
      · rw [Metric.continuousWithinAt_iff]; intro ε hε; have hax : axialCoord x = a := heq.symm
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont x ⟨hx, hax.le⟩) ε hε
        refine ⟨δ, hδ_pos, fun z hz_cl hz_dist ↦ ?_⟩
        rw [extendRightByOne_of_le w_inf hax.le, hcap1 x hx hax]
        by_cases hza : axialCoord z ≤ a
        · rw [extendRightByOne_of_le w_inf hza]
          simpa [hcap1 x hx hax] using hδ ⟨hz_cl, hza⟩ hz_dist
        · push Not at hza; rw [extendRightByOne_of_gt w_inf hza, dist_self]; exact hε
  · refine isStationaryCylSupersol_iff.mpr
      ⟨fun x hx ↦ (hc2 x hx).congr_of_eventuallyEq (hev_lt (mem_cylSlice_iff.mp hx).2),
        fun x hx ↦ (hc1 x hx).congr_of_eventuallyEq (hev_lt (mem_cylLateralSlice_iff.mp hx).2),
        fun x hx ↦ ?_, fun x hx ν' hν' ↦ ?_⟩
    · have hlt : axialCoord x < a := (mem_cylSlice_iff.mp hx).2
      rw [extendRightByOne_of_le w_inf hlt.le, stationaryDriftOp_apply,
        (InnerProductSpace.laplacian_congr_nhds (hev_lt hlt)).self_of_nhds,
        hgrad_lt hlt, ← stationaryDriftOp_apply, hpde x hx]
    · rw [hgrad_lt (mem_cylLateralSlice_iff.mp hx).2, hbc x hx ν' hν']
  · refine isStationaryCylSupersol_iff.mpr
      ⟨fun x hx ↦ contDiffAt_const.congr_of_eventuallyEq (hev_gt (mem_cylSlice_iff.mp hx).2),
        fun x hx ↦
          contDiffAt_const.congr_of_eventuallyEq (hev_gt (mem_cylLateralSlice_iff.mp hx).2),
        fun x hx ↦ ?_,
        fun x hx _ _ ↦ by rw [hgrad_gt (mem_cylLateralSlice_iff.mp hx).2, inner_zero_left]⟩
    have hgt : a < axialCoord x := (mem_cylSlice_iff.mp hx).2
    have hlap : Laplacian.laplacian (extendRightByOne a w_inf) x = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds (hev_gt hgt)).self_of_nhds,
        InnerProductSpace.laplacian_const]; rfl
    rw [extendRightByOne_of_gt w_inf hgt, stationaryDriftOp_apply, hlap, hgrad_gt hgt]
    simpa using hf1
  · intro x hx hax; have hn : 0 < n := (mem_cylDomain_iff.mp hx).1
    have hray0 : x + cylCoordInsert (n := n) 0 0 = x := by simp
    have hlin : HasDerivAt (fun s : ℝ ↦ x + cylCoordInsert 0 s) (cylCoordInsert 0 1) 0 := by
      rw [show (fun s : ℝ ↦ x + cylCoordInsert (n := n) 0 s) =
          fun s : ℝ ↦ x + s • EuclideanSpace.single ⟨0, hn⟩ 1 from
        funext fun s ↦ by rw [cylCoordInsert_zero_left hn], cylCoordInsert_zero_left hn, one_smul]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))).const_add x
    have hw_ray : HasDerivAt (fun s : ℝ ↦ w_inf (x + cylCoordInsert 0 s))
        ((fderiv ℝ w_inf x) (cylCoordInsert 0 1)) 0 := by
      have hf : HasFDerivAt w_inf (fderiv ℝ w_inf x) ((fun s : ℝ ↦ x + cylCoordInsert 0 s) 0) := by
        dsimp only; rw [hray0]; exact (hdiff_cap x hx hax).hasFDerivAt
      exact hf.comp_hasDerivAt 0 hlin
    have hax_shift : ∀ s : ℝ, axialCoord (x + cylCoordInsert 0 s) = a + s := fun s ↦ by
      rw [axialCoord_add, axialCoord_cylCoordInsert hn, hax]
    have h0_eq : extendRightByOne a w_inf (x + cylCoordInsert 0 0) = 1 := by
      rw [hray0, extendRightByOne_of_le w_inf hax.le, hcap1 x (subset_closure hx) hax]
    refine ⟨(fderiv ℝ w_inf x) (cylCoordInsert 0 1), 0,
      hw_ray.hasDerivWithinAt.congr
        (fun s hs ↦ extendRightByOne_of_le w_inf (by linarith [hax_shift s, mem_Iic.mp hs]))
        (by rw [hray0, extendRightByOne_of_le w_inf hax.le]),
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).congr (fun s hs ↦ ?_) h0_eq, ?_⟩
    · rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
      · exact h0_eq
      · exact extendRightByOne_of_gt w_inf (by linarith [hax_shift s])
    · have h_neg_ray : Tendsto (fun s : ℝ ↦ s) (𝓝[<] (0 : ℝ)) (𝓝[{y : ℝ | y ≠ 0}] 0) :=
        nhdsWithin_mono (0 : ℝ) fun s (hs : s < 0) ↦ ne_of_lt hs
      refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hw_ray).comp h_neg_ray)
        (eventually_nhdsWithin_of_forall fun s (hs : s < 0) ↦ ?_)
      simp only [Function.comp_apply, slope_def_field, hray0, hcap1 x (subset_closure hx) hax]
      have hmem_cl : x + cylCoordInsert 0 s ∈ closure (cylDomain Ω) := by
        rw [closure_cylDomain hn, mem_preimage, cylCrossProj_add,
          cylCrossProj_cylCoordInsert hn, add_zero]
        exact subset_closure (mem_cylDomain_iff.mp hx).2
      exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (hle1 _ hmem_cl (by linarith [hax_shift s]))) (by linarith)

/-- Any nonnegative profile equal to `1` on `{axialCoord x ≥ a}` asymptotically dominates every
positively invading bistable wave `(φ, c)` as `t → -∞` on `closure (cylDomain Ω)`. -/
theorem asymptoticallyDominatesWave_extendRightByOne
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {a : ℝ} {f φ : ℝ → ℝ} {c : ℝ}
    (hφ : IsPosInvadingBistableWave f φ c) {w_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hnonneg : ∀ x ∈ closure (cylDomain Ω), axialCoord x ≤ a → 0 ≤ w_inf x)
    (hcap1 : ∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_inf x = 1) :
    AsymptoticallyDominatesWave Ω φ c (fun _ x ↦ extendRightByOne a w_inf x) := by
  obtain ⟨hc_pos, _, _, _, hmem, _, hlim, _⟩ := isPosInvadingBistableWave_iff.mp hφ
  refine asymptoticallyDominatesWave_iff.mpr fun ε hε ↦ ?_
  obtain ⟨Z_ε, hZ_ε⟩ := eventually_atBot.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨(Z_ε - a) / c, fun t ht x hx ↦ ?_⟩
  by_cases hxa : axialCoord x ≤ a
  · rw [extendRightByOne_of_le w_inf hxa]; rcases eq_or_lt_of_le hxa with heq | hlt
    · rw [hcap1 x hx heq]; linarith [(hmem (axialCoord x + c * t)).2]
    · have hct : c * t ≤ Z_ε - a := (le_div_iff₀' hc_pos).mp ht
      linarith [hZ_ε (axialCoord x + c * t) (by linarith), hnonneg x hx hxa]
  · push Not at hxa
    rw [extendRightByOne_of_gt w_inf hxa]; linarith [(hmem (axialCoord x + c * t)).2]
end RightCapExtension

/-! ### Nontrivial positive and negative witnesses -/
section CylindricalWitnesses
private lemma integral_cubic_unit (a : ℝ) :
    ∫ s in (0 : ℝ)..1, s * (1 - s) * (s - a) = 1 / 12 - a / 6 := by
  have hprim : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -x ^ 4 / 4 + (1 + a) * x ^ 3 / 3 - a * x ^ 2 / 2)
        (u * (1 - u) * (u - a)) u := fun u _ ↦
    ((((((hasDerivAt_id' u).pow 4).neg).div_const 4).add
      ((((hasDerivAt_id' u).pow 3).const_mul (1 + a)).div_const 3)).sub
      ((((hasDerivAt_id' u).pow 2).const_mul a).div_const 2)).congr_deriv (by ring)
  have hcont : Continuous (fun u : ℝ ↦ u * (1 - u) * (u - a)) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).mul
      (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable 0 1)]; ring

/-- Positive nontrivial witness: `u ↦ u * (1 - u) * (u - 1 / 4)` satisfies
`IsAdmissibleInvadingBistable` at `θ = 1 / 4`. -/
theorem isAdmissibleInvadingBistable_cubic_quarter :
    IsAdmissibleInvadingBistable (fun u : ℝ ↦ u * (1 - u) * (u - 1 / 4)) (1 / 4) := by
  let f : ℝ → ℝ := fun u ↦ u * (1 - u) * (u - 1 / 4)
  have hf_c2 : ContDiff ℝ 2 f :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul (contDiff_id.sub contDiff_const)
  have hderiv : ∀ u : ℝ, HasDerivAt f ((1 - 2 * u) * (u - 1 / 4) + u * (1 - u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * u) u :=
      ((hasDerivAt_id' u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u))).congr_deriv
        (by simp; ring)
    exact (h1.mul ((hasDerivAt_id' u).sub_const (1 / 4 : ℝ))).congr_deriv (by ring)
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine isAdmissibleInvadingBistable_iff.mpr
    ⟨by norm_num, by norm_num, hf_c2.contDiffOn, by norm_num, by norm_num,
      by rw [(hderiv 0).hasDerivWithinAt.derivWithin (hud 0 ⟨le_rfl, zero_le_one⟩)]; norm_num,
      by rw [(hderiv 1).hasDerivWithinAt.derivWithin (hud 1 ⟨zero_le_one, le_rfl⟩)]; norm_num,
      fun u hu ↦ mul_neg_of_pos_of_neg (mul_pos hu.1 (by linarith [hu.2])) (by linarith [hu.2]),
      fun u hu ↦ mul_pos (mul_pos (by linarith [hu.1]) (by linarith [hu.2])) (by linarith [hu.1]),
      by rw [integral_cubic_unit]; norm_num⟩

/-- Negative nontrivial witness: `u ↦ u * (1 - u) * (u - 3 / 4)` fails
`IsAdmissibleInvadingBistable` at `θ = 3 / 4`. -/
theorem not_isAdmissibleInvadingBistable_cubic_threeQuarters :
    ¬ IsAdmissibleInvadingBistable (fun u : ℝ ↦ u * (1 - u) * (u - 3 / 4)) (3 / 4) := by
  intro h; have hint := (isAdmissibleInvadingBistable_iff.mp h).2.2.2.2.2.2.2.2.2
  rw [integral_cubic_unit] at hint; norm_num at hint

/-- Positive nontrivial witness: the zero drift field satisfies `HasLocalizedCylDrift` on `ℝ²`. -/
theorem hasLocalizedCylDrift_zero_fin2 :
    HasLocalizedCylDrift (n := 2) (openCrossInterval (-1) 1) 0 1 :=
  hasLocalizedCylDrift_iff.mpr ⟨zero_lt_one, contDiff_const, fun _ _ _ ↦ rfl⟩

/-- Negative nontrivial witness: a constant nonzero drift field fails `HasLocalizedCylDrift`. -/
theorem not_hasLocalizedCylDrift_const_nonzero_fin2 (x₀ : ℝ) :
    ¬ HasLocalizedCylDrift (n := 2) (openCrossInterval (-1) 1)
      (fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1) x₀ := by
  intro h; obtain ⟨_, _, hsupp⟩ := hasLocalizedCylDrift_iff.mp h
  have h0 := hsupp (cylCoordInsert 0 1) (subset_closure (mem_cylDomain_iff.mpr ⟨zero_lt_two, by
      rw [cylCrossProj_cylCoordInsert zero_lt_two, mem_openCrossInterval_iff]; norm_num⟩))
    (Or.inr (by rw [axialCoord_cylCoordInsert zero_lt_two]; norm_num))
  exact (fun heq ↦ by have := congrFun (congrArg WithLp.ofLp heq) 0; simp at this) h0

/-- Positive nontrivial witness: the exponential super-barrier `exp(axialCoord x + 2 * t)`
satisfies `IsSubUnitLocusCylSupersol` on `ℝ²` over `openCrossInterval (-1) 1`. -/
theorem isSubUnitLocusCylSupersol_expSuperBarrier_fin2 :
    IsSubUnitLocusCylSupersol (n := 2) (openCrossInterval (-1) 1) 0
      (fun u : ℝ ↦ u * (1 - u) * (u - 1 / 4))
      (axialSuperBarrier Real.exp (fun t ↦ 2 * t) (fun _ ↦ 0)) := by
  refine isSubUnitLocusCylSupersol_axialSuperBarrier Real.contDiff_exp
    (fun z ↦ (Real.exp_pos z).le)
    (fun t ↦ ((hasDerivAt_id t).const_mul 2).differentiableAt)
    (differentiable_const 0) (fun _ ↦ le_rfl) fun t x _ _ ↦ ?_
  have hξ_d : deriv (fun s : ℝ ↦ 2 * s) t = 2 := by simp
  rw [Real.deriv_exp, Real.deriv_exp, hξ_d, deriv_const, Pi.zero_apply,
    axialCoord_zero, zero_mul, add_zero]
  set w : ℝ := Real.exp (axialCoord x + 2 * t)
  have hw_pos : 0 < w := Real.exp_pos _; nlinarith [sq_nonneg (w - 5 / 8)]

/-- Negative nontrivial witness: the constant function `2` fails `IsPositiveLocusCylSubsol`
on `ℝ²` over `openCrossInterval (-1) 1` because it violates `u ≤ 1` at `cylCoordInsert 0 0`. -/
theorem not_isPositiveLocusCylSubsol_const_two_fin2 :
    ¬ IsPositiveLocusCylSubsol (n := 2) (openCrossInterval (-1) 1) 0
      (fun u : ℝ ↦ u * (1 - u) * (u - 1 / 4)) (fun _ _ ↦ 2) := by
  intro h
  have hle := (isPositiveLocusCylSubsol_iff.mp h).2.2.2.2.1 0 (cylCoordInsert 0 0)
    (subset_closure (mem_cylDomain_iff.mpr ⟨zero_lt_two, by
      rw [cylCrossProj_cylCoordInsert zero_lt_two, mem_openCrossInterval_iff]; norm_num⟩))
  norm_num at hle

/-- Negative nontrivial witness: the constant function `-1` fails `IsSubUnitLocusCylSupersol`
on `ℝ²` over `openCrossInterval (-1) 1` because it violates `0 ≤ u` at `cylCoordInsert 0 0`. -/
theorem not_isSubUnitLocusCylSupersol_const_negOne_fin2 :
    ¬ IsSubUnitLocusCylSupersol (n := 2) (openCrossInterval (-1) 1) 0
      (fun u : ℝ ↦ u * (1 - u) * (u - 1 / 4)) (fun _ _ ↦ -1) := by
  intro h
  have hge := (isSubUnitLocusCylSupersol_iff.mp h).2.2.2.2.1 0 (cylCoordInsert 0 0)
    (subset_closure (mem_cylDomain_iff.mpr ⟨zero_lt_two, by
      rw [cylCrossProj_cylCoordInsert zero_lt_two, mem_openCrossInterval_iff]; norm_num⟩))
  norm_num at hge
end CylindricalWitnesses

end TauCeti.PDE

end

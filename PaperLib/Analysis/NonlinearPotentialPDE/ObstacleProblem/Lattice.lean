module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import PaperLib.Analysis.PDE.EllipticParabolic.ObstacleVariational

import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Weak `p`-Supersolution Properties, Nonlinear Balayage, and Infimum Lattice Closure

This module proves that homogeneous Stampacchia `p`-obstacle solutions are weak `p`-supersolutions
and satisfy the least weak `p`-supersolution (nonlinear balayage) principle, obstacle monotonicity,
constant-shift invariance, and `L^∞` nonexpansive stability. Using a smooth convex regularization
of `(·)⁺` and test-function nonlinear partition-of-unity multipliers, it also proves unconditional
binary and finite-infimum lattice closure of weak `p`-supersolutions (`1 < p < ∞`) on arbitrary
open sets `Ω ⊆ E`. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.IsWeakPObstacleSol.isWeakPSupersolution`,
  `PaperLib.PDE.ae_le_of_isWeakPObstacleSol_zero_of_isWeakPSupersolution`,
  `PaperLib.PDE.eq_of_least_isWeakPSupersolution`: weak `p`-supersolution property and least
  weak `p`-supersolution (nonlinear balayage) characterization.
* `PaperLib.PDE.ae_le_of_isWeakPObstacleSol_zero`,
  `PaperLib.PDE.isWeakPObstacleSol_zero_add_const`,
  `PaperLib.PDE.ae_abs_sub_le_of_isWeakPObstacleSol_zero`: monotonicity in `(ψ, g)`, constant-shift
  invariance, and `L^∞` nonexpansive stability.
* `PaperLib.PDE.IsWeakPSupersolution.inf`, `PaperLib.PDE.IsWeakPSupersolution.finset_inf'`:
  unconditional binary and finite-infimum lattice closure of weak `p`-supersolutions on arbitrary
  open sets.

## References

* J. Heinonen, T. Kilpeläinen, and O. Martio, *Nonlinear Potential Theory of Degenerate Elliptic
  Equations*, Oxford Mathematical Monographs, Oxford University Press, 1993.
* T. Kilpeläinen and J. Malý, *The Wiener test and potential estimates for quasilinear elliptic
  equations*, Acta Math. 172 (1994), 137–161.
* P. Lindqvist, *Notes on the Stationary p-Laplace Equation*, SpringerBriefs in Mathematics,
  Springer, 2019.
* P. Tolksdorf, *Regularity for a more general class of quasilinear elliptic equations*, J.
  Differential Equations 51 (1984), 126–150.
-/

namespace PaperLib.PDE

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

public section
noncomputable section

/-! ### Supersolution property, least-supersolution principle, comparison, and lattice closure -/

section SupersolutionAndLattice

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every homogeneous (`ℓ = 0`) Stampacchia `p`-obstacle solution is a weak `p`-supersolution on
`Ω`. -/
theorem IsWeakPObstacleSol.isWeakPSupersolution {ψ : E → ℝ} {g u : W1p m Ω p}
    (hu : IsWeakPObstacleSol ψ g 0 u) : IsWeakPSupersolution u := by
  rw [isWeakPSupersolution_iff]
  intro φ hφ_nn
  let v := u + (φ : W1p m Ω p)
  have hv_mem : v ∈ obstacleAdmissibleSet m Ω p ψ g :=
    mem_obstacleAdmissibleSet_iff.mpr
      ⟨(show v - g = (u - g) + (φ : W1p m Ω p) by dsimp [v]; abel) ▸
        Submodule.add_mem _ hu.sub_mem φ.2, by
        filter_upwards [W1p.value_add_ae u (φ : W1p m Ω p), hu.obstacle_le_ae, hφ_nn]
          with x hadd hψ h0
        rw [hadd, Pi.add_apply]; linarith⟩
  simpa [show v - u = (φ : W1p m Ω p) by dsimp [v]; abel] using
    (isWeakPObstacleSol_zero_iff.mp hu).2 v hv_mem

/-- If `η = (u - w)⁺ ∈ W^{1,p}_0(Ω, m)` satisfies `A_p(u, η) ≤ A_p(w, η)` under
`SupportsPPoincare` (`1 < p < ∞`), then `u ≤ w` `m`-almost everywhere on `Ω`. -/
private lemma ae_le_of_pLaplacePairing_posPart_le (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω p C_P) {u w : W1p m Ω p}
    (hη_mem : W1p.posPart hp_top (u - w) ∈ w1p0Submodule m Ω p)
    (hle : pLaplacePairing u (W1p.posPart hp_top (u - w)) ≤
      pLaplacePairing w (W1p.posPart hp_top (u - w))) :
    ∀ᵐ x ∂m.restrict Ω, W1p.value u x ≤ W1p.value w x := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  set η := W1p.posPart hp_top (u - w)
  set S : Set E := {x | 0 < W1p.value (u - w) x}
  set Φ : E → ℝ := S.indicator fun x ↦
    ⟪pLaplaceVec p.toReal (W1p.gradient u x) - pLaplaceVec p.toReal (W1p.gradient w x),
      W1p.gradient u x - W1p.gradient w x⟫_ℝ
  have hgrad_η : ⇑(W1p.gradient η) =ᵐ[m.restrict Ω]
      S.indicator (⇑(W1p.gradient u) - ⇑(W1p.gradient w)) := by
    filter_upwards [W1p.gradient_posPart_ae hp_top (u - w),
      W1p.gradient_sub u w ▸ Lp.coeFn_sub (W1p.gradient u) (W1p.gradient w)] with x hx hgx
    change W1p.gradient (W1p.posPart hp_top (u - w)) x =
      S.indicator (⇑(W1p.gradient u) - ⇑(W1p.gradient w)) x
    rw [hx]; by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, indicator_of_mem hxS]; exact hgx
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxS]
  have hint_u := integrable_inner_pLaplaceVec_gradient hp1 hp_top u η
  have hint_w := integrable_inner_pLaplaceVec_gradient hp1 hp_top w η
  have hΦ_ae : (fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient η x⟫_ℝ -
      ⟪pLaplaceVec p.toReal (W1p.gradient w x), W1p.gradient η x⟫_ℝ) =ᵐ[m.restrict Ω] Φ := by
    filter_upwards [hgrad_η] with x hx
    rw [hx]; by_cases hxS : x ∈ S <;> simp [Φ, hxS, inner_sub_left]
  have hΦ_nonneg : 0 ≤ᵐ[m.restrict Ω] Φ := Eventually.of_forall fun x ↦
    indicator_nonneg (fun _ _ ↦ inner_pLaplaceVec_sub_nonneg hp_gt _ _) x
  have hint_nonpos : ∫ x, Φ x ∂m.restrict Ω ≤ 0 := by
    rw [← integral_congr_ae hΦ_ae, integral_sub hint_u hint_w, ← pLaplacePairing_def,
      ← pLaplacePairing_def]; linarith
  have hΦ_zero : Φ =ᵐ[m.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hΦ_nonneg ((hint_u.sub hint_w).congr hΦ_ae)).mp
      (le_antisymm hint_nonpos (integral_nonneg_of_ae hΦ_nonneg))
  have hgrad_zero_ae : ⇑(W1p.gradient η) =ᵐ[m.restrict Ω] 0 := by
    filter_upwards [hgrad_η, hΦ_zero] with x hx hΦx
    rw [hx]; by_cases hxS : x ∈ S
    · simp only [Φ, indicator_of_mem hxS, Pi.zero_apply] at hΦx
      simp [hxS, sub_eq_zero.mpr ((inner_pLaplaceVec_sub_eq_zero_iff hp_gt).mp hΦx)]
    · simp [hxS]
  have hη_eq0 : η = 0 :=
    hP.eq_zero_of_gradient_eq_zero hη_mem (Lp.eq_zero_iff_ae_eq_zero.mpr hgrad_zero_ae)
  have hval0 : Lp.posPart (W1p.value (u - w)) = 0 := by
    rw [← W1p.value_posPart hp_top (u - w), show W1p.posPart hp_top (u - w) = η from rfl, hη_eq0,
      ← W1p.valueL_apply, map_zero]
  filter_upwards [W1p.value_sub_ae u w, Lp.coeFn_posPart (W1p.value (u - w)),
    Lp.eq_zero_iff_ae_eq_zero.mp hval0] with x hsub_x hpos_x hz_x
  have hle_diff : W1p.value (u - w) x ≤ 0 := (le_max_left _ _).trans_eq (hpos_x.symm.trans hz_x)
  rw [hsub_x, Pi.sub_apply] at hle_diff; linarith

/-- **Least weak `p`-supersolution (nonlinear balayage) principle.** Under `SupportsPPoincare`
(`1 < p < ∞`), if `u` solves the homogeneous `p`-obstacle problem for `(ψ, g)` and
`w ∈ W^{1,p}(Ω, m)` is any weak `p`-supersolution with `ψ ≤ w` `m`-a.e. on `Ω` and
`(g - w)⁺ ∈ W^{1,p}_0(Ω, m)`, then `u ≤ w` `m`-almost everywhere on `Ω`. -/
theorem ae_le_of_isWeakPObstacleSol_zero_of_isWeakPSupersolution (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω p C_P) {ψ : E → ℝ} {g u w : W1p m Ω p}
    (hu : IsWeakPObstacleSol ψ g 0 u) (hw : IsWeakPSupersolution w)
    (hψw : ∀ᵐ x ∂m.restrict Ω, ψ x ≤ W1p.value w x)
    (hgw : W1p.posPart hp_top (g - w) ∈ w1p0Submodule m Ω p) :
    ∀ᵐ x ∂m.restrict Ω, W1p.value u x ≤ W1p.value w x := by
  have hη_mem : W1p.posPart hp_top (u - w) ∈ w1p0Submodule m Ω p :=
    W1p.posPart_sub_mem_w1p0Submodule_of_sub_mem hp_top hu.sub_mem hgw
  let v := W1p.inf hp_top u w
  have hv_mem : v ∈ obstacleAdmissibleSet m Ω p ψ g :=
    mem_obstacleAdmissibleSet_iff.mpr
      ⟨(show v - g = (u - g) - W1p.posPart hp_top (u - w) by
          change W1p.inf hp_top u w - g = _
          rw [W1p.inf_comm hp_top u w, W1p.inf_def]; abel) ▸
        Submodule.sub_mem _ hu.sub_mem hη_mem, by
        filter_upwards [W1p.value_inf_ae hp_top u w, hu.obstacle_le_ae, hψw]
          with x hinf hψu hψw_x
        rw [hinf]; exact le_min hψu hψw_x⟩
  have htest := (isWeakPObstacleSol_zero_iff.mp hu).2 v hv_mem
  rw [show v - u = -W1p.posPart hp_top (u - w) by
      change W1p.inf hp_top u w - u = _
      rw [W1p.inf_comm hp_top u w, W1p.inf_def]; abel,
    pLaplacePairing_neg_right] at htest
  have hw_ineq := isWeakPSupersolution_iff.mp hw
    ⟨W1p.posPart hp_top (u - w), hη_mem⟩ (value_posPart_nonneg_ae hp_top (u - w))
  exact ae_le_of_pLaplacePairing_posPart_le hp1 hp_top hP hη_mem (by linarith)

/-- **Uniqueness of the least weak `p`-supersolution in `K_{ψ, g}(Ω, m)`:** under
`SupportsPPoincare` (`1 < p < ∞`), if `u` solves the homogeneous `p`-obstacle problem and `u'` is
any weak `p`-supersolution in `K_{ψ, g}(Ω, m)` minorizing every weak `p`-supersolution in
`K_{ψ, g}(Ω, m)` `m`-almost everywhere, then `u' = u`. -/
theorem eq_of_least_isWeakPSupersolution (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {ψ : E → ℝ} {g u u' : W1p m Ω p}
    (hu : IsWeakPObstacleSol ψ g 0 u) (hu'_mem : u' ∈ obstacleAdmissibleSet m Ω p ψ g)
    (hu'_super : IsWeakPSupersolution u')
    (hu'_least : ∀ w ∈ obstacleAdmissibleSet m Ω p ψ g, IsWeakPSupersolution w →
      ∀ᵐ x ∂m.restrict Ω, W1p.value u' x ≤ W1p.value w x) : u' = u := by
  obtain ⟨hu'_sub, hu'_obs⟩ := mem_obstacleAdmissibleSet_iff.mp hu'_mem
  have hgw : W1p.posPart hp_top (g - u') ∈ w1p0Submodule m Ω p := by
    rw [show g - u' = -(u' - g) by abel]
    exact W1p.posPart_mem_w1p0Submodule hp_top (Submodule.neg_mem _ hu'_sub)
  exact W1p.ext_value <| Lp.ext <| by
    filter_upwards [ae_le_of_isWeakPObstacleSol_zero_of_isWeakPSupersolution hp1 hp_top hP hu
      hu'_super hu'_obs hgw,
      hu'_least u hu.mem (IsWeakPObstacleSol.isWeakPSupersolution hu)] with x h1 h2
    exact le_antisymm h2 h1

/-- **Monotonicity of homogeneous `p`-obstacle solutions in `(ψ, g)`** (`1 < p < ∞`) under
`SupportsPPoincare`. -/
theorem ae_le_of_isWeakPObstacleSol_zero (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {ψ₁ ψ₂ : E → ℝ} {g₁ g₂ u₁ u₂ : W1p m Ω p}
    (hψ : ∀ᵐ x ∂m.restrict Ω, ψ₁ x ≤ ψ₂ x)
    (hg : W1p.posPart hp_top (g₁ - g₂) ∈ w1p0Submodule m Ω p)
    (hu₁ : IsWeakPObstacleSol ψ₁ g₁ 0 u₁) (hu₂ : IsWeakPObstacleSol ψ₂ g₂ 0 u₂) :
    ∀ᵐ x ∂m.restrict Ω, W1p.value u₁ x ≤ W1p.value u₂ x := by
  have hg₂u₂ : W1p.posPart hp_top (g₂ - u₂) ∈ w1p0Submodule m Ω p := by
    rw [show g₂ - u₂ = -(u₂ - g₂) by abel]
    exact W1p.posPart_mem_w1p0Submodule hp_top (Submodule.neg_mem _ hu₂.sub_mem)
  exact ae_le_of_isWeakPObstacleSol_zero_of_isWeakPSupersolution hp1 hp_top hP hu₁
    (IsWeakPObstacleSol.isWeakPSupersolution hu₂)
    (by filter_upwards [hψ, hu₂.obstacle_le_ae] with x h1 h2; exact h1.trans h2)
    (W1p.posPart_sub_mem_w1p0Submodule_trans hp_top hg hg₂u₂)

/-- **Constant-shift invariance of homogeneous `p`-obstacle solutions** on domains of finite
`m`-measure (`m(Ω) < ∞`). -/
theorem isWeakPObstacleSol_zero_add_const [IsFiniteMeasure (m.restrict Ω)] {ψ : E → ℝ}
    {g u : W1p m Ω p} (hu : IsWeakPObstacleSol ψ g 0 u) (c : ℝ) :
    IsWeakPObstacleSol (fun x ↦ ψ x + c) (g + W1p.const c) 0 (u + W1p.const c) := by
  rw [isWeakPObstacleSol_zero_iff] at hu ⊢
  obtain ⟨hu_sub, hu_obs⟩ := mem_obstacleAdmissibleSet_iff.mp hu.1
  refine ⟨mem_obstacleAdmissibleSet_iff.mpr
    ⟨by simpa [show u + W1p.const c - (g + W1p.const c) = u - g by abel] using hu_sub,
      by filter_upwards [W1p.value_add_const_ae u c, hu_obs] with x hadd hle; rw [hadd]; linarith⟩,
    fun v hv ↦ ?_⟩
  obtain ⟨hv_sub, hv_obs⟩ := mem_obstacleAdmissibleSet_iff.mp hv
  let w := v + W1p.const (-c)
  have hconst_neg : (W1p.const (-c) : W1p m Ω p) = -W1p.const c := W1p.ext_value <| Lp.ext <| by
    rw [W1p.value_const]
    have hcc : W1p.value (W1p.const c : W1p m Ω p) =ᵐ[m.restrict Ω] Function.const E c :=
      W1p.value_const (mu := m) (Omega := Ω) (p := p) c ▸ Lp.coeFn_const p (m.restrict Ω) c
    filter_upwards [Lp.coeFn_const p (m.restrict Ω) (-c),
      W1p.value_neg_ae (W1p.const c : W1p m Ω p), hcc] with x h1 h2 h3
    rw [h1, h2, Pi.neg_apply, h3]; rfl
  have hw_mem : w ∈ obstacleAdmissibleSet m Ω p ψ g :=
    mem_obstacleAdmissibleSet_iff.mpr
      ⟨(show w - g = v - (g + W1p.const c) by dsimp [w]; rw [hconst_neg]; abel) ▸ hv_sub, by
        filter_upwards [W1p.value_add_const_ae v (-c), hv_obs] with x hadd hle; rw [hadd]; linarith⟩
  rw [show v - (u + W1p.const c) = w - u by dsimp [w]; rw [hconst_neg]; abel,
    pLaplacePairing_def, W1p.gradient_add_const, ← pLaplacePairing_def]
  exact hu.2 w hw_mem

/-- **`L^∞` nonexpansive stability of homogeneous `p`-obstacle solutions** under
`SupportsPPoincare` on domains of finite `m`-measure (`m(Ω) < ∞`, `1 < p < ∞`). -/
theorem ae_abs_sub_le_of_isWeakPObstacleSol_zero [IsFiniteMeasure (m.restrict Ω)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ} (hP : SupportsPPoincare m Ω p C_P)
    {ψ₁ ψ₂ : E → ℝ} {g₁ g₂ u₁ u₂ : W1p m Ω p} {c : ℝ}
    (hψ : ∀ᵐ x ∂m.restrict Ω, |ψ₁ x - ψ₂ x| ≤ c)
    (hg₁₂ : W1p.posPart hp_top (g₁ - g₂ - W1p.const c) ∈ w1p0Submodule m Ω p)
    (hg₂₁ : W1p.posPart hp_top (g₂ - g₁ - W1p.const c) ∈ w1p0Submodule m Ω p)
    (hu₁ : IsWeakPObstacleSol ψ₁ g₁ 0 u₁) (hu₂ : IsWeakPObstacleSol ψ₂ g₂ 0 u₂) :
    ∀ᵐ x ∂m.restrict Ω, |W1p.value u₁ x - W1p.value u₂ x| ≤ c := by
  have h12 := ae_le_of_isWeakPObstacleSol_zero hp1 hp_top hP
    (hψ.mono fun x hx ↦ by linarith [(abs_le.mp hx).2])
    ((show g₁ - (g₂ + W1p.const c) = g₁ - g₂ - W1p.const c by abel) ▸ hg₁₂)
    hu₁ (isWeakPObstacleSol_zero_add_const hu₂ c)
  have h21 := ae_le_of_isWeakPObstacleSol_zero hp1 hp_top hP
    (hψ.mono fun x hx ↦ by linarith [(abs_le.mp hx).1])
    ((show g₂ - (g₁ + W1p.const c) = g₂ - g₁ - W1p.const c by abel) ▸ hg₂₁)
    hu₂ (isWeakPObstacleSol_zero_add_const hu₁ c)
  filter_upwards [h12, h21, W1p.value_add_const_ae u₂ c, W1p.value_add_const_ae u₁ c]
    with x hx12 hx21 ha2 ha1
  rw [ha2] at hx12; rw [ha1] at hx21; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! #### Smooth convex regularization of `(·)⁺` and unconditional infimum closure -/

private def smoothPosPartReg (j : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (((j : ℝ) + 1) * s)

private lemma hasDerivAt_smoothPosPartReg (j : ℕ) (t : ℝ) :
    HasDerivAt (smoothPosPartReg j) (Real.smoothTransition (((j : ℝ) + 1) * t)) t := by
  have hcont : Continuous fun s : ℝ ↦ Real.smoothTransition (((j : ℝ) + 1) * s) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma deriv_smoothPosPartReg (j : ℕ) (t : ℝ) :
    deriv (smoothPosPartReg j) t = Real.smoothTransition (((j : ℝ) + 1) * t) :=
  (hasDerivAt_smoothPosPartReg j t).deriv

private lemma contDiff_smoothPosPartReg (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (smoothPosPartReg j) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothPosPartReg j t).differentiableAt, ?_⟩
  rw [show deriv (smoothPosPartReg j) = fun t ↦ Real.smoothTransition (((j : ℝ) + 1) * t) from
    funext (deriv_smoothPosPartReg j)]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private lemma smoothPosPartReg_of_nonpos (j : ℕ) {t : ℝ} (ht : t ≤ 0) :
    smoothPosPartReg j t = 0 := by
  unfold smoothPosPartReg; rw [intervalIntegral.integral_of_ge ht]
  have h0 : EqOn (fun s : ℝ ↦ Real.smoothTransition (((j : ℝ) + 1) * s)) 0 (Ioc t 0) :=
    fun s hs ↦ Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.2)
  simp [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h0]

private lemma smoothPosPartReg_nonneg (j : ℕ) (t : ℝ) : 0 ≤ smoothPosPartReg j t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothPosPartReg_of_nonpos j ht]
  · exact intervalIntegral.integral_nonneg ht.le fun _ _ ↦ Real.smoothTransition.nonneg _

private lemma smoothPosPartReg_le_posPart (j : ℕ) (t : ℝ) : smoothPosPartReg j t ≤ max t 0 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothPosPartReg_of_nonpos j ht, max_eq_right ht]
  · rw [max_eq_left ht.le]; unfold smoothPosPartReg
    have hcont : Continuous fun s : ℝ ↦ Real.smoothTransition (((j : ℝ) + 1) * s) :=
      Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)
    exact (intervalIntegral.integral_mono_on ht.le (hcont.intervalIntegrable 0 t)
      intervalIntegrable_const fun _ _ ↦ Real.smoothTransition.le_one _).trans_eq (by simp)

private lemma sub_one_div_le_smoothPosPartReg (j : ℕ) (t : ℝ) :
    t - 1 / ((j : ℝ) + 1) ≤ smoothPosPartReg j t := by
  set a := 1 / ((j : ℝ) + 1)
  rcases le_or_gt t a with hta | hta
  · linarith [smoothPosPartReg_nonneg j t]
  · unfold smoothPosPartReg
    have hcont : Continuous fun s : ℝ ↦ Real.smoothTransition (((j : ℝ) + 1) * s) :=
      Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a t)]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..a, Real.smoothTransition (((j : ℝ) + 1) * s) :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ Real.smoothTransition.nonneg _
    have heq : EqOn (fun s : ℝ ↦ Real.smoothTransition (((j : ℝ) + 1) * s)) 1 (uIcc a t) := by
      intro s hs; rw [uIcc_of_le hta.le] at hs
      refine Real.smoothTransition.one_of_one_le ?_
      calc (1 : ℝ) = ((j : ℝ) + 1) * a := by dsimp [a]; field_simp
        _ ≤ ((j : ℝ) + 1) * s := mul_le_mul_of_nonneg_left hs.1 (by positivity)
    have h2 : ∫ s in a..t, Real.smoothTransition (((j : ℝ) + 1) * s) = t - a := by
      rw [intervalIntegral.integral_congr heq]; simp
    linarith

private lemma tendsto_smoothPosPartReg (t : ℝ) :
    Tendsto (fun j : ℕ ↦ smoothPosPartReg j t) atTop (𝓝 (max t 0)) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [smoothPosPartReg_of_nonpos _ ht, max_eq_right ht]
  · rw [max_eq_left ht.le]
    have hsub : Tendsto (fun j : ℕ ↦ t - 1 / ((j : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds
      (fun j ↦ sub_one_div_le_smoothPosPartReg j t)
      fun j ↦ (smoothPosPartReg_le_posPart j t).trans_eq (max_eq_left ht.le)

private lemma tendsto_smoothTransition_nat_mul {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j : ℕ ↦ Real.smoothTransition (((j : ℝ) + 1) * t)) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun j hj ↦
    Real.smoothTransition.one_of_one_le ?_
  exact ((div_lt_iff₀ ht).mp (hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hj))).le

private lemma tendsto_deriv_smoothPosPartReg (t : ℝ) :
    Tendsto (fun j : ℕ ↦ deriv (smoothPosPartReg j) t) atTop
      (𝓝 (if 0 < t then (1 : ℝ) else 0)) := by
  simp_rw [deriv_smoothPosPartReg]
  by_cases ht : 0 < t
  · rw [ite_eq_left ht]; exact tendsto_smoothTransition_nat_mul ht
  · rw [ite_eq_right ht]
    exact tendsto_const_nhds.congr fun j ↦ (Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp ht))).symm

private lemma exists_nonneg_testFunction_tendsto_posPart
    (m : Measure E) [m.IsAddHaarMeasure] (hp_top : p ≠ ∞) (ψ : 𝓓(Ω, ℝ)) :
    ∃ Φ : ℕ → 𝓓(Ω, ℝ), (∀ j x, 0 ≤ Φ j x) ∧
      Tendsto (fun j ↦ W1p.ofTestFunctionₗ m Ω p (Φ j)) atTop
        (𝓝 (W1p.posPart hp_top (W1p.ofTestFunctionₗ m Ω p ψ))) := by
  let Φ : ℕ → 𝓓(Ω, ℝ) := fun j ↦
    ⟨fun x ↦ smoothPosPartReg j (ψ x), (contDiff_smoothPosPartReg j).comp ψ.contDiff,
      ψ.hasCompactSupport.comp_left (smoothPosPartReg_of_nonpos j le_rfl),
      (tsupport_comp_subset (smoothPosPartReg_of_nonpos j le_rfl) ψ).trans ψ.tsupport_subset⟩
  refine ⟨Φ, fun j x ↦ smoothPosPartReg_nonneg j (ψ x), ?_⟩
  set u := W1p.ofTestFunctionₗ m Ω p ψ
  set u_pos := W1p.posPart hp_top u
  rw [W1p.tendsto_iff_value_gradient, Lp.tendsto_Lp_iff_tendsto_eLpNorm',
    Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine ⟨?_, ?_⟩
  · refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hp_top
      (Eventually.of_forall fun _ ↦ (Lp.memLp _).aestronglyMeasurable) (Lp.memLp (W1p.value u))
      (Eventually.of_forall fun j ↦ ?_) ?_
    · filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) (Φ j),
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) ψ,
        W1p.value_posPart hp_top u ▸ Lp.coeFn_posPart (W1p.value u)] with x hΦx hψx hupx
      dsimp only [u_pos, Pi.sub_apply]
      rw [hΦx, hupx, hψx, ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm,
        Real.norm_eq_abs, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      change |smoothPosPartReg j (ψ x) - max (ψ x) 0| ≤ |ψ x|
      rcases le_or_gt (ψ x) 0 with hneg | hpos
      · rw [smoothPosPartReg_of_nonpos j hneg, max_eq_right hneg, sub_self, abs_zero]
        exact abs_nonneg _
      · have h0 := smoothPosPartReg_nonneg j (ψ x)
        have hle : smoothPosPartReg j (ψ x) ≤ ψ x :=
          (smoothPosPartReg_le_posPart j (ψ x)).trans_eq (max_eq_left hpos.le)
        rw [max_eq_left hpos.le, abs_of_nonpos (by linarith), abs_of_pos hpos]; linarith
    · filter_upwards [ae_all_iff.mpr fun j ↦
          W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) (Φ j),
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) ψ,
        W1p.value_posPart hp_top u ▸ Lp.coeFn_posPart (W1p.value u)] with x hΦx hψx hupx
      dsimp only [u_pos]; rw [hupx, hψx]
      exact (tendsto_smoothPosPartReg (ψ x)).congr fun j ↦ (hΦx j).symm
  · have hgrad_Φ_ae : ∀ j, ⇑(W1p.gradient (W1p.ofTestFunctionₗ m Ω p (Φ j))) =ᵐ[m.restrict Ω]
        fun x ↦ deriv (smoothPosPartReg j) (ψ x) • ∇ (ψ : E → ℝ) x := fun j ↦ by
      have hgΦ : ⇑(W1p.gradient (W1p.ofTestFunctionₗ m Ω p (Φ j))) =ᵐ[m.restrict Ω]
          ∇ ((Φ j : 𝓓(Ω, ℝ)) : E → ℝ) := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := Ω) p (Φ j)
      filter_upwards [hgΦ] with x hx
      rw [hx]
      have hd1 : HasFDerivAt (fun y : E ↦ smoothPosPartReg j (ψ y))
          (deriv (smoothPosPartReg j) (ψ x) • fderiv ℝ (ψ : E → ℝ) x) x := by
        rw [deriv_smoothPosPartReg]
        exact (hasDerivAt_smoothPosPartReg j (ψ x)).comp_hasFDerivAt x
          ((ψ.contDiff.differentiable (by simp)) x).hasFDerivAt
      refine (hasGradientAt_iff_hasFDerivAt.mpr (hd1.congr_fderiv ?_)).gradient
      ext y
      rw [InnerProductSpace.toDual_apply_apply, smul_apply,
        real_inner_smul_left, inner_gradient_left]
      simp
    have hgψ : ⇑(W1p.gradient u) =ᵐ[m.restrict Ω] ∇ (ψ : E → ℝ) := by
      dsimp only [u]; rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := Ω) p ψ
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hp_top
      (Eventually.of_forall fun _ ↦ (Lp.memLp _).aestronglyMeasurable)
      (Lp.memLp (W1p.gradient u)) (Eventually.of_forall fun j ↦ ?_) ?_
    · filter_upwards [hgrad_Φ_ae j, W1p.gradient_posPart_ae hp_top u,
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) ψ, hgψ]
        with x hΦg hupg hψv hψg
      dsimp only [u_pos, Pi.sub_apply]
      rw [hΦg, hupg, ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
      have h0 : 0 ≤ deriv (smoothPosPartReg j) (ψ x) := by
        rw [deriv_smoothPosPartReg]; exact Real.smoothTransition.nonneg _
      have h1 : deriv (smoothPosPartReg j) (ψ x) ≤ 1 := by
        rw [deriv_smoothPosPartReg]; exact Real.smoothTransition.le_one _
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx : 0 < W1p.value u x
      · rw [indicator_of_mem hx, hψg,
          show deriv (smoothPosPartReg j) (ψ x) • ∇ (ψ : E → ℝ) x - ∇ (ψ : E → ℝ) x =
            (deriv (smoothPosPartReg j) (ψ x) - 1) • ∇ (ψ : E → ℝ) x by
            rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      · have hd0 : deriv (smoothPosPartReg j) (ψ x) = 0 := by
          rw [deriv_smoothPosPartReg]
          exact Real.smoothTransition.zero_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hψv ▸ not_lt.mp hx))
        rw [indicator_of_notMem hx, hd0, zero_smul, sub_zero, norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_all_iff.mpr hgrad_Φ_ae, W1p.gradient_posPart_ae hp_top u,
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) ψ, hgψ]
        with x hΦg hupg hψv hψg
      refine (Tendsto.congr (fun j ↦ (hΦg j).symm)) ?_
      dsimp only [u_pos]; rw [hupg]
      by_cases hx : 0 < W1p.value u x
      · rw [indicator_of_mem hx, hψg, ← one_smul ℝ (∇ (ψ : E → ℝ) x)]
        have hx' : 0 < ψ x := hψv ▸ hx
        simpa [ite_eq_left hx'] using
          (tendsto_deriv_smoothPosPartReg (ψ x)).smul_const (∇ (ψ : E → ℝ) x)
      · rw [indicator_of_notMem hx, ← zero_smul ℝ (∇ (ψ : E → ℝ) x)]
        have hx' : ¬ 0 < ψ x := hψv ▸ hx
        simpa [ite_eq_right hx'] using
          (tendsto_deriv_smoothPosPartReg (ψ x)).smul_const (∇ (ψ : E → ℝ) x)

private lemma exists_nnnorm_deriv_smoothTransition_le :
    ∃ C : ℝ≥0, ∀ s : ℝ, ‖deriv Real.smoothTransition s‖₊ ≤ C := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (contDiff_one_iff_deriv.mp (Real.smoothTransition.contDiff (n := (1 : ℕ)))).2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Icc 0 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨M.toNNReal, fun s ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0]
  rcases lt_or_ge s 0 with hs0 | hs0
  · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs0] with _ hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [hev.deriv_eq, deriv_const, norm_zero]; exact hM0
  · rcases le_or_gt s 1 with hs1 | hs1
    · exact hM s ⟨hs0, hs1⟩
    · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs1] with _ hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [hev.deriv_eq, deriv_const, norm_zero]; exact hM0

private lemma nonneg_pLaplacePairing_inf_of_testFunction (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {w₁ w₂ : W1p m Ω p} (hw₁ : IsWeakPSupersolution w₁)
    (hw₂ : IsWeakPSupersolution w₂) (φ : 𝓓(Ω, ℝ)) (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ pLaplacePairing (W1p.inf hp_top w₁ w₂) (W1p.ofTestFunctionₗ m Ω p φ) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  let θ : ℕ → ℝ → ℝ := fun k t ↦ Real.smoothTransition (((k : ℝ) + 1) * t)
  have hθ_cd : ∀ k, ContDiff ℝ 1 (θ k) := fun k ↦
    (Real.smoothTransition.contDiff (n := (1 : ℕ))).comp (contDiff_const.mul contDiff_id)
  have hθ_deriv : ∀ k t, deriv (θ k) t =
      ((k : ℝ) + 1) * deriv Real.smoothTransition (((k : ℝ) + 1) * t) := fun k t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ ((k : ℝ) + 1) * s) ((k : ℝ) + 1) t := by
      simpa using (hasDerivAt_id t).const_mul ((k : ℝ) + 1)
    have hd_st : DifferentiableAt ℝ Real.smoothTransition (((k : ℝ) + 1) * t) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero) _
    exact (hd_st.hasDerivAt.comp t hd1).deriv.trans (mul_comm _ _)
  obtain ⟨C_χ, hC_χ⟩ := exists_nnnorm_deriv_smoothTransition_le
  have hθ_deriv_nn : ∀ k t, 0 ≤ deriv (θ k) t := fun k t ↦ by
    rw [hθ_deriv]; exact mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
  have hθ_bdd : ∀ k, ∃ N : ℝ≥0, ∀ t, ‖deriv (θ k) t‖₊ ≤ N := fun k ↦
    ⟨((k : ℝ≥0) + 1) * C_χ, fun t ↦ by
      rw [hθ_deriv, nnNorm_mul]
      have hk_eq : ‖((k : ℝ) + 1)‖₊ = (k : ℝ≥0) + 1 := by
        ext; simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      rw [hk_eq]; exact mul_le_mul_of_nonneg_left (hC_χ _) zero_le⟩
  let Φ_sob := W1p.ofTestFunctionₗ m Ω p φ
  have hgrad_Φ : ⇑(W1p.gradient Φ_sob) =ᵐ[m.restrict Ω] ∇ (φ : E → ℝ) := by
    dsimp only [Φ_sob]; rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := Ω) p φ
  have hpair_int : ∀ w : W1p m Ω p, Integrable (fun x ↦
      ⟪pLaplaceVec p.toReal (W1p.gradient w x), ∇ (φ : E → ℝ) x⟫_ℝ) (m.restrict Ω) := fun w ↦
    (integrable_inner_pLaplaceVec_gradient hp1 hp_top w Φ_sob).congr
      (hgrad_Φ.mono fun x hx ↦ by dsimp only; rw [hx])
  set F : ℕ → E → ℝ := fun k x ↦
    ⟪θ k (W1p.value (w₂ - w₁) x) • pLaplaceVec p.toReal (W1p.gradient w₁ x) +
      (1 - θ k (W1p.value (w₂ - w₁) x)) • pLaplaceVec p.toReal (W1p.gradient w₂ x),
      ∇ (φ : E → ℝ) x⟫_ℝ
  have hF_int : ∀ k, Integrable (F k) (m.restrict Ω) := fun k ↦ by
    have hθ_m : AEStronglyMeasurable (fun x ↦ θ k (W1p.value (w₂ - w₁) x)) (m.restrict Ω) :=
      (hθ_cd k).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    have hi1 : Integrable (fun x ↦ θ k (W1p.value (w₂ - w₁) x) *
        ⟪pLaplaceVec p.toReal (W1p.gradient w₁ x), ∇ (φ : E → ℝ) x⟫_ℝ) (m.restrict Ω) :=
      (hpair_int w₁).bdd_mul hθ_m (c := 1) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)
    have hi2 : Integrable (fun x ↦ (1 - θ k (W1p.value (w₂ - w₁) x)) *
        ⟪pLaplaceVec p.toReal (W1p.gradient w₂ x), ∇ (φ : E → ℝ) x⟫_ℝ) (m.restrict Ω) :=
      (hpair_int w₂).bdd_mul (aestronglyMeasurable_const.sub hθ_m) (c := 1)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
          linarith [Real.smoothTransition.nonneg (((k : ℝ) + 1) * W1p.value (w₂ - w₁) x)])
    refine (hi1.add hi2).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply, F]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hk_ineq : ∀ k : ℕ, 0 ≤ ∫ x, F k x ∂m.restrict Ω := fun k ↦ by
    obtain ⟨N, hN⟩ := hθ_bdd k
    let G₂ : ℝ → ℝ := fun t ↦ 1 - θ k t
    have hG₂_cd : ContDiff ℝ 1 G₂ := contDiff_const.sub (hθ_cd k)
    have hG₂_bdd : ∀ t, ‖deriv G₂ t‖₊ ≤ N := fun t ↦ by
      change ‖deriv (fun s ↦ 1 - θ k s) t‖₊ ≤ N; rw [deriv_const_sub, nnNorm_neg]; exact hN t
    let η₁ : W1p0 m Ω p := ⟨W1p.testFunctionSMulComp hp_top φ (hθ_cd k) hN (w₂ - w₁),
      W1p.testFunctionSMulComp_mem_w1p0Submodule hp_top φ (hθ_cd k) hN (w₂ - w₁)⟩
    let η₂ : W1p0 m Ω p := ⟨W1p.testFunctionSMulComp hp_top φ hG₂_cd hG₂_bdd (w₂ - w₁),
      W1p.testFunctionSMulComp_mem_w1p0Submodule hp_top φ hG₂_cd hG₂_bdd (w₂ - w₁)⟩
    have hη₁_nn := (W1p.value_testFunctionSMulComp_ae hp_top φ (hθ_cd k) hN (w₂ - w₁)).mono
      fun x hx ↦ hx ▸ mul_nonneg (hφ x) (Real.smoothTransition.nonneg _)
    have hη₂_nn := (W1p.value_testFunctionSMulComp_ae hp_top φ hG₂_cd hG₂_bdd (w₂ - w₁)).mono
      fun x hx ↦ hx ▸ mul_nonneg (hφ x) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    have hsum_nn := add_nonneg (isWeakPSupersolution_iff.mp hw₁ η₁ hη₁_nn)
      (isWeakPSupersolution_iff.mp hw₂ η₂ hη₂_nn)
    have hint1 := integrable_inner_pLaplaceVec_gradient hp1 hp_top w₁ (η₁ : W1p m Ω p)
    have hint2 := integrable_inner_pLaplaceVec_gradient hp1 hp_top w₂ (η₂ : W1p m Ω p)
    rw [pLaplacePairing_def, pLaplacePairing_def, ← integral_add hint1 hint2] at hsum_nn
    refine hsum_nn.trans (integral_mono_ae (hint1.add hint2) (hF_int k) ?_)
    filter_upwards [W1p.gradient_testFunctionSMulComp_ae hp_top φ (hθ_cd k) hN (w₂ - w₁),
      W1p.gradient_testFunctionSMulComp_ae hp_top φ hG₂_cd hG₂_bdd (w₂ - w₁),
      W1p.gradient_sub w₂ w₁ ▸ Lp.coeFn_sub (W1p.gradient w₂) (W1p.gradient w₁)]
      with x hg1 hg2 hgw
    change ⟪pLaplaceVec p.toReal (W1p.gradient w₁ x),
        W1p.gradient (W1p.testFunctionSMulComp hp_top φ (hθ_cd k) hN (w₂ - w₁)) x⟫_ℝ +
      ⟪pLaplaceVec p.toReal (W1p.gradient w₂ x),
        W1p.gradient (W1p.testFunctionSMulComp hp_top φ hG₂_cd hG₂_bdd (w₂ - w₁)) x⟫_ℝ ≤ F k x
    have hderiv_G₂ : deriv G₂ (W1p.value (w₂ - w₁) x) = -deriv (θ k) (W1p.value (w₂ - w₁) x) :=
      deriv_const_sub _
    rw [hg1, hg2, hgw, Pi.sub_apply, hderiv_G₂]
    dsimp only [F, G₂]
    have hprod_nn : 0 ≤ (φ x * deriv (θ k) (W1p.value (w₂ - w₁) x)) *
        ⟪pLaplaceVec p.toReal (W1p.gradient w₁ x) - pLaplaceVec p.toReal (W1p.gradient w₂ x),
          W1p.gradient w₁ x - W1p.gradient w₂ x⟫_ℝ :=
      mul_nonneg (mul_nonneg (hφ x) (hθ_deriv_nn k (W1p.value (w₂ - w₁) x)))
        (inner_pLaplaceVec_sub_nonneg hp_gt (W1p.gradient w₁ x) (W1p.gradient w₂ x))
    simp only [mul_neg, neg_smul, inner_add_right, inner_add_left, inner_neg_right,
      real_inner_smul_right, real_inner_smul_left, inner_sub_left, inner_sub_right] at hprod_nn ⊢
    linarith
  let bound : E → ℝ := fun x ↦
    |⟪pLaplaceVec p.toReal (W1p.gradient w₁ x), ∇ (φ : E → ℝ) x⟫_ℝ| +
      |⟪pLaplaceVec p.toReal (W1p.gradient w₂ x), ∇ (φ : E → ℝ) x⟫_ℝ|
  have hF_bound : ∀ k, ∀ᵐ x ∂m.restrict Ω, ‖F k x‖ ≤ bound x := fun k ↦
    Eventually.of_forall fun x ↦ by
      have h0 : 0 ≤ θ k (W1p.value (w₂ - w₁) x) := Real.smoothTransition.nonneg _
      have h1 : θ k (W1p.value (w₂ - w₁) x) ≤ 1 := Real.smoothTransition.le_one _
      dsimp only [F, bound]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h1
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hF_lim : ∀ᵐ x ∂m.restrict Ω, Tendsto (fun k ↦ F k x) atTop
      (𝓝 ⟪pLaplaceVec p.toReal (W1p.gradient (W1p.inf hp_top w₁ w₂) x),
        W1p.gradient Φ_sob x⟫_ℝ) := by
    filter_upwards [W1p.gradient_inf_ae hp_top w₁ w₂,
      W1p.value_sub_ae w₂ w₁, hgrad_Φ] with x hginf hvsub hgφ
    rw [hgφ, hginf]
    rcases lt_trichotomy (W1p.value w₁ x) (W1p.value w₂ x) with hlt | heq | hgt
    · rw [indicator_of_mem hlt, indicator_of_notMem (not_le.mpr hlt), add_zero]
      have hpos : 0 < W1p.value (w₂ - w₁) x := by rw [hvsub, Pi.sub_apply]; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / W1p.value (w₂ - w₁) x)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hθ1 : θ k (W1p.value (w₂ - w₁) x) = 1 := Real.smoothTransition.one_of_one_le
        (((div_lt_iff₀ hpos).mp (hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hk))).le)
      dsimp only [F]; rw [hθ1]; simp
    · rw [indicator_of_notMem (by simp [heq]), indicator_of_mem heq.ge, zero_add]
      have hz : W1p.value (w₂ - w₁) x = 0 := by rw [hvsub, Pi.sub_apply, heq, sub_self]
      refine tendsto_const_nhds.congr fun k ↦ ?_
      have hθ0 : θ k (W1p.value (w₂ - w₁) x) = 0 := by
        dsimp [θ]; rw [hz, mul_zero]; exact Real.smoothTransition.zero_of_nonpos le_rfl
      dsimp only [F]; rw [hθ0]; simp
    · rw [indicator_of_notMem (not_lt.mpr hgt.le), indicator_of_mem hgt.le, zero_add]
      have hneg : W1p.value (w₂ - w₁) x ≤ 0 := by rw [hvsub, Pi.sub_apply]; linarith
      refine tendsto_const_nhds.congr fun k ↦ ?_
      have hθ0 : θ k (W1p.value (w₂ - w₁) x) = 0 :=
        Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
      dsimp only [F]; rw [hθ0]; simp
  have hint_lim : Tendsto (fun k ↦ ∫ x, F k x ∂m.restrict Ω) atTop
      (𝓝 (pLaplacePairing (W1p.inf hp_top w₁ w₂) Φ_sob)) := by
    rw [pLaplacePairing_def]
    exact tendsto_integral_of_dominated_convergence bound
      (fun k ↦ (hF_int k).aestronglyMeasurable) ((hpair_int w₁).abs.add (hpair_int w₂).abs)
      hF_bound hF_lim
  exact ge_of_tendsto' hint_lim hk_ineq

/-- **Unconditional binary infimum lattice closure of weak `p`-supersolutions** (`1 < p < ∞`) on
an arbitrary open set `Ω ⊆ E` (with no `p`-Poincaré or finite-measure hypothesis). -/
theorem IsWeakPSupersolution.inf (hp1 : 1 < p) (hp_top : p ≠ ∞) {w₁ w₂ : W1p m Ω p}
    (hw₁ : IsWeakPSupersolution w₁) (hw₂ : IsWeakPSupersolution w₂) :
    IsWeakPSupersolution (W1p.inf hp_top w₁ w₂) := by
  rw [isWeakPSupersolution_iff]
  set w_inf := W1p.inf hp_top w₁ w₂
  let L := pLaplacePairingL hp1 hp_top w_inf
  have hclosed : IsClosed {z : W1p m Ω p | 0 ≤ L (W1p.posPart hp_top z)} :=
    isClosed_Ici.preimage (L.continuous.comp (W1p.continuous_posPart hp_top))
  have htest : ∀ ψ : 𝓓(Ω, ℝ),
      W1p.ofTestFunctionₗ m Ω p ψ ∈ {z : W1p m Ω p | 0 ≤ L (W1p.posPart hp_top z)} := fun ψ ↦ by
    rw [mem_ofPred_eq]
    obtain ⟨Φ, hΦ_nn, hΦ_lim⟩ := exists_nonneg_testFunction_tendsto_posPart (p := p) m hp_top ψ
    refine ge_of_tendsto' ((L.continuous.tendsto _).comp hΦ_lim) fun j ↦ ?_
    simpa only [Function.comp_def, L, w_inf, pLaplacePairingL_apply] using
      nonneg_pLaplacePairing_inf_of_testFunction hp1 hp_top hw₁ hw₂ (Φ j) (hΦ_nn j)
  intro φ hφ_nn
  have hmem := w1p0Submodule_subset_of_isClosed hclosed htest φ.2
  rw [mem_ofPred_eq, W1p.posPart_eq_self_of_ae_nonneg hp_top hφ_nn] at hmem
  rw [show L (φ : W1p m Ω p) = pLaplacePairing w_inf (φ : W1p m Ω p) from
    pLaplacePairingL_apply hp1 hp_top w_inf (φ : W1p m Ω p)] at hmem
  exact hmem

/-- **Unconditional finite-infimum lattice closure of weak `p`-supersolutions** (`1 < p < ∞`) over
any nonempty finite index set `s : Finset ι` on an arbitrary open set `Ω ⊆ E`. -/
theorem IsWeakPSupersolution.finset_inf' {ι : Type*} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {s : Finset ι} (hs : s.Nonempty) (w : ι → W1p m Ω p)
    (hw : ∀ i ∈ s, IsWeakPSupersolution (w i)) :
    ∃ w_inf : W1p m Ω p, IsWeakPSupersolution w_inf ∧
      ∀ᵐ x ∂m.restrict Ω, W1p.value w_inf x = s.inf' hs fun i ↦ W1p.value (w i) x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨w i, hw i (Finset.mem_singleton_self i), Eventually.of_forall fun _ ↦ by simp⟩
  | cons a t hat hne ih =>
    obtain ⟨w_t, hw_t, hval_t⟩ := ih fun i hi ↦ hw i (Finset.mem_cons_of_mem hi)
    refine ⟨W1p.inf hp_top (w a) w_t,
      IsWeakPSupersolution.inf hp1 hp_top (hw a (Finset.mem_cons_self a t)) hw_t, ?_⟩
    filter_upwards [W1p.value_inf_ae hp_top (w a) w_t, hval_t] with x hinf hx_t
    rw [hinf, hx_t, Finset.inf'_cons hne]

end SupersolutionAndLattice

end

end

end PaperLib.PDE

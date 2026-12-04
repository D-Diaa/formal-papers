module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.PolarLocal

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Elementary Discriminant Order Matching for Generic Polar Frames

Using the local analytic and polynomial helpers in `PolarLocal.lean`, this module proves by
elementary local analytic root splitting (without Rouché's theorem or Puiseux series) that at every
basepoint `x₀ : ℂ`,
`(discPoly P.F₁C C.d).rootMultiplicity x₀` equals
`∑ y₀ ∈ (f x₀).roots.toFinset, polarBranchOrder C P x₀ y₀`,
where `polarBranchOrder` is `2` at ordinary nodes and `(f x₀).rootMultiplicity y₀ - 1` at smooth
points.

## Main declarations

* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.discPoly_rootMultiplicity_eq`:
  exact multiplicity formula for `discPoly P.F₁C C.d` at every `x₀ : ℂ`.
-/

public section

noncomputable section

open Complex Filter Metric MvPolynomial Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization ComplexConjugate Polynomial

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### Local root splitting in the three cases -/

/-- Local root-splitting property at `(x₀, y₀)` with multiplicity `m` and discriminant
exponent `ν`: inside any ball `ball y₀ ε`, for `0 < ‖u - x₀‖ < δ` there is a finset
`S ⊆ ball y₀ ε` of cardinality `m` of roots of `f u` with derivative-product norm
comparable to `‖u - x₀‖ ^ ν`. -/
private def HasLocalRootSplit (C : NodalPlaneCurve) (P : GenericPolarFrame C)
    (x₀ y₀ : ℂ) (m ν : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (δ c₁ c₂ : ℝ), 0 < δ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ u : ℂ, 0 < ‖u - x₀‖ → ‖u - x₀‖ < δ →
        ∃ S : Finset ℂ, S.card = m ∧
          (∀ y ∈ S, y ∈ ball y₀ ε ∧
            ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).eval y = 0) ∧
          c₁ * ‖u - x₀‖ ^ ν ≤ ∏ y ∈ S,
            ‖((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).derivative.eval y‖ ∧
          ∏ y ∈ S,
            ‖((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).derivative.eval y‖ ≤
              c₂ * ‖u - x₀‖ ^ ν

/-- Case 1 & 3: Local root splitting at a smooth affine point `(x₀, y₀)` of `P.F₁C`. -/
private theorem hasLocalRootSplit_smooth {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    {x₀ y₀ : ℂ} (h0 : eval ![x₀, y₀, 1] P.F₁C = 0)
    (hsmooth : ¬ IsSingularPoint P.F₁C ![x₀, y₀, 1]) :
    let m := ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).rootMultiplicity y₀
    HasLocalRootSplit C P x₀ y₀ m (m - 1) := by
  intro m ε hε
  let v₀ : Fin 3 → ℂ := P.MC.1.mulVec ![x₀, y₀, 1]
  have hv₀_ne : v₀ ≠ 0 := by
    intro hzero
    have h1 := congrArg P.MC⁻¹.1.mulVec hzero
    rw [Matrix.mulVec_mulVec, show P.MC⁻¹.1 * P.MC.1 = 1 from P.MC.inv_mul,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have h2 := congr_fun h1 2
    simp at h2
  have hmem_C : Projectivization.mk ℂ v₀ hv₀_ne ∈ C.complexCurveSet := by
    rw [C.mem_complexCurveSet_mk]
    simpa [v₀, P.F₁C_eq, eval_transformPoly] using h0
  have hnot_sing : Projectivization.mk ℂ v₀ hv₀_ne ∉
      _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
    intro hsing
    have h1 := (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF v₀ hv₀_ne).mp hsing
    have h2 : IsSingularPoint P.F₁C ![x₀, y₀, 1] := by
      rw [P.F₁C_eq, isSingularPoint_transformPoly_iff P.MC C.FC, NodalPlaneCurve.FC_eq]
      exact h1
    exact hsmooth h2
  let q : C.SmoothLocus := ⟨Projectivization.mk ℂ v₀ hv₀_ne, hmem_C, hnot_sing⟩
  obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.incl C.branchMap q)
  let w : ℂ → Fin 3 → ℂ := fun z ↦ P.MC⁻¹.1.mulVec (L.γ z)
  have hrel0 : ∃ c : ℂ, c ≠ 0 ∧ w 0 = c • ![x₀, y₀, 1] := by
    have hmk : Projectivization.mk ℂ (L.γ 0) L.hγ0_ne =
        Projectivization.mk ℂ v₀ hv₀_ne := by
      rw [L.hγ0_eq, C.resolve_incl q]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
    have hc_ne : c ≠ 0 := fun h ↦ L.hγ0_ne (by simpa [h] using hc.symm)
    refine ⟨c, hc_ne, ?_⟩
    have h1 : P.MC⁻¹.1.mulVec v₀ = ![x₀, y₀, 1] := by simp [v₀]
    change P.MC⁻¹.1.mulVec (L.γ 0) = c • ![x₀, y₀, 1]
    rw [← hc, Matrix.mulVec_smul, h1]
  obtain ⟨c₀, hc₀_ne, hw0_eq⟩ := hrel0
  have hw2 : w 0 2 ≠ 0 := by simp [hw0_eq, hc₀_ne]
  let x : ℂ → ℂ := fun z ↦ w z 0 / w z 2
  let y : ℂ → ℂ := fun z ↦ w z 1 / w z 2
  have hx0 : x 0 = x₀ := by simp [x, hw0_eq, hc₀_ne]
  have hy0 : y 0 = y₀ := by simp [y, hw0_eq, hc₀_ne]
  have hfact := smooth_affine_x_factorization P L hw2
  dsimp only at hfact
  have hx0' : P.MC⁻¹.1.mulVec (L.γ 0) 0 / P.MC⁻¹.1.mulVec (L.γ 0) 2 = x₀ := hx0
  have hy0' : P.MC⁻¹.1.mulVec (L.γ 0) 1 / P.MC⁻¹.1.mulVec (L.γ 0) 2 = y₀ := hy0
  rw [hx0', hy0'] at hfact
  obtain ⟨hm1, ⟨u_loc, hu_an, hu0, hu_ev⟩, hram⟩ := hfact
  by_cases hm_eq1 : m = 1
  · -- Smooth unramified (`m = 1, ν = 0`): invert `x` near `0`.
    have hw_anal : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ w z k) 0 := fun k ↦ by
      have hrow : (fun z ↦ w z k) = fun z ↦ ∑ j : Fin 3, P.MC⁻¹.1 k j * L.γ z j := by
        ext z; simp [w, Matrix.mulVec, dotProduct]
      rw [hrow]
      exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (L.hγ_anal j)
    have hx_anal : AnalyticAt ℂ x 0 := (hw_anal 0).div (hw_anal 2) hw2
    have hy_anal : AnalyticAt ℂ y 0 := (hw_anal 1).div (hw_anal 2) hw2
    have hx'_ne : deriv x 0 ≠ 0 := by
      have hd_rhs : HasDerivAt (fun z ↦ z * u_loc z) (u_loc 0) 0 := by
        simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul hu_an.differentiableAt.hasDerivAt
      have hd_lhs : HasDerivAt (fun z ↦ x z - x₀) (deriv x 0) 0 :=
        hx_anal.differentiableAt.hasDerivAt.sub_const x₀
      have hev : (fun z ↦ x z - x₀) =ᶠ[𝓝 0] (fun z ↦ z * u_loc z) := by
        filter_upwards [hu_ev] with z hz
        have hmeq :
            ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).rootMultiplicity y₀ = 1 :=
          hm_eq1
        simpa [x, w, hmeq, pow_one] using hz
      rw [hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)]
      exact hu0
    obtain ⟨φ, hφ_an, hφ0, _, hφ_right, _⟩ := analytic_localInverse hx_anal hx'_ne
    rw [hx0] at hφ_an hφ0 hφ_right
    let Y : ℂ → ℂ := fun u ↦ y (φ u)
    have hY_cont : ContinuousAt Y x₀ := by
      have hy' := hy_anal.continuousAt
      rw [← hφ0] at hy'
      exact hy'.comp hφ_an.continuousAt
    have hY0 : Y x₀ = y₀ := by simp [Y, hφ0, hy0]
    have hF₁_ev : ∀ᶠ u in 𝓝 x₀,
        ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).eval (Y u) = 0 := by
      have hzw : ∀ᶠ z in 𝓝 (0 : ℂ), eval ![x z, y z, 1] P.F₁C = 0 := by
        have hw2_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w z 2 ≠ 0 :=
          (hw_anal 2).continuousAt.eventually_ne hw2
        filter_upwards [L.hγ_ev, hw2_ev] with z ⟨_, hne, hres⟩ hw2z
        have hγ0 : eval (L.γ z) C.FC = 0 :=
          (C.mem_complexCurveSet_mk (L.γ z) hne).mp
            (hres ▸ C.resolve_mem_complexCurveSet _)
        have hw0 : eval (w z) P.F₁C = 0 := by
          rw [P.F₁C_eq, eval_transformPoly]
          have hmul : P.MC.1.mulVec (w z) = L.γ z := by
            change P.MC.1.mulVec (P.MC⁻¹.1.mulVec (L.γ z)) = L.γ z
            rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv,
              Matrix.one_mulVec]
          rwa [hmul]
        have hsc : (![x z, y z, 1] : Fin 3 → ℂ) = (w z 2)⁻¹ • w z := by
          ext k; fin_cases k <;> simp [x, y, div_eq_inv_mul, hw2z]
        rw [hsc, isHomogeneous_eval_smul P.F₁C_isHomogeneous, hw0, mul_zero]
      have hpull : ∀ᶠ u in 𝓝 x₀, eval ![x (φ u), y (φ u), 1] P.F₁C = 0 := by
        have hφ_tend : Tendsto φ (𝓝 x₀) (𝓝 0) := by
          simpa [hφ0] using hφ_an.continuousAt.tendsto
        exact hφ_tend.eventually hzw
      filter_upwards [hpull, hφ_right] with u hu hxu
      rw [eval_map_monicBivar]
      have hvec : (![u, Y u, 1] : Fin 3 → ℂ) = ![x (φ u), y (φ u), 1] := by
        ext k; fin_cases k <;> simp [Y, hxu]
      rw [hvec, hu, mul_zero]
    let fx₀ := (monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)
    have hfd_ne : fx₀.derivative.eval y₀ ≠ 0 := by
      obtain ⟨hmon, _⟩ := P.fiber_monic_and_natDegree x₀
      obtain ⟨q₀, hq₀_eq, hq₀_ne⟩ := poly_factor_rootMultiplicity hmon.ne_zero y₀
      rw [show fx₀.rootMultiplicity y₀ = 1 from hm_eq1, pow_one] at hq₀_eq
      intro h0'
      have hd := congrArg (fun r : Polynomial ℂ ↦ r.derivative.eval y₀) hq₀_eq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
        add_zero] at hd
      exact hq₀_ne (hd.symm.trans h0')
    let D : ℂ → ℂ := fun u ↦
      ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).derivative.eval (Y u)
    have hD_cont : ContinuousAt D x₀ := by
      have hDeq : D = fun u ↦
          (eval ![0, 1, 0] P.F₁C)⁻¹ * eval ![u, Y u, 1] (pderiv 1 P.F₁C) := by
        ext u
        change ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).derivative.eval (Y u) = _
        rw [Polynomial.derivative_map]
        exact eval_map_monicBivar_derivative P.F₁C u (Y u)
      rw [hDeq]
      refine continuousAt_const.mul ?_
      have hvec : ContinuousAt (fun u : ℂ ↦ (![u, Y u, 1] : Fin 3 → ℂ)) x₀ :=
        continuousAt_pi.mpr fun k ↦ by
          fin_cases k
          · exact continuousAt_id
          · exact hY_cont
          · exact continuousAt_const
      exact (continuous_eval_mvPolynomial (pderiv 1 P.F₁C)).continuousAt.comp hvec
    have hD0_pos : 0 < ‖D x₀‖ := by
      rw [norm_pos_iff]
      change ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).derivative.eval (Y x₀) ≠ 0
      rw [hY0]
      exact hfd_ne
    have hev_all : ∀ᶠ u in 𝓝 x₀,
        Y u ∈ ball y₀ ε ∧
        ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).eval (Y u) = 0 ∧
        ‖D x₀‖ / 2 ≤ ‖D u‖ ∧ ‖D u‖ ≤ 3 * ‖D x₀‖ / 2 := by
      have h1 : ∀ᶠ u in 𝓝 x₀, Y u ∈ ball y₀ ε :=
        hY_cont.eventually (Metric.isOpen_ball.mem_nhds (by rw [hY0]; exact mem_ball_self hε))
      have h2 : ∀ᶠ u in 𝓝 x₀,
          ‖D x₀‖ / 2 ≤ ‖D u‖ ∧ ‖D u‖ ≤ 3 * ‖D x₀‖ / 2 := by
        have hnear := Metric.continuousAt_iff.mp hD_cont.norm (‖D x₀‖ / 2) (half_pos hD0_pos)
        obtain ⟨r, hr, hball⟩ := hnear
        filter_upwards [Metric.ball_mem_nhds x₀ hr] with u hu
        have hdist := hball hu
        rw [Real.dist_eq, abs_lt] at hdist
        exact ⟨by linarith, by linarith⟩
      exact h1.and (hF₁_ev.and h2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
    refine ⟨δ, ‖D x₀‖ / 2, 3 * ‖D x₀‖ / 2, hδ, half_pos hD0_pos, by positivity,
      fun u _ hu ↦ ?_⟩
    obtain ⟨hYε, hroot, hlo, hhi⟩ := hball (by simpa [dist_eq_norm] using hu)
    refine ⟨{Y u}, by simp [hm_eq1], ?_, ?_, ?_⟩
    · intro y hy; rw [Finset.mem_singleton.mp hy]; exact ⟨hYε, hroot⟩
    · simpa [hm_eq1, D] using hlo
    · simpa [hm_eq1, D] using hhi
  · -- Smooth ramified (`m ≥ 2, ν = m - 1`): construct `m` roots via `g(y)^m = ψ(y) - x₀`.
    have hm1' : 1 ≤ m := hm1
    have hm2 : 2 ≤ m := by omega
    obtain ⟨ψ, h, hψ_an, hh_an, hψ0, hh0, hψ_F₁, hψ_fact⟩ := hram hm2
    have hm_ne_C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let α : ℂ := Complex.exp (Complex.log (h y₀) / (m : ℂ))
    have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
    have hα_pow : α ^ m = h y₀ := by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_ne_C, Complex.exp_log hh0]
    let g : ℂ → ℂ := fun t ↦
      (t - y₀) * α * Complex.exp (Complex.log (h t / h y₀) / (m : ℂ))
    have hdiv_slit : h y₀ / h y₀ ∈ Complex.slitPlane := by
      rw [div_self hh0]; left; norm_num
    have hdiv_an : AnalyticAt ℂ (fun t ↦ h t / h y₀) y₀ := hh_an.div analyticAt_const hh0
    have hlog_an : AnalyticAt ℂ (fun t ↦ Complex.log (h t / h y₀)) y₀ :=
      (analyticAt_clog hdiv_slit).comp (f := fun t ↦ h t / h y₀) hdiv_an
    have hexp_an : AnalyticAt ℂ
        (fun t ↦ Complex.exp (Complex.log (h t / h y₀) / (m : ℂ))) y₀ :=
      (Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (.of_forall fun _ ↦ Complex.differentiableAt_exp)).comp
          (hlog_an.div analyticAt_const hm_ne_C)
    have hg_an : AnalyticAt ℂ g y₀ :=
      ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).mul hexp_an
    have hg0 : g y₀ = 0 := by simp [g]
    have hg_deriv : deriv g y₀ = α := by
      have hd1 : HasDerivAt (fun t ↦ (t - y₀) * α) α y₀ := by
        simpa using ((hasDerivAt_id' y₀).sub_const y₀).mul_const α
      have hval : Complex.exp (Complex.log (h y₀ / h y₀) / (m : ℂ)) = 1 := by
        rw [div_self hh0, Complex.log_one, zero_div, Complex.exp_zero]
      have hd := hd1.fun_mul hexp_an.differentiableAt.hasDerivAt
      simpa [g, hval] using hd.deriv
    have hg_pow : ∀ᶠ t in 𝓝 y₀, (g t) ^ m = ψ t - x₀ := by
      have hh_ne_ev : ∀ᶠ t in 𝓝 y₀, h t ≠ 0 := hh_an.continuousAt.eventually_ne hh0
      filter_upwards [hψ_fact, hh_ne_ev] with t ht hht
      change ψ t - x₀ = (t - y₀) ^ m * h t at ht
      rw [ht]
      simp only [g, mul_pow]
      rw [hα_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_ne_C,
        Complex.exp_log (div_ne_zero hht hh0)]
      field_simp [hh0]
    obtain ⟨ginv, hginv_an, hginv0, _, hginv_right, _⟩ :=
      analytic_localInverse hg_an (hg_deriv.symm ▸ hα_ne)
    rw [hg0] at hginv_an hginv0 hginv_right
    -- Differentiating `eval ![ψ t, t, 1] P.F₁C = 0` yields `f_{ψ t}'(t)` in terms of `ψ'(t)`.
    have hp0_ne : eval ![x₀, y₀, 1] (pderiv 0 P.F₁C) ≠ 0 := by
      have hp1 : eval ![x₀, y₀, 1] (pderiv 1 P.F₁C) = 0 := by
        obtain ⟨hmon, _⟩ := P.fiber_monic_and_natDegree x₀
        obtain ⟨q₀, hq₀_eq, _⟩ := poly_factor_rootMultiplicity hmon.ne_zero y₀
        change (monicBivar P.F₁C).map (Polynomial.evalRingHom x₀) =
          (Polynomial.X - Polynomial.C y₀) ^ m * q₀ at hq₀_eq
        have hev := congrArg (fun r : Polynomial ℂ ↦ r.derivative.eval y₀) hq₀_eq
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow] at hev
        simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, mul_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
          zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 1 ≠ 0),
          mul_zero, zero_mul, add_zero] at hev
        rw [Polynomial.derivative_map, eval_map_monicBivar_derivative] at hev
        exact (mul_eq_zero.mp hev).resolve_left (inv_ne_zero P.eval_010_ne_zero)
      exact pderiv0_ne_zero_of_smooth_vertical P h0 hsmooth hp1
    let A : ℂ → ℂ := fun t ↦
      -(eval ![0, 1, 0] P.F₁C)⁻¹ * eval ![ψ t, t, 1] (pderiv 0 P.F₁C) *
        (m : ℂ) * deriv g t
    have hA_cont : ContinuousAt A y₀ := by
      have hvec : ContinuousAt (fun t : ℂ ↦ (![ψ t, t, 1] : Fin 3 → ℂ)) y₀ :=
        continuousAt_pi.mpr fun k ↦ by
          fin_cases k
          · exact hψ_an.continuousAt
          · exact continuousAt_id
          · exact continuousAt_const
      exact (((continuousAt_const.mul
        ((continuous_eval_mvPolynomial (pderiv 0 P.F₁C)).continuousAt.comp hvec)).mul
        continuousAt_const).mul hg_an.deriv.continuousAt)
    have hA0_ne : A y₀ ≠ 0 := by
      simp only [A, hψ0, hg_deriv]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero P.eval_010_ne_zero))
          hp0_ne) hm_ne_C) hα_ne
    have hA0_pos : 0 < ‖A y₀‖ := norm_pos_iff.mpr hA0_ne
    have hderiv_rel : ∀ᶠ t in 𝓝 y₀,
        ((monicBivar P.F₁C).map (Polynomial.evalRingHom (ψ t))).derivative.eval t =
          A t * (g t) ^ (m - 1) := by
      filter_upwards [hψ_F₁.eventually_nhds, hg_pow.eventually_nhds,
        hψ_an.eventually_analyticAt, hg_an.eventually_analyticAt] with t hF_loc hpow_loc hψt hgt
      have hγ' : ∀ k : Fin 3, HasDerivAt (fun s ↦ (![ψ s, s, 1] : Fin 3 → ℂ) k)
          (![deriv ψ t, 1, 0] k) t := fun k ↦ by
        fin_cases k
        · exact hψt.differentiableAt.hasDerivAt
        · exact hasDerivAt_id' t
        · exact hasDerivAt_const t (1 : ℂ)
      have hcomp := hasDerivAt_eval_comp (P := P.F₁C) hγ'
      have h0d : HasDerivAt (fun _ : ℂ ↦ (0 : ℂ)) 0 t := hasDerivAt_const t 0
      have hch := (h0d.congr_of_eventuallyEq hF_loc).unique hcomp
      rw [eval_firstPolar] at hch
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_mul, zero_mul, add_zero] at hch
      have hψ'_eq : deriv ψ t = (m : ℂ) * (g t) ^ (m - 1) * deriv g t := by
        have hd1 : HasDerivAt (fun s ↦ ψ s - x₀) (deriv ψ t) t :=
          hψt.differentiableAt.hasDerivAt.sub_const x₀
        have hd2 : HasDerivAt (fun s ↦ (g s) ^ m)
            ((m : ℂ) * (g t) ^ (m - 1) * deriv g t) t :=
          hgt.differentiableAt.hasDerivAt.pow m
        exact hd1.unique (hd2.congr_of_eventuallyEq (hpow_loc.mono fun _ h ↦ h.symm))
      rw [Polynomial.derivative_map, eval_map_monicBivar_derivative]
      have hp1_eq : eval ![ψ t, t, 1] (pderiv 1 P.F₁C) =
          -eval ![ψ t, t, 1] (pderiv 0 P.F₁C) * deriv ψ t := by
        linear_combination -hch
      rw [hp1_eq, hψ'_eq]
      simp only [A]; ring
    have hev_t : ∀ᶠ t in 𝓝 y₀,
        t ∈ ball y₀ ε ∧ eval ![ψ t, t, 1] P.F₁C = 0 ∧ (g t) ^ m = ψ t - x₀ ∧
        ((monicBivar P.F₁C).map (Polynomial.evalRingHom (ψ t))).derivative.eval t =
          A t * (g t) ^ (m - 1) ∧
        ‖A y₀‖ / 2 ≤ ‖A t‖ ∧ ‖A t‖ ≤ 3 * ‖A y₀‖ / 2 := by
      have h1 : ∀ᶠ t in 𝓝 y₀, t ∈ ball y₀ ε := Metric.ball_mem_nhds y₀ hε
      have h2 : ∀ᶠ t in 𝓝 y₀,
          ‖A y₀‖ / 2 ≤ ‖A t‖ ∧ ‖A t‖ ≤ 3 * ‖A y₀‖ / 2 := by
        obtain ⟨r, hr, hb⟩ :=
          Metric.continuousAt_iff.mp hA_cont.norm (‖A y₀‖ / 2) (half_pos hA0_pos)
        filter_upwards [Metric.ball_mem_nhds y₀ hr] with t ht
        have hd := hb ht; rw [Real.dist_eq, abs_lt] at hd
        exact ⟨by linarith, by linarith⟩
      exact h1.and (hψ_F₁.and (hg_pow.and (hderiv_rel.and h2)))
    have hev_w : ∀ᶠ w in 𝓝 (0 : ℂ),
        g (ginv w) = w ∧
        ginv w ∈ ball y₀ ε ∧ eval ![ψ (ginv w), ginv w, 1] P.F₁C = 0 ∧
        (g (ginv w)) ^ m = ψ (ginv w) - x₀ ∧
        ((monicBivar P.F₁C).map (Polynomial.evalRingHom (ψ (ginv w)))).derivative.eval (ginv w) =
          A (ginv w) * (g (ginv w)) ^ (m - 1) ∧
        ‖A y₀‖ / 2 ≤ ‖A (ginv w)‖ ∧ ‖A (ginv w)‖ ≤ 3 * ‖A y₀‖ / 2 := by
      have hginv_tend : Tendsto ginv (𝓝 (0 : ℂ)) (𝓝 y₀) := by
        simpa [hginv0] using hginv_an.continuousAt.tendsto
      exact hginv_right.and (hginv_tend.eventually hev_t)
    obtain ⟨η, hη, hball_w⟩ := Metric.eventually_nhds_iff.mp hev_w
    let δ : ℝ := η ^ m
    have hδ : 0 < δ := pow_pos hη m
    refine ⟨δ, (‖A y₀‖ / 2) ^ m, (3 * ‖A y₀‖ / 2) ^ m, hδ, by positivity,
      by positivity, fun u hu_pos hu_lt ↦ ?_⟩
    have hu_ne : u - x₀ ≠ 0 := norm_pos_iff.mp hu_pos
    let w₀ : ℂ := Complex.exp (Complex.log (u - x₀) / (m : ℂ))
    have hw₀_ne : w₀ ≠ 0 := Complex.exp_ne_zero _
    have hw₀_pow : w₀ ^ m = u - x₀ := by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_ne_C, Complex.exp_log hu_ne]
    have hw₀_norm_pow : ‖w₀‖ ^ m = ‖u - x₀‖ := by rw [← norm_pow, hw₀_pow]
    have hw₀_lt_η : ‖w₀‖ < η := by
      by_contra hge
      push Not at hge
      have h1 : η ^ m ≤ ‖w₀‖ ^ m := pow_le_pow_left₀ hη.le hge m
      rw [hw₀_norm_pow] at h1
      linarith
    let ζ : Fin m → ℂ := fun j ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (m : ℂ))
    have hζ_norm : ∀ j : Fin m, ‖ζ j‖ = 1 := fun j ↦ by
      have hre : (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (m : ℂ)).re = 0 := by
        have heq : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (m : ℂ) =
            ((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq]; simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hζ_pow : ∀ j : Fin m, (ζ j) ^ m = 1 := fun j ↦ by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_ne_C]
      have heq : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) =
          (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hζ_inj : Function.Injective ζ := fun j₁ j₂ h ↦ by
      rw [Complex.exp_eq_exp_iff_exists_int] at h
      obtain ⟨k, hk⟩ := h
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : ((j₁ : ℝ) / (m : ℝ) : ℝ) = (j₂ : ℝ) / (m : ℝ) + (k : ℝ) := by
        have him := congrArg Complex.im hk
        have hl : (2 * (Real.pi : ℂ) * Complex.I * (j₁ : ℂ) / (m : ℂ)).im =
            2 * Real.pi * ((j₁ : ℝ) / (m : ℝ)) := by
          have heq : 2 * (Real.pi : ℂ) * Complex.I * (j₁ : ℂ) / (m : ℂ) =
              ((2 * Real.pi * ((j₁ : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [heq]; simp
        have hr : (2 * (Real.pi : ℂ) * Complex.I * (j₂ : ℂ) / (m : ℂ) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
            2 * Real.pi * ((j₂ : ℝ) / (m : ℝ) + (k : ℝ)) := by
          have heq : 2 * (Real.pi : ℂ) * Complex.I * (j₂ : ℂ) / (m : ℂ) +
              (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
              ((2 * Real.pi * ((j₂ : ℝ) / (m : ℝ) + (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [heq]; simp
        rw [hl, hr] at him
        exact mul_left_cancel₀ hpi him
      have h2 : ((j₁ : ℤ) : ℝ) = ((j₂ : ℤ) : ℝ) + (k : ℝ) * (m : ℝ) := by
        have := congrArg (· * (m : ℝ)) h1
        simp only [div_mul_cancel₀ _ hm_r, add_mul] at this
        simpa using this
      have h3 : (j₁ : ℤ) = (j₂ : ℤ) + k * (m : ℤ) := by exact_mod_cast h2
      have hk0 : k = 0 := by
        have hj1 : (0 : ℤ) ≤ j₁ ∧ (j₁ : ℤ) < m :=
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr j₁.2⟩
        have hj2 : (0 : ℤ) ≤ j₂ ∧ (j₂ : ℤ) < m :=
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr j₂.2⟩
        nlinarith
      rw [hk0, zero_mul, add_zero] at h3
      exact Fin.ext (Int.ofNat.inj h3)
    let ypt : Fin m → ℂ := fun j ↦ ginv (ζ j * w₀)
    have hprop : ∀ j : Fin m,
        g (ypt j) = ζ j * w₀ ∧ ypt j ∈ ball y₀ ε ∧ ψ (ypt j) = u ∧
        ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).eval (ypt j) = 0 ∧
        ‖A y₀‖ / 2 * ‖w₀‖ ^ (m - 1) ≤
          ‖((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).derivative.eval (ypt j)‖ ∧
        ‖((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).derivative.eval (ypt j)‖ ≤
          3 * ‖A y₀‖ / 2 * ‖w₀‖ ^ (m - 1) := fun j ↦ by
      have hwj_lt : dist (ζ j * w₀) 0 < η := by
        simpa [dist_zero_right, norm_mul, hζ_norm j] using hw₀_lt_η
      obtain ⟨hg_j, hball_j, hF_j, hpow_j, hder_j, hAlo, hAhi⟩ := hball_w hwj_lt
      have hψ_j : ψ (ypt j) = u := by
        have h1 : (ζ j * w₀) ^ m = ψ (ypt j) - x₀ := by rwa [hg_j] at hpow_j
        rw [mul_pow, hζ_pow j, one_mul, hw₀_pow] at h1
        linear_combination -h1
      have hroot_j :
          ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).eval (ypt j) = 0 := by
        rw [eval_map_monicBivar, ← hψ_j, hF_j, mul_zero]
      have hder_norm :
          ‖((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).derivative.eval (ypt j)‖ =
            ‖A (ypt j)‖ * ‖w₀‖ ^ (m - 1) := by
        have hder_j' :
            ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).derivative.eval (ypt j) =
              A (ypt j) * (g (ypt j)) ^ (m - 1) := by
          simpa [ypt, hψ_j] using hder_j
        have hζw : ‖ζ j * w₀‖ = ‖w₀‖ := by rw [norm_mul, hζ_norm j, one_mul]
        rw [hder_j', hg_j, norm_mul, norm_pow, hζw]
      refine ⟨hg_j, hball_j, hψ_j, hroot_j, ?_, ?_⟩
      · rw [hder_norm]
        exact mul_le_mul_of_nonneg_right hAlo (pow_nonneg (norm_nonneg _) _)
      · rw [hder_norm]
        exact mul_le_mul_of_nonneg_right hAhi (pow_nonneg (norm_nonneg _) _)
    have hypt_inj : Function.Injective ypt := fun j₁ j₂ h ↦ by
      have hg1 := (hprop j₁).1
      have hg2 := (hprop j₂).1
      rw [h] at hg1
      exact hζ_inj (mul_right_cancel₀ hw₀_ne (hg1.symm.trans hg2))
    let S : Finset ℂ := Finset.univ.image ypt
    refine ⟨S, by
      rw [Finset.card_image_of_injective _ hypt_inj, Finset.card_univ, Fintype.card_fin],
      ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(hprop j).2.1, (hprop j).2.2.2.1⟩
    · rw [Finset.prod_image (fun j₁ _ j₂ _ h ↦ hypt_inj h)]
      calc (‖A y₀‖ / 2) ^ m * ‖u - x₀‖ ^ (m - 1)
          = (‖A y₀‖ / 2) ^ m * (‖w₀‖ ^ (m - 1)) ^ m := by
            rw [← hw₀_norm_pow, ← pow_mul, ← pow_mul, mul_comm m (m - 1)]
        _ = ∏ _j : Fin m, (‖A y₀‖ / 2 * ‖w₀‖ ^ (m - 1)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
        _ ≤ ∏ j : Fin m,
              ‖((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).derivative.eval (ypt j)‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ (hprop j).2.2.2.2.1)
    · rw [Finset.prod_image (fun j₁ _ j₂ _ h ↦ hypt_inj h)]
      calc ∏ j : Fin m,
              ‖((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).derivative.eval (ypt j)‖
          ≤ ∏ _j : Fin m, (3 * ‖A y₀‖ / 2 * ‖w₀‖ ^ (m - 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ (hprop j).2.2.2.2.2)
        _ = (3 * ‖A y₀‖ / 2) ^ m * (‖w₀‖ ^ (m - 1)) ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
        _ = (3 * ‖A y₀‖ / 2) ^ m * ‖u - x₀‖ ^ (m - 1) := by
            rw [← hw₀_norm_pow, ← pow_mul, ← pow_mul, mul_comm (m - 1) m]

/-- At an ordinary node `(x₀, y₀, 1)` of `P.F₁C`, the vertical fiber polynomial `f x₀` has
exact root multiplicity `2` at `y₀`, and `HasLocalRootSplit C P x₀ y₀ 2 2` holds. -/
private theorem node_rootMultiplicity_and_split {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    {x₀ y₀ : ℂ} (hsing : IsSingularPoint P.F₁C ![x₀, y₀, 1]) :
    ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).rootMultiplicity y₀ = 2 ∧
    HasLocalRootSplit C P x₀ y₀ 2 2 := by
  let fx₀ := (monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)
  obtain ⟨hmon, _⟩ := P.fiber_monic_and_natDegree x₀
  have hv_ne : (![x₀, y₀, 1] : Fin 3 → ℂ) ≠ 0 := by
    intro h0; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 2)
  have hp11_ne : eval ![x₀, y₀, 1] (pderiv 1 (pderiv 1 P.F₁C)) ≠ 0 :=
    P.hnode_nonvert_F₁C ![x₀, y₀, 1] hsing hv_ne
  have hfx₀_0 : fx₀.eval y₀ = 0 := by
    rw [eval_map_monicBivar, hsing.1, mul_zero]
  have hfx₀_1 : fx₀.derivative.eval y₀ = 0 := by
    change ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).derivative.eval y₀ = 0
    rw [Polynomial.derivative_map, eval_map_monicBivar_derivative, hsing.2 1, mul_zero]
  have hfx₀_2 : fx₀.derivative.derivative.eval y₀ ≠ 0 := by
    have hfun : (fun y ↦ fx₀.derivative.eval y) =
        fun y ↦ (eval ![0, 1, 0] P.F₁C)⁻¹ * eval ![x₀, y, 1] (pderiv 1 P.F₁C) := by
      ext y; change ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).derivative.eval y = _
      rw [Polynomial.derivative_map, eval_map_monicBivar_derivative]
    have hd1 : HasDerivAt (fun y ↦ fx₀.derivative.eval y)
        (fx₀.derivative.derivative.eval y₀) y₀ :=
      Polynomial.hasDerivAt fx₀.derivative y₀
    have hd2 : HasDerivAt
        (fun y ↦ (eval ![0, 1, 0] P.F₁C)⁻¹ * eval ![x₀, y, 1] (pderiv 1 P.F₁C))
        ((eval ![0, 1, 0] P.F₁C)⁻¹ *
          eval ![x₀, y₀, 1] (pderiv 1 (pderiv 1 P.F₁C))) y₀ := by
      have hγ : ∀ k : Fin 3, HasDerivAt (fun y : ℂ ↦ (![x₀, y, 1] : Fin 3 → ℂ) k)
          (![(0 : ℂ), 1, 0] k) y₀ := fun k ↦ by
        fin_cases k
        · exact hasDerivAt_const y₀ x₀
        · exact hasDerivAt_id' y₀
        · exact hasDerivAt_const y₀ (1 : ℂ)
      have hc := hasDerivAt_eval_comp (P := pderiv 1 P.F₁C) hγ
      simpa [Fin.sum_univ_three] using hc.const_mul (eval ![0, 1, 0] P.F₁C)⁻¹
    rw [hfun] at hd1
    rw [hd1.unique hd2]
    exact mul_ne_zero (inv_ne_zero P.eval_010_ne_zero) hp11_ne
  have hm2 : fx₀.rootMultiplicity y₀ = 2 := by
    obtain ⟨q₀, hq₀_eq, hq₀_ne⟩ := poly_factor_rootMultiplicity hmon.ne_zero y₀
    set m := fx₀.rootMultiplicity y₀ with hm_def
    have hge1 : 1 ≤ m := by
      have hpos : 0 < fx₀.rootMultiplicity y₀ :=
        (Polynomial.rootMultiplicity_pos hmon.ne_zero).mpr hfx₀_0
      omega
    have hge2 : 2 ≤ m := by
      by_contra hlt; have hm1 : m = 1 := by omega
      rw [hm1, pow_one] at hq₀_eq
      have hd := congrArg (fun r : Polynomial ℂ ↦ r.derivative.eval y₀) hq₀_eq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
        add_zero] at hd
      exact hq₀_ne (hd.symm.trans hfx₀_1)
    have hle2 : m ≤ 2 := by
      by_contra hgt; have hm3 : 3 ≤ m := by omega
      have hdd := congrArg (fun r : Polynomial ℂ ↦ r.derivative.derivative.eval y₀) hq₀_eq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
        sub_self, zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 1 ≠ 0),
        zero_pow (by omega : m - 1 - 1 ≠ 0), mul_zero, zero_mul, add_zero] at hdd
      exact hfx₀_2 hdd
    omega
  refine ⟨hm2, fun ε hε ↦ ?_⟩
  -- Pull back the two analytic branches from `nodeData C qSing`.
  let v₀ : Fin 3 → ℂ := P.MC.1.mulVec ![x₀, y₀, 1]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h1 := congrArg P.MC⁻¹.1.mulVec h0
    rw [Matrix.mulVec_mulVec, show P.MC⁻¹.1 * P.MC.1 = 1 from P.MC.inv_mul,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h1 2)
  have hsing_v₀ : IsSingularPoint C.FC v₀ := by
    rwa [P.F₁C_eq, isSingularPoint_transformPoly_iff P.MC C.FC] at hsing
  let qSing : {p // p ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F} :=
    ⟨Projectivization.mk ℂ v₀ hv₀_ne,
      (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF v₀ hv₀_ne).mpr
        (NodalPlaneCurve.FC_eq C ▸ hsing_v₀)⟩
  let D := nodeData C qSing
  -- Build the two analytic lifts `γ s : ℂ → Fin 3 → ℂ` from `D`.
  let γ : Bool → ℂ → Fin 3 → ℂ := fun s z ↦
    permVec D.σ (D.x₀ + ((D.a : ℂ) * z + (D.b : ℂ) * (z * D.g s z)))
      (D.y₀ + ((D.c : ℂ) * z + (D.d' : ℂ) * (z * D.g s z)))
  let w : Bool → ℂ → Fin 3 → ℂ := fun s z ↦ P.MC⁻¹.1.mulVec (γ s z)
  have hrel0 : ∃ c : ℂ, c ≠ 0 ∧ w false 0 = c • ![x₀, y₀, 1] := by
    have hmk : Projectivization.mk ℂ (permVec D.σ D.x₀ D.y₀)
        (permVec_ne_zero D.σ D.x₀ D.y₀) =
        Projectivization.mk ℂ v₀ hv₀_ne := D.hq.symm
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
    have hc_ne : c ≠ 0 := fun h ↦
      permVec_ne_zero D.σ D.x₀ D.y₀ (by simpa [h] using hc.symm)
    refine ⟨c, hc_ne, ?_⟩
    have hγ0 : γ false 0 = permVec D.σ D.x₀ D.y₀ := by simp [γ]
    have h1 : P.MC⁻¹.1.mulVec v₀ = ![x₀, y₀, 1] := by simp [v₀]
    change P.MC⁻¹.1.mulVec (γ false 0) = c • ![x₀, y₀, 1]
    rw [hγ0, ← hc, Matrix.mulVec_smul, h1]
  obtain ⟨c₀, hc₀_ne, hw0_f⟩ := hrel0
  have hw0_eq : ∀ s : Bool, w s 0 = c₀ • ![x₀, y₀, 1] := fun s ↦ by
    have hγ0 : γ s 0 = γ false 0 := by simp [γ]
    simpa [w, hγ0] using hw0_f
  have hw2_ne : ∀ s : Bool, w s 0 2 ≠ 0 := fun s ↦ by simp [hw0_eq s, hc₀_ne]
  have hγ_anal : ∀ s k, AnalyticAt ℂ (fun z ↦ γ s z k) 0 := fun s k ↦ by
    have hg_an : AnalyticAt ℂ (D.g s) 0 := D.hg_anal s 0 (mem_ball_self D.hρ)
    have hX : AnalyticAt ℂ
        (fun z ↦ D.x₀ + ((D.a : ℂ) * z + (D.b : ℂ) * (z * D.g s z))) 0 :=
      analyticAt_const.add ((analyticAt_const.mul analyticAt_id).add
        (analyticAt_const.mul (analyticAt_id.mul hg_an)))
    have hY : AnalyticAt ℂ
        (fun z ↦ D.y₀ + ((D.c : ℂ) * z + (D.d' : ℂ) * (z * D.g s z))) 0 :=
      analyticAt_const.add ((analyticAt_const.mul analyticAt_id).add
        (analyticAt_const.mul (analyticAt_id.mul hg_an)))
    have hk := D.σ.apply_symm_apply k
    generalize D.σ.symm k = j at hk
    subst hk
    fin_cases j
    · change AnalyticAt ℂ (fun z ↦ γ s z (D.σ 0)) 0
      simpa only [γ, permVec_apply_zero] using hX
    · change AnalyticAt ℂ (fun z ↦ γ s z (D.σ 1)) 0
      simpa only [γ, permVec_apply_one] using hY
    · change AnalyticAt ℂ (fun z ↦ γ s z (D.σ 2)) 0
      simpa only [γ, permVec_apply_two] using (analyticAt_const (v := (1 : ℂ)))
  have hw_anal : ∀ s k, AnalyticAt ℂ (fun z ↦ w s z k) 0 := fun s k ↦ by
    have hrow : (fun z ↦ w s z k) = fun z ↦ ∑ j : Fin 3, P.MC⁻¹.1 k j * γ s z j := by
      ext z; simp [w, Matrix.mulVec, dotProduct]
    rw [hrow]
    exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (hγ_anal s j)
  let x : Bool → ℂ → ℂ := fun s z ↦ w s z 0 / w s z 2
  let y : Bool → ℂ → ℂ := fun s z ↦ w s z 1 / w s z 2
  have hx_anal : ∀ s, AnalyticAt ℂ (x s) 0 := fun s ↦
    (hw_anal s 0).div (hw_anal s 2) (hw2_ne s)
  have hy_anal : ∀ s, AnalyticAt ℂ (y s) 0 := fun s ↦
    (hw_anal s 1).div (hw_anal s 2) (hw2_ne s)
  have hx0 : ∀ s, x s 0 = x₀ := fun s ↦ by simp [x, hw0_eq s, hc₀_ne]
  have hy0 : ∀ s, y s 0 = y₀ := fun s ↦ by simp [y, hw0_eq s, hc₀_ne]
  have hF₁_ev : ∀ s, ∀ᶠ z in 𝓝 (0 : ℂ), eval ![x s z, y s z, 1] P.F₁C = 0 :=
    fun s ↦ by
      have hw2_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w s z 2 ≠ 0 :=
        (hw_anal s 2).continuousAt.eventually_ne (hw2_ne s)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) D.hρ, hw2_ev] with z hz hw2z
      have hγ0 : eval (γ s z) C.FC = 0 := D.hg_zero s z hz
      have hw0 : eval (w s z) P.F₁C = 0 := by
        rw [P.F₁C_eq, eval_transformPoly]
        have hmul : P.MC.1.mulVec (w s z) = γ s z := by
          change P.MC.1.mulVec (P.MC⁻¹.1.mulVec (γ s z)) = γ s z
          rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv,
            Matrix.one_mulVec]
        rwa [hmul]
      have hsc : (![x s z, y s z, 1] : Fin 3 → ℂ) = (w s z 2)⁻¹ • w s z := by
        ext k; fin_cases k <;> simp [x, y, div_eq_inv_mul, hw2z]
      rw [hsc, isHomogeneous_eval_smul P.F₁C_isHomogeneous, hw0, mul_zero]
  -- Derivative vectors of `γ s` at `0`: `![a + b * slope s, c + d' * slope s, 0] ∘ σ⁻¹`.
  let v_tan : Bool → Fin 3 → ℂ := fun s ↦
    ![((D.a : ℂ) + (D.b : ℂ) * D.slope s),
      ((D.c : ℂ) + (D.d' : ℂ) * D.slope s), 0] ∘ D.σ.symm
  have hγ_deriv : ∀ s k, HasDerivAt (fun z ↦ γ s z k) (v_tan s k) 0 := fun s k ↦ by
    have hg_an : AnalyticAt ℂ (D.g s) 0 := D.hg_anal s 0 (mem_ball_self D.hρ)
    have hzg : HasDerivAt (fun z ↦ z * D.g s z) (D.slope s) 0 := by
      simpa [D.hg0 s] using (hasDerivAt_id' (0 : ℂ)).fun_mul hg_an.differentiableAt.hasDerivAt
    have hX : HasDerivAt (fun z ↦ D.x₀ + ((D.a : ℂ) * z + (D.b : ℂ) * (z * D.g s z)))
        ((D.a : ℂ) + (D.b : ℂ) * D.slope s) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) D.x₀).fun_add
        (((hasDerivAt_id' (0 : ℂ)).const_mul (D.a : ℂ)).fun_add (hzg.const_mul (D.b : ℂ)))
    have hY : HasDerivAt (fun z ↦ D.y₀ + ((D.c : ℂ) * z + (D.d' : ℂ) * (z * D.g s z)))
        ((D.c : ℂ) + (D.d' : ℂ) * D.slope s) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) D.y₀).fun_add
        (((hasDerivAt_id' (0 : ℂ)).const_mul (D.c : ℂ)).fun_add (hzg.const_mul (D.d' : ℂ)))
    have hk := D.σ.apply_symm_apply k
    generalize D.σ.symm k = j at hk
    subst hk
    fin_cases j
    · change HasDerivAt (fun z ↦ γ s z (D.σ 0)) (v_tan s (D.σ 0)) 0
      simpa only [γ, v_tan, permVec_apply_zero, Function.comp_apply, Equiv.symm_apply_apply,
        Matrix.cons_val_zero] using hX
    · change HasDerivAt (fun z ↦ γ s z (D.σ 1)) (v_tan s (D.σ 1)) 0
      simpa only [γ, v_tan, permVec_apply_one, Function.comp_apply, Equiv.symm_apply_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero] using hY
    · change HasDerivAt (fun z ↦ γ s z (D.σ 2)) (v_tan s (D.σ 2)) 0
      simpa only [γ, v_tan, permVec_apply_two, Function.comp_apply, Equiv.symm_apply_apply,
        Matrix.cons_val] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  -- `γ 0`, `v_tan false`, `v_tan true` are linearly independent!
  have hdet_li : LinearIndependent ℂ ![permVec D.σ D.x₀ D.y₀, v_tan false, v_tan true] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h2 : g 0 = 0 := by
      have := congr_fun hg (D.σ 2)
      simpa [Fin.sum_univ_three, permVec_apply_two, v_tan] using this
    have h0 : g 1 * ((D.a : ℂ) + (D.b : ℂ) * D.slope false) +
        g 2 * ((D.a : ℂ) + (D.b : ℂ) * D.slope true) = 0 := by
      have := congr_fun hg (D.σ 0)
      simpa [Fin.sum_univ_three, h2, permVec_apply_zero, v_tan] using this
    have h1 : g 1 * ((D.c : ℂ) + (D.d' : ℂ) * D.slope false) +
        g 2 * ((D.c : ℂ) + (D.d' : ℂ) * D.slope true) = 0 := by
      have := congr_fun hg (D.σ 1)
      simpa [Fin.sum_univ_three, h2, permVec_apply_one, v_tan] using this
    have hdetC : ((D.a : ℂ) * (D.d' : ℂ) - (D.b : ℂ) * (D.c : ℂ)) ≠ 0 := by
      exact_mod_cast D.hdetM
    have hs_diff : D.slope true - D.slope false ≠ 0 := sub_ne_zero.mpr D.hslope_ne.symm
    have hg1 : g 1 = 0 := by
      have hcomb : g 1 * (((D.a : ℂ) * (D.d' : ℂ) - (D.b : ℂ) * (D.c : ℂ)) *
          (D.slope true - D.slope false)) = 0 := by
        linear_combination ((D.c : ℂ) + (D.d' : ℂ) * D.slope true) * h0 -
          ((D.a : ℂ) + (D.b : ℂ) * D.slope true) * h1
      exact (mul_eq_zero.mp hcomb).resolve_right (mul_ne_zero hdetC hs_diff)
    have hg2 : g 2 = 0 := by
      have hcomb : g 2 * (((D.a : ℂ) * (D.d' : ℂ) - (D.b : ℂ) * (D.c : ℂ)) *
          (D.slope false - D.slope true)) = 0 := by
        linear_combination ((D.c : ℂ) + (D.d' : ℂ) * D.slope false) * h0 -
          ((D.a : ℂ) + (D.b : ℂ) * D.slope false) * h1
      exact (mul_eq_zero.mp hcomb).resolve_right
        (mul_ne_zero hdetC (sub_ne_zero.mpr D.hslope_ne))
    intro i; fin_cases i <;> [exact h2; exact hg1; exact hg2]
  -- Push forward to `w` and normalize to `![x s z, y s z, 1]`.
  have hdk_all : ∀ s k, HasDerivAt (fun z ↦ w s z k) ((P.MC⁻¹.1.mulVec (v_tan s)) k) 0 :=
    fun s k ↦ by
      have hrow : (fun z ↦ w s z k) = fun z ↦ ∑ j : Fin 3, P.MC⁻¹.1 k j * γ s z j := by
        ext z; simp [w, Matrix.mulVec, dotProduct]
      rw [hrow]
      simpa [Matrix.mulVec, dotProduct] using
        HasDerivAt.fun_sum fun j _ ↦ (hγ_deriv s j).const_mul (P.MC⁻¹.1 k j)
  have hxy_deriv_vec : ∀ s,
      ![deriv (x s) 0, deriv (y s) 0, 0] =
        (w s 0 2)⁻¹ • (P.MC⁻¹.1.mulVec (v_tan s) -
          ((P.MC⁻¹.1.mulVec (v_tan s)) 2 / w s 0 2) • w s 0) := fun s ↦ by
    have hdk := hdk_all s
    have hdx : deriv (x s) 0 =
        ((P.MC⁻¹.1.mulVec (v_tan s)) 0 * w s 0 2 -
          w s 0 0 * (P.MC⁻¹.1.mulVec (v_tan s)) 2) / (w s 0 2) ^ 2 :=
      ((hdk 0).div (hdk 2) (hw2_ne s)).deriv
    have hdy : deriv (y s) 0 =
        ((P.MC⁻¹.1.mulVec (v_tan s)) 1 * w s 0 2 -
          w s 0 1 * (P.MC⁻¹.1.mulVec (v_tan s)) 2) / (w s 0 2) ^ 2 :=
      ((hdk 1).div (hdk 2) (hw2_ne s)).deriv
    ext k; fin_cases k
    · change deriv (x s) 0 = (w s 0 2)⁻¹ * ((P.MC⁻¹.1.mulVec (v_tan s)) 0 -
          ((P.MC⁻¹.1.mulVec (v_tan s)) 2 / w s 0 2) * w s 0 0)
      rw [hdx]; field_simp [hw2_ne s]
    · change deriv (y s) 0 = (w s 0 2)⁻¹ * ((P.MC⁻¹.1.mulVec (v_tan s)) 1 -
          ((P.MC⁻¹.1.mulVec (v_tan s)) 2 / w s 0 2) * w s 0 1)
      rw [hdy]; field_simp [hw2_ne s]
    · change (0 : ℂ) = (w s 0 2)⁻¹ * ((P.MC⁻¹.1.mulVec (v_tan s)) 2 -
          ((P.MC⁻¹.1.mulVec (v_tan s)) 2 / w s 0 2) * w s 0 2)
      field_simp [hw2_ne s]; ring
  -- Distinctness of tangent slopes: `x'(0) ≠ 0` on both branches, and `y_f'/x_f' ≠ y_t'/x_t'`.
  have hx'_ne : ∀ s, deriv (x s) 0 ≠ 0 := fun s ↦ by
    have hhess_C : hessianQuad C.FC (permVec D.σ D.x₀ D.y₀) (v_tan s) = 0 := by
      have h1 := D.hquad_eq 1 (D.slope s)
      have h2 := D.hquad (D.slope s)
      have hv_eq : (![((D.a : ℂ) * 1 + (D.b : ℂ) * D.slope s),
          ((D.c : ℂ) * 1 + (D.d' : ℂ) * D.slope s), 0] ∘ D.σ.symm) = v_tan s := by
        ext k; simp [v_tan]
      rw [hv_eq] at h1
      rw [h1]
      have h3 : D.hA₂ * 1 ^ 2 + 2 * D.hB₂ * 1 * D.slope s + D.hC₂ * D.slope s ^ 2 =
          D.hC₂ * (D.slope s - D.slope false) * (D.slope s - D.slope true) := by
        simpa using h2
      rw [h3]
      cases s <;> simp
    have hhess_w : hessianQuad P.F₁C (w s 0) (P.MC⁻¹.1.mulVec (v_tan s)) = 0 := by
      rw [P.F₁C_eq, hessianQuad_transformPoly]
      have h1 : P.MC.1.mulVec (w s 0) = permVec D.σ D.x₀ D.y₀ := by
        have hγ0 : γ s 0 = permVec D.σ D.x₀ D.y₀ := by simp [γ]
        simp [w, hγ0, Matrix.mulVec_mulVec]
      have h2 : P.MC.1.mulVec (P.MC⁻¹.1.mulVec (v_tan s)) = v_tan s := by
        simp [Matrix.mulVec_mulVec]
      rw [h1, h2, hhess_C]
    have hhess_shift : ∀ a : ℂ,
        hessianQuad P.F₁C (w s 0) (P.MC⁻¹.1.mulVec (v_tan s) - a • w s 0) =
          hessianQuad P.F₁C (w s 0) (P.MC⁻¹.1.mulVec (v_tan s)) := fun a ↦ by
      have heuler : ∀ j : Fin 3,
          ∑ k : Fin 3, w s 0 k * eval (w s 0) (pderiv j (pderiv k P.F₁C)) = 0 := fun j ↦ by
        have hsing_w : IsSingularPoint P.F₁C (w s 0) := by
          rw [hw0_eq s]
          exact (isSingularPoint_smul_of_isHomogeneous P.F₁C_isHomogeneous hc₀_ne).mpr hsing
        have hhom : (pderiv j P.F₁C).IsHomogeneous (C.d - 1) :=
          P.F₁C_isHomogeneous.pderiv
        have heu := eval_firstPolar_self hhom (w s 0)
        rw [eval_firstPolar, hsing_w.2 j, smul_zero] at heu
        calc ∑ k : Fin 3, w s 0 k * eval (w s 0) (pderiv j (pderiv k P.F₁C))
            = ∑ k : Fin 3, w s 0 k * eval (w s 0) (pderiv k (pderiv j P.F₁C)) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [pderiv_comm]
          _ = 0 := heu
      have heuler' : ∀ k : Fin 3,
          ∑ j : Fin 3, w s 0 j * eval (w s 0) (pderiv j (pderiv k P.F₁C)) = 0 := fun k ↦ by
        calc ∑ j : Fin 3, w s 0 j * eval (w s 0) (pderiv j (pderiv k P.F₁C))
            = ∑ j : Fin 3, w s 0 j * eval (w s 0) (pderiv k (pderiv j P.F₁C)) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_comm]
          _ = 0 := heuler k
      simp only [hessianQuad_def, hessianBilin_eq_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      set u := P.MC⁻¹.1.mulVec (v_tan s)
      have hexp : ∑ j : Fin 3, ∑ k : Fin 3,
          (u j - a * w s 0 j) * (u k - a * w s 0 k) * eval (w s 0) (pderiv j (pderiv k P.F₁C)) =
          (∑ j : Fin 3, ∑ k : Fin 3, u j * u k * eval (w s 0) (pderiv j (pderiv k P.F₁C))) -
          a * (∑ j : Fin 3, u j *
            ∑ k : Fin 3, w s 0 k * eval (w s 0) (pderiv j (pderiv k P.F₁C))) -
          a * (∑ k : Fin 3, u k *
            ∑ j : Fin 3, w s 0 j * eval (w s 0) (pderiv j (pderiv k P.F₁C))) +
          a ^ 2 * (∑ j : Fin 3, w s 0 j *
            ∑ k : Fin 3, w s 0 k * eval (w s 0) (pderiv j (pderiv k P.F₁C))) := by
        simp only [Fin.sum_univ_three]; ring
      rw [hexp]
      simp [heuler, heuler']
    have hhess_xy :
        hessianQuad P.F₁C ![x₀, y₀, 1] ![deriv (x s) 0, deriv (y s) 0, 0] = 0 := by
      have h1 : hessianQuad P.F₁C (w s 0) ![deriv (x s) 0, deriv (y s) 0, 0] = 0 := by
        rw [hxy_deriv_vec s]
        simp only [hessianQuad_def, hessianBilin_eq_sum, Pi.smul_apply, smul_eq_mul]
        have hpull : ∑ j : Fin 3, ∑ k : Fin 3,
            ((w s 0 2)⁻¹ * (P.MC⁻¹.1.mulVec (v_tan s) -
              ((P.MC⁻¹.1.mulVec (v_tan s)) 2 / w s 0 2) • w s 0) j) *
            ((w s 0 2)⁻¹ * (P.MC⁻¹.1.mulVec (v_tan s) -
              ((P.MC⁻¹.1.mulVec (v_tan s)) 2 / w s 0 2) • w s 0) k) *
            eval (w s 0) (pderiv j (pderiv k P.F₁C)) =
            ((w s 0 2)⁻¹) ^ 2 *
              hessianQuad P.F₁C (w s 0) (P.MC⁻¹.1.mulVec (v_tan s) -
                ((P.MC⁻¹.1.mulVec (v_tan s)) 2 / w s 0 2) • w s 0) := by
          simp only [hessianQuad_def, hessianBilin_eq_sum, Fin.sum_univ_three]; ring
        rw [hpull, hhess_shift, hhess_w, mul_zero]
      rw [hw0_eq s] at h1
      have hhom2 : ∀ j k, (pderiv j (pderiv k P.F₁C)).IsHomogeneous (C.d - 2) := fun j k ↦
        (P.F₁C_isHomogeneous.pderiv).pderiv
      have hsc :
          hessianQuad P.F₁C (c₀ • ![x₀, y₀, 1]) ![deriv (x s) 0, deriv (y s) 0, 0] =
          c₀ ^ (C.d - 2) *
            hessianQuad P.F₁C ![x₀, y₀, 1] ![deriv (x s) 0, deriv (y s) 0, 0] := by
        simp only [hessianQuad_def, hessianBilin_eq_sum, isHomogeneous_eval_smul (hhom2 _ _),
          Fin.sum_univ_three]
        ring
      rw [hsc] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hc₀_ne)
    intro hx0'
    -- If `deriv (x s) 0 = 0`, then `deriv (y s) 0 ≠ 0`, contradicting `hnode_nonvert`.
    have hy0'_ne : deriv (y s) 0 ≠ 0 := by
      intro hy0'
      have hvec0 : (![deriv (x s) 0, deriv (y s) 0, 0] : Fin 3 → ℂ) = 0 := by
        ext k; fin_cases k <;> simp [hx0', hy0']
      rw [hxy_deriv_vec s] at hvec0
      have hsub0 : P.MC⁻¹.1.mulVec (v_tan s) -
          ((P.MC⁻¹.1.mulVec (v_tan s)) 2 / w s 0 2) • w s 0 = 0 :=
        (smul_eq_zero.mp hvec0).resolve_left (inv_ne_zero (hw2_ne s))
      have hmul0 := congrArg P.MC.1.mulVec hsub0
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, P.MC.mul_inv,
        Matrix.one_mulVec, Matrix.mulVec_zero, sub_eq_zero] at hmul0
      have hw0_perm : P.MC.1.mulVec (w s 0) = permVec D.σ D.x₀ D.y₀ := by
        have hγ0 : γ s 0 = permVec D.σ D.x₀ D.y₀ := by simp [γ]
        simp [w, hγ0, Matrix.mulVec_mulVec]
      rw [hw0_perm] at hmul0
      set a := (P.MC⁻¹.1.mulVec (v_tan s)) 2 / w s 0 2
      cases s with
      | false =>
        have h := Fintype.linearIndependent_iff.mp hdet_li ![a, -1, 0]
          (by simp [Fin.sum_univ_three, hmul0]) 1
        simp at h
      | true =>
        have h := Fintype.linearIndependent_iff.mp hdet_li ![a, 0, -1]
          (by simp [Fin.sum_univ_three, hmul0]) 2
        simp at h
    have hval : hessianQuad P.F₁C ![x₀, y₀, 1] ![0, deriv (y s) 0, 0] =
        (deriv (y s) 0) ^ 2 * eval ![x₀, y₀, 1] (pderiv 1 (pderiv 1 P.F₁C)) := by
      simp only [hessianQuad_def, hessianBilin_eq_sum, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hx0', hval] at hhess_xy
    exact hp11_ne ((mul_eq_zero.mp hhess_xy).resolve_left (pow_ne_zero 2 hy0'_ne))
  have hslopes_ne :
      deriv (y false) 0 / deriv (x false) 0 ≠ deriv (y true) 0 / deriv (x true) 0 := by
    intro heq
    have hcross :
        deriv (x false) 0 * deriv (y true) 0 - deriv (y false) 0 * deriv (x true) 0 = 0 := by
      have := (div_eq_div_iff (hx'_ne false) (hx'_ne true)).mp heq
      linear_combination -this
    -- Then the two affine tangent vectors are proportional, violating `hdet_li`.
    let lam : ℂ := deriv (x true) 0 / deriv (x false) 0
    have hprop : (![deriv (x true) 0, deriv (y true) 0, 0] : Fin 3 → ℂ) =
        lam • ![deriv (x false) 0, deriv (y false) 0, 0] := by
      ext k; fin_cases k
      · simp [lam, div_mul_cancel₀ _ (hx'_ne false)]
      · change deriv (y true) 0 = lam * deriv (y false) 0
        simp only [lam]
        field_simp [hx'_ne false]; linear_combination hcross
      · simp
    rw [hxy_deriv_vec true, hxy_deriv_vec false] at hprop
    have hw2_same : w true 0 2 = w false 0 2 := by rw [hw0_eq true, hw0_eq false]
    rw [hw2_same] at hprop
    rw [smul_smul, mul_comm lam, ← smul_smul] at hprop
    have hsub := smul_right_injective (Fin 3 → ℂ) (inv_ne_zero (hw2_ne false)) hprop
    have hmul := congrArg P.MC.1.mulVec hsub
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, P.MC.mul_inv,
      Matrix.one_mulVec] at hmul
    have hw0_perm : ∀ s, P.MC.1.mulVec (w s 0) = permVec D.σ D.x₀ D.y₀ := fun s ↦ by
      have hγ0 : γ s 0 = permVec D.σ D.x₀ D.y₀ := by simp [γ]
      simp [w, hγ0, Matrix.mulVec_mulVec]
    rw [hw0_perm true, hw0_perm false] at hmul
    set c1 := (P.MC⁻¹.1.mulVec (v_tan true)) 2 / w false 0 2
    set c0 := (P.MC⁻¹.1.mulVec (v_tan false)) 2 / w false 0 2
    have hlin : (lam * c0 - c1) • permVec D.σ D.x₀ D.y₀ +
        (-lam) • v_tan false + (1 : ℂ) • v_tan true = 0 := by
      ext k
      have hk := congr_fun hmul k
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
        one_mul, neg_mul] at hk ⊢
      linear_combination hk
    have h := Fintype.linearIndependent_iff.mp hdet_li ![lam * c0 - c1, -lam, 1]
      (by simpa [Fin.sum_univ_three] using hlin) 2
    simp at h
  -- Invert `x false` and `x true` near `0` to get two distinct root curves `Yf, Yt`.
  obtain ⟨φf, hφf_an, hφf0, _, hφf_right, hφf_der⟩ :=
    analytic_localInverse (hx_anal false) (hx'_ne false)
  obtain ⟨φt, hφt_an, hφt0, _, hφt_right, hφt_der⟩ :=
    analytic_localInverse (hx_anal true) (hx'_ne true)
  rw [hx0 false] at hφf_an hφf0 hφf_right hφf_der
  rw [hx0 true] at hφt_an hφt0 hφt_right hφt_der
  let Yf : ℂ → ℂ := fun u ↦ y false (φf u)
  let Yt : ℂ → ℂ := fun u ↦ y true (φt u)
  have hYf_an : AnalyticAt ℂ Yf x₀ := by
    have h := hy_anal false
    rw [← hφf0] at h
    exact h.comp hφf_an
  have hYt_an : AnalyticAt ℂ Yt x₀ := by
    have h := hy_anal true
    rw [← hφt0] at h
    exact h.comp hφt_an
  have hYf0 : Yf x₀ = y₀ := by simp [Yf, hφf0, hy0 false]
  have hYt0 : Yt x₀ = y₀ := by simp [Yt, hφt0, hy0 true]
  have hYf_der : HasDerivAt Yf (deriv (y false) 0 / deriv (x false) 0) x₀ := by
    have h := (hy_anal false).differentiableAt.hasDerivAt
    rw [← hφf0] at h
    have h1 : HasDerivAt Yf (deriv (y false) (φf x₀) * deriv φf x₀) x₀ :=
      HasDerivAt.comp x₀ h hφf_an.differentiableAt.hasDerivAt
    rwa [hφf0, hφf_der, ← div_eq_mul_inv] at h1
  have hYt_der : HasDerivAt Yt (deriv (y true) 0 / deriv (x true) 0) x₀ := by
    have h := (hy_anal true).differentiableAt.hasDerivAt
    rw [← hφt0] at h
    have h1 : HasDerivAt Yt (deriv (y true) (φt x₀) * deriv φt x₀) x₀ :=
      HasDerivAt.comp x₀ h hφt_an.differentiableAt.hasDerivAt
    rwa [hφt0, hφt_der, ← div_eq_mul_inv] at h1
  set Δs : ℂ := deriv (y false) 0 / deriv (x false) 0 - deriv (y true) 0 / deriv (x true) 0
  have hΔs_ne : Δs ≠ 0 := sub_ne_zero.mpr hslopes_ne
  have hΔs_pos : 0 < ‖Δs‖ := norm_pos_iff.mpr hΔs_ne
  have hdiff_slope :
      Tendsto (fun u ↦ (u - x₀)⁻¹ * (Yf u - Yt u)) (𝓝[≠] x₀) (𝓝 Δs) := by
    have hd := hYf_der.sub hYt_der
    have h0 : Yf x₀ - Yt x₀ = 0 := by rw [hYf0, hYt0, sub_self]
    have h := hasDerivAt_iff_tendsto_slope.mp hd
    have heq : slope (Yf - Yt) x₀ =
        fun u ↦ (u - x₀)⁻¹ * (Yf u - Yt u) := by
      ext u; simp [slope_def_field, div_eq_inv_mul, h0]
    rwa [heq] at h
  have hroot_f : ∀ᶠ u in 𝓝 x₀,
      ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).eval (Yf u) = 0 := by
    have hφf_tend : Tendsto φf (𝓝 x₀) (𝓝 0) := by
      simpa [hφf0] using hφf_an.continuousAt.tendsto
    have hpull := hφf_tend.eventually (hF₁_ev false)
    filter_upwards [hpull, hφf_right] with u hu hxu
    rw [eval_map_monicBivar]
    have hvec : (![u, Yf u, 1] : Fin 3 → ℂ) = ![x false (φf u), y false (φf u), 1] := by
      ext k; fin_cases k <;> simp [Yf, hxu]
    rw [hvec, hu, mul_zero]
  have hroot_t : ∀ᶠ u in 𝓝 x₀,
      ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).eval (Yt u) = 0 := by
    have hφt_tend : Tendsto φt (𝓝 x₀) (𝓝 0) := by
      simpa [hφt0] using hφt_an.continuousAt.tendsto
    have hpull := hφt_tend.eventually (hF₁_ev true)
    filter_upwards [hpull, hφt_right] with u hu hxu
    rw [eval_map_monicBivar]
    have hvec : (![u, Yt u, 1] : Fin 3 → ℂ) = ![x true (φt u), y true (φt u), 1] := by
      ext k; fin_cases k <;> simp [Yt, hxu]
    rw [hvec, hu, mul_zero]
  let Qf : ℂ → ℂ := fun u ↦
    doubleQuot ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)) (Yf u) (Yt u) (Yf u)
  let Qt : ℂ → ℂ := fun u ↦
    doubleQuot ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)) (Yf u) (Yt u) (Yt u)
  have hdeg_fam : ∀ u, ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).natDegree = C.d :=
    fun u ↦ (P.fiber_monic_and_natDegree u).2
  have hQf_cont : ContinuousAt Qf x₀ :=
    continuousAt_doubleQuot_family hdeg_fam
      hYf_an.continuousAt hYt_an.continuousAt hYf_an.continuousAt
  have hQt_cont : ContinuousAt Qt x₀ :=
    continuousAt_doubleQuot_family hdeg_fam
      hYf_an.continuousAt hYt_an.continuousAt hYt_an.continuousAt
  have hQ0_val : Qf x₀ = fx₀.derivative.derivative.eval y₀ / 2 ∧
      Qt x₀ = fx₀.derivative.derivative.eval y₀ / 2 := by
    have h := two_mul_doubleQuot_diag fx₀ y₀
    have hQf0 : Qf x₀ = doubleQuot fx₀ y₀ y₀ y₀ := by simp [Qf, fx₀, hYf0, hYt0]
    have hQt0 : Qt x₀ = doubleQuot fx₀ y₀ y₀ y₀ := by simp [Qt, fx₀, hYf0, hYt0]
    constructor <;> [rw [hQf0]; rw [hQt0]] <;>
      (rw [eq_div_iff (two_ne_zero (α := ℂ))]; linear_combination h)
  set Q₀ : ℂ := fx₀.derivative.derivative.eval y₀ / 2
  have hQ₀_pos : 0 < ‖Q₀‖ := norm_pos_iff.mpr (div_ne_zero hfx₀_2 two_ne_zero)
  have hev_nhds : ∀ᶠ u in 𝓝 x₀,
      Yf u ∈ ball y₀ ε ∧ Yt u ∈ ball y₀ ε ∧
      ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).eval (Yf u) = 0 ∧
      ((monicBivar P.F₁C).map (Polynomial.evalRingHom u)).eval (Yt u) = 0 ∧
      ‖Q₀‖ / 2 ≤ ‖Qf u‖ ∧ ‖Qf u‖ ≤ 3 * ‖Q₀‖ / 2 ∧
      ‖Q₀‖ / 2 ≤ ‖Qt u‖ ∧ ‖Qt u‖ ≤ 3 * ‖Q₀‖ / 2 := by
    have h1 : ∀ᶠ u in 𝓝 x₀, Yf u ∈ ball y₀ ε :=
      hYf_an.continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds (by rw [hYf0]; exact mem_ball_self hε))
    have h2 : ∀ᶠ u in 𝓝 x₀, Yt u ∈ ball y₀ ε :=
      hYt_an.continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds (by rw [hYt0]; exact mem_ball_self hε))
    have h3 : ∀ᶠ u in 𝓝 x₀,
        ‖Q₀‖ / 2 ≤ ‖Qf u‖ ∧ ‖Qf u‖ ≤ 3 * ‖Q₀‖ / 2 := by
      obtain ⟨r, hr, hb⟩ :=
        Metric.continuousAt_iff.mp hQf_cont.norm (‖Q₀‖ / 2) (half_pos hQ₀_pos)
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with u hu
      have hd := hb hu; rw [hQ0_val.1, Real.dist_eq, abs_lt] at hd
      exact ⟨by linarith, by linarith⟩
    have h4 : ∀ᶠ u in 𝓝 x₀,
        ‖Q₀‖ / 2 ≤ ‖Qt u‖ ∧ ‖Qt u‖ ≤ 3 * ‖Q₀‖ / 2 := by
      obtain ⟨r, hr, hb⟩ :=
        Metric.continuousAt_iff.mp hQt_cont.norm (‖Q₀‖ / 2) (half_pos hQ₀_pos)
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with u hu
      have hd := hb hu; rw [hQ0_val.2, Real.dist_eq, abs_lt] at hd
      exact ⟨by linarith, by linarith⟩
    filter_upwards [h1, h2, hroot_f, hroot_t, h3, h4] with u a b c d e f
    exact ⟨a, b, c, d, e.1, e.2, f.1, f.2⟩
  have hev_punc : ∀ᶠ u in 𝓝[≠] x₀,
      ‖Δs‖ / 2 * ‖u - x₀‖ ≤ ‖Yf u - Yt u‖ ∧
      ‖Yf u - Yt u‖ ≤ 3 * ‖Δs‖ / 2 * ‖u - x₀‖ := by
    have hnorm := hdiff_slope.norm
    have hball_s := (Metric.tendsto_nhds.mp hnorm) (‖Δs‖ / 2) (half_pos hΔs_pos)
    filter_upwards [hball_s, self_mem_nhdsWithin] with u hu hne
    have hpos : 0 < ‖u - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [Real.dist_eq, abs_lt, norm_mul, norm_inv] at hu
    constructor
    · have hlo := mul_le_mul_of_nonneg_right
        (show ‖Δs‖ / 2 ≤ ‖u - x₀‖⁻¹ * ‖Yf u - Yt u‖ by linarith) hpos.le
      rwa [mul_assoc, mul_comm ‖Yf u - Yt u‖, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul] at hlo
    · have hhi := mul_le_mul_of_nonneg_right
        (show ‖u - x₀‖⁻¹ * ‖Yf u - Yt u‖ ≤ 3 * ‖Δs‖ / 2 by linarith) hpos.le
      rwa [mul_assoc, mul_comm ‖Yf u - Yt u‖, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul] at hhi
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hev_nhds
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_punc
  obtain ⟨δ₂, hδ₂, hball₂⟩ := hev_punc
  refine ⟨min δ₁ δ₂, (‖Δs‖ / 2) ^ 2 * (‖Q₀‖ / 2) ^ 2,
    (3 * ‖Δs‖ / 2) ^ 2 * (3 * ‖Q₀‖ / 2) ^ 2,
    lt_min hδ₁ hδ₂, by positivity, by positivity, fun u hu_pos hu_lt ↦ ?_⟩
  have hu1 : dist u x₀ < δ₁ := by
    rw [dist_eq_norm]; exact hu_lt.trans_le (min_le_left _ _)
  have hu2 : dist u x₀ < δ₂ := by
    rw [dist_eq_norm]; exact hu_lt.trans_le (min_le_right _ _)
  have hu_ne : u ≠ x₀ := fun h ↦ by subst h; simp at hu_pos
  obtain ⟨hYfε, hYtε, hrf, hrt, hQflo, hQfhi, hQtlo, hQthi⟩ := hball₁ hu1
  obtain ⟨hslo, hshi⟩ := hball₂ hu2 hu_ne
  have hY_ne : Yf u ≠ Yt u := fun h ↦ by
    rw [h, sub_self, norm_zero] at hslo
    have : 0 < ‖Δs‖ / 2 * ‖u - x₀‖ := by positivity
    linarith
  obtain ⟨hder_f, hder_t⟩ := derivative_eval_of_two_roots hrf hrt hY_ne
  refine ⟨{Yf u, Yt u}, Finset.card_pair hY_ne, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy2
    · exact ⟨hYfε, hrf⟩
    · rw [Finset.mem_singleton.mp hy2]; exact ⟨hYtε, hrt⟩
  · rw [Finset.prod_pair hY_ne, hder_f, hder_t, norm_mul, norm_mul, norm_sub_rev (Yt u) (Yf u)]
    have hprod_eq : ‖Yf u - Yt u‖ * ‖Qf u‖ * (‖Yf u - Yt u‖ * ‖Qt u‖) =
        ‖Yf u - Yt u‖ ^ 2 * (‖Qf u‖ * ‖Qt u‖) := by ring
    change _ ≤ ‖Yf u - Yt u‖ * ‖Qf u‖ * (‖Yf u - Yt u‖ * ‖Qt u‖)
    rw [hprod_eq]
    have hsq : (‖Δs‖ / 2) ^ 2 * ‖u - x₀‖ ^ 2 ≤ ‖Yf u - Yt u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hslo 2
    have hQ : (‖Q₀‖ / 2) ^ 2 ≤ ‖Qf u‖ * ‖Qt u‖ := by
      rw [sq]; exact mul_le_mul hQflo hQtlo (by positivity) (norm_nonneg _)
    calc (‖Δs‖ / 2) ^ 2 * (‖Q₀‖ / 2) ^ 2 * ‖u - x₀‖ ^ 2
        = ((‖Δs‖ / 2) ^ 2 * ‖u - x₀‖ ^ 2) * (‖Q₀‖ / 2) ^ 2 := by ring
      _ ≤ ‖Yf u - Yt u‖ ^ 2 * (‖Qf u‖ * ‖Qt u‖) :=
          mul_le_mul hsq hQ (by positivity) (sq_nonneg _)
  · rw [Finset.prod_pair hY_ne, hder_f, hder_t, norm_mul, norm_mul, norm_sub_rev (Yt u) (Yf u)]
    have hprod_eq : ‖Yf u - Yt u‖ * ‖Qf u‖ * (‖Yf u - Yt u‖ * ‖Qt u‖) =
        ‖Yf u - Yt u‖ ^ 2 * (‖Qf u‖ * ‖Qt u‖) := by ring
    change ‖Yf u - Yt u‖ * ‖Qf u‖ * (‖Yf u - Yt u‖ * ‖Qt u‖) ≤ _
    rw [hprod_eq]
    have hsq : ‖Yf u - Yt u‖ ^ 2 ≤ (3 * ‖Δs‖ / 2) ^ 2 * ‖u - x₀‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hshi 2
    have hQ : ‖Qf u‖ * ‖Qt u‖ ≤ (3 * ‖Q₀‖ / 2) ^ 2 := by
      rw [sq]; exact mul_le_mul hQfhi hQthi (norm_nonneg _) (by positivity)
    calc ‖Yf u - Yt u‖ ^ 2 * (‖Qf u‖ * ‖Qt u‖)
        ≤ ((3 * ‖Δs‖ / 2) ^ 2 * ‖u - x₀‖ ^ 2) * (3 * ‖Q₀‖ / 2) ^ 2 :=
          mul_le_mul hsq hQ (by positivity) (by positivity)
      _ = (3 * ‖Δs‖ / 2) ^ 2 * (3 * ‖Q₀‖ / 2) ^ 2 * ‖u - x₀‖ ^ 2 := by ring

/-! ### Exact multiplicity of `discPoly P.F₁C C.d` at every `x₀ : ℂ` -/

/-- Exact discriminant multiplicity theorem: at every `x₀ : ℂ`,
`(discPoly P.F₁C C.d).rootMultiplicity x₀` equals
`∑ y₀ ∈ (f x₀).roots.toFinset, polarBranchOrder C P x₀ y₀`. -/
theorem discPoly_rootMultiplicity_eq (C : NodalPlaneCurve) (P : GenericPolarFrame C) (x₀ : ℂ) :
    (discPoly P.F₁C C.d).rootMultiplicity x₀ =
      ∑ y₀ ∈ ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).roots.toFinset,
        polarBranchOrder C P x₀ y₀ := by
  let fx : ℂ → Polynomial ℂ := fun u ↦ (monicBivar P.F₁C).map (Polynomial.evalRingHom u)
  let R₀ : Finset ℂ := (fx x₀).roots.toFinset
  have hdisc_ne : discPoly P.F₁C C.d ≠ 0 := by
    have hfin_F₁C : {p : ℙ ℂ (Fin 3 → ℂ) | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
        p = Projectivization.mk ℂ v hv → IsSingularPoint P.F₁C v}.Finite := by
      let ψ : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 3 → ℂ) :=
        Projectivization.map (Matrix.mulVecLin P.MC.1) (by
          intro v₁ v₂ h
          have h1 := congrArg P.MC⁻¹.1.mulVec h
          simpa [Matrix.mulVec_mulVec, P.MC.inv_mul] using h1)
      have hψ_inj : Function.Injective ψ := by
        intro p₁ p₂ h
        induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
        induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
        refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, ?_⟩
        have h1 := congrArg P.MC⁻¹.1.mulVec hc
        simpa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, P.MC.inv_mul] using h1
      have hsub : ψ '' {p : ℙ ℂ (Fin 3 → ℂ) | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
          p = Projectivization.mk ℂ v hv → IsSingularPoint P.F₁C v} ⊆
          _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
        rintro _ ⟨p, hp, rfl⟩
        induction p using Projectivization.ind with | h v hv =>
        change Projectivization.mk ℂ (Matrix.mulVecLin P.MC.1 v) _ ∈
          _root_.AlgebraicGeometry.projComplexSingularSet C.F
        rw [_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF]
        have hs := hp v hv rfl
        rw [P.F₁C_eq, isSingularPoint_transformPoly_iff P.MC C.FC, NodalPlaneCurve.FC_eq] at hs
        simpa [Matrix.mulVecLin_apply] using hs
      exact (C.hfin_sing.subset hsub).of_finite_image hψ_inj.injOn
    exact discPoly_ne_zero P.F₁C_isHomogeneous P.eval_010_ne_zero hfin_F₁C
  -- Choose `ε > 0` so balls `ball y₀ ε` for `y₀ ∈ R₀` are pairwise disjoint.
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧
      Set.Pairwise (R₀ : Set ℂ) (fun a b ↦ Disjoint (ball a ε) (ball b ε)) := by
    let pairs := (R₀ ×ˢ R₀).filter (fun p ↦ p.1 ≠ p.2)
    by_cases hne : pairs.Nonempty
    · let dists : Finset ℝ := pairs.image (fun p ↦ dist p.1 p.2)
      let dmin : ℝ := dists.min' (hne.image _)
      have hdmin_pos : 0 < dmin := by
        obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem dists (hne.image _))
        change 0 < dists.min' (hne.image _)
        rw [← hpeq]
        exact dist_pos.mpr (Finset.mem_filter.mp hp).2
      refine ⟨dmin / 2, half_pos hdmin_pos, fun a ha b hb hab ↦ ?_⟩
      change Disjoint (ball a (dmin / 2)) (ball b (dmin / 2))
      rw [Set.disjoint_left]
      intro z hza hzb
      have hle : dmin ≤ dist a b := Finset.min'_le dists _ (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩)
      have htri : dist a b ≤ dist a z + dist z b := dist_triangle a z b
      rw [Metric.mem_ball, dist_comm] at hza
      rw [Metric.mem_ball] at hzb
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun a ha b hb hab ↦ ?_⟩
      have hmem : (a, b) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      rw [hne] at hmem
      exact absurd hmem (Finset.notMem_empty _)
  obtain ⟨ε, hε, hdisj⟩ := hε_ex
  -- Collect local root-splitting data for each `y₀ ∈ R₀`.
  have hsplit : ∀ y₀ ∈ R₀,
      ∃ (δ c₁ c₂ : ℝ), 0 < δ ∧ 0 < c₁ ∧ 0 < c₂ ∧
        ∀ u : ℂ, 0 < ‖u - x₀‖ → ‖u - x₀‖ < δ →
          ∃ S : Finset ℂ, S.card = (fx x₀).rootMultiplicity y₀ ∧
            (∀ y ∈ S, y ∈ ball y₀ ε ∧ (fx u).eval y = 0) ∧
            c₁ * ‖u - x₀‖ ^ polarBranchOrder C P x₀ y₀ ≤
              ∏ y ∈ S, ‖(fx u).derivative.eval y‖ ∧
            ∏ y ∈ S, ‖(fx u).derivative.eval y‖ ≤
              c₂ * ‖u - x₀‖ ^ polarBranchOrder C P x₀ y₀ := fun y₀ hy₀ ↦ by
    obtain ⟨hmon₀, _⟩ := P.fiber_monic_and_natDegree x₀
    have hroot : (fx x₀).eval y₀ = 0 :=
      (Polynomial.mem_roots hmon₀.ne_zero).mp (Multiset.mem_toFinset.mp hy₀)
    have hF0 : eval ![x₀, y₀, 1] P.F₁C = 0 := by
      rw [eval_map_monicBivar] at hroot
      exact (mul_eq_zero.mp hroot).resolve_left (inv_ne_zero P.eval_010_ne_zero)
    by_cases hsing : IsSingularPoint P.F₁C ![x₀, y₀, 1]
    · obtain ⟨hm2, hsp⟩ := node_rootMultiplicity_and_split P hsing
      have hord : polarBranchOrder C P x₀ y₀ = 2 := polarBranchOrder_of_isSingular P hsing
      simpa [fx, hm2, hord] using hsp ε hε
    · have hord : polarBranchOrder C P x₀ y₀ = (fx x₀).rootMultiplicity y₀ - 1 :=
        polarBranchOrder_of_not_isSingular P hsing
      simpa [fx, hord] using hasLocalRootSplit_smooth P hF0 hsing ε hε
  choose δf c₁f c₂f hδf hc₁f hc₂f hS using
    fun y₀ : {y // y ∈ R₀} ↦ hsplit y₀.1 y₀.2
  -- Combine over `y₀ ∈ R₀`.
  have hR₀_ne : R₀.Nonempty := by
    obtain ⟨_, hnd₀⟩ := P.fiber_monic_and_natDegree x₀
    have hcard : (fx x₀).roots.card = C.d := by
      rw [← (IsAlgClosed.splits (fx x₀)).natDegree_eq_card_roots, hnd₀]
    have hd := C.hd
    have hpos : 0 < (fx x₀).roots.card := by omega
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    exact ⟨y, Multiset.mem_toFinset.mpr hy⟩
  let R₀sub : Finset {y // y ∈ R₀} := R₀.attach
  have hR₀sub_ne : R₀sub.Nonempty := by
    obtain ⟨y, hy⟩ := hR₀_ne; exact ⟨⟨y, hy⟩, Finset.mem_attach _ _⟩
  let δs : Finset ℝ := R₀sub.image δf
  let δ : ℝ := δs.min' (hR₀sub_ne.image _)
  have hδ : 0 < δ := by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (Finset.min'_mem δs (hR₀sub_ne.image _))
    change 0 < δs.min' (hR₀sub_ne.image _)
    rw [← ha]; exact hδf a
  let C₁ : ℝ := ∏ a ∈ R₀sub, c₁f a
  let C₂ : ℝ := ∏ a ∈ R₀sub, c₂f a
  have hC₁ : 0 < C₁ := Finset.prod_pos fun a _ ↦ hc₁f a
  have hC₂ : 0 < C₂ := Finset.prod_pos fun a _ ↦ hc₂f a
  apply rootMultiplicity_eq_of_norm_bounds hdisc_ne x₀
    (∑ y₀ ∈ R₀, polarBranchOrder C P x₀ y₀) hC₁ hC₂ hδ
  intro u hu_pos hu_lt
  have hu_lt_each : ∀ a ∈ R₀sub, ‖u - x₀‖ < δf a := fun a ha ↦
    hu_lt.trans_le (Finset.min'_le δs _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  choose Sa hSa_card hSa_mem hSa_lo hSa_hi using
    fun a : {y // y ∈ R₀} ↦ hS a u hu_pos (hu_lt_each a (Finset.mem_attach _ _))
  have hpair : Set.PairwiseDisjoint (R₀sub : Set {y // y ∈ R₀}) Sa := fun a _ b _ hab ↦ by
    change Disjoint (Sa a) (Sa b)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    exact Set.disjoint_left.mp (hdisj a.2 b.2 hne) (hSa_mem a y hya).1 (hSa_mem b y hyb).1
  let S : Finset ℂ := R₀sub.biUnion Sa
  have hS_card : S.card = C.d := by
    rw [Finset.card_biUnion hpair]
    calc ∑ a ∈ R₀sub, (Sa a).card
        = ∑ a ∈ R₀sub, (fx x₀).rootMultiplicity a.1 :=
          Finset.sum_congr rfl fun a _ ↦ hSa_card a
      _ = ∑ y₀ ∈ R₀, (fx x₀).rootMultiplicity y₀ :=
          Finset.sum_attach R₀ (fun y₀ ↦ (fx x₀).rootMultiplicity y₀)
      _ = ∑ y₀ ∈ R₀, Multiset.count y₀ (fx x₀).roots :=
          Finset.sum_congr rfl fun y₀ _ ↦ (Polynomial.count_roots (fx x₀)).symm
      _ = (fx x₀).roots.card := Multiset.toFinset_sum_count_eq (fx x₀).roots
      _ = C.d := by
          obtain ⟨_, hnd₀⟩ := P.fiber_monic_and_natDegree x₀
          rw [← (IsAlgClosed.splits (fx x₀)).natDegree_eq_card_roots, hnd₀]
  have hS_val : S.val = (fx u).roots := by
    obtain ⟨hmon_u, hnd_u⟩ := P.fiber_monic_and_natDegree u
    have hle : S.val ≤ (fx u).roots := by
      rw [Multiset.le_iff_count]
      intro y
      by_cases hy : y ∈ S
      · rw [Multiset.count_eq_one_of_mem S.nodup hy]
        obtain ⟨a, -, hya⟩ := Finset.mem_biUnion.mp hy
        have hmem_r : y ∈ (fx u).roots :=
          (Polynomial.mem_roots hmon_u.ne_zero).mpr (hSa_mem a y hya).2
        exact Multiset.one_le_count_iff_mem.mpr hmem_r
      · rw [Multiset.count_eq_zero_of_notMem hy]; exact Nat.zero_le _
    have hcard_u : (fx u).roots.card = S.val.card := by
      rw [← (IsAlgClosed.splits (fx u)).natDegree_eq_card_roots, hnd_u]
      exact hS_card.symm
    exact Multiset.eq_of_le_of_card_le hle hcard_u.le
  have hdisc_norm : ‖(discPoly P.F₁C C.d).eval u‖ =
      ∏ a ∈ R₀sub, ∏ y ∈ Sa a, ‖(fx u).derivative.eval y‖ := by
    rw [P.eval_discPoly_eq_prod u, ← hS_val]
    change ‖∏ y ∈ S, (fx u).derivative.eval y‖ = _
    rw [norm_prod, Finset.prod_biUnion hpair]
  have hsum_ord : ∑ a ∈ R₀sub, polarBranchOrder C P x₀ a.1 =
      ∑ y₀ ∈ R₀, polarBranchOrder C P x₀ y₀ :=
    Finset.sum_attach R₀ (fun y₀ ↦ polarBranchOrder C P x₀ y₀)
  rw [hdisc_norm, ← hsum_ord]
  constructor
  · calc C₁ * ‖u - x₀‖ ^ (∑ a ∈ R₀sub, polarBranchOrder C P x₀ a.1)
        = (∏ a ∈ R₀sub, c₁f a) *
            ∏ a ∈ R₀sub, ‖u - x₀‖ ^ polarBranchOrder C P x₀ a.1 := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = ∏ a ∈ R₀sub, (c₁f a * ‖u - x₀‖ ^ polarBranchOrder C P x₀ a.1) := by
          rw [Finset.prod_mul_distrib]
      _ ≤ ∏ a ∈ R₀sub, ∏ y ∈ Sa a, ‖(fx u).derivative.eval y‖ :=
          Finset.prod_le_prod₀
            (fun a _ ↦ mul_nonneg (hc₁f a).le (pow_nonneg (norm_nonneg _) _))
            (fun a _ ↦ hSa_lo a)
  · calc ∏ a ∈ R₀sub, ∏ y ∈ Sa a, ‖(fx u).derivative.eval y‖
        ≤ ∏ a ∈ R₀sub, (c₂f a * ‖u - x₀‖ ^ polarBranchOrder C P x₀ a.1) :=
          Finset.prod_le_prod₀
            (fun a _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (fun a _ ↦ hSa_hi a)
      _ = (∏ a ∈ R₀sub, c₂f a) *
            ∏ a ∈ R₀sub, ‖u - x₀‖ ^ polarBranchOrder C P x₀ a.1 := by
          rw [Finset.prod_mul_distrib]
      _ = C₂ * ‖u - x₀‖ ^ (∑ a ∈ R₀sub, polarBranchOrder C P x₀ a.1) := by
          rw [Finset.prod_pow_eq_pow_sum]

end PaperLib.AlgebraicGeometry.Real.KleinSchuh

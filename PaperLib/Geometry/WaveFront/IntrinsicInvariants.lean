module

public import PaperLib.Geometry.WaveFront.CuspidalRecognition
public import PaperLib.Geometry.WaveFront.FrontCurvatures

/-!
# Intrinsic Singular Curves, Lines of Curvature, and Cuspidal-Edge Invariants

This module establishes the coordinate-free singular-curve, line-of-curvature, and cuspidal-edge
invariant infrastructure on smooth wave fronts under standard Lean axioms:

1. **Singular curves, 1D jet/contact reparametrization, and lines of curvature**:
   - `WaveFront.IsSingularCurveAt`: regular smooth curve parametrizing the singular locus
     `signedAreaDensity f ν = 0` through `p`, with existence
     (`IsFrontalOn.exists_isSingularCurveAt`) and adapted-chart horizontal decomposition
     (`IsFirstKindAdapted.singularCurve_chart_decomp`).
   - `WaveFront.iteratedDeriv_comp_vanishing`, `WaveFront.hasAkSingularityAt_comp_iff`,
     `WaveFront.deriv_comp_ne_zero_iff`, and `WaveFront.eventually_comp_diffeo1d_iff`: invariance
     of arbitrary-order 1D vanishing jets, $A_k$ singularities, and germ predicates under smooth 1D
     reparametrizations `τ` with `deriv τ t₀ ≠ 0`.
   - `WaveFront.IsLineOfCurvatureAt`: Rodrigues' characterization of a curve on a frontal whose
     image is a line of curvature, proved equivalent along a cuspidal edge to local vanishing of
     the cusp-directional torsion (`IsFirstKindAdapted.isLineOfCurvatureAt_iff_ceKappaT_eq_zero`).
2. **Chart invariance and canonical coordinate-free cuspidal-edge invariants**:
   - `WaveFront.IsFirstKindAdapted.ceKappaS_eq_tripleProduct3_on_axis` and
     `WaveFront.ceInvariants_chart_eq_on_axis`: exact equality of `ceKappaNu`, `ceKappaS`,
     `ceKappaC`, `ceKappaT`, and `ceKappaI` across positively oriented first-kind adapted charts.
   - `WaveFront.frontKappaNu`, `WaveFront.frontKappaS`, `WaveFront.frontKappaC`,
     `WaveFront.frontKappaT`, `WaveFront.frontKappaI`: canonical coordinate-free cuspidal-edge
     invariants at `p : ℝ²`, with `IsFirstKindAdapted.frontInvariants_eq_on_axis` and singular-curve
     jet/contact transport lemmas, plus standard Lean axioms positive and negative witnesses.

## Main declarations

* `WaveFront.IsSingularCurveAt`, `WaveFront.IsLineOfCurvatureAt`,
  `WaveFront.HasFirstKindFrontGermAt`
* `WaveFront.frontKappaNu`, `WaveFront.frontKappaS`, `WaveFront.frontKappaC`,
  `WaveFront.frontKappaT`, `WaveFront.frontKappaI`
* `WaveFront.ceInvariants_chart_eq_on_axis`,
  `WaveFront.IsFirstKindAdapted.frontInvariants_eq_on_axis`
* `WaveFront.IsFrontOn.frontKappaC_ne_zero`,
  `WaveFront.IsFrontOn.frontKappaI_eq_mul_of_deriv_frontKappaNu_eq_zero`
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Singular curves, 1D reparametrization of jets, and lines of curvature -/

/-- `γ : ℝ → ℝ²` is a regular smooth parametrization of the singular curve of `(f, ν)` at `t₀`
passing through `p` (`γ t₀ = p`, `deriv γ t₀ ≠ 0`, and `signedAreaDensity f ν (γ t) = 0` near
`t₀`). -/
def IsSingularCurveAt (f ν : ℝ² → ℝ³) (γ : ℝ → ℝ²) (t₀ : ℝ) (p : ℝ²) : Prop :=
  ContDiffAt ℝ ∞ γ t₀ ∧ γ t₀ = p ∧ deriv γ t₀ ≠ 0 ∧
    ∀ᶠ t in 𝓝 t₀, signedAreaDensity f ν (γ t) = 0

/-- Definitional unfolding of `WaveFront.IsSingularCurveAt`. -/
theorem isSingularCurveAt_def (f ν : ℝ² → ℝ³) (γ : ℝ → ℝ²) (t₀ : ℝ) (p : ℝ²) :
    IsSingularCurveAt f ν γ t₀ p ↔
      ContDiffAt ℝ ∞ γ t₀ ∧ γ t₀ = p ∧ deriv γ t₀ ≠ 0 ∧
        ∀ᶠ t in 𝓝 t₀, signedAreaDensity f ν (γ t) = 0 := Iff.rfl

/-- At every non-degenerate singular point `p ∈ dom` of a smooth frontal `(f, ν)`, there exists a
regular smooth singular curve `γ` passing through `p` at `0`. -/
theorem IsFrontalOn.exists_isSingularCurveAt {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontalOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (hnd : IsNonDegenerateSingularPoint f ν p) :
    ∃ γ : ℝ → ℝ², IsSingularCurveAt f ν γ 0 p := by
  obtain ⟨γ, δ, hδ, hγ_on, hγ0, hdγ, hγ_sing⟩ :=
    exists_regular_levelCurve_contDiffOn hf.isOpen hp hf.contDiffOn_signedAreaDensity hnd.1 hnd.2
  refine ⟨γ, hγ_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)),
    hγ0, hdγ, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with t ht
  exact (hγ_sing t ht).2

/-- For any `OpenPartialHomeomorph ℝ² ℝ²` that is `C^∞` on an open `U ⊆ ψ.source`, at every `q ∈ U`
with `planarJacDet ψ q ≠ 0`, the inverse `ψ.symm` is `C^∞` at `ψ q`. -/
theorem contDiffAt_symm_of_planarJacDet_ne_zero {ψ : OpenPartialHomeomorph ℝ² ℝ²} {U : Set ℝ²}
    {q : ℝ²} (hU : IsOpen U) (hU_src : U ⊆ ψ.source) (hψ_on : ContDiffOn ℝ ∞ ψ U)
    (hq : q ∈ U) (hJ : planarJacDet ψ q ≠ 0) :
    ContDiffAt ℝ ∞ ψ.symm (ψ q) := by
  have hq_src : q ∈ ψ.source := hU_src hq
  obtain ⟨φ, hφ_coe, hq_φsrc, _, hφs⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero (hψ_on.contDiffAt (hU.mem_nhds hq)) hJ
  have hsymm_q : ψ.symm (ψ q) = q := ψ.left_inv hq_src
  refine hφs.congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hq_src),
    (ψ.continuousAt_symm (ψ.map_source hq_src)).tendsto.eventually
      (hsymm_q ▸ φ.open_source.mem_nhds hq_φsrc)] with y hyt hyφ
  have h1 : φ (ψ.symm y) = y := by rw [congrFun hφ_coe]; exact ψ.right_inv hyt
  exact (φ.left_inv hyφ).symm.trans (congrArg φ.symm h1)

/-- In any positively oriented first-kind adapted chart `(ψ, U, h)` at `p` (`ψ p₀ = p`), any
singular curve `γ` at `(t₀, p)` pulls back locally to the horizontal axis `t ↦ (τ t, p₀ 1)` with
`ContDiffAt ℝ ∞ τ t₀`, `τ t₀ = p₀ 0`, and `deriv τ t₀ ≠ 0`. -/
theorem IsFirstKindAdapted.singularCurve_chart_decomp {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p p₀ : ℝ²}
    {ψ : OpenPartialHomeomorph ℝ² ℝ²} {U : Set ℝ²} {h : ℝ² → ℝ³}
    (hU : IsOpen U) (hp₀U : p₀ ∈ U) (hUsrc : U ⊆ ψ.source) (hmaps : MapsTo ψ U dom)
    (hψp₀ : ψ p₀ = p) (hψ_on : ContDiffOn ℝ ∞ ψ U)
    (hJpos : ∀ q ∈ U, 0 < planarJacDet ψ q)
    (ha : IsFirstKindAdapted (f ∘ ψ) (ν ∘ ψ) h U p₀)
    {γ : ℝ → ℝ²} {t₀ : ℝ} (hγ : IsSingularCurveAt f ν γ t₀ p) :
    let τ : ℝ → ℝ := fun t ↦ (ψ.symm (γ t)) 0
    ContDiffAt ℝ ∞ τ t₀ ∧ τ t₀ = p₀ 0 ∧ deriv τ t₀ ≠ 0 ∧
      ∀ᶠ t in 𝓝 t₀, toLp 2 ![τ t, p₀ 1] ∈ U ∧ γ t = ψ (toLp 2 ![τ t, p₀ 1]) := by
  intro τ
  obtain ⟨hγ_c, hγt₀, hdγ, hγ_sing⟩ := hγ
  have hψs : ContDiffAt ℝ ∞ ψ.symm p :=
    hψp₀ ▸ contDiffAt_symm_of_planarJacDet_ne_zero hU hUsrc hψ_on hp₀U (hJpos p₀ hp₀U).ne'
  have hp₀_src : p₀ ∈ ψ.source := hUsrc hp₀U
  have hp_tgt : p ∈ ψ.target := hψp₀ ▸ ψ.map_source hp₀_src
  have hsymm_p : ψ.symm p = p₀ := hψp₀ ▸ ψ.left_inv hp₀_src
  set γ' : ℝ → ℝ² := ψ.symm ∘ γ
  have hγ'_c : ContDiffAt ℝ ∞ γ' t₀ := (hγt₀ ▸ hψs).comp t₀ hγ_c
  have hγ't₀ : γ' t₀ = p₀ := by simp [γ', hγt₀, hsymm_p]
  have hP0 : ContDiff ℝ ∞ (fun v : ℝ² ↦ v 0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hP1 : ContDiff ℝ ∞ (fun v : ℝ² ↦ v 1) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hτ_c : ContDiffAt ℝ ∞ τ t₀ := hP0.contDiffAt.comp t₀ hγ'_c
  have hτt₀ : τ t₀ = p₀ 0 := by change γ' t₀ 0 = p₀ 0; rw [hγ't₀]
  have hψ_γ' : ψ ∘ γ' =ᶠ[𝓝 t₀] γ := by
    filter_upwards [hγ_c.continuousAt.tendsto.eventually (hγt₀ ▸ ψ.open_target.mem_nhds hp_tgt)]
      with t ht
    exact ψ.right_inv ht
  have hγ'_U : ∀ᶠ t in 𝓝 t₀, γ' t ∈ U :=
    hγ'_c.continuousAt.tendsto.eventually (hγ't₀ ▸ hU.mem_nhds hp₀U)
  have hγ'1_eq : ∀ᶠ t in 𝓝 t₀, γ' t 1 = p₀ 1 := by
    filter_upwards [hγ'_U, hψ_γ', hγ_sing] with t htU hψt hΛt
    change ψ (γ' t) = γ t at hψt
    have hf_d : DifferentiableAt ℝ f (ψ (γ' t)) :=
      (hf.isFrontalOn.contDiffOn_front.contDiffAt
        (hf.isFrontalOn.isOpen.mem_nhds (hmaps htU))).differentiableAt (by simp)
    have hψ_d : DifferentiableAt ℝ ψ (γ' t) :=
      (hψ_on.contDiffAt (hU.mem_nhds htU)).differentiableAt (by simp)
    have hcomp := signedAreaDensity_comp (ν := ν) hf_d hψ_d
    rw [hψt, hΛt, mul_zero, ha.signedAreaDensity_eq htU,
      ha.tripleProduct3_eq_sqrt_ceDet htU] at hcomp
    have hsq_ne : Real.sqrt (ceDet (f ∘ ψ) h (γ' t)) ≠ 0 :=
      (Real.sqrt_pos.mpr (ha.ceDet_pos htU).1).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_right hsq_ne)
  have hγ'_axis : ∀ᶠ t in 𝓝 t₀, γ' t = toLp 2 ![τ t, p₀ 1] := by
    filter_upwards [hγ'1_eq] with t ht1
    ext i; fin_cases i
    · simp [γ', τ]
    · simpa using ht1
  have hdτ : deriv τ t₀ ≠ 0 := by
    intro hdτ0
    have hdγ'1 : deriv (fun t ↦ γ' t 1) t₀ = 0 := by
      have hev : (fun t ↦ γ' t 1) =ᶠ[𝓝 t₀] fun _ ↦ p₀ 1 := hγ'1_eq
      rw [hev.deriv_eq, deriv_const]
    have hdγ'_zero : deriv γ' t₀ = 0 := by
      have heq : γ' = fun t ↦ τ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (γ' t 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        funext t; ext i; fin_cases i <;> simp [γ', τ]
      have hd1 : HasDerivAt (fun t ↦ τ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (deriv τ t₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t₀ :=
        (hτ_c.differentiableAt (by simp)).hasDerivAt.smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      have hd2 : HasDerivAt (fun t ↦ (γ' t 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          (deriv (fun t ↦ γ' t 1) t₀ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t₀ :=
        ((hP1.contDiffAt.comp t₀ hγ'_c).differentiableAt (by simp)).hasDerivAt.smul_const
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      have hd12 := hd1.add hd2
      change HasDerivAt (fun t ↦ τ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (γ' t 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) _ t₀ at hd12
      rw [heq, hd12.deriv, hdτ0, hdγ'1, zero_smul, zero_smul, add_zero]
    have hψ_d : DifferentiableAt ℝ ψ (γ' t₀) :=
      (hγ't₀ ▸ (hψ_on.contDiffAt (hU.mem_nhds hp₀U)).differentiableAt (by simp))
    have hd_eq : deriv γ t₀ = fderiv ℝ ψ (γ' t₀) (deriv γ' t₀) := by
      rw [← hψ_γ'.deriv_eq]
      exact fderiv_comp_deriv t₀ hψ_d (hγ'_c.differentiableAt (by simp))
    rw [hdγ'_zero, map_zero] at hd_eq
    exact hdγ hd_eq
  refine ⟨hτ_c, hτt₀, hdτ, ?_⟩
  filter_upwards [hγ'_U, hγ'_axis, hψ_γ'] with t htU hax hψt
  refine ⟨hax ▸ htU, ?_⟩
  rw [← hψt, Function.comp_apply, hax]

private lemma iteratedDeriv_succ_right (n : ℕ) (g : ℝ → ℝ) :
    iteratedDeriv (n + 1) g = iteratedDeriv n (deriv g) := by
  induction n with
  | zero => simp [iteratedDeriv_succ]
  | succ n ih => rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ]

private lemma iteratedDeriv_mul_vanish_aux {m g : ℝ → ℝ} {t₀ : ℝ} (k : ℕ)
    (hm : ContDiffAt ℝ ∞ m t₀) (hg : ContDiffAt ℝ ∞ g t₀)
    (hg0 : ∀ j ≤ k, iteratedDeriv j g t₀ = 0) :
    (∀ j ≤ k, iteratedDeriv j (fun t ↦ m t * g t) t₀ = 0) ∧
      iteratedDeriv (k + 1) (fun t ↦ m t * g t) t₀ = m t₀ * iteratedDeriv (k + 1) g t₀ := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have hmul := iteratedDeriv_mul (x := t₀)
      (hm.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞))
      (hg.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞))
    change iteratedDeriv j (m * g) t₀ = 0
    rw [hmul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hg0 (j - i) (Nat.sub_le_of_le_add (le_trans hj (Nat.le_add_right k i))), mul_zero]
  · have hmul := iteratedDeriv_mul (x := t₀)
      (hm.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))
      (hg.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))
    change iteratedDeriv (k + 1) (m * g) t₀ = m t₀ * iteratedDeriv (k + 1) g t₀
    rw [hmul, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      have hsub : k + 1 - i ≤ k := by omega
      rw [hg0 (k + 1 - i) hsub, mul_zero]
    · simp

/-- **1D vanishing-jet chain rule for all orders `k : ℕ`**: if `τ : ℝ → ℝ` is smooth at `t₀` and
`G : ℝ → ℝ` is smooth at `τ t₀` with `iteratedDeriv i G (τ t₀) = 0` for `1 ≤ i ≤ k`, then
`iteratedDeriv i (G ∘ τ) t₀ = 0` for `1 ≤ i ≤ k` and
`iteratedDeriv (k + 1) (G ∘ τ) t₀ = (deriv τ t₀) ^ (k + 1) * iteratedDeriv (k + 1) G (τ t₀)`. -/
theorem iteratedDeriv_comp_vanishing (k : ℕ) {τ G : ℝ → ℝ} {t₀ : ℝ}
    (hτ : ContDiffAt ℝ ∞ τ t₀) (hG : ContDiffAt ℝ ∞ G (τ t₀))
    (hvan : ∀ i, 1 ≤ i → i ≤ k → iteratedDeriv i G (τ t₀) = 0) :
    (∀ i, 1 ≤ i → i ≤ k → iteratedDeriv i (G ∘ τ) t₀ = 0) ∧
      iteratedDeriv (k + 1) (G ∘ τ) t₀ =
        (deriv τ t₀) ^ (k + 1) * iteratedDeriv (k + 1) G (τ t₀) := by
  induction k generalizing G with
  | zero =>
    refine ⟨fun i h1 h0 ↦ absurd (le_trans h1 h0) (by norm_num), ?_⟩
    simp only [zero_add, pow_one, iteratedDeriv_one]
    rw [deriv_comp t₀ (hG.differentiableAt (by simp)) (hτ.differentiableAt (by simp)), mul_comm]
  | succ k ih =>
    set G₁ : ℝ → ℝ := deriv G
    have hG₁ : ContDiffAt ℝ ∞ G₁ (τ t₀) := by
      have := hG.fderiv_right (m := ∞) (by simp)
      have heq : G₁ = fun u ↦ fderiv ℝ G u 1 := rfl
      rw [heq]
      exact this.clm_apply contDiffAt_const
    have hG₁_0 : G₁ (τ t₀) = 0 := by
      have := hvan 1 le_rfl (Nat.le_add_left 1 k)
      simpa [G₁, iteratedDeriv_one] using this
    have hG₁_van : ∀ j, 1 ≤ j → j ≤ k → iteratedDeriv j G₁ (τ t₀) = 0 := by
      intro j hj1 hjk
      have := hvan (j + 1) (by omega) (by omega)
      rwa [iteratedDeriv_succ_right] at this
    obtain ⟨hih_van, hih_top⟩ := ih hG₁ hG₁_van
    have hG₁_all : ∀ j ≤ k, iteratedDeriv j (G₁ ∘ τ) t₀ = 0 := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · simpa using hG₁_0
      · exact hih_van j hpos hj
    have hdτ_c : ContDiffAt ℝ ∞ (deriv τ) t₀ := by
      have := hτ.fderiv_right (m := ∞) (by simp)
      have heq : deriv τ = fun t ↦ fderiv ℝ τ t 1 := rfl
      rw [heq]
      exact this.clm_apply contDiffAt_const
    have hcomp_deriv : deriv (G ∘ τ) =ᶠ[𝓝 t₀] fun t ↦ deriv τ t * (G₁ ∘ τ) t := by
      have hτ_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ τ t :=
        ((hτ.of_le (by simp) : ContDiffAt ℝ 1 τ t₀).eventually (by simp)).mono
          fun _ ht ↦ ht.differentiableAt one_ne_zero
      have hG_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ G (τ t) :=
        hτ.continuousAt.tendsto.eventually
          (((hG.of_le (by simp) : ContDiffAt ℝ 1 G (τ t₀)).eventually (by simp)).mono
            fun _ hu ↦ hu.differentiableAt one_ne_zero)
      filter_upwards [hτ_ev, hG_ev] with t hτd hGd
      change deriv (G ∘ τ) t = deriv τ t * deriv G (τ t)
      rw [deriv_comp t hGd hτd, mul_comm]
    have hcomp_id (m : ℕ) :
        iteratedDeriv (m + 1) (G ∘ τ) t₀ =
          iteratedDeriv m (fun t ↦ deriv τ t * (G₁ ∘ τ) t) t₀ := by
      rw [iteratedDeriv_succ_right]
      exact hcomp_deriv.iteratedDeriv_eq m
    obtain ⟨hmul_van, hmul_top⟩ :=
      iteratedDeriv_mul_vanish_aux k hdτ_c (hG₁.comp t₀ hτ) hG₁_all
    refine ⟨fun i hi1 hik ↦ ?_, ?_⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [Nat.succ_eq_add_one, hcomp_id m]
      exact hmul_van m (by omega)
    · rw [hcomp_id (k + 1), hmul_top, hih_top, ← iteratedDeriv_succ_right (k + 1) G]
      ring

/-- Smooth 1D reparametrizations `τ` with `deriv τ t₀ ≠ 0` preserve `HasAkSingularityAt` for all
orders `k : ℕ`. -/
theorem hasAkSingularityAt_comp_iff (k : ℕ) {τ G : ℝ → ℝ} {t₀ : ℝ}
    (hτ : ContDiffAt ℝ ∞ τ t₀) (hdτ : deriv τ t₀ ≠ 0) (hG : ContDiffAt ℝ ∞ G (τ t₀)) :
    HasAkSingularityAt (G ∘ τ) t₀ k ↔ HasAkSingularityAt G (τ t₀) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    constructor
    · rintro ⟨hvan_comp, hne_comp⟩
      have hvan : ∀ i, 1 ≤ i → i ≤ k → iteratedDeriv i G (τ t₀) = 0 := by
        intro i hi1 hik
        by_contra hne
        -- Take the smallest `m` with `1 ≤ m ≤ i` and `iteratedDeriv m G (τ t₀) ≠ 0`.
        have hex : ∃ m, m ≤ k ∧ HasAkSingularityAt G (τ t₀) m := by
          classical
          let P : ℕ → Prop := fun m ↦ iteratedDeriv (m + 1) G (τ t₀) ≠ 0
          have hP0 : P (i - 1) := by dsimp only [P]; rwa [Nat.sub_add_cancel hi1]
          have hP : ∃ m, P m := ⟨i - 1, hP0⟩
          refine ⟨Nat.find hP, ?_, fun j hj1 hjk ↦ ?_, Nat.find_spec hP⟩
          · have hle : Nat.find hP ≤ i - 1 := Nat.find_min' hP hP0
            omega
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            exact not_not.mp (Nat.find_min hP (by omega : r < Nat.find hP))
        obtain ⟨m, hmk, hmAk⟩ := hex
        rcases lt_or_eq_of_le hmk with hlt | rfl
        · have hm_comp := (ih m hlt).mpr hmAk
          exact hm_comp.2 (hvan_comp (m + 1) (by omega) (by omega))
        · exact hne (hmAk.1 i hi1 hik)
      have htop := (iteratedDeriv_comp_vanishing k hτ hG hvan).2
      rw [htop] at hne_comp
      exact ⟨hvan, right_ne_zero_of_mul hne_comp⟩
    · rintro ⟨hvan, hne⟩
      obtain ⟨hvan_comp, htop⟩ := iteratedDeriv_comp_vanishing k hτ hG hvan
      exact ⟨hvan_comp, by rw [htop]; exact mul_ne_zero (pow_ne_zero _ hdτ) hne⟩

/-- Smooth 1D reparametrization invariance of `deriv (G ∘ τ) t₀ ≠ 0`. -/
theorem deriv_comp_ne_zero_iff {τ G : ℝ → ℝ} {t₀ : ℝ}
    (hτ : ContDiffAt ℝ ∞ τ t₀) (hdτ : deriv τ t₀ ≠ 0) (hG : ContDiffAt ℝ ∞ G (τ t₀)) :
    deriv (G ∘ τ) t₀ ≠ 0 ↔ deriv G (τ t₀) ≠ 0 := by
  rw [deriv_comp t₀ (hG.differentiableAt (by simp)) (hτ.differentiableAt (by simp))]
  exact mul_ne_zero_iff.trans (and_iff_left hdτ)

/-- Smooth 1D inverse function lemma: if `ContDiffAt ℝ ∞ τ t₀` and `deriv τ t₀ ≠ 0`, there exists a
smooth local right-inverse `σ` at `τ t₀` with `σ (τ t₀) = t₀` and
`∀ᶠ u in 𝓝 (τ t₀), τ (σ u) = u`. -/
theorem exists_smooth_local_rightInv_1d {τ : ℝ → ℝ} {t₀ : ℝ}
    (hτ : ContDiffAt ℝ ∞ τ t₀) (hdτ : deriv τ t₀ ≠ 0) :
    ∃ σ : ℝ → ℝ, ContDiffAt ℝ ∞ σ (τ t₀) ∧ σ (τ t₀) = t₀ ∧
      ∀ᶠ u in 𝓝 (τ t₀), τ (σ u) = u := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let p₀ : ℝ² := toLp 2 ![t₀, 0]
  have hp₀0 : P0 p₀ = t₀ := rfl
  let Ψ : ℝ² → ℝ² := fun q ↦
    τ (P0 q) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      P1 q • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hΨ_c : ContDiffAt ℝ ∞ Ψ p₀ :=
    (((hp₀0.symm ▸ hτ).comp p₀ P0.contDiff.contDiffAt).smul contDiffAt_const).add
      (P1.contDiff.contDiffAt.smul contDiffAt_const)
  have hΨ_u : partialU Ψ p₀ = deriv τ t₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [partialU_eq_deriv (hΨ_c.differentiableAt (by simp))]
    have hcurve : (fun s ↦ Ψ (toLp 2 ![s, p₀ 1])) =
        fun s ↦ τ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      funext s; ext i; fin_cases i <;> simp [Ψ, P0, P1, p₀]
    have hp₀0' : p₀ 0 = t₀ := rfl
    rw [hcurve, hp₀0',
      ((hτ.differentiableAt (by simp)).hasDerivAt.smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).deriv]
  have hΨ_v : partialV Ψ p₀ = (1 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [partialV_eq_deriv (hΨ_c.differentiableAt (by simp))]
    have hcurve : (fun s ↦ Ψ (toLp 2 ![p₀ 0, s])) =
        fun s ↦ τ t₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext s; ext i; fin_cases i <;> simp [Ψ, P0, P1, p₀]
    have hp₀1 : p₀ 1 = 0 := rfl
    rw [hcurve, hp₀1,
      (((hasDerivAt_id' (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
        (τ t₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).deriv]
  have hdet : planarJacDet Ψ p₀ ≠ 0 := by
    rw [planarJacDet_def, hΨ_u, hΨ_v]
    simpa using hdτ
  obtain ⟨φ, hφ_coe, hp₀_src, _, hφs⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΨ_c hdet
  have hΨp₀ : Ψ p₀ = toLp 2 ![τ t₀, 0] := by ext i; fin_cases i <;> simp [Ψ, P0, P1, p₀]
  have hφp₀ : φ p₀ = toLp 2 ![τ t₀, 0] := by rw [congrFun hφ_coe p₀, hΨp₀]
  let ι : ℝ → ℝ² := fun u ↦ u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hι_c : ContDiff ℝ ∞ ι := contDiff_id.smul contDiff_const
  have hι_eq : ι (τ t₀) = φ p₀ := by
    rw [hφp₀]; ext i; fin_cases i <;> simp [ι]
  let σ : ℝ → ℝ := fun u ↦ P0 (φ.symm (ι u))
  have hσ_c : ContDiffAt ℝ ∞ σ (τ t₀) :=
    P0.contDiff.contDiffAt.comp (τ t₀) ((hι_eq.trans (congrFun hφ_coe p₀) ▸ hφs).comp
      (τ t₀) hι_c.contDiffAt)
  have hσ_val : σ (τ t₀) = t₀ := by
    dsimp only [σ]
    rw [hι_eq, φ.left_inv hp₀_src]
    rfl
  refine ⟨σ, hσ_c, hσ_val, ?_⟩
  have htgt : φ p₀ ∈ φ.target := φ.map_source hp₀_src
  filter_upwards [hι_c.continuous.continuousAt.tendsto.eventually
    (hι_eq ▸ φ.open_target.mem_nhds htgt)] with u hu
  have hrinv : Ψ (φ.symm (ι u)) = ι u := by
    rw [← congrFun hφ_coe]; exact φ.right_inv hu
  simpa [Ψ, σ, P0, ι] using congrArg (fun v : ℝ² ↦ v 0) hrinv

/-- Any germ predicate `P : ℝ → Prop` is preserved under composition with a smooth local 1D
diffeomorphism `τ` (`deriv τ t₀ ≠ 0`). -/
theorem eventually_comp_diffeo1d_iff {P : ℝ → Prop} {τ : ℝ → ℝ} {t₀ : ℝ}
    (hτ : ContDiffAt ℝ ∞ τ t₀) (hdτ : deriv τ t₀ ≠ 0) :
    (∀ᶠ t in 𝓝 t₀, P (τ t)) ↔ (∀ᶠ u in 𝓝 (τ t₀), P u) := by
  refine ⟨fun h ↦ ?_, fun h ↦ hτ.continuousAt.tendsto.eventually h⟩
  obtain ⟨σ, hσ_c, hσ0, hrinv⟩ := exists_smooth_local_rightInv_1d hτ hdτ
  filter_upwards [hrinv, hσ_c.continuousAt.tendsto.eventually (hσ0 ▸ h)] with u hu hPu
  rwa [← hu]

/-- Rodrigues' characterization of a **line of curvature** at `t₀` on a frontal `(f, ν)`:
near `t₀`, `(ν ∘ γ)'(t)` is a scalar multiple of `(f ∘ γ)'(t)`. -/
def IsLineOfCurvatureAt (f ν : ℝ² → ℝ³) (γ : ℝ → ℝ²) (t₀ : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 t₀, ∃ k : ℝ, deriv (ν ∘ γ) t + k • deriv (f ∘ γ) t = 0

/-- Definitional unfolding of `WaveFront.IsLineOfCurvatureAt`. -/
theorem isLineOfCurvatureAt_def (f ν : ℝ² → ℝ³) (γ : ℝ → ℝ²) (t₀ : ℝ) :
    IsLineOfCurvatureAt f ν γ t₀ ↔
      ∀ᶠ t in 𝓝 t₀, ∃ k : ℝ, deriv (ν ∘ γ) t + k • deriv (f ∘ γ) t = 0 := Iff.rfl

/-- **Singular locus is a line of curvature iff `ceKappaT` vanishes along the singular axis**:
in any positively oriented first-kind adapted chart `(ψ, U, h)` at `p` (`ψ p₀ = p`), a singular
curve `γ` at `(t₀, p)` is a line of curvature of `(f, ν)` near `t₀` if and only if
`ceKappaT (f ∘ ψ) h (ν ∘ ψ) (u, p₀ 1) = 0` for all `u` near `p₀ 0`. -/
theorem IsFirstKindAdapted.isLineOfCurvatureAt_iff_ceKappaT_eq_zero
    {f ν : ℝ² → ℝ³} {dom : Set ℝ²} (hf : IsFrontOn f ν dom) {p p₀ : ℝ²}
    {ψ : OpenPartialHomeomorph ℝ² ℝ²} {U : Set ℝ²} {h : ℝ² → ℝ³}
    (hU : IsOpen U) (hp₀U : p₀ ∈ U) (hUsrc : U ⊆ ψ.source) (hmaps : MapsTo ψ U dom)
    (hψp₀ : ψ p₀ = p) (hψ_on : ContDiffOn ℝ ∞ ψ U)
    (hJpos : ∀ q ∈ U, 0 < planarJacDet ψ q)
    (ha : IsFirstKindAdapted (f ∘ ψ) (ν ∘ ψ) h U p₀)
    {γ : ℝ → ℝ²} {t₀ : ℝ} (hγ : IsSingularCurveAt f ν γ t₀ p) :
    IsLineOfCurvatureAt f ν γ t₀ ↔
      ∀ᶠ u in 𝓝 (p₀ 0), ceKappaT (f ∘ ψ) h (ν ∘ ψ) (toLp 2 ![u, p₀ 1]) = 0 := by
  obtain ⟨hτ_c, hτ0, hdτ, hdecomp⟩ :=
    ha.singularCurve_chart_decomp hf hU hp₀U hUsrc hmaps hψp₀ hψ_on hJpos hγ
  set τ : ℝ → ℝ := fun t ↦ (ψ.symm (γ t)) 0
  let ι : ℝ → ℝ² := fun u ↦ toLp 2 ![u, p₀ 1]
  have hf_eq : f ∘ γ =ᶠ[𝓝 t₀] (f ∘ ψ) ∘ (ι ∘ τ) :=
    hdecomp.mono fun t ⟨_, hγt⟩ ↦ by simp [ι, ← hγt]
  have hν_eq : ν ∘ γ =ᶠ[𝓝 t₀] (ν ∘ ψ) ∘ (ι ∘ τ) :=
    hdecomp.mono fun t ⟨_, hγt⟩ ↦ by simp [ι, ← hγt]
  have hdτ_ev : ∀ᶠ t in 𝓝 t₀, deriv τ t ≠ 0 := by
    have hdτ_cont : ContinuousAt (deriv τ) t₀ := by
      have := hτ_c.fderiv_right (m := ∞) (by simp)
      have heq : deriv τ = fun t ↦ fderiv ℝ τ t 1 := rfl
      rw [heq]; exact (this.clm_apply contDiffAt_const).continuousAt
    exact hdτ_cont.eventually_ne hdτ
  have hτ_diff_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ τ t :=
    ((hτ_c.of_le (by simp) : ContDiffAt ℝ 1 τ t₀).eventually (by simp)).mono
      fun _ ht ↦ ht.differentiableAt one_ne_zero
  have hpoint : ∀ᶠ t in 𝓝 t₀,
      (∃ k : ℝ, deriv (ν ∘ γ) t + k • deriv (f ∘ γ) t = 0) ↔
        ceKappaT (f ∘ ψ) h (ν ∘ ψ) (ι (τ t)) = 0 := by
    filter_upwards [hdecomp, hf_eq.eventually_nhds, hν_eq.eventually_nhds, hdτ_ev, hτ_diff_ev]
      with t ⟨htU, _⟩ hfev hνev hdτt hτdt
    have hf1_d : DifferentiableAt ℝ (f ∘ ψ) (ι (τ t)) :=
      (ha.contDiffOn_front.contDiffAt (hU.mem_nhds htU)).differentiableAt (by simp)
    have hν1_d : DifferentiableAt ℝ (ν ∘ ψ) (ι (τ t)) :=
      (ha.contDiffOn_normal.contDiffAt (hU.mem_nhds htU)).differentiableAt (by simp)
    have hιτ_d : HasDerivAt (ι ∘ τ)
        (deriv τ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
      have heq : ι ∘ τ = fun s ↦ τ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          p₀ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        funext s; ext i; fin_cases i <;> simp [ι]
      rw [heq]
      exact (hτdt.hasDerivAt.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
        (p₀ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hdf_t : deriv (f ∘ γ) t = deriv τ t • partialU (f ∘ ψ) (ι (τ t)) := by
      rw [Filter.EventuallyEq.deriv_eq hfev,
        (hf1_d.hasFDerivAt.comp_hasDerivAt t hιτ_d).deriv, map_smul, partialU_def]
    have hdν_t : deriv (ν ∘ γ) t = deriv τ t • partialU (ν ∘ ψ) (ι (τ t)) := by
      rw [Filter.EventuallyEq.deriv_eq hνev,
        (hν1_d.hasFDerivAt.comp_hasDerivAt t hιτ_d).deriv, map_smul, partialU_def]
    rw [hdf_t, hdν_t]
    obtain ⟨hD, hE, _⟩ := ha.ceDet_pos htU
    have hνu := (ha.weingarten_equations htU).1
    have hsq_ne : Real.sqrt (ceDet (f ∘ ψ) h (ι (τ t))) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    constructor
    · rintro ⟨k, hk⟩
      have hk' : partialU (ν ∘ ψ) (ι (τ t)) + k • partialU (f ∘ ψ) (ι (τ t)) = 0 := by
        have hsmul : deriv τ t • (partialU (ν ∘ ψ) (ι (τ t)) +
            k • partialU (f ∘ ψ) (ι (τ t))) = 0 := by
          rw [smul_add, smul_comm (deriv τ t) k]; exact hk
        exact (smul_eq_zero.mp hsmul).resolve_left hdτt
      rw [hνu] at hk'
      set c₁ := (ceF (f ∘ ψ) h (ι (τ t)) * ceM h (ν ∘ ψ) (ι (τ t)) -
        ceG h (ι (τ t)) * ceL (f ∘ ψ) (ν ∘ ψ) (ι (τ t))) / ceDet (f ∘ ψ) h (ι (τ t))
      set c₂ := (ceF (f ∘ ψ) h (ι (τ t)) * ceL (f ∘ ψ) (ν ∘ ψ) (ι (τ t)) -
        ceE (f ∘ ψ) (ι (τ t)) * ceM h (ν ∘ ψ) (ι (τ t))) / ceDet (f ∘ ψ) h (ι (τ t))
      have hcomb : (c₁ + k) • partialU (f ∘ ψ) (ι (τ t)) + c₂ • h (ι (τ t)) = 0 := by
        calc (c₁ + k) • partialU (f ∘ ψ) (ι (τ t)) + c₂ • h (ι (τ t))
            = (c₁ • partialU (f ∘ ψ) (ι (τ t)) + c₂ • h (ι (τ t))) +
                k • partialU (f ∘ ψ) (ι (τ t)) := by module
          _ = 0 := hk'
      have htp := ha.tripleProduct3_pos htU
      have hc₂0 : c₂ = 0 := by
        by_contra hc₂_ne
        have h1 : tripleProduct3 (partialU (f ∘ ψ) (ι (τ t)))
            ((c₁ + k) • partialU (f ∘ ψ) (ι (τ t)) + c₂ • h (ι (τ t))) ((ν ∘ ψ) (ι (τ t))) = 0 := by
          rw [hcomb]; simp [tripleProduct3_def]
        simp only [tripleProduct3_add_mid, tripleProduct3_smul_mid, tripleProduct3_self_left,
          mul_zero, zero_add] at h1
        exact mul_ne_zero hc₂_ne htp.ne' h1
      have hnum0 : ceE (f ∘ ψ) (ι (τ t)) * ceM h (ν ∘ ψ) (ι (τ t)) -
          ceF (f ∘ ψ) h (ι (τ t)) * ceL (f ∘ ψ) (ν ∘ ψ) (ι (τ t)) = 0 := by
        have := (div_eq_zero_iff.mp hc₂0).resolve_right hD.ne'
        linarith
      rw [ceKappaT_def, hnum0, zero_div]
    · intro hkt0
      have hnum0 : ceF (f ∘ ψ) h (ι (τ t)) * ceL (f ∘ ψ) (ν ∘ ψ) (ι (τ t)) -
          ceE (f ∘ ψ) (ι (τ t)) * ceM h (ν ∘ ψ) (ι (τ t)) = 0 := by
        rw [ceKappaT_def, div_eq_zero_iff] at hkt0
        linarith [hkt0.resolve_right (mul_ne_zero hE.ne' hsq_ne)]
      refine ⟨-((ceF (f ∘ ψ) h (ι (τ t)) * ceM h (ν ∘ ψ) (ι (τ t)) -
        ceG h (ι (τ t)) * ceL (f ∘ ψ) (ν ∘ ψ) (ι (τ t))) / ceDet (f ∘ ψ) h (ι (τ t))), ?_⟩
      rw [hνu, hnum0, zero_div, zero_smul, add_zero]
      module
  have hloc_iff : IsLineOfCurvatureAt f ν γ t₀ ↔
      ∀ᶠ t in 𝓝 t₀, ceKappaT (f ∘ ψ) h (ν ∘ ψ) (ι (τ t)) = 0 :=
    ⟨fun h ↦ (h.and hpoint).mono fun _ ⟨h1, h2⟩ ↦ h2.mp h1,
      fun h ↦ (h.and hpoint).mono fun _ ⟨h1, h2⟩ ↦ h2.mpr h1⟩
  rw [hloc_iff]
  have hcomp_iff := eventually_comp_diffeo1d_iff
    (P := fun u ↦ ceKappaT (f ∘ ψ) h (ν ∘ ψ) (toLp 2 ![u, p₀ 1]) = 0) hτ_c hdτ
  simpa [ι, hτ0] using hcomp_iff

/-! ### 2. Chart invariance and canonical coordinate-free cuspidal-edge invariants -/

/-- Along the singular axis `q 1 = p 1` of any `IsFirstKindAdapted f ν h U p`,
`ceKappaS f h q = tripleProduct3 (partialU f q) (partialU (partialU f) q) (ν q) /
‖partialU f q‖ ^ 3`. -/
theorem IsFirstKindAdapted.ceKappaS_eq_tripleProduct3_on_axis {f ν h : ℝ² → ℝ³} {U : Set ℝ²}
    {p q : ℝ²} (ha : IsFirstKindAdapted f ν h U p) (hq : q ∈ U) (hqv : q 1 = p 1) :
    ceKappaS f h q =
      tripleProduct3 (partialU f q) (partialU (partialU f) q) (ν q) / ‖partialU f q‖ ^ 3 := by
  obtain ⟨hD, hE, _⟩ := ha.ceDet_pos hq
  have hsqD_ne : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hfu_ne : ‖partialU f q‖ ≠ 0 := by
    have : ‖partialU f q‖ ^ 2 = ceE f q := by rw [ceE_def, real_inner_self_eq_norm_sq]
    exact fun h0 ↦ hE.ne' (by rw [← this, h0, sq]; ring)
  have hE32 : (ceE f q) ^ ((3 : ℝ) / 2) = ‖partialU f q‖ ^ 3 := by
    have hsq : ceE f q = ‖partialU f q‖ ^ 2 := by rw [ceE_def, real_inner_self_eq_norm_sq]
    have hnn : 0 ≤ ‖partialU f q‖ := norm_nonneg _
    rw [hsq, ← Real.rpow_natCast (‖partialU f q‖) 2, ← Real.rpow_mul hnn]
    norm_num
  have hfuu := (ha.second_partials hq).1
  have htp_ν : tripleProduct3 (partialU f q) (ν q) (ν q) = 0 := by
    rw [tripleProduct3_def, cross3_self, inner_zero_right]
  have htp : tripleProduct3 (partialU f q) (partialU (partialU f) q) (ν q) =
      (ceE f q) ^ ((3 : ℝ) / 2) * ceKappaS f h q := by
    rw [hfuu]
    simp only [tripleProduct3_add_mid, tripleProduct3_smul_mid, tripleProduct3_self_left, htp_ν,
      ha.tripleProduct3_eq_sqrt_ceDet hq, mul_zero, zero_add, add_zero]
    rw [ha.ceGamma211_eq_on_axis hq hqv]
    field_simp [hsqD_ne]
  rw [htp, hE32, mul_div_cancel_left₀ _ (pow_ne_zero 3 hfu_ne)]

/-- Helper: first four cuspidal-edge invariants (`ceKappaNu`, `ceKappaS`, `ceKappaC`, `ceKappaT`)
agree at matching axis points of any two positively oriented first-kind adapted charts. -/
private theorem ceInvariants4_chart_eq_on_axis {f ν : ℝ² → ℝ³}
    {ψ₁ ψ₂ : OpenPartialHomeomorph ℝ² ℝ²} {U₁ U₂ : Set ℝ²} {h₁ h₂ : ℝ² → ℝ³} {p₁ p₂ q₁ q₂ : ℝ²}
    (hU₁ : IsOpen U₁) (hψ₁_on : ContDiffOn ℝ ∞ ψ₁ U₁) (hJ₁ : ∀ q ∈ U₁, 0 < planarJacDet ψ₁ q)
    (ha₁ : IsFirstKindAdapted (f ∘ ψ₁) (ν ∘ ψ₁) h₁ U₁ p₁)
    (hU₂ : IsOpen U₂) (hU₂_src : U₂ ⊆ ψ₂.source)
    (hψ₂_on : ContDiffOn ℝ ∞ ψ₂ U₂) (hJ₂ : ∀ q ∈ U₂, 0 < planarJacDet ψ₂ q)
    (ha₂ : IsFirstKindAdapted (f ∘ ψ₂) (ν ∘ ψ₂) h₂ U₂ p₂)
    (hq₁ : q₁ ∈ U₁) (hq₁v : q₁ 1 = p₁ 1) (hq₂ : q₂ ∈ U₂) (hq₂v : q₂ 1 = p₂ 1)
    (hψeq : ψ₁ q₁ = ψ₂ q₂) :
    let Φ : ℝ² → ℝ² := ψ₂.symm ∘ ψ₁
    0 < partialU Φ q₁ 0 ∧
    ceKappaNu (f ∘ ψ₁) (ν ∘ ψ₁) q₁ = ceKappaNu (f ∘ ψ₂) (ν ∘ ψ₂) q₂ ∧
    ceKappaS (f ∘ ψ₁) h₁ q₁ = ceKappaS (f ∘ ψ₂) h₂ q₂ ∧
    ceKappaC (f ∘ ψ₁) h₁ (ν ∘ ψ₁) q₁ = ceKappaC (f ∘ ψ₂) h₂ (ν ∘ ψ₂) q₂ ∧
    ceKappaT (f ∘ ψ₁) h₁ (ν ∘ ψ₁) q₁ = ceKappaT (f ∘ ψ₂) h₂ (ν ∘ ψ₂) q₂ := by
  intro Φ
  have hψ₂s : ContDiffAt ℝ ∞ ψ₂.symm (ψ₁ q₁) :=
    hψeq.symm ▸ contDiffAt_symm_of_planarJacDet_ne_zero hU₂ hU₂_src hψ₂_on hq₂ (hJ₂ q₂ hq₂).ne'
  set f₁ := f ∘ ψ₁
  set ν₁ := ν ∘ ψ₁
  set f₂ := f ∘ ψ₂
  set ν₂ := ν ∘ ψ₂
  have hq₂_src : q₂ ∈ ψ₂.source := hU₂_src hq₂
  have hptgt₂ : ψ₁ q₁ ∈ ψ₂.target := hψeq ▸ ψ₂.map_source hq₂_src
  have hΦq₁ : Φ q₁ = q₂ := by dsimp [Φ]; rw [hψeq]; exact ψ₂.left_inv hq₂_src
  have hψ₁_c : ContDiffAt ℝ ∞ ψ₁ q₁ := hψ₁_on.contDiffAt (hU₁.mem_nhds hq₁)
  have hΦ_c : ContDiffAt ℝ ∞ Φ q₁ := hψ₂s.comp q₁ hψ₁_c
  have hψ₂_Φ : ψ₂ ∘ Φ =ᶠ[𝓝 q₁] ψ₁ := by
    filter_upwards [hψ₁_c.continuousAt.tendsto.eventually (ψ₂.open_target.mem_nhds hptgt₂)]
      with q hq
    exact ψ₂.right_inv hq
  have hf₁_eq : f₁ =ᶠ[𝓝 q₁] f₂ ∘ Φ := hψ₂_Φ.mono fun q hq ↦ congrArg f hq.symm
  have hν₁_eq : ν₁ =ᶠ[𝓝 q₁] ν₂ ∘ Φ := hψ₂_Φ.mono fun q hq ↦ congrArg ν hq.symm
  have hΦ_U₂ : ∀ᶠ q in 𝓝 q₁, Φ q ∈ U₂ :=
    hΦ_c.continuousAt.tendsto.eventually (hΦq₁ ▸ hU₂.mem_nhds hq₂)
  -- Jacobian identity `planarJacDet ψ₁ q₁ = planarJacDet ψ₂ q₂ * planarJacDet Φ q₁`.
  have hψ₂_c : ContDiffAt ℝ ∞ ψ₂ q₂ := hψ₂_on.contDiffAt (hU₂.mem_nhds hq₂)
  have hJΦ_pos : 0 < planarJacDet Φ q₁ := by
    have hcomp_J : planarJacDet (ψ₂ ∘ Φ) q₁ = planarJacDet ψ₂ q₂ * planarJacDet Φ q₁ := by
      simpa [hΦq₁] using planarJacDet_comp
        (hΦq₁.symm ▸ hψ₂_c.differentiableAt (by simp)) (hΦ_c.differentiableAt (by simp))
    have hcongr_J : planarJacDet (ψ₂ ∘ Φ) q₁ = planarJacDet ψ₁ q₁ := by
      rw [planarJacDet_def, planarJacDet_def, partialU_def, partialV_def,
        hψ₂_Φ.fderiv_eq (𝕜 := ℝ), ← partialU_def, ← partialV_def]
    rw [hcongr_J] at hcomp_J
    exact pos_of_mul_pos_right (hcomp_J ▸ hJ₁ q₁ hq₁) (hJ₂ q₂ hq₂).le
  -- Horizontal axis curve `r(t) = (q₁ 0 + t, p₁ 1)` in `U₁`.
  let r : ℝ → ℝ² := fun t ↦ toLp 2 ![q₁ 0 + t, p₁ 1]
  have hr0 : r 0 = q₁ := by
    ext i; fin_cases i
    · simp [r]
    · simpa [r] using hq₁v.symm
  have hr_c : ContDiff ℝ ∞ r := by
    have heq : r = fun t : ℝ ↦ (q₁ 0 + t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        p₁ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext t; ext i; fin_cases i <;> simp [r]
    rw [heq]; exact ((contDiff_const.add contDiff_id).smul contDiff_const).add contDiff_const
  have hdr : ∀ t : ℝ, HasDerivAt r (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
    intro t
    have heq : r = fun s : ℝ ↦ (q₁ 0 + s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        p₁ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext s; ext i; fin_cases i <;> simp [r]
    rw [heq]
    simpa using (((hasDerivAt_const t (q₁ 0)).add (hasDerivAt_id' t)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (p₁ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hΦr1 : ∀ᶠ t in 𝓝 (0 : ℝ), (Φ (r t)) 1 = p₂ 1 := by
    have hJΦ_ne : ∀ᶠ q in 𝓝 q₁, planarJacDet Φ q ≠ 0 :=
      (planarJacDet_contDiffAt hΦ_c).continuousAt.eventually_ne hJΦ_pos.ne'
    have hΦ_diff : ∀ᶠ q in 𝓝 q₁, DifferentiableAt ℝ Φ q :=
      ((hΦ_c.of_le (by simp) : ContDiffAt ℝ 1 Φ q₁).eventually (by simp)).mono
        fun _ hq ↦ hq.differentiableAt one_ne_zero
    have hev_q : ∀ᶠ q in 𝓝 q₁, q ∈ U₁ ∧ Φ q ∈ U₂ ∧ planarJacDet Φ q ≠ 0 ∧
        signedAreaDensity f₁ ν₁ q = planarJacDet Φ q * signedAreaDensity f₂ ν₂ (Φ q) := by
      filter_upwards [hU₁.mem_nhds hq₁, hΦ_U₂, hJΦ_ne, hΦ_diff,
        hf₁_eq.eventually_nhds, hν₁_eq.eventually_nhds] with q hqU₁ hqU₂ hJq hΦd hfeq hνeq
      refine ⟨hqU₁, hqU₂, hJq, ?_⟩
      have hf₂d : DifferentiableAt ℝ f₂ (Φ q) :=
        (ha₂.contDiffOn_front.contDiffAt (hU₂.mem_nhds hqU₂)).differentiableAt (by simp)
      have hcongr : signedAreaDensity f₁ ν₁ q = signedAreaDensity (f₂ ∘ Φ) (ν₂ ∘ Φ) q := by
        rw [signedAreaDensity_def, signedAreaDensity_def, partialU_def, partialV_def,
          Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hfeq, Filter.Eventually.self_of_nhds hνeq,
          ← partialU_def, ← partialV_def]
      rw [hcongr]
      exact signedAreaDensity_comp hf₂d hΦd
    filter_upwards [hr_c.continuous.continuousAt.tendsto.eventually (hr0 ▸ hev_q)]
      with t ⟨hrt₁, hrt₂, hJt, hΛt⟩
    have hr1 : (r t) 1 = p₁ 1 := rfl
    rw [ha₁.signedAreaDensity_eq hrt₁, hr1, sub_self, zero_mul] at hΛt
    have hΛ₂0 : signedAreaDensity f₂ ν₂ (Φ (r t)) = 0 :=
      (mul_eq_zero.mp hΛt.symm).resolve_left hJt
    rw [ha₂.signedAreaDensity_eq hrt₂, ha₂.tripleProduct3_eq_sqrt_ceDet hrt₂] at hΛ₂0
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hΛ₂0).resolve_right (Real.sqrt_pos.mpr (ha₂.ceDet_pos hrt₂).1).ne')
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hΦu1 : partialU Φ q₁ 1 = 0 := by
    have hd : deriv (fun t ↦ P1 (Φ (r t))) 0 = partialU Φ q₁ 1 := by
      have hΦr_d :=
        (hr0.symm ▸ hΦ_c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hdr 0)
      have h1 := (P1.hasFDerivAt.comp_hasDerivAt 0 hΦr_d).deriv
      simpa [Function.comp_def, hr0, partialU_def, P1] using h1
    have hev : (fun t ↦ P1 (Φ (r t))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ p₂ 1 := hΦr1
    rw [← hd, hev.deriv_eq, deriv_const]
  -- Chain rule for `partialV f₁` near `q₁` shows `partialV Φ q₁ 0 = 0`.
  have hfv_chain : partialV f₁ =ᶠ[𝓝 q₁] fun q ↦
      partialV Φ q 0 • partialU f₂ (Φ q) + partialV Φ q 1 • partialV f₂ (Φ q) := by
    have hΦ_diff : ∀ᶠ q in 𝓝 q₁, DifferentiableAt ℝ Φ q :=
      ((hΦ_c.of_le (by simp) : ContDiffAt ℝ 1 Φ q₁).eventually (by simp)).mono
        fun _ hq ↦ hq.differentiableAt one_ne_zero
    filter_upwards [hΦ_U₂, hΦ_diff, hf₁_eq.eventually_nhds] with q hqU₂ hΦd hfeq
    have hf₂d : DifferentiableAt ℝ f₂ (Φ q) :=
      (ha₂.contDiffOn_front.contDiffAt (hU₂.mem_nhds hqU₂)).differentiableAt (by simp)
    rw [partialV_def, Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hfeq, fderiv_comp q hf₂d hΦd,
      ContinuousLinearMap.comp_apply, ← partialV_def, fderiv_eq_partialU_add_partialV]
  have hΦv0 : partialV Φ q₁ 0 = 0 := by
    have h0 := hfv_chain.self_of_nhds
    dsimp only at h0
    rw [ha₁.partialV_eq hq₁, hq₁v, sub_self, zero_smul, hΦq₁,
      ha₂.partialV_eq hq₂, hq₂v, sub_self, zero_smul, smul_zero, add_zero] at h0
    have hfu₂_ne : partialU f₂ q₂ ≠ 0 := by
      intro hz
      have := (ha₂.ceDet_pos hq₂).2.1
      simp [ceE_def, hz] at this
    exact (smul_eq_zero.mp h0.symm).resolve_right hfu₂_ne
  set a := partialU Φ q₁ 0
  set b := partialV Φ q₁ 1
  have hab_pos : 0 < a * b := by
    simpa [planarJacDet_def, a, b, hΦu1, hΦv0] using hJΦ_pos
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul hab_pos.ne'
  have hf₂_c : ContDiffAt ℝ ∞ f₂ q₂ := ha₂.contDiffOn_front.contDiffAt (hU₂.mem_nhds hq₂)
  have hν₂_c : ContDiffAt ℝ ∞ ν₂ q₂ := ha₂.contDiffOn_normal.contDiffAt (hU₂.mem_nhds hq₂)
  have hfu₁ : partialU f₁ q₁ = a • partialU f₂ q₂ := by
    rw [partialU_def, hf₁_eq.fderiv_eq (𝕜 := ℝ),
      fderiv_comp q₁ (hΦq₁.symm ▸ hf₂_c.differentiableAt (by simp))
        (hΦ_c.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, ← partialU_def, hΦq₁,
      fderiv_eq_partialU_add_partialV, hΦu1, zero_smul, add_zero]
  have hνu₁ : partialU ν₁ q₁ = a • partialU ν₂ q₂ := by
    rw [partialU_def, hν₁_eq.fderiv_eq (𝕜 := ℝ),
      fderiv_comp q₁ (hΦq₁.symm ▸ hν₂_c.differentiableAt (by simp))
        (hΦ_c.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, ← partialU_def, hΦq₁,
      fderiv_eq_partialU_add_partialV, hΦu1, zero_smul, add_zero]
  have hνv₁ : partialV ν₁ q₁ = b • partialV ν₂ q₂ := by
    rw [partialV_def, hν₁_eq.fderiv_eq (𝕜 := ℝ),
      fderiv_comp q₁ (hΦq₁.symm ▸ hν₂_c.differentiableAt (by simp))
        (hΦ_c.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, ← partialV_def, hΦq₁,
      fderiv_eq_partialU_add_partialV, hΦv0, zero_smul, zero_add]
  have hν₁_val : ν₁ q₁ = ν₂ q₂ := by
    have := hν₁_eq.self_of_nhds
    simpa [hΦq₁] using this
  -- Compute `h₁ q₁ = d • partialU f₂ q₂ + b ^ 2 • h₂ q₂`.
  set d := partialV (fun q ↦ P0 (partialV Φ q)) q₁
  have hh₁_eq : h₁ q₁ = d • partialU f₂ q₂ + (b ^ 2) • h₂ q₂ := by
    have hfvv₁ : partialV (partialV f₁) q₁ = h₁ q₁ := by
      rw [(ha₁.basic_deriv_identities hq₁).2.1, hq₁v, sub_self, zero_smul, add_zero]
    have hfvv₂ : partialV (partialV f₂) q₂ = h₂ q₂ := by
      rw [(ha₂.basic_deriv_identities hq₂).2.1, hq₂v, sub_self, zero_smul, add_zero]
    have hΦv_c : ContDiffAt ℝ ∞ (partialV Φ) q₁ := hΦ_c.partialV (m := ∞) (by simp)
    have hc1 : DifferentiableAt ℝ (fun q ↦ P0 (partialV Φ q)) q₁ :=
      (P0.contDiff.contDiffAt.comp q₁ hΦv_c).differentiableAt (by simp)
    have hc2 : DifferentiableAt ℝ (fun q ↦ P1 (partialV Φ q)) q₁ :=
      (P1.contDiff.contDiffAt.comp q₁ hΦv_c).differentiableAt (by simp)
    have hg1 : DifferentiableAt ℝ (fun q ↦ partialU f₂ (Φ q)) q₁ :=
      ((hΦq₁.symm ▸ hf₂_c.partialU (m := ∞) (by simp)).comp q₁ hΦ_c).differentiableAt (by simp)
    have hg2 : DifferentiableAt ℝ (fun q ↦ partialV f₂ (Φ q)) q₁ :=
      ((hΦq₁.symm ▸ hf₂_c.partialV (m := ∞) (by simp)).comp q₁ hΦ_c).differentiableAt (by simp)
    have hfv₂_0 : partialV f₂ (Φ q₁) = 0 := by
      rw [hΦq₁, ha₂.partialV_eq hq₂, hq₂v, sub_self, zero_smul]
    have hg2_v : partialV (fun q ↦ partialV f₂ (Φ q)) q₁ = b • h₂ q₂ := by
      rw [partialV_def,
        show (fun q ↦ partialV f₂ (Φ q)) = (partialV f₂) ∘ Φ from rfl,
        fderiv_comp q₁ (hΦq₁.symm ▸ (hf₂_c.partialV (m := ∞) (by simp)).differentiableAt (by simp))
          (hΦ_c.differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, ← partialV_def, hΦq₁,
        fderiv_eq_partialU_add_partialV, hΦv0, zero_smul, zero_add, hfvv₂]
    rw [← hfvv₁, partialV_def, hfv_chain.fderiv_eq (𝕜 := ℝ), ← partialV_def]
    change partialV (fun q ↦ P0 (partialV Φ q) • partialU f₂ (Φ q) +
      P1 (partialV Φ q) • partialV f₂ (Φ q)) q₁ = _
    rw [partialV_add (hc1.fun_smul hg1) (hc2.fun_smul hg2),
      partialV_smul hc1 hg1, partialV_smul hc2 hg2]
    have hP0_0 : P0 (partialV Φ q₁) = 0 := hΦv0
    have hP1_b : P1 (partialV Φ q₁) = b := rfl
    rw [hP0_0, zero_smul, add_zero, hfv₂_0, smul_zero, zero_add, hP1_b, hg2_v, hΦq₁, smul_smul, sq]
  -- Deduce `0 < a` and `0 < b` from `tripleProduct3_pos`.
  have htp₁ : tripleProduct3 (partialU f₁ q₁) (h₁ q₁) (ν₁ q₁) =
      a * b ^ 2 * tripleProduct3 (partialU f₂ q₂) (h₂ q₂) (ν₂ q₂) := by
    rw [hfu₁, hh₁_eq, hν₁_val]
    simp only [tripleProduct3_smul_left, tripleProduct3_add_mid, tripleProduct3_smul_mid,
      tripleProduct3_self_left, mul_zero, zero_add]
    ring
  have ha_pos : 0 < a := by
    have hpos₁ := ha₁.tripleProduct3_pos hq₁
    rw [htp₁] at hpos₁
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hpos₁ (ha₂.tripleProduct3_pos hq₂).le)
      (sq_pos_of_ne_zero hb_ne).le
  have hb_pos : 0 < b := pos_of_mul_pos_right hab_pos ha_pos.le
  obtain ⟨hD₁, hE₁, _⟩ := ha₁.ceDet_pos hq₁
  obtain ⟨hD₂, hE₂, _⟩ := ha₂.ceDet_pos hq₂
  have hsqD₁_eq : Real.sqrt (ceDet f₁ h₁ q₁) = a * b ^ 2 * Real.sqrt (ceDet f₂ h₂ q₂) := by
    rw [← ha₁.tripleProduct3_eq_sqrt_ceDet hq₁, ← ha₂.tripleProduct3_eq_sqrt_ceDet hq₂, htp₁]
  have hD₁_eq : ceDet f₁ h₁ q₁ = a ^ 2 * b ^ 4 * ceDet f₂ h₂ q₂ := by
    rw [← Real.sq_sqrt hD₁.le, hsqD₁_eq]
    calc (a * b ^ 2 * Real.sqrt (ceDet f₂ h₂ q₂)) ^ 2
        = a ^ 2 * b ^ 4 * Real.sqrt (ceDet f₂ h₂ q₂) ^ 2 := by ring
      _ = a ^ 2 * b ^ 4 * ceDet f₂ h₂ q₂ := by rw [Real.sq_sqrt hD₂.le]
  have hE₁_eq : ceE f₁ q₁ = a ^ 2 * ceE f₂ q₂ := by
    rw [ceE_def, ceE_def, hfu₁, real_inner_smul_left, real_inner_smul_right]; ring
  have hL₁_eq : ceL f₁ ν₁ q₁ = a ^ 2 * ceL f₂ ν₂ q₂ := by
    rw [ceL_def, ceL_def, hfu₁, hνu₁, real_inner_smul_left, real_inner_smul_right]; ring
  have hF₁_eq : ceF f₁ h₁ q₁ = a * d * ceE f₂ q₂ + a * b ^ 2 * ceF f₂ h₂ q₂ := by
    simp only [ceF_def, ceE_def, hfu₁, hh₁_eq, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]; ring
  have hM₁_eq : ceM h₁ ν₁ q₁ = a * d * ceL f₂ ν₂ q₂ + a * b ^ 2 * ceM h₂ ν₂ q₂ := by
    simp only [ceM_def, ceL_def, hh₁_eq, hνu₁, inner_add_left, real_inner_smul_left,
      real_inner_smul_right]; ring
  have hN₁_eq : ceN h₁ ν₁ q₁ = b ^ 3 * ceN h₂ ν₂ q₂ := by
    have hfu₂_νv₂ : inner ℝ (partialU f₂ q₂) (partialV ν₂ q₂) = 0 := by
      rw [(ha₂.basic_deriv_identities hq₂).2.2.2.2.2.1, hq₂v, sub_self, neg_zero, zero_mul]
    simp only [ceN_def, hh₁_eq, hνv₁, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, hfu₂_νv₂]; ring
  -- 1. `ceKappaNu`
  have h_knu : ceKappaNu f₁ ν₁ q₁ = ceKappaNu f₂ ν₂ q₂ := by
    rw [ceKappaNu_def, ceKappaNu_def, hL₁_eq, hE₁_eq,
      mul_div_mul_left _ _ (sq_pos_of_pos ha_pos).ne']
  -- 2. `ceKappaT`
  have h_kt : ceKappaT f₁ h₁ ν₁ q₁ = ceKappaT f₂ h₂ ν₂ q₂ := by
    rw [ceKappaT_def, ceKappaT_def, hE₁_eq, hM₁_eq, hF₁_eq, hL₁_eq, hsqD₁_eq]
    have hsqD₂_ne : Real.sqrt (ceDet f₂ h₂ q₂) ≠ 0 := (Real.sqrt_pos.mpr hD₂).ne'
    field_simp [ha_pos.ne', hb_pos.ne', hE₂.ne', hsqD₂_ne]
    ring
  -- 3. `ceKappaC`
  have h_kc : ceKappaC f₁ h₁ ν₁ q₁ = ceKappaC f₂ h₂ ν₂ q₂ := by
    rw [ceKappaC_def, ceKappaC_def, hN₁_eq, hE₁_eq, hD₁_eq]
    have hquot : a ^ 2 * ceE f₂ q₂ / (a ^ 2 * b ^ 4 * ceDet f₂ h₂ q₂) =
        (b ^ 4)⁻¹ * (ceE f₂ q₂ / ceDet f₂ h₂ q₂) := by
      field_simp [ha_pos.ne', hb_pos.ne', hD₂.ne']
    have hb4_rpow : ((b ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (b ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast b 4, ← Real.rpow_mul hb_pos.le]
      norm_num [Real.rpow_natCast]
    rw [hquot, Real.mul_rpow (by positivity) (div_nonneg hE₂.le hD₂.le), hb4_rpow]
    field_simp [hb_pos.ne']
  -- 4. `ceKappaS`
  have h_ks : ceKappaS f₁ h₁ q₁ = ceKappaS f₂ h₂ q₂ := by
    rw [ha₁.ceKappaS_eq_tripleProduct3_on_axis hq₁ hq₁v,
      ha₂.ceKappaS_eq_tripleProduct3_on_axis hq₂ hq₂v]
    -- Compute `partialU (partialU f₁) q₁` along the horizontal axis `r(t)`.
    set α : ℝ → ℝ := fun t ↦ P0 (Φ (r t))
    have hα_c : ContDiffAt ℝ ∞ α 0 :=
      P0.contDiff.contDiffAt.comp 0 ((hr0.symm ▸ hΦ_c).comp 0 hr_c.contDiffAt)
    have hα0 : α 0 = q₂ 0 := by simp [α, hr0, hΦq₁, P0]
    have hdα0 : deriv α 0 = a := by
      have hΦr_d :=
        (hr0.symm ▸ hΦ_c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hdr 0)
      have hd := (P0.hasFDerivAt.comp_hasDerivAt 0 hΦr_d).deriv
      simpa [Function.comp_def, α, hr0, partialU_def, P0, a] using hd
    have hfu_r : (partialU f₁) ∘ r =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ deriv α t • partialU f₂ (toLp 2 ![α t, p₂ 1]) := by
      have hfu₁_chain : partialU f₁ =ᶠ[𝓝 q₁] fun q ↦
          P0 (partialU Φ q) • partialU f₂ (Φ q) + P1 (partialU Φ q) • partialV f₂ (Φ q) := by
        have hΦ_diff : ∀ᶠ q in 𝓝 q₁, DifferentiableAt ℝ Φ q :=
          ((hΦ_c.of_le (by simp) : ContDiffAt ℝ 1 Φ q₁).eventually (by simp)).mono
            fun _ hq ↦ hq.differentiableAt one_ne_zero
        filter_upwards [hΦ_U₂, hΦ_diff, hf₁_eq.eventually_nhds] with q hqU₂ hΦd hfeq
        have hf₂d : DifferentiableAt ℝ f₂ (Φ q) :=
          (ha₂.contDiffOn_front.contDiffAt (hU₂.mem_nhds hqU₂)).differentiableAt (by simp)
        rw [partialU_def, Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hfeq, fderiv_comp q hf₂d hΦd,
          ContinuousLinearMap.comp_apply, ← partialU_def, fderiv_eq_partialU_add_partialV]
        rfl
      have hΦ_diff_t : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ Φ (r t) :=
        hr_c.continuous.continuousAt.tendsto.eventually
          (hr0 ▸ ((hΦ_c.of_le (by simp) : ContDiffAt ℝ 1 Φ q₁).eventually (by simp)).mono
            fun _ hq ↦ hq.differentiableAt one_ne_zero)
      filter_upwards [hr_c.continuous.continuousAt.tendsto.eventually (hr0 ▸ hfu₁_chain),
        hr_c.continuous.continuousAt.tendsto.eventually (hr0 ▸ hΦ_U₂),
        hΦr1, hΦ_diff_t] with t hch htU₂ ht1 hΦdt
      have hax : Φ (r t) = toLp 2 ![α t, p₂ 1] := by
        ext i; fin_cases i
        · rfl
        · simpa using ht1
      have hfv₂_0 : partialV f₂ (Φ (r t)) = 0 := by
        rw [ha₂.partialV_eq htU₂, ht1, sub_self, zero_smul]
      have hdαt : deriv α t = P0 (partialU Φ (r t)) := by
        have hd := (P0.hasFDerivAt.comp_hasDerivAt t
          (hΦdt.hasFDerivAt.comp_hasDerivAt t (hdr t))).deriv
        simpa [Function.comp_def, α, partialU_def] using hd
      change partialU f₁ (r t) = _
      rw [hch, hfv₂_0, smul_zero, add_zero, hdαt, hax]
    let ι₂ : ℝ → ℝ² := fun u ↦ toLp 2 ![u, p₂ 1]
    have hι₂_c : ContDiff ℝ ∞ ι₂ := by
      have heq : ι₂ = fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          p₂ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        funext s; ext i; fin_cases i <;> simp [ι₂]
      rw [heq]; exact (contDiff_id.smul contDiff_const).add contDiff_const
    have hι₂_d : ∀ u : ℝ, HasDerivAt ι₂ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) u := by
      intro u
      have heq : ι₂ = fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          p₂ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        funext s; ext i; fin_cases i <;> simp [ι₂]
      rw [heq]
      simpa using ((hasDerivAt_id' u).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
        (p₂ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hι₂_q₂ : ι₂ (α 0) = q₂ := by
      rw [hα0]; ext i; fin_cases i
      · simp [ι₂]
      · simpa [ι₂] using hq₂v.symm
    have hdα_c : ContDiffAt ℝ ∞ (deriv α) 0 := by
      have := hα_c.fderiv_right (m := ∞) (by simp)
      have heq : deriv α = fun t ↦ fderiv ℝ α t 1 := rfl
      rw [heq]; exact this.clm_apply contDiffAt_const
    have hf₂u_d : DifferentiableAt ℝ (partialU f₂) (ι₂ (α 0)) :=
      hι₂_q₂.symm ▸ (hf₂_c.partialU (m := ∞) (by simp)).differentiableAt (by simp)
    have hfu₂_α_hd := hf₂u_d.hasFDerivAt.comp_hasDerivAt 0
      ((hι₂_d (α 0)).scomp 0 (hα_c.differentiableAt (by simp)).hasDerivAt)
    have hfu₂_α_deriv : deriv (fun t ↦ partialU f₂ (ι₂ (α t))) 0 =
        a • partialU (partialU f₂) q₂ := by
      simpa only [Function.comp_def, hι₂_q₂, hdα0, map_smul, ← partialU_def] using hfu₂_α_hd.deriv
    have hfu₂_α_diff : DifferentiableAt ℝ (fun t ↦ partialU f₂ (ι₂ (α t))) 0 :=
      hfu₂_α_hd.differentiableAt
    have hfuu₁ : partialU (partialU f₁) q₁ =
        deriv (deriv α) 0 • partialU f₂ q₂ + (a ^ 2) • partialU (partialU f₂) q₂ := by
      have hf₁_c : ContDiffAt ℝ ∞ f₁ q₁ := ha₁.contDiffOn_front.contDiffAt (hU₁.mem_nhds hq₁)
      have hlhs : deriv ((partialU f₁) ∘ r) 0 = partialU (partialU f₁) q₁ := by
        have h1 := ((hr0.symm ▸ (hf₁_c.partialU (m := ∞) (by simp)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hdr 0)).deriv
        simpa [hr0, partialU_def] using h1
      rw [← hlhs, hfu_r.deriv_eq]
      change deriv (fun t ↦ deriv α t • partialU f₂ (ι₂ (α t))) 0 = _
      rw [deriv_fun_smul (hdα_c.differentiableAt (by simp)) hfu₂_α_diff,
        hfu₂_α_deriv, hι₂_q₂, hdα0, smul_smul, ← sq, add_comm]
    have hnorm₁ : ‖partialU f₁ q₁‖ ^ 3 = a ^ 3 * ‖partialU f₂ q₂‖ ^ 3 := by
      rw [hfu₁, norm_smul, Real.norm_of_nonneg ha_pos.le, mul_pow]
    rw [hnorm₁, hfu₁, hfuu₁, hν₁_val]
    simp only [tripleProduct3_smul_left, tripleProduct3_add_mid, tripleProduct3_smul_mid,
      tripleProduct3_self_left, mul_zero, zero_add]
    have ha3_ne : a ^ 3 ≠ 0 := pow_ne_zero 3 ha_pos.ne'
    calc a ^ 2 * (a * tripleProduct3 (partialU f₂ q₂) (partialU (partialU f₂) q₂) (ν₂ q₂)) /
          (a ^ 3 * ‖partialU f₂ q₂‖ ^ 3)
        = a ^ 3 * tripleProduct3 (partialU f₂ q₂) (partialU (partialU f₂) q₂) (ν₂ q₂) /
            (a ^ 3 * ‖partialU f₂ q₂‖ ^ 3) := by ring
      _ = tripleProduct3 (partialU f₂ q₂) (partialU (partialU f₂) q₂) (ν₂ q₂) /
            ‖partialU f₂ q₂‖ ^ 3 := mul_div_mul_left _ _ ha3_ne
  exact ⟨ha_pos, h_knu, h_ks, h_kc, h_kt⟩

/-- **Chart invariance of all five cuspidal-edge invariants (`ceKappaNu`, `ceKappaS`, `ceKappaC`,
`ceKappaT`, `ceKappaI`)**: any two positively oriented first-kind adapted charts of `(f, ν)` give
identical values at matching singular-axis points. -/
theorem ceInvariants_chart_eq_on_axis {f ν : ℝ² → ℝ³}
    {ψ₁ ψ₂ : OpenPartialHomeomorph ℝ² ℝ²} {U₁ U₂ : Set ℝ²} {h₁ h₂ : ℝ² → ℝ³} {p₁ p₂ q₁ q₂ : ℝ²}
    (hU₁ : IsOpen U₁) (hψ₁_on : ContDiffOn ℝ ∞ ψ₁ U₁) (hJ₁ : ∀ q ∈ U₁, 0 < planarJacDet ψ₁ q)
    (ha₁ : IsFirstKindAdapted (f ∘ ψ₁) (ν ∘ ψ₁) h₁ U₁ p₁)
    (hU₂ : IsOpen U₂) (hU₂_src : U₂ ⊆ ψ₂.source)
    (hψ₂_on : ContDiffOn ℝ ∞ ψ₂ U₂) (hJ₂ : ∀ q ∈ U₂, 0 < planarJacDet ψ₂ q)
    (ha₂ : IsFirstKindAdapted (f ∘ ψ₂) (ν ∘ ψ₂) h₂ U₂ p₂)
    (hq₁ : q₁ ∈ U₁) (hq₁v : q₁ 1 = p₁ 1) (hq₂ : q₂ ∈ U₂) (hq₂v : q₂ 1 = p₂ 1)
    (hψeq : ψ₁ q₁ = ψ₂ q₂) :
    ceKappaNu (f ∘ ψ₁) (ν ∘ ψ₁) q₁ = ceKappaNu (f ∘ ψ₂) (ν ∘ ψ₂) q₂ ∧
    ceKappaS (f ∘ ψ₁) h₁ q₁ = ceKappaS (f ∘ ψ₂) h₂ q₂ ∧
    ceKappaC (f ∘ ψ₁) h₁ (ν ∘ ψ₁) q₁ = ceKappaC (f ∘ ψ₂) h₂ (ν ∘ ψ₂) q₂ ∧
    ceKappaT (f ∘ ψ₁) h₁ (ν ∘ ψ₁) q₁ = ceKappaT (f ∘ ψ₂) h₂ (ν ∘ ψ₂) q₂ ∧
    ceKappaI (f ∘ ψ₁) q₁ = ceKappaI (f ∘ ψ₂) q₂ := by
  obtain ⟨ha_pos, h_knu, h_ks, h_kc, h_kt⟩ :=
    ceInvariants4_chart_eq_on_axis hU₁ hψ₁_on hJ₁ ha₁
      hU₂ hU₂_src hψ₂_on hJ₂ ha₂ hq₁ hq₁v hq₂ hq₂v hψeq
  refine ⟨h_knu, h_ks, h_kc, h_kt, ?_⟩
  have hψ₂s : ContDiffAt ℝ ∞ ψ₂.symm (ψ₁ q₁) :=
    hψeq.symm ▸ contDiffAt_symm_of_planarJacDet_ne_zero hU₂ hU₂_src hψ₂_on hq₂ (hJ₂ q₂ hq₂).ne'
  set Φ : ℝ² → ℝ² := ψ₂.symm ∘ ψ₁
  set a := partialU Φ q₁ 0
  have hq₂_src : q₂ ∈ ψ₂.source := hU₂_src hq₂
  have hptgt₂ : ψ₁ q₁ ∈ ψ₂.target := hψeq ▸ ψ₂.map_source hq₂_src
  have hΦq₁ : Φ q₁ = q₂ := by dsimp [Φ]; rw [hψeq]; exact ψ₂.left_inv hq₂_src
  have hψ₁_c : ContDiffAt ℝ ∞ ψ₁ q₁ := hψ₁_on.contDiffAt (hU₁.mem_nhds hq₁)
  have hΦ_c : ContDiffAt ℝ ∞ Φ q₁ := hψ₂s.comp q₁ hψ₁_c
  let r : ℝ → ℝ² := fun t ↦ toLp 2 ![q₁ 0 + t, p₁ 1]
  have hr0 : r 0 = q₁ := by
    ext i; fin_cases i
    · simp [r]
    · simpa [r] using hq₁v.symm
  have hr_c : ContDiff ℝ ∞ r := by
    have heq : r = fun t : ℝ ↦ (q₁ 0 + t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        p₁ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext t; ext i; fin_cases i <;> simp [r]
    rw [heq]; exact ((contDiff_const.add contDiff_id).smul contDiff_const).add contDiff_const
  have hdr : ∀ t : ℝ, HasDerivAt r (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
    intro t
    have heq : r = fun s : ℝ ↦ (q₁ 0 + s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        p₁ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext s; ext i; fin_cases i <;> simp [r]
    rw [heq]
    simpa using (((hasDerivAt_const t (q₁ 0)).add (hasDerivAt_id' t)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (p₁ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hψ₂_Φ : ψ₂ ∘ Φ =ᶠ[𝓝 q₁] ψ₁ := by
    filter_upwards [hψ₁_c.continuousAt.tendsto.eventually (ψ₂.open_target.mem_nhds hptgt₂)]
      with q hq
    exact ψ₂.right_inv hq
  have hΦ_U₂ : ∀ᶠ q in 𝓝 q₁, Φ q ∈ U₂ :=
    hΦ_c.continuousAt.tendsto.eventually (hΦq₁ ▸ hU₂.mem_nhds hq₂)
  have hJΦ_ne : ∀ᶠ q in 𝓝 q₁, planarJacDet Φ q ≠ 0 := by
    have hψ₂_c : ContDiffAt ℝ ∞ ψ₂ q₂ := hψ₂_on.contDiffAt (hU₂.mem_nhds hq₂)
    have hcomp_J : planarJacDet (ψ₂ ∘ Φ) q₁ = planarJacDet ψ₂ q₂ * planarJacDet Φ q₁ := by
      simpa [hΦq₁] using planarJacDet_comp
        (hΦq₁.symm ▸ hψ₂_c.differentiableAt (by simp)) (hΦ_c.differentiableAt (by simp))
    have hcongr_J : planarJacDet (ψ₂ ∘ Φ) q₁ = planarJacDet ψ₁ q₁ := by
      rw [planarJacDet_def, planarJacDet_def, partialU_def, partialV_def,
        hψ₂_Φ.fderiv_eq (𝕜 := ℝ), ← partialU_def, ← partialV_def]
    rw [hcongr_J] at hcomp_J
    have hJΦ0 : planarJacDet Φ q₁ ≠ 0 := right_ne_zero_of_mul (hcomp_J ▸ (hJ₁ q₁ hq₁).ne')
    exact (planarJacDet_contDiffAt hΦ_c).continuousAt.eventually_ne hJΦ0
  have hΦr1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      r t ∈ U₁ ∧ Φ (r t) ∈ U₂ ∧ (Φ (r t)) 1 = p₂ 1 ∧ ψ₁ (r t) = ψ₂ (Φ (r t)) := by
    have hΦ_diff : ∀ᶠ q in 𝓝 q₁, DifferentiableAt ℝ Φ q :=
      ((hΦ_c.of_le (by simp) : ContDiffAt ℝ 1 Φ q₁).eventually (by simp)).mono
        fun _ hq ↦ hq.differentiableAt one_ne_zero
    have hf₁_eq : (f ∘ ψ₁) =ᶠ[𝓝 q₁] (f ∘ ψ₂) ∘ Φ := hψ₂_Φ.mono fun q hq ↦ congrArg f hq.symm
    have hν₁_eq : (ν ∘ ψ₁) =ᶠ[𝓝 q₁] (ν ∘ ψ₂) ∘ Φ := hψ₂_Φ.mono fun q hq ↦ congrArg ν hq.symm
    have hev_q : ∀ᶠ q in 𝓝 q₁, q ∈ U₁ ∧ Φ q ∈ U₂ ∧ planarJacDet Φ q ≠ 0 ∧ ψ₂ (Φ q) = ψ₁ q ∧
        signedAreaDensity (f ∘ ψ₁) (ν ∘ ψ₁) q =
          planarJacDet Φ q * signedAreaDensity (f ∘ ψ₂) (ν ∘ ψ₂) (Φ q) := by
      filter_upwards [hU₁.mem_nhds hq₁, hΦ_U₂, hJΦ_ne, hψ₂_Φ, hΦ_diff,
        hf₁_eq.eventually_nhds, hν₁_eq.eventually_nhds]
        with q hqU₁ hqU₂ hJq hψq hΦd hfeq hνeq
      refine ⟨hqU₁, hqU₂, hJq, hψq, ?_⟩
      have hf₂d : DifferentiableAt ℝ (f ∘ ψ₂) (Φ q) :=
        (ha₂.contDiffOn_front.contDiffAt (hU₂.mem_nhds hqU₂)).differentiableAt (by simp)
      have hcongr : signedAreaDensity (f ∘ ψ₁) (ν ∘ ψ₁) q =
          signedAreaDensity ((f ∘ ψ₂) ∘ Φ) ((ν ∘ ψ₂) ∘ Φ) q := by
        rw [signedAreaDensity_def, signedAreaDensity_def, partialU_def, partialV_def,
          Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hfeq, Filter.Eventually.self_of_nhds hνeq,
          ← partialU_def, ← partialV_def]
      rw [hcongr]
      exact signedAreaDensity_comp hf₂d hΦd
    filter_upwards [hr_c.continuous.continuousAt.tendsto.eventually (hr0 ▸ hev_q)]
      with t ⟨hrt₁, hrt₂, hJt, hψt, hΛt⟩
    have hr1 : (r t) 1 = p₁ 1 := rfl
    rw [ha₁.signedAreaDensity_eq hrt₁, hr1, sub_self, zero_mul] at hΛt
    have hΛ₂0 : signedAreaDensity (f ∘ ψ₂) (ν ∘ ψ₂) (Φ (r t)) = 0 :=
      (mul_eq_zero.mp hΛt.symm).resolve_left hJt
    rw [ha₂.signedAreaDensity_eq hrt₂, ha₂.tripleProduct3_eq_sqrt_ceDet hrt₂] at hΛ₂0
    have ht1 : (Φ (r t)) 1 = p₂ 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp hΛ₂0).resolve_right (Real.sqrt_pos.mpr (ha₂.ceDet_pos hrt₂).1).ne')
    exact ⟨hrt₁, hrt₂, ht1, hψt.symm⟩
  have hknu_ev : (ceKappaNu (f ∘ ψ₁) (ν ∘ ψ₁)) ∘ r =ᶠ[𝓝 (0 : ℝ)]
      (ceKappaNu (f ∘ ψ₂) (ν ∘ ψ₂)) ∘ Φ ∘ r := by
    filter_upwards [hΦr1] with t ⟨hrt₁, hrt₂, ht1, hψt⟩
    exact (ceInvariants4_chart_eq_on_axis hU₁ hψ₁_on hJ₁ ha₁
      hU₂ hU₂_src hψ₂_on hJ₂ ha₂ hrt₁ rfl hrt₂ ht1 hψt).2.1
  have hΦu1 : partialU Φ q₁ 1 = 0 := by
    let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    have hd : deriv (fun t ↦ P1 (Φ (r t))) 0 = partialU Φ q₁ 1 := by
      have hΦr_d :=
        (hr0.symm ▸ hΦ_c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hdr 0)
      have h1 := (P1.hasFDerivAt.comp_hasDerivAt 0 hΦr_d).deriv
      simpa [Function.comp_def, hr0, partialU_def, P1] using h1
    have hev : (fun t ↦ P1 (Φ (r t))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ p₂ 1 :=
      hΦr1.mono fun _ h ↦ h.2.2.1
    rw [← hd, hev.deriv_eq, deriv_const]
  have hknu₁_c : ContDiffAt ℝ ∞ (ceKappaNu (f ∘ ψ₁) (ν ∘ ψ₁)) q₁ := by
    obtain ⟨hEc, _, _, _, hLc, _, _⟩ := ha₁.contDiffOn_fundamentals
    exact (hLc.contDiffAt (hU₁.mem_nhds hq₁)).div (hEc.contDiffAt (hU₁.mem_nhds hq₁))
      (ha₁.ceDet_pos hq₁).2.1.ne'
  have hknu₂_c : ContDiffAt ℝ ∞ (ceKappaNu (f ∘ ψ₂) (ν ∘ ψ₂)) q₂ := by
    obtain ⟨hEc, _, _, _, hLc, _, _⟩ := ha₂.contDiffOn_fundamentals
    exact (hLc.contDiffAt (hU₂.mem_nhds hq₂)).div (hEc.contDiffAt (hU₂.mem_nhds hq₂))
      (ha₂.ceDet_pos hq₂).2.1.ne'
  have hknu_u : partialU (ceKappaNu (f ∘ ψ₁) (ν ∘ ψ₁)) q₁ =
      a * partialU (ceKappaNu (f ∘ ψ₂) (ν ∘ ψ₂)) q₂ := by
    have hlhs : HasDerivAt ((ceKappaNu (f ∘ ψ₁) (ν ∘ ψ₁)) ∘ r)
        (partialU (ceKappaNu (f ∘ ψ₁) (ν ∘ ψ₁)) q₁) 0 := by
      have h1 := (hr0.symm ▸ hknu₁_c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        (hdr 0)
      simpa [hr0, partialU_def] using h1
    have hΦr_d : HasDerivAt (Φ ∘ r) (partialU Φ q₁) 0 := by
      have h1 := (hr0.symm ▸ hΦ_c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hdr 0)
      simpa [hr0, partialU_def] using h1
    have hrhs : HasDerivAt ((ceKappaNu (f ∘ ψ₂) (ν ∘ ψ₂)) ∘ Φ ∘ r)
        (a * partialU (ceKappaNu (f ∘ ψ₂) (ν ∘ ψ₂)) q₂) 0 := by
      have hΦr0 : (Φ ∘ r) 0 = q₂ := by simp [hr0, hΦq₁]
      have h1 := (hΦr0.symm ▸ hknu₂_c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        hΦr_d
      simpa [hr0, hΦq₁, fderiv_eq_partialU_add_partialV, hΦu1, a] using h1
    rw [← hlhs.deriv, hknu_ev.deriv_eq, hrhs.deriv]
  have hsqE₁ : Real.sqrt (ceE (f ∘ ψ₁) q₁) = a * Real.sqrt (ceE (f ∘ ψ₂) q₂) := by
    have hf₂_c : ContDiffAt ℝ ∞ (f ∘ ψ₂) q₂ := ha₂.contDiffOn_front.contDiffAt (hU₂.mem_nhds hq₂)
    have hf₁_eq : (f ∘ ψ₁) =ᶠ[𝓝 q₁] (f ∘ ψ₂) ∘ Φ := hψ₂_Φ.mono fun q hq ↦ congrArg f hq.symm
    have hfu₁ : partialU (f ∘ ψ₁) q₁ = a • partialU (f ∘ ψ₂) q₂ := by
      rw [partialU_def, hf₁_eq.fderiv_eq (𝕜 := ℝ),
        fderiv_comp q₁ (hΦq₁.symm ▸ hf₂_c.differentiableAt (by simp))
          (hΦ_c.differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, ← partialU_def, hΦq₁,
        fderiv_eq_partialU_add_partialV, hΦu1, zero_smul, add_zero]
    have hE₁_eq : ceE (f ∘ ψ₁) q₁ = a ^ 2 * ceE (f ∘ ψ₂) q₂ := by
      rw [ceE_def, ceE_def, hfu₁, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hE₁_eq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_pos.le]
  rw [ha₁.ceKappaI_eq_mul_add_deriv hq₁ hq₁v, ha₂.ceKappaI_eq_mul_add_deriv hq₂ hq₂v,
    h_kt, h_ks, hknu_u, hsqE₁, mul_div_mul_left _ _ ha_pos.ne']

/-- Along the singular axis `q 1 = p₀ 1` of any `IsFirstKindAdapted f ν h U p₀`, the cuspidal
curvature `ceKappaC f h ν q` is nonzero. -/
theorem IsFirstKindAdapted.ceKappaC_ne_zero_on_axis {f ν h : ℝ² → ℝ³} {U : Set ℝ²}
    {p₀ q : ℝ²} (ha : IsFirstKindAdapted f ν h U p₀) (hq : q ∈ U) (hqv : q 1 = p₀ 1) :
    ceKappaC f h ν q ≠ 0 := by
  obtain ⟨hD, hE, _⟩ := ha.ceDet_pos hq
  rw [ceKappaC_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ha.ceN_ne_zero_on_axis hq hqv))
    (Real.rpow_pos_of_pos (div_pos hE hD) _).ne'

/-- Existence of an open wave-front neighborhood around `p` on which `p` is a first-kind
non-degenerate singular point. -/
def HasFirstKindFrontGermAt (f ν : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  ∃ dom : Set ℝ², IsFrontOn f ν dom ∧ p ∈ dom ∧ IsFirstKindNonDegenerateAt f ν p

/-- Definitional unfolding of `WaveFront.HasFirstKindFrontGermAt`. -/
theorem hasFirstKindFrontGermAt_def (f ν : ℝ² → ℝ³) (p : ℝ²) :
    HasFirstKindFrontGermAt f ν p ↔
      ∃ dom : Set ℝ², IsFrontOn f ν dom ∧ p ∈ dom ∧ IsFirstKindNonDegenerateAt f ν p := Iff.rfl

/-- Every `HasFirstKindFrontGermAt f ν p` admits a positively oriented first-kind adapted chart
centered at `0` (`ψ 0 = p`). -/
theorem HasFirstKindFrontGermAt.exists_orientedChart {f ν : ℝ² → ℝ³} {p : ℝ²}
    (hg : HasFirstKindFrontGermAt f ν p) :
    ∃ (dom : Set ℝ²) (ψ : OpenPartialHomeomorph ℝ² ℝ²) (U : Set ℝ²) (h : ℝ² → ℝ³),
      IsFrontOn f ν dom ∧ p ∈ dom ∧
      IsOpen U ∧ (0 : ℝ²) ∈ U ∧ U ⊆ ψ.source ∧ MapsTo ψ U dom ∧ ψ 0 = p ∧
      ContDiffOn ℝ ∞ ψ U ∧ ContDiffAt ℝ ∞ ψ.symm p ∧
      (∀ q ∈ U, 0 < planarJacDet ψ q) ∧
      IsFirstKindAdapted (f ∘ ψ) (ν ∘ ψ) h U 0 := by
  obtain ⟨dom, hf, hp, h1⟩ := hg
  obtain ⟨ψ, U, h, hU, h0U, hUsrc, hmaps, hψ0, hψ_on, hψs, hJ, ha⟩ :=
    hf.exists_orientedFirstKindAdaptedChart hp h1
  exact ⟨dom, ψ, U, h, hf, hp, hU, h0U, hUsrc, hmaps, hψ0, hψ_on, hψs, hJ, ha⟩

/-- Canonical coordinate-free limiting normal curvature $\kappa_\nu(p)$ of `(f, ν)` at `p`. -/
def frontKappaNu (f ν : ℝ² → ℝ³) (p : ℝ²) : ℝ := by
  classical
  exact if hg : HasFirstKindFrontGermAt f ν p then
    let ψ := hg.exists_orientedChart.choose_spec.choose
    ceKappaNu (f ∘ ψ) (ν ∘ ψ) 0
  else 0

/-- Canonical coordinate-free singular curvature $\kappa_s(p)$ of `(f, ν)` at `p`. -/
def frontKappaS (f ν : ℝ² → ℝ³) (p : ℝ²) : ℝ := by
  classical
  exact if hg : HasFirstKindFrontGermAt f ν p then
    let ψ := hg.exists_orientedChart.choose_spec.choose
    let h := hg.exists_orientedChart.choose_spec.choose_spec.choose_spec.choose
    ceKappaS (f ∘ ψ) h 0
  else 0

/-- Canonical coordinate-free cuspidal curvature $\kappa_c(p)$ of `(f, ν)` at `p`. -/
def frontKappaC (f ν : ℝ² → ℝ³) (p : ℝ²) : ℝ := by
  classical
  exact if hg : HasFirstKindFrontGermAt f ν p then
    let ψ := hg.exists_orientedChart.choose_spec.choose
    let h := hg.exists_orientedChart.choose_spec.choose_spec.choose_spec.choose
    ceKappaC (f ∘ ψ) h (ν ∘ ψ) 0
  else 0

/-- Canonical coordinate-free cusp-directional torsion $\kappa_t(p)$ of `(f, ν)` at `p`. -/
def frontKappaT (f ν : ℝ² → ℝ³) (p : ℝ²) : ℝ := by
  classical
  exact if hg : HasFirstKindFrontGermAt f ν p then
    let ψ := hg.exists_orientedChart.choose_spec.choose
    let h := hg.exists_orientedChart.choose_spec.choose_spec.choose_spec.choose
    ceKappaT (f ∘ ψ) h (ν ∘ ψ) 0
  else 0

/-- Canonical coordinate-free edge inflectional curvature $\kappa_i(p)$ of `(f, ν)` at `p`. -/
def frontKappaI (f ν : ℝ² → ℝ³) (p : ℝ²) : ℝ := by
  classical
  exact if hg : HasFirstKindFrontGermAt f ν p then
    let ψ := hg.exists_orientedChart.choose_spec.choose
    ceKappaI (f ∘ ψ) 0
  else 0

/-- Every axis point `q ∈ U` (`q 1 = p₀ 1`) of `IsFirstKindAdapted f ν h U p₀` is a first-kind
non-degenerate singular point of `(f, ν)`. -/
theorem IsFirstKindAdapted.isFirstKindNonDegenerateAt_on_axis {f ν h : ℝ² → ℝ³} {U : Set ℝ²}
    {p₀ q : ℝ²} (ha : IsFirstKindAdapted f ν h U p₀) (hq : q ∈ U) (hqv : q 1 = p₀ 1) :
    IsFirstKindNonDegenerateAt f ν q := by
  have ha_q : IsFirstKindAdapted f ν h U q :=
    ⟨ha.isFrontOn, hq, ha.contDiffOn_h,
      fun r hr ↦ by rw [hqv]; exact ha.partialV_eq hr,
      fun r hr ↦ ha.inner_h_normal hr, fun r hr ↦ ha.tripleProduct3_pos hr⟩
  have hnd : IsNonDegenerateSingularPoint f ν q := ha_q.isNonDegenerateSingularPoint.1
  refine ⟨hnd, ⟨fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ⟨contDiffAt_const, ?_, ?_⟩, ?_⟩⟩
  · intro h0
    have := congrArg (fun v : ℝ² ↦ v 1) h0
    simp at this
  · filter_upwards [ha.isOpen.mem_nhds hq] with r hr hΛr
    rw [ha_q.signedAreaDensity_eq hr, ha_q.tripleProduct3_eq_sqrt_ceDet hr] at hΛr
    have hr0 : r 1 - q 1 = 0 :=
      (mul_eq_zero.mp hΛr).resolve_right (Real.sqrt_pos.mpr (ha_q.ceDet_pos hr).1).ne'
    rw [← partialV_def, ha_q.partialV_eq hr, hr0, zero_smul]
  · rw [dirDeriv_def, ← partialV_def]
    exact ha_q.isNonDegenerateSingularPoint.2.ne'

/-- **Evaluation of canonical cuspidal-edge invariants in any positively oriented adapted chart**:
for any smooth wave front `(f, ν)` on `dom` and any positively oriented first-kind adapted chart
`(ψ, U, h)` (`U ⊆ ψ.source`, `MapsTo ψ U dom`, `0 < planarJacDet ψ` on `U`), at every singular-axis
point `q ∈ U` (`q 1 = p₀ 1`), the five intrinsic invariants `frontKappaNu`, `frontKappaS`,
`frontKappaC`, `frontKappaT`, and `frontKappaI` at `ψ q` coincide with `ceKappaNu`, `ceKappaS`,
`ceKappaC`, `ceKappaT`, and `ceKappaI` at `q`. -/
theorem IsFirstKindAdapted.frontInvariants_eq_on_axis {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom)
    {ψ : OpenPartialHomeomorph ℝ² ℝ²} {U : Set ℝ²} {h : ℝ² → ℝ³} {p₀ q : ℝ²}
    (hU : IsOpen U) (hU_src : U ⊆ ψ.source) (hmaps : MapsTo ψ U dom)
    (hψ_on : ContDiffOn ℝ ∞ ψ U) (hJ : ∀ r ∈ U, 0 < planarJacDet ψ r)
    (ha : IsFirstKindAdapted (f ∘ ψ) (ν ∘ ψ) h U p₀)
    (hq : q ∈ U) (hqv : q 1 = p₀ 1) :
    frontKappaNu f ν (ψ q) = ceKappaNu (f ∘ ψ) (ν ∘ ψ) q ∧
    frontKappaS f ν (ψ q) = ceKappaS (f ∘ ψ) h q ∧
    frontKappaC f ν (ψ q) = ceKappaC (f ∘ ψ) h (ν ∘ ψ) q ∧
    frontKappaT f ν (ψ q) = ceKappaT (f ∘ ψ) h (ν ∘ ψ) q ∧
    frontKappaI f ν (ψ q) = ceKappaI (f ∘ ψ) q := by
  have hψs : ContDiffAt ℝ ∞ ψ.symm (ψ q) :=
    contDiffAt_symm_of_planarJacDet_ne_zero hU hU_src hψ_on hq (hJ q hq).ne'
  have h1_pull : IsFirstKindNonDegenerateAt (f ∘ ψ) (ν ∘ ψ) q :=
    ha.isFirstKindNonDegenerateAt_on_axis hq hqv
  have hce_pull : IsCuspidalEdgeAt (f ∘ ψ) q :=
    ha.isFrontOn.isCuspidalEdgeAt_of_isFirstKindNonDegenerateAt hq h1_pull
  have haeq : IsSurfaceAEquivAt f (f ∘ ψ) (ψ q) q := by
    have hq_src : q ∈ ψ.source := hU_src hq
    refine ⟨ψ.symm, OpenPartialHomeomorph.refl ℝ³,
      ψ.map_source hq_src, ψ.left_inv hq_src, hψs, hψ_on.contDiffAt (hU.mem_nhds hq),
      mem_univ _, by simp, contDiffAt_id, contDiffAt_id, ?_⟩
    filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hq_src)] with r hr
    exact ⟨mem_univ _, by simp [ψ.right_inv hr]⟩
  have hce_f : IsCuspidalEdgeAt f (ψ q) := haeq.trans hce_pull
  have hg : HasFirstKindFrontGermAt f ν (ψ q) :=
    ⟨dom, hf, hmaps hq, hf.isFrontalOn.isFirstKindNonDegenerateAt_of_isCuspidalEdgeAt (hmaps hq)
      hce_f⟩
  set ψ₀ := hg.exists_orientedChart.choose_spec.choose
  set U₀ := hg.exists_orientedChart.choose_spec.choose_spec.choose
  set h₀ := hg.exists_orientedChart.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨_, _, hU₀, h0U₀, _, _, hψ₀0, hψ₀_on, _, hJ₀, ha₀⟩ :=
    hg.exists_orientedChart.choose_spec.choose_spec.choose_spec.choose_spec
  have heq := ceInvariants_chart_eq_on_axis
    hU₀ hψ₀_on hJ₀ ha₀
    hU hU_src hψ_on hJ ha
    h0U₀ rfl hq hqv hψ₀0
  simpa [frontKappaNu, frontKappaS, frontKappaC, frontKappaT, frontKappaI, hg, ψ₀, h₀] using heq

/-- Intrinsic nonvanishing of the cuspidal curvature `frontKappaC` at any cuspidal edge `p ∈ dom`
of a smooth wave front `(f, ν)` (`\kappa_c(p) \neq 0`, [MSUY, Prop. 3.11]). -/
theorem IsFrontOn.frontKappaC_ne_zero {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (hce : IsCuspidalEdgeAt f p) :
    frontKappaC f ν p ≠ 0 := by
  obtain ⟨ψ, U, h, hU, h0U, hUsrc, hmaps, hψ0, hψ_on, _, hJ, ha⟩ :=
    hf.exists_orientedFirstKindAdaptedChart_of_isCuspidalEdgeAt hp hce
  have heq := (ha.frontInvariants_eq_on_axis hf hU hUsrc hmaps hψ_on hJ h0U rfl).2.2.1
  rw [hψ0] at heq
  rw [heq]
  exact ha.ceKappaC_ne_zero_on_axis h0U rfl

/-- Intrinsic identity `\kappa_i(p) = \kappa_t(p) \kappa_s(p)` whenever `deriv (frontKappaNu ∘ γ) t₀
= 0` along a singular curve `γ` through a cuspidal edge `p`. -/
theorem IsFrontOn.frontKappaI_eq_mul_of_deriv_frontKappaNu_eq_zero
    {f ν : ℝ² → ℝ³} {dom : Set ℝ²} (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom)
    (hce : IsCuspidalEdgeAt f p) {γ : ℝ → ℝ²} {t₀ : ℝ} (hγ : IsSingularCurveAt f ν γ t₀ p)
    (hknu' : deriv (fun t ↦ frontKappaNu f ν (γ t)) t₀ = 0) :
    frontKappaI f ν p = frontKappaT f ν p * frontKappaS f ν p := by
  obtain ⟨ψ, U, h, hU, h0U, hUsrc, hmaps, hψ0, hψ_on, _, hJ, ha⟩ :=
    hf.exists_orientedFirstKindAdaptedChart_of_isCuspidalEdgeAt hp hce
  obtain ⟨hτ_c, hτ0, hdτ, hdecomp⟩ :=
    ha.singularCurve_chart_decomp hf hU h0U hUsrc hmaps hψ0 hψ_on hJ hγ
  set τ : ℝ → ℝ := fun t ↦ (ψ.symm (γ t)) 0
  let ι : ℝ → ℝ² := fun u ↦ toLp 2 ![u, 0]
  have hι_c : ContDiff ℝ ∞ ι := by
    have heq : ι = fun u : ℝ ↦ u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      funext u; ext i; fin_cases i <;> simp [ι]
    rw [heq]; exact contDiff_id.smul contDiff_const
  have hknu_comp : (fun t ↦ frontKappaNu f ν (γ t)) =ᶠ[𝓝 t₀]
      (fun u ↦ ceKappaNu (f ∘ ψ) (ν ∘ ψ) (ι u)) ∘ τ := by
    filter_upwards [hdecomp] with t ⟨htU, hγt⟩
    rw [hγt]
    exact (ha.frontInvariants_eq_on_axis hf hU hUsrc hmaps hψ_on hJ htU rfl).1
  have hknu_axis_c : ContDiffAt ℝ ∞ (fun u ↦ ceKappaNu (f ∘ ψ) (ν ∘ ψ) (ι u)) (τ t₀) := by
    obtain ⟨hEc, _, _, _, hLc, _, _⟩ := ha.contDiffOn_fundamentals
    have h0_eq : ι (τ t₀) = 0 := by ext i; fin_cases i <;> simp [ι, hτ0]
    exact ((h0_eq.symm ▸ hLc.contDiffAt (hU.mem_nhds h0U)).div
      (h0_eq.symm ▸ hEc.contDiffAt (hU.mem_nhds h0U))
      (h0_eq.symm ▸ (ha.ceDet_pos h0U).2.1.ne')).comp (τ t₀) hι_c.contDiffAt
  rw [hknu_comp.deriv_eq] at hknu'
  have hd_axis0 : deriv (fun u ↦ ceKappaNu (f ∘ ψ) (ν ∘ ψ) (ι u)) 0 = 0 := by
    have := mt (deriv_comp_ne_zero_iff hτ_c hdτ hknu_axis_c).mpr (not_not.mpr hknu')
    simpa [hτ0] using this
  have hpu0 : partialU (ceKappaNu (f ∘ ψ) (ν ∘ ψ)) 0 = 0 := by
    obtain ⟨hEc, _, _, _, hLc, _, _⟩ := ha.contDiffOn_fundamentals
    have hd : DifferentiableAt ℝ (ceKappaNu (f ∘ ψ) (ν ∘ ψ)) 0 :=
      ((hLc.contDiffAt (hU.mem_nhds h0U)).div (hEc.contDiffAt (hU.mem_nhds h0U))
        (ha.ceDet_pos h0U).2.1.ne').differentiableAt (by simp)
    rw [partialU_eq_deriv hd]
    simpa [ι] using hd_axis0
  have hinvs := ha.frontInvariants_eq_on_axis hf hU hUsrc hmaps hψ_on hJ h0U rfl
  rw [hψ0] at hinvs
  rw [hinvs.2.2.2.2, hinvs.2.2.2.1, hinvs.2.1, ha.ceKappaI_eq_mul_add_deriv h0U rfl, hpu0,
    zero_div, add_zero]

/-! ### 3. Concrete witnesses (under standard Lean axioms) -/

/-- Non-vacuity witness: on the standard cuspidal edge `(u, v² / 2, v³ / 3)`, `frontKappaNu = 0`,
`frontKappaT = 0`, and `frontKappaC ≠ 0` at `0`. -/
theorem frontInvariants_standardCuspidalEdge :
    let f : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, (1 / 2 : ℝ) * q 1 ^ 2, (1 / 3 : ℝ) * q 1 ^ 3]
    let ν : ℝ² → ℝ³ := fun q ↦
      (Real.sqrt (1 + q 1 ^ 2))⁻¹ • toLp 2 ![(0 : ℝ), -q 1, 1]
    frontKappaNu f ν 0 = 0 ∧ frontKappaT f ν 0 = 0 ∧ frontKappaC f ν 0 ≠ 0 := by
  intro f ν
  have ha := isFirstKindAdapted_standardCuspidalEdge
  dsimp only at ha
  have hJ : ∀ q ∈ (Set.univ : Set ℝ²),
      0 < planarJacDet (OpenPartialHomeomorph.refl ℝ²) q := fun q _ ↦ by
    have : planarJacDet (id : ℝ² → ℝ²) q = 1 := by
      simp [planarJacDet_def, partialU_def, partialV_def]
    change 0 < planarJacDet (id : ℝ² → ℝ²) q
    rw [this]; exact zero_lt_one
  have hinvs := ha.frontInvariants_eq_on_axis ha.isFrontOn isOpen_univ (subset_univ _)
    (mapsTo_id _) contDiffOn_id hJ (mem_univ 0) rfl
  change frontKappaNu f ν 0 = ceKappaNu f ν 0 ∧
    frontKappaS f ν 0 = ceKappaS f (fun q ↦ toLp 2 ![0, 1, q 1]) 0 ∧
    frontKappaC f ν 0 = ceKappaC f (fun q ↦ toLp 2 ![0, 1, q 1]) ν 0 ∧
    frontKappaT f ν 0 = ceKappaT f (fun q ↦ toLp 2 ![0, 1, q 1]) ν 0 ∧
    frontKappaI f ν 0 = ceKappaI f 0 at hinvs
  have hν_d : DifferentiableAt ℝ ν 0 :=
    (ha.contDiffOn_normal.contDiffAt (isOpen_univ.mem_nhds (mem_univ 0))).differentiableAt (by simp)
  have hνu : partialU ν 0 = 0 := by
    rw [partialU_eq_deriv hν_d]
    have hcurve : (fun u ↦ ν (toLp 2 ![u, (0 : ℝ²) 1])) =
        fun _ ↦ (Real.sqrt (1 + (0 : ℝ²) 1 ^ 2))⁻¹ • toLp 2 ![(0 : ℝ), -(0 : ℝ²) 1, 1] := by
      funext u; rfl
    rw [hcurve, deriv_const]
  refine ⟨?_, ?_, ?_⟩
  · rw [hinvs.1]; simp [ceKappaNu_def, ceL_def, hνu]
  · rw [hinvs.2.2.2.1]; simp [ceKappaT_def, ceL_def, ceM_def, hνu]
  · rw [hinvs.2.2.1]; exact ha.ceKappaC_ne_zero_on_axis (mem_univ 0) rfl

@[simp]
theorem not_hasFirstKindFrontGermAt_zero (ν : ℝ² → ℝ³) (p : ℝ²) :
    ¬ HasFirstKindFrontGermAt 0 ν p := by
  rintro ⟨_, _, _, ⟨_, hd⟩, _⟩
  have h0 : signedAreaDensity (0 : ℝ² → ℝ³) ν = 0 := by
    funext q; simp [signedAreaDensity_def, partialU_def]
  rw [h0, fderiv_zero] at hd
  exact hd rfl

@[simp]
theorem frontKappaNu_zero_left (ν : ℝ² → ℝ³) (p : ℝ²) : frontKappaNu 0 ν p = 0 := by
  simp [frontKappaNu]

@[simp]
theorem frontKappaS_zero_left (ν : ℝ² → ℝ³) (p : ℝ²) : frontKappaS 0 ν p = 0 := by
  simp [frontKappaS]

@[simp]
theorem frontKappaC_zero_left (ν : ℝ² → ℝ³) (p : ℝ²) : frontKappaC 0 ν p = 0 := by
  simp [frontKappaC]

@[simp]
theorem frontKappaT_zero_left (ν : ℝ² → ℝ³) (p : ℝ²) : frontKappaT 0 ν p = 0 := by
  simp [frontKappaT]

@[simp]
theorem frontKappaI_zero_left (ν : ℝ² → ℝ³) (p : ℝ²) : frontKappaI 0 ν p = 0 := by
  simp [frontKappaI]

/-- Negative witness: at a regular point where no first-kind singular germ exists,
`¬ HasFirstKindFrontGermAt` holds (`frontKappaC` evaluates to `0`). -/
theorem not_hasFirstKindFrontGermAt_plane :
    let f : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, q 1, 0]
    let ν : ℝ² → ℝ³ := fun _ ↦ toLp 2 ![0, 0, 1]
    ¬ HasFirstKindFrontGermAt f ν 0 ∧ frontKappaC f ν 0 = 0 := by
  intro f ν
  have hng : ¬ HasFirstKindFrontGermAt f ν 0 := by
    rintro ⟨dom, _, _, ⟨hΛ0, _⟩, _⟩
    let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    have hf_c : ContDiff ℝ ∞ f := by
      have heq : f = fun q : ℝ² ↦
          P0 q • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          P1 q • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        funext q; ext i; fin_cases i <;> simp [f, P0, P1]
      rw [heq]
      exact (P0.contDiff.smul contDiff_const).add (P1.contDiff.smul contDiff_const)
    have hfu : partialU f 0 = toLp 2 ![1, 0, 0] := by
      rw [partialU_eq_deriv (hf_c.contDiffAt.differentiableAt (by simp))]
      have hcurve : (fun u ↦ f (toLp 2 ![u, (0 : ℝ²) 1])) =
          fun u ↦ u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        funext u; ext i; fin_cases i <;> simp [f]
      have h00 : (0 : ℝ²) 0 = 0 := rfl
      rw [hcurve, h00,
        ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).deriv]
      ext i; fin_cases i <;> simp
    have hfv : partialV f 0 = toLp 2 ![0, 1, 0] := by
      rw [partialV_eq_deriv (hf_c.contDiffAt.differentiableAt (by simp))]
      have hcurve : (fun v ↦ f (toLp 2 ![(0 : ℝ²) 0, v])) =
          fun v ↦ v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        funext v; ext i; fin_cases i <;> simp [f]
      have h01 : (0 : ℝ²) 1 = 0 := rfl
      rw [hcurve, h01,
        ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).deriv]
      ext i; fin_cases i <;> simp
    rw [signedAreaDensity_def, hfu, hfv] at hΛ0
    have h1 : tripleProduct3 (toLp 2 ![1, 0, 0]) (toLp 2 ![0, 1, 0]) (ν 0) = 1 := by
      rw [tripleProduct3_eq_inner_cross3_left, PiLp.inner_apply]
      simp [crossProduct, ν, Fin.sum_univ_three]
    linarith
  exact ⟨hng, by simp [frontKappaC, hng]⟩

end

end WaveFront

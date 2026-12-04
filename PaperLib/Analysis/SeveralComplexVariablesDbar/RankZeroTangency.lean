/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.ComplexTangency

/-!
# `ℂ³` Rank-0 Complex-Tangency Progress Theorem

This module proves `exists_pos_detQuadFormF_dim1`: if `M = {graphDefFn φ = 0} ⊆ ℂ³` is a
real-analytic pseudoconvex hypersurface containing no nonconstant holomorphic curve near `0`
(`NoHoloCurveOn ρ₀ φ`), `F` generates `vanishingIdealOn (leviDet φ) univ`, `{leviDet φ = 0}`
is not isolated at `0`, and the Rank-1 locus `{leviDet φ = 0} ∩ {leviTrace φ > 0} \ {0}` does
not accumulate at `0`, then `0 < detQuadFormF φ F q` occurs arbitrarily close to `0` on
`{leviDet φ = 0} \ {0}`.

The proof analyzes every stratum dimension `d ∈ {0, 1, 2, 3, 4, 5}` of the regular locus of
`{leviDet φ = 0} \ {0}` using:
* `exists_holoCurve_of_involutive_2d` (for `d = 2` and `d = 3` with `ω ≠ 0`),
* `exists_holoCurve_of_cr3_in_complexTangent` (for `d ∈ {3, 4}` with `ω ≡ 0`), and
* `exists_tangential_cr3_of_rank0_oneform` via `1`-form Frobenius leaf extraction (for
  `d ∈ {4, 5}` with `ω ≠ 0`).
-/

@[expose] public section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate

namespace Complex

section Dim1Rank0Progress

/-- **Rank-0 `1`-Form Frobenius Leaf Extraction**: if `γ : ball 0 η → ℝ × ℂ²` is a
real-analytic embedded `d`-manifold (`d ≥ 4`) along which `redLevi φ (γ u) ≡ 0` and the
complex-tangency `1`-form `ω(u) w = D(graphDefFn φ)(γ_M u)(I • Dγ_M u w)` is nonzero at
`u₀ ∈ ball 0 η`, then `γ (ball 0 η)` contains a real-analytic `3`-manifold `Γ` through
`γ u₀` everywhere tangent to `H_ℝ(M)` with injective `fderiv ℝ Γ 0`. -/
private lemma exists_tangential_cr3_of_rank0_oneform {d : ℕ} (hd4 : 4 ≤ d) {ρ η : ℝ}
    (hρ : 0 < ρ) (_hη : 0 < η) {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    {γ : (Fin d → ℝ) → ℝ × EuclideanSpace ℂ (Fin 2)}
    (hγ : AnalyticOnNhd ℝ γ (ball 0 η))
    (hγ_ball : ∀ u ∈ ball (0 : Fin d → ℝ) η, γ u ∈ ball 0 (ρ / 2))
    (hγ_inj : ∀ u ∈ ball (0 : Fin d → ℝ) η, Function.Injective (fderiv ℝ γ u))
    (hred0 : ∀ u ∈ ball (0 : Fin d → ℝ) η,
      ∀ v' w' : EuclideanSpace ℂ (Fin 2), redLevi φ (γ u) v' w' = 0)
    {u₀ : Fin d → ℝ} (hu₀ : u₀ ∈ ball (0 : Fin d → ℝ) η)
    {j₀ : Fin d}
    (hω0 : fderiv ℝ (graphDefFn φ) (graphLift φ (γ u₀))
      (I • fderiv ℝ (fun v ↦ graphLift φ (γ v)) u₀ (Pi.single j₀ 1)) ≠ 0) :
    ∃ (η₃ : ℝ) (Γ : (Fin 3 → ℝ) → ℝ × EuclideanSpace ℂ (Fin 2)),
      0 < η₃ ∧ AnalyticOnNhd ℝ Γ (ball 0 η₃) ∧ Γ 0 = γ u₀ ∧
      (∀ t ∈ ball (0 : Fin 3 → ℝ) η₃, Γ t ∈ ball 0 (ρ / 2)) ∧
      Function.Injective (fderiv ℝ Γ 0) ∧
      (∀ t ∈ ball (0 : Fin 3 → ℝ) η₃, ∀ w : Fin 3 → ℝ,
        cdiff (graphDefFn φ) (graphLift φ (Γ t))
          (fderiv ℝ (fun s ↦ graphLift φ (Γ s)) t w) = 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hk3 : 3 ≤ k := by omega
  -- Split `Fin (k + 1) → ℝ` into `(Fin k → ℝ) × (Fin 1 → ℝ)` along coordinate `j₀`.
  let e : ((Fin k → ℝ) × (Fin 1 → ℝ)) ≃L[ℝ] (Fin (k + 1) → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p ↦ j₀.insertNth (p.2 0) p.1
        invFun := fun u ↦ (j₀.removeNth u, fun _ ↦ u j₀)
        map_add' := fun p q ↦ by
          ext i
          refine j₀.succAboveCases ?_ ?_ i
          · simp
          · intro j; simp
        map_smul' := fun c p ↦ by
          ext i
          refine j₀.succAboveCases ?_ ?_ i
          · simp
          · intro j; simp
        left_inv := fun p ↦ by
          apply Prod.ext
          · ext j; simp
          · ext j; fin_cases j; simp
        right_inv := fun u ↦ by
          ext i
          refine j₀.succAboveCases ?_ ?_ i
          · simp
          · intro j; simp [Fin.removeNth] }
  let x₀ : Fin k → ℝ := (e.symm u₀).1
  let y₀ : Fin 1 → ℝ := (e.symm u₀).2
  have he_xy : e (x₀, y₀) = u₀ := e.apply_symm_apply u₀
  let Γ_M : (Fin k → ℝ) × (Fin 1 → ℝ) → EuclideanSpace ℂ (Fin 3) :=
    fun p ↦ graphLift φ (γ (e p))
  let Ω_form :
      (Fin k → ℝ) × (Fin 1 → ℝ) → ((Fin k → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    fun p ↦ (fderiv ℝ (graphDefFn φ) (Γ_M p)).comp
      (((I : ℂ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 3))).comp
        (fderiv ℝ Γ_M p))
  have hU_open : IsOpen (e ⁻¹' ball (0 : Fin (k + 1) → ℝ) η) :=
    isOpen_ball.preimage e.continuous
  have hxy_U : (x₀, y₀) ∈ e ⁻¹' ball (0 : Fin (k + 1) → ℝ) η := by
    change e (x₀, y₀) ∈ ball 0 η; rwa [he_xy]
  have hΓM_an : AnalyticOnNhd ℝ Γ_M (e ⁻¹' ball 0 η) := fun p hp ↦
    AnalyticAt.comp (g := graphLift φ) (f := fun q ↦ γ (e q))
      (analyticOnNhd_graphLift hφ (γ (e p)) (ball_subset_ball (by linarith) (hγ_ball (e p) hp)))
      ((hγ (e p) hp).comp (e.toContinuousLinearMap.analyticAt p))
  have hr_an : ∀ w ∈ (imTailCLM 1) ⁻¹' ball 0 (ρ / 2), AnalyticAt ℝ (graphDefFn φ) w :=
    fun w hw ↦ ((Complex.reCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).restrictScalars ℝ)).analyticAt w).add
      ((hφ _ (ball_subset_ball (by linarith) hw)).comp ((imTailCLM 1).analyticAt w))
  have hΩ_an : ∀ p ∈ e ⁻¹' ball 0 η, AnalyticAt ℝ Ω_form p := by
    intro p hp
    have hΓp_U : Γ_M p ∈ (imTailCLM 1) ⁻¹' ball 0 (ρ / 2) := by
      change imTailCLM 1 (graphLift φ (γ (e p))) ∈ ball 0 (ρ / 2)
      rw [imTailCLM_graphLift]; exact hγ_ball (e p) hp
    have h1 : AnalyticAt ℝ (fun q ↦ fderiv ℝ (graphDefFn φ) (Γ_M q)) p :=
      (hr_an (Γ_M p) hΓp_U).fderiv.comp (hΓM_an p hp)
    have h2 : AnalyticAt ℝ (fun q ↦
        ((I : ℂ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 3))).comp
          (fderiv ℝ Γ_M q)) p :=
      ((ContinuousLinearMap.compL ℝ ((Fin k → ℝ) × (Fin 1 → ℝ))
          (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3))
          ((I : ℂ) • ContinuousLinearMap.id ℝ
            (EuclideanSpace ℂ (Fin 3)))).analyticAt _).comp
        (hΓM_an p hp).fderiv
    exact ((ContinuousLinearMap.compL ℝ ((Fin k → ℝ) × (Fin 1 → ℝ))
      (EuclideanSpace ℂ (Fin 3)) ℝ).analyticAt_bilinear _).comp (h1.prod h2)
  let b : (Fin k → ℝ) × (Fin 1 → ℝ) → ℝ := fun p ↦ Ω_form p (0, fun _ ↦ 1)
  have hb_an : AnalyticOnNhd ℝ b (e ⁻¹' ball 0 η) := fun p hp ↦
    ((ContinuousLinearMap.apply ℝ ℝ
      ((0 : Fin k → ℝ), (fun _ : Fin 1 ↦ (1 : ℝ)))).analyticAt _).comp (hΩ_an p hp)
  have hb0_ne : b (x₀, y₀) ≠ 0 := by
    have he_single : e (0, fun _ ↦ 1) = Pi.single j₀ 1 := by
      ext i
      refine j₀.succAboveCases ?_ ?_ i
      · simp [e]
      · intro j; simp [e]
    have hcomp : HasFDerivAt Γ_M
        ((fderiv ℝ (fun v ↦ graphLift φ (γ v)) u₀).comp
          e.toContinuousLinearMap) (x₀, y₀) := by
      have hgl_an : AnalyticAt ℝ (fun v ↦ graphLift φ (γ v)) u₀ :=
        (analyticOnNhd_graphLift hφ (γ u₀)
          (ball_subset_ball (by linarith) (hγ_ball u₀ hu₀))).comp (hγ u₀ hu₀)
      have hgl_d : HasFDerivAt (fun v ↦ graphLift φ (γ v))
          (fderiv ℝ (fun v ↦ graphLift φ (γ v)) u₀) (e (x₀, y₀)) := by
        rw [he_xy]; exact hgl_an.differentiableAt.hasFDerivAt
      exact hgl_d.comp (x₀, y₀) e.toContinuousLinearMap.hasFDerivAt
    dsimp only [b, Ω_form]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, hcomp.fderiv, Γ_M, he_xy]
    change fderiv ℝ (graphDefFn φ) (graphLift φ (γ u₀))
      (I • fderiv ℝ (fun v ↦ graphLift φ (γ v)) u₀ (e (0, fun _ ↦ 1))) ≠ 0
    rw [he_single]
    exact hω0
  -- Define the `1`-form kernel slope `f : (Fin k → ℝ) × (Fin 1 → ℝ) → ...`.
  let f : (Fin k → ℝ) × (Fin 1 → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin 1 → ℝ) := fun p ↦
    (-(b p)⁻¹ • (Ω_form p).comp
      (ContinuousLinearMap.inl ℝ (Fin k → ℝ) (Fin 1 → ℝ))).smulRight (fun _ ↦ 1)
  have hf_an0 : AnalyticAt ℝ f (x₀, y₀) := by
    have hinv : AnalyticAt ℝ (fun p ↦ -(b p)⁻¹) (x₀, y₀) :=
      ((hb_an (x₀, y₀) hxy_U).inv hb0_ne).neg
    have hcompL : AnalyticAt ℝ (fun p ↦
        (Ω_form p).comp (ContinuousLinearMap.inl ℝ (Fin k → ℝ) (Fin 1 → ℝ)))
        (x₀, y₀) :=
      (((ContinuousLinearMap.compL ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin 1 → ℝ)) ℝ).flip
        (ContinuousLinearMap.inl ℝ (Fin k → ℝ) (Fin 1 → ℝ))).analyticAt _).comp
        (hΩ_an (x₀, y₀) hxy_U)
    exact ((ContinuousLinearMap.smulRightL ℝ (Fin k → ℝ) (Fin 1 → ℝ)).flip
      (fun _ : Fin 1 ↦ (1 : ℝ)) |>.analyticAt _).comp (hinv.smul hcompL)
  have hf_ker : ∀ p, b p ≠ 0 → ∀ v : Fin k → ℝ, Ω_form p (v, f p v) = 0 := by
    intro p hbp v
    have hsplit : (v, f p v) = (v, (0 : Fin 1 → ℝ)) + (f p v 0) • (0, fun _ ↦ 1) := by
      apply Prod.ext
      · simp
      · ext j; fin_cases j; simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    have hfv : f p v 0 = -(b p)⁻¹ * Ω_form p (v, 0) := by
      simp [f, ContinuousLinearMap.smulRight_apply]
    rw [hfv]
    change Ω_form p (v, 0) + -(b p)⁻¹ * Ω_form p (v, 0) * b p = 0
    field_simp [hbp]; ring
  -- Verify `TauCeti.IsFrobeniusIntegrableAt f p` near `(x₀, y₀)` via Cartan's bracket identity.
  have hint : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt f p := by
    have hb_ne_ev : ∀ᶠ p in 𝓝 (x₀, y₀), b p ≠ 0 :=
      (hb_an (x₀, y₀) hxy_U).continuousAt.eventually_ne hb0_ne
    filter_upwards [hU_open.mem_nhds hxy_U, hb_ne_ev.eventually_nhds,
      hf_an0.eventually_analyticAt] with p hpU hbp_ev hfp
    rw [TauCeti.isFrobeniusIntegrableAt_iff]
    intro v w
    have hbp : b p ≠ 0 := hbp_ev.self_of_nhds
    let V : (Fin k → ℝ) × (Fin 1 → ℝ) → (Fin k → ℝ) × (Fin 1 → ℝ) :=
      fun q ↦ (v, f q v)
    let W : (Fin k → ℝ) × (Fin 1 → ℝ) → (Fin k → ℝ) × (Fin 1 → ℝ) :=
      fun q ↦ (w, f q w)
    have hVd : HasFDerivAt V
        ((0 : (Fin k → ℝ) × (Fin 1 → ℝ) →L[ℝ] Fin k → ℝ).prod
          ((ContinuousLinearMap.apply ℝ (Fin 1 → ℝ) v).comp (fderiv ℝ f p))) p :=
      (hasFDerivAt_const v p).prodMk
        ((ContinuousLinearMap.apply ℝ (Fin 1 → ℝ) v).hasFDerivAt.comp p
          hfp.differentiableAt.hasFDerivAt)
    have hWd : HasFDerivAt W
        ((0 : (Fin k → ℝ) × (Fin 1 → ℝ) →L[ℝ] Fin k → ℝ).prod
          ((ContinuousLinearMap.apply ℝ (Fin 1 → ℝ) w).comp (fderiv ℝ f p))) p :=
      (hasFDerivAt_const w p).prodMk
        ((ContinuousLinearMap.apply ℝ (Fin 1 → ℝ) w).hasFDerivAt.comp p
          hfp.differentiableAt.hasFDerivAt)
    have hbr : lieBracket V W p =
        (0, fderiv ℝ f p (v, f p v) w - fderiv ℝ f p (w, f p w) v) := by
      rw [lieBracket_apply, hVd.fderiv, hWd.fderiv]
      apply Prod.ext <;> simp [V, W]
    have hΓp_U : Γ_M p ∈ (imTailCLM 1) ⁻¹' ball 0 (ρ / 2) := by
      change imTailCLM 1 (graphLift φ (γ (e p))) ∈ ball 0 (ρ / 2)
      rw [imTailCLM_graphLift]; exact hγ_ball (e p) hpU
    have hV_I : ∀ᶠ q in 𝓝 p,
        fderiv ℝ (graphDefFn φ) (Γ_M q) (I • fderiv ℝ Γ_M q (V q)) = 0 :=
      hbp_ev.mono fun q hbq ↦ hf_ker q hbq v
    have hW_I : ∀ᶠ q in 𝓝 p,
        fderiv ℝ (graphDefFn φ) (Γ_M q) (I • fderiv ℝ Γ_M q (W q)) = 0 :=
      hbp_ev.mono fun q hbq ↦ hf_ker q hbq w
    have hcart := cartan_cdiff_submanifold_bracket ((hΓM_an p hpU).contDiffAt (n := 2))
      ((hr_an (Γ_M p) hΓp_U).contDiffAt (n := 2))
      hVd.differentiableAt hWd.differentiableAt hV_I hW_I
    have hcd_VW : ∀ ξ : (Fin k → ℝ) × (Fin 1 → ℝ), Ω_form p ξ = 0 →
        cdiff (graphDefFn φ) (Γ_M p) (fderiv ℝ Γ_M p ξ) = 0 := fun ξ hξ ↦ by
      have hre : fderiv ℝ (graphDefFn φ) (Γ_M p) (fderiv ℝ Γ_M p ξ) = 0 := by
        have hcomp : HasFDerivAt (fun q ↦ graphDefFn φ (Γ_M q))
            ((fderiv ℝ (graphDefFn φ) (Γ_M p)).comp (fderiv ℝ Γ_M p)) p :=
          (hr_an (Γ_M p) hΓp_U).differentiableAt.hasFDerivAt.comp p
            (hΓM_an p hpU).differentiableAt.hasFDerivAt
        have heq : (fun q ↦ graphDefFn φ (Γ_M q)) = fun _ ↦ (0 : ℝ) :=
          funext fun q ↦ graphDefFn_graphLift φ (γ (e q))
        rw [heq] at hcomp
        have h0 := hcomp.fderiv
        rw [fderiv_const_apply] at h0
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun L : ((Fin k → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ ↦ L ξ) h0.symm
      rw [cdiff_apply, hre]; simpa [Ω_form] using hξ
    have hL0 : TauCeti.leviForm (graphDefFn φ) (Γ_M p)
        (fderiv ℝ Γ_M p (V p)) (fderiv ℝ Γ_M p (W p)) = 0 := by
      rw [leviForm_graphDefFn_eq_redLevi_two hφ
        (by rw [imTailCLM_graphLift]; exact hγ_ball (e p) hpU)
        (hcd_VW (V p) (hf_ker p hbp v)) (hcd_VW (W p) (hf_ker p hbp w)),
        imTailCLM_graphLift]
      exact hred0 (e p) hpU _ _
    rw [hL0, Complex.zero_im, mul_zero, hbr] at hcart
    have hΩ_br : Ω_form p
        (0, fderiv ℝ f p (v, f p v) w - fderiv ℝ f p (w, f p w) v) = 0 := hcart
    have hsm : ((0 : Fin k → ℝ), fderiv ℝ f p (v, f p v) w - fderiv ℝ f p (w, f p w) v) =
        ((fderiv ℝ f p (v, f p v) w - fderiv ℝ f p (w, f p w) v) 0) •
          ((0 : Fin k → ℝ), fun _ : Fin 1 ↦ (1 : ℝ)) := by
      apply Prod.ext
      · simp
      · ext j; fin_cases j; simp
    rw [hsm, map_smul, smul_eq_mul] at hΩ_br
    have hdiff0 : (fderiv ℝ f p (v, f p v) w - fderiv ℝ f p (w, f p w) v) 0 = 0 :=
      (mul_eq_zero.mp hΩ_br).resolve_right hbp
    ext j; fin_cases j
    exact sub_eq_zero.mp hdiff0
  -- Integrate `D u x = f (x, u x)` via real-analytic Frobenius and slice to `3` dimensions.
  obtain ⟨u, hu0, hu_an, hu_ode⟩ :=
    exists_analyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt hf_an0 hint
  let ι₃ : (Fin 3 → ℝ) →L[ℝ] (Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun t i ↦ if h : i.1 < 3 then t ⟨i.1, h⟩ else 0
        map_add' := fun t₁ t₂ ↦ by ext i; by_cases h : i.1 < 3 <;> simp [h]
        map_smul' := fun c t ↦ by ext i; by_cases h : i.1 < 3 <;> simp [h] }
  have hι₃_inj : Function.Injective ι₃ := fun t₁ t₂ h ↦ by
    ext i
    have hi := congrFun h ⟨i.1, lt_of_lt_of_le i.2 hk3⟩
    simpa [ι₃, i.2] using hi
  let σ_leaf : (Fin 3 → ℝ) → (Fin k → ℝ) × (Fin 1 → ℝ) :=
    fun t ↦ (x₀ + ι₃ t, u (x₀ + ι₃ t))
  have hσ_an : AnalyticAt ℝ σ_leaf 0 :=
    (analyticAt_const.add (ι₃.analyticAt 0)).prod
      (hu_an.comp_of_eq (analyticAt_const.add (ι₃.analyticAt 0)) (by simp))
  have hσ0 : σ_leaf 0 = (x₀, y₀) := by simp [σ_leaf, hu0]
  have hσ_U : ∀ᶠ t in 𝓝 (0 : Fin 3 → ℝ), σ_leaf t ∈ e ⁻¹' ball 0 η :=
    hσ_an.continuousAt.eventually (by rw [hσ0]; exact hU_open.mem_nhds hxy_U)
  have hσ_b : ∀ᶠ t in 𝓝 (0 : Fin 3 → ℝ), b (σ_leaf t) ≠ 0 :=
    hσ_an.continuousAt.eventually
      (by rw [hσ0]; exact (hb_an (x₀, y₀) hxy_U).continuousAt.eventually_ne hb0_ne)
  have hσ_ode : ∀ᶠ t in 𝓝 (0 : Fin 3 → ℝ),
      HasFDerivAt u (f (σ_leaf t)) (x₀ + ι₃ t) := by
    have hcont : ContinuousAt (fun t : Fin 3 → ℝ ↦ x₀ + ι₃ t) 0 :=
      continuousAt_const.add ι₃.continuous.continuousAt
    have h0 : x₀ + ι₃ 0 = x₀ := by simp
    exact hcont.eventually (by dsimp only; rw [h0]; exact hu_ode)
  obtain ⟨η₃, hη₃, hη₃_prop⟩ := Metric.eventually_nhds_iff_ball.mp
    (hσ_an.eventually_analyticAt.and (hσ_U.and (hσ_b.and hσ_ode)))
  let Γ : (Fin 3 → ℝ) → ℝ × EuclideanSpace ℂ (Fin 2) := fun t ↦ γ (e (σ_leaf t))
  have hΓ_an : AnalyticOnNhd ℝ Γ (ball 0 η₃) := fun t ht ↦
    ((hγ (e (σ_leaf t)) (hη₃_prop t ht).2.1).comp
      (e.toContinuousLinearMap.analyticAt (σ_leaf t))).comp (hη₃_prop t ht).1
  refine ⟨η₃, Γ, hη₃, hΓ_an, by simp [Γ, hσ0, he_xy],
    fun t ht ↦ hγ_ball (e (σ_leaf t)) (hη₃_prop t ht).2.1, ?_, fun t ht w ↦ ?_⟩
  · -- Injectivity of `fderiv ℝ Γ 0`
    have hσ0_d : HasFDerivAt σ_leaf
        (ι₃.prod ((f (x₀, y₀)).comp ι₃)) 0 := by
      have h1 : HasFDerivAt (fun t : Fin 3 → ℝ ↦ x₀ + ι₃ t) ι₃ 0 := by
        simpa using (hasFDerivAt_const x₀ 0).add ι₃.hasFDerivAt
      have h2 := (hη₃_prop 0 (mem_ball_self hη₃)).2.2.2
      rw [hσ0] at h2
      exact h1.prodMk (h2.comp 0 h1)
    have hΓ0_d : HasFDerivAt Γ
        ((fderiv ℝ γ u₀).comp
          (e.toContinuousLinearMap.comp (ι₃.prod ((f (x₀, y₀)).comp ι₃)))) 0 := by
      have hγ_d : HasFDerivAt γ (fderiv ℝ γ u₀) (e (σ_leaf 0)) := by
        rw [hσ0, he_xy]; exact (hγ u₀ hu₀).differentiableAt.hasFDerivAt
      exact hγ_d.comp 0 (e.toContinuousLinearMap.hasFDerivAt.comp 0 hσ0_d)
    rw [hΓ0_d.fderiv]
    intro w₁ w₂ hw
    have h1 := e.injective ((hγ_inj u₀ hu₀) hw)
    exact hι₃_inj (congrArg Prod.fst h1)
  · -- `Γ_M` is everywhere tangent to `H_ℝ(M)` on `ball 0 η₃`
    obtain ⟨_, hσt_U, hbt_ne, hut_ode⟩ := hη₃_prop t ht
    have hσt_d : HasFDerivAt σ_leaf (ι₃.prod ((f (σ_leaf t)).comp ι₃)) t := by
      have h1 : HasFDerivAt (fun s : Fin 3 → ℝ ↦ x₀ + ι₃ s) ι₃ t := by
        simpa using (hasFDerivAt_const x₀ t).add ι₃.hasFDerivAt
      exact h1.prodMk (hut_ode.comp t h1)
    have hM_d : HasFDerivAt (fun s ↦ graphLift φ (Γ s))
        ((fderiv ℝ Γ_M (σ_leaf t)).comp (ι₃.prod ((f (σ_leaf t)).comp ι₃))) t :=
      (hΓM_an (σ_leaf t) hσt_U).differentiableAt.hasFDerivAt.comp t hσt_d
    have hre : fderiv ℝ (graphDefFn φ) (graphLift φ (Γ t))
        (fderiv ℝ (fun s ↦ graphLift φ (Γ s)) t w) = 0 :=
      fderiv_graphDefFn_comp_graphLift_eq_zero (γ := Γ) hφ
        (hΓ_an t ht).differentiableAt (hγ_ball (e (σ_leaf t)) hσt_U) w
    have him : fderiv ℝ (graphDefFn φ) (graphLift φ (Γ t))
        (I • fderiv ℝ (fun s ↦ graphLift φ (Γ s)) t w) = 0 := by
      rw [hM_d.fderiv]
      exact hf_ker (σ_leaf t) hbt_ne (ι₃ w)
    rw [cdiff_apply, hre, him]; simp

/-- Auxiliary linear algebra: `2` linearly independent vectors in `Fin d → ℝ` force
`2 ≤ d`. -/
private lemma two_le_of_linIndep_pair {d : ℕ} {x y : Fin d → ℝ}
    (hli : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) : 2 ≤ d := by
  by_contra hlt
  have hd1 : d ≤ 1 := by omega
  interval_cases d
  · have := hli 1 0 (by ext i; exact Fin.elim0 i)
    exact one_ne_zero this.1
  · by_cases hx0 : x 0 = 0
    · have := hli 1 0 (by ext i; fin_cases i; simp [hx0])
      exact one_ne_zero this.1
    · have := hli (y 0) (-x 0) (by ext i; fin_cases i; simp; ring)
      exact hx0 (neg_eq_zero.mp this.2)

/-- Auxiliary linear algebra: if `x, y` are linearly independent in `Fin 2 → ℝ`, they span
`Fin 2 → ℝ`. -/
private lemma span_fin2_of_linIndep {x y : Fin 2 → ℝ}
    (hli : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) (w : Fin 2 → ℝ) :
    ∃ a b : ℝ, w = a • x + b • y := by
  set D : ℝ := x 0 * y 1 - x 1 * y 0
  have hD : D ≠ 0 := by
    intro h0
    by_cases hx0 : x 0 = 0
    · by_cases hx1 : x 1 = 0
      · exact one_ne_zero (hli 1 0 (by ext i; fin_cases i <;> simp [hx0, hx1])).1
      · have hy0 : y 0 = 0 := by
          have h0' : -(x 1 * y 0) = 0 := by
            have := h0; dsimp only [D] at this; rw [hx0] at this; linarith
          exact (mul_eq_zero.mp (neg_eq_zero.mp h0')).resolve_left hx1
        have := hli (y 1) (-x 1) (by ext i; fin_cases i <;> simp [hx0, hy0]; ring)
        exact hx1 (neg_eq_zero.mp this.2)
    · have := hli (y 0) (-x 0) (by
        ext i; fin_cases i
        · simp; ring
        · simp; linarith [show D = x 0 * y 1 - x 1 * y 0 from rfl])
      exact hx0 (neg_eq_zero.mp this.2)
  refine ⟨(w 0 * y 1 - w 1 * y 0) / D, (x 0 * w 1 - x 1 * w 0) / D, ?_⟩
  ext i
  fin_cases i
  · change w 0 = (w 0 * y 1 - w 1 * y 0) / D * x 0 + (x 0 * w 1 - x 1 * w 0) / D * y 0
    field_simp [hD]; dsimp only [D]; ring
  · change w 1 = (w 0 * y 1 - w 1 * y 0) / D * x 1 + (x 0 * w 1 - x 1 * w 0) / D * y 1
    field_simp [hD]; dsimp only [D]; ring

/-- Auxiliary linear algebra: if `ω : (Fin 3 → ℝ) →L[ℝ] ℝ` is nonzero, `x, y ∈ ker ω` are
linearly independent, and `w ∈ ker ω`, then `w ∈ span_ℝ {x, y}`. -/
private lemma span_ker_fin3_of_linIndep {ω : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {x y w : Fin 3 → ℝ} (hω_ne : ω ≠ 0)
    (hωx : ω x = 0) (hωy : ω y = 0) (hωw : ω w = 0)
    (hli : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    ∃ a b : ℝ, w = a • x + b • y := by
  have hex_z : ∃ z : Fin 3 → ℝ, ω z ≠ 0 := by
    by_contra h; push Not at h; exact hω_ne (by ext v; exact h v)
  obtain ⟨z, hz⟩ := hex_z
  -- `T(a, b, c) = a • x + b • y + c • z` on `Fin 3 → ℝ` is injective, hence surjective.
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v ↦ v 0 • x + v 1 • y + v 2 • z
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hωv := congrArg ω hv
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
      hωx, hωy, mul_zero, add_zero, zero_add, map_zero] at hωv
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hωv).resolve_right hz
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hv2, zero_smul, add_zero] at hv
    obtain ⟨hv0, hv1⟩ := hli (v 0) (v 1) hv
    ext i; fin_cases i <;> assumption
  have hT_surj : Function.Surjective T := LinearMap.surjective_of_injective hT_inj
  obtain ⟨v, hv⟩ := hT_surj w
  have hωv := congrArg ω hv
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
    hωx, hωy, hωw, mul_zero, add_zero, zero_add] at hωv
  have hv2 : v 2 = 0 := (mul_eq_zero.mp hωv).resolve_right hz
  refine ⟨v 0, v 1, ?_⟩
  rw [← hv]
  simp [T, hv2]

/-- Auxiliary: if `4` vectors in `Fin d → ℝ` are linearly independent, then `4 ≤ d`. -/
private lemma four_le_of_four_linIndep {d : ℕ} {x₁ y₁ x₂ y₂ : Fin d → ℝ}
    (hli : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ • x₁ + b₁ • y₁ + a₂ • x₂ + b₂ • y₂ = 0 →
      a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0) : 4 ≤ d := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v ↦ v 0 • x₁ + v 1 • y₁ + v 2 • x₂ + v 3 • y₂
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨h0, h1, h2, h3⟩ := hli (v 0) (v 1) (v 2) (v 3) hv
    ext i; fin_cases i <;> assumption
  have hle := LinearMap.finrank_le_finrank_of_injective hL_inj
  simpa using hle

/-- **Diederich–Fornæss `ℂ³` Rank-0 Complex-Tangency Progress**: if `M = {graphDefFn φ = 0}` in
`ℂ³` is pseudoconvex with no nonconstant holomorphic curve near `0`, `F` generates
`vanishingIdealOn (leviDet φ) univ`, `{leviDet φ = 0}` is non-isolated at `0`, and the Rank-1
locus `{leviDet φ = 0} ∩ {leviTrace φ > 0} \ {0}` does not accumulate at `0`, then
`0 < detQuadFormF φ F q` occurs arbitrarily close to `0` on `{leviDet φ = 0} \ {0}`. -/
theorem exists_pos_detQuadFormF_dim1 {s : ℕ} {ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀)
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hφ0 : φ (0, 0) = 0)
    (hφ_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re)
    (hno : NoHoloCurveOn ρ₀ φ)
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ}
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hgen : Ideal.span (Set.range fun ℓ ↦
      TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ 0 (mem_ball_self hρ))) =
      vanishingIdealOn (leviDet φ) univ)
    (hno_rank1 : (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ∉
      closure ({q | leviDet φ q = 0} ∩ ({q | 0 < leviTrace φ q} ∩ ({0}ᶜ))))
    (hnot_iso : ¬ ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)),
      leviDet φ q = 0 → q = 0) :
    ∀ r > 0, ∃ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) r,
      leviDet φ q = 0 ∧ q ≠ 0 ∧ 0 < detQuadFormF φ F q := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨r₁, hr₁, hDet_le0⟩ := hcontra
  have hρ_half : 0 < ρ / 2 := half_pos hρ
  -- From `hno_rank1`, obtain a ball on which `{leviDet = 0} \ {0}` has `leviTrace = 0`.
  have hrk0_ev : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)),
      leviDet φ q = 0 → q ≠ 0 → leviTrace φ q = 0 := by
    rw [Metric.mem_closure_iff] at hno_rank1
    push Not at hno_rank1
    obtain ⟨r₀, hr₀, hr₀_disj⟩ := hno_rank1
    filter_upwards [ball_mem_nhds (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (lt_min hr₀ hρ_half)]
      with q hq hdet hne
    have hq_half : q ∈ ball 0 (ρ / 2) := ball_subset_ball (min_le_right _ _) hq
    have htr_nn : 0 ≤ leviTrace φ q := (redLevi_psd_2x2 hφ hq_half (hφ_levi q hq_half)).1
    by_contra htr_ne
    have htr_pos : 0 < leviTrace φ q := lt_of_le_of_ne htr_nn (Ne.symm htr_ne)
    have hge := hr₀_disj q ⟨hdet, htr_pos, hne⟩
    have hlt : dist 0 q < r₀ := by
      rw [dist_comm, ← mem_ball]; exact ball_subset_ball (min_le_left _ _) hq
    linarith
  let W : Set (ℝ × EuclideanSpace ℂ (Fin 2)) := ({0}ᶜ)
  have hW_open : IsOpen W := isOpen_compl_singleton
  have hacc : (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ∈
      closure ({q | leviDet φ q = 0} ∩ W) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    by_contra hnone
    push Not at hnone
    apply hnot_iso
    filter_upwards [ball_mem_nhds (0 : ℝ × EuclideanSpace ℂ (Fin 2)) hr] with q hq hZ
    by_contra hq0
    have hge := hnone q ⟨hZ, hq0⟩
    rw [dist_comm] at hge
    exact not_le_of_gt (mem_ball.mp hq) hge
  obtain ⟨t, F_W, hFW, hFW_gen⟩ := exists_fin_generators_vanishingIdealOn (leviDet φ) W
  have hFW_van : ∀ j : Fin t, ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)),
      leviDet φ q = 0 → q ∈ W → F_W j q = 0 := fun j ↦ by
    have hmem : TauCeti.analyticGerms.ofAnalyticAt (F_W j) (hFW j) ∈
        vanishingIdealOn (leviDet φ) W := by
      rw [← hFW_gen]; exact Ideal.subset_span ⟨j, rfl⟩
    exact (mem_vanishingIdealOn_iff (hFW j)).mp hmem
  have hμ_van : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)),
      leviDet φ q = 0 → q ∉ W → radSq q = 0 :=
    Filter.Eventually.of_forall fun q _ hq ↦ by
      have hq0 : q = 0 := by simpa [W] using hq
      subst hq0; simp [radSq_eq]
  have htrans := fderiv_eq_zero_of_multiplier_vanishingIdeal
    (analyticOnNhd_radSq 1 0 (mem_univ _)) hμ_van
    (fun ℓ ↦ hF ℓ 0 (mem_ball_self hρ)) hgen hFW hFW_van
  have hgl_ev := graphLift_mem_ball_eventually hρ hρ₀ hφ hφ0
  obtain ⟨r, hr, hr_prop⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (ball_mem_nhds (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (lt_min hr₁ hρ_half))
      (htrans.and (hgl_ev.and hrk0_ev)))
  obtain ⟨d, η, γ, proj, hd_le, hη, hγ_an, hγ_mem, _, hproj_inv, hrange⟩ :=
    exists_regular_submanifold_of_vanishingIdealOn
      (analyticOnNhd_leviDet hφ 0 (mem_ball_self hρ_half)) hW_open hacc hFW hFW_gen hr
  have hd_le5 : d ≤ 5 := by
    have hfr : Module.finrank ℝ (ℝ × EuclideanSpace ℂ (Fin 2)) = 5 := by
      rw [Module.finrank_prod, Module.finrank_self]
      have hC2 : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
        have h1 := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 2))
        simp [Complex.finrank_real_complex] at h1
        omega
      omega
    omega
  let γ_M : (Fin d → ℝ) → EuclideanSpace ℂ (Fin 3) := fun u ↦ graphLift φ (γ u)
  have hγ_half : ∀ u ∈ ball (0 : Fin d → ℝ) η, γ u ∈ ball 0 (ρ / 2) := fun u hu ↦
    ball_subset_ball (min_le_right _ _) (hr_prop (γ u) (hγ_mem u hu).2).1
  have hγM_an : AnalyticOnNhd ℝ γ_M (ball 0 η) := fun u hu ↦
    (analyticOnNhd_graphLift hφ (γ u) (ball_subset_ball (by linarith) (hγ_half u hu))).comp
      (hγ_an u hu)
  have hred0 : ∀ u ∈ ball (0 : Fin d → ℝ) η,
      ∀ v' w' : EuclideanSpace ℂ (Fin 2), redLevi φ (γ u) v' w' = 0 := fun u hu v' w' ↦ by
    obtain ⟨⟨hdet, hqW⟩, hqr⟩ := hγ_mem u hu
    have htr0 := (hr_prop (γ u) hqr).2.2.2 hdet hqW
    exact redLevi_eq_zero_of_trace_eq_zero hφ (hγ_half u hu) (hφ_levi (γ u) (hγ_half u hu))
      htr0 v' w'
  -- Coefficients `a ℓ q, b ℓ q` of `cdiff (F ℓ ∘ imTailCLM 1)` along `e11, e21`.
  let aF : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℂ := fun ℓ q ↦
    cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e11)
  let bF : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℂ := fun ℓ q ↦
    cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e21)
  -- Every `2 × 2` minor vanishes on `γ (ball 0 η)`.
  have hminor0 : ∀ u ∈ ball (0 : Fin d → ℝ) η, ∀ i j : Fin s,
      aF i (γ u) * bF j (γ u) - aF j (γ u) * bF i (γ u) = 0 := by
    intro u hu i j
    obtain ⟨⟨hdet, hqW⟩, hqr⟩ := hγ_mem u hu
    have hq_r1 : γ u ∈ ball 0 r₁ := ball_subset_ball (min_le_left _ _) (hr_prop (γ u) hqr).1
    have hle := hDet_le0 (γ u) hq_r1 hdet hqW
    rw [detQuadFormF_eq_sum_sq] at hle
    have hsum_nn : 0 ≤ ∑ p : Fin s × Fin s, Complex.normSq (aF p.1 (γ u) * bF p.2 (γ u) -
        aF p.2 (γ u) * bF p.1 (γ u)) :=
      Finset.sum_nonneg fun p _ ↦ Complex.normSq_nonneg _
    have hsum0 : ∑ p : Fin s × Fin s, Complex.normSq (aF p.1 (γ u) * bF p.2 (γ u) -
        aF p.2 (γ u) * bF p.1 (γ u)) = 0 := by linarith
    have hns0 := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ Complex.normSq_nonneg _)).mp hsum0
      (i, j) (Finset.mem_univ (i, j))
    exact Complex.normSq_eq_zero.mp hns0
  -- Any `v' : ℂ²` killed by all `(aF ℓ, bF ℓ)` lifts to tangent vectors of `γ`.
  have hlift_of_ker : ∀ u ∈ ball (0 : Fin d → ℝ) η, ∀ v' : EuclideanSpace ℂ (Fin 2),
      (∀ ℓ : Fin s, v'.ofLp 0 * aF ℓ (γ u) + v'.ofLp 1 * bF ℓ (γ u) = 0) →
      fderiv ℝ γ u (proj (imTailCLM 1 (tangLift φ (γ u) v'))) =
        imTailCLM 1 (tangLift φ (γ u) v') ∧
      fderiv ℝ γ u (proj (imTailCLM 1 (I • tangLift φ (γ u) v'))) =
        imTailCLM 1 (I • tangLift φ (γ u) v') := by
    intro u hu v' hv'
    obtain ⟨⟨hdet, hqW⟩, hqr⟩ := hγ_mem u hu
    have hq_ρ : γ u ∈ ball 0 ρ := ball_subset_ball (by linarith) (hγ_half u hu)
    have hcd0 : ∀ ℓ : Fin s, cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 (γ u))
        (tangLift φ (γ u) v') = 0 := fun ℓ ↦ by
      conv_lhs => rw [eq_coord_e11_add_e21 v', map_add, map_smul, map_smul]
      simp only [map_add, map_smul, smul_eq_mul]
      exact hv' ℓ
    have hrad_ne : radSq (γ u) ≠ 0 := by
      intro h0
      have hns := (norm_sq_le_radSq_and_le (γ u)).1
      rw [h0] at hns
      exact hqW (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hns (sq_nonneg _))))
    have htr_u := (hr_prop (γ u) hqr).2.1 hdet hqW hrad_ne
    have h1 := htr_u _ (fun ℓ ↦ (fderiv_imTail_eq_zero_of_cdiff_eq_zero
      (hF ℓ (γ u) hq_ρ).differentiableAt (hcd0 ℓ)).1)
    have h2 := htr_u _ (fun ℓ ↦ (fderiv_imTail_eq_zero_of_cdiff_eq_zero
      (hF ℓ (γ u) hq_ρ).differentiableAt (hcd0 ℓ)).2)
    exact ⟨(fderiv_left_inv_of_comp hγ_an hproj_inv hu).2.2 _ ((hrange u hu _).mpr h1),
      (fderiv_left_inv_of_comp hγ_an hproj_inv hu).2.2 _ ((hrange u hu _).mpr h2)⟩
  -- Lifting `v' ≠ 0` gives linearly independent pair in `Fin d → ℝ`.
  have hpair_li : ∀ u ∈ ball (0 : Fin d → ℝ) η, ∀ v' : EuclideanSpace ℂ (Fin 2),
      v' ≠ 0 → (∀ ℓ : Fin s, v'.ofLp 0 * aF ℓ (γ u) + v'.ofLp 1 * bF ℓ (γ u) = 0) →
      ∀ α β : ℝ, α • proj (imTailCLM 1 (tangLift φ (γ u) v')) +
        β • proj (imTailCLM 1 (I • tangLift φ (γ u) v')) = 0 → α = 0 ∧ β = 0 := by
    intro u hu v' hv'_ne hv'_ker α β hlin
    obtain ⟨h1, h2⟩ := hlift_of_ker u hu v' hv'_ker
    have hM1 := fderiv_graphLift_comp_apply hφ (hγ_an u hu).differentiableAt (hγ_half u hu) h1
    have hM2 := fderiv_graphLift_comp_I_apply hφ (hγ_an u hu).differentiableAt (hγ_half u hu) h2
    have htail_rsmul : ∀ (r : ℝ) (w : EuclideanSpace ℂ (Fin 3)),
        euclideanTail (r • w) = r • euclideanTail w := fun r w ↦ by ext i; rfl
    have h0 := congrArg (fun w ↦ euclideanTail (fderiv ℝ γ_M u w)) hlin
    rw [map_add, (fderiv ℝ γ_M u).map_smul, (fderiv ℝ γ_M u).map_smul, hM1, hM2, map_zero,
      euclideanTail_zero, euclideanTail_add, htail_rsmul, htail_rsmul, euclideanTail_smul] at h0
    have ht : euclideanTail (tangLift φ (γ u) v') = v' := by
      simp [tangLift_apply, euclideanTail_sub, euclideanTail_tailEmb, euclideanTail_smul,
        euclideanTail_single_zero]
    rw [ht] at h0
    have hc : (((α : ℂ) + (β : ℂ) * I) • v') = 0 := by
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
      exact h0
    have hc0 : (α : ℂ) + (β : ℂ) * I = 0 := (smul_eq_zero.mp hc).resolve_right hv'_ne
    exact ⟨by simpa using congrArg Complex.re hc0, by simpa using congrArg Complex.im hc0⟩
  -- For every `u`, some nonzero `v'` lies in the kernel of all `(aF ℓ, bF ℓ)`, hence `2 ≤ d`.
  have hex_ker_nz : ∀ u ∈ ball (0 : Fin d → ℝ) η, ∃ v' : EuclideanSpace ℂ (Fin 2),
      v' ≠ 0 ∧ ∀ ℓ : Fin s, v'.ofLp 0 * aF ℓ (γ u) + v'.ofLp 1 * bF ℓ (γ u) = 0 := by
    intro u hu
    by_cases hall : ∀ ℓ : Fin s, aF ℓ (γ u) = 0 ∧ bF ℓ (γ u) = 0
    · refine ⟨e11, fun h0 ↦ (one_ne_zero (α := ℂ)) (by
        simpa [e11_ofLp_zero] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0),
        fun ℓ ↦ by simp [(hall ℓ).1, (hall ℓ).2]⟩
    · push Not at hall
      obtain ⟨ℓ₀, hℓ₀⟩ := hall
      let v' : EuclideanSpace ℂ (Fin 2) := bF ℓ₀ (γ u) • e11 - aF ℓ₀ (γ u) • e21
      refine ⟨v', ?_, fun ℓ ↦ ?_⟩
      · intro h0
        have h00 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
        have h01 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
        simp only [v', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e11_ofLp_zero, e11_ofLp_one,
          e21_ofLp_zero, e21_ofLp_one, mul_one, mul_zero, sub_zero, zero_sub, PiLp.zero_apply,
          neg_eq_zero] at h00 h01
        exact hℓ₀ h01 h00
      · have h00 : v'.ofLp 0 = bF ℓ₀ (γ u) := by simp [v', e11_ofLp_zero, e21_ofLp_zero]
        have h01 : v'.ofLp 1 = -aF ℓ₀ (γ u) := by simp [v', e11_ofLp_one, e21_ofLp_one]
        rw [h00, h01]
        linear_combination -(hminor0 u hu ℓ₀ ℓ)
  -- When `d ≤ 3`, at every `u` some `ℓ₀` has `(aF ℓ₀ (γ u), bF ℓ₀ (γ u)) ≠ (0, 0)`.
  have hex_nz_ab_of_le3 : d ≤ 3 → ∀ u ∈ ball (0 : Fin d → ℝ) η,
      ∃ ℓ₀ : Fin s, aF ℓ₀ (γ u) ≠ 0 ∨ bF ℓ₀ (γ u) ≠ 0 := by
    intro hd3 u hu
    by_contra hall
    push Not at hall
    have hk1 : ∀ ℓ : Fin s, e11.ofLp 0 * aF ℓ (γ u) + e11.ofLp 1 * bF ℓ (γ u) = 0 :=
      fun ℓ ↦ by simp [(hall ℓ).1, (hall ℓ).2]
    have hk2 : ∀ ℓ : Fin s, e21.ofLp 0 * aF ℓ (γ u) + e21.ofLp 1 * bF ℓ (γ u) = 0 :=
      fun ℓ ↦ by simp [(hall ℓ).1, (hall ℓ).2]
    obtain ⟨h1x, h1y⟩ := hlift_of_ker u hu e11 hk1
    obtain ⟨h2x, h2y⟩ := hlift_of_ker u hu e21 hk2
    have hM1x := fderiv_graphLift_comp_apply hφ (hγ_an u hu).differentiableAt (hγ_half u hu) h1x
    have hM1y :=
      fderiv_graphLift_comp_I_apply hφ (hγ_an u hu).differentiableAt (hγ_half u hu) h1y
    have hM2x := fderiv_graphLift_comp_apply hφ (hγ_an u hu).differentiableAt (hγ_half u hu) h2x
    have hM2y :=
      fderiv_graphLift_comp_I_apply hφ (hγ_an u hu).differentiableAt (hγ_half u hu) h2y
    have htail_rsmul : ∀ (r : ℝ) (w : EuclideanSpace ℂ (Fin 3)),
        euclideanTail (r • w) = r • euclideanTail w := fun r w ↦ by ext i; rfl
    have h4 := four_le_of_four_linIndep (x₁ := proj (imTailCLM 1 (tangLift φ (γ u) e11)))
      (y₁ := proj (imTailCLM 1 (I • tangLift φ (γ u) e11)))
      (x₂ := proj (imTailCLM 1 (tangLift φ (γ u) e21)))
      (y₂ := proj (imTailCLM 1 (I • tangLift φ (γ u) e21)))
      fun a₁ b₁ a₂ b₂ hlin ↦ by
        have h0 := congrArg (fun w ↦ euclideanTail (fderiv ℝ γ_M u w)) hlin
        rw [map_add, map_add, map_add, (fderiv ℝ γ_M u).map_smul, (fderiv ℝ γ_M u).map_smul,
          (fderiv ℝ γ_M u).map_smul, (fderiv ℝ γ_M u).map_smul,
          hM1x, hM1y, hM2x, hM2y, map_zero, euclideanTail_zero,
          euclideanTail_add, euclideanTail_add, euclideanTail_add,
          htail_rsmul, htail_rsmul, htail_rsmul, htail_rsmul,
          euclideanTail_smul, euclideanTail_smul] at h0
        have ht1 : euclideanTail (tangLift φ (γ u) e11) = e11 := by
          simp [tangLift_apply, euclideanTail_sub, euclideanTail_tailEmb, euclideanTail_smul,
            euclideanTail_single_zero]
        have ht2 : euclideanTail (tangLift φ (γ u) e21) = e21 := by
          simp [tangLift_apply, euclideanTail_sub, euclideanTail_tailEmb, euclideanTail_smul,
            euclideanTail_single_zero]
        rw [ht1, ht2] at h0
        have hc0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
        have hc1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
          Complex.real_smul, e11_ofLp_zero, e11_ofLp_one, e21_ofLp_zero, e21_ofLp_one,
          mul_one, mul_zero, add_zero, zero_add] at hc0 hc1
        exact ⟨by simpa using congrArg Complex.re hc0, by simpa using congrArg Complex.im hc0,
          by simpa using congrArg Complex.re hc1, by simpa using congrArg Complex.im hc1⟩
    omega
  have hd_ge2 : 2 ≤ d := by
    obtain ⟨v', hv'_ne, hv'_ker⟩ := hex_ker_nz 0 (mem_ball_self hη)
    exact two_le_of_linIndep_pair (hpair_li 0 (mem_ball_self hη) v' hv'_ne hv'_ker)
  -- Complex-tangency `1`-form `ω u : (Fin d → ℝ) →L[ℝ] ℝ`.
  let ω : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ := fun u ↦
    (fderiv ℝ (graphDefFn φ) (γ_M u)).comp
      (((I : ℂ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 3))).comp
        (fderiv ℝ γ_M u))
  -- Helper: any tangential `3`-manifold `Γ` inside `ball 0 (ρ / 2)` with
  -- `graphLift φ (Γ 0) ∈ ball 0 ρ₀` contradicts `hno`.
  have hcontra_cr3 : ∀ (η₃ : ℝ) (Γ : (Fin 3 → ℝ) → ℝ × EuclideanSpace ℂ (Fin 2)),
      0 < η₃ → AnalyticOnNhd ℝ Γ (ball 0 η₃) →
      (∀ t ∈ ball (0 : Fin 3 → ℝ) η₃, Γ t ∈ ball 0 (ρ / 2)) →
      Function.Injective (fderiv ℝ Γ 0) →
      (∀ t ∈ ball (0 : Fin 3 → ℝ) η₃, ∀ w : Fin 3 → ℝ,
        cdiff (graphDefFn φ) (graphLift φ (Γ t))
          (fderiv ℝ (fun s ↦ graphLift φ (Γ s)) t w) = 0) →
      graphLift φ (Γ 0) ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₀ → False := by
    intro η₃ Γ hη₃ hΓ_an hΓ_ball hΓ_inj hΓ_T hΓ0_R
    obtain ⟨ε, σ, hε, hσ_an, hσ_mem, ⟨ζ, hζ, hσ_ne⟩⟩ :=
      exists_holoCurve_of_cr3_in_complexTangent hρ hη₃ hφ hφ_levi hΓ_an hΓ_ball
        hΓ_inj hΓ_T hΓ0_R
    exact hσ_ne (hno ε σ hε hσ_an hσ_mem ζ hζ)
  -- Split on whether `ω ≡ 0` on `ball 0 η`.
  by_cases hω_all0 : ∀ u ∈ ball (0 : Fin d → ℝ) η, ω u = 0
  · -- Case 1: `γ_M` is everywhere tangent to `H_ℝ(M)` (`d ∈ {2, 3, 4}`).
    have hT_all : ∀ u ∈ ball (0 : Fin d → ℝ) η, ∀ w : Fin d → ℝ,
        cdiff (graphDefFn φ) (γ_M u) (fderiv ℝ γ_M u w) = 0 := fun u hu w ↦ by
      have hre := fderiv_graphDefFn_comp_graphLift_eq_zero hφ
        (hγ_an u hu).differentiableAt (hγ_half u hu) w
      have him : fderiv ℝ (graphDefFn φ) (γ_M u) (I • fderiv ℝ γ_M u w) = 0 := by
        simpa [ω] using congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L w) (hω_all0 u hu)
      rw [cdiff_apply, hre, him]; simp
    have hd_lt5 : d < 5 := by
      by_contra h5
      have hd5 : d = 5 := by omega
      subst hd5
      have hfr : Module.finrank ℝ (Fin 5 → ℝ) =
          Module.finrank ℝ (ℝ × EuclideanSpace ℂ (Fin 2)) := by
        rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self]
        have hC2 : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
          have h1 := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 2))
          simp [Complex.finrank_real_complex] at h1; omega
        omega
      have hsurj : Function.Surjective (fderiv ℝ γ 0) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp
          (fderiv_left_inv_of_comp hγ_an hproj_inv (mem_ball_self hη)).2.1
      obtain ⟨w, hw⟩ := hsurj ((1 : ℝ), (0 : EuclideanSpace ℂ (Fin 2)))
      have hcd0 := hT_all 0 (mem_ball_self hη) w
      have hq0_half := hγ_half 0 (mem_ball_self hη)
      have hφd : DifferentiableAt ℝ φ (γ 0) :=
        (hφ (γ 0) (ball_subset_ball (by linarith) hq0_half)).differentiableAt
      have hgl_d : HasFDerivAt (graphLift φ)
          (liftZeroCLM 1 -
            (Complex.ofRealCLM.comp (fderiv ℝ φ (γ 0))).smulRight (EuclideanSpace.single 0 1))
          (γ 0) :=
        (liftZeroCLM 1).hasFDerivAt.sub
          ((Complex.ofRealCLM.hasFDerivAt.comp (γ 0) hφd.hasFDerivAt).smul_const _)
      have hcomp := hgl_d.comp 0 (hγ_an 0 (mem_ball_self hη)).differentiableAt.hasFDerivAt
      have hval : fderiv ℝ γ_M 0 w =
          ((-(fderiv ℝ φ (γ 0) (1, 0)) : ℂ) + I) •
            EuclideanSpace.single (0 : Fin 3) (1 : ℂ) := by
        rw [show γ_M = graphLift φ ∘ γ from rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply, hw]
        simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
        have hlift1 : liftZeroCLM 1 ((1 : ℝ), (0 : EuclideanSpace ℂ (Fin 2))) =
            I • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) := by
          ext j; fin_cases j
          · simp [liftZeroCLM_apply_zero]
          · have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0)
              (euclideanTail_liftZeroCLM 1 ((1 : ℝ), (0 : EuclideanSpace ℂ (Fin 2))))
            rw [euclideanTail_apply] at h; simpa using h
          · have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1)
              (euclideanTail_liftZeroCLM 1 ((1 : ℝ), (0 : EuclideanSpace ℂ (Fin 2))))
            rw [euclideanTail_apply] at h; simpa using h
        rw [hlift1, add_smul, sub_eq_add_neg, add_comm, ← neg_smul]
      rw [hval, map_smul, smul_eq_mul] at hcd0
      have hcoeff_ne : (-(fderiv ℝ φ (γ 0) (1, 0)) : ℂ) + I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this
      have hnorm_zero := (mul_eq_zero.mp hcd0).resolve_left hcoeff_ne
      have hcd_shift : cdiff (graphDefFn φ) (γ_M 0) (EuclideanSpace.single 0 1) =
          normalCoeff φ (γ 0) := by
        have hgm : γ_M 0 = liftZeroCLM 1 (γ 0) +
            ((-φ (γ 0) : ℝ) : ℂ) • EuclideanSpace.single 0 1 := by
          dsimp only [γ_M]
          rw [graphLift_eq, Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
        rw [hgm, cdiff_apply, fderiv_graphDefFn_add_real_single_zero, normalCoeff_eq, cdiff_apply]
      rw [hcd_shift] at hnorm_zero
      have := one_le_norm_normalCoeff hφ hq0_half
      rw [hnorm_zero, norm_zero] at this
      linarith
    interval_cases d
    · -- `d = 2`: `X, Y` span `Fin 2 → ℝ`, hence involutive.
      obtain ⟨ℓ₀, hℓ₀⟩ := hex_nz_ab_of_le3 (by decide) 0 (mem_ball_self hη)
      let v' : (ℝ × EuclideanSpace ℂ (Fin 2)) → EuclideanSpace ℂ (Fin 2) :=
        fun q ↦ bF ℓ₀ q • e11 - aF ℓ₀ q • e21
      have hv'_an : AnalyticOnNhd ℝ v' (ball 0 (ρ / 2)) := fun q hq ↦
        ((analyticOnNhd_cdiff_tangLift hφ (hF ℓ₀) e21 q hq).smul analyticAt_const).sub
          ((analyticOnNhd_cdiff_tangLift hφ (hF ℓ₀) e11 q hq).smul analyticAt_const)
      have hv'0 : v' (γ 0) ≠ 0 := fun h0 ↦ by
        have h00 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
        have h01 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
        simp only [v', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e11_ofLp_zero, e11_ofLp_one,
          e21_ofLp_zero, e21_ofLp_one, mul_one, mul_zero, sub_zero, zero_sub, PiLp.zero_apply,
          neg_eq_zero] at h00 h01
        rcases hℓ₀ with ha | hb
        · exact ha h01
        · exact hb h00
      have hv'_ker : ∀ u ∈ ball (0 : Fin 2 → ℝ) η, ∀ ℓ : Fin s,
          (v' (γ u)).ofLp 0 * aF ℓ (γ u) + (v' (γ u)).ofLp 1 * bF ℓ (γ u) = 0 :=
        fun u hu ℓ ↦ by
          have h00 : (v' (γ u)).ofLp 0 = bF ℓ₀ (γ u) := by
            simp [v', e11_ofLp_zero, e21_ofLp_zero]
          have h01 : (v' (γ u)).ofLp 1 = -aF ℓ₀ (γ u) := by
            simp [v', e11_ofLp_one, e21_ofLp_one]
          rw [h00, h01]; linear_combination -(hminor0 u hu ℓ₀ ℓ)
      have hv'_cont : ContinuousAt (fun u ↦ v' (γ u)) 0 :=
        (hv'_an (γ 0) (hγ_half 0 (mem_ball_self hη))).continuousAt.comp
          (hγ_an 0 (mem_ball_self hη)).continuousAt
      obtain ⟨η₁, hη₁, hη₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp
        (Filter.Eventually.and (ball_mem_nhds (0 : Fin 2 → ℝ) hη) (hv'_cont.eventually_ne hv'0))
      let X : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
        fun u ↦ proj (imTailCLM 1 (tangLift φ (γ u) (v' (γ u))))
      let Y : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
        fun u ↦ proj (imTailCLM 1 (I • tangLift φ (γ u) (v' (γ u))))
      have hX_an : AnalyticOnNhd ℝ X (ball 0 η₁) := fun u hu ↦
        ((proj.comp (imTailCLM 1)).analyticAt _).comp
          ((analyticAt_tangLift_comp hφ (hγ_half u (hη₁_prop u hu).1)
            (hv'_an (γ u) (hγ_half u (hη₁_prop u hu).1))).comp (hγ_an u (hη₁_prop u hu).1))
      have hY_an : AnalyticOnNhd ℝ Y (ball 0 η₁) := fun u hu ↦
        ((proj.comp (imTailCLM 1)).analyticAt _).comp
          ((((I : ℂ) • ContinuousLinearMap.id ℝ
              (EuclideanSpace ℂ (Fin 3))).analyticAt _).comp
            ((analyticAt_tangLift_comp hφ (hγ_half u (hη₁_prop u hu).1)
              (hv'_an (γ u) (hγ_half u (hη₁_prop u hu).1))).comp
              (hγ_an u (hη₁_prop u hu).1)))
      have hγMX : ∀ u ∈ ball (0 : Fin 2 → ℝ) η₁,
          fderiv ℝ γ_M u (X u) = tangLift φ (γ u) (v' (γ u)) := fun u hu ↦
        fderiv_graphLift_comp_apply hφ (hγ_an u (hη₁_prop u hu).1).differentiableAt
          (hγ_half u (hη₁_prop u hu).1)
          (hlift_of_ker u (hη₁_prop u hu).1 (v' (γ u)) (hv'_ker u (hη₁_prop u hu).1)).1
      have hγMY : ∀ u ∈ ball (0 : Fin 2 → ℝ) η₁,
          fderiv ℝ γ_M u (Y u) = I • tangLift φ (γ u) (v' (γ u)) := fun u hu ↦
        fderiv_graphLift_comp_I_apply hφ (hγ_an u (hη₁_prop u hu).1).differentiableAt
          (hγ_half u (hη₁_prop u hu).1)
          (hlift_of_ker u (hη₁_prop u hu).1 (v' (γ u)) (hv'_ker u (hη₁_prop u hu).1)).2
      have hX0 : fderiv ℝ γ_M 0 (X 0) ≠ 0 := by
        rw [hγMX 0 (mem_ball_self hη₁)]
        intro h0
        have ht := congrArg euclideanTail h0
        simp only [tangLift_apply, euclideanTail_sub, euclideanTail_tailEmb, euclideanTail_smul,
          euclideanTail_single_zero, smul_zero, sub_zero, euclideanTail_zero] at ht
        exact hv'0 ht
      have hinv : ∀ u ∈ ball (0 : Fin 2 → ℝ) η₁,
          ∃ α β : ℝ, lieBracket X Y u = α • X u + β • Y u := fun u hu ↦
        span_fin2_of_linIndep
          (hpair_li u (hη₁_prop u hu).1 (v' (γ u)) (hη₁_prop u hu).2
            (hv'_ker u (hη₁_prop u hu).1)) _
      obtain ⟨ε, σ, hε, hσ_an, _, hσ_img, ⟨ζ, hζ, hσ_ne⟩⟩ :=
        exists_holoCurve_of_involutive_2d hη₁
          (fun u hu ↦ ((hγM_an u (hη₁_prop u hu).1).contDiffAt (n := 2)).contDiffWithinAt)
          (fun u hu ↦ ((hX_an u hu).contDiffAt (n := 1)).contDiffWithinAt)
          (fun u hu ↦ ((hY_an u hu).contDiffAt (n := 1)).contDiffWithinAt)
          (fun u hu ↦ by rw [hγMX u hu, hγMY u hu]) hX0 hinv
      exact hσ_ne (hno ε σ hε hσ_an (fun t ht ↦ by
        obtain ⟨u, hu, htu⟩ := hσ_img t ht
        rw [htu]
        exact ⟨(hr_prop (γ u) (hγ_mem u (hη₁_prop u hu).1).2).2.2.1,
          graphDefFn_graphLift φ (γ u)⟩) ζ hζ)
    · -- `d = 3`: direct call to `exists_holoCurve_of_cr3_in_complexTangent`.
      exact hcontra_cr3 η γ hη hγ_an hγ_half
        (fderiv_left_inv_of_comp hγ_an hproj_inv (mem_ball_self hη)).2.1 hT_all
        (hr_prop (γ 0) (hγ_mem 0 (mem_ball_self hη)).2).2.2.1
    · -- `d = 4`: slice to `Fin 3 → ℝ` and call `exists_holoCurve_of_cr3_in_complexTangent`.
      let ι₃ : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun t ↦ ![t 0, t 1, t 2, 0]
            map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
            map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
      have hι₃_norm : ∀ t : Fin 3 → ℝ, ‖ι₃ t‖ ≤ ‖t‖ := fun t ↦ by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg t)]
        intro i; fin_cases i
        · exact norm_le_pi_norm t 0
        · exact norm_le_pi_norm t 1
        · exact norm_le_pi_norm t 2
        · simp [ι₃]
      have hι₃_inj : Function.Injective ι₃ := fun a b h ↦ by
        ext i; fin_cases i
        · simpa [ι₃] using congrFun h 0
        · simpa [ι₃] using congrFun h 1
        · simpa [ι₃] using congrFun h 2
      have hι₃_ball :
          ∀ t ∈ ball (0 : Fin 3 → ℝ) η, ι₃ t ∈ ball (0 : Fin 4 → ℝ) η :=
        fun t ht ↦ mem_ball_zero_iff.mpr ((hι₃_norm t).trans_lt (mem_ball_zero_iff.mp ht))
      refine hcontra_cr3 η (fun t ↦ γ (ι₃ t)) hη
        (fun t ht ↦ (hγ_an (ι₃ t) (hι₃_ball t ht)).comp (ι₃.analyticAt t))
        (fun t ht ↦ hγ_half (ι₃ t) (hι₃_ball t ht)) ?_ (fun t ht w ↦ ?_) ?_
      · have hγ0_d : HasFDerivAt γ (fderiv ℝ γ 0) (ι₃ 0) := by
          rw [map_zero]; exact (hγ_an 0 (mem_ball_self hη)).differentiableAt.hasFDerivAt
        have hcomp := (hγ0_d.comp (0 : Fin 3 → ℝ) (ι₃.hasFDerivAt (x := (0 : Fin 3 → ℝ)))).fderiv
        rw [show (fun t ↦ γ (ι₃ t)) = γ ∘ ι₃ from rfl, hcomp]
        exact (fderiv_left_inv_of_comp hγ_an hproj_inv (mem_ball_self hη)).2.1.comp hι₃_inj
      · have hcomp := ((hγM_an (ι₃ t) (hι₃_ball t ht)).differentiableAt.hasFDerivAt.comp t
          ι₃.hasFDerivAt).fderiv
        rw [show (fun s ↦ graphLift φ (γ (ι₃ s))) = γ_M ∘ ι₃ from rfl, hcomp]
        exact hT_all (ι₃ t) (hι₃_ball t ht) (ι₃ w)
      · rw [map_zero]
        exact (hr_prop (γ 0) (hγ_mem 0 (mem_ball_self hη)).2).2.2.1
  · -- Case 2: `∃ u₀ ∈ ball 0 η, ω u₀ ≠ 0`.
    push Not at hω_all0
    obtain ⟨u₀, hu₀, hω0_ne⟩ := hω_all0
    have hd_ge3 : 3 ≤ d := by
      by_contra hlt
      have hd2 : d = 2 := by omega
      subst hd2
      obtain ⟨v', hv'_ne, hv'_ker⟩ := hex_ker_nz u₀ hu₀
      obtain ⟨h1, h2⟩ := hlift_of_ker u₀ hu₀ v' hv'_ker
      have hM1 := fderiv_graphLift_comp_apply hφ (hγ_an u₀ hu₀).differentiableAt
        (hγ_half u₀ hu₀) h1
      have hM2 := fderiv_graphLift_comp_I_apply hφ (hγ_an u₀ hu₀).differentiableAt
        (hγ_half u₀ hu₀) h2
      have hω1 : ω u₀ (proj (imTailCLM 1 (tangLift φ (γ u₀) v'))) = 0 := by
        dsimp only [ω, γ_M]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hM1, smul_apply,
          ContinuousLinearMap.id_apply]
        have hcd := cdiff_graphDefFn_tangLift hφ (w := graphLift φ (γ u₀))
          (by rw [imTailCLM_graphLift]; exact hγ_half u₀ hu₀) v'
        rw [imTailCLM_graphLift] at hcd
        have := congrArg Complex.im hcd
        simp only [cdiff_apply, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero,
          Complex.zero_im] at this
        exact this
      have hω2 : ω u₀ (proj (imTailCLM 1 (I • tangLift φ (γ u₀) v'))) = 0 := by
        dsimp only [ω, γ_M]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hM2, smul_apply,
          ContinuousLinearMap.id_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
        have hcd := cdiff_graphDefFn_tangLift hφ (w := graphLift φ (γ u₀))
          (by rw [imTailCLM_graphLift]; exact hγ_half u₀ hu₀) v'
        rw [imTailCLM_graphLift] at hcd
        have hre : fderiv ℝ (graphDefFn φ) (graphLift φ (γ u₀)) (tangLift φ (γ u₀) v') = 0 := by
          simpa [cdiff_apply] using congrArg Complex.re hcd
        rw [hre, neg_zero]
      apply hω0_ne
      ext w
      obtain ⟨α, β, rfl⟩ := span_fin2_of_linIndep (hpair_li u₀ hu₀ v' hv'_ne hv'_ker) w
      rw [map_add, map_smul, map_smul, hω1, hω2, smul_zero, smul_zero, add_zero, zero_apply]
    by_cases hd3 : d = 3
    · -- `d = 3`: `X, Y` span the `2`-dim kernel `ker(ω u)` near `u₀`, involutive.
      subst hd3
      obtain ⟨ℓ₀, hℓ₀⟩ := hex_nz_ab_of_le3 le_rfl u₀ hu₀
      let v' : (ℝ × EuclideanSpace ℂ (Fin 2)) → EuclideanSpace ℂ (Fin 2) :=
        fun q ↦ bF ℓ₀ q • e11 - aF ℓ₀ q • e21
      have hv'_an : AnalyticOnNhd ℝ v' (ball 0 (ρ / 2)) := fun q hq ↦
        ((analyticOnNhd_cdiff_tangLift hφ (hF ℓ₀) e21 q hq).smul analyticAt_const).sub
          ((analyticOnNhd_cdiff_tangLift hφ (hF ℓ₀) e11 q hq).smul analyticAt_const)
      have hv'0 : v' (γ u₀) ≠ 0 := fun h0 ↦ by
        have h00 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
        have h01 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
        simp only [v', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e11_ofLp_zero, e11_ofLp_one,
          e21_ofLp_zero, e21_ofLp_one, mul_one, mul_zero, sub_zero, zero_sub, PiLp.zero_apply,
          neg_eq_zero] at h00 h01
        rcases hℓ₀ with ha | hb
        · exact ha h01
        · exact hb h00
      have hv'_ker : ∀ u ∈ ball (0 : Fin 3 → ℝ) η, ∀ ℓ : Fin s,
          (v' (γ u)).ofLp 0 * aF ℓ (γ u) + (v' (γ u)).ofLp 1 * bF ℓ (γ u) = 0 :=
        fun u hu ℓ ↦ by
          have h00 : (v' (γ u)).ofLp 0 = bF ℓ₀ (γ u) := by
            simp [v', e11_ofLp_zero, e21_ofLp_zero]
          have h01 : (v' (γ u)).ofLp 1 = -aF ℓ₀ (γ u) := by
            simp [v', e11_ofLp_one, e21_ofLp_one]
          rw [h00, h01]; linear_combination -(hminor0 u hu ℓ₀ ℓ)
      have hex_z : ∃ z : Fin 3 → ℝ, ω u₀ z ≠ 0 := by
        by_contra h; push Not at h; exact hω0_ne (by ext w; exact h w)
      obtain ⟨z₀, hz₀⟩ := hex_z
      have hωz_cont : ContinuousAt (fun u ↦ ω u z₀) u₀ := by
        have hqU : γ_M u₀ ∈ (imTailCLM 1) ⁻¹' ball 0 (ρ / 2) := by
          change imTailCLM 1 (graphLift φ (γ u₀)) ∈ ball 0 (ρ / 2)
          rw [imTailCLM_graphLift]; exact hγ_half u₀ hu₀
        have hr_an0 : AnalyticAt ℝ (graphDefFn φ) (γ_M u₀) :=
          ((Complex.reCLM.comp
            ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).restrictScalars ℝ)).analyticAt _).add
            ((hφ _ (ball_subset_ball (by linarith) hqU)).comp ((imTailCLM 1).analyticAt _))
        have h1 : AnalyticAt ℝ (fun u ↦ fderiv ℝ (graphDefFn φ) (γ_M u)) u₀ :=
          hr_an0.fderiv.comp (hγM_an u₀ hu₀)
        have h2 : AnalyticAt ℝ (fun u ↦ I • fderiv ℝ γ_M u z₀) u₀ :=
          (((I : ℂ) • ContinuousLinearMap.id ℝ
              (EuclideanSpace ℂ (Fin 3))).analyticAt _).comp
            (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin 3)) z₀).analyticAt _).comp
              (hγM_an u₀ hu₀).fderiv)
        exact (((ContinuousLinearMap.id ℝ
          (EuclideanSpace ℂ (Fin 3) →L[ℝ] ℝ)).analyticAt_bilinear _).comp
          (h1.prod h2)).continuousAt
      have hv'_cont : ContinuousAt (fun u ↦ v' (γ u)) u₀ :=
        (hv'_an (γ u₀) (hγ_half u₀ hu₀)).continuousAt.comp (hγ_an u₀ hu₀).continuousAt
      obtain ⟨η₁, hη₁, hη₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp
        (Filter.Eventually.and (isOpen_ball.mem_nhds hu₀)
          ((hv'_cont.eventually_ne hv'0).and (hωz_cont.eventually_ne hz₀)))
      let X : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
        fun u ↦ proj (imTailCLM 1 (tangLift φ (γ u) (v' (γ u))))
      let Y : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
        fun u ↦ proj (imTailCLM 1 (I • tangLift φ (γ u) (v' (γ u))))
      have hX_an : AnalyticOnNhd ℝ X (ball u₀ η₁) := fun u hu ↦
        ((proj.comp (imTailCLM 1)).analyticAt _).comp
          ((analyticAt_tangLift_comp hφ (hγ_half u (hη₁_prop u hu).1)
            (hv'_an (γ u) (hγ_half u (hη₁_prop u hu).1))).comp (hγ_an u (hη₁_prop u hu).1))
      have hY_an : AnalyticOnNhd ℝ Y (ball u₀ η₁) := fun u hu ↦
        ((proj.comp (imTailCLM 1)).analyticAt _).comp
          ((((I : ℂ) • ContinuousLinearMap.id ℝ
              (EuclideanSpace ℂ (Fin 3))).analyticAt _).comp
            ((analyticAt_tangLift_comp hφ (hγ_half u (hη₁_prop u hu).1)
              (hv'_an (γ u) (hγ_half u (hη₁_prop u hu).1))).comp
              (hγ_an u (hη₁_prop u hu).1)))
      have hγMX : ∀ u ∈ ball u₀ η₁,
          fderiv ℝ γ_M u (X u) = tangLift φ (γ u) (v' (γ u)) := fun u hu ↦
        fderiv_graphLift_comp_apply hφ (hγ_an u (hη₁_prop u hu).1).differentiableAt
          (hγ_half u (hη₁_prop u hu).1)
          (hlift_of_ker u (hη₁_prop u hu).1 (v' (γ u)) (hv'_ker u (hη₁_prop u hu).1)).1
      have hγMY : ∀ u ∈ ball u₀ η₁,
          fderiv ℝ γ_M u (Y u) = I • tangLift φ (γ u) (v' (γ u)) := fun u hu ↦
        fderiv_graphLift_comp_I_apply hφ (hγ_an u (hη₁_prop u hu).1).differentiableAt
          (hγ_half u (hη₁_prop u hu).1)
          (hlift_of_ker u (hη₁_prop u hu).1 (v' (γ u)) (hv'_ker u (hη₁_prop u hu).1)).2
      have hωX : ∀ u ∈ ball u₀ η₁, ω u (X u) = 0 := fun u hu ↦ by
        dsimp only [ω]
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, hγMX u hu]
        have hcd := cdiff_graphDefFn_tangLift hφ (w := γ_M u)
          (by rw [imTailCLM_graphLift]; exact hγ_half u (hη₁_prop u hu).1) (v' (γ u))
        rw [imTailCLM_graphLift] at hcd
        have := congrArg Complex.im hcd
        simp only [cdiff_apply, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero, Complex.zero_im] at this
        exact this
      have hωY : ∀ u ∈ ball u₀ η₁, ω u (Y u) = 0 := fun u hu ↦ by
        dsimp only [ω]
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, hγMY u hu, smul_smul, Complex.I_mul_I, neg_one_smul,
          map_neg]
        have hcd := cdiff_graphDefFn_tangLift hφ (w := γ_M u)
          (by rw [imTailCLM_graphLift]; exact hγ_half u (hη₁_prop u hu).1) (v' (γ u))
        rw [imTailCLM_graphLift] at hcd
        have hre : fderiv ℝ (graphDefFn φ) (γ_M u) (tangLift φ (γ u) (v' (γ u))) = 0 := by
          simpa [cdiff_apply] using congrArg Complex.re hcd
        rw [hre, neg_zero]
      have hX0 : fderiv ℝ γ_M u₀ (X u₀) ≠ 0 := by
        rw [hγMX u₀ (mem_ball_self hη₁)]
        intro h0
        have ht := congrArg euclideanTail h0
        simp only [tangLift_apply, euclideanTail_sub, euclideanTail_tailEmb, euclideanTail_smul,
          euclideanTail_single_zero, smul_zero, sub_zero, euclideanTail_zero] at ht
        exact hv'0 ht
      have hinv : ∀ u ∈ ball u₀ η₁,
          ∃ α β : ℝ, lieBracket X Y u = α • X u + β • Y u := by
        intro u hu
        have huη : u ∈ ball 0 η := (hη₁_prop u hu).1
        have hωu_ne : ω u ≠ 0 := fun h0 ↦ (hη₁_prop u hu).2.2 (by rw [h0]; rfl)
        have hωbr : ω u (lieBracket X Y u) = 0 := by
          have hr_cd : ContDiffAt ℝ 2 (graphDefFn φ) (γ_M u) := by
            have hqρ : imTailCLM 1 (γ_M u) ∈ ball 0 ρ := by
              rw [imTailCLM_graphLift]; exact ball_subset_ball (by linarith) (hγ_half u huη)
            exact (((Complex.reCLM.comp
              ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).restrictScalars ℝ)).analyticAt
                _).add
              ((hφ _ hqρ).comp ((imTailCLM 1).analyticAt _))).contDiffAt (n := 2)
          have hcart := cartan_cdiff_submanifold_bracket ((hγM_an u huη).contDiffAt (n := 2))
            hr_cd (hX_an u hu).differentiableAt (hY_an u hu).differentiableAt
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) hωX)
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) hωY)
          have hcdX : cdiff (graphDefFn φ) (γ_M u) (fderiv ℝ γ_M u (X u)) = 0 := by
            rw [hγMX u hu]
            have h := cdiff_graphDefFn_tangLift hφ (w := γ_M u)
              (by rw [imTailCLM_graphLift]; exact hγ_half u huη) (v' (γ u))
            rwa [imTailCLM_graphLift] at h
          have hcdY : cdiff (graphDefFn φ) (γ_M u) (fderiv ℝ γ_M u (Y u)) = 0 := by
            rw [hγMY u hu, map_smul, ← hγMX u hu, hcdX, smul_zero]
          have hL0 : TauCeti.leviForm (graphDefFn φ) (γ_M u)
              (fderiv ℝ γ_M u (X u)) (fderiv ℝ γ_M u (Y u)) = 0 := by
            rw [leviForm_graphDefFn_eq_redLevi_two hφ
              (by rw [imTailCLM_graphLift]; exact hγ_half u huη) hcdX hcdY, imTailCLM_graphLift]
            exact hred0 u huη _ _
          dsimp only [ω]
          simp only [ContinuousLinearMap.comp_apply, smul_apply,
            ContinuousLinearMap.id_apply]
          rw [hcart, hL0, Complex.zero_im, mul_zero]
        exact span_ker_fin3_of_linIndep hωu_ne (hωX u hu) (hωY u hu) hωbr
          (hpair_li u huη (v' (γ u)) (hη₁_prop u hu).2.1 (hv'_ker u huη))
      obtain ⟨ε, σ, hε, hσ_an, _, hσ_img, ⟨ζ, hζ, hσ_ne⟩⟩ :=
        exists_holoCurve_of_involutive_2d hη₁
          (fun u hu ↦ ((hγM_an u (hη₁_prop u hu).1).contDiffAt (n := 2)).contDiffWithinAt)
          (fun u hu ↦ ((hX_an u hu).contDiffAt (n := 1)).contDiffWithinAt)
          (fun u hu ↦ ((hY_an u hu).contDiffAt (n := 1)).contDiffWithinAt)
          (fun u hu ↦ by rw [hγMX u hu, hγMY u hu]) hX0 hinv
      exact hσ_ne (hno ε σ hε hσ_an (fun t ht ↦ by
        obtain ⟨u, hu, htu⟩ := hσ_img t ht
        rw [htu]
        exact ⟨(hr_prop (γ u) (hγ_mem u (hη₁_prop u hu).1).2).2.2.1,
          graphDefFn_graphLift φ (γ u)⟩) ζ hζ)
    · -- `d ∈ {4, 5}`: extract tangential `3`-manifold via Frobenius leaf extraction.
      have hd4 : 4 ≤ d := by omega
      have hex_j : ∃ j₀ : Fin d, ω u₀ (Pi.single j₀ 1) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hω0_ne
        ext w
        have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw_sum]
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hall j, smul_zero]
      obtain ⟨j₀, hj₀⟩ := hex_j
      obtain ⟨η₃, Γ, hη₃, hΓ_an, hΓ0, hΓ_ball, hΓ_inj, hΓ_T⟩ :=
        exists_tangential_cr3_of_rank0_oneform hd4 hρ hη hφ hγ_an hγ_half
          (fun u hu ↦ (fderiv_left_inv_of_comp hγ_an hproj_inv hu).2.1) hred0 hu₀ hj₀
      exact hcontra_cr3 η₃ Γ hη₃ hΓ_an hΓ_ball hΓ_inj hΓ_T
        (by rw [hΓ0]; exact (hr_prop (γ u₀) (hγ_mem u₀ hu₀).2).2.2.1)

end Dim1Rank0Progress

end Complex

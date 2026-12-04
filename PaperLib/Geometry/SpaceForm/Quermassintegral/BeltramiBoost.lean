module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.DualBalls

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Space-Form Quermassintegrals: Beltrami-Boost Invariance

Proofs under standard Lean axioms that Beltrami Lorentz boosts
$L_{\tilde{z}} \in \mathrm{SO}^+(1, n + 1)$:
1. Preserve smoothness, connectedness, principal curvatures, and all hyperbolic quermassintegrals
   $W_m$ ($0 \le m \le n$) on smooth bounded domains in $\mathbb{H}^{n+1}$;
2. Act Lorentz-equivariantly on the upper boundary graph of the hyperbolic-to-de Sitter polar dual
   $\mathrm{hypDeSitterDual}(K)$ when both $e_0$ and $z$ lie in $\mathrm{int}(K)$.

## Main declarations

* `SpaceForm.hypPrincipalCurvatures_eq_of_isHypBoundaryChart`: chart-independence of
  `hypPrincipalCurvatures`.
* `SpaceForm.isHypStrictConvex_beltramiBoostHyp_image`,
  `SpaceForm.hypCurvIntegral_beltramiBoostHyp_image`,
  `SpaceForm.hypQuermass_beltramiBoostHyp_image`: hyperbolic strict convexity, curvature-integral,
  and quermassintegral invariance under `beltramiBoostHyp`.
* `SpaceForm.deSitterUpperGraph_hypDeSitterDual_beltramiBoostHyp`: Lorentz-equivariance of the
  upper boundary of `hypDeSitterDual` when both `origin` and `z` lie in `interior K`.
-/

public section
open PaperLib.Geometry.Hyperboloid
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Chart-Independence of Hyperbolic Principal Curvatures & Hyperbolic Boost Invariance -/

section HyperbolicBoostInvariance

private lemma lorentzForm_lin_comb_self' {n : ℕ} {a b : ℝ} {x y : DeSitterAmbient n}
    (hxx : TauCeti.lorentzForm x x = -1) (hyy : TauCeti.lorentzForm y y = 1)
    (hxy : TauCeti.lorentzForm x y = 0) :
    TauCeti.lorentzForm (a • x + b • y) (a • x + b • y) = b ^ 2 - a ^ 2 := by
  have h1 : TauCeti.lorentzForm (a • x + b • y) x = -a := by
    rw [TauCeti.lorentzForm_comm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hxx, hxy]; ring
  have h2 : TauCeti.lorentzForm (a • x + b • y) y = b := by
    rw [TauCeti.lorentzForm_comm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      TauCeti.lorentzForm_comm y x, hxy, hyy]; ring
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]; ring

private lemma mem_hyperboloid_cosh_sinh {n : ℕ} {x ν : DeSitterAmbient n}
    (hx : x ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (hν : TauCeti.lorentzForm ν ν = 1) (hxν : TauCeti.lorentzForm x ν = 0) (s : ℝ) :
    Real.cosh s • x + Real.sinh s • ν ∈ TauCeti.hyperboloid (EuclideanAmbient n) := by
  have hx' := TauCeti.mem_hyperboloid.mp hx
  have hxlor : TauCeti.lorentzForm x x = -1 := by
    have hm := hx'.2
    rw [TauCeti.minkowskiNormSq_def] at hm
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
  have hv_lor : TauCeti.lorentzForm (Real.cosh s • x + Real.sinh s • ν)
      (Real.cosh s • x + Real.sinh s • ν) = -1 := by
    rw [lorentzForm_lin_comb_self' hxlor hν hxν]; linarith [Real.cosh_sq_sub_sinh_sq s]
  have hv_pos : 0 < (Real.cosh s • x + Real.sinh s • ν).1 := by
    have hxt : 0 < x.1 := hx'.1
    have horth : x.1 * ν.1 = ⟪x.2, ν.2⟫ := by
      rw [TauCeti.lorentzForm_apply] at hxν; linarith
    have hcs : |x.1 * ν.1| ≤ ‖x.2‖ * ‖ν.2‖ := by
      rw [horth]; exact abs_real_inner_le_norm _ _
    have hν_lt : |ν.1| < x.1 := by
      by_contra hge; push Not at hge
      have hν_sq : ν.1 ^ 2 + 1 = ‖ν.2‖ ^ 2 := by
        rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hν; linarith
      have hx_sq : x.1 ^ 2 - 1 = ‖x.2‖ ^ 2 := by
        have hm := hx'.2; rw [TauCeti.minkowskiNormSq_def] at hm; linarith
      have hsq_le : x.1 ^ 2 * ν.1 ^ 2 ≤ ‖x.2‖ ^ 2 * ‖ν.2‖ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rwa [sq_abs, mul_pow, mul_pow] at this
      rw [← hx_sq, ← hν_sq] at hsq_le
      have hge2 : x.1 ^ 2 ≤ ν.1 ^ 2 := by
        have := pow_le_pow_left₀ hxt.le hge 2; rwa [sq_abs] at this
      nlinarith
    have hsh_lt : |Real.sinh s| < Real.cosh s := by
      nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.cosh_pos s, sq_abs (Real.sinh s)]
    have hprod : |Real.sinh s * ν.1| < Real.cosh s * x.1 := by
      rw [abs_mul]; exact mul_lt_mul'' hsh_lt hν_lt (abs_nonneg _) (abs_nonneg _)
    have hlt : -(Real.cosh s * x.1) < Real.sinh s * ν.1 :=
      neg_lt_of_abs_lt (by simpa [abs_mul] using hprod)
    change 0 < Real.cosh s * x.1 + Real.sinh s * ν.1
    linarith
  exact TauCeti.mem_hyperboloid.mpr ⟨hv_pos, by
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hv_lor
    rw [TauCeti.minkowskiNormSq_def]; linarith⟩

private lemma fderiv_comp_snd_of_fderiv_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g 0) (hψ : ContDiffAt ℝ 2 ψ 0)
    (hψ0 : ψ 0 = 0) (hg0 : fderiv ℝ g 0 = 0) (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (g ∘ ψ)) 0 v w =
      fderiv ℝ (fderiv ℝ g) 0 (fderiv ℝ ψ 0 v) (fderiv ℝ ψ 0 w) := by
  have hψ_cont : ContinuousAt ψ 0 := hψ.continuousAt
  have h1 : fderiv ℝ (g ∘ ψ) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      fun y ↦ (fderiv ℝ g (ψ y)).comp (fderiv ℝ ψ y) := by
    have hg_ev : ∀ᶠ z in 𝓝 (ψ 0), DifferentiableAt ℝ g z := by
      rw [hψ0]; exact (hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
    have hψ_ev : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ ψ y :=
      (hψ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    filter_upwards [hψ_cont.eventually hg_ev, hψ_ev] with y hgy hψy
    exact (hgy.hasFDerivAt.comp y hψy.hasFDerivAt).fderiv
  have hg' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) (ψ 0) := by
    rw [hψ0]
    exact ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt
  have hψ' : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) 0) 0 :=
    ((hψ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 := (hψ.differentiableAt (by simp)).hasFDerivAt
  have hg'_comp : HasFDerivAt (fun y ↦ fderiv ℝ g (ψ y))
      ((fderiv ℝ (fderiv ℝ g) 0).comp (fderiv ℝ ψ 0)) 0 := hg'.comp 0 hψd
  have hcomp := hg'_comp.clm_comp hψ'
  have hEq : fderiv ℝ (fderiv ℝ (g ∘ ψ)) 0 =
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ
          (fderiv ℝ g (ψ 0))).comp (fderiv ℝ (fderiv ℝ ψ) 0) +
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).flip
          (fderiv ℝ ψ 0)).comp ((fderiv ℝ (fderiv ℝ g) 0).comp (fderiv ℝ ψ 0)) := by
    rw [h1.fderiv_eq, hcomp.fderiv]
  have hv := congrArg
    (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v w) hEq
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, hψ0, hg0, zero_apply, zero_add] at hv
  exact hv

private lemma fderiv_snd_clm_comp {n : ℕ} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {φ : EuclideanSpace ℝ (Fin n) → M} (hφ : ContDiffAt ℝ 2 φ 0) (ℓ : M →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (ℓ ∘ φ)) 0 v w = ℓ (fderiv ℝ (fderiv ℝ φ) 0 v w) := by
  have h1 : fderiv ℝ (ℓ ∘ φ) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      fun y ↦ ℓ.comp (fderiv ℝ φ y) := by
    filter_upwards [(hφ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)] with
      y hy
    exact (ℓ.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hφ' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) 0) 0 :=
    ((hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt
  have hcomp :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) M ℝ ℓ).hasFDerivAt.comp 0 hφ'
  have hEq : fderiv ℝ (fderiv ℝ (ℓ ∘ φ)) 0 =
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) M ℝ ℓ).comp
        (fderiv ℝ (fderiv ℝ φ) 0) := by
    rw [h1.fderiv_eq]; exact hcomp.fderiv
  exact congrArg
    (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v w) hEq

private lemma hypBoundaryChart_transition {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {φ₁ ν₁ φ₂ ν₂ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hc₁ : IsHypBoundaryChart K p φ₁ ν₁) (hc₂ : IsHypBoundaryChart K p φ₂ ν₂) :
    ν₁ 0 = ν₂ 0 ∧
      ∃ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiffAt ℝ ⊤ ψ 0 ∧ ψ 0 = 0 ∧ (φ₁ =ᶠ[𝓝 0] φ₂ ∘ ψ) ∧
        (∀ v w, ⟪fderiv ℝ ψ 0 v, fderiv ℝ ψ 0 w⟫ = ⟪v, w⟫) := by
  rcases hc₁ with ⟨r₁, hr₁, δ₁, hδ₁, U₁, _, _, hφ₁0, hφ₁d, hν₁d, hprop₁, hIso₁, _, hmem₁⟩
  rcases hc₂ with ⟨r₂, hr₂, δ₂, hδ₂, U₂, _, _, hφ₂0, hφ₂d, hν₂d, hprop₂, hIso₂, _, hmem₂⟩
  let Φ : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) → DeSitterAmbient n :=
    fun q ↦ q.2 • (Real.cosh q.1.2 • φ₂ q.1.1 + Real.sinh q.1.2 • ν₂ q.1.1)
  let a₀ : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ := ((0, 0), 1)
  have hφ₂_cd : ContDiffAt ℝ ⊤ φ₂ 0 := hφ₂d.contDiffAt (Metric.ball_mem_nhds 0 hr₂)
  have hν₂_cd : ContDiffAt ℝ ⊤ ν₂ 0 := hν₂d.contDiffAt (Metric.ball_mem_nhds 0 hr₂)
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ a₀ := by
    have hc1 : ContDiffAt ℝ ⊤ (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ q.2) a₀ :=
      contDiffAt_snd
    have hc2 : ContDiffAt ℝ ⊤
        (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ Real.cosh q.1.2) a₀ :=
      Real.contDiff_cosh.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)
    have hc3 : ContDiffAt ℝ ⊤
        (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ φ₂ q.1.1) a₀ :=
      hφ₂_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst)
    have hc4 : ContDiffAt ℝ ⊤
        (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ Real.sinh q.1.2) a₀ :=
      Real.contDiff_sinh.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)
    have hc5 : ContDiffAt ℝ ⊤
        (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ ν₂ q.1.1) a₀ :=
      hν₂_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst)
    exact hc1.smul ((hc2.smul hc3).add (hc4.smul hc5))
  let π11 : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π12 : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π2 : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ
  let DΦ_lin : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] DeSitterAmbient n :=
    (fderiv ℝ φ₂ 0).comp π11 + π12.smulRight (ν₂ 0) + π2.smulRight (φ₂ 0)
  have hΦ_deriv : HasFDerivAt Φ DΦ_lin a₀ := by
    have hq2 : HasFDerivAt (fun q ↦ q.2) π2 a₀ := π2.hasFDerivAt
    have hq11 : HasFDerivAt (fun q ↦ q.1.1) π11 a₀ := π11.hasFDerivAt
    have hq12 : HasFDerivAt (fun q ↦ q.1.2) π12 a₀ := π12.hasFDerivAt
    have hcosh : HasFDerivAt (fun q ↦ Real.cosh q.1.2) (0 : _ →L[ℝ] ℝ) a₀ := by
      have h := (Real.hasDerivAt_cosh (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.sinh_zero, zero_smul] at h; exact h
    have hsinh : HasFDerivAt (fun q ↦ Real.sinh q.1.2) π12 a₀ := by
      have h := (Real.hasDerivAt_sinh (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.cosh_zero, one_smul] at h; exact h
    have hφ₂_d : HasFDerivAt (fun q ↦ φ₂ q.1.1) ((fderiv ℝ φ₂ 0).comp π11) a₀ :=
      (hφ₂_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀ hq11
    have hν₂_d : HasFDerivAt (fun q ↦ ν₂ q.1.1) ((fderiv ℝ ν₂ 0).comp π11) a₀ :=
      (hν₂_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀ hq11
    have htot := hq2.smul ((hcosh.smul hφ₂_d).add (hsinh.smul hν₂_d))
    refine htot.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
    simp [DΦ_lin, π11, π12, π2, a₀, Real.cosh_zero, Real.sinh_zero]
  have hpr₂0 := hprop₂ 0 (mem_ball_self hr₂)
  have hφ₂0_lor : TauCeti.lorentzForm (φ₂ 0) (φ₂ 0) = -1 := by
    have hm := (TauCeti.mem_hyperboloid.mp hpr₂0.1).2
    rw [TauCeti.minkowskiNormSq_def] at hm
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
  have hφ₂0_orth : ∀ v, TauCeti.lorentzForm (φ₂ 0) (fderiv ℝ φ₂ 0 v) = 0 := fun v ↦
    (snd_fderiv_lorentzForm_self hr₂ hφ₂d (c := -1) (fun y hy ↦ by
      have hm := (TauCeti.mem_hyperboloid.mp (hprop₂ y hy).1).2
      rw [TauCeti.minkowskiNormSq_def] at hm
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith) v v).1
  have hDΦ_inj : Injective DΦ_lin := by
    intro q₁ q₂ hq
    have hsub : DΦ_lin (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    set dq := q₁ - q₂
    have hdq_eq : fderiv ℝ φ₂ 0 dq.1.1 + dq.1.2 • ν₂ 0 + dq.2 • φ₂ 0 = 0 := hsub
    have h1 : dq.2 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (φ₂ 0)) hdq_eq
      simp only [map_add, map_smul, map_zero, hφ₂0_orth, hpr₂0.2.2.1, hφ₂0_lor, smul_eq_mul,
        mul_zero, add_zero, zero_add] at h
      linarith
    have h2 : dq.1.2 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (ν₂ 0)) hdq_eq
      simp only [map_add, map_smul, map_zero, TauCeti.lorentzForm_comm (ν₂ 0) (fderiv ℝ φ₂ 0 _),
        hpr₂0.2.2.2, hpr₂0.2.1, TauCeti.lorentzForm_comm (ν₂ 0) (φ₂ 0), hpr₂0.2.2.1, smul_eq_mul,
        mul_zero, zero_add, add_zero, mul_one] at h
      exact h
    have h3 : dq.1.1 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (fderiv ℝ φ₂ 0 dq.1.1)) hdq_eq
      simp only [map_add, map_smul, map_zero, hIso₂,
        TauCeti.lorentzForm_comm (fderiv ℝ φ₂ 0 _) (ν₂ 0),
        TauCeti.lorentzForm_comm (fderiv ℝ φ₂ 0 _) (φ₂ 0), hφ₂0_orth, smul_eq_mul, mul_zero,
        add_zero] at h
      have hperp := hpr₂0.2.2.2 dq.1.1
      rw [TauCeti.lorentzForm_comm] at hperp
      rw [hperp, mul_zero, add_zero] at h
      exact inner_self_eq_zero.mp h
    have hdq0 : dq = 0 := Prod.ext (Prod.ext h3 h2) h1
    exact sub_eq_zero.mp hdq0
  have hdim_eq : Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) =
      Module.finrank ℝ (DeSitterAmbient n) := by
    change _ = Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1)))
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega
  let DΦ_equiv : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) ≃L[ℝ] DeSitterAmbient n :=
    (LinearEquiv.ofBijective DΦ_lin.toLinearMap
      ⟨hDΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
        hDΦ_inj⟩).toContinuousLinearEquiv
  have hΦ_deriv' : HasFDerivAt Φ (DΦ_equiv : _ →L[ℝ] _) a₀ := hΦ_deriv
  let Ψ : DeSitterAmbient n → (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ :=
    hΦ_cd.localInverse hΦ_deriv' (by simp)
  have hΨ_cd : ContDiffAt ℝ ⊤ Ψ (Φ a₀) := hΦ_cd.to_localInverse hΦ_deriv' (by simp)
  have hΦa0 : Φ a₀ = (p.toHyperboloid : DeSitterAmbient n) := by
    simp [Φ, a₀, Real.cosh_zero, Real.sinh_zero, hφ₂0]
  have hΨ_right : ∀ᶠ m in 𝓝 (Φ a₀), Φ (Ψ m) = m :=
    (hΦ_cd.hasStrictFDerivAt hΦ_deriv' (by simp)).eventually_right_inverse
  have hΨ_left : ∀ᶠ q in 𝓝 a₀, Ψ (Φ q) = q :=
    (hΦ_cd.hasStrictFDerivAt hΦ_deriv' (by simp)).eventually_left_inverse
  have hΨ_p : Ψ (p.toHyperboloid : DeSitterAmbient n) = a₀ := by
    rw [← hΦa0]; exact hΨ_left.self_of_nhds
  have hφ₁_cd : ContDiffAt ℝ ⊤ φ₁ 0 := hφ₁d.contDiffAt (Metric.ball_mem_nhds 0 hr₁)
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ (Ψ (φ₁ y)).1.1
  let σ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (Ψ (φ₁ y)).1.2
  let τ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (Ψ (φ₁ y)).2
  have hΨ_cd_p : ContDiffAt ℝ ⊤ Ψ (φ₁ 0) := by rwa [hφ₁0, ← hΦa0]
  have hcomp_cd : ContDiffAt ℝ ⊤ (fun y ↦ Ψ (φ₁ y)) 0 := hΨ_cd_p.comp 0 hφ₁_cd
  have hψ_cd : ContDiffAt ℝ ⊤ ψ 0 := contDiffAt_fst.comp 0 (contDiffAt_fst.comp 0 hcomp_cd)
  have hσ_cont : ContinuousAt σ 0 :=
    (contDiffAt_snd.comp 0 (contDiffAt_fst.comp 0 hcomp_cd)).continuousAt
  have hτ_cont : ContinuousAt τ 0 := (contDiffAt_snd.comp 0 hcomp_cd).continuousAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ₁0, hΨ_p, a₀]
  have hσ0 : σ 0 = 0 := by simp [σ, hφ₁0, hΨ_p, a₀]
  have hτ0 : τ 0 = 1 := by simp [τ, hφ₁0, hΨ_p, a₀]
  have hright_m : ∀ᶠ m in 𝓝 (φ₁ 0), Φ (Ψ m) = m := by rwa [hφ₁0, ← hΦa0]
  have hright_y : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), Φ (Ψ (φ₁ y)) = φ₁ y :=
    hφ₁_cd.continuousAt.eventually hright_m
  have hball_y : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      y ∈ Metric.ball 0 r₁ ∧ ψ y ∈ Metric.ball 0 r₂ ∧ σ y ∈ Ioo (-δ₂) δ₂ ∧ 0 < τ y := by
    have h1 : ∀ᶠ y in 𝓝 0, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁ :=
      Metric.ball_mem_nhds 0 hr₁
    have h2 : ∀ᶠ y in 𝓝 0, ψ y ∈ Metric.ball 0 r₂ :=
      hψ_cd.continuousAt.eventually (by rw [hψ0]; exact Metric.ball_mem_nhds 0 hr₂)
    have h3 : ∀ᶠ y in 𝓝 0, σ y ∈ Ioo (-δ₂) δ₂ :=
      hσ_cont.eventually (by rw [hσ0]; exact Ioo_mem_nhds (neg_lt_zero.mpr hδ₂) hδ₂)
    have h4 : ∀ᶠ y in 𝓝 0, 0 < τ y :=
      hτ_cont.eventually (by rw [hτ0]; exact lt_mem_nhds zero_lt_one)
    exact h1.and (h2.and (h3.and h4))
  have hopen_m : ∀ᶠ m in 𝓝 (φ₁ 0), ContinuousAt Ψ m ∧ (∀ᶠ m' in 𝓝 m, Φ (Ψ m') = m') := by
    have h1 : ∀ᶠ m in 𝓝 (φ₁ 0), ContinuousAt Ψ m :=
      (hΨ_cd_p.eventually (by simp)).mono fun m hm ↦ hm.continuousAt
    exact h1.and hright_m.eventually_nhds
  have hopen_y : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ContinuousAt Ψ (φ₁ y) ∧ (∀ᶠ m' in 𝓝 (φ₁ y), Φ (Ψ m') = m') :=
    hφ₁_cd.continuousAt.eventually hopen_m
  have hτ_eq_one_of_hyperboloid : ∀ {m : DeSitterAmbient n},
      m ∈ TauCeti.hyperboloid (EuclideanAmbient n) →
      Φ (Ψ m) = m → (Ψ m).1.1 ∈ Metric.ball 0 r₂ → 0 < (Ψ m).2 → (Ψ m).2 = 1 := by
    intro m hm hΦm hy2 hpos
    have hprm := hprop₂ (Ψ m).1.1 hy2
    have hlorm : TauCeti.lorentzForm m m = -1 := by
      have h2 := (TauCeti.mem_hyperboloid.mp hm).2
      rw [TauCeti.minkowskiNormSq_def] at h2
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
    have hlor2 : TauCeti.lorentzForm (φ₂ (Ψ m).1.1) (φ₂ (Ψ m).1.1) = -1 := by
      have h2 := (TauCeti.mem_hyperboloid.mp hprm.1).2
      rw [TauCeti.minkowskiNormSq_def] at h2
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
    have hlor_c : TauCeti.lorentzForm
        (Real.cosh (Ψ m).1.2 • φ₂ (Ψ m).1.1 + Real.sinh (Ψ m).1.2 • ν₂ (Ψ m).1.1)
        (Real.cosh (Ψ m).1.2 • φ₂ (Ψ m).1.1 + Real.sinh (Ψ m).1.2 • ν₂ (Ψ m).1.1) = -1 := by
      rw [lorentzForm_lin_comb_self' hlor2 hprm.2.1 hprm.2.2.1]
      linarith [Real.cosh_sq_sub_sinh_sq (Ψ m).1.2]
    have hsq : (Ψ m).2 ^ 2 = 1 := by
      have h := congrArg (fun v ↦ TauCeti.lorentzForm v v) hΦm
      dsimp only [Φ] at h
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hlor_c, hlorm] at h
      nlinarith
    nlinarith [hpos]
  have hτ1 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), τ y = 1 := by
    filter_upwards [hright_y, hball_y] with y hry ⟨hy1, hψ2, _, hτpos⟩
    exact hτ_eq_one_of_hyperboloid (hprop₁ y hy1).1 hry hψ2 hτpos
  have hσ_zero : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), σ y = 0 := by
    filter_upwards [hright_y, hball_y, hτ1, hopen_y] with y hry ⟨hy1, hψ2, hσ2, _⟩ hτeq
      ⟨hΨc, hrm'⟩
    have hφ₁_eq : φ₁ y = Real.cosh (σ y) • φ₂ (ψ y) + Real.sinh (σ y) • ν₂ (ψ y) := by
      have h := hry.symm; dsimp only [Φ] at h
      rw [show (Ψ (φ₁ y)).2 = τ y from rfl, hτeq, one_smul] at h; exact h
    set xy : HypAmbient n := hypOfMem (φ₁ y) (hprop₁ y hy1).1
    have hxy_coe : (xy.toHyperboloid : DeSitterAmbient n) = φ₁ y := coe_toHyperboloid_hypOfMem _
    have hxy_in : xy ∈ K := by
      have := (hmem₁ y hy1 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩ xy (by
        rw [hxy_coe, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero])).2
      exact this.mpr le_rfl
    have hσ_le : σ y ≤ 0 := by
      have := (hmem₂ (ψ y) hψ2 (σ y) hσ2 xy (hxy_coe.trans hφ₁_eq)).2
      exact this.mp hxy_in
    refine le_antisymm hσ_le ?_
    by_contra hlt; push Not at hlt
    let γ : ℝ → DeSitterAmbient n := fun s ↦ Real.cosh s • φ₁ y + Real.sinh s • ν₁ y
    have hγ_cont : ContinuousAt γ 0 := by fun_prop
    have hγ0 : γ 0 = φ₁ y := by simp [γ, Real.cosh_zero, Real.sinh_zero]
    have hΨγ_cont : ContinuousAt (fun s ↦ Ψ (γ s)) 0 :=
      (show ContinuousAt Ψ (γ 0) by rw [hγ0]; exact hΨc).comp hγ_cont
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 δ₁ := Ioo_mem_nhdsGT hδ₁
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), Φ (Ψ (γ s)) = γ s := by
      have hrm0 : ∀ᶠ m' in 𝓝 (γ 0), Φ (Ψ m') = m' := by rwa [hγ0]
      exact (hγ_cont.eventually hrm0).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (Ψ (γ s)).1.1 ∈ Metric.ball 0 r₂ ∧ (Ψ (γ s)).1.2 ∈ Ioo (-δ₂) 0 ∧ 0 < (Ψ (γ s)).2 := by
      have ha : ∀ᶠ s in 𝓝 (0 : ℝ), (Ψ (γ s)).1.1 ∈ Metric.ball 0 r₂ := by
        have hopen_b : ∀ᶠ u in 𝓝 ((Ψ (γ 0)).1.1), u ∈ Metric.ball 0 r₂ := by
          rw [hγ0]; exact Metric.isOpen_ball.mem_nhds hψ2
        exact (continuousAt_fst.comp (continuousAt_fst.comp hΨγ_cont)).eventually hopen_b
      have hb : ∀ᶠ s in 𝓝 (0 : ℝ), (Ψ (γ s)).1.2 ∈ Ioo (-δ₂) 0 := by
        have hopen_i : ∀ᶠ u in 𝓝 ((Ψ (γ 0)).1.2), u ∈ Ioo (-δ₂) 0 := by
          rw [hγ0]; exact isOpen_Ioo.mem_nhds ⟨hσ2.1, hlt⟩
        exact (continuousAt_snd.comp (continuousAt_fst.comp hΨγ_cont)).eventually hopen_i
      have hc : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < (Ψ (γ s)).2 := by
        have hopen_t : ∀ᶠ u in 𝓝 ((Ψ (γ 0)).2), 0 < u := by
          rw [hγ0, show (Ψ (φ₁ y)).2 = τ y from rfl, hτeq]; exact lt_mem_nhds zero_lt_one
        exact (continuousAt_snd.comp hΨγ_cont).eventually hopen_t
      exact nhdsWithin_le_nhds (ha.and (hb.and hc))
    obtain ⟨s, hsIoo, hΦs, hy2s, hs2s, hτs_pos⟩ := (h1.and (h2.and h3)).exists
    have hpr1 := hprop₁ y hy1
    have hγs_mem : γ s ∈ TauCeti.hyperboloid (EuclideanAmbient n) :=
      mem_hyperboloid_cosh_sinh hpr1.1 hpr1.2.1 hpr1.2.2.1 s
    set xs : HypAmbient n := hypOfMem (γ s) hγs_mem
    have hxs_coe : (xs.toHyperboloid : DeSitterAmbient n) = γ s := coe_toHyperboloid_hypOfMem _
    have hxs_not_in : xs ∉ K := by
      have := (hmem₁ y hy1 s ⟨by linarith [hsIoo.1], hsIoo.2⟩ xs hxs_coe).2
      rw [this]; linarith [hsIoo.1]
    have hτs_eq : (Ψ (γ s)).2 = 1 :=
      hτ_eq_one_of_hyperboloid hγs_mem hΦs hy2s hτs_pos
    have hxs_eq : (xs.toHyperboloid : DeSitterAmbient n) =
        Real.cosh (Ψ (γ s)).1.2 • φ₂ (Ψ (γ s)).1.1 +
          Real.sinh (Ψ (γ s)).1.2 • ν₂ (Ψ (γ s)).1.1 := by
      have hΦs' : (Ψ (γ s)).2 •
          (Real.cosh (Ψ (γ s)).1.2 • φ₂ (Ψ (γ s)).1.1 +
            Real.sinh (Ψ (γ s)).1.2 • ν₂ (Ψ (γ s)).1.1) = γ s := hΦs
      rw [hτs_eq, one_smul] at hΦs'
      exact hxs_coe.trans hΦs'.symm
    have hxs_in : xs ∈ K := by
      have := (hmem₂ (Ψ (γ s)).1.1 hy2s (Ψ (γ s)).1.2 ⟨hs2s.1, hs2s.2.trans hδ₂⟩ xs hxs_eq).2
      exact this.mpr hs2s.2.le
    exact hxs_not_in hxs_in
  have hφ_comp : φ₁ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] φ₂ ∘ ψ := by
    filter_upwards [hright_y, hτ1, hσ_zero] with y hry hτeq hσeq
    have h := hry.symm; dsimp only [Φ] at h
    change φ₁ y = τ y • (Real.cosh (σ y) • φ₂ (ψ y) + Real.sinh (σ y) • ν₂ (ψ y)) at h
    simpa [hτeq, hσeq, Real.cosh_zero, Real.sinh_zero] using h
  have hfderiv_comp : fderiv ℝ φ₁ 0 = (fderiv ℝ φ₂ 0).comp (fderiv ℝ ψ 0) := by
    rw [hφ_comp.fderiv_eq]
    have h1 : HasFDerivAt φ₂ (fderiv ℝ φ₂ 0) (ψ 0) := by
      rw [hψ0]; exact (hφ₂_cd.differentiableAt (by simp)).hasFDerivAt
    have h2 := (hψ_cd.differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp 0 h2).fderiv
  have hψ_iso : ∀ v w, ⟪fderiv ℝ ψ 0 v, fderiv ℝ ψ 0 w⟫ = ⟪v, w⟫ := fun v w ↦ by
    have hv : fderiv ℝ φ₂ 0 (fderiv ℝ ψ 0 v) = fderiv ℝ φ₁ 0 v := by rw [hfderiv_comp]; rfl
    have hw : fderiv ℝ φ₂ 0 (fderiv ℝ ψ 0 w) = fderiv ℝ φ₁ 0 w := by rw [hfderiv_comp]; rfl
    rw [← hIso₂ (fderiv ℝ ψ 0 v) (fderiv ℝ ψ 0 w), hv, hw, hIso₁ v w]
  have hν_eq : ν₁ 0 = ν₂ 0 := by
    have hpr₁0 := hprop₁ 0 (mem_ball_self hr₁)
    have hφ_eq0 : φ₁ 0 = φ₂ 0 := hφ₁0.trans hφ₂0.symm
    let c : ℝ := TauCeti.lorentzForm (ν₁ 0) (ν₂ 0)
    let d : DeSitterAmbient n := ν₁ 0 - c • ν₂ 0
    have hda : TauCeti.lorentzForm d (φ₂ 0) = 0 := by
      dsimp only [d]
      rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        TauCeti.lorentzForm_comm (ν₁ 0) (φ₂ 0), ← hφ_eq0, hpr₁0.2.2.1, hφ_eq0,
        TauCeti.lorentzForm_comm (ν₂ 0) (φ₂ 0), hpr₂0.2.2.1, mul_zero, sub_self]
    have hdb : TauCeti.lorentzForm d (ν₂ 0) = 0 := by
      dsimp only [d, c]
      rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hpr₂0.2.1, mul_one, sub_self]
    have hψ_inj : Injective (fderiv ℝ ψ 0) := inj_of_isometry_fderiv hψ_iso
    have hψ_surj : Surjective (fderiv ℝ ψ 0) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hψ_inj
    have hdF : ∀ v, TauCeti.lorentzForm d (fderiv ℝ φ₂ 0 v) = 0 := fun v ↦ by
      obtain ⟨u, rfl⟩ := hψ_surj v
      have hfu : fderiv ℝ φ₂ 0 (fderiv ℝ ψ 0 u) = fderiv ℝ φ₁ 0 u := by
        rw [hfderiv_comp]; rfl
      dsimp only [d]
      rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hfu,
        TauCeti.lorentzForm_comm (ν₁ 0), hpr₁0.2.2.2 u,
        ← hfu, TauCeti.lorentzForm_comm (ν₂ 0), hpr₂0.2.2.2 (fderiv ℝ ψ 0 u), mul_zero, sub_self]
    have hd0 := eq_zero_of_lorentzForm_orth_frame hφ₂0_lor hpr₂0.2.1 hpr₂0.2.2.1 hφ₂0_orth
      (fun v ↦ by rw [TauCeti.lorentzForm_comm]; exact hpr₂0.2.2.2 v) hIso₂ hda hdb hdF
    have hν_smul : ν₁ 0 = c • ν₂ 0 := sub_eq_zero.mp hd0
    have hc_sq : c ^ 2 = 1 := by
      have h := hpr₁0.2.1
      rw [hν_smul, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hpr₂0.2.1,
        mul_one] at h
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc_sq.trans (one_pow 2).symm) with hc1 | hc1
    · rw [hc1, one_smul] at hν_smul; exact hν_smul
    · exfalso
      let s := min (δ₁ / 2) (δ₂ / 2)
      have hs_pos : 0 < s := lt_min (half_pos hδ₁) (half_pos hδ₂)
      have hmem_h : Real.cosh s • φ₁ 0 + Real.sinh s • ν₁ 0 ∈
          TauCeti.hyperboloid (EuclideanAmbient n) :=
        mem_hyperboloid_cosh_sinh hpr₁0.1 hpr₁0.2.1 hpr₁0.2.2.1 s
      set xs : HypAmbient n := hypOfMem _ hmem_h
      have hxs1 : (xs.toHyperboloid : DeSitterAmbient n) =
          Real.cosh s • φ₁ 0 + Real.sinh s • ν₁ 0 :=
        coe_toHyperboloid_hypOfMem _
      have hxs2 : (xs.toHyperboloid : DeSitterAmbient n) =
          Real.cosh (-s) • φ₂ 0 + Real.sinh (-s) • ν₂ 0 := by
        rw [hxs1, hφ_eq0, hν_smul, hc1, Real.cosh_neg, Real.sinh_neg, neg_one_smul, smul_neg,
          neg_smul]
      have hout : xs ∉ K := by
        have := (hmem₁ 0 (mem_ball_self hr₁) s ⟨by linarith [min_le_left (δ₁ / 2) (δ₂ / 2)],
          (min_le_left (δ₁ / 2) (δ₂ / 2)).trans_lt (by linarith)⟩ xs hxs1).2
        rw [this]; linarith
      have hin : xs ∈ K := by
        have := (hmem₂ 0 (mem_ball_self hr₂) (-s) ⟨by linarith [min_le_right (δ₁ / 2) (δ₂ / 2)],
          by linarith [min_le_right (δ₁ / 2) (δ₂ / 2)]⟩ xs hxs2).2
        exact this.mpr (by linarith)
      exact hout hin
  exact ⟨hν_eq, ψ, hψ_cd, hψ0, hφ_comp, hψ_iso⟩

/-- Chart-independence of hyperbolic principal curvatures: for any `IsHypBoundaryChart K p φ ν`,
the sorted eigenvalues of `lorentzWeingarten φ (ν 0)` equal `hypPrincipalCurvatures K p`. -/
theorem hypPrincipalCurvatures_eq_of_isHypBoundaryChart {n : ℕ} {K : Set (HypAmbient n)}
    {p : HypAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hc : IsHypBoundaryChart K p φ ν)
    (hSymm : (lorentzWeingarten φ (ν 0)).IsSymmetric) :
    hypPrincipalCurvatures K p =
      hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) := by
  let V := EuclideanSpace ℝ (Fin n)
  obtain ⟨φ₀, ν₀, hc₀, hSymm₀, hspec⟩ := hypPrincipalCurvatures_spec K p ⟨φ, ν, hc⟩
  rw [hspec]
  obtain ⟨hν_eq, ψ, hψ_cd, hψ0, hφ_comp, hψ_iso⟩ := hypBoundaryChart_transition hc₀ hc
  rcases hc₀ with ⟨r₀, hr₀, _, _, _, _, _, _, hφ₀d, _, _, _, _, _⟩
  rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, _, hprop, _, _, _⟩
  have hφ₀2 : ContDiffAt ℝ 2 φ₀ 0 := (hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).of_le (by simp)
  have hφ2 : ContDiffAt ℝ 2 φ 0 := (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
  have hψ2 : ContDiffAt ℝ 2 ψ 0 := hψ_cd.of_le (by simp)
  let ℓ : DeSitterAmbient n →L[ℝ] ℝ := TauCeti.lorentzForm (-ν 0)
  have hg2 : ContDiffAt ℝ 2 (ℓ ∘ φ) 0 := ℓ.contDiff.contDiffAt.comp 0 hφ2
  have hg0 : fderiv ℝ (ℓ ∘ φ) 0 = 0 := by
    have hd := (ℓ.hasFDerivAt.comp 0 (hφ2.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hd]; ext v
    simp only [ContinuousLinearMap.comp_apply, zero_apply, ℓ, map_neg, neg_apply,
      TauCeti.lorentzForm_comm (ν 0), (hprop 0 (mem_ball_self hr)).2.2.2 v, neg_zero]
  let A : V →L[ℝ] V := fderiv ℝ ψ 0
  have hA_inj : Injective A := inj_of_isometry_fderiv hψ_iso
  have hA_surj : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hA_inj
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective A.toLinearMap ⟨hA_inj, hA_surj⟩
  have hW_conj : lorentzWeingarten φ₀ (ν₀ 0) = e.symm.conj (lorentzWeingarten φ (ν 0)) := by
    refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    have hinner1 : ⟪lorentzWeingarten φ₀ (ν₀ 0) v, w⟫ =
        fderiv ℝ (fderiv ℝ (ℓ ∘ φ₀)) 0 v w := by
      rw [inner_lorentzWeingarten_apply, hν_eq]
      exact (fderiv_snd_clm_comp hφ₀2 ℓ v w).symm
    have hcomp_ev : (ℓ ∘ φ₀) =ᶠ[𝓝 (0 : V)] (ℓ ∘ φ) ∘ ψ :=
      hφ_comp.mono fun y hy ↦ by simp only [comp_apply, hy]
    have hcomp_d2 : fderiv ℝ (fderiv ℝ (ℓ ∘ φ₀)) 0 v w =
        fderiv ℝ (fderiv ℝ ((ℓ ∘ φ) ∘ ψ)) 0 v w := by
      have h1 : fderiv ℝ (ℓ ∘ φ₀) =ᶠ[𝓝 (0 : V)] fderiv ℝ ((ℓ ∘ φ) ∘ ψ) :=
        hcomp_ev.eventuallyEq_nhds.mono fun y hy ↦ hy.fderiv_eq
      rw [h1.fderiv_eq]
    have hinner2 : ⟪lorentzWeingarten φ₀ (ν₀ 0) v, w⟫ =
        ⟪lorentzWeingarten φ (ν 0) (A v), A w⟫ := by
      rw [hinner1, hcomp_d2, fderiv_comp_snd_of_fderiv_zero hg2 hψ2 hψ0 hg0 v w,
        fderiv_snd_clm_comp hφ2 ℓ (A v) (A w), inner_lorentzWeingarten_apply]
    have hinner3 : ⟪e.symm.conj (lorentzWeingarten φ (ν 0)) v, w⟫ =
        ⟪lorentzWeingarten φ (ν 0) (A v), A w⟫ := by
      have he : ∀ u, e u = A u := fun _ ↦ rfl
      have hiso_e : ∀ x y, ⟪e x, e y⟫ = ⟪x, y⟫ := hψ_iso
      change ⟪e.symm (lorentzWeingarten φ (ν 0) (e v)), w⟫ = _
      rw [← hiso_e (e.symm (lorentzWeingarten φ (ν 0) (e v))) w, e.apply_symm_apply, he, he]
    exact hinner2.trans hinner3.symm
  rw [LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff, hW_conj, LinearEquiv.charpoly_conj]

/-- Pushing forward a hyperbolic boundary chart along a Beltrami boost `beltramiBoostHyp z`. -/
theorem isHypBoundaryChart_beltramiBoostHyp {n : ℕ} (z : HypAmbient n) {K : Set (HypAmbient n)}
    {p : HypAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hc : IsHypBoundaryChart K p φ ν) :
    IsHypBoundaryChart (beltramiBoostHyp z '' K) (beltramiBoostHyp z p)
      (beltramiBoost z ∘ φ) (beltramiBoost z ∘ ν) := by
  let M := DeSitterAmbient n
  let Lz := beltramiBoost z
  rcases hc with ⟨rc, hrc, δ, hδ, U, hUo, hpU, hφ0, hφd, hνd, hprop, hIso, huniq, hmem⟩
  refine ⟨rc, hrc, δ, hδ, beltramiBoostHyp z '' U,
    (beltramiBoostHyp z).toHomeomorph.isOpenMap _ hUo, ⟨p, hpU, rfl⟩,
    ?_, Lz.contDiff.comp_contDiffOn hφd, Lz.contDiff.comp_contDiffOn hνd, ?_, ?_, ?_, ?_⟩
  · change Lz (φ 0) = ((beltramiBoostHyp z p).toHyperboloid : M)
    rw [hφ0, coe_toHyperboloid_beltramiBoostHyp]
  · intro y hy
    have hpy := hprop y hy
    have hf : fderiv ℝ (Lz ∘ φ) y = Lz.comp (fderiv ℝ φ y) :=
      (Lz.hasFDerivAt.comp y ((hφd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt).fderiv
    refine ⟨(beltramiBoost_mem_hyperboloid_iff z (φ y)).mpr hpy.1,
      by rw [comp_apply, lorentzForm_beltramiBoost, hpy.2.1],
      by rw [comp_apply, comp_apply, lorentzForm_beltramiBoost, hpy.2.2.1], fun v ↦ ?_⟩
    rw [hf, ContinuousLinearMap.comp_apply, comp_apply, lorentzForm_beltramiBoost, hpy.2.2.2 v]
  · intro v w
    have hf : fderiv ℝ (Lz ∘ φ) 0 = Lz.comp (fderiv ℝ φ 0) :=
      (Lz.hasFDerivAt.comp 0 ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hrc)).differentiableAt
        (by simp)).hasFDerivAt).fderiv
    rw [hf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      lorentzForm_beltramiBoost, hIso v w]
  · rintro x ⟨x₀, hx₀U, rfl⟩
    obtain ⟨q, ⟨hqm, hqe⟩, hqu⟩ := huniq x₀ hx₀U
    refine ⟨q, ⟨hqm, ?_⟩, fun q' ⟨hq'm, hq'e⟩ ↦ hqu q' ⟨hq'm, ?_⟩⟩
    · rw [coe_toHyperboloid_beltramiBoostHyp, hqe, map_add, map_smul, map_smul]; rfl
    · have := congrArg (beltramiBoost (hypReflect z)) hq'e
      rw [coe_toHyperboloid_beltramiBoostHyp, beltramiBoost_hypReflect_apply, map_add, map_smul,
        map_smul] at this
      dsimp only [comp_apply, Lz] at this
      simp only [beltramiBoost_hypReflect_apply] at this
      exact this
  · intro y hy s hs x hxeq
    set x₀ : HypAmbient n := (beltramiBoostHyp z).symm x
    have hx₀_eq : (x₀.toHyperboloid : M) = Real.cosh s • φ y + Real.sinh s • ν y := by
      have h1 := congrArg (beltramiBoost (hypReflect z)) hxeq
      have h2 : beltramiBoost (hypReflect z) (x.toHyperboloid : M) = (x₀.toHyperboloid : M) := by
        have := coe_toHyperboloid_beltramiBoostHyp z x₀
        rw [(beltramiBoostHyp z).apply_symm_apply] at this
        rw [this, beltramiBoost_hypReflect_apply]
      rw [h2, map_add, map_smul, map_smul] at h1
      dsimp only [comp_apply, Lz] at h1
      simp only [beltramiBoost_hypReflect_apply] at h1
      exact h1
    have hres := hmem y hy s hs x₀ hx₀_eq
    refine ⟨⟨x₀, hres.1, (beltramiBoostHyp z).apply_symm_apply x⟩, ?_⟩
    have hiff : x ∈ beltramiBoostHyp z '' K ↔ x₀ ∈ K := by
      refine ⟨fun ⟨w, hw, hwx⟩ ↦ ?_, fun hx₀ ↦ ⟨x₀, hx₀, (beltramiBoostHyp z).apply_symm_apply x⟩⟩
      have : w = x₀ := by
        dsimp only [x₀]; rw [← hwx, (beltramiBoostHyp z).symm_apply_apply]
      exact this ▸ hw
    rw [hiff]
    exact hres.2

/-- Beltrami boosts preserve smoothness of hyperbolic domains. -/
theorem isSmoothHypDomain_beltramiBoostHyp_image {n : ℕ} (z : HypAmbient n)
    {K : Set (HypAmbient n)} (hK : IsSmoothHypDomain K) :
    IsSmoothHypDomain (beltramiBoostHyp z '' K) := by
  rw [isSmoothHypDomain_iff] at hK ⊢
  refine ⟨hK.1.image (beltramiBoostHyp z).continuous, ?_, fun q hq ↦ ?_⟩
  · rcases hK.2.1 with ⟨x, hx⟩
    refine ⟨beltramiBoostHyp z x, ?_⟩
    have himg := (beltramiBoostHyp z).toHomeomorph.image_interior K
    change beltramiBoostHyp z '' interior K = interior (beltramiBoostHyp z '' K) at himg
    rw [← himg]
    exact ⟨x, hx, rfl⟩
  · have hfr := (beltramiBoostHyp z).toHomeomorph.image_frontier K
    change beltramiBoostHyp z '' frontier K = frontier (beltramiBoostHyp z '' K) at hfr
    rw [← hfr] at hq
    rcases hq with ⟨p, hp, rfl⟩
    obtain ⟨φ, ν, hc⟩ := hK.2.2 p hp
    exact ⟨beltramiBoost z ∘ φ, beltramiBoost z ∘ ν, isHypBoundaryChart_beltramiBoostHyp z hc⟩

/-- Beltrami boosts preserve hyperbolic principal curvatures pointwise on the boundary. -/
theorem hypPrincipalCurvatures_beltramiBoostHyp {n : ℕ} (z : HypAmbient n)
    {K : Set (HypAmbient n)} {p : HypAmbient n}
    (h : ∃ φ ν, IsHypBoundaryChart K p φ ν) :
    hypPrincipalCurvatures (beltramiBoostHyp z '' K) (beltramiBoostHyp z p) =
      hypPrincipalCurvatures K p := by
  obtain ⟨φ, ν, hc⟩ := h
  have hc' := isHypBoundaryChart_beltramiBoostHyp z hc
  have hφ2 : ContDiffAt ℝ 2 φ 0 := by
    rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, _, _, _, _, _⟩
    exact (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
  have hφ'2 : ContDiffAt ℝ 2 (beltramiBoost z ∘ φ) 0 :=
    (beltramiBoost z).contDiff.contDiffAt.comp 0 hφ2
  have hSymm : (lorentzWeingarten φ (ν 0)).IsSymmetric := isSymmetric_lorentzWeingarten hφ2 (ν 0)
  have hSymm' : (lorentzWeingarten (beltramiBoost z ∘ φ) ((beltramiBoost z ∘ ν) 0)).IsSymmetric :=
    isSymmetric_lorentzWeingarten hφ'2 _
  have hWeq : lorentzWeingarten (beltramiBoost z ∘ φ) ((beltramiBoost z ∘ ν) 0) =
      lorentzWeingarten φ (ν 0) := by
    refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [inner_lorentzWeingarten_apply, inner_lorentzWeingarten_apply, comp_apply]
    have h1 := fderiv_snd_clm_comp hφ'2 (TauCeti.lorentzForm (-beltramiBoost z (ν 0))) v w
    have h2 := fderiv_snd_clm_comp hφ2 (TauCeti.lorentzForm (-ν 0)) v w
    have hfun : (TauCeti.lorentzForm (-beltramiBoost z (ν 0))) ∘ (beltramiBoost z ∘ φ) =
        (TauCeti.lorentzForm (-ν 0)) ∘ φ := by
      ext y
      simp only [comp_apply, map_neg, neg_apply, lorentzForm_beltramiBoost]
    rw [← h1, hfun, h2]
  rw [hypPrincipalCurvatures_eq_of_isHypBoundaryChart hc' hSymm',
    hypPrincipalCurvatures_eq_of_isHypBoundaryChart hc hSymm,
    LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff, hWeq]

/-- Beltrami boosts preserve strict convexity of hyperbolic domains. -/
theorem isHypStrictConvex_beltramiBoostHyp_image {n : ℕ} (z : HypAmbient n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) :
    IsHypStrictConvex (beltramiBoostHyp z '' K) := by
  refine ⟨isSmoothHypDomain_beltramiBoostHyp_image z hK.1, fun q hq i ↦ ?_⟩
  have hfr := (beltramiBoostHyp z).toHomeomorph.image_frontier K
  change beltramiBoostHyp z '' frontier K = frontier (beltramiBoostHyp z '' K) at hfr
  rw [← hfr] at hq
  rcases hq with ⟨p, hp, rfl⟩
  rw [hypPrincipalCurvatures_beltramiBoostHyp z (hK.1.2.2 p hp)]
  exact hK.2 p hp i

private lemma isometryEquiv_measurePreserving_euclideanHausdorffMeasure {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) (d : ℕ) :
    MeasurePreserving e (μHE[d] : Measure X) (μHE[d] : Measure Y) := by
  refine ⟨e.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs]
  have himg : e '' (e ⁻¹' s) = s := e.surjective.image_preimage s
  conv_rhs => rw [← himg]
  exact (e.isometry.euclideanHausdorffMeasure_image (e ⁻¹' s)).symm

/-- Beltrami boosts preserve all hyperbolic curvature integrals on smooth domains. -/
theorem hypCurvIntegral_beltramiBoostHyp_image {n : ℕ} (z : HypAmbient n) (k : ℕ)
    {K : Set (HypAmbient n)} (hK : IsSmoothHypDomain K) :
    hypCurvIntegral k (beltramiBoostHyp z '' K) = hypCurvIntegral k K := by
  rw [hypCurvIntegral_def, hypCurvIntegral_def]
  have hfr : frontier (beltramiBoostHyp z '' K) = beltramiBoostHyp z '' frontier K := by
    have h := (beltramiBoostHyp z).toHomeomorph.image_frontier K
    exact h.symm
  rw [hfr, (isometryEquiv_measurePreserving_euclideanHausdorffMeasure (beltramiBoostHyp z)
    n).setIntegral_image_emb (beltramiBoostHyp z).toHomeomorph.measurableEmbedding]
  refine setIntegral_congr_fun measurableSet_frontier fun p hp ↦ ?_
  rw [hypPrincipalCurvatures_beltramiBoostHyp z (hK.2.2 p hp)]

/-- Beltrami boosts preserve hyperbolic volume, surface area, and all quermassintegrals
`hypQuermass n m` on smooth domains. -/
theorem hypQuermass_beltramiBoostHyp_image {n : ℕ} (z : HypAmbient n) (m : ℕ)
    {K : Set (HypAmbient n)} (hK : IsSmoothHypDomain K) :
    hypQuermass n m (beltramiBoostHyp z '' K) = hypQuermass n m K := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      rw [hypQuermass_zero, hypQuermass_zero, hypVol_def, hypVol_def,
        (beltramiBoostHyp z).isometry.euclideanHausdorffMeasure_image]
    | 1 =>
      have hfr : frontier (beltramiBoostHyp z '' K) = beltramiBoostHyp z '' frontier K :=
        ((beltramiBoostHyp z).toHomeomorph.image_frontier K).symm
      rw [hypQuermass_one, hypQuermass_one, hypArea_def, hypArea_def, hfr,
        (beltramiBoostHyp z).isometry.euclideanHausdorffMeasure_image]
    | r + 2 =>
      rw [hypQuermass_add_two, hypQuermass_add_two,
        hypCurvIntegral_beltramiBoostHyp_image z (r + 1) hK, ih r (by omega)]

end HyperbolicBoostInvariance

/-! ### 2. Lorentz Equivariance of the Upper Boundary of `hypDeSitterDual` -/

section DualUpperGraphEquivariance

private lemma strictAntiOn_lorentzForm_deSitterCoordPt {n : ℕ} (x : HypAmbient n)
    (θ : Metric.sphere (0 : EuclideanAmbient n) 1) :
    StrictAntiOn (fun r : ℝ ↦
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt r θ)) (Ici 0) := by
  let x1 := (x.toHyperboloid : DeSitterAmbient n).1
  let x2 := (x.toHyperboloid : DeSitterAmbient n).2
  have hx1_pos : 0 < x1 := (TauCeti.mem_hyperboloid.mp x.toHyperboloid.2).1
  have hx_sq : x1 ^ 2 = 1 + ‖x2‖ ^ 2 := hyp_time_sq x
  have hx2_lt : ‖x2‖ < x1 := by nlinarith [norm_nonneg x2]
  have hin_le : ⟪x2, (θ : EuclideanAmbient n)⟫ ≤ ‖x2‖ := by
    have hcs := real_inner_le_norm x2 (θ : EuclideanAmbient n)
    rwa [norm_eq_of_mem_sphere θ, mul_one] at hcs
  have hfn : (fun r : ℝ ↦
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt r θ)) =
      fun r ↦ ⟪x2, (θ : EuclideanAmbient n)⟫ * Real.cosh r - x1 * Real.sinh r := by
    ext r
    simp only [deSitterCoordPt_def, TauCeti.lorentzForm_apply, real_inner_smul_right]
    change Real.cosh r * ⟪x2, (θ : EuclideanAmbient n)⟫ - x1 * Real.sinh r = _
    ring
  rw [hfn]
  have hd : ∀ r, HasDerivAt
      (fun s ↦ ⟪x2, (θ : EuclideanAmbient n)⟫ * Real.cosh s - x1 * Real.sinh s)
      (⟪x2, (θ : EuclideanAmbient n)⟫ * Real.sinh r - x1 * Real.cosh r) r := fun r ↦
    ((Real.hasDerivAt_cosh r).const_mul _).sub ((Real.hasDerivAt_sinh r).const_mul _)
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (by fun_prop) fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [(hd r).deriv]
  have hsh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hsh_lt : Real.sinh r < Real.cosh r := by
    nlinarith [Real.cosh_sq_sub_sinh_sq r, Real.cosh_pos r]
  have h1 : ⟪x2, (θ : EuclideanAmbient n)⟫ * Real.sinh r ≤ ‖x2‖ * Real.sinh r :=
    mul_le_mul_of_nonneg_right hin_le hsh_pos.le
  have h2 : ‖x2‖ * Real.sinh r < x1 * Real.cosh r :=
    mul_lt_mul'' hx2_lt hsh_lt (norm_nonneg _) hsh_pos.le
  linarith

private lemma mem_deSitterUpperGraph_hypDeSitterDual_iff {n : ℕ} {K : Set (HypAmbient n)}
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ}
    (hρ_pos : ∀ θ, 0 < ρ θ) (hslab : hypDeSitterDual K = deSitterCoordSlab ρ)
    (y : DeSitterAmbient n) :
    y ∈ deSitterUpperGraph ρ ↔
      y ∈ deSitterUpper n ∧
        (∃ x ∈ K, 0 ≤ TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) y) ∧
        (∀ x ∈ K, TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) y ≤ 0) := by
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨deSitterCoordPt_mem_deSitterUpper_iff.mpr (hρ_pos θ), ?_, ?_⟩
    · have hmem_slab : deSitterCoordPt (ρ θ) θ ∈ hypDeSitterDual K := by
        rw [hslab]; exact ⟨θ, ρ θ, (hρ_pos θ).le, le_rfl, rfl⟩
      exact (mem_hypDeSitterDual_iff.mp hmem_slab).2
    · intro x hx
      by_contra hpos; push Not at hpos
      have hcont : Continuous fun r : ℝ ↦
          TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt r θ) := by
        simp only [deSitterCoordPt_def, TauCeti.lorentzForm_apply, real_inner_smul_right]
        fun_prop
      have hev : ∀ᶠ r in 𝓝[>] (ρ θ),
          0 < TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt r θ) :=
        (hcont.continuousAt.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
      obtain ⟨r, hr_gt, hr_lor⟩ := (hev.and self_mem_nhdsWithin).exists
      have hr0 : 0 ≤ r := (hρ_pos θ).le.trans (mem_Ioi.mp hr_lor).le
      have hmem : deSitterCoordPt r θ ∈ hypDeSitterDual K :=
        ⟨deSitterCoordPt_mem_deSitterUpperClosure_iff.mpr hr0, x, hx, hr_gt.le⟩
      rw [hslab] at hmem
      rcases hmem with ⟨θ', r', _, hr'le, heq⟩
      have hp := deSitterCoordPt_injective (a₁ := (r, θ)) (a₂ := (r', θ')) heq
      have hreq : r = r' := congrArg Prod.fst hp
      have hθeq : θ = θ' := congrArg Prod.snd hp
      have : r ≤ ρ θ := by rwa [hreq, hθeq]
      linarith [mem_Ioi.mp hr_lor]
  · rintro ⟨hy_up, hex, hall⟩
    have hy_ds := hy_up.1
    let s : ℝ := Real.arsinh y.1
    have hs_sinh : Real.sinh s = y.1 := Real.sinh_arsinh y.1
    have hs_pos : 0 < s := Real.sinh_pos_iff.mp (hs_sinh.trans_gt hy_up.2)
    have hnorm_y2 : ‖y.2‖ = Real.cosh s := by
      have hsq := norm_snd_sq_eq_one_add_fst_sq hy_ds
      rw [← hs_sinh, show 1 + Real.sinh s ^ 2 = Real.cosh s ^ 2 by
        linarith [Real.cosh_sq_sub_sinh_sq s]] at hsq
      rw [← Real.sqrt_sq (norm_nonneg y.2), hsq, Real.sqrt_sq (Real.cosh_pos s).le]
    let θ : Metric.sphere (0 : EuclideanAmbient n) 1 :=
      ⟨(Real.cosh s)⁻¹ • y.2, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos s).le), hnorm_y2,
          inv_mul_cancel₀ (Real.cosh_pos s).ne']⟩
    have hy_eq : y = deSitterCoordPt s θ := by
      rw [deSitterCoordPt_def]
      refine Prod.ext hs_sinh.symm ?_
      change y.2 = Real.cosh s • ((Real.cosh s)⁻¹ • y.2)
      rw [smul_smul, mul_inv_cancel₀ (Real.cosh_pos s).ne', one_smul]
    have hmem : y ∈ hypDeSitterDual K := ⟨⟨hy_ds, hy_up.2.le⟩, hex⟩
    rw [hslab] at hmem
    rcases hmem with ⟨θ', r', _, hr'le, heq⟩
    have hp := deSitterCoordPt_injective (a₁ := (s, θ)) (a₂ := (r', θ')) (hy_eq.symm.trans heq)
    have hseq : s = r' := congrArg Prod.fst hp
    have hθeq : θ = θ' := congrArg Prod.snd hp
    have hs_le : s ≤ ρ θ := by rwa [hseq, hθeq]
    have hs_eq : s = ρ θ := by
      refine le_antisymm hs_le ?_
      by_contra hlt; push Not at hlt
      have hm_in : deSitterCoordPt (ρ θ) θ ∈ hypDeSitterDual K := by
        rw [hslab]; exact ⟨θ, ρ θ, (hρ_pos θ).le, le_rfl, rfl⟩
      rcases (mem_hypDeSitterDual_iff.mp hm_in).2 with ⟨x, hx, hlor_ρ⟩
      have hstrict := strictAntiOn_lorentzForm_deSitterCoordPt x θ hs_pos.le (hρ_pos θ).le hlt
      have hle0 := hall x hx
      rw [hy_eq] at hle0
      linarith
    exact ⟨θ, by rw [← hs_eq, hy_eq]⟩

/-- When `K ⊂ ℍ^{n+1}` has `origin ∈ interior K` and `z ∈ interior K`, and both
`hypDeSitterDual K` and `hypDeSitterDual (beltramiBoostHyp (hypReflect z) '' K)` are smooth
de Sitter domains, their upper graphs are related by `beltramiBoost (hypReflect z)`. -/
theorem deSitterUpperGraph_hypDeSitterDual_beltramiBoostHyp {n : ℕ} {K : Set (HypAmbient n)}
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K)
    {z : HypAmbient n} (hz : z ∈ interior K)
    (hdual : IsSmoothDeSitterDomain (hypDeSitterDual K))
    (hdual_t : IsSmoothDeSitterDomain
      (hypDeSitterDual (beltramiBoostHyp (hypReflect z) '' K))) :
    deSitterUpperGraph
        (deSitterRadialHeight (hypDeSitterDual (beltramiBoostHyp (hypReflect z) '' K))) =
      beltramiBoost (hypReflect z) ''
        deSitterUpperGraph (deSitterRadialHeight (hypDeSitterDual K)) := by
  set Ktilde := beltramiBoostHyp (hypReflect z) '' K
  rcases isSmoothDeSitterDomain_iff.mp hdual with ⟨ρ, hρ, hslab⟩
  rcases isSmoothDeSitterDomain_iff.mp hdual_t with ⟨ρt, hρt, hslab_t⟩
  have hρ_pos : ∀ θ, 0 < ρ θ := fun θ ↦ (hρ.2 θ).1
  have hρt_pos : ∀ θ, 0 < ρt θ := fun θ ↦ (hρt.2 θ).1
  have hrad : deSitterRadialHeight (hypDeSitterDual K) = ρ :=
    funext fun θ ↦ by rw [hslab, deSitterRadialHeight_coordSlab (fun ψ ↦ (hρ_pos ψ).le)]
  have hrad_t : deSitterRadialHeight (hypDeSitterDual Ktilde) = ρt :=
    funext fun θ ↦ by rw [hslab_t, deSitterRadialHeight_coordSlab (fun ψ ↦ (hρt_pos ψ).le)]
  rw [hrad, hrad_t]
  have hlor_neg_of_interior : ∀ {D : Set (HypAmbient n)} {w : HypAmbient n} {y : DeSitterAmbient n},
      w ∈ interior D → y ∈ deSitterSpace (EuclideanAmbient n) →
      (∀ x ∈ D, TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) y ≤ 0) →
      TauCeti.lorentzForm (w.toHyperboloid : DeSitterAmbient n) y < 0 := by
    intro D w y hw hy hall
    refine lt_of_le_of_ne (hall w (interior_subset hw)) ?_
    intro h0
    have hw_h : (w.toHyperboloid : DeSitterAmbient n) ∈ TauCeti.hyperboloid (EuclideanAmbient n) :=
      w.toHyperboloid.2
    have hy_lor : TauCeti.lorentzForm y y = 1 :=
      mem_deSitterSpace_iff.mp hy
    let γ : ℝ → HypAmbient n := fun s ↦
      hypOfMem (Real.cosh s • (w.toHyperboloid : DeSitterAmbient n) + Real.sinh s • y)
        (mem_hyperboloid_cosh_sinh hw_h hy_lor h0 s)
    have hγ0 : γ 0 = w := hypAmbient_ext_toHyperboloid (by
      dsimp only [γ]; rw [coe_toHyperboloid_hypOfMem]
      simp [Real.cosh_zero, Real.sinh_zero])
    have hγ_cont : Continuous γ := by
      let H := HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)
      have hc2 : Continuous fun s : ℝ ↦
          Real.cosh s • (w.toHyperboloid : DeSitterAmbient n).2 + Real.sinh s • y.2 := by
        fun_prop
      have hHγ : H ∘ γ = fun s ↦
          Real.cosh s • (w.toHyperboloid : DeSitterAmbient n).2 + Real.sinh s • y.2 := by
        ext s i
        have hc := congrArg Prod.snd
          (coe_toHyperboloid_hypOfMem (mem_hyperboloid_cosh_sinh hw_h hy_lor h0 s))
        exact congrArg (fun v : EuclideanAmbient n ↦ v i)
          ((HyperbolicSpace.homeomorphEuclidean_apply (γ s)).trans hc)
      exact H.isInducing.continuous_iff.mpr (by rwa [hHγ])
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ interior D ∧ 0 < s := by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ interior D :=
        hγ_cont.continuousAt.eventually (by rw [hγ0]; exact isOpen_interior.mem_nhds hw)
      exact (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨s, hsD, hs_pos⟩ := hev.exists
    have hle := hall (γ s) (interior_subset hsD)
    dsimp only [γ] at hle
    rw [coe_toHyperboloid_hypOfMem, map_add, map_smul, map_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, h0, hy_lor, mul_zero, zero_add, mul_one] at hle
    linarith [Real.sinh_pos_iff.mpr hs_pos]
  have himg_int : (beltramiBoostHyp (hypReflect z)).toHomeomorph '' interior K =
      interior Ktilde :=
    (beltramiBoostHyp (hypReflect z)).toHomeomorph.image_interior K
  have horig_in_Kt : beltramiBoostHyp (hypReflect z) HyperbolicSpace.origin ∈ interior Ktilde := by
    rw [← himg_int]; exact ⟨HyperbolicSpace.origin, horig, rfl⟩
  have he0_in_Kt : (HyperbolicSpace.origin : HypAmbient n) ∈ interior Ktilde := by
    rw [← himg_int]
    refine ⟨z, hz, hypAmbient_ext_toHyperboloid (by
      change ((beltramiBoostHyp (hypReflect z) z).toHyperboloid : DeSitterAmbient n) = _
      rw [coe_toHyperboloid_beltramiBoostHyp, ← beltramiBoost_origin_pt z,
        beltramiBoost_hypReflect_apply])⟩
  ext y'
  constructor
  · intro hy'
    obtain ⟨hy'_up, hex', hall'⟩ :=
      (mem_deSitterUpperGraph_hypDeSitterDual_iff hρt_pos hslab_t y').mp hy'
    set y : DeSitterAmbient n := beltramiBoost z y'
    refine ⟨y, (mem_deSitterUpperGraph_hypDeSitterDual_iff hρ_pos hslab y).mpr
      ⟨?_, ?_, ?_⟩, beltramiBoost_hypReflect_apply z y'⟩
    · refine ⟨(beltramiBoost_mem_deSitterSpace_iff z y').mpr hy'_up.1, ?_⟩
      have hneg := hlor_neg_of_interior horig_in_Kt hy'_up.1 hall'
      rw [coe_toHyperboloid_beltramiBoostHyp, ← lorentzForm_beltramiBoost z,
        beltramiBoost_apply_hypReflect, HyperbolicSpace.coe_toHyperboloid_origin,
        TauCeti.lorentzForm_apply, inner_zero_left, one_mul, zero_sub] at hneg
      linarith
    · rcases hex' with ⟨x', hx', hlor'⟩
      rcases hx' with ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [coe_toHyperboloid_beltramiBoostHyp] at hlor'
      rwa [← lorentzForm_beltramiBoost (hypReflect z), beltramiBoost_hypReflect_apply]
    · intro x hx
      have hle := hall' (beltramiBoostHyp (hypReflect z) x) ⟨x, hx, rfl⟩
      rw [coe_toHyperboloid_beltramiBoostHyp] at hle
      rwa [← lorentzForm_beltramiBoost (hypReflect z), beltramiBoost_hypReflect_apply]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy_up, hex, hall⟩ :=
      (mem_deSitterUpperGraph_hypDeSitterDual_iff hρ_pos hslab y).mp hy
    refine (mem_deSitterUpperGraph_hypDeSitterDual_iff hρt_pos hslab_t _).mpr
      ⟨?_, ?_, ?_⟩
    · refine ⟨(beltramiBoost_mem_deSitterSpace_iff (hypReflect z) y).mpr hy_up.1, ?_⟩
      have hneg := hlor_neg_of_interior hz hy_up.1 hall
      rw [← beltramiBoost_origin_pt z, ← lorentzForm_beltramiBoost (hypReflect z),
        beltramiBoost_hypReflect_apply, HyperbolicSpace.coe_toHyperboloid_origin,
        TauCeti.lorentzForm_apply, inner_zero_left, one_mul, zero_sub] at hneg
      linarith
    · rcases hex with ⟨x, hx, hlor⟩
      refine ⟨beltramiBoostHyp (hypReflect z) x, ⟨x, hx, rfl⟩, ?_⟩
      rwa [coe_toHyperboloid_beltramiBoostHyp, lorentzForm_beltramiBoost]
    · rintro x' ⟨x, hx, rfl⟩
      rw [coe_toHyperboloid_beltramiBoostHyp, lorentzForm_beltramiBoost]
      exact hall x hx

end DualUpperGraphEquivariance

end SpaceForm

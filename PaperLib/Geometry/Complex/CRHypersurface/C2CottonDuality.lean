/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.LinearHolomorphicFrobenius
public import PaperLib.Geometry.Complex.CRHypersurface.ThomasConnection

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Dual Segre Sphericity and Cotton Vanishing in Complex Dimension Two

For `Θ₂ : ℂ × ℂ × ℂ → ℂ` at `0` (`n = 1`), `projWeyl` vanishes identically, so tractor flatness
reduces to `projCotton P_conn =ᶠ[𝓝 0] 0`:
1. `conjGraphingFunC2` commutes with `partialDerivC3`, `leviDetC2`, and `segreDerivC2`, giving
   `IsSegreSphericalAt (conjGraphingFunC2 Θ₂) 0`.
2. Pulling back `(∂_1^2 Θ_bar)(u(y), z, w)` via `v(y) = Θ_bar(u(y), z, w)` intertwines
   `segreDerivC2 Θ_bar` with `(1 / D_z q) D_z` (`q = v_p / u_p`).
3. Evolving `(F₀, F₁, F₂, F₃)` yields Tresse's identity
   `((1 / D_z q) D_z)^4 Ψ₀ = (6 / (u_p (D_z q)^3)) (C_{1, 0, 0} + C_{1, 0, 1} p)`, forcing
   `projCotton P_conn =ᶠ[𝓝 0] 0`.

## Main results
* `PaperLib.Geometry.Complex.CRHypersurface.isSegreSphericalAt_conjGraphingFunC2`
* `PaperLib.Geometry.Complex.CRHypersurface.projCotton_eventuallyEq_zero_of_isSegreSphericalAt`

## References
* A. Tresse, *Détermination des invariants ponctuels de l'équation différentielle ordinaire du
  second ordre $y'' = \omega(x, y, y')$*, Hirzel, Leipzig (1896).
* É. Cartan, *Sur la géométrie pseudo-conforme des hypersurfaces de l'espace de deux variables
  complexes*, Ann. Mat. Pura Appl. (4) 11 (1932), 17–90.
-/

public section

open Complex Filter Function Matrix Metric Set Topology
open scoped ContDiff

namespace PaperLib.Geometry.Complex.CRHypersurface

section DualSegreC2

private noncomputable def conjCLM_C3 : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) :=
  LinearMap.mkContinuous
    { toFun := star
      map_add' := fun _ _ ↦ star_add _ _
      map_smul' := fun r x ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [Complex.real_smul] }
    1 fun x ↦ by
      rw [one_mul, Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]
      simp

private lemma conjGraphingFunC2_eq_star (F : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    TauCeti.conjGraphingFunC2 F x = star (F (star x)) := rfl

private lemma hasFDerivAt_conjGraphingFunC2 {F : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (hF : DifferentiableAt ℂ F (star x)) :
    ∃ L : (ℂ × ℂ × ℂ) →L[ℂ] ℂ, HasFDerivAt (TauCeti.conjGraphingFunC2 F) L x ∧
      ∀ v : ℂ × ℂ × ℂ, L v = star (fderiv ℂ F (star x) (star v)) := by
  let S := fderiv ℂ F (star x)
  let L : (ℂ × ℂ × ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ star (S (star v))
        map_add' := fun u v ↦ by rw [star_add, map_add, star_add]
        map_smul' := fun c v ↦ by
          have hst : star (c • v) = star c • star v :=
            Prod.ext (by simp) (Prod.ext (by simp) (by simp))
          rw [hst, map_smul, smul_eq_mul, star_mul', star_star]; rfl }
      ‖S‖ fun v ↦ by
        have hnorm_v : ‖star v‖ = ‖v‖ := by
          rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]; simp
        change ‖star (S (star v))‖ ≤ ‖S‖ * ‖v‖
        rw [norm_star, ← hnorm_v]
        exact S.le_opNorm (star v)
  have hdR : HasFDerivAt (fun y : ℂ × ℂ × ℂ ↦ star (F (conjCLM_C3 y)))
      (Complex.conjCLE.toContinuousLinearMap.comp
        ((S.restrictScalars ℝ).comp conjCLM_C3)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      ((hF.hasFDerivAt.restrictScalars ℝ).comp x conjCLM_C3.hasFDerivAt)
  have hdL : HasFDerivAt (TauCeti.conjGraphingFunC2 F) (L.restrictScalars ℝ) x :=
    hdR.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact ⟨L, PaperLib.Analysis.ODE.hasFDerivAt_of_restrictScalars hdL, fun _ ↦ rfl⟩

private lemma analyticAt_conjGraphingFunC2 {F : ℂ × ℂ × ℂ → ℂ} {x₀ : ℂ × ℂ × ℂ}
    (hF : AnalyticAt ℂ F (star x₀)) :
    AnalyticAt ℂ (TauCeti.conjGraphingFunC2 F) x₀ := by
  obtain ⟨U, hU_nhds, hFU⟩ := hF.exists_mem_nhds_analyticOnNhd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hdiff : DifferentiableOn ℂ (TauCeti.conjGraphingFunC2 F) (ball x₀ r) := by
    intro x hx
    have hst : star x ∈ ball (star x₀) r := by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have hn : ‖star x - star x₀‖ = ‖x - x₀‖ := by
        rw [← star_sub, Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]
        simp [← map_sub]
      rwa [hn]
    obtain ⟨L, hL, _⟩ := hasFDerivAt_conjGraphingFunC2 (hFU (star x) (hball hst)).differentiableAt
    exact hL.differentiableAt.differentiableWithinAt
  exact _root_.DifferentiableOn.analyticAt_of_finiteDimensional hdiff (Metric.ball_mem_nhds x₀ hr)

private lemma dirDeriv_conjGraphingFunC2 {F : ℂ × ℂ × ℂ → ℂ} {x v : ℂ × ℂ × ℂ}
    (hv : star v = v) (hF : DifferentiableAt ℂ F (star x)) :
    TauCeti.dirDeriv ℂ v (TauCeti.conjGraphingFunC2 F) x =
      star (TauCeti.dirDeriv ℂ v F (star x)) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_conjGraphingFunC2 hF
  rw [TauCeti.dirDeriv_of_hasFDerivAt hL, hLv, hv, TauCeti.dirDeriv_def]

private lemma dirDeriv_conj_step {F : ℂ × ℂ × ℂ → ℂ} {v : ℂ × ℂ × ℂ} (hv : star v = v)
    {G : (ℂ × ℂ × ℂ → ℂ) → ℂ × ℂ × ℂ → ℂ}
    (hGF : ∀ {y}, AnalyticAt ℂ F y → AnalyticAt ℂ (G F) y)
    (ih : ∀ {y}, AnalyticAt ℂ F (star y) →
      G (TauCeti.conjGraphingFunC2 F) y = star (G F (star y)))
    {q : ℂ × ℂ × ℂ} (hFq : AnalyticAt ℂ F (star q)) :
    TauCeti.dirDeriv ℂ v (G (TauCeti.conjGraphingFunC2 F)) q =
      star (TauCeti.dirDeriv ℂ v (G F) (star q)) := by
  obtain ⟨U, hU, hFU⟩ := hFq.exists_mem_nhds_analyticOnNhd
  have hev : G (TauCeti.conjGraphingFunC2 F) =ᶠ[𝓝 q] TauCeti.conjGraphingFunC2 (G F) := by
    filter_upwards [conjCLM_C3.continuous.continuousAt.preimage_mem_nhds hU] with y hy
    exact ih (hFU (star y) hy)
  rw [TauCeti.dirDeriv_eventuallyEq_eq hev,
    dirDeriv_conjGraphingFunC2 hv (hGF hFq).differentiableAt]

private lemma star_dirs_c3 :
    star TauCeti.dirWBar = TauCeti.dirWBar ∧ star TauCeti.dirZBar = TauCeti.dirZBar ∧
      star TauCeti.dirZ = TauCeti.dirZ :=
  ⟨by rw [TauCeti.dirWBar_def]; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp)),
   by rw [TauCeti.dirZBar_def]; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp)),
   by rw [TauCeti.dirZ_def]; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))⟩

private lemma partialDerivC3_conjGraphingFunC2 {F : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (hF : AnalyticAt ℂ F (star x)) (j k l : ℕ) :
    TauCeti.partialDerivC3 j k l (TauCeti.conjGraphingFunC2 F) x =
      star (TauCeti.partialDerivC3 j k l F (star x)) := by
  have h00 : ∀ m {q : ℂ × ℂ × ℂ}, AnalyticAt ℂ F (star q) →
      TauCeti.partialDerivC3 0 0 m (TauCeti.conjGraphingFunC2 F) q =
        star (TauCeti.partialDerivC3 0 0 m F (star q)) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro q hFq
      rw [← TauCeti.dirDeriv_dirWBar_partialDerivC3 (analyticAt_conjGraphingFunC2 hFq),
        dirDeriv_conj_step star_dirs_c3.1 (fun h ↦ TauCeti.analyticAt_partialDerivC3 h 0 0 m) ih
          hFq, TauCeti.dirDeriv_dirWBar_partialDerivC3 hFq]
  have h0 : ∀ m {q : ℂ × ℂ × ℂ}, AnalyticAt ℂ F (star q) →
      TauCeti.partialDerivC3 0 m l (TauCeti.conjGraphingFunC2 F) q =
        star (TauCeti.partialDerivC3 0 m l F (star q)) := by
    intro m; induction m with
    | zero => exact h00 l
    | succ m ih =>
      intro q hFq
      rw [← TauCeti.dirDeriv_dirZBar_partialDerivC3 (analyticAt_conjGraphingFunC2 hFq),
        dirDeriv_conj_step star_dirs_c3.2.1 (fun h ↦ TauCeti.analyticAt_partialDerivC3 h 0 m l) ih
          hFq, TauCeti.dirDeriv_dirZBar_partialDerivC3 hFq]
  induction j generalizing x with
  | zero => exact h0 k hF
  | succ j ih =>
    rw [TauCeti.partialDerivC3_succ_z, TauCeti.partialDerivC3_succ_z,
      dirDeriv_conj_step star_dirs_c3.2.2 (fun h ↦ TauCeti.analyticAt_partialDerivC3 h j k l) ih hF]

private lemma leviDetC2_conjGraphingFunC2 {Θ₂ : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (hΘ₂ : AnalyticAt ℂ Θ₂ (star x)) :
    TauCeti.leviDetC2 (TauCeti.conjGraphingFunC2 Θ₂) x =
      star (TauCeti.leviDetC2 Θ₂ (star x)) := by
  rw [TauCeti.leviDetC2_eq, TauCeti.leviDetC2_eq,
    partialDerivC3_conjGraphingFunC2 hΘ₂ 0 1 0, partialDerivC3_conjGraphingFunC2 hΘ₂ 1 0 1,
    partialDerivC3_conjGraphingFunC2 hΘ₂ 0 0 1, partialDerivC3_conjGraphingFunC2 hΘ₂ 1 1 0,
    star_sub, star_mul', star_mul']

private lemma segreDerivC2_conjGraphingFunC2 {Θ₂ G : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (hΘ₂ : AnalyticAt ℂ Θ₂ (star x)) (hG : AnalyticAt ℂ G (star x)) :
    PaperLib.Geometry.CRHypersurface.segreDerivC2
        (TauCeti.conjGraphingFunC2 Θ₂) (TauCeti.conjGraphingFunC2 G) x =
      star (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂ G (star x)) := by
  rw [PaperLib.Geometry.CRHypersurface.segreDerivC2_def,
    PaperLib.Geometry.CRHypersurface.segreDerivC2_def,
    partialDerivC3_conjGraphingFunC2 hΘ₂ 0 0 1, partialDerivC3_conjGraphingFunC2 hΘ₂ 0 1 0,
    partialDerivC3_conjGraphingFunC2 hG 0 1 0, partialDerivC3_conjGraphingFunC2 hG 0 0 1,
    leviDetC2_conjGraphingFunC2 hΘ₂, star_div₀, star_add, star_mul', star_mul', star_neg]

/-- **Conjugation symmetry of `IsSegreSphericalAt` at `0`.** If `Θ₂` is complex-analytic,
Segre–Levi nondegenerate, and Segre spherical at `0`, then `conjGraphingFunC2 Θ₂` is also
complex-analytic, Segre–Levi nondegenerate, and Segre spherical at `0`. -/
theorem isSegreSphericalAt_conjGraphingFunC2 {Θ₂ : ℂ × ℂ × ℂ → ℂ}
    (hΘ₂ : AnalyticAt ℂ Θ₂ 0) (hlevi : TauCeti.IsLeviNondegenerateC2At Θ₂ 0)
    (hsph : PaperLib.Geometry.CRHypersurface.IsSegreSphericalAt Θ₂ 0) :
    AnalyticAt ℂ (TauCeti.conjGraphingFunC2 Θ₂) 0 ∧
      TauCeti.IsLeviNondegenerateC2At (TauCeti.conjGraphingFunC2 Θ₂) 0 ∧
      PaperLib.Geometry.CRHypersurface.IsSegreSphericalAt (TauCeti.conjGraphingFunC2 Θ₂) 0 := by
  have hst0 : star (0 : ℂ × ℂ × ℂ) = 0 := star_zero _
  have han_bar : AnalyticAt ℂ (TauCeti.conjGraphingFunC2 Θ₂) 0 :=
    analyticAt_conjGraphingFunC2 (hst0.symm ▸ hΘ₂)
  have hlevi_bar : TauCeti.IsLeviNondegenerateC2At (TauCeti.conjGraphingFunC2 Θ₂) 0 := by
    rw [TauCeti.isLeviNondegenerateC2At_iff, leviDetC2_conjGraphingFunC2 (hst0.symm ▸ hΘ₂), hst0,
      star_ne_zero]
    exact TauCeti.isLeviNondegenerateC2At_iff.mp hlevi
  refine ⟨han_bar, hlevi_bar, ?_⟩
  let Θb := TauCeti.conjGraphingFunC2 Θ₂
  let F₀ := TauCeti.partialDerivC3 2 0 0 Θ₂
  let F₁ := PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂ F₀
  let F₂ := PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂ F₁
  let F₃ := PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂ F₂
  let F₄ := PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂ F₃
  have hst_cont : Continuous (star : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ) := conjCLM_C3.continuous
  have hgood : ∀ᶠ y : ℂ × ℂ × ℂ in 𝓝 0,
      AnalyticAt ℂ Θ₂ y ∧ TauCeti.IsLeviNondegenerateC2At Θ₂ y :=
    hΘ₂.eventually_analyticAt.and (TauCeti.eventually_isLeviNondegenerateC2At hΘ₂ hlevi)
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.mem_nhds_iff.mp hgood
  have hF_an : ∀ y ∈ U, AnalyticAt ℂ F₀ y ∧ AnalyticAt ℂ F₁ y ∧ AnalyticAt ℂ F₂ y ∧
      AnalyticAt ℂ F₃ y := fun y hy ↦ by
    obtain ⟨hΘy, hΔy⟩ := hU_sub hy
    have h0 := TauCeti.analyticAt_partialDerivC3 hΘy 2 0 0
    have h1 := PaperLib.Geometry.CRHypersurface.analyticAt_segreDerivC2 hΘy h0 hΔy
    have h2 := PaperLib.Geometry.CRHypersurface.analyticAt_segreDerivC2 hΘy h1 hΔy
    have h3 := PaperLib.Geometry.CRHypersurface.analyticAt_segreDerivC2 hΘy h2 hΔy
    exact ⟨h0, h1, h2, h3⟩
  let V : Set (ℂ × ℂ × ℂ) := star ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage hst_cont
  have h0V : (0 : ℂ × ℂ × ℂ) ∈ V := by change star 0 ∈ U; rwa [hst0]
  have hstep_bar : ∀ {G₁ G₂ : ℂ × ℂ × ℂ → ℂ}, (∀ y ∈ U, AnalyticAt ℂ G₂ y) →
      (∀ x ∈ V, G₁ x = TauCeti.conjGraphingFunC2 G₂ x) →
      ∀ x ∈ V, PaperLib.Geometry.CRHypersurface.segreDerivC2 Θb G₁ x =
        TauCeti.conjGraphingFunC2
          (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂ G₂) x := fun hG₂ hG₁ x hx ↦ by
    rw [(PaperLib.Geometry.CRHypersurface.segreDerivC2_eventuallyEq
      (Filter.eventually_of_mem (hV_open.mem_nhds hx) hG₁)).self_of_nhds]
    exact segreDerivC2_conjGraphingFunC2 (hU_sub hx).1 (hG₂ (star x) hx)
  have heq0 : ∀ x ∈ V, TauCeti.partialDerivC3 2 0 0 Θb x = TauCeti.conjGraphingFunC2 F₀ x :=
    fun x hx ↦ partialDerivC3_conjGraphingFunC2 (hU_sub hx).1 2 0 0
  have heq1 := hstep_bar (fun y hy ↦ (hF_an y hy).1) heq0
  have heq2 := hstep_bar (fun y hy ↦ (hF_an y hy).2.1) heq1
  have heq3 := hstep_bar (fun y hy ↦ (hF_an y hy).2.2.1) heq2
  have heq4 := hstep_bar (fun y hy ↦ (hF_an y hy).2.2.2) heq3
  rw [PaperLib.Geometry.CRHypersurface.isSegreSphericalAt_iff] at hsph ⊢
  refine ⟨han_bar, hlevi_bar, ?_⟩
  have hlim_st : Tendsto (star : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ) (𝓝 0) (𝓝 0) := by
    have h := hst_cont.tendsto 0; rwa [hst0] at h
  filter_upwards [hV_open.mem_nhds h0V, hlim_st.eventually hsph.2.2] with x hx hfx
  rw [heq4 x hx, conjGraphingFunC2_eq_star, hfx]; simp

end DualSegreC2

section JetCommutatorsAndCotton

private lemma fderiv_div_apply_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {f' g' : E →L[ℂ] ℂ} {y v : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) (hg0 : g y ≠ 0) :
    fderiv ℂ (fun q ↦ f q / g q) y v = (f' v * g y - f y * g' v) / (g y) ^ 2 := by
  have hinv : HasFDerivAt (fun q ↦ (g q)⁻¹) (-(((g y) ^ 2)⁻¹ • g')) y :=
    ((hasFDerivAt_inv hg0).comp y hg).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [mul_comm])
  have hd : HasFDerivAt (fun q ↦ f q / g q) (f y • (-(((g y) ^ 2)⁻¹ • g')) + (g y)⁻¹ • f') y := by
    refine (hf.mul hinv).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
    exact div_eq_mul_inv (f q) (g q)
  rw [hd.fderiv]; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
  field_simp [hg0]; ring

private noncomputable def jetPartialW (G : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ)
    (y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) : ℂ := fderiv ℂ G y (0, (1, 0))

private lemma analyticAt_jetPartialW {G : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ}
    {y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)} (hG : AnalyticAt ℂ G y) : AnalyticAt ℂ (jetPartialW G) y :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0 : Fin 1 → ℂ), ((1 : ℂ), (0 : Fin 1 → ℂ)))).analyticAt _).comp
    hG.fderiv

private lemma jetPartialP_comm_W {G : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ}
    {y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)} (hG : AnalyticAt ℂ G y) :
    jetPartialP 0 (jetPartialW G) y = jetPartialW (jetPartialP 0 G) y := by
  let vp : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) := (0, (0, Pi.single 0 1))
  let vw : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) := (0, (1, 0))
  let eval_p : (((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ vp
  let eval_w : (((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ vw
  have hd_w : HasFDerivAt (jetPartialW G) (eval_w.comp (fderiv ℂ (fderiv ℂ G) y)) y :=
    (eval_w.hasFDerivAt.comp y hG.fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd_p : HasFDerivAt (jetPartialP 0 G) (eval_p.comp (fderiv ℂ (fderiv ℂ G) y)) y := by
    refine (eval_p.hasFDerivAt.comp y hG.fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_); exact jetPartialP_def 0 G q
  rw [jetPartialP_def, hd_w.fderiv,
    show jetPartialW (jetPartialP 0 G) y = fderiv ℂ (jetPartialP 0 G) y vw from rfl, hd_p.fderiv]
  exact hG.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp) vp vw

private lemma hasFDerivAt_coordP0 (y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) :
    HasFDerivAt (fun q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ q.2.2 0)
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).comp
        (ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ))).comp (ContinuousLinearMap.snd ℂ _ _)) y := by
  let L := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).comp
    (ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (ℂ × (Fin 1 → ℂ))))
  exact (L.hasFDerivAt (x := y)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma jetTotalDerivZ_eq_decomp {Φ : Fin 1 → Fin 1 → (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ}
    {f : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ} {y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)}
    (_hf : DifferentiableAt ℂ f y) :
    jetTotalDerivZ Φ 0 f y =
      fderiv ℂ f y (Pi.single 0 1, (0, 0)) + y.2.2 0 * jetPartialW f y +
        Φ 0 0 y * jetPartialP 0 f y := by
  have hv : (Pi.single (M := fun _ ↦ ℂ) (0 : Fin 1) 1, (y.2.2 0, fun m ↦ Φ 0 m y)) =
      ((Pi.single 0 1, (0, 0)) : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) +
        y.2.2 0 • ((0, (1, 0)) : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) +
        Φ 0 0 y • ((0, (0, Pi.single 0 1)) : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (by simp) (funext fun i ↦ ?_))
    · rw [Fin.eq_zero i]; simp
    · rw [Fin.eq_zero i]; simp
  rw [jetTotalDerivZ_def, hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    jetPartialP_def]
  rfl

private lemma jetTotalDerivZ_comm_P_W {Φ : Fin 1 → Fin 1 → (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ}
    {f : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ} {W : Set ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ))}
    (hW : IsOpen W) (hΦ : AnalyticOnNhd ℂ (Φ 0 0) W) (hf : AnalyticOnNhd ℂ f W)
    (hDf : ∀ y ∈ W, jetTotalDerivZ Φ 0 f y = 0) {y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)}
    (hy : y ∈ W) :
    jetTotalDerivZ Φ 0 (jetPartialP 0 f) y =
        -jetPartialW f y - jetPartialP 0 (Φ 0 0) y * jetPartialP 0 f y ∧
      jetTotalDerivZ Φ 0 (jetPartialW f) y =
        -jetPartialW (Φ 0 0) y * jetPartialP 0 f y := by
  let vz : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) := (Pi.single 0 1, (0, 0))
  let vw : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) := (0, (1, 0))
  let vp : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) := (0, (0, Pi.single 0 1))
  let fz : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ :=
    fun q ↦ ((ContinuousLinearMap.apply ℂ ℂ vz) (fderiv ℂ f q))
  have hfz_an : AnalyticOnNhd ℂ fz W := fun q hq ↦
    ((ContinuousLinearMap.apply ℂ ℂ vz).analyticAt _).comp (hf q hq).fderiv
  have hDf_eq : ∀ q ∈ W, fz q + q.2.2 0 * jetPartialW f q + Φ 0 0 q * jetPartialP 0 f q = 0 :=
    fun q hq ↦ (jetTotalDerivZ_eq_decomp (hf q hq).differentiableAt).symm.trans (hDf q hq)
  have h2nd_symm : ∀ v₁ v₂ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ),
      fderiv ℂ (fun q ↦ (ContinuousLinearMap.apply ℂ ℂ v₂) (fderiv ℂ f q)) y v₁ =
        fderiv ℂ (fun q ↦ (ContinuousLinearMap.apply ℂ ℂ v₁) (fderiv ℂ f q)) y v₂ := by
    intro v₁ v₂
    have hd₂ : HasFDerivAt (fun q ↦ (ContinuousLinearMap.apply ℂ ℂ v₂) (fderiv ℂ f q))
        ((ContinuousLinearMap.apply ℂ ℂ v₂).comp (fderiv ℂ (fderiv ℂ f) y)) y :=
      ((ContinuousLinearMap.apply ℂ ℂ v₂).hasFDerivAt.comp y
        (hf y hy).fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hd₁ : HasFDerivAt (fun q ↦ (ContinuousLinearMap.apply ℂ ℂ v₁) (fderiv ℂ f q))
        ((ContinuousLinearMap.apply ℂ ℂ v₁).comp (fderiv ℂ (fderiv ℂ f) y)) y :=
      ((ContinuousLinearMap.apply ℂ ℂ v₁).hasFDerivAt.comp y
        (hf y hy).fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hd₂.fderiv, hd₁.fderiv]
    exact (hf y hy).contDiffAt.isSymmSndFDerivAt (n := 2) (by simp) v₁ v₂
  have hp_fd := hasFDerivAt_coordP0 y
  have hd_lhs := (((hfz_an y hy).differentiableAt.hasFDerivAt.add
    (hp_fd.mul (analyticAt_jetPartialW (hf y hy)).differentiableAt.hasFDerivAt)).add
    ((hΦ y hy).differentiableAt.hasFDerivAt.mul
      (analyticAt_jetPartialP 0 (hf y hy)).differentiableAt.hasFDerivAt)).congr_of_eventuallyEq
    (show (fun q ↦ fz q + q.2.2 0 * jetPartialW f q + Φ 0 0 q * jetPartialP 0 f q) =ᶠ[𝓝 y] _
      from Eventually.of_forall fun _ ↦ rfl)
  have hzero_fd : fderiv ℂ
      (fun q ↦ fz q + q.2.2 0 * jetPartialW f q + Φ 0 0 q * jetPartialP 0 f q) y = 0 := by
    have hev0 : (fun q ↦ fz q + q.2.2 0 * jetPartialW f q + Φ 0 0 q * jetPartialP 0 f q) =ᶠ[𝓝 y]
        fun _ ↦ 0 := Filter.eventually_of_mem (hW.mem_nhds hy) hDf_eq
    rw [hev0.fderiv_eq]; simp
  have heval_vp := ContinuousLinearMap.ext_iff.mp (hd_lhs.fderiv.symm.trans hzero_fd) vp
  have heval_vw := ContinuousLinearMap.ext_iff.mp (hd_lhs.fderiv.symm.trans hzero_fd) vw
  have hsymm_p : fderiv ℂ fz y vp = fderiv ℂ (jetPartialP 0 f) y vz := by
    refine (h2nd_symm vp vz).trans ?_
    rw [show (fun q ↦ (ContinuousLinearMap.apply ℂ ℂ vp) (fderiv ℂ f q)) = jetPartialP 0 f from
      funext fun q ↦ (jetPartialP_def 0 f q).symm]
  have hsymm_w : fderiv ℂ fz y vw = fderiv ℂ (jetPartialW f) y vz := h2nd_symm vw vz
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, zero_apply,
    vp, vw, Pi.single_eq_same, Pi.zero_apply, smul_eq_mul] at heval_vp heval_vw
  rw [hsymm_p] at heval_vp; rw [hsymm_w] at heval_vw
  constructor
  · rw [jetTotalDerivZ_eq_decomp (analyticAt_jetPartialP 0 (hf y hy)).differentiableAt,
      ← jetPartialP_comm_W (hf y hy)]
    change fderiv ℂ (jetPartialP 0 f) y vz + y.2.2 0 * jetPartialP 0 (jetPartialW f) y +
      Φ 0 0 y * jetPartialP 0 (jetPartialP 0 f) y = _
    simp only [jetPartialP_def] at heval_vp ⊢
    linear_combination heval_vp
  · rw [jetTotalDerivZ_eq_decomp (analyticAt_jetPartialW (hf y hy)).differentiableAt]
    change fderiv ℂ (jetPartialW f) y vz + y.2.2 0 * jetPartialW (jetPartialW f) y +
      Φ 0 0 y * jetPartialP 0 (jetPartialW f) y = _
    rw [jetPartialP_comm_W (hf y hy)]
    simp only [jetPartialW, jetPartialP_def] at heval_vw ⊢
    linear_combination heval_vw

private lemma sum_fin_11' (f : Fin (1 + 1) → ℂ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f

private lemma sum_fin_11 (f : Fin (1 + 1) → ℂ) :
    (∑ i, f i) = f (Fin.castSucc 0) + f (Fin.last 1) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]

/-- Exact Tresse polynomial identity `I₂(thomasJetPoly P_conn 0 0) = 6 * (C_{1,0,0} + C_{1,0,1} p)`
for any trace-free symmetric `P_conn` on `(Fin 1 → ℂ) × ℂ`. -/
private lemma tresse_invariant_eq_six_mul_projCotton
    {P_conn : Fin 2 → Fin 2 → Fin 2 → (Fin 1 → ℂ) × ℂ → ℂ}
    {Φ : Fin 1 → Fin 1 → (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ}
    {y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)}
    (hP_an : ∀ γ α β : Fin 2, ∀ᶠ q in 𝓝 (y.1, y.2.1), AnalyticAt ℂ (P_conn γ α β) q)
    (hP_symm : ∀ γ α β : Fin 2, P_conn γ α β = P_conn γ β α)
    (hP_tr : ∀ α : Fin 2, ∀ q, ∑ γ : Fin 2, P_conn γ α γ q = 0)
    (hΦ_nhd : ∀ᶠ q in 𝓝 y, Φ 0 0 q = thomasJetPoly P_conn 0 0 q) :
    let D := jetTotalDerivZ Φ 0
    let P_p := jetPartialP 0 (Φ 0 0)
    let P_pp := jetPartialP 0 P_p
    let P_w := jetPartialW (Φ 0 0)
    let P_pw := jetPartialW P_p
    let P_ww := jetPartialW P_w
    D (D P_pp) y - 4 * D P_pw y + 6 * P_ww y - 3 * P_w y * P_pp y -
        P_p y * D P_pp y + 4 * P_p y * P_pw y =
      6 * (projCotton P_conn 1 0 0 (y.1, y.2.1) +
        projCotton P_conn 1 0 1 (y.1, y.2.1) * y.2.2 0) := by
  intro D P_p P_pp P_w P_pw P_ww
  set zw₀ := (y.1, y.2.1)
  let K₀ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦ -P_conn 1 0 0 zw
  let K₁ : (Fin 1 → ℂ) × ℂ → ℂ := P_conn 0 0 0
  let K₂ : (Fin 1 → ℂ) × ℂ → ℂ := P_conn 0 0 1
  let K₃ : (Fin 1 → ℂ) × ℂ → ℂ := P_conn 0 1 1
  have htr0 : ∀ zw, P_conn 1 0 1 zw = -K₁ zw := fun zw ↦ by
    have h := hP_tr 0 zw; rw [Fin.sum_univ_two] at h; dsimp [K₁]; linear_combination h
  have htr1 : ∀ zw, P_conn 1 1 1 zw = -K₂ zw := fun zw ↦ by
    have h := hP_tr 1 zw; rw [Fin.sum_univ_two, hP_symm 0 1 0] at h
    dsimp [K₂]; linear_combination h
  -- Express `thomasJetPoly P_conn 0 0` in `(K₀, K₁, K₂, K₃)`.
  have hpoly_eq : ∀ q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ),
      thomasJetPoly P_conn 0 0 q =
        K₀ (q.1, q.2.1) + 3 * K₁ (q.1, q.2.1) * q.2.2 0 +
          3 * K₂ (q.1, q.2.1) * (q.2.2 0) ^ 2 + K₃ (q.1, q.2.1) * (q.2.2 0) ^ 3 := by
    intro q
    rw [thomasJetPoly_def]
    simp only [sum_fin_11, projNormalCovec_castSucc, projNormalCovec_last, projTangentVec_castSucc,
      projTangentVec_last, PaperLib.Geometry.CRHypersurface.kroneckerDelta_self]
    have hc0 : Fin.castSucc (0 : Fin 1) = (0 : Fin 2) := rfl
    have hc1 : Fin.last 1 = (1 : Fin 2) := rfl
    rw [hc0, hc1, hP_symm 0 1 0, hP_symm 1 1 0, htr0 (q.1, q.2.1), htr1 (q.1, q.2.1)]
    dsimp [K₀, K₁, K₂, K₃]; ring
  let πzw : ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)) →L[ℂ] ((Fin 1 → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).prod
      ((ContinuousLinearMap.fst ℂ ℂ (Fin 1 → ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))
  -- Helper lemmas for `jetPartialP 0`, `jetPartialW`, and `D` on polynomials `∑ c_r(zw) p^r`.
  have hzw_ev : ∀ᶠ q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) in 𝓝 y,
      (∀ γ α β : Fin 2, AnalyticAt ℂ (P_conn γ α β) (q.1, q.2.1)) ∧
      Φ 0 0 q = K₀ (q.1, q.2.1) + 3 * K₁ (q.1, q.2.1) * q.2.2 0 +
        3 * K₂ (q.1, q.2.1) * (q.2.2 0) ^ 2 + K₃ (q.1, q.2.1) * (q.2.2 0) ^ 3 := by
    have han_all := Filter.eventually_all.mpr fun γ ↦ Filter.eventually_all.mpr fun α ↦
      Filter.eventually_all.mpr fun β ↦ (πzw.continuous.tendsto y).eventually (hP_an γ α β)
    filter_upwards [han_all, hΦ_nhd] with q hq hΦq
    exact ⟨hq, hΦq.trans (hpoly_eq q)⟩
  obtain ⟨O_y, hO_sub, hO_open, hyO⟩ := _root_.mem_nhds_iff.mp hzw_ev
  have hK_an : ∀ q ∈ O_y,
      AnalyticAt ℂ K₀ (q.1, q.2.1) ∧ AnalyticAt ℂ K₁ (q.1, q.2.1) ∧
      AnalyticAt ℂ K₂ (q.1, q.2.1) ∧ AnalyticAt ℂ K₃ (q.1, q.2.1) := fun q hq ↦
    ⟨((hO_sub hq).1 1 0 0).neg, (hO_sub hq).1 0 0 0, (hO_sub hq).1 0 0 1, (hO_sub hq).1 0 1 1⟩
  have hcubic_derivs : ∀ {a₀ a₁ a₂ a₃ : (Fin 1 → ℂ) × ℂ → ℂ} {q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)},
      AnalyticAt ℂ a₀ (q.1, q.2.1) → AnalyticAt ℂ a₁ (q.1, q.2.1) →
      AnalyticAt ℂ a₂ (q.1, q.2.1) → AnalyticAt ℂ a₃ (q.1, q.2.1) →
      let F : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun r ↦
        a₀ (r.1, r.2.1) + a₁ (r.1, r.2.1) * r.2.2 0 + a₂ (r.1, r.2.1) * (r.2.2 0) ^ 2 +
          a₃ (r.1, r.2.1) * (r.2.2 0) ^ 3
      jetPartialP 0 F q =
        a₁ (q.1, q.2.1) + 2 * a₂ (q.1, q.2.1) * q.2.2 0 + 3 * a₃ (q.1, q.2.1) * (q.2.2 0) ^ 2 ∧
      jetPartialW F q =
        basePartial 1 a₀ (q.1, q.2.1) + basePartial 1 a₁ (q.1, q.2.1) * q.2.2 0 +
          basePartial 1 a₂ (q.1, q.2.1) * (q.2.2 0) ^ 2 +
          basePartial 1 a₃ (q.1, q.2.1) * (q.2.2 0) ^ 3 ∧
      D F q =
        (basePartial 0 a₀ (q.1, q.2.1) + q.2.2 0 * basePartial 1 a₀ (q.1, q.2.1)) +
          (basePartial 0 a₁ (q.1, q.2.1) + q.2.2 0 * basePartial 1 a₁ (q.1, q.2.1)) * q.2.2 0 +
          (basePartial 0 a₂ (q.1, q.2.1) + q.2.2 0 * basePartial 1 a₂ (q.1, q.2.1)) *
            (q.2.2 0) ^ 2 +
          (basePartial 0 a₃ (q.1, q.2.1) + q.2.2 0 * basePartial 1 a₃ (q.1, q.2.1)) *
            (q.2.2 0) ^ 3 +
          Φ 0 0 q * (a₁ (q.1, q.2.1) + 2 * a₂ (q.1, q.2.1) * q.2.2 0 +
            3 * a₃ (q.1, q.2.1) * (q.2.2 0) ^ 2) := by
    intro a₀ a₁ a₂ a₃ q ha0 ha1 ha2 ha3 F
    have hc : ∀ {a : (Fin 1 → ℂ) × ℂ → ℂ}, AnalyticAt ℂ a (q.1, q.2.1) →
        HasFDerivAt (fun r : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ a (r.1, r.2.1))
          ((fderiv ℂ a (q.1, q.2.1)).comp πzw) q := fun ha ↦
      (ha.differentiableAt.hasFDerivAt.comp q πzw.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hp := hasFDerivAt_coordP0 q
    have hdF := ((((hc ha0).add ((hc ha1).mul hp)).add ((hc ha2).mul (hp.pow 2))).add
      ((hc ha3).mul (hp.pow 3))).congr_of_eventuallyEq
      (show F =ᶠ[𝓝 q] _ from Eventually.of_forall fun _ ↦ rfl)
    have hπ_p : πzw (0, (0, Pi.single 0 1)) = 0 := rfl
    have hπ_w : πzw (0, (1, 0)) = (0, 1) := rfl
    have hπ_z : πzw (Pi.single 0 1, (0, 0)) = (Pi.single 0 1, 0) := rfl
    have hdir1 : Fin.lastCases ((0 : Fin 1 → ℂ), (1 : ℂ))
        (fun j : Fin 1 ↦ (Pi.single j 1, 0)) (1 : Fin (1 + 1)) = (0, 1) := Fin.lastCases_last
    have hdir0 : Fin.lastCases ((0 : Fin 1 → ℂ), (1 : ℂ))
        (fun j : Fin 1 ↦ (Pi.single j 1, 0)) (0 : Fin (1 + 1)) =
        (Pi.single 0 1, 0) := Fin.lastCases_castSucc 0
    have hdp_F : jetPartialP 0 F q =
        a₁ (q.1, q.2.1) + 2 * a₂ (q.1, q.2.1) * q.2.2 0 + 3 * a₃ (q.1, q.2.1) * (q.2.2 0) ^ 2 := by
      rw [jetPartialP_def, hdF.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hπ_p, map_zero,
        Pi.single_eq_same, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      dsimp; ring
    have hdw_F : jetPartialW F q =
        basePartial 1 a₀ (q.1, q.2.1) + basePartial 1 a₁ (q.1, q.2.1) * q.2.2 0 +
          basePartial 1 a₂ (q.1, q.2.1) * (q.2.2 0) ^ 2 +
          basePartial 1 a₃ (q.1, q.2.1) * (q.2.2 0) ^ 3 := by
      unfold jetPartialW
      rw [hdF.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hπ_w,
        Pi.zero_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, basePartial_def, hdir1]
      dsimp; ring
    refine ⟨hdp_F, hdw_F, ?_⟩
    change jetTotalDerivZ Φ 0 F q = _
    rw [jetTotalDerivZ_eq_decomp hdF.differentiableAt, hdp_F, hdw_F, hdF.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      hπ_z, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, basePartial_def,
      hdir0, hdir1]
    dsimp; ring
  have hcmul : ∀ {s₀ : (Fin 1 → ℂ) × ℂ} (c : ℂ) {K : (Fin 1 → ℂ) × ℂ → ℂ},
      AnalyticAt ℂ K s₀ → AnalyticAt ℂ (fun s ↦ c * K s) s₀ := by
    intro s₀ c K hK; exact analyticAt_const.mul hK
  have hc_bp : ∀ {s₀ : (Fin 1 → ℂ) × ℂ} (μ : Fin 2) (c : ℂ) {K : (Fin 1 → ℂ) × ℂ → ℂ},
      AnalyticAt ℂ K s₀ → basePartial μ (fun s ↦ c * K s) s₀ = c * basePartial μ K s₀ := by
    intro s₀ μ c K hK
    have hd := (hK.differentiableAt.hasFDerivAt.const_mul c).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    rw [basePartial_def, hd.fderiv, basePartial_def]; simp
  have hPp_O : ∀ q ∈ O_y, P_p q = 3 * K₁ (q.1, q.2.1) + 6 * K₂ (q.1, q.2.1) * q.2.2 0 +
      3 * K₃ (q.1, q.2.1) * (q.2.2 0) ^ 2 := fun q hq ↦ by
    obtain ⟨hk0, hk1, hk2, hk3⟩ := hK_an q hq; dsimp only [P_p]
    rw [(jetPartialP_eventuallyEq 0
      (Filter.eventually_of_mem (hO_open.mem_nhds hq) fun r hr ↦ (hO_sub hr).2)).self_of_nhds]
    exact (hcubic_derivs hk0 (hcmul 3 hk1) (hcmul 3 hk2) hk3).1.trans (by ring)
  have hPw_O : ∀ q ∈ O_y, P_w q =
      basePartial 1 K₀ (q.1, q.2.1) + (3 * basePartial 1 K₁ (q.1, q.2.1)) * q.2.2 0 +
        (3 * basePartial 1 K₂ (q.1, q.2.1)) * (q.2.2 0) ^ 2 +
        basePartial 1 K₃ (q.1, q.2.1) * (q.2.2 0) ^ 3 := fun q hq ↦ by
    obtain ⟨hk0, hk1, hk2, hk3⟩ := hK_an q hq
    have hev : Φ 0 0 =ᶠ[𝓝 q] _ :=
      Filter.eventually_of_mem (hO_open.mem_nhds hq) fun r hr ↦ (hO_sub hr).2
    dsimp only [P_w, jetPartialW]; rw [hev.fderiv_eq]
    have h := (hcubic_derivs hk0 (hcmul 3 hk1) (hcmul 3 hk2) hk3).2.1
    dsimp only [jetPartialW] at h; rw [h, hc_bp 1 3 hk1, hc_bp 1 3 hk2]
  have hPpp_O : ∀ q ∈ O_y, P_pp q = 6 * K₂ (q.1, q.2.1) + 6 * K₃ (q.1, q.2.1) * q.2.2 0 :=
    fun q hq ↦ by
      obtain ⟨_, hk1, hk2, hk3⟩ := hK_an q hq; dsimp only [P_pp]
      rw [(jetPartialP_eventuallyEq 0
        (Filter.eventually_of_mem (hO_open.mem_nhds hq) hPp_O)).self_of_nhds]
      have h := (hcubic_derivs (a₃ := fun _ ↦ 0) (hcmul 3 hk1) (hcmul 6 hk2) (hcmul 3 hk3)
        (analyticAt_const (v := (0 : ℂ)))).1
      simp only [zero_mul, add_zero] at h; rw [h]; ring
  have hPpw_O : ∀ q ∈ O_y, P_pw q =
      3 * basePartial 1 K₁ (q.1, q.2.1) + 6 * basePartial 1 K₂ (q.1, q.2.1) * q.2.2 0 +
        3 * basePartial 1 K₃ (q.1, q.2.1) * (q.2.2 0) ^ 2 := fun q hq ↦ by
    obtain ⟨_, hk1, hk2, hk3⟩ := hK_an q hq
    have hev : P_p =ᶠ[𝓝 q] _ := Filter.eventually_of_mem (hO_open.mem_nhds hq) hPp_O
    dsimp only [P_pw, jetPartialW]; rw [hev.fderiv_eq]
    have h := (hcubic_derivs (a₃ := fun _ ↦ 0) (hcmul 3 hk1) (hcmul 6 hk2) (hcmul 3 hk3)
      (analyticAt_const (v := (0 : ℂ)))).2.1
    dsimp only [jetPartialW] at h; simp only [zero_mul, add_zero, basePartial_const] at h
    rw [h, hc_bp 1 3 hk1, hc_bp 1 6 hk2, hc_bp 1 3 hk3]
  have hPww_y : P_ww y =
      basePartial 1 (basePartial 1 K₀) zw₀ + 3 * basePartial 1 (basePartial 1 K₁) zw₀ * y.2.2 0 +
        3 * basePartial 1 (basePartial 1 K₂) zw₀ * (y.2.2 0) ^ 2 +
        basePartial 1 (basePartial 1 K₃) zw₀ * (y.2.2 0) ^ 3 := by
    obtain ⟨hk0, hk1, hk2, hk3⟩ := hK_an y hyO
    have hev : P_w =ᶠ[𝓝 y] _ := Filter.eventually_of_mem (hO_open.mem_nhds hyO) hPw_O
    dsimp only [P_ww, jetPartialW]; rw [hev.fderiv_eq]
    have h := (hcubic_derivs (analyticAt_basePartial 1 hk0)
      (hcmul 3 (analyticAt_basePartial 1 hk1)) (hcmul 3 (analyticAt_basePartial 1 hk2))
      (analyticAt_basePartial 1 hk3)).2.1
    dsimp only [jetPartialW] at h
    rw [h, hc_bp 1 3 (analyticAt_basePartial 1 hk1), hc_bp 1 3 (analyticAt_basePartial 1 hk2)]
  have hDPpw_y : D P_pw y =
      (3 * basePartial 0 (basePartial 1 K₁) zw₀ +
          y.2.2 0 * (3 * basePartial 1 (basePartial 1 K₁) zw₀)) +
        (6 * basePartial 0 (basePartial 1 K₂) zw₀ +
          y.2.2 0 * (6 * basePartial 1 (basePartial 1 K₂) zw₀)) * y.2.2 0 +
        (3 * basePartial 0 (basePartial 1 K₃) zw₀ +
          y.2.2 0 * (3 * basePartial 1 (basePartial 1 K₃) zw₀)) * (y.2.2 0) ^ 2 +
        Φ 0 0 y * (6 * basePartial 1 K₂ zw₀ + 6 * basePartial 1 K₃ zw₀ * y.2.2 0) := by
    obtain ⟨_, hk1, hk2, hk3⟩ := hK_an y hyO
    have hev : P_pw =ᶠ[𝓝 y] _ := Filter.eventually_of_mem (hO_open.mem_nhds hyO) hPpw_O
    dsimp only [D]; rw [jetTotalDerivZ_def, hev.fderiv_eq, ← jetTotalDerivZ_def]
    have h := (hcubic_derivs (a₃ := fun _ ↦ 0) (hcmul 3 (analyticAt_basePartial 1 hk1))
      (hcmul 6 (analyticAt_basePartial 1 hk2)) (hcmul 3 (analyticAt_basePartial 1 hk3))
      (analyticAt_const (v := (0 : ℂ)))).2.2
    dsimp only [D] at h; simp only [zero_mul, add_zero, basePartial_const] at h
    rw [h, hc_bp 0 3 (analyticAt_basePartial 1 hk1), hc_bp 1 3 (analyticAt_basePartial 1 hk1),
      hc_bp 0 6 (analyticAt_basePartial 1 hk2), hc_bp 1 6 (analyticAt_basePartial 1 hk2),
      hc_bp 0 3 (analyticAt_basePartial 1 hk3), hc_bp 1 3 (analyticAt_basePartial 1 hk3)]; ring
  -- Define explicit coefficients `(b₀, b₁, b₂, b₃)` of `D P_pp` on `O_y`!
  let b₀ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦ 6 * basePartial 0 K₂ zw + 6 * K₀ zw * K₃ zw
  let b₁ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦
    6 * basePartial 1 K₂ zw + 6 * basePartial 0 K₃ zw + 18 * K₁ zw * K₃ zw
  let b₂ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦ 6 * basePartial 1 K₃ zw + 18 * K₂ zw * K₃ zw
  let b₃ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦ 6 * (K₃ zw) ^ 2
  have hDPpp_O : ∀ q ∈ O_y, D P_pp q =
      b₀ (q.1, q.2.1) + b₁ (q.1, q.2.1) * q.2.2 0 + b₂ (q.1, q.2.1) * (q.2.2 0) ^ 2 +
        b₃ (q.1, q.2.1) * (q.2.2 0) ^ 3 := by
    intro q hq; obtain ⟨_, _, hk2, hk3⟩ := hK_an q hq
    have hev : P_pp =ᶠ[𝓝 q] _ := Filter.eventually_of_mem (hO_open.mem_nhds hq) hPpp_O
    dsimp only [D]; rw [jetTotalDerivZ_def, hev.fderiv_eq, ← jetTotalDerivZ_def]
    have h := (hcubic_derivs (a₂ := fun _ ↦ 0) (a₃ := fun _ ↦ 0) (hcmul 6 hk2) (hcmul 6 hk3)
      (analyticAt_const (v := (0 : ℂ))) (analyticAt_const (v := (0 : ℂ)))).2.2
    dsimp only [D] at h; simp only [zero_mul, add_zero, basePartial_const] at h
    rw [h, hc_bp 0 6 hk2, hc_bp 1 6 hk2, hc_bp 0 6 hk3, hc_bp 1 6 hk3, (hO_sub hq).2]
    dsimp [b₀, b₁, b₂, b₃]; ring
  obtain ⟨hk0, hk1, hk2, hk3⟩ := hK_an y hyO
  have hb0_an : AnalyticAt ℂ b₀ zw₀ :=
    (analyticAt_const.mul (analyticAt_basePartial 0 hk2)).add
      ((analyticAt_const.mul hk0).mul hk3)
  have hb1_an : AnalyticAt ℂ b₁ zw₀ :=
    ((analyticAt_const.mul (analyticAt_basePartial 1 hk2)).add
      (analyticAt_const.mul (analyticAt_basePartial 0 hk3))).add
      ((analyticAt_const.mul hk1).mul hk3)
  have hb2_an : AnalyticAt ℂ b₂ zw₀ :=
    (analyticAt_const.mul (analyticAt_basePartial 1 hk3)).add
      ((analyticAt_const.mul hk2).mul hk3)
  have hb3_an : AnalyticAt ℂ b₃ zw₀ := analyticAt_const.mul (hk3.pow 2)
  have hD2Ppp_y : D (D P_pp) y =
      (basePartial 0 b₀ zw₀ + y.2.2 0 * basePartial 1 b₀ zw₀) +
        (basePartial 0 b₁ zw₀ + y.2.2 0 * basePartial 1 b₁ zw₀) * y.2.2 0 +
        (basePartial 0 b₂ zw₀ + y.2.2 0 * basePartial 1 b₂ zw₀) * (y.2.2 0) ^ 2 +
        (basePartial 0 b₃ zw₀ + y.2.2 0 * basePartial 1 b₃ zw₀) * (y.2.2 0) ^ 3 +
        Φ 0 0 y * (b₁ zw₀ + 2 * b₂ zw₀ * y.2.2 0 + 3 * b₃ zw₀ * (y.2.2 0) ^ 2) := by
    have hev : D P_pp =ᶠ[𝓝 y] _ := Filter.eventually_of_mem (hO_open.mem_nhds hyO) hDPpp_O
    conv_lhs => dsimp only [D]; rw [jetTotalDerivZ_def, hev.fderiv_eq, ← jetTotalDerivZ_def]
    exact (hcubic_derivs hb0_an hb1_an hb2_an hb3_an).2.2
  -- Expand `basePartial μ` on `b₀, b₁, b₂, b₃` AND on `projSchouten P_conn` at `zw₀`!
  have hbp_b : ∀ μ : Fin 2,
      basePartial μ b₀ zw₀ = 6 * basePartial μ (basePartial 0 K₂) zw₀ +
          6 * (basePartial μ K₀ zw₀ * K₃ zw₀ + K₀ zw₀ * basePartial μ K₃ zw₀) ∧
      basePartial μ b₁ zw₀ = 6 * basePartial μ (basePartial 1 K₂) zw₀ +
          6 * basePartial μ (basePartial 0 K₃) zw₀ +
          18 * (basePartial μ K₁ zw₀ * K₃ zw₀ + K₁ zw₀ * basePartial μ K₃ zw₀) ∧
      basePartial μ b₂ zw₀ = 6 * basePartial μ (basePartial 1 K₃) zw₀ +
          18 * (basePartial μ K₂ zw₀ * K₃ zw₀ + K₂ zw₀ * basePartial μ K₃ zw₀) ∧
      basePartial μ b₃ zw₀ = 12 * K₃ zw₀ * basePartial μ K₃ zw₀ := by
    intro μ
    let fd := fun {g : (Fin 1 → ℂ) × ℂ → ℂ} (hg : AnalyticAt ℂ g zw₀) ↦
      hg.differentiableAt.hasFDerivAt
    have hd0 := (((fd (analyticAt_basePartial 0 hk2)).const_mul (6 : ℂ)).add
      (((fd hk0).const_mul (6 : ℂ)).mul (fd hk3))).congr_of_eventuallyEq
      (show b₀ =ᶠ[𝓝 zw₀] _ from Eventually.of_forall fun _ ↦ rfl)
    have hd1 := ((((fd (analyticAt_basePartial 1 hk2)).const_mul (6 : ℂ)).add
      ((fd (analyticAt_basePartial 0 hk3)).const_mul (6 : ℂ))).add
      (((fd hk1).const_mul (18 : ℂ)).mul (fd hk3))).congr_of_eventuallyEq
      (show b₁ =ᶠ[𝓝 zw₀] _ from Eventually.of_forall fun _ ↦ rfl)
    have hd2 := (((fd (analyticAt_basePartial 1 hk3)).const_mul (6 : ℂ)).add
      (((fd hk2).const_mul (18 : ℂ)).mul (fd hk3))).congr_of_eventuallyEq
      (show b₂ =ᶠ[𝓝 zw₀] _ from Eventually.of_forall fun _ ↦ rfl)
    have hd3 := (((fd hk3).pow 2).const_mul (6 : ℂ)).congr_of_eventuallyEq
      (show b₃ =ᶠ[𝓝 zw₀] _ from Eventually.of_forall fun _ ↦ rfl)
    refine ⟨by rw [basePartial_def, hd0.fderiv]; simp [basePartial_def]; ring,
      by rw [basePartial_def, hd1.fderiv]; simp [basePartial_def]; ring,
      by rw [basePartial_def, hd2.fderiv]; simp [basePartial_def]; ring,
      by rw [basePartial_def, hd3.fderiv]; simp [basePartial_def, nsmul_eq_mul]; ring⟩
  let U₀₀ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦
    basePartial 1 K₀ zw - basePartial 0 K₁ zw + 2 * (K₁ zw) ^ 2 - 2 * K₀ zw * K₂ zw
  let U₀₁ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦
    -basePartial 0 K₂ zw + basePartial 1 K₁ zw + K₁ zw * K₂ zw - K₀ zw * K₃ zw
  let U₁₁ : (Fin 1 → ℂ) × ℂ → ℂ := fun zw ↦
    basePartial 1 K₂ zw - basePartial 0 K₃ zw + 2 * (K₂ zw) ^ 2 - 2 * K₁ zw * K₃ zw
  have hΥ_ev : projSchouten P_conn 0 0 =ᶠ[𝓝 zw₀] U₀₀ ∧ projSchouten P_conn 1 0 =ᶠ[𝓝 zw₀] U₀₁ ∧
      projSchouten P_conn 0 1 =ᶠ[𝓝 zw₀] U₀₁ ∧ projSchouten P_conn 1 1 =ᶠ[𝓝 zw₀] U₁₁ := by
    have hP_nhd := Filter.eventually_all.mpr fun γ ↦ Filter.eventually_all.mpr fun α ↦
      Filter.eventually_all.mpr fun β ↦ hP_an γ α β
    have hexp_Υ : ∀ α β : Fin 2, ∀ q, projSchouten P_conn α β q =
        -(projRiemann P_conn 0 β 0 α q + projRiemann P_conn 1 β 1 α q) :=
      fun α β q ↦ by rw [projSchouten_def, sum_fin_11', Nat.cast_one, div_one]
    have hbp_neg : ∀ (μ : Fin 2) {F : (Fin 1 → ℂ) × ℂ → ℂ} {q},
        AnalyticAt ℂ F q → basePartial μ (fun s ↦ -F s) q = -basePartial μ F q := by
      intro μ F q hF
      have hd := hF.differentiableAt.hasFDerivAt.neg.congr_of_eventuallyEq
        (show (fun s ↦ -F s) =ᶠ[𝓝 q] _ from Eventually.of_forall fun _ ↦ rfl)
      rw [basePartial_def, hd.fderiv]; simp [basePartial_def]
    have h100 : P_conn 1 0 0 = fun s ↦ -K₀ s := funext fun s ↦ by dsimp [K₀]; ring
    have h101 : P_conn 1 0 1 = fun s ↦ -K₁ s := funext htr0
    have h110 : P_conn 1 1 0 = fun s ↦ -K₁ s :=
      funext fun s ↦ (congr_fun (hP_symm 1 1 0) s).trans (htr0 s)
    have h111 : P_conn 1 1 1 = fun s ↦ -K₂ s := funext htr1
    have h00 : projSchouten P_conn 0 0 =ᶠ[𝓝 zw₀] U₀₀ := hP_nhd.mono fun q hq ↦ by
      have hk0_q : AnalyticAt ℂ K₀ q := (hq 1 0 0).neg.congr (Eventually.of_forall fun _ ↦ rfl)
      rw [hexp_Υ 0 0 q, projRiemann_def, projRiemann_def]
      simp only [sum_fin_11']
      rw [hP_symm 0 1 0, h100, h101, h110, htr1 q, hbp_neg 1 hk0_q, hbp_neg 0 (hq 0 0 0)]
      dsimp [U₀₀, K₀, K₁, K₂]; ring
    have h10 : projSchouten P_conn 1 0 =ᶠ[𝓝 zw₀] U₀₁ := hP_nhd.mono fun q hq ↦ by
      rw [hexp_Υ 1 0 q, projRiemann_def, projRiemann_def]
      simp only [sum_fin_11']
      rw [hP_symm 0 1 0, h100, h110, htr1 q, hbp_neg 1 (hq 0 0 0)]
      dsimp [U₀₁, K₀, K₁, K₂, K₃]; ring
    have h01 : projSchouten P_conn 0 1 =ᶠ[𝓝 zw₀] U₀₁ := by
      filter_upwards [hP_nhd, h10] with q hq hq10
      rw [projSchouten_symm hq hP_symm (fun a ↦ Eventually.of_forall (hP_tr a)) 0 1, hq10]
    have h11 : projSchouten P_conn 1 1 =ᶠ[𝓝 zw₀] U₁₁ := hP_nhd.mono fun q hq ↦ by
      rw [hexp_Υ 1 1 q, projRiemann_def, projRiemann_def]
      simp only [sum_fin_11']
      rw [hP_symm 0 1 0, h101, h110, h111]
      dsimp [U₁₁, K₁, K₂, K₃]; ring
    exact ⟨h00, h10, h01, h11⟩
  let fd0 := fun {g : (Fin 1 → ℂ) × ℂ → ℂ} (hg : AnalyticAt ℂ g zw₀) ↦
    hg.differentiableAt.hasFDerivAt
  have hd_U00 : basePartial 1 (projSchouten P_conn 0 0) zw₀ =
      basePartial 1 (basePartial 1 K₀) zw₀ - basePartial 1 (basePartial 0 K₁) zw₀ +
        4 * K₁ zw₀ * basePartial 1 K₁ zw₀ -
        2 * (basePartial 1 K₀ zw₀ * K₂ zw₀ + K₀ zw₀ * basePartial 1 K₂ zw₀) := by
    have hd := ((((fd0 (analyticAt_basePartial 1 hk0)).sub (fd0 (analyticAt_basePartial 0 hk1))).add
      (((fd0 hk1).pow 2).const_mul (2 : ℂ))).sub (((fd0 hk0).const_mul (2 : ℂ)).mul
        (fd0 hk2))).congr_of_eventuallyEq
      (show U₀₀ =ᶠ[𝓝 zw₀] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [(basePartial_eventuallyEq 1 hΥ_ev.1).self_of_nhds, basePartial_def, hd.fderiv]
    simp [basePartial_def, nsmul_eq_mul]; ring
  have hd_U01 : ∀ μ : Fin 2, basePartial μ U₀₁ zw₀ =
      -basePartial μ (basePartial 0 K₂) zw₀ + basePartial μ (basePartial 1 K₁) zw₀ +
        (basePartial μ K₁ zw₀ * K₂ zw₀ + K₁ zw₀ * basePartial μ K₂ zw₀) -
        (basePartial μ K₀ zw₀ * K₃ zw₀ + K₀ zw₀ * basePartial μ K₃ zw₀) := fun μ ↦ by
    have hd := ((((fd0 (analyticAt_basePartial 0 hk2)).neg.add
      (fd0 (analyticAt_basePartial 1 hk1))).add
      ((fd0 hk1).mul (fd0 hk2))).sub ((fd0 hk0).mul (fd0 hk3))).congr_of_eventuallyEq
      (show U₀₁ =ᶠ[𝓝 zw₀] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [basePartial_def, hd.fderiv]; simp [basePartial_def]; ring
  have hd0_U01 : basePartial 0 (projSchouten P_conn 1 0) zw₀ = _ :=
    (basePartial_eventuallyEq 0 hΥ_ev.2.1).self_of_nhds.trans (hd_U01 0)
  have hd1_U01 : basePartial 1 (projSchouten P_conn 0 1) zw₀ = _ :=
    (basePartial_eventuallyEq 1 hΥ_ev.2.2.1).self_of_nhds.trans (hd_U01 1)
  have hd0_U11 : basePartial 0 (projSchouten P_conn 1 1) zw₀ =
      basePartial 0 (basePartial 1 K₂) zw₀ - basePartial 0 (basePartial 0 K₃) zw₀ +
        4 * K₂ zw₀ * basePartial 0 K₂ zw₀ -
        2 * (basePartial 0 K₁ zw₀ * K₃ zw₀ + K₁ zw₀ * basePartial 0 K₃ zw₀) := by
    have hd := ((((fd0 (analyticAt_basePartial 1 hk2)).sub
      (fd0 (analyticAt_basePartial 0 hk3))).add (((fd0 hk2).pow 2).const_mul (2 : ℂ))).sub
      (((fd0 hk1).const_mul (2 : ℂ)).mul (fd0 hk3))).congr_of_eventuallyEq
      (show U₁₁ =ᶠ[𝓝 zw₀] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [(basePartial_eventuallyEq 0 hΥ_ev.2.2.2).self_of_nhds, basePartial_def, hd.fderiv]
    simp [basePartial_def, nsmul_eq_mul]; ring
  -- Assemble and commute all mixed `basePartial` derivatives!
  rw [hD2Ppp_y, hDPpw_y, hPww_y, hPp_O y hyO, hPpp_O y hyO, hPw_O y hyO, hPpw_O y hyO,
    hDPpp_O y hyO, (hO_sub hyO).2,
    (hbp_b 0).1, (hbp_b 0).2.1, (hbp_b 0).2.2.1, (hbp_b 0).2.2.2,
    (hbp_b 1).1, (hbp_b 1).2.1, (hbp_b 1).2.2.1, (hbp_b 1).2.2.2,
    projCotton_def, projCotton_def]
  simp only [sum_fin_11', hd_U00, hd0_U01, hd1_U01, hd0_U11,
    hΥ_ev.1.self_of_nhds, hΥ_ev.2.1.self_of_nhds, hΥ_ev.2.2.1.self_of_nhds,
    hΥ_ev.2.2.2.self_of_nhds]
  have h100_v : P_conn 1 0 0 zw₀ = -K₀ zw₀ := by dsimp [K₀]; ring
  have h110_v : P_conn 1 1 0 zw₀ = -K₁ zw₀ := by rw [hP_symm 1 1 0]; exact htr0 zw₀
  rw [hP_symm 0 1 0, h100_v, htr0 zw₀, h110_v, htr1 zw₀,
    basePartial_comm hk1 1 0, basePartial_comm hk2 1 0, basePartial_comm hk3 1 0]
  dsimp [U₀₀, U₀₁, U₁₁, b₀, b₁, b₂, b₃, K₀, K₁, K₂, K₃, zw₀]
  ring

/-- **Main `n = 1` duality theorem (`projCotton =ᶠ[𝓝 0] 0`).** If `Θ₂ : ℂ × ℂ × ℂ → ℂ` satisfies
`Θ₂ 0 = 0`, `AnalyticAt ℂ Θ₂ 0`, `IsRealGraphingFunC2At Θ₂ 0`, `IsLeviNondegenerateC2At Θ₂ 0`,
and `IsSegreSphericalAt Θ₂ 0`, then the normal Thomas projective connection `P_conn` of its Segre
2-jet system satisfies `projCotton P_conn δ α β =ᶠ[𝓝 0] 0` for all `δ, α, β : Fin 2`. -/
theorem projCotton_eventuallyEq_zero_of_isSegreSphericalAt
    {Θ₂ : ℂ × ℂ × ℂ → ℂ}
    {eJ : OpenPartialHomeomorph ((Fin 1 → ℂ) × (Fin 2 → ℂ))
      ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ))}
    {P_conn : Fin 2 → Fin 2 → Fin 2 → (Fin 1 → ℂ) × ℂ → ℂ}
    (hΘ₂0 : Θ₂ 0 = 0) (hΘ₂ : AnalyticAt ℂ Θ₂ 0)
    (hreal₂ : TauCeti.IsRealGraphingFunC2At Θ₂ 0)
    (hlevi₂ : TauCeti.IsLeviNondegenerateC2At Θ₂ 0)
    (hsph₂ : PaperLib.Geometry.CRHypersurface.IsSegreSphericalAt Θ₂ 0)
    (heJ_coe : (eJ : _ → _) = segreJetMap 1 (Θ₂ ∘ TauCeti.equivFinOneGraphArg))
    (h0_src : (0 : (Fin 1 → ℂ) × (Fin 2 → ℂ)) ∈ eJ.source)
    (hsrc : ∀ x ∈ eJ.source,
      AnalyticAt ℂ (Θ₂ ∘ TauCeti.equivFinOneGraphArg) x ∧
        TauCeti.IsLeviNondegenerateCn1At 1 (Θ₂ ∘ TauCeti.equivFinOneGraphArg) x)
    (heJ_symm_an : AnalyticOnNhd ℂ eJ.symm eJ.target)
    (hP_an : ∀ γ α β : Fin 2, AnalyticAt ℂ (P_conn γ α β) 0)
    (hP_symm : ∀ γ α β : Fin 2, P_conn γ α β = P_conn γ β α)
    (hP_tr : ∀ α : Fin 2, ∀ zw, ∑ γ : Fin 2, P_conn γ α γ zw = 0)
    (hΦ_eq : ∀ a b : Fin 1,
      (fun y ↦ TauCeti.partialDerivZCn1 a
        (TauCeti.partialDerivZCn1 b (Θ₂ ∘ TauCeti.equivFinOneGraphArg)) (eJ.symm y))
        =ᶠ[𝓝 (eJ 0)] thomasJetPoly P_conn a b) :
    ∀ δ α β : Fin 2, projCotton P_conn δ α β =ᶠ[𝓝 0] 0 := by
  let Θ := Θ₂ ∘ TauCeti.equivFinOneGraphArg
  let Θb := TauCeti.conjGraphingFunC2 Θ₂
  let Φ : Fin 1 → Fin 1 → (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ :=
    fun a b y ↦ TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) (eJ.symm y)
  obtain ⟨hΘb_an, hlevi_b, hsph_b⟩ := isSegreSphericalAt_conjGraphingFunC2 hΘ₂ hlevi₂ hsph₂
  have hy₀_tgt : eJ 0 ∈ eJ.target := eJ.map_source h0_src
  have hsymm_y₀ : eJ.symm (eJ 0) = 0 := eJ.left_inv h0_src
  have heJ0_zw : ((eJ 0).1, (eJ 0).2.1) = 0 := by
    rw [heJ_coe, segreJetMap_def]; change (0, Θ₂ (TauCeti.equivFinOneGraphArg 0)) = 0
    rw [map_zero, hΘ₂0]; rfl
  let u : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun y ↦ (eJ.symm y).2 0
  let v : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun y ↦ (eJ.symm y).2 1
  let x_bar : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ × ℂ × ℂ := fun y ↦ (u y, y.1 0, y.2.1)
  have hxbar_0 : x_bar (eJ 0) = 0 := by
    dsimp [x_bar, u]; rw [hsymm_y₀]
    have h12 := congr_arg Prod.snd heJ0_zw
    have h11 := congr_fun (congr_arg Prod.fst heJ0_zw) 0
    exact Prod.ext rfl (Prod.ext h11 h12)
  have hu_an : AnalyticOnNhd ℂ u eJ.target := fun y hy ↦
    (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (Fin 2 → ℂ))).analyticAt _).comp (heJ_symm_an y hy)
  have hv_an : AnalyticOnNhd ℂ v eJ.target := fun y hy ↦
    (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (Fin 2 → ℂ))).analyticAt _).comp (heJ_symm_an y hy)
  -- Step 1: Show `D_z u = 0` and `D_z v = 0` on `eJ.target`, and `u_p(eJ 0) ≠ 0`, `Θb_w(0) ≠ 0`.
  have hDu_Dv : ∀ y ∈ eJ.target,
      jetTotalDerivZ Φ 0 u y = 0 ∧ jetTotalDerivZ Φ 0 v y = 0 := by
    intro y hy
    let x := eJ.symm y
    have hx_src : x ∈ eJ.source := eJ.map_target hy
    have hΘx : AnalyticAt ℂ Θ x := (hsrc x hx_src).1
    have hy_eq : segreJetMap 1 Θ x = y := by rw [← heJ_coe, eJ.right_inv hy]
    have hd_J : HasFDerivAt (segreJetMap 1 Θ)
        ((ContinuousLinearMap.fst ℂ _ _).prod
          ((fderiv ℂ Θ x).prod
            (ContinuousLinearMap.pi fun m ↦ fderiv ℂ (TauCeti.partialDerivZCn1 m Θ) x))) x :=
      ((hasFDerivAt_fst (𝕜 := ℂ) (E := Fin 1 → ℂ) (F := Fin 2 → ℂ)).prodMk
        (hΘx.differentiableAt.hasFDerivAt.prodMk
          (hasFDerivAt_pi.mpr fun m ↦
            (TauCeti.analyticAt_partialDerivZCn1 hΘx m).differentiableAt.hasFDerivAt)))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ segreJetMap_def 1 Θ r)
    have hvec_eq : ((ContinuousLinearMap.fst ℂ _ _).prod
        ((fderiv ℂ Θ x).prod
          (ContinuousLinearMap.pi fun m ↦ fderiv ℂ (TauCeti.partialDerivZCn1 m Θ) x)))
        (TauCeti.dirZCn1 0) = (Pi.single 0 1, (y.2.2 0, fun m ↦ Φ 0 m y)) := by
      refine Prod.ext (by simp [TauCeti.dirZCn1_def]) (Prod.ext ?_ (funext fun m ↦ ?_))
      · simp only [ContinuousLinearMap.prod_apply]
        rw [← TauCeti.dirDeriv_def, ← TauCeti.partialDerivZCn1_def, ← hy_eq, segreJetMap_def]
      · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
        rw [← TauCeti.dirDeriv_def, ← TauCeti.partialDerivZCn1_def]
    have hzero_coord : ∀ μ : Fin 2,
        jetTotalDerivZ Φ 0 (fun q ↦ (eJ.symm q).2 μ) y = 0 := fun μ ↦ by
      have hg_an : AnalyticAt ℂ (fun q : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ (eJ.symm q).2 μ) y :=
        (((ContinuousLinearMap.proj (R := ℂ) μ).comp
          (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (Fin 2 → ℂ))).analyticAt _).comp (heJ_symm_an y hy)
      have hg_fd0 : HasFDerivAt (fun q ↦ (eJ.symm q).2 μ)
          (fderiv ℂ (fun q ↦ (eJ.symm q).2 μ) y) (segreJetMap 1 Θ x) := by
        rw [hy_eq]; exact hg_an.differentiableAt.hasFDerivAt
      have hd_c := hg_fd0.comp x hd_J
      have hev_c : ((fun q ↦ (eJ.symm q).2 μ) ∘ segreJetMap 1 Θ) =ᶠ[𝓝 x] fun r ↦ r.2 μ := by
        filter_upwards [eJ.open_source.mem_nhds hx_src] with r hr
        change (eJ.symm (segreJetMap 1 Θ r)).2 μ = r.2 μ
        rw [← heJ_coe, eJ.left_inv hr]
      have h1 := TauCeti.dirDeriv_of_hasFDerivAt hd_c (TauCeti.dirZCn1 0)
      rw [TauCeti.dirDeriv_eventuallyEq_eq hev_c, TauCeti.dirDeriv_snd_apply_cn1,
        TauCeti.dirZCn1_snd] at h1
      rw [jetTotalDerivZ_def, ← hvec_eq]; exact h1.symm
    exact ⟨hzero_coord 0, hzero_coord 1⟩
  have hΘbw_0_mul : TauCeti.partialDerivC3 0 0 1 Θb 0 * TauCeti.partialDerivC3 0 0 1 Θ₂ 0 = 1 := by
    have hreal_ev := TauCeti.isRealGraphingFunC2At_iff.mp hreal₂
    let lw : ℂ →L[ℂ] ℂ × ℂ × ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight TauCeti.dirWBar
    let γw : ℂ → ℂ × ℂ × ℂ := fun t ↦ (0, 0, t)
    have hd_γ : HasDerivAt γw TauCeti.dirWBar 0 := by
      have h1 : HasDerivAt lw TauCeti.dirWBar 0 := by simpa [lw] using lw.hasDerivAt (x := 0)
      exact h1.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [lw, γw, TauCeti.dirWBar_def])
    have hd_Θ : HasDerivAt (Θ₂ ∘ γw) (TauCeti.partialDerivC3 0 0 1 Θ₂ 0) 0 := by
      have hf0 : HasFDerivAt Θ₂ (fderiv ℂ Θ₂ 0) (γw 0) := hΘ₂.differentiableAt.hasFDerivAt
      exact (hf0.comp_hasDerivAt 0 hd_γ).congr_deriv
        (by rw [TauCeti.partialDerivC3_zero_zero_one_eq, TauCeti.dirDeriv_def])
    let γΘ : ℂ → ℂ × ℂ × ℂ := fun t ↦ (0, 0, Θ₂ (γw t))
    have hd_arg : HasDerivAt γΘ (TauCeti.partialDerivC3 0 0 1 Θ₂ 0 • TauCeti.dirWBar) 0 :=
      ((lw.hasFDerivAt.comp_hasDerivAt 0 hd_Θ).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [lw, γΘ, TauCeti.dirWBar_def])).congr_deriv
        (by simp [lw])
    have hd_comp : HasDerivAt (Θb ∘ γΘ)
        (TauCeti.partialDerivC3 0 0 1 Θb 0 * TauCeti.partialDerivC3 0 0 1 Θ₂ 0) 0 := by
      have hf0 : HasFDerivAt Θb (fderiv ℂ Θb 0) (γΘ 0) := by
        have h0_arg : γΘ 0 = 0 := by dsimp [γΘ, γw]; exact Prod.ext rfl (Prod.ext rfl hΘ₂0)
        rw [h0_arg]; exact hΘb_an.differentiableAt.hasFDerivAt
      refine (hf0.comp_hasDerivAt 0 hd_arg).congr_deriv ?_
      simp only [map_smul, smul_eq_mul, mul_comm, TauCeti.partialDerivC3_zero_zero_one_eq,
        TauCeti.dirDeriv_def]
    have hev_id : (Θb ∘ γΘ) =ᶠ[𝓝 0] id := (hd_γ.continuousAt.tendsto).eventually hreal_ev
    exact hd_comp.unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hev_id)
  have hΘbw_0_ne : TauCeti.partialDerivC3 0 0 1 Θb 0 ≠ 0 := left_ne_zero_of_mul_eq_one hΘbw_0_mul
  have hΘ2w_0_ne : TauCeti.partialDerivC3 0 0 1 Θ₂ 0 ≠ 0 := right_ne_zero_of_mul_eq_one hΘbw_0_mul
  have hup_y0_ne : jetPartialP 0 u (eJ 0) ≠ 0 := by
    let F_u : (Fin 1 → ℂ) × (Fin 2 → ℂ) → ℂ := fun x ↦ x.2 0
    have hFu_an : AnalyticAt ℂ F_u (eJ.symm (eJ 0)) :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (Fin 2 → ℂ))).analyticAt _
    have heq := (segreCofactorDerivCn1_eq_jetPartialP heJ_coe hsrc heJ_symm_an hy₀_tgt hFu_an
      0).symm
    have hFu_eq : F_u = (fun q : ℂ × ℂ × ℂ ↦ q.2.1) ∘ TauCeti.equivFinOneGraphArg := rfl
    rw [show F_u ∘ eJ.symm = u from rfl] at heq
    rw [heq, hsymm_y₀, hFu_eq,
      PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1_one_comp_equivFinOneGraphArg,
      map_zero, PaperLib.Geometry.CRHypersurface.segreDerivC2_def]
    simp only [TauCeti.partialDerivC3_zero_one_zero_eq, TauCeti.partialDerivC3_zero_zero_one_eq,
      TauCeti.dirDeriv_snd_fst_c3, TauCeti.dirZBar_def, TauCeti.dirWBar_def,
      mul_one, mul_zero, add_zero]
    exact div_ne_zero (neg_ne_zero.mpr hΘ2w_0_ne) (TauCeti.isLeviNondegenerateC2At_iff.mp hlevi₂)
  -- Step 2: Relate `v`, `q = v_p / u_p`, `Ψ₀`, and `(1 / D_z q) D_z` to `Θb` near `eJ 0`.
  have hv_eq_Θb : v =ᶠ[𝓝 (eJ 0)] fun y ↦ Θb (x_bar y) := by
    have hlim_symm : Tendsto (TauCeti.equivFinOneGraphArg ∘ eJ.symm) (𝓝 (eJ 0)) (𝓝 0) := by
      have hc_symm : ContinuousAt (TauCeti.equivFinOneGraphArg ∘ eJ.symm) (eJ 0) :=
        TauCeti.equivFinOneGraphArg.continuous.continuousAt.comp
          (heJ_symm_an (eJ 0) hy₀_tgt).continuousAt
      have h0_pt : (TauCeti.equivFinOneGraphArg ∘ eJ.symm) (eJ 0) = 0 := by simp [hsymm_y₀]
      have h := hc_symm.tendsto; rwa [h0_pt] at h
    filter_upwards [eJ.open_target.mem_nhds hy₀_tgt,
      hlim_symm.eventually (TauCeti.isRealGraphingFunC2At_iff.mp hreal₂)]
      with y hy hreal_y
    have hright : segreJetMap 1 Θ (eJ.symm y) = y := by rw [← heJ_coe, eJ.right_inv hy]
    rw [segreJetMap_def] at hright
    have hy1 : (eJ.symm y).1 0 = y.1 0 := congr_fun (congr_arg Prod.fst hright) 0
    have hyw : Θ₂ (TauCeti.equivFinOneGraphArg (eJ.symm y)) = y.2.1 :=
      congr_arg (Prod.fst ∘ Prod.snd) hright
    rw [TauCeti.equivFinOneGraphArg_apply] at hyw
    dsimp only [Function.comp_apply] at hreal_y
    rw [TauCeti.equivFinOneGraphArg_apply] at hreal_y
    dsimp only at hreal_y
    rw [hyw, hy1] at hreal_y
    exact hreal_y.symm
  let q_slope : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ :=
    fun y ↦ jetPartialP 0 v y / jetPartialP 0 u y
  let Ψ₀ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ :=
    fun y ↦ (jetPartialP 0 u y * jetPartialP 0 (jetPartialP 0 v) y -
      jetPartialP 0 v y * jetPartialP 0 (jetPartialP 0 u) y) / (jetPartialP 0 u y) ^ 3
  have hxbar_an : ∀ y ∈ eJ.target, AnalyticAt ℂ x_bar y := fun y hy ↦
    (hu_an y hy).prod ((((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℂ _ _)).analyticAt y).prod
      (((ContinuousLinearMap.fst ℂ ℂ (Fin 1 → ℂ)).comp
        (ContinuousLinearMap.snd ℂ _ _)).analyticAt y))
  have hd_xb : ∀ {y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)}, y ∈ eJ.target → HasFDerivAt x_bar
      ((fderiv ℂ u y).prod ((((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℂ _ _))).prod ((ContinuousLinearMap.fst ℂ ℂ (Fin 1 → ℂ)).comp
          (ContinuousLinearMap.snd ℂ _ _)))) y := fun {y} hy ↦ by
    let L1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).comp
      (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) (ℂ × (Fin 1 → ℂ)))
    let L2 := (ContinuousLinearMap.fst ℂ ℂ (Fin 1 → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (ℂ × (Fin 1 → ℂ)))
    exact ((hu_an y hy).differentiableAt.hasFDerivAt.prodMk
      ((L1.hasFDerivAt (x := y)).prodMk (L2.hasFDerivAt (x := y)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hxbar_dp : ∀ {G : ℂ × ℂ × ℂ → ℂ} {y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)},
      y ∈ eJ.target → AnalyticAt ℂ G (x_bar y) →
      jetPartialP 0 (G ∘ x_bar) y =
        TauCeti.partialDerivC3 1 0 0 G (x_bar y) * jetPartialP 0 u y := fun {G y} hy hGx ↦ by
    rw [jetPartialP_def, (hGx.differentiableAt.hasFDerivAt.comp y (hd_xb hy)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      Pi.zero_apply, ← jetPartialP_def]
    have hv_eq : ((jetPartialP 0 u y, (0 : ℂ), (0 : ℂ)) : ℂ × ℂ × ℂ) =
        jetPartialP 0 u y • TauCeti.dirZ := by rw [TauCeti.dirZ_def]; simp
    rw [hv_eq, map_smul, smul_eq_mul, mul_comm, TauCeti.partialDerivC3_one_zero_zero_eq,
      TauCeti.dirDeriv_def]
  have hxbar_Dz : ∀ {G : ℂ × ℂ × ℂ → ℂ} {y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ)},
      y ∈ eJ.target → AnalyticAt ℂ G (x_bar y) →
      jetTotalDerivZ Φ 0 (G ∘ x_bar) y = TauCeti.partialDerivC3 0 1 0 G (x_bar y) +
        y.2.2 0 * TauCeti.partialDerivC3 0 0 1 G (x_bar y) := fun {G y} hy hGx ↦ by
    rw [jetTotalDerivZ_def, (hGx.differentiableAt.hasFDerivAt.comp y (hd_xb hy)).fderiv]
    have hDu0 := (hDu_Dv y hy).1; rw [jetTotalDerivZ_def] at hDu0
    change fderiv ℂ G (x_bar y) (fderiv ℂ u y (Pi.single 0 1, (y.2.2 0, fun m ↦ Φ 0 m y)),
        1, y.2.2 0) = _
    rw [hDu0, show ((0 : ℂ), (1 : ℂ), y.2.2 0) = TauCeti.dirZBar + y.2.2 0 • TauCeti.dirWBar
        by rw [TauCeti.dirZBar_def, TauCeti.dirWBar_def]; simp,
      map_add, map_smul, smul_eq_mul, TauCeti.partialDerivC3_zero_one_zero_eq,
      TauCeti.partialDerivC3_zero_zero_one_eq, TauCeti.dirDeriv_def, TauCeti.dirDeriv_def]
  -- Deduce `q_slope =ᶠ (∂_1 Θb) ∘ x_bar`, `Ψ₀ =ᶠ (∂_1^2 Θb) ∘ x_bar`, and `D_z(G ∘ x_bar) / D_z q =
  -- (segreDerivC2 Θb G) ∘ x_bar` near `eJ 0`!
  have hlim_xbar : Tendsto x_bar (𝓝 (eJ 0)) (𝓝 0) := by
    have hxbar_cont : ContinuousAt x_bar (eJ 0) := (hxbar_an (eJ 0) hy₀_tgt).continuousAt
    have h := hxbar_cont.tendsto; rwa [hxbar_0] at h
  have hup_ne_ev : ∀ᶠ y in 𝓝 (eJ 0), jetPartialP 0 u y ≠ 0 :=
    (analyticAt_jetPartialP 0 (hu_an (eJ 0) hy₀_tgt)).continuousAt.eventually_ne hup_y0_ne
  have hΘb_nhd_ev : ∀ᶠ y in 𝓝 (eJ 0),
      AnalyticAt ℂ Θb (x_bar y) ∧ TauCeti.IsLeviNondegenerateC2At Θb (x_bar y) ∧
      TauCeti.partialDerivC3 0 0 1 Θb (x_bar y) ≠ 0 :=
    hlim_xbar.eventually
      (hΘb_an.eventually_analyticAt.and
        ((TauCeti.eventually_isLeviNondegenerateC2At hΘb_an hlevi_b).and
          ((TauCeti.analyticAt_partialDerivC3 hΘb_an 0 0 1).continuousAt.eventually_ne hΘbw_0_ne)))
  have hq_eq_ev : q_slope =ᶠ[𝓝 (eJ 0)] fun y ↦ TauCeti.partialDerivC3 1 0 0 Θb (x_bar y) := by
    filter_upwards [eJ.open_target.mem_nhds hy₀_tgt, hup_ne_ev, hΘb_nhd_ev,
      jetPartialP_eventuallyEq 0 hv_eq_Θb] with y hy hup_ne ⟨hΘby, _, _⟩ hvp
    dsimp [q_slope]; rw [hvp]
    change jetPartialP 0 (Θb ∘ x_bar) y / jetPartialP 0 u y = _
    rw [hxbar_dp hy hΘby, mul_div_cancel_right₀ _ hup_ne]
  have hΨ₀_eq_ev : Ψ₀ =ᶠ[𝓝 (eJ 0)] fun y ↦ TauCeti.partialDerivC3 2 0 0 Θb (x_bar y) := by
    have hq_div : ∀ᶠ y in 𝓝 (eJ 0), jetPartialP 0 q_slope y =
        (jetPartialP 0 u y * jetPartialP 0 (jetPartialP 0 v) y -
          jetPartialP 0 v y * jetPartialP 0 (jetPartialP 0 u) y) / (jetPartialP 0 u y) ^ 2 := by
      filter_upwards [eJ.open_target.mem_nhds hy₀_tgt, hup_ne_ev] with y hy hup_ne
      rw [jetPartialP_def, show q_slope = _ from rfl,
        fderiv_div_apply_aux (analyticAt_jetPartialP 0 (hv_an y hy)).differentiableAt.hasFDerivAt
          (analyticAt_jetPartialP 0 (hu_an y hy)).differentiableAt.hasFDerivAt hup_ne,
        ← jetPartialP_def, ← jetPartialP_def]; ring
    filter_upwards [eJ.open_target.mem_nhds hy₀_tgt, hup_ne_ev, hΘb_nhd_ev, hq_div,
      jetPartialP_eventuallyEq 0 hq_eq_ev] with y hy hup_ne ⟨hΘby, _, _⟩ hqd hqp
    have h1 := hxbar_dp hy (TauCeti.analyticAt_partialDerivC3 hΘby 1 0 0)
    have h200 : TauCeti.partialDerivC3 1 0 0 (TauCeti.partialDerivC3 1 0 0 Θb) (x_bar y) =
        TauCeti.partialDerivC3 2 0 0 Θb (x_bar y) := by
      rw [TauCeti.partialDerivC3_succ_z 1 0 0, ← TauCeti.partialDerivC3_one_zero_zero_eq]
    rw [h200] at h1
    change jetPartialP 0 q_slope y = jetPartialP 0 (TauCeti.partialDerivC3 1 0 0 Θb ∘ x_bar) y
      at hqp
    rw [hqd, h1] at hqp; dsimp [Ψ₀]
    have hup2 : (jetPartialP 0 u y) ^ 2 ≠ 0 := pow_ne_zero 2 hup_ne
    field_simp [hup_ne, hup2] at hqp ⊢; linear_combination hqp
  have hp_rel_ev : ∀ᶠ y in 𝓝 (eJ 0),
      TauCeti.partialDerivC3 0 1 0 Θb (x_bar y) +
        y.2.2 0 * TauCeti.partialDerivC3 0 0 1 Θb (x_bar y) = 0 := by
    have hDv_eq : ∀ᶠ y in 𝓝 (eJ 0),
        jetTotalDerivZ Φ 0 v y = jetTotalDerivZ Φ 0 (Θb ∘ x_bar) y :=
      (hv_eq_Θb.fderiv (𝕜 := ℂ)).mono fun y hy ↦ by
        rw [jetTotalDerivZ_def, jetTotalDerivZ_def, hy]; rfl
    filter_upwards [eJ.open_target.mem_nhds hy₀_tgt, hΘb_nhd_ev, hDv_eq]
      with y hy ⟨hΘby, _, _⟩ hDv
    have h0 := (hDu_Dv y hy).2; rwa [hDv, hxbar_Dz hy hΘby] at h0
  have hDq_eq_ev : ∀ᶠ y in 𝓝 (eJ 0),
      jetTotalDerivZ Φ 0 q_slope y =
        -TauCeti.leviDetC2 Θb (x_bar y) / TauCeti.partialDerivC3 0 0 1 Θb (x_bar y) ∧
      jetTotalDerivZ Φ 0 q_slope y ≠ 0 := by
    have hDq1 : ∀ᶠ y in 𝓝 (eJ 0),
        jetTotalDerivZ Φ 0 q_slope y =
          jetTotalDerivZ Φ 0 ((TauCeti.partialDerivC3 1 0 0 Θb) ∘ x_bar) y :=
      (hq_eq_ev.fderiv (𝕜 := ℂ)).mono fun y hy ↦ by
        rw [jetTotalDerivZ_def, jetTotalDerivZ_def, hy]; rfl
    filter_upwards [eJ.open_target.mem_nhds hy₀_tgt, hΘb_nhd_ev, hp_rel_ev, hDq1]
      with y hy ⟨hΘby, hΔby, hwb_ne⟩ hprel hDq_y
    have hdz := hxbar_Dz hy (TauCeti.analyticAt_partialDerivC3 hΘby 1 0 0)
    rw [TauCeti.partialDerivC3_zero_one_zero_eq, TauCeti.partialDerivC3_zero_zero_one_eq,
      TauCeti.dirDeriv_dirZBar_partialDerivC3 hΘby 1 0 0,
      TauCeti.dirDeriv_dirWBar_partialDerivC3 hΘby 1 0 0] at hdz
    rw [hDq_y, hdz]
    have hval : TauCeti.partialDerivC3 1 1 0 Θb (x_bar y) +
        y.2.2 0 * TauCeti.partialDerivC3 1 0 1 Θb (x_bar y) =
        -TauCeti.leviDetC2 Θb (x_bar y) / TauCeti.partialDerivC3 0 0 1 Θb (x_bar y) := by
      rw [TauCeti.leviDetC2_eq]; field_simp [hwb_ne]
      linear_combination TauCeti.partialDerivC3 1 0 1 Θb (x_bar y) * hprel
    exact ⟨hval, hval ▸ div_ne_zero (neg_ne_zero.mpr (TauCeti.isLeviNondegenerateC2At_iff.mp hΔby))
      hwb_ne⟩
  have hsegre_intertwine : ∀ {G : ℂ × ℂ × ℂ → ℂ}, AnalyticAt ℂ G 0 →
      (fun y ↦ jetTotalDerivZ Φ 0 (G ∘ x_bar) y / jetTotalDerivZ Φ 0 q_slope y) =ᶠ[𝓝 (eJ 0)]
        (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θb G) ∘ x_bar := by
    intro G hG0
    have hG_ev := hlim_xbar.eventually hG0.eventually_analyticAt
    filter_upwards [eJ.open_target.mem_nhds hy₀_tgt, hΘb_nhd_ev, hp_rel_ev, hDq_eq_ev, hG_ev]
      with y hy ⟨_, hΔby, _⟩ hprel ⟨hDq_val, _⟩ hGy
    rw [hxbar_Dz hy hGy, hDq_val, Function.comp_apply,
      PaperLib.Geometry.CRHypersurface.segreDerivC2_def]
    have hΔ_ne := TauCeti.isLeviNondegenerateC2At_iff.mp hΔby
    rw [div_div_eq_mul_div, div_eq_div_iff (neg_ne_zero.mpr hΔ_ne) hΔ_ne]
    linear_combination TauCeti.partialDerivC3 0 0 1 G (x_bar y) *
      TauCeti.leviDetC2 Θb (x_bar y) * hprel
  -- Apply `hsegre_intertwine` 4 times to conclude `((1 / D_z q) D_z)^4 Ψ₀ =ᶠ[𝓝 (eJ 0)] 0`!
  let D_q : ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ) → ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ) :=
    fun H y ↦ jetTotalDerivZ Φ 0 H y / jetTotalDerivZ Φ 0 q_slope y
  have hDq_congr : ∀ {H₁ H₂}, H₁ =ᶠ[𝓝 (eJ 0)] H₂ → D_q H₁ =ᶠ[𝓝 (eJ 0)] D_q H₂ :=
    fun h ↦ (h.fderiv (𝕜 := ℂ)).mono fun _ hy ↦ by simp only [D_q, jetTotalDerivZ_def, hy]
  have hΨ4_zero_ev : D_q (D_q (D_q (D_q Ψ₀))) =ᶠ[𝓝 (eJ 0)] 0 := by
    let Gb₀ := TauCeti.partialDerivC3 2 0 0 Θb
    let Gb₁ := PaperLib.Geometry.CRHypersurface.segreDerivC2 Θb Gb₀
    let Gb₂ := PaperLib.Geometry.CRHypersurface.segreDerivC2 Θb Gb₁
    let Gb₃ := PaperLib.Geometry.CRHypersurface.segreDerivC2 Θb Gb₂
    have han0 := TauCeti.analyticAt_partialDerivC3 hΘb_an 2 0 0
    have han1 := PaperLib.Geometry.CRHypersurface.analyticAt_segreDerivC2 hΘb_an han0 hlevi_b
    have han2 := PaperLib.Geometry.CRHypersurface.analyticAt_segreDerivC2 hΘb_an han1 hlevi_b
    have han3 := PaperLib.Geometry.CRHypersurface.analyticAt_segreDerivC2 hΘb_an han2 hlevi_b
    have h1 := (hDq_congr hΨ₀_eq_ev).trans (hsegre_intertwine han0)
    have h2 := (hDq_congr h1).trans (hsegre_intertwine han1)
    have h3 := (hDq_congr h2).trans (hsegre_intertwine han2)
    exact ((hDq_congr h3).trans (hsegre_intertwine han3)).trans
      (hlim_xbar.eventually
        (PaperLib.Geometry.CRHypersurface.isSegreSphericalAt_iff.mp hsph_b).2.2)
  have hΦ_an_tgt : AnalyticOnNhd ℂ (Φ 0 0) eJ.target := fun y hy ↦
    (TauCeti.analyticAt_partialDerivZCn1
      (TauCeti.analyticAt_partialDerivZCn1 (hsrc _ (eJ.map_target hy)).1 0) 0).comp
      (heJ_symm_an y hy)
  have hlim_zw0 : Tendsto (fun y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ (y.1, y.2.1))
      (𝓝 (eJ 0)) (𝓝 0) := by
    have hc_zw : ContinuousAt (fun y : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) ↦ (y.1, y.2.1)) (eJ 0) :=
      continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
    have h := hc_zw.tendsto; rwa [heJ0_zw] at h
  have hP_zw_ev := hlim_zw0.eventually
    (Filter.eventually_all.mpr fun γ ↦ Filter.eventually_all.mpr fun α ↦
      Filter.eventually_all.mpr fun β ↦ (hP_an γ α β).eventually_analyticAt)
  obtain ⟨r_y, hr_y, hBy⟩ := Metric.mem_nhds_iff.mp
    (Filter.Eventually.and (eJ.open_target.mem_nhds hy₀_tgt) <|
      hup_ne_ev.and (hDq_eq_ev.and (hΨ4_zero_ev.and (hP_zw_ev.and (hΦ_eq 0 0)))))
  set B_y := ball (eJ 0) r_y
  have hBy_tgt : B_y ⊆ eJ.target := fun _ hy ↦ (hBy hy).1
  let up := jetPartialP 0 u; let uw := jetPartialW u
  let upp := jetPartialP 0 up; let upw := jetPartialW up; let uww := jetPartialW uw
  let vp := jetPartialP 0 v; let vw := jetPartialW v
  let vpp := jetPartialP 0 vp; let vpw := jetPartialW vp; let vww := jetPartialW vw
  let W₁ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun y ↦ up y * vw y - vp y * uw y
  let E₀ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun y ↦ up y * vpp y - vp y * upp y
  let E₁ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ :=
    fun y ↦ (uw y * vpp y - vw y * upp y) + 2 * (up y * vpw y - vp y * upw y)
  let E₂ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ :=
    fun y ↦ 2 * (uw y * vpw y - vw y * upw y) + (up y * vww y - vp y * uww y)
  let E₃ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun y ↦ uw y * vww y - vw y * uww y
  let F₀ := fun y ↦ E₀ y / W₁ y; let F₁ := fun y ↦ E₁ y / W₁ y
  let F₂ := fun y ↦ E₂ y / W₁ y; let F₃ := fun y ↦ E₃ y / W₁ y
  let P_p := jetPartialP 0 (Φ 0 0); let P_pp := jetPartialP 0 P_p
  let P_w := jetPartialW (Φ 0 0); let P_pw := jetPartialW P_p; let P_ww := jetPartialW P_w
  -- Derivative helper for `jetTotalDerivZ Φ 0` via `HasFDerivAt` at `y ∈ B_y`.
  have hDz_of_fd : ∀ {H : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ} {L} {y},
      HasFDerivAt H L y →
      jetTotalDerivZ Φ 0 H y = L (Pi.single 0 1, (y.2.2 0, fun m ↦ Φ 0 m y)) :=
    fun hd ↦ by rw [jetTotalDerivZ_def, hd.fderiv]
  -- Establish the 1st- and 2nd-jet `D_z` evolution of `u` and `v` on `B_y`.
  have hjet_uv : ∀ {f : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ},
      AnalyticOnNhd ℂ f B_y → (∀ q ∈ B_y, jetTotalDerivZ Φ 0 f q = 0) →
      ∀ y ∈ B_y,
        let fp := jetPartialP 0 f
        let fw := jetPartialW f
        let fpp := jetPartialP 0 fp
        let fpw := jetPartialW fp
        let fww := jetPartialW fw
        jetTotalDerivZ Φ 0 fp y = -fw y - P_p y * fp y ∧
        jetTotalDerivZ Φ 0 fw y = -P_w y * fp y ∧
        jetTotalDerivZ Φ 0 fpp y = -2 * fpw y - 2 * P_p y * fpp y - P_pp y * fp y ∧
        jetTotalDerivZ Φ 0 fpw y = -fww y - P_p y * fpw y - P_w y * fpp y - P_pw y * fp y ∧
        jetTotalDerivZ Φ 0 fww y = -2 * P_w y * fpw y - P_ww y * fp y := by
    intro f hf_an hDf
    have hΦ_B : AnalyticOnNhd ℂ (Φ 0 0) B_y := hΦ_an_tgt.mono hBy_tgt
    have h1 : ∀ q ∈ B_y,
        jetTotalDerivZ Φ 0 (jetPartialP 0 f) q =
          -jetPartialW f q - P_p q * jetPartialP 0 f q ∧
        jetTotalDerivZ Φ 0 (jetPartialW f) q = -P_w q * jetPartialP 0 f q :=
      fun q hq ↦ jetTotalDerivZ_comm_P_W isOpen_ball hΦ_B hf_an hDf hq
    intro y hy fp fw fpp fpw fww
    have hfp_an : AnalyticOnNhd ℂ fp B_y := fun q hq ↦ analyticAt_jetPartialP 0 (hf_an q hq)
    have hfw_an : AnalyticOnNhd ℂ fw B_y := fun q hq ↦ analyticAt_jetPartialW (hf_an q hq)
    have hPp_an : AnalyticOnNhd ℂ P_p B_y := fun q hq ↦ analyticAt_jetPartialP 0 (hΦ_B q hq)
    have hPw_an : AnalyticOnNhd ℂ P_w B_y := fun q hq ↦ analyticAt_jetPartialW (hΦ_B q hq)
    -- Commutator formula for arbitrary `g` on `B_y` (applying `jetTotalDerivZ_comm_P_W`-style
    -- calculation by differentiating `jetTotalDerivZ Φ 0 g`).
    have hcomm_gen : ∀ {g : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ}, AnalyticOnNhd ℂ g B_y →
        jetTotalDerivZ Φ 0 (jetPartialP 0 g) y =
          jetPartialP 0 (jetTotalDerivZ Φ 0 g) y - jetPartialW g y -
            P_p y * jetPartialP 0 g y ∧
        jetTotalDerivZ Φ 0 (jetPartialW g) y =
          jetPartialW (jetTotalDerivZ Φ 0 g) y - P_w y * jetPartialP 0 g y := by
      intro g hg_an
      let vz : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) := (Pi.single 0 1, (0, 0))
      let gz : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ :=
        fun q ↦ (ContinuousLinearMap.apply ℂ ℂ vz) (fderiv ℂ g q)
      have hgz_an : AnalyticAt ℂ gz y :=
        ((ContinuousLinearMap.apply ℂ ℂ vz).analyticAt _).comp (hg_an y hy).fderiv
      have hp_fd := hasFDerivAt_coordP0 y
      have hd_Dg := ((hgz_an.differentiableAt.hasFDerivAt.add
        (hp_fd.mul (analyticAt_jetPartialW (hg_an y hy)).differentiableAt.hasFDerivAt)).add
        ((hΦ_B y hy).differentiableAt.hasFDerivAt.mul
          (analyticAt_jetPartialP 0 (hg_an y hy)).differentiableAt.hasFDerivAt))
        |>.congr_of_eventuallyEq
        (show jetTotalDerivZ Φ 0 g =ᶠ[𝓝 y] _ from Filter.eventually_of_mem
          (isOpen_ball.mem_nhds hy) fun q hq ↦
            jetTotalDerivZ_eq_decomp (hg_an q hq).differentiableAt)
      have h2nd : ∀ v₁ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ),
          fderiv ℂ gz y v₁ =
            fderiv ℂ (fun q ↦ (ContinuousLinearMap.apply ℂ ℂ v₁) (fderiv ℂ g q)) y vz := by
        intro v₁
        have hd₁ : HasFDerivAt gz
            ((ContinuousLinearMap.apply ℂ ℂ vz).comp (fderiv ℂ (fderiv ℂ g) y)) y :=
          ((ContinuousLinearMap.apply ℂ ℂ vz).hasFDerivAt.comp y
            (hg_an y hy).fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        have hd₂ : HasFDerivAt (fun q ↦ (ContinuousLinearMap.apply ℂ ℂ v₁) (fderiv ℂ g q))
            ((ContinuousLinearMap.apply ℂ ℂ v₁).comp (fderiv ℂ (fderiv ℂ g) y)) y :=
          ((ContinuousLinearMap.apply ℂ ℂ v₁).hasFDerivAt.comp y
            (hg_an y hy).fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        rw [hd₁.fderiv, hd₂.fderiv]
        exact (hg_an y hy).contDiffAt.isSymmSndFDerivAt (n := 2) (by simp) v₁ vz
      constructor
      · rw [jetTotalDerivZ_eq_decomp (analyticAt_jetPartialP 0 (hg_an y hy)).differentiableAt,
          ← jetPartialP_comm_W (hg_an y hy)]
        have hp_Dg := congr_arg (fun L : _ →L[ℂ] ℂ ↦ L (0, (0, Pi.single 0 1))) hd_Dg.fderiv
        change fderiv ℂ (jetPartialP 0 g) y vz + y.2.2 0 * jetPartialP 0 (jetPartialW g) y +
          Φ 0 0 y * jetPartialP 0 (jetPartialP 0 g) y = _
        have hs := (h2nd (0, (0, Pi.single 0 1))).trans
          (by rw [show (fun q ↦ (ContinuousLinearMap.apply ℂ ℂ (0, (0, Pi.single 0 1)))
            (fderiv ℂ g q)) = jetPartialP 0 g from funext fun q ↦ (jetPartialP_def 0 g q).symm])
        dsimp only [P_p]
        simp only [jetPartialP_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, Pi.single_eq_same,
          smul_eq_mul] at hp_Dg ⊢
        rw [hs] at hp_Dg; linear_combination -hp_Dg
      · rw [jetTotalDerivZ_eq_decomp (analyticAt_jetPartialW (hg_an y hy)).differentiableAt,
          jetPartialP_comm_W (hg_an y hy)]
        have hw_Dg := congr_arg (fun L : _ →L[ℂ] ℂ ↦ L (0, (1, 0))) hd_Dg.fderiv
        change fderiv ℂ (jetPartialW g) y vz + y.2.2 0 * jetPartialW (jetPartialW g) y +
          Φ 0 0 y * jetPartialW (jetPartialP 0 g) y = _
        have hs : (fderiv ℂ gz y) (0, (1, 0)) = (fderiv ℂ (jetPartialW g) y) vz := h2nd (0, (1, 0))
        dsimp only [P_w]
        simp only [jetPartialW, jetPartialP_def, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.proj_apply, Pi.zero_apply, smul_eq_mul] at hw_Dg hs ⊢
        rw [hs] at hw_Dg; linear_combination -hw_Dg
    have hev_fp : jetTotalDerivZ Φ 0 fp =ᶠ[𝓝 y] fun q ↦ -fw q - P_p q * fp q :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ (h1 q hq).1
    have hev_fw : jetTotalDerivZ Φ 0 fw =ᶠ[𝓝 y] fun q ↦ -P_w q * fp q :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ (h1 q hq).2
    refine ⟨(h1 y hy).1, (h1 y hy).2, ?_, ?_, ?_⟩
    · rw [(hcomm_gen hfp_an).1, (jetPartialP_eventuallyEq 0 hev_fp).self_of_nhds]
      have hd := ((hfw_an y hy).differentiableAt.hasFDerivAt.neg.sub
        ((hPp_an y hy).differentiableAt.hasFDerivAt.mul
          (hfp_an y hy).differentiableAt.hasFDerivAt)).congr_of_eventuallyEq
        (show (fun q ↦ -fw q - P_p q * fp q) =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      rw [jetPartialP_def, hd.fderiv]
      simp only [sub_apply, neg_apply, add_apply, smul_apply, smul_eq_mul, ← jetPartialP_def]
      dsimp only [fp, fw, fpp, fpw, P_pp]
      rw [jetPartialP_comm_W (hf_an y hy)]; ring
    · rw [(hcomm_gen hfp_an).2]
      have hfw_eq : jetPartialW (jetTotalDerivZ Φ 0 fp) y =
          jetPartialW (fun q ↦ -fw q - P_p q * fp q) y := by
        change fderiv ℂ _ y _ = _; rw [hev_fp.fderiv_eq]; rfl
      rw [hfw_eq]
      have hd := ((hfw_an y hy).differentiableAt.hasFDerivAt.neg.sub
        ((hPp_an y hy).differentiableAt.hasFDerivAt.mul
          (hfp_an y hy).differentiableAt.hasFDerivAt)).congr_of_eventuallyEq
        (show (fun q ↦ -fw q - P_p q * fp q) =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      change (fderiv ℂ (fun q ↦ -fw q - P_p q * fp q) y (0, (1, 0))) - P_w y * fpp y = _
      rw [hd.fderiv]; simp only [sub_apply, neg_apply, add_apply, smul_apply, smul_eq_mul]
      dsimp only [fp, fpw, fww, P_pw, jetPartialW]; ring
    · rw [(hcomm_gen hfw_an).2]
      have hfw_eq : jetPartialW (jetTotalDerivZ Φ 0 fw) y =
          jetPartialW (fun q ↦ -P_w q * fp q) y := by
        change fderiv ℂ _ y _ = _; rw [hev_fw.fderiv_eq]; rfl
      dsimp only [fw]
      rw [hfw_eq, jetPartialP_comm_W (hf_an y hy)]
      have hd := ((hPw_an y hy).differentiableAt.hasFDerivAt.neg.mul
        (hfp_an y hy).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (show (fun q ↦ -P_w q * fp q) =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      change fderiv ℂ (fun q ↦ -P_w q * fp q) y (0, (1, 0)) - P_w y * _ = _
      rw [hd.fderiv]; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
      dsimp [fp, fpw, P_ww, jetPartialW]; ring
  -- Step 4: Compute `D_q Ψ₀`, `D_q² Ψ₀`, `D_q³ Ψ₀`, `D_q⁴ Ψ₀` on `B_y`!
  let Ψ₁ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun y ↦ (up y * F₁ y - 3 * uw y * F₀ y) / (up y) ^ 2
  let Ψ₂ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun y ↦
    (6 * (uw y) ^ 2 * F₀ y - 4 * up y * uw y * F₁ y + 2 * (up y) ^ 2 * F₂ y -
      (up y) ^ 2 * P_pp y) / (up y * W₁ y)
  let Ψ₃ : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ := fun y ↦
    (-6 * (uw y) ^ 3 * F₀ y + 6 * up y * (uw y) ^ 2 * F₁ y - 6 * (up y) ^ 2 * uw y * F₂ y +
      6 * (up y) ^ 3 * F₃ y + 3 * (up y) ^ 2 * uw y * P_pp y - 4 * (up y) ^ 3 * P_pw y +
      (up y) ^ 3 * jetTotalDerivZ Φ 0 P_pp y) / (W₁ y) ^ 2
  have hODE_steps : ∀ y ∈ B_y,
      W₁ y ≠ 0 ∧
      jetTotalDerivZ Φ 0 q_slope y = -W₁ y / (up y) ^ 2 ∧
      D_q Ψ₀ y = Ψ₁ y ∧
      D_q Ψ₁ y = Ψ₂ y ∧
      D_q Ψ₂ y = Ψ₃ y ∧
      D_q Ψ₃ y = (jetTotalDerivZ Φ 0 (jetTotalDerivZ Φ 0 P_pp) y -
          4 * jetTotalDerivZ Φ 0 P_pw y + 6 * P_ww y - 3 * P_w y * P_pp y -
          P_p y * jetTotalDerivZ Φ 0 P_pp y + 4 * P_p y * P_pw y) /
        (up y * (jetTotalDerivZ Φ 0 q_slope y) ^ 3) := by
    intro y hy
    have hyt := hBy_tgt hy
    have hup_ne : up y ≠ 0 := (hBy hy).2.1
    have hDq_ne : jetTotalDerivZ Φ 0 q_slope y ≠ 0 := (hBy hy).2.2.1.2
    obtain ⟨hDup, hDuw, hDupp, hDupw, hDuww⟩ :=
      hjet_uv (hu_an.mono hBy_tgt) (fun q hq ↦ (hDu_Dv q (hBy_tgt hq)).1) y hy
    obtain ⟨hDvp, hDvw, hDvpp, hDvpw, hDvww⟩ :=
      hjet_uv (hv_an.mono hBy_tgt) (fun q hq ↦ (hDu_Dv q (hBy_tgt hq)).2) y hy
    -- Analyticity of all jet components at `y`.
    let fd := fun {g : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ} (hg : AnalyticAt ℂ g y) ↦
      hg.differentiableAt.hasFDerivAt
    have han_up := analyticAt_jetPartialP 0 (hu_an y hyt)
    have han_uw := analyticAt_jetPartialW (hu_an y hyt)
    have han_upp := analyticAt_jetPartialP 0 han_up; have han_upw := analyticAt_jetPartialW han_up
    have han_uww := analyticAt_jetPartialW han_uw
    have han_vp := analyticAt_jetPartialP 0 (hv_an y hyt)
    have han_vw := analyticAt_jetPartialW (hv_an y hyt)
    have han_vpp := analyticAt_jetPartialP 0 han_vp; have han_vpw := analyticAt_jetPartialW han_vp
    have han_vww' := analyticAt_jetPartialW han_vw; have han_Φ := hΦ_an_tgt y hyt
    have han_Pp := analyticAt_jetPartialP 0 han_Φ; have han_Ppp := analyticAt_jetPartialP 0 han_Pp
    have han_Ppw := analyticAt_jetPartialW han_Pp
    have hDq_val : jetTotalDerivZ Φ 0 q_slope y = -W₁ y / (up y) ^ 2 := by
      rw [jetTotalDerivZ_def, show q_slope = _ from rfl,
        fderiv_div_apply_aux (fd han_vp) (fd han_up) hup_ne,
        ← jetTotalDerivZ_def, ← jetTotalDerivZ_def, hDvp, hDup]
      dsimp [W₁, up, uw, vp, vw]; field_simp [hup_ne]; ring
    have hW1_ne : W₁ y ≠ 0 := fun h0 ↦ hDq_ne (by rw [hDq_val, h0, neg_zero, zero_div])
    have han_W1 : AnalyticAt ℂ W₁ y := (han_up.mul han_vw).sub (han_vp.mul han_uw)
    have han_E0 : AnalyticAt ℂ E₀ y := (han_up.mul han_vpp).sub (han_vp.mul han_upp)
    have han_E1 : AnalyticAt ℂ E₁ y := ((han_uw.mul han_vpp).sub (han_vw.mul han_upp)).add
      (analyticAt_const.mul ((han_up.mul han_vpw).sub (han_vp.mul han_upw)))
    have han_E2 : AnalyticAt ℂ E₂ y :=
      (analyticAt_const.mul ((han_uw.mul han_vpw).sub (han_vw.mul han_upw))).add
        ((han_up.mul han_vww').sub (han_vp.mul han_uww))
    have han_E3 : AnalyticAt ℂ E₃ y := (han_uw.mul han_vww').sub (han_vw.mul han_uww)
    have hDW1 : jetTotalDerivZ Φ 0 W₁ y = -P_p y * W₁ y := by
      have hd := (((fd han_up).mul (fd han_vw)).sub ((fd han_vp).mul (fd han_uw)))
        |>.congr_of_eventuallyEq (show W₁ =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      rw [hDz_of_fd hd]; simp only [sub_apply, add_apply,
        smul_apply, smul_eq_mul, ← jetTotalDerivZ_def, hDup, hDvw, hDvp, hDuw]; dsimp [W₁]; ring
    have hDE0 : jetTotalDerivZ Φ 0 E₀ y = -3 * P_p y * E₀ y - E₁ y := by
      have hd := (((fd han_up).mul (fd han_vpp)).sub ((fd han_vp).mul (fd han_upp)))
        |>.congr_of_eventuallyEq (show E₀ =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      rw [hDz_of_fd hd]; simp only [sub_apply, add_apply,
        smul_apply, smul_eq_mul, ← jetTotalDerivZ_def, hDup, hDvpp, hDvp, hDupp]
      dsimp [E₀, E₁]; ring
    have hDE1 : jetTotalDerivZ Φ 0 E₁ y =
        -2 * P_p y * E₁ y - 3 * P_w y * E₀ y - 2 * E₂ y + P_pp y * W₁ y := by
      have hd := ((((fd han_uw).mul (fd han_vpp)).sub ((fd han_vw).mul (fd han_upp))).add
        ((((fd han_up).mul (fd han_vpw)).sub ((fd han_vp).mul (fd han_upw))).const_mul (2 : ℂ)))
        |>.congr_of_eventuallyEq (show E₁ =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      rw [hDz_of_fd hd]; simp only [add_apply, sub_apply,
        smul_apply, smul_eq_mul, ← jetTotalDerivZ_def, hDuw, hDvpp, hDvw, hDupp, hDup, hDvpw, hDvp,
        hDupw]; dsimp [E₀, E₁, E₂, W₁]; ring
    have hDE2 : jetTotalDerivZ Φ 0 E₂ y =
        -P_p y * E₂ y - 2 * P_w y * E₁ y - 3 * E₃ y + 2 * P_pw y * W₁ y := by
      have hd := (((((fd han_uw).mul (fd han_vpw)).sub
          ((fd han_vw).mul (fd han_upw))).const_mul (2 : ℂ))
        |>.add (((fd han_up).mul (fd han_vww')).sub ((fd han_vp).mul (fd han_uww))))
        |>.congr_of_eventuallyEq (show E₂ =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      rw [hDz_of_fd hd]; simp only [add_apply, sub_apply,
        smul_apply, smul_eq_mul, ← jetTotalDerivZ_def, hDuw, hDvpw, hDvw, hDupw, hDup, hDvww, hDvp,
        hDuww]; dsimp [E₁, E₂, E₃, W₁]; ring
    have hDE3 : jetTotalDerivZ Φ 0 E₃ y = -P_w y * E₂ y + P_ww y * W₁ y := by
      have hd := (((fd han_uw).mul (fd han_vww')).sub ((fd han_vw).mul (fd han_uww)))
        |>.congr_of_eventuallyEq (show E₃ =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      rw [hDz_of_fd hd]; simp only [sub_apply, add_apply,
        smul_apply, smul_eq_mul, ← jetTotalDerivZ_def, hDuw, hDvww, hDvw, hDuww]
      dsimp [E₂, W₁]; ring
    have hdiv_W1 : ∀ {Ek : (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ}, AnalyticAt ℂ Ek y →
        jetTotalDerivZ Φ 0 (fun q ↦ Ek q / W₁ q) y =
          (jetTotalDerivZ Φ 0 Ek y + P_p y * Ek y) / W₁ y := fun hEk ↦ by
      rw [jetTotalDerivZ_def, fderiv_div_apply_aux (fd hEk) (fd han_W1) hW1_ne,
        ← jetTotalDerivZ_def, ← jetTotalDerivZ_def, hDW1]; field_simp [hW1_ne]; ring
    have hDF0 : jetTotalDerivZ Φ 0 F₀ y = -2 * P_p y * F₀ y - F₁ y := by
      change jetTotalDerivZ Φ 0 (fun q ↦ E₀ q / W₁ q) y = _
      rw [hdiv_W1 han_E0, hDE0]; dsimp [F₀, F₁]; field_simp [hW1_ne]; ring
    have hDF1 : jetTotalDerivZ Φ 0 F₁ y = -P_p y * F₁ y - 3 * P_w y * F₀ y - 2 * F₂ y + P_pp y := by
      change jetTotalDerivZ Φ 0 (fun q ↦ E₁ q / W₁ q) y = _
      rw [hdiv_W1 han_E1, hDE1]; dsimp [F₀, F₁, F₂]; field_simp [hW1_ne]; ring
    have hDF2 : jetTotalDerivZ Φ 0 F₂ y = -2 * P_w y * F₁ y - 3 * F₃ y + 2 * P_pw y := by
      change jetTotalDerivZ Φ 0 (fun q ↦ E₂ q / W₁ q) y = _
      rw [hdiv_W1 han_E2, hDE2]; dsimp [F₁, F₂, F₃]; field_simp [hW1_ne]; ring
    have hDF3 : jetTotalDerivZ Φ 0 F₃ y = P_p y * F₃ y - P_w y * F₂ y + P_ww y := by
      change jetTotalDerivZ Φ 0 (fun q ↦ E₃ q / W₁ q) y = _
      rw [hdiv_W1 han_E3, hDE3]; dsimp [F₂, F₃]; field_simp [hW1_ne]; ring
    have han_F0 : AnalyticAt ℂ F₀ y := han_E0.div han_W1 hW1_ne
    have han_F1 : AnalyticAt ℂ F₁ y := han_E1.div han_W1 hW1_ne
    have han_F2 : AnalyticAt ℂ F₂ y := han_E2.div han_W1 hW1_ne
    have han_F3 : AnalyticAt ℂ F₃ y := han_E3.div han_W1 hW1_ne
    have han_DPpp : AnalyticAt ℂ (jetTotalDerivZ Φ 0 P_pp) y := by
      have hev : jetTotalDerivZ Φ 0 P_pp =ᶠ[𝓝 y] fun q ↦
          (ContinuousLinearMap.apply ℂ ℂ (Pi.single 0 1, (0, 0))) (fderiv ℂ P_pp q) +
            q.2.2 0 * jetPartialW P_pp q + Φ 0 0 q * jetPartialP 0 P_pp q :=
        Filter.eventually_of_mem (eJ.open_target.mem_nhds hyt) fun q hq ↦ jetTotalDerivZ_eq_decomp
          (analyticAt_jetPartialP 0 (analyticAt_jetPartialP 0 (hΦ_an_tgt q hq))).differentiableAt
      exact (analyticAt_congr hev).mpr
        (((((ContinuousLinearMap.apply ℂ ℂ (Pi.single 0 1, (0, 0))).analyticAt _).comp
            han_Ppp.fderiv).add
          ((((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).comp
              ((ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ)).comp
                (ContinuousLinearMap.snd ℂ _ _))).analyticAt y).mul
            (analyticAt_jetPartialW han_Ppp))).add (han_Φ.mul (analyticAt_jetPartialP 0 han_Ppp)))
    have hup_ne' : jetPartialP 0 u y ≠ 0 := hup_ne
    have hstep0 : D_q Ψ₀ y = Ψ₁ y := by
      have hΨ0_alt : Ψ₀ =ᶠ[𝓝 y] fun q ↦ (W₁ q * F₀ q) / (up q) ^ 3 := by
        filter_upwards [han_W1.continuousAt.eventually_ne hW1_ne] with q hWq
        dsimp [Ψ₀, F₀, E₀, up, vp, upp, vpp]; field_simp [hWq]
      have hd_num := ((fd han_W1).mul (fd han_F0)).congr_of_eventuallyEq
        (show (fun q ↦ W₁ q * F₀ q) =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      dsimp [D_q]
      rw [show jetTotalDerivZ Φ 0 Ψ₀ y = jetTotalDerivZ Φ 0 (fun q ↦ (W₁ q * F₀ q) / (up q) ^ 3) y
          by rw [jetTotalDerivZ_def, jetTotalDerivZ_def, hΨ0_alt.fderiv_eq],
        jetTotalDerivZ_def, fderiv_div_apply_aux hd_num ((fd han_up).pow 3) (pow_ne_zero 3 hup_ne),
        hDq_val]
      simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, ← jetTotalDerivZ_def, hDW1, hDF0, hDup]
      dsimp [Ψ₁, up, uw]; field_simp [hup_ne', hW1_ne]; ring
    have hstep1 : D_q Ψ₁ y = Ψ₂ y := by
      have hd_num := (((fd han_up).mul (fd han_F1)).sub
        (((fd han_uw).const_mul (3 : ℂ)).mul (fd han_F0)))
        |>.congr_of_eventuallyEq
        (show (fun q ↦ up q * F₁ q - 3 * uw q * F₀ q) =ᶠ[𝓝 y] _ from
          Eventually.of_forall fun _ ↦ rfl)
      dsimp [D_q]
      rw [jetTotalDerivZ_def, show Ψ₁ = _ from rfl,
        fderiv_div_apply_aux hd_num ((fd han_up).pow 2) (pow_ne_zero 2 hup_ne), hDq_val]
      simp only [sub_apply, add_apply, smul_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, ← jetTotalDerivZ_def, hDup, hDuw, hDF0, hDF1]
      dsimp [Ψ₂, up, uw, P_pp, P_p]; field_simp [hup_ne', hW1_ne]; ring
    have hstep2 : D_q Ψ₂ y = Ψ₃ y := by
      have hd_num := (((((((fd han_uw).pow 2).const_mul (6 : ℂ)).mul (fd han_F0)).sub
        ((((fd han_up).const_mul (4 : ℂ)).mul (fd han_uw)).mul (fd han_F1))).add
        ((((fd han_up).pow 2).const_mul (2 : ℂ)).mul (fd han_F2))).sub
        (((fd han_up).pow 2).mul (fd han_Ppp))).congr_of_eventuallyEq
        (show (fun q ↦ 6 * (uw q) ^ 2 * F₀ q - 4 * up q * uw q * F₁ q + 2 * (up q) ^ 2 * F₂ q -
          (up q) ^ 2 * P_pp q) =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      have hd_den := ((fd han_up).mul (fd han_W1)).congr_of_eventuallyEq
        (show (fun q ↦ up q * W₁ q) =ᶠ[𝓝 y] _ from Eventually.of_forall fun _ ↦ rfl)
      dsimp [D_q]
      rw [jetTotalDerivZ_def, show Ψ₂ = _ from rfl,
        fderiv_div_apply_aux hd_num hd_den (mul_ne_zero hup_ne hW1_ne), hDq_val]
      simp only [sub_apply, add_apply, smul_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, ← jetTotalDerivZ_def,
        hDup, hDuw, hDW1, hDF0, hDF1, hDF2]
      dsimp [Ψ₃, up, uw, P_pp, P_pw, P_p]; field_simp [hup_ne', hW1_ne]; ring
    have hstep3 : D_q Ψ₃ y = (jetTotalDerivZ Φ 0 (jetTotalDerivZ Φ 0 P_pp) y -
          4 * jetTotalDerivZ Φ 0 P_pw y + 6 * P_ww y - 3 * P_w y * P_pp y -
          P_p y * jetTotalDerivZ Φ 0 P_pp y + 4 * P_p y * P_pw y) /
        (up y * (jetTotalDerivZ Φ 0 q_slope y) ^ 3) := by
      have hd_num := (((((((((fd han_uw).pow 3).const_mul (-6 : ℂ)).mul (fd han_F0)).add
          ((((fd han_up).const_mul (6 : ℂ)).mul ((fd han_uw).pow 2)).mul (fd han_F1))).sub
          (((((fd han_up).pow 2).const_mul (6 : ℂ)).mul (fd han_uw)).mul (fd han_F2))).add
          ((((fd han_up).pow 3).const_mul (6 : ℂ)).mul (fd han_F3))).add
          (((((fd han_up).pow 2).const_mul (3 : ℂ)).mul (fd han_uw)).mul (fd han_Ppp))).sub
          ((((fd han_up).pow 3).const_mul (4 : ℂ)).mul (fd han_Ppw))).add
        (((fd han_up).pow 3).mul (fd han_DPpp)) |>.congr_of_eventuallyEq
        (show (fun q ↦ -6 * (uw q) ^ 3 * F₀ q + 6 * up q * (uw q) ^ 2 * F₁ q -
          6 * (up q) ^ 2 * uw q * F₂ q + 6 * (up q) ^ 3 * F₃ q +
          3 * (up q) ^ 2 * uw q * P_pp q - 4 * (up q) ^ 3 * P_pw q +
          (up q) ^ 3 * jetTotalDerivZ Φ 0 P_pp q) =ᶠ[𝓝 y] _ from
          Eventually.of_forall fun _ ↦ rfl)
      dsimp [D_q]
      rw [jetTotalDerivZ_def, show Ψ₃ = _ from rfl,
        fderiv_div_apply_aux hd_num ((fd han_W1).pow 2) (pow_ne_zero 2 hW1_ne), hDq_val]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        ← jetTotalDerivZ_def, hDup, hDuw, hDW1, hDF0, hDF1, hDF2, hDF3]
      dsimp [up, uw, P_p, P_pp, P_w, P_pw, P_ww]; field_simp [hup_ne', hW1_ne]; ring
    exact ⟨hW1_ne, hDq_val, hstep0, hstep1, hstep2, hstep3⟩
  -- Step 5: Deduce `projCotton P_conn 1 0 0 zw + projCotton P_conn 1 0 1 zw * p = 0` on `B_y`!
  have hCotton_lin : ∀ y ∈ B_y,
      projCotton P_conn 1 0 0 (y.1, y.2.1) +
        projCotton P_conn 1 0 1 (y.1, y.2.1) * y.2.2 0 = 0 := by
    intro y hy
    have hDq_loc : ∀ {H₁ H₂}, H₁ =ᶠ[𝓝 y] H₂ → D_q H₁ =ᶠ[𝓝 y] D_q H₂ := fun {H₁ H₂} h ↦
      (h.fderiv (𝕜 := ℂ)).mono fun q hq ↦ by
        dsimp only [D_q]; congr 1; rw [jetTotalDerivZ_def, jetTotalDerivZ_def, hq]
    have h1_ev : D_q Ψ₀ =ᶠ[𝓝 y] Ψ₁ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ (hODE_steps q hq).2.2.1
    have h2_ev : D_q (D_q Ψ₀) =ᶠ[𝓝 y] Ψ₂ := (hDq_loc h1_ev).trans
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ (hODE_steps q hq).2.2.2.1)
    have h3_ev : D_q (D_q (D_q Ψ₀)) =ᶠ[𝓝 y] Ψ₃ := (hDq_loc h2_ev).trans
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ (hODE_steps q hq).2.2.2.2.1)
    have h4_eq : D_q (D_q (D_q (D_q Ψ₀))) y = D_q Ψ₃ y := (hDq_loc h3_ev).self_of_nhds
    have h0_val : D_q (D_q (D_q (D_q Ψ₀))) y = 0 := (hBy hy).2.2.2.1
    rw [h4_eq, (hODE_steps y hy).2.2.2.2.2] at h0_val
    have hden_ne : up y * (jetTotalDerivZ Φ 0 q_slope y) ^ 3 ≠ 0 :=
      mul_ne_zero (hBy hy).2.1 (pow_ne_zero 3 (hBy hy).2.2.1.2)
    have hnum_zero : jetTotalDerivZ Φ 0 (jetTotalDerivZ Φ 0 P_pp) y -
        4 * jetTotalDerivZ Φ 0 P_pw y + 6 * P_ww y - 3 * P_w y * P_pp y -
        P_p y * jetTotalDerivZ Φ 0 P_pp y + 4 * P_p y * P_pw y = 0 :=
      (div_eq_zero_iff.mp h0_val).resolve_right hden_ne
    have hP_y : ∀ γ α β : Fin 2, ∀ᶠ q in 𝓝 (y.1, y.2.1), AnalyticAt ℂ (P_conn γ α β) q :=
      fun γ α β ↦ ((hBy hy).2.2.2.2.1 γ α β).eventually_analyticAt
    have hΦ_y : ∀ᶠ q in 𝓝 y, Φ 0 0 q = thomasJetPoly P_conn 0 0 q :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq ↦ (hBy hq).2.2.2.2.2
    have htresse := tresse_invariant_eq_six_mul_projCotton hP_y hP_symm hP_tr hΦ_y
    rw [htresse] at hnum_zero
    exact (mul_eq_zero.mp hnum_zero).resolve_left (by norm_num)
  -- Vary `p` by `r_y / 2` inside `B_y` to conclude `projCotton = 0` on `ball 0 r_y`!
  have heJ0_1 : (eJ 0).1 = 0 := congr_arg Prod.fst heJ0_zw
  have heJ0_21 : (eJ 0).2.1 = 0 := congr_arg Prod.snd heJ0_zw
  intro δ α β
  filter_upwards [Metric.ball_mem_nhds (0 : (Fin 1 → ℂ) × ℂ) hr_y] with zw hzw
  let p₀ := (eJ 0).2.2
  have hp_mem1 : (zw.1, (zw.2, p₀)) ∈ B_y := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, heJ0_1, heJ0_21]
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hzw
    exact ⟨by simpa [dist_zero_right] using hzw.1, by simpa [dist_zero_right] using hzw.2,
      by simpa [p₀] using hr_y⟩
  let δp : ℂ := ((r_y / 2 : ℝ) : ℂ)
  have hδp_ne : δp ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hp_mem2 : (zw.1, (zw.2, p₀ + fun _ ↦ δp)) ∈ B_y := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, heJ0_1, heJ0_21]
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hzw
    refine ⟨by simpa [dist_zero_right] using hzw.1, by simpa [dist_zero_right] using hzw.2, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left]
    have hn : ‖(fun _ : Fin 1 ↦ δp)‖ = r_y / 2 := by simp [δp, abs_of_pos hr_y]
    rw [hn]; exact half_lt_self hr_y
  have heq1 := hCotton_lin _ hp_mem1
  have heq2 := hCotton_lin _ hp_mem2
  simp only [Pi.add_apply] at heq2
  have hc101 : projCotton P_conn 1 0 1 zw = 0 := by
    have hdiff : projCotton P_conn 1 0 1 zw * δp = 0 := by linear_combination heq2 - heq1
    exact (mul_eq_zero.mp hdiff).resolve_right hδp_ne
  have hc100 : projCotton P_conn 1 0 0 zw = 0 := by simpa [hc101] using heq1
  fin_cases δ <;> fin_cases α <;> fin_cases β <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact projCotton_self P_conn 0 0 zw
  · exact projCotton_self P_conn 0 1 zw
  · rw [projCotton_skew, hc100, neg_zero]; rfl
  · rw [projCotton_skew, hc101, neg_zero]; rfl
  · exact hc100
  · exact hc101
  · exact projCotton_self P_conn 1 0 zw
  · exact projCotton_self P_conn 1 1 zw

end JetCommutatorsAndCotton

end PaperLib.Geometry.Complex.CRHypersurface

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.RegularityFoundation.BedfordTaylorCapacity
public import PaperLib.Geometry.Complex.Pluripotential.GuedjZeriahi
public import PaperLib.Geometry.Kahler.KolodziejCapacity.RooftopSiciakEnvelope

import Mathlib.Analysis.InnerProductSpace.Spectrum
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejAtlas
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential
import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAmpere
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Global Bedford–Taylor Capacity and Berman Penalized Monge–Ampère

This module develops the global Bedford–Taylor capacity and Berman's penalized Monge–Ampère
approximation on compact Kähler manifolds `(M, σ)` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Smooth maximum principle & determinant monotonicity**: global extremum sign tests for
   `realIDelDelBar` (`realIDelDelBar_nonpos_of_isMax`, `realIDelDelBar_nonneg_of_isMin`),
   pointwise `maRatio` monotonicity (`maRatio_le_of_pointwise_le`), and uniform chart-wise
   comparison of smooth `(1,1)`-forms (`exists_pos_smul_ge_eval₂`).
2. **Berman's penalized Monge–Ampère approximation**: unconditional smooth solutions `φ_β` to
   `(σ + i∂∂̄ φ_β)^n = e^{β(φ_β - h)} σ^n` via `aubinYau_mongeAmpere_pos`, satisfying sharp
   two-sided `C^0` bounds and exponential contact-set decay.
3. **Global Bedford–Taylor capacity & Portmanteau equality**: `bedfordTaylorCap hσ S` over
   bounded `IsFullMassMASolution` potentials and equality `bedfordTaylorCap hσ U =
   kahlerMongeAmpereCap hσ U` on every open set `U ⊆ M`.

## Main definitions

* `PaperLib.Geometry.Kahler.KolodziejCapacity.IsBoundedKahlerPSH`: bounded global `σ`-PSH
  functions.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.bedfordTaylorCap`: global Bedford–Taylor capacity
  defined over bounded full-mass Monge–Ampère potentials.

## Main results

* `PaperLib.Geometry.Kahler.KolodziejCapacity.existsUnique_bermanPenalizedSol`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.bermanPenalizedSol_le_add_div`: Berman's penalized
  Monge–Ampère approximation and uniform estimates.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.bedfordTaylorCap_eq_kahlerMongeAmpereCap_of_isOpen`:
  Portmanteau equality between smooth and bounded-pluripotential capacities on open sets.

## References

* E. Bedford and B. A. Taylor, *A new capacity for plurisubharmonic functions*, Acta Math. 149
  (1982), 1–40.
* R. J. Berman, *A thermodynamical formalism for Monge–Ampère equations, Moser–Trudinger
  inequalities and Kähler–Einstein metrics*, Adv. Math. 248 (2013), 1254–1297.
* V. Guedj and A. Zeriahi, *Intrinsic capacities on compact Kähler manifolds*, J. Geom. Anal. 15
  (2005), 607–639.

## Tags

Kahler manifold, Bedford-Taylor capacity, Berman penalization, Portmanteau theorem
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology TauCeti
open PaperLib.Geometry.Complex.Pluripotential
open scoped ContDiff ENNReal Manifold NNReal Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Kahler.KolodziejCapacity

/-! ### 1. Maximum Principle for `realIDelDelBar` and Monge–Ampère Determinant Monotonicity -/

section SmoothMaxPrinciple

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma realIDelDelBar_eval_J_eq_re_leviForm
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) (v : TangentSpace 𝓘(ℝ, E) x₀) :
    (realIDelDelBar E φ).1 x₀ ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v] =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
        (extChartAt 𝓘(ℂ, E) x₀ x₀) (v : E) (v : E)).re := by
  let vE : E := v
  have hself : RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) =
      (realIDelDelBar E φ).1 x₀ :=
    RoughForm.inChartAt_extChartAt_self (realIDelDelBar E φ).1 x₀
  have hJv : (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v : E) = Complex.I • vE :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x₀ v
  have hvec : ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v] =
      ![vE, Complex.I • vE] := by
    ext i; fin_cases i
    · rfl
    · exact hJv
  rw [← hself, hvec]
  exact realIDelDelBar_inChartAt_eval_I φ x₀ (mem_extChartAt_target x₀) vE vE

private lemma deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hmax : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hg_c1 : ContDiffAt ℝ 1 (deriv g) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp 0
      (hg.fderiv_right (m := 1) (by norm_num))
  have hderiv2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hg_c1.differentiableAt one_ne_zero).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv2
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < t⁻¹ • (deriv g (0 + t) - deriv g 0) :=
    hslope.eventually (Ioi_mem_nhds hlt)
  have hdiff_ev : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ g t :=
    (hg.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hmem : {t : ℝ | g t ≤ g 0 ∧ DifferentiableAt ℝ g t ∧
      (t ≠ 0 → 0 < t⁻¹ • (deriv g (0 + t) - deriv g 0))} ∈ 𝓝 0 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → 0 < t⁻¹ • (deriv g (0 + t) - deriv g 0) :=
      eventually_nhdsWithin_iff.mp hpos_ev
    exact hmax.and (hdiff_ev.and h1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  set a : ℝ := δ / 2
  have ha_def : a = δ / 2 := rfl
  have ha_pos : 0 < a := half_pos hδ_pos
  have hcont : ContinuousOn g (Set.Icc 0 a) := fun t ht ↦
    (hδ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, ha_def]))).2.1.continuousAt
        |>.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 a) := fun t ht ↦
    (hδ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]; linarith [ht.2, ha_def]))).2.1
        |>.differentiableWithinAt
  obtain ⟨c, hc, hslope_eq⟩ := exists_deriv_eq_slope g ha_pos hcont hdiff
  have hc_ball : c ∈ Metric.ball 0 δ := Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]; linarith [hc.2, ha_def])
  have hc_pos_deriv : 0 < deriv g c := by
    have h := (hδ hc_ball).2.2 hc.1.ne'
    rw [zero_add, hd0, sub_zero, smul_eq_mul] at h
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc.1)).mp h
  have ha_le : g a ≤ g 0 := (hδ (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ha_pos.le]; linarith [ha_def]))).1
  have hslope_nonpos : (g a - g 0) / (a - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- **Second derivative test for `i∂∂̄ φ` at a global maximum**: if `φ` attains its global
maximum at `x₀`, then `(realIDelDelBar E φ).eval₂ x₀ v (J x₀ v) ≤ 0` for all `v`. -/
theorem realIDelDelBar_nonpos_of_isMax
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {x₀ : M} (hmax : ∀ y : M, φ y ≤ φ x₀)
    (v : TangentSpace 𝓘(ℝ, E) x₀) :
    (realIDelDelBar E φ).eval₂ x₀ v
      (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v) ≤ 0 := by
  let vE : E := v
  rw [SmoothBundleForm.eval₂_apply, realIDelDelBar_eval_J_eq_re_leviForm φ x₀ v]
  change 2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
    (extChartAt 𝓘(ℂ, E) x₀ x₀) vE vE).re ≤ 0
  rw [re_leviForm_apply]
  set e := extChartAt 𝓘(ℂ, E) x₀
  set z₀ := e x₀
  set f : E → ℝ := φ ∘ e.symm
  have hf_c2 : ContDiffAt ℝ 2 f z₀ := by
    have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
        (extChartAt 𝓘(ℝ, E) x₀).target :=
      φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
    have hcd := (contMDiffOn_iff_contDiffOn.mp hsm) z₀ (mem_extChartAt_target x₀)
    exact (hcd.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀))).of_le (by simp)
  have hf_max : IsLocalMax f z₀ := by
    refine Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀)) fun y _ ↦ ?_
    change φ (e.symm y) ≤ φ (e.symm z₀)
    rw [e.left_inv (mem_extChartAt_source x₀)]
    exact hmax _
  have hdir (w : E) : fderiv ℝ (fderiv ℝ f) z₀ w w ≤ 0 := by
    let γ : ℝ → E := fun t ↦ z₀ + t • w
    have hγ_sm : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hf_c2' : ContDiffAt ℝ 2 f (γ 0) := hγ0.symm ▸ hf_c2
    have hg_c2 : ContDiffAt ℝ 2 (f ∘ γ) 0 := hf_c2'.comp 0 hγ_sm.contDiffAt
    have hf_max' : IsLocalMax f (γ 0) := hγ0.symm ▸ hf_max
    have hg_max : IsLocalMax (f ∘ γ) 0 :=
      hf_max'.comp_of_tendsto hγ_sm.continuous.continuousAt.tendsto
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ w t := fun t ↦ by
      have h := (hasDerivAt_const t z₀).add ((hasDerivAt_id t).smul_const w)
      simpa [γ, Pi.add_def] using h
    have h1 : deriv (f ∘ γ) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (γ t) w := by
      have hf_diff : ∀ᶠ y : E in 𝓝 z₀, DifferentiableAt ℝ f y :=
        hf_c2.eventually (by simp) |>.mono fun y hy ↦ hy.differentiableAt (by norm_num)
      filter_upwards [(hγ0 ▸ hγ_sm.continuous.continuousAt.tendsto).eventually hf_diff] with t ht
      exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
    have h2 : deriv (deriv (f ∘ γ)) 0 = fderiv ℝ (fderiv ℝ f) z₀ w w := by
      rw [h1.deriv_eq]
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z₀ :=
        (hf_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hg : HasFDerivAt (fun y ↦ fderiv ℝ f y w)
          ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) z₀)) (γ 0) := by
        rw [hγ0]
        exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z₀ hfd_diff.hasFDerivAt
      simpa [Function.comp_def] using (hg.comp_hasDerivAt (0 : ℝ) (hγ_deriv 0)).deriv
    rw [← h2]
    exact deriv_deriv_nonpos_of_isLocalMax hg_c2 hg_max
  have h1 := hdir vE
  have h2 := hdir (Complex.I • vE)
  linarith

/-- **Second derivative test for `i∂∂̄ φ` at a global minimum**: if `φ` attains its global
minimum at `x₀`, then `0 ≤ (realIDelDelBar E φ).eval₂ x₀ v (J x₀ v)` for all `v`. -/
theorem realIDelDelBar_nonneg_of_isMin
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {x₀ : M} (hmin : ∀ y : M, φ x₀ ≤ φ y)
    (v : TangentSpace 𝓘(ℝ, E) x₀) :
    0 ≤ (realIDelDelBar E φ).eval₂ x₀ v
      (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v) := by
  have h := realIDelDelBar_nonpos_of_isMax (-φ) (fun y ↦ neg_le_neg (hmin y)) v
  rw [map_neg] at h
  simp only [SmoothBundleForm.eval₂_apply, Submodule.coe_neg, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply] at h
  rw [SmoothBundleForm.eval₂_apply]
  linarith

variable [FiniteDimensional ℂ E] {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Positive homogeneity of `maRatio`**: `maRatio hσ (c • τ) hn x = c ^ n * maRatio hσ τ hn x`. -/
theorem maRatio_smul (hσ : σ.IsKahler E) (τ : SmoothTwoForm 𝓘(ℝ, E) M)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (c : ℝ) (x : M) :
    hσ.maRatio (c • τ) hn x = c ^ n * hσ.maRatio τ hn x := by
  refine hσ.maRatio_eq_of_wedgePow_eq hn (f := fun y ↦ c ^ n * hσ.maRatio τ hn y) (fun y ↦ ?_) x
  rw [SmoothForm.wedgePow_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.wedgePow_smul, ← SmoothForm.wedgePow_apply,
    hσ.wedgePow_eq_maRatio_smul τ hn y, smul_smul]

/-- **Pointwise Monge–Ampère determinant monotonicity**: if two Kähler forms satisfy
`τ₁.eval₂ x v (J x v) ≤ τ₂.eval₂ x v (J x v)` for all tangent vectors `v` at `x`, then
`hσ.maRatio τ₁ hn x ≤ hσ.maRatio τ₂ hn x`. -/
theorem maRatio_le_of_pointwise_le (hσ : σ.IsKahler E)
    {τ₁ τ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ₁ : τ₁.IsKahler E) (hτ₂ : τ₂.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M)
    (hle : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      τ₁.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
        τ₂.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v)) :
    hσ.maRatio τ₁ hn x ≤ hσ.maRatio τ₂ hn x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hnR : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  let g₁ := hτ₁.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric
  let g₂ := hτ₂.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric
  have hg₂_add_left (u₁ u₂ v : TangentSpace 𝓘(ℝ, E) x) :
      g₂.inner x (u₁ + u₂) v = g₂.inner x u₁ v + g₂.inner x u₂ v := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    exact inner_add_left u₁ u₂ v
  have hg₂_add_right (u v₁ v₂ : TangentSpace 𝓘(ℝ, E) x) :
      g₂.inner x u (v₁ + v₂) = g₂.inner x u v₁ + g₂.inner x u v₂ := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    exact inner_add_right u v₁ v₂
  have hg₂_smul_left (r : ℝ) (u v : TangentSpace 𝓘(ℝ, E) x) :
      g₂.inner x (r • u) v = r * g₂.inner x u v := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    exact real_inner_smul_left u v r
  have hg₂_smul_right (r : ℝ) (u v : TangentSpace 𝓘(ℝ, E) x) :
      g₂.inner x u (r • v) = r * g₂.inner x u v := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    exact real_inner_smul_right u v r
  have hg₂_symm (u v : TangentSpace 𝓘(ℝ, E) x) : g₂.inner x u v = g₂.inner x v u := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    exact real_inner_comm v u
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₁⟩
  let toDual := InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)
  let B₂_lin : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] StrongDual ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    { toFun := fun u ↦
        ({ toFun := fun v ↦ g₂.inner x u v
           map_add' := fun v₁ v₂ ↦ hg₂_add_right u v₁ v₂
           map_smul' := fun r v ↦ by simp [hg₂_smul_right] } :
          TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by ext v; exact hg₂_add_left u₁ u₂ v
      map_smul' := fun r u ↦ by ext v; exact hg₂_smul_left r u v }
  let T : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    toDual.symm.toLinearMap.comp B₂_lin
  have hT_inner (u v : TangentSpace 𝓘(ℝ, E) x) :
      inner ℝ (T u) v = hτ₂.toContMDiffRiemannianMetric.inner x u v := by
    change inner ℝ (toDual.symm (B₂_lin u)) v = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hT_symm : T.IsSymmetric := fun u v ↦ by
    rw [hT_inner u v, real_inner_comm, hT_inner v u]
    exact hg₂_symm u v
  let b : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    hT_symm.eigenvectorBasis hnR
  let lam : Fin (2 * n) → ℝ := hT_symm.eigenvalues hnR
  have hlam_ge (i : Fin (2 * n)) : 1 ≤ lam i := by
    have heig := hT_symm.apply_eigenvectorBasis hnR i
    have h1 : lam i = inner ℝ (T (b i)) (b i) := by
      rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      simp [lam]
    rw [h1, hT_inner]
    have h2 : hτ₁.toContMDiffRiemannianMetric.inner x (b i) (b i) = 1 := by
      change inner ℝ (b i) (b i) = 1
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
    rw [← h2, SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ₁,
      SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ₂]
    exact hle (b i)
  have hlam_pos (i : Fin (2 * n)) : 0 < lam i := lt_of_lt_of_le zero_lt_one (hlam_ge i)
  have hinner2_b (i j : Fin (2 * n)) :
      g₂.inner x (b i) (b j) = if i = j then lam i else 0 := by
    change hτ₂.toContMDiffRiemannianMetric.inner x (b i) (b j) = _
    rw [← hT_inner, hT_symm.apply_eigenvectorBasis hnR i, real_inner_smul_left]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      simp [lam]
    · rw [ite_eq_right hij, b.orthonormal.2 hij]; ring
  have hvol1 : |(τ₁.volumeForm n).1 x b| = 1 := by
    have h1 := congrFun (hτ₁.volumeForm_eq_riemannianVolumeForm hn) x
    change (τ₁.volumeForm n).1 x = riemannianVolumeForm o x at h1
    rw [h1]
    exact abs_riemannianVolumeForm_apply_orthonormal o x b
  let c : Fin (2 * n) → ℝ := fun i ↦ (Real.sqrt (lam i))⁻¹
  have hc_pos (i : Fin (2 * n)) : 0 < c i := inv_pos.mpr (Real.sqrt_pos.mpr (hlam_pos i))
  have hvol2_scaled : |(τ₂.volumeForm n).1 x (fun i ↦ c i • b i)| = 1 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₂⟩
    have horth2 : Orthonormal ℝ (fun i : Fin (2 * n) ↦ c i • b i) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [real_inner_smul_left, real_inner_smul_right]
      change c i * (c j * g₂.inner x (b i) (b j)) = if i = j then 1 else 0
      rw [hinner2_b i j]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
          Real.mul_self_sqrt (hlam_pos i).le
        dsimp only [c]
        field_simp [(Real.sqrt_pos.mpr (hlam_pos i)).ne']
        nlinarith [hsq]
      · rw [ite_eq_right hij, ite_eq_right hij]; ring
    have hspan2 : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin (2 * n) ↦ c i • b i) := by
      have hcard : Fintype.card (Fin (2 * n)) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
        rw [Fintype.card_fin, hnR]
      exact (Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card horth2.linearIndependent).trans hcard)).ge
    let b₂_basis : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      Module.Basis.mk horth2.linearIndependent hspan2
    have hb₂_basis_coe : (b₂_basis : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) =
        fun i ↦ c i • b i := by
      funext i; simp [b₂_basis]
    let b₂ : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      b₂_basis.toOrthonormalBasis (by rwa [hb₂_basis_coe])
    have hb₂_coe : (b₂ : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) = fun i ↦ c i • b i := by
      funext i; simp [b₂, b₂_basis]
    have h2 := congrFun (hτ₂.volumeForm_eq_riemannianVolumeForm hn) x
    change (τ₂.volumeForm n).1 x = riemannianVolumeForm o x at h2
    rw [← hb₂_coe, h2]
    exact abs_riemannianVolumeForm_apply_orthonormal o x b₂
  have hscale : (τ₂.volumeForm n).1 x (fun i ↦ c i • b i) =
      (∏ i : Fin (2 * n), c i) * (τ₂.volumeForm n).1 x b := by
    simpa [smul_eq_mul] using ((τ₂.volumeForm n).1 x).toAlternatingMap.map_smul_univ c b
  have hprod_le : ∏ i : Fin (2 * n), c i ≤ 1 := by
    suffices ∀ s : Finset (Fin (2 * n)), ∏ i ∈ s, c i ≤ 1 from this Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : c a ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (hlam_ge a))
      have hs_nn : 0 ≤ ∏ i ∈ s, c i := Finset.prod_nonneg fun i _ ↦ (hc_pos i).le
      nlinarith
  have hprod_pos : 0 < ∏ i : Fin (2 * n), c i := Finset.prod_pos fun i _ ↦ hc_pos i
  have hvol2_ge : 1 ≤ |(τ₂.volumeForm n).1 x b| := by
    rw [hscale, abs_mul, abs_of_pos hprod_pos] at hvol2_scaled
    have hnn : 0 ≤ |(τ₂.volumeForm n).1 x b| := abs_nonneg _
    nlinarith
  have hv1 := congrArg (fun f : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ |f b|)
    (hσ.volumeForm_eq_maRatio_smul τ₁ hn x)
  have hv2 := congrArg (fun f : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ |f b|)
    (hσ.volumeForm_eq_maRatio_smul τ₂ hn x)
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (hσ.maRatio_pos hτ₁ hn x), abs_of_pos (hσ.maRatio_pos hτ₂ hn x)] at hv1 hv2
  have hσb_pos : 0 < |(σ.volumeForm n).1 x b| := by
    by_contra h0
    have h0' : |(σ.volumeForm n).1 x b| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    rw [h0', mul_zero] at hv1
    linarith [hvol1]
  nlinarith [hvol1, hvol2_ge, hv1, hv2]

/-- **Uniform chart-wise domination of a smooth 2-form by a Kähler form**: on a compact
Hausdorff complex manifold `(M, σ)` of positive complex dimension, for any smooth 2-form `τ`
there exists `A ≥ 0` such that `|τ.eval₂ x v (J x v)| ≤ A * σ.eval₂ x v (J x v)` everywhere. -/
theorem exists_pos_smul_ge_eval₂ [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) (hn0 : 0 < Module.finrank ℂ E) (τ : SmoothTwoForm 𝓘(ℝ, E) M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      |τ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v)| ≤
        A * σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) hn0
  by_cases hM : Nonempty M
  · obtain ⟨A_atlas⟩ := TauCeti.exists_holomorphicAtlas E M
    have hchart_bound : ∀ i : Fin A_atlas.nCharts, ∃ A_i : ℝ, 0 ≤ A_i ∧
        ∀ z ∈ A_atlas.closedBall₁ i, ∀ w : E,
          |RoughForm.inChartAt τ.1 (A_atlas.center i) z ![w, Complex.I • w]| ≤
            A_i * RoughForm.inChartAt σ.1 (A_atlas.center i) z ![w, Complex.I • w] := by
      intro i
      let x₀ := A_atlas.center i
      let K_i : Set E := A_atlas.closedBall₁ i
      have hK_comp : IsCompact K_i := isCompact_closedBall _ _
      have hK_ne : K_i.Nonempty := ⟨A_atlas.chart i x₀, mem_closedBall_self (A_atlas.r_pos i).le⟩
      have hK_sub : K_i ⊆ (extChartAt 𝓘(ℝ, E) x₀).target := fun z hz ↦ by
        have h1 := ((closedBall_subset_closedBall (by linarith [A_atlas.r_pos i])).trans
          (A_atlas.ball_subset i)) hz
        rw [extChartAt_target]
        exact ⟨h1, Set.mem_range_self _⟩
      have hK_int : K_i ⊆ interior (extChartAt 𝓘(ℝ, E) x₀).target :=
        (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).interior_eq.symm ▸ hK_sub
      let S : Set E := Metric.sphere (0 : E) 1
      have hS_comp : IsCompact S := isCompact_sphere 0 1
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
      let w₀ : E := (‖v₀‖⁻¹) • v₀
      have hS_ne : S.Nonempty := ⟨w₀, by
        simp [S, w₀, norm_smul, hv₀]⟩
      let KS : Set (E × E) := K_i ×ˢ S
      have hKS_comp : IsCompact KS := hK_comp.prod hS_comp
      have hKS_ne : KS.Nonempty := hK_ne.prod hS_ne
      have hcont_in : ∀ (τ₀ : SmoothTwoForm 𝓘(ℝ, E) M),
          ContinuousOn (fun p : E × E ↦ RoughForm.inChartAt τ₀.1 x₀ p.1 ![p.2, Complex.I • p.2])
            KS := fun τ₀ ↦ by
        have _ : IsManifold 𝓘(ℝ, E) (∞ : ℕ∞ω) M := IsManifold.restrictScalars ℝ ‹_›
        have _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
        have _ : IsManifold 𝓘(ℝ, E) ((∞ : ℕ∞ω) + 1) M :=
          IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
        have hcd := (τ₀.isSmoothForm.contDiffOn_inChartAt_interior_target x₀).continuousOn.mono
          hK_int
        rw [Metric.continuousOn_iff]
        intro ⟨z₁, w₁⟩ ⟨hz₁, _⟩ ε hε
        let f : E → E [⋀^Fin 2]→L[ℝ] ℝ := RoughForm.inChartAt τ₀.1 x₀
        have hw_cont : Continuous fun w : E ↦ f z₁ ![w, Complex.I • w] :=
          (f z₁).cont.comp (continuous_pi fun j ↦ by
            fin_cases j
            · exact continuous_id
            · exact continuous_const.smul continuous_id)
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hw_cont.continuousAt (ε / 2)
          (half_pos hε)
        let M_w : ℝ := (‖w₁‖ + 1) ^ 2 + 1
        have hM_w_pos : 0 < M_w := by positivity
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp hcd z₁ hz₁ ((ε / 2) / M_w)
          (div_pos (half_pos hε) hM_w_pos)
        refine ⟨min (min δ₁ 1) δ₂, lt_min (lt_min hδ₁_pos zero_lt_one) hδ₂_pos, ?_⟩
        rintro ⟨z, w⟩ ⟨hz, _⟩ hdist
        rw [Prod.dist_eq] at hdist
        have hdz : dist z z₁ < δ₂ :=
          (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
        have hdw1 : dist w w₁ < δ₁ :=
          (le_max_right _ _).trans_lt
            (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hdw_one : dist w w₁ < 1 :=
          (le_max_right _ _).trans_lt
            (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        have hw_bd : ‖w‖ ≤ ‖w₁‖ + 1 := by
          have : ‖w - w₁‖ < 1 := by simpa [dist_eq_norm] using hdw_one
          linarith [norm_sub_norm_le w w₁]
        have hterm1 : ‖(f z - f z₁) ![w, Complex.I • w]‖ < ε / 2 := by
          have hle := (f z - f z₁).le_opNorm ![w, Complex.I • w]
          have hprod : ∏ j : Fin 2, ‖(![w, Complex.I • w] : Fin 2 → E) j‖ = ‖w‖ ^ 2 := by
            simp [Fin.prod_univ_two, norm_smul, Complex.norm_I, sq]
          rw [hprod] at hle
          have hfz : ‖f z - f z₁‖ < (ε / 2) / M_w := by
            simpa [dist_eq_norm] using hδ₂ z hz hdz
          have hw_sq : ‖w‖ ^ 2 < M_w := by
            have h1 : ‖w‖ ^ 2 ≤ (‖w₁‖ + 1) ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg w₁]
            dsimp only [M_w]; linarith
          calc ‖(f z - f z₁) ![w, Complex.I • w]‖
              ≤ ‖f z - f z₁‖ * ‖w‖ ^ 2 := hle
            _ < ((ε / 2) / M_w) * M_w := by
                rcases eq_or_lt_of_le (norm_nonneg (f z - f z₁)) with h0 | _hpos
                · rw [← h0, zero_mul]; exact div_pos (half_pos hε) hM_w_pos |>.trans_le
                    (by nlinarith [mul_div_cancel₀ (ε / 2) hM_w_pos.ne'])
                · exact mul_lt_mul' hfz.le hw_sq (sq_nonneg _) (div_pos (half_pos hε) hM_w_pos)
            _ = ε / 2 := div_mul_cancel₀ _ hM_w_pos.ne'
        have hterm2 : dist (f z₁ ![w, Complex.I • w]) (f z₁ ![w₁, Complex.I • w₁]) < ε / 2 :=
          hδ₁ hdw1
        rw [Real.dist_eq] at hterm2 ⊢
        rw [Real.norm_eq_abs] at hterm1
        have hdiff : f z ![w, Complex.I • w] - f z₁ ![w₁, Complex.I • w₁] =
            (f z - f z₁) ![w, Complex.I • w] +
              (f z₁ ![w, Complex.I • w] - f z₁ ![w₁, Complex.I • w₁]) := by
          simp [ContinuousAlternatingMap.sub_apply]
        rw [hdiff]
        exact (abs_add_le _ _).trans_lt (by linarith)
      have hσ_pos_on : ∀ p ∈ KS,
          0 < RoughForm.inChartAt σ.1 x₀ p.1 ![p.2, Complex.I • p.2] := by
        intro ⟨z, w⟩ ⟨hz, hw⟩
        have hz_t : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := hK_sub hz
        have hw_ne : w ≠ 0 := by
          intro h0
          simp only [S, mem_sphere_zero_iff_norm, h0, norm_zero] at hw
          linarith
        rw [RoughForm.inChartAt_apply]
        dsimp only
        let L := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z
        let v : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm z) := L w
        have hv_ne : v ≠ 0 := by
          intro hv0
          have hsymm_open : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
            (isOpen_extChartAt_target x₀).mem_nhds hz_t
          have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
            ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).mdifferentiableOn
              (by simp) z hz_t).mdifferentiableAt hsymm_open
          have hchart_open : (chartAt E x₀).source ∈
              𝓝 ((extChartAt 𝓘(ℝ, E) x₀).symm z) := by
            rw [← extChartAt_source 𝓘(ℝ, E) x₀]
            exact (isOpen_extChartAt_source x₀).mem_nhds ((extChartAt 𝓘(ℝ, E) x₀).map_target hz_t)
          have hchart_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
              ((extChartAt 𝓘(ℝ, E) x₀).symm z) :=
            ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀)).mdifferentiableOn
              (by simp) _ ((extChartAt_source 𝓘(ℝ, E) x₀) ▸
                (extChartAt 𝓘(ℝ, E) x₀).map_target hz_t)).mdifferentiableAt hchart_open
          have hcomp_id : (extChartAt 𝓘(ℝ, E) x₀) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm =ᶠ[𝓝 z] id :=
            Filter.eventually_of_mem hsymm_open fun y hy ↦ (extChartAt 𝓘(ℝ, E) x₀).right_inv hy
          have hmf_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀) ∘
              (extChartAt 𝓘(ℝ, E) x₀).symm) z = ContinuousLinearMap.id ℝ E := by
            rw [hcomp_id.mfderiv_eq]
            exact mfderiv_id
          rw [mfderiv_comp z hchart_diff hsymm_diff] at hmf_eq
          have hL_eq : L = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z := by
            dsimp only [L]
            rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
          have hback := congrArg (fun f : E →L[ℝ] E ↦ f w) hmf_eq
          simp only [ContinuousLinearMap.id_apply] at hback
          rw [← hL_eq] at hback
          change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) _) v = w at hback
          rw [hv0, map_zero] at hback
          exact hw_ne hback.symm
        have hJ : L (Complex.I • w) =
            SmoothAlmostComplexStructure.ofComplexManifold E M
              ((extChartAt 𝓘(ℝ, E) x₀).symm z) v := by
          have h1 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E)
            ((extChartAt 𝓘(ℝ, E) x₀).symm z) v
          have hsmul := TauCeti.mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hz_t
            Complex.I w
          exact hsmul.trans h1.symm
        have harg : (fun j : Fin 2 ↦ L (![w, Complex.I • w] j)) =
            ![v, SmoothAlmostComplexStructure.ofComplexManifold E M
              ((extChartAt 𝓘(ℝ, E) x₀).symm z) v] := by
          ext j; fin_cases j
          · rfl
          · exact hJ
        rw [harg, ← SmoothBundleForm.eval₂_apply]
        exact (SmoothTwoForm.tames_iff.mp hσ.tames) _ v hv_ne
      obtain ⟨p_min, hp_min, hmin⟩ := hKS_comp.exists_isMinOn hKS_ne (hcont_in σ)
      obtain ⟨p_max, _, hmax⟩ := hKS_comp.exists_isMaxOn hKS_ne (hcont_in τ).abs
      let c_i : ℝ := RoughForm.inChartAt σ.1 x₀ p_min.1 ![p_min.2, Complex.I • p_min.2]
      let M_i : ℝ := |RoughForm.inChartAt τ.1 x₀ p_max.1 ![p_max.2, Complex.I • p_max.2]|
      have hc_pos : 0 < c_i := hσ_pos_on p_min hp_min
      have hM_nn : 0 ≤ M_i := abs_nonneg _
      refine ⟨M_i / c_i, div_nonneg hM_nn hc_pos.le, fun z hz w ↦ ?_⟩
      by_cases hw0 : w = 0
      · subst hw0
        have hzero : (![(0 : E), Complex.I • (0 : E)] : Fin 2 → E) = 0 := by
          ext j; fin_cases j <;> simp
        rw [hzero]
        simp [ContinuousAlternatingMap.map_zero]
      · have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let u : E := (‖w‖⁻¹) • w
        have hu_mem : (z, u) ∈ KS := ⟨hz, by
          simp only [S, mem_sphere_zero_iff_norm, u, norm_smul, norm_inv, norm_norm]
          field_simp [hw_norm.ne']⟩
        have hscale : ∀ (τ₀ : SmoothTwoForm 𝓘(ℝ, E) M),
            RoughForm.inChartAt τ₀.1 x₀ z ![w, Complex.I • w] =
              ‖w‖ ^ 2 * RoughForm.inChartAt τ₀.1 x₀ z ![u, Complex.I • u] := fun τ₀ ↦ by
          have hw_eq : ![w, Complex.I • w] = fun j : Fin 2 ↦ ‖w‖ • (![u, Complex.I • u] j) := by
            ext j; fin_cases j
            · simp [u, smul_smul, hw_norm.ne']
            · simp [u, smul_comm ‖w‖ Complex.I, smul_smul, hw_norm.ne']
          rw [hw_eq, (RoughForm.inChartAt τ₀.1 x₀ z).map_smul_univ (fun _ ↦ ‖w‖)]
          simp [sq]
        rw [hscale τ, hscale σ, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
        have hτ_le : |RoughForm.inChartAt τ.1 x₀ z ![u, Complex.I • u]| ≤ M_i :=
          isMaxOn_iff.1 hmax (z, u) hu_mem
        have hc_le : c_i ≤ RoughForm.inChartAt σ.1 x₀ z ![u, Complex.I • u] :=
          isMinOn_iff.1 hmin (z, u) hu_mem
        have hdiv_le : |RoughForm.inChartAt τ.1 x₀ z ![u, Complex.I • u]| ≤
            (M_i / c_i) * RoughForm.inChartAt σ.1 x₀ z ![u, Complex.I • u] := by
          calc |RoughForm.inChartAt τ.1 x₀ z ![u, Complex.I • u]|
              ≤ M_i := hτ_le
            _ = (M_i / c_i) * c_i := by field_simp [hc_pos.ne']
            _ ≤ (M_i / c_i) * RoughForm.inChartAt σ.1 x₀ z ![u, Complex.I • u] :=
                mul_le_mul_of_nonneg_left hc_le (div_nonneg hM_nn hc_pos.le)
        nlinarith [sq_nonneg ‖w‖]
    choose A_fn hA_nn hA_bound using hchart_bound
    obtain ⟨x_init⟩ := hM
    obtain ⟨i_init, _, _⟩ := A_atlas.cover x_init
    have : Nonempty (Fin A_atlas.nCharts) := ⟨i_init⟩
    refine ⟨Finset.univ.sup' Finset.univ_nonempty A_fn,
      (hA_nn i_init).trans (Finset.le_sup' A_fn (Finset.mem_univ i_init)), fun x v ↦ ?_⟩
    obtain ⟨i, hx_s_chart, hxi⟩ := A_atlas.cover x
    let x₀ := A_atlas.center i
    let z : E := A_atlas.chart i x
    have hz_ball : z ∈ A_atlas.closedBall₁ i := ball_subset_closedBall hxi
    have hz_t : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by
      have h1 := (A_atlas.ball₁_subset_target i) hxi
      rw [extChartAt_target]
      exact ⟨h1, Set.mem_range_self _⟩
    have hx_s : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by
      rw [extChartAt_source]; exact hx_s_chart
    let w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x v
    have hL_apply : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) z w = v := by
      rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
      have hsymm_open : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
        (isOpen_extChartAt_target x₀).mem_nhds hz_t
      have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).mdifferentiableOn
          (by simp) z hz_t).mdifferentiableAt hsymm_open
      have hchart_open : (chartAt E x₀).source ∈ 𝓝 x := by
        rw [← extChartAt_source 𝓘(ℝ, E) x₀]
        exact (isOpen_extChartAt_source x₀).mem_nhds hx_s
      have hchart_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x :=
        ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀)).mdifferentiableOn
          (by simp) x hx_s_chart).mdifferentiableAt hchart_open
      have hcomp_id : (extChartAt 𝓘(ℝ, E) x₀).symm ∘ (extChartAt 𝓘(ℝ, E) x₀) =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hx_s)
          fun y hy ↦ (extChartAt 𝓘(ℝ, E) x₀).left_inv hy
      have hmf_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm ∘
          (extChartAt 𝓘(ℝ, E) x₀)) x = ContinuousLinearMap.id ℝ E := by
        rw [hcomp_id.mfderiv_eq]
        exact mfderiv_id
      have hz_eq : (extChartAt 𝓘(ℝ, E) x₀) x = z := rfl
      rw [mfderiv_comp x (hz_eq ▸ hsymm_diff) hchart_diff] at hmf_eq
      have hback := congrArg (fun f : E →L[ℝ] E ↦ f v) hmf_eq
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z) w = v at hback
      exact hback
    have hL_J : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) z (Complex.I • w) =
        SmoothAlmostComplexStructure.ofComplexManifold E M x v := by
      have hsmul := TauCeti.mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hz_t
        Complex.I w
      have h1 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
      rw [hL_apply] at hsmul
      exact hsmul.trans h1.symm
    have hform_eq (τ₀ : SmoothTwoForm 𝓘(ℝ, E) M) :
        τ₀.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
          RoughForm.inChartAt τ₀.1 x₀ z ![w, Complex.I • w] := by
      rw [RoughForm.inChartAt_apply]
      have hsymm_x : (extChartAt 𝓘(ℝ, E) x₀).symm z = x :=
        (extChartAt 𝓘(ℝ, E) x₀).left_inv hx_s
      have harg : (fun j : Fin 2 ↦
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z
            (![w, Complex.I • w] j)) =
          ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v] := by
        ext j; fin_cases j
        · exact hL_apply
        · exact hL_J
      rw [harg, hsymm_x, SmoothBundleForm.eval₂_apply]
    rw [hform_eq τ, hform_eq σ]
    have hAi := hA_bound i z hz_ball w
    have hσ_nn : 0 ≤ RoughForm.inChartAt σ.1 x₀ z ![w, Complex.I • w] := by
      rw [← hform_eq σ]
      by_cases hv0 : v = 0
      · subst hv0
        simp
      · exact ((SmoothTwoForm.tames_iff.mp hσ.tames) x v hv0).le
    have hle_sup : A_fn i ≤ Finset.univ.sup' Finset.univ_nonempty A_fn :=
      Finset.le_sup' A_fn (Finset.mem_univ i)
    exact hAi.trans (mul_le_mul_of_nonneg_right hle_sup hσ_nn)
  · exact ⟨0, le_rfl, fun x ↦ False.elim (hM ⟨x⟩)⟩

end SmoothMaxPrinciple

/-! ### 2. Bounded `σ`-PSH Potentials and Berman Penalized Monge–Ampère Solutions -/

section BoundedAndBerman

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Bounded `σ`-plurisubharmonic functions** `PSH(M, σ) ∩ L^∞(M)`. -/
def IsBoundedKahlerPSH [MeasurableSpace M] [LindelofSpace M] (hσ : σ.IsKahler E)
    (u : M → EReal) : Prop :=
  IsKahlerPSH hσ u ∧ ∃ m M₀ : ℝ, ∀ x : M, (m : EReal) ≤ u x ∧ u x ≤ (M₀ : EReal)

/-- Equivalence characterization of `IsBoundedKahlerPSH`. -/
theorem isBoundedKahlerPSH_iff [MeasurableSpace M] [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} :
    IsBoundedKahlerPSH hσ u ↔
      IsKahlerPSH hσ u ∧ ∃ m M₀ : ℝ, ∀ x : M, (m : EReal) ≤ u x ∧ u x ≤ (M₀ : EReal) :=
  Iff.rfl

/-- Every real constant function is bounded `σ`-plurisubharmonic. -/
theorem isBoundedKahlerPSH_const [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahler E) (c : ℝ) :
    IsBoundedKahlerPSH hσ (fun _ ↦ (c : EReal)) :=
  ⟨isKahlerPSH_const hσ c, c, c, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- The zero function is bounded `σ`-plurisubharmonic. -/
theorem isBoundedKahlerPSH_zero [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahler E) :
    IsBoundedKahlerPSH hσ 0 :=
  ⟨(isKahlerPSH_zero hσ), 0, 0, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Adding a real constant preserves bounded `σ`-plurisubharmonicity. -/
theorem IsBoundedKahlerPSH.add_const [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {hσ : σ.IsKahler E} {u : M → EReal} (hu : IsBoundedKahlerPSH hσ u) (c : ℝ) :
    IsBoundedKahlerPSH hσ (fun x ↦ u x + (c : EReal)) := by
  obtain ⟨hpsh, m, M₀, hbdd⟩ := hu
  refine ⟨hpsh.add_const c, m + c, M₀ + c, fun x ↦ ?_⟩
  rw [EReal.coe_add, EReal.coe_add]
  exact ⟨add_le_add (hbdd x).1 le_rfl, add_le_add (hbdd x).2 le_rfl⟩

/-- Every bounded `σ`-plurisubharmonic function belongs to `IsLocallyKahlerPSH`. -/
theorem IsBoundedKahlerPSH.isLocallyKahlerPSH [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {hσ : σ.IsKahler E} {u : M → EReal} (hu : IsBoundedKahlerPSH hσ u) :
    IsLocallyKahlerPSH hσ u :=
  IsKahlerPSH.isLocallyKahlerPSH hu.1

/-- **Berman's penalized Monge–Ampère solution**: for any smooth obstacle
`h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` and `β > 0`, there exists a unique `φ_β ∈ σ.kahlerPotentials`
solving `(σ + i∂∂̄ φ_β)^n = e^{β (φ_β - h)} σ^n`. -/
theorem existsUnique_bermanPenalizedSol [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {β : ℝ} (hβ : 0 < β) :
    ∃! φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧
        (σ.perturbedForm φ).wedgePow n =
          SmoothForm.funSMulₗ (expContMDiffMap (β • φ - β • h)) (σ.wedgePow n) := by
  have h1 := hσ.aubinYau_mongeAmpere_pos hn hn1 hβ (-(β • h))
  simpa only [sub_eq_add_neg] using h1

/-- Pointwise Monge–Ampère density identity for a Berman penalized solution:
`hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (β * (φ x - h x))`. -/
theorem bermanPenalizedSol_maRatio_eq (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β : ℝ) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hMA : (σ.perturbedForm φ).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap (β • φ - β • h)) (σ.wedgePow n)) (x : M) :
    hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (β * (φ x - h x)) := by
  refine hσ.maRatio_eq_of_wedgePow_eq hn (f := fun y ↦ Real.exp (β * (φ y - h y))) (fun y ↦ ?_) x
  have hy := congrArg (fun f : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) ↦ f.1 y) hMA
  simpa [SmoothForm.coe_funSMulₗ, expContMDiffMap_apply, mul_sub] using hy

/-- **Lower bound for Berman penalized solutions**: `min_M h ≤ φ x` everywhere. -/
theorem min_le_bermanPenalizedSol [CompactSpace M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {β : ℝ} (hβ : 0 < β)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hMA : (σ.perturbedForm φ).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap (β • φ - β • h)) (σ.wedgePow n))
    {m : ℝ} (hm : ∀ x : M, m ≤ h x) (x : M) :
    m ≤ φ x := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty φ.contMDiff.continuous.continuousOn
  have hmin : ∀ y : M, φ x₀ ≤ φ y := fun y ↦ isMinOn_iff.1 hx₀ y (Set.mem_univ y)
  have hle_pt : ∀ v : TangentSpace 𝓘(ℝ, E) x₀,
      σ.eval₂ x₀ v (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v) ≤
        (σ.perturbedForm φ).eval₂ x₀ v
          (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v) := fun v ↦ by
    rw [SmoothTwoForm.perturbedForm_eval₂]
    linarith [realIDelDelBar_nonneg_of_isMin φ hmin v]
  have hma_ge : 1 ≤ hσ.maRatio (σ.perturbedForm φ) hn x₀ := by
    rw [← hσ.maRatio_self hn x₀]
    exact maRatio_le_of_pointwise_le hσ hσ (hσ.isKahler_perturbedForm_of_mem hφ) hn x₀ hle_pt
  rw [bermanPenalizedSol_maRatio_eq hσ hn h β hMA x₀, Real.one_le_exp_iff] at hma_ge
  have hsub : 0 ≤ φ x₀ - h x₀ := (mul_nonneg_iff_of_pos_left hβ).mp hma_ge
  linarith [hm x₀, hmin x]

/-- **Global upper bound for Berman penalized solutions**: `φ x ≤ max_M h` everywhere. -/
theorem bermanPenalizedSol_le_max [CompactSpace M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {β : ℝ} (hβ : 0 < β)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hMA : (σ.perturbedForm φ).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap (β • φ - β • h)) (σ.wedgePow n))
    {M₀ : ℝ} (hM₀ : ∀ x : M, h x ≤ M₀) (x : M) :
    φ x ≤ M₀ := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨x₁, -, hx₁⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty φ.contMDiff.continuous.continuousOn
  have hmax : ∀ y : M, φ y ≤ φ x₁ := fun y ↦ isMaxOn_iff.1 hx₁ y (Set.mem_univ y)
  have hle_pt : ∀ v : TangentSpace 𝓘(ℝ, E) x₁,
      (σ.perturbedForm φ).eval₂ x₁ v
        (SmoothAlmostComplexStructure.ofComplexManifold E M x₁ v) ≤
        σ.eval₂ x₁ v (SmoothAlmostComplexStructure.ofComplexManifold E M x₁ v) := fun v ↦ by
    rw [SmoothTwoForm.perturbedForm_eval₂]
    linarith [realIDelDelBar_nonpos_of_isMax φ hmax v]
  have hma_le : hσ.maRatio (σ.perturbedForm φ) hn x₁ ≤ 1 := by
    rw [← hσ.maRatio_self hn x₁]
    exact maRatio_le_of_pointwise_le hσ (hσ.isKahler_perturbedForm_of_mem hφ) hσ hn x₁ hle_pt
  rw [bermanPenalizedSol_maRatio_eq hσ hn h β hMA x₁, Real.exp_le_one_iff] at hma_le
  have hsub : φ x₁ - h x₁ ≤ 0 := by nlinarith
  linarith [hM₀ x₁, hmax x]

/-- **Sharp obstacle upper bound for Berman penalized solutions**: if `σ + i∂∂̄ h ≤ A • σ` with
`1 ≤ A`, then `φ x ≤ h x + (n * Real.log A) / β` for every `x : M`. -/
theorem bermanPenalizedSol_le_add_div [CompactSpace M] (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {β : ℝ} (hβ : 0 < β)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hMA : (σ.perturbedForm φ).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap (β • φ - β • h)) (σ.wedgePow n))
    {A : ℝ} (hA : 1 ≤ A)
    (hdom : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      (σ.perturbedForm h).eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
        A * σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v)) (x : M) :
    φ x ≤ h x + (n : ℝ) * Real.log A / β := by
  have : Nonempty M := ⟨x⟩
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  obtain ⟨x₁, -, hx₁⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (φ - h).contMDiff.continuous.continuousOn
  have hmax : ∀ y : M, (φ - h) y ≤ (φ - h) x₁ := fun y ↦ isMaxOn_iff.1 hx₁ y (Set.mem_univ y)
  have hle_pt : ∀ v : TangentSpace 𝓘(ℝ, E) x₁,
      (σ.perturbedForm φ).eval₂ x₁ v
        (SmoothAlmostComplexStructure.ofComplexManifold E M x₁ v) ≤
        (A • σ).eval₂ x₁ v (SmoothAlmostComplexStructure.ofComplexManifold E M x₁ v) := fun v ↦ by
    have hdd := realIDelDelBar_nonpos_of_isMax (φ - h) hmax v
    have hsub_dd : (realIDelDelBar E φ).eval₂ x₁ v
          (SmoothAlmostComplexStructure.ofComplexManifold E M x₁ v) -
        (realIDelDelBar E h).eval₂ x₁ v
          (SmoothAlmostComplexStructure.ofComplexManifold E M x₁ v) ≤ 0 := by
      simpa only [map_sub, SmoothBundleForm.eval₂_apply, Submodule.coe_sub, Pi.sub_apply,
        ContinuousAlternatingMap.sub_apply] using hdd
    have h1 : (σ.perturbedForm φ).eval₂ x₁ v
          (SmoothAlmostComplexStructure.ofComplexManifold E M x₁ v) ≤
        (σ.perturbedForm h).eval₂ x₁ v
          (SmoothAlmostComplexStructure.ofComplexManifold E M x₁ v) := by
      rw [SmoothTwoForm.perturbedForm_eval₂, SmoothTwoForm.perturbedForm_eval₂]
      linarith
    have h2 : (A • σ).eval₂ x₁ v (SmoothAlmostComplexStructure.ofComplexManifold E M x₁ v) =
        A * σ.eval₂ x₁ v (SmoothAlmostComplexStructure.ofComplexManifold E M x₁ v) := by
      simp [SmoothBundleForm.eval₂_apply]
    rw [h2]
    exact h1.trans (hdom x₁ v)
  have hma_le : hσ.maRatio (σ.perturbedForm φ) hn x₁ ≤ A ^ n := by
    have h1 := maRatio_le_of_pointwise_le hσ (hσ.isKahler_perturbedForm_of_mem hφ)
      (hσ.smul_of_pos hA_pos) hn x₁ hle_pt
    rwa [maRatio_smul hσ σ hn A x₁, hσ.maRatio_self hn x₁, mul_one] at h1
  rw [bermanPenalizedSol_maRatio_eq hσ hn h β hMA x₁] at hma_le
  have hlog : β * (φ x₁ - h x₁) ≤ (n : ℝ) * Real.log A := by
    have := Real.log_le_log (Real.exp_pos _) hma_le
    rwa [Real.log_exp, Real.log_pow] at this
  have hpt : φ x - h x ≤ (n : ℝ) * Real.log A / β := by
    rw [le_div_iff₀ hβ]
    calc (φ x - h x) * β = β * (φ - h) x := by
          change (φ x - h x) * β = β * (φ x - h x); ring
      _ ≤ β * (φ - h) x₁ := mul_le_mul_of_nonneg_left (hmax x) hβ.le
      _ ≤ (n : ℝ) * Real.log A := hlog
  linarith

end BoundedAndBerman

/-! ### 3. Global Bedford–Taylor Capacity and Portmanteau Equality on Open Sets -/

section GlobalBedfordTaylorCap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Global Bedford–Taylor capacity**: supremum of `μ S` over all bounded `σ`-PSH full-mass
Monge–Ampère pairs `(u, μ)` with `-1 ≤ u ≤ 0` on `M`. -/
def bedfordTaylorCap [LindelofSpace M] (hσ : σ.IsKahler E) (S : Set M) : ℝ≥0∞ :=
  ⨆ (u : M → EReal) (μ : Measure M) (_ : IsFullMassMASolution hσ u μ)
    (_ : ∀ x : M, (-1 : EReal) ≤ u x ∧ u x ≤ 0), μ S

/-- Definitional unfolding of `bedfordTaylorCap`. -/
theorem bedfordTaylorCap_def [LindelofSpace M] (hσ : σ.IsKahler E) (S : Set M) :
    bedfordTaylorCap hσ S =
      ⨆ (u : M → EReal) (μ : Measure M) (_ : IsFullMassMASolution hσ u μ)
        (_ : ∀ x : M, (-1 : EReal) ≤ u x ∧ u x ≤ 0), μ S := by
  rw [bedfordTaylorCap]

@[simp, grind =]
theorem bedfordTaylorCap_empty [LindelofSpace M] (hσ : σ.IsKahler E) :
    bedfordTaylorCap hσ ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ by simp

/-- Monotonicity of `bedfordTaylorCap` under set inclusion. -/
@[gcongr]
theorem bedfordTaylorCap_mono [LindelofSpace M] (hσ : σ.IsKahler E) {S₁ S₂ : Set M}
    (h : S₁ ⊆ S₂) :
    bedfordTaylorCap hσ S₁ ≤ bedfordTaylorCap hσ S₂ :=
  iSup_le fun u ↦ iSup_le fun μ ↦ iSup_le fun hsol ↦ iSup_le fun hbdd ↦
    (measure_mono h).trans
      (le_iSup_of_le u <| le_iSup_of_le μ <| le_iSup_of_le hsol <| le_iSup_of_le hbdd le_rfl)

/-- Finite subadditivity of `bedfordTaylorCap`. -/
theorem bedfordTaylorCap_union_le [LindelofSpace M] (hσ : σ.IsKahler E) (S₁ S₂ : Set M) :
    bedfordTaylorCap hσ (S₁ ∪ S₂) ≤ bedfordTaylorCap hσ S₁ + bedfordTaylorCap hσ S₂ := by
  refine iSup_le fun u ↦ iSup_le fun μ ↦ iSup_le fun hsol ↦ iSup_le fun hbdd ↦ ?_
  refine (measure_union_le S₁ S₂).trans (add_le_add ?_ ?_)
  · exact le_iSup_of_le u <| le_iSup_of_le μ <| le_iSup_of_le hsol <| le_iSup_of_le hbdd le_rfl
  · exact le_iSup_of_le u <| le_iSup_of_le μ <| le_iSup_of_le hsol <| le_iSup_of_le hbdd le_rfl

/-- Countable subadditivity of `bedfordTaylorCap`. -/
theorem bedfordTaylorCap_iUnion_le [LindelofSpace M] {ι : Type*} [Countable ι]
    (hσ : σ.IsKahler E) (S : ι → Set M) :
    bedfordTaylorCap hσ (⋃ i, S i) ≤ ∑' i, bedfordTaylorCap hσ (S i) := by
  refine iSup_le fun u ↦ iSup_le fun μ ↦ iSup_le fun hsol ↦ iSup_le fun hbdd ↦ ?_
  exact (measure_iUnion_le S).trans <| tsum_le_tsum fun i ↦
    le_iSup_of_le u <| le_iSup_of_le μ <| le_iSup_of_le hsol <| le_iSup_of_le hbdd le_rfl

/-- Every smooth Kähler potential `φ ∈ σ.kahlerPotentials` induces a full-mass Monge–Ampère
pair `(φ, ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure)`. -/
theorem isFullMassMASolution_of_mem_kahlerPotentials [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    IsFullMassMASolution hσ (fun x ↦ (φ x : EReal))
      ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure := by
  let hφ_k := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  rw [isFullMassMASolution_iff]
  refine ⟨isKahlerPSH_of_mem_kahlerPotentials hσ hφ, ?_, ?_,
    fun _ ↦ φ, fun _ ↦ hφ_k, fun _ _ ↦ le_rfl, fun _ ↦ tendsto_const_nhds, ?_,
    fun _ ↦ tendsto_const_nhds⟩
  · rw [hσ.kahlerVolMeasure_eq_withDensity_maRatio hφ_k hn,
      show hσ.kahlerVolMeasure = (kahlerMeasure hσ) from rfl]
    exact isNonPluripolarMeasure_withDensity hσ _
  · rw [hσ.kahlerVolMeasure_perturbed_univ hn hn0 hφ,
      show hσ.kahlerVolMeasure = (kahlerMeasure hσ) from rfl]
  · intro ε _
    by_cases hM : Nonempty M
    · obtain ⟨x₀, -, hx₀⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty φ.contMDiff.continuous.continuousOn
      refine ⟨-(φ x₀) + 1, fun _ ↦ ?_⟩
      have hemp : {x : M | φ x ≤ -(-(φ x₀) + 1)} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        linarith [isMinOn_iff.1 hx₀ x (Set.mem_univ x)]
      rw [hemp, measure_empty]
      exact bot_le
    · refine ⟨0, fun _ ↦ ?_⟩
      have hemp : {x : M | φ x ≤ -(0 : ℝ)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x _ ↦ hM ⟨x⟩
      rw [hemp, measure_empty]
      exact bot_le

/-- Smooth capacity is always bounded above by global Bedford–Taylor capacity:
`kahlerMongeAmpereCap hσ S ≤ bedfordTaylorCap hσ S`. -/
theorem kahlerMongeAmpereCap_le_bedfordTaylorCap [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) (S : Set M) :
    PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ S ≤ bedfordTaylorCap hσ S := by
  rw [PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap_def, bedfordTaylorCap_def]
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hbdd ↦ ?_
  have hsol := isFullMassMASolution_of_mem_kahlerPotentials hσ hn hn0 hφ
  have hbdd' : ∀ x : M, (-1 : EReal) ≤ (φ x : EReal) ∧ (φ x : EReal) ≤ 0 := fun x ↦
    ⟨by simpa using EReal.coe_le_coe_iff.mpr (hbdd x).1,
      by simpa using EReal.coe_le_coe_iff.mpr (hbdd x).2⟩
  exact le_iSup_of_le (fun x ↦ (φ x : EReal)) <|
    le_iSup_of_le ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure <|
      le_iSup_of_le hsol <| le_iSup_of_le hbdd' le_rfl

/-- Scaling lower bound on Monge–Ampère volume measures: for `t ∈ (0, 1]` and
`φ ∈ σ.kahlerPotentials`, `t ^ n * μ_{σ_φ}(S) ≤ μ_{σ_{t • φ}}(S)`. -/
private lemma rpow_mul_kahlerVolMeasure_perturbed_le_smul [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (S : Set M) :
    ENNReal.ofReal (t ^ n) *
        ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure S ≤
      ((hσ.isKahler_perturbedForm_iff (t • φ)).mpr
        (by
          have h := σ.one_sub_smul_add_smul_mem_kahlerPotentials hσ.zero_mem_kahlerPotentials hφ
            ⟨ht0.le, ht1⟩
          simpa only [smul_zero, zero_add] using h)).kahlerVolMeasure S := by
  have htφ : t • φ ∈ σ.kahlerPotentials := by
    have h := σ.one_sub_smul_add_smul_mem_kahlerPotentials hσ.zero_mem_kahlerPotentials hφ
      ⟨ht0.le, ht1⟩
    simpa only [smul_zero, zero_add] using h
  let hφ_k := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  let htφ_k := (hσ.isKahler_perturbedForm_iff (t • φ)).mpr htφ
  have hratio : ∀ x : M, t ^ n * hσ.maRatio (σ.perturbedForm φ) hn x ≤
      hσ.maRatio (σ.perturbedForm (t • φ)) hn x := fun x ↦ by
    rw [← maRatio_smul hσ (σ.perturbedForm φ) hn t x]
    refine maRatio_le_of_pointwise_le hσ (hφ_k.smul_of_pos ht0) htφ_k hn x fun v ↦ ?_
    have hform : σ.perturbedForm (t • φ) = (1 - t) • σ + t • σ.perturbedForm φ := by
      have h1 := σ.perturbedForm_one_sub_smul_add_smul 0 φ t
      simpa only [smul_zero, zero_add, SmoothTwoForm.perturbedForm_zero] using h1
    change (t • σ.perturbedForm φ).eval₂ x v _ ≤ (σ.perturbedForm (t • φ)).eval₂ x v _
    rw [hform]
    have hσ_nn : 0 ≤ σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
      by_cases hv : v = 0
      · subst hv; simp
      · exact ((SmoothTwoForm.tames_iff.mp hσ.tames) x v hv).le
    have h1m : 0 ≤ (1 - t) * σ.eval₂ x v
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) :=
      mul_nonneg (sub_nonneg.mpr ht1) hσ_nn
    simp only [SmoothBundleForm.eval₂_apply, SmoothForm.smul_toRoughForm, Submodule.coe_add,
      Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [SmoothBundleForm.eval₂_apply] at h1m
    linarith
  change ENNReal.ofReal (t ^ n) * hφ_k.kahlerVolMeasure S ≤ htφ_k.kahlerVolMeasure S
  rw [hσ.kahlerVolMeasure_eq_withDensity_maRatio hφ_k hn,
    hσ.kahlerVolMeasure_eq_withDensity_maRatio htφ_k hn]
  have hmeas_φ : Measurable (fun x ↦ ENNReal.ofReal (hσ.maRatio (σ.perturbedForm φ) hn x)) :=
    (ENNReal.continuous_ofReal.comp
      (hσ.contMDiff_maRatio (σ.perturbedForm φ) hn).continuous).measurable
  rw [withDensity_apply' _ S, withDensity_apply' _ S, ← lintegral_const_mul _ hmeas_φ]
  refine setLIntegral_mono_ae (ENNReal.continuous_ofReal.comp
    (hσ.contMDiff_maRatio (σ.perturbedForm (t • φ)) hn).continuous).measurable.aemeasurable
    (ae_of_all _ fun x _ ↦ ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg ht0.le n)]
  exact ENNReal.ofReal_le_ofReal (hratio x)

/-- **Portmanteau equality on open sets**: `bedfordTaylorCap hσ U = kahlerMongeAmpereCap hσ U`
for every open set `U ⊆ M`. -/
theorem bedfordTaylorCap_eq_kahlerMongeAmpereCap_of_isOpen [BorelSpace M] [CompactSpace M]
    [T2Space M] (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {U : Set M} (hU : IsOpen U) :
    bedfordTaylorCap hσ U = PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U := by
  refine le_antisymm ?_ (kahlerMongeAmpereCap_le_bedfordTaylorCap hσ hn hn0 U)
  rw [bedfordTaylorCap_def]
  refine iSup_le fun u ↦ iSup_le fun μ ↦ iSup_le fun hsol ↦ iSup_le fun hbdd ↦ ?_
  obtain ⟨_, _, _, φ, hφ_k, hφ_mono, hφ_lim, _, hφ_weak⟩ := isFullMassMASolution_iff.mp hsol
  have hφ_mem : ∀ k, φ k ∈ σ.kahlerPotentials := fun k ↦
    (hσ.isKahler_perturbedForm_iff (φ k)).mp (hφ_k k)
  have : IsFiniteMeasure μ := hsol.isFiniteMeasure
  have h_eps : ∀ ε : ℝ, 0 < ε →
      μ U ≤ ENNReal.ofReal ((1 + ε) ^ n) *
        PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U := by
    intro ε hε
    let K_seq : ℕ → Set M := fun k ↦ {x : M | ε ≤ φ k x}
    have hK_closed : ∀ k, IsClosed (K_seq k) := fun k ↦
      isClosed_le continuous_const (φ k).contMDiff.continuous
    have hK_anti : ∀ k, K_seq (k + 1) ⊆ K_seq k := fun k x hx ↦
      hx.trans (hφ_mono k x)
    have hK_inter : (⋂ k, K_seq k) = ∅ := by
      ext x
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, K_seq, mem_ofPred_eq,
        not_le]
      have hle0 : u x < (ε : EReal) := (hbdd x).2.trans_lt (by simpa using EReal.coe_pos.mpr hε)
      exact ((hφ_lim x).eventually (Iio_mem_nhds hle0)).exists.imp fun k hk ↦
        EReal.coe_lt_coe_iff.mp hk
    have hK_mono_int : Antitone K_seq := antitone_nat_of_succ_le hK_anti
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, K_seq k₀ = ∅ := by
      have hfin := isCompact_univ.elim_finite_subfamily_closed K_seq hK_closed
        (Set.disjoint_iff_inter_eq_empty.mpr (by simpa using hK_inter))
      obtain ⟨s, hs⟩ := hfin
      by_cases hs_ne : s.Nonempty
      · refine ⟨s.sup' hs_ne id, ?_⟩
        ext x
        simp only [mem_empty_iff_false, iff_false]
        intro hx
        exact Set.disjoint_left.mp hs (Set.mem_univ x)
          (mem_iInter₂.mpr fun i hi ↦ hK_mono_int (Finset.le_sup' id hi) hx)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
        subst hs_ne
        simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ] at hs
        exact ⟨0, Set.eq_empty_of_forall_notMem fun x _ ↦
          Set.disjoint_left.mp hs (Set.mem_univ x) (Set.mem_univ x)⟩
    have hφ_le_eps : ∀ k ≥ k₀, ∀ x : M, φ k x ≤ ε := fun k hk x ↦ by
      by_contra hgt; push Not at hgt
      have hmem : x ∈ K_seq k₀ := hK_mono_int hk hgt.le
      rw [hk₀] at hmem
      exact hmem
    have hμk_le : ∀ k ≥ k₀,
        ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ_mem k)).kahlerVolMeasure U ≤
          ENNReal.ofReal ((1 + ε) ^ n) *
            PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U := by
      intro k hk
      let ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
        (1 + ε)⁻¹ • (φ k - ContMDiffMap.const ε)
      have hsub_mem : φ k - ContMDiffMap.const ε ∈ σ.kahlerPotentials := by
        rw [sub_eq_add_neg, show -ContMDiffMap.const ε = ContMDiffMap.const (-ε) by ext; rfl]
        exact (σ.add_const_mem_kahlerPotentials_iff (-ε)).mpr (hφ_mem k)
      have ht_pos : 0 < (1 + ε)⁻¹ := inv_pos.mpr (by linarith)
      have ht_le1 : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hψ_mem : ψ ∈ σ.kahlerPotentials := by
        have h := σ.one_sub_smul_add_smul_mem_kahlerPotentials hσ.zero_mem_kahlerPotentials
          hsub_mem ⟨ht_pos.le, ht_le1⟩
        simpa only [smul_zero, zero_add] using h
      have hψ_bdd : ∀ x : M, -1 ≤ ψ x ∧ ψ x ≤ 0 := fun x ↦ by
        have hlo : -1 ≤ φ k x := by
          have hant : Antitone fun j ↦ (φ j x : EReal) :=
            antitone_nat_of_succ_le fun j ↦ EReal.coe_le_coe_iff.mpr (hφ_mono j x)
          have hu_le : u x ≤ (φ k x : EReal) :=
            le_of_tendsto (hφ_lim x) (eventually_atTop.mpr ⟨k, fun j hj ↦ hant hj⟩)
          exact EReal.coe_le_coe_iff.mp ((hbdd x).1.trans hu_le)
        have hhi := hφ_le_eps k hk x
        change (1 + ε)⁻¹ * (φ k x - ε) ∈ Icc (-1) 0
        constructor
        · have h1 : -(1 + ε) ≤ φ k x - ε := by linarith
          have hmul := mul_le_mul_of_nonneg_left h1 ht_pos.le
          rwa [mul_neg, inv_mul_cancel₀ (by linarith)] at hmul
        · exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (by linarith)
      have hscale := rpow_mul_kahlerVolMeasure_perturbed_le_smul hσ hn hsub_mem ht_pos ht_le1 U
      have hcongr_sub :
          ((hσ.isKahler_perturbedForm_iff (φ k - ContMDiffMap.const ε)).mpr
            hsub_mem).kahlerVolMeasure U =
          ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ_mem k)).kahlerVolMeasure U := by
        have hpf : σ.perturbedForm (φ k - ContMDiffMap.const ε) = σ.perturbedForm (φ k) := by
          rw [sub_eq_add_neg, show -ContMDiffMap.const ε = ContMDiffMap.const (-ε) by ext; rfl,
            SmoothTwoForm.perturbedForm_add_const]
        exact congrArg (· U) (SmoothTwoForm.IsKahler.kahlerVolMeasure_congr hpf _ _)
      have hcap_le : ((hσ.isKahler_perturbedForm_iff ψ).mpr hψ_mem).kahlerVolMeasure U ≤
          PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U :=
        PaperLib.MongeAmpere.Regularity.kahlerVolMeasure_perturbed_le_kahlerMongeAmpereCap
          hσ hψ_mem hψ_bdd U
      have hpow_le : ENNReal.ofReal ((1 + ε)⁻¹ ^ n) *
          ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ_mem k)).kahlerVolMeasure U ≤
          ENNReal.ofReal ((1 + ε)⁻¹ ^ n) * (ENNReal.ofReal ((1 + ε) ^ n) *
            PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U) := by
        calc ENNReal.ofReal ((1 + ε)⁻¹ ^ n) *
              ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ_mem k)).kahlerVolMeasure U
            = ENNReal.ofReal ((1 + ε)⁻¹ ^ n) *
                ((hσ.isKahler_perturbedForm_iff (φ k - ContMDiffMap.const ε)).mpr
                  hsub_mem).kahlerVolMeasure U := by rw [hcongr_sub]
          _ ≤ ((hσ.isKahler_perturbedForm_iff ψ).mpr hψ_mem).kahlerVolMeasure U := hscale
          _ ≤ PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U := hcap_le
          _ = (ENNReal.ofReal ((1 + ε)⁻¹ ^ n) * ENNReal.ofReal ((1 + ε) ^ n)) *
                PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U := by
              rw [← ENNReal.ofReal_mul (pow_nonneg ht_pos.le n), ← mul_pow,
                inv_mul_cancel₀ (by linarith : 1 + ε ≠ 0), one_pow, ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal ((1 + ε)⁻¹ ^ n) * (ENNReal.ofReal ((1 + ε) ^ n) *
                PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U) := by rw [mul_assoc]
      have hpos_pow : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 + ε)⁻¹ ^ n) :=
        ENNReal.ofReal_pos.mpr (pow_pos ht_pos n)
      exact (ENNReal.mul_le_mul_iff_right hpos_pow.ne' ENNReal.ofReal_ne_top).mp hpow_le
    by_cases hU_univ : U = Set.univ
    · subst hU_univ
      have hvol : μ Set.univ = hσ.kahlerVolMeasure Set.univ := by
        rw [(isFullMassMASolution_iff.mp hsol).2.2.1]
        rfl
      rw [hvol, PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap_univ hσ (hn ▸ hn0)]
      have h1e : 1 ≤ (1 + ε) ^ n := one_le_pow₀ (by linarith)
      calc hσ.kahlerVolMeasure Set.univ
          = 1 * hσ.kahlerVolMeasure Set.univ := (one_mul _).symm
        _ ≤ ENNReal.ofReal ((1 + ε) ^ n) * hσ.kahlerVolMeasure Set.univ :=
            mul_le_mul_of_nonneg_right (by simpa using ENNReal.ofReal_le_ofReal h1e) zero_le
    · obtain ⟨A_atlas⟩ := TauCeti.exists_holomorphicAtlas E M
      have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (hn ▸ hn0)
      let U_i : Fin A_atlas.nCharts → Set E := fun i ↦
        A_atlas.ball₁ i ∩ (A_atlas.chart i).symm ⁻¹' U
      have hU_i_open : ∀ i, IsOpen (U_i i) := fun i ↦ by
        have h1 : IsOpen ((A_atlas.chart i).target ∩ (A_atlas.chart i).symm ⁻¹' U) :=
          (A_atlas.chart i).continuousOn_symm.isOpen_inter_preimage
            (A_atlas.chart i).open_target hU
        have h_eq : U_i i = A_atlas.ball₁ i ∩
            ((A_atlas.chart i).target ∩ (A_atlas.chart i).symm ⁻¹' U) := by
          ext z; simp only [U_i, mem_inter_iff]; constructor
          · rintro ⟨hz1, hz2⟩; exact ⟨hz1, (A_atlas.ball₁_subset_target i) hz1, hz2⟩
          · rintro ⟨hz1, _, hz2⟩; exact ⟨hz1, hz2⟩
        rw [h_eq]
        exact isOpen_ball.inter h1
      have hU_ic_ne : ∀ i, (U_i i)ᶜ.Nonempty := fun i ↦ by
        obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
        let z_out : E := A_atlas.chart i (A_atlas.center i) + ((A_atlas.r i + 1) / ‖v₀‖) • v₀
        refine ⟨z_out, fun hz ↦ ?_⟩
        have hdist : dist z_out (A_atlas.chart i (A_atlas.center i)) = A_atlas.r i + 1 := by
          have hr_nn : 0 ≤ A_atlas.r i + 1 := by linarith [A_atlas.r_pos i]
          simp [z_out, dist_eq_norm, norm_smul, hv₀, hr_nn]
        have hlt := mem_ball.mp hz.1
        linarith
      classical
      let χ_i : Fin A_atlas.nCharts → ℕ → M → ℝ := fun i m x ↦
        if x ∈ (A_atlas.chart i).source then
          min 1 ((m : ℝ) * Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ) * A_atlas.ρ i x
        else 0
      have hχ_cont : ∀ i m, Continuous (χ_i i m) := fun i m ↦ by
        rw [continuous_iff_continuousAt]
        intro x₀
        by_cases hx₀ : x₀ ∈ (A_atlas.chart i).source
        · have h_open : (A_atlas.chart i).source ∈ 𝓝 x₀ :=
            (A_atlas.chart i).open_source.mem_nhds hx₀
          have h_ev : χ_i i m =ᶠ[𝓝 x₀] fun x ↦
              min 1 ((m : ℝ) * Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ) * A_atlas.ρ i x :=
            Filter.eventually_of_mem h_open fun y hy ↦ by
              dsimp only [χ_i]; simp [hy]
          have h_cat : ContinuousAt (fun x ↦
              min 1 ((m : ℝ) * Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ) * A_atlas.ρ i x)
              x₀ := by
            refine ContinuousAt.mul ?_ (A_atlas.ρ i).contMDiff.continuous.continuousAt
            refine continuousAt_const.min (continuousAt_const.mul ?_)
            exact ((Metric.continuous_infDist_pt (U_i i)ᶜ).continuousAt).comp
              ((A_atlas.chart i).continuousOn.continuousAt h_open)
          exact h_cat.congr h_ev.symm
        · have h_not_supp : x₀ ∉ tsupport (A_atlas.ρ i : M → ℝ) := fun hmem ↦
            hx₀ (A_atlas.ρ_supp i hmem).1
          have h_ev0 : (A_atlas.ρ i : M → ℝ) =ᶠ[𝓝 x₀] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp h_not_supp
          have h_ev : χ_i i m =ᶠ[𝓝 x₀] 0 := h_ev0.mono fun y hy ↦ by
            dsimp only [χ_i]
            split_ifs <;> simp [hy]
          exact continuousAt_const.congr h_ev.symm
      have hf_cont : ∀ m, Continuous fun x ↦ ∑ i : Fin A_atlas.nCharts, χ_i i m x := fun m ↦ by
        classical
        exact (Finset.univ : Finset (Fin A_atlas.nCharts)).induction_on continuous_const
          fun a s ha ih ↦ by
            have hfun : (fun x ↦ ∑ i ∈ insert a s, χ_i i m x) =
                fun x ↦ χ_i a m x + ∑ i ∈ s, χ_i i m x := by
              ext x; exact Finset.sum_insert ha
            rw [hfun]
            exact (hχ_cont a m).add ih
      let f : ℕ → C(M, ℝ) := fun m ↦ ⟨fun x ↦ ∑ i : Fin A_atlas.nCharts, χ_i i m x, hf_cont m⟩
      have hχ_nn : ∀ i m x, 0 ≤ χ_i i m x := fun i m x ↦ by
        dsimp only [χ_i]; split_ifs
        · exact mul_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg m)
            Metric.infDist_nonneg)) (A_atlas.ρ_nonneg i x)
        · exact le_rfl
      have hχ_le_ρ : ∀ i m x, χ_i i m x ≤ A_atlas.ρ i x := fun i m x ↦ by
        dsimp only [χ_i]; split_ifs
        · exact mul_le_of_le_one_left (A_atlas.ρ_nonneg i x) (min_le_left _ _)
        · exact A_atlas.ρ_nonneg i x
      have hf_nn : ∀ m x, 0 ≤ f m x := fun m x ↦ by
        change 0 ≤ ∑ i : Fin A_atlas.nCharts, χ_i i m x
        exact Finset.sum_nonneg fun i _ ↦ hχ_nn i m x
      have hf_le1 : ∀ m x, f m x ≤ 1 := fun m x ↦
        (Finset.sum_le_sum fun i _ ↦ hχ_le_ρ i m x).trans (A_atlas.ρ_sum x).le
      have hf_zero_outside : ∀ m, ∀ x ∉ U, f m x = 0 := fun m x hx ↦ by
        change (∑ i : Fin A_atlas.nCharts, χ_i i m x) = 0
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        dsimp only [χ_i]
        by_cases hxs : x ∈ (A_atlas.chart i).source
        · have hz_notin : A_atlas.chart i x ∉ U_i i := fun hz ↦ by
            have hx_eq : (A_atlas.chart i).symm (A_atlas.chart i x) = x :=
              (A_atlas.chart i).left_inv hxs
            exact hx (hx_eq ▸ hz.2)
          have h0 : Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ = 0 :=
            Metric.infDist_zero_of_mem hz_notin
          simp [hxs, h0]
        · simp [hxs]
      have hf_mono : ∀ m x, ENNReal.ofReal (f m x) ≤ ENNReal.ofReal (f (m + 1) x) := fun m x ↦ by
        change ENNReal.ofReal (∑ i : Fin A_atlas.nCharts, χ_i i m x) ≤
          ENNReal.ofReal (∑ i : Fin A_atlas.nCharts, χ_i i (m + 1) x)
        exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ by
          dsimp only [χ_i]; split_ifs
          · exact mul_le_mul_of_nonneg_right (min_le_min le_rfl (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.le_succ m) Metric.infDist_nonneg)) (A_atlas.ρ_nonneg i x)
          · exact le_rfl)
      have hf_lim : ∀ x, Tendsto (fun m ↦ ENNReal.ofReal (f m x)) atTop
          (𝓝 (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)) := fun x ↦ by
        by_cases hx : x ∈ U
        · have hterm : ∀ i : Fin A_atlas.nCharts,
              Tendsto (fun m ↦ χ_i i m x) atTop (𝓝 (A_atlas.ρ i x)) := fun i ↦ by
            by_cases hρ0 : A_atlas.ρ i x = 0
            · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
              dsimp only [χ_i]; split_ifs <;> simp [hρ0]
            · have h_supp : x ∈ tsupport (A_atlas.ρ i : M → ℝ) :=
                subset_tsupport _ (Function.mem_support.mpr hρ0)
              have hmem := A_atlas.ρ_supp i h_supp
              have hxs : x ∈ (A_atlas.chart i).source := hmem.1
              have hzb : A_atlas.chart i x ∈ A_atlas.ball₁ i := hmem.2
              have hzu : A_atlas.chart i x ∈ U_i i := ⟨hzb, by
                change (A_atlas.chart i).symm (A_atlas.chart i x) ∈ U
                rw [(A_atlas.chart i).left_inv hxs]; exact hx⟩
              have hpos : 0 < Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ := by
                rw [← (hU_i_open i).isClosed_compl.notMem_iff_infDist_pos (hU_ic_ne i)]
                simpa using hzu
              obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ)⁻¹
              refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
              have hm' : (Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ)⁻¹ < m :=
                hN.trans_le (by exact_mod_cast hm)
              have hge1 : 1 ≤ (m : ℝ) * Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ := by
                rw [← one_div, div_lt_iff₀ hpos] at hm'
                exact hm'.le
              dsimp only [χ_i]
              simp only [hxs, ↓reduceIte, min_eq_left hge1, one_mul]
          have hsum_lim : Tendsto (fun m ↦ f m x) atTop (𝓝 1) := by
            rw [← A_atlas.ρ_sum x]
            change Tendsto (fun m ↦ ∑ i : Fin A_atlas.nCharts, χ_i i m x) atTop
              (𝓝 (∑ i : Fin A_atlas.nCharts, A_atlas.ρ i x))
            exact (Finset.univ : Finset (Fin A_atlas.nCharts)).induction_on
              tendsto_const_nhds fun a s ha ih ↦ by
                have h1 : (fun m ↦ ∑ i ∈ insert a s, χ_i i m x) =
                    fun m ↦ χ_i a m x + ∑ i ∈ s, χ_i i m x := by
                  ext m; exact Finset.sum_insert ha
                rw [h1, Finset.sum_insert ha]
                exact (hterm a).add ih
          rw [Set.indicator_of_mem hx]
          simpa only [Function.comp_def, ENNReal.ofReal_one] using
            (ENNReal.continuous_ofReal.tendsto 1).comp hsum_lim
        · rw [Set.indicator_of_notMem hx]
          simp [hf_zero_outside _ _ hx]
      have hl := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
        (fun m ↦ (ENNReal.continuous_ofReal.comp (f m).continuous).measurable.aemeasurable)
        (ae_of_all _ fun x m₁ m₂ hm ↦ monotone_nat_of_le_succ (fun k ↦ hf_mono k x) hm)
        (ae_of_all _ hf_lim)
      have hl_eq : (∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ) = μ U :=
        lintegral_indicator_one hU.measurableSet
      rw [hl_eq] at hl
      refine le_of_tendsto hl (eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩)
      have h_int_eq : ∫⁻ x, ENNReal.ofReal (f m x) ∂μ = ENNReal.ofReal (∫ x, f m x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal
          ((f m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (ae_of_all _ (hf_nn m))).symm
      change ∫⁻ x, ENNReal.ofReal (f m x) ∂μ ≤ _
      rw [h_int_eq]
      have hweak_m := hφ_weak (f m)
      have hcap_ne : PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U ≠ ⊤ :=
        ((PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap_le_univ hσ (hn ▸ hn0) U).trans_lt
          (measure_lt_top _ _)).ne
      have hrhs_ne : ENNReal.ofReal ((1 + ε) ^ n) *
          PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcap_ne
      have hk_bound : ∀ k ≥ k₀,
          ∫ x, f m x ∂((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ_mem k)).kahlerVolMeasure ≤
            (ENNReal.ofReal ((1 + ε) ^ n) *
              PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U).toReal := fun k hk ↦ by
        let μk := ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ_mem k)).kahlerVolMeasure
        have h1 : ∫ x, f m x ∂μk ≤ ∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x ∂μk := by
          refine integral_mono
            ((f m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((integrable_indicator_iff hU.measurableSet).mpr (integrableOn_const (by simp))) ?_
          intro x
          by_cases hx : x ∈ U
          · simp [hx, hf_le1 m x]
          · simp [hx, hf_zero_outside m x hx]
        have h2 : ∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x ∂μk = (μk U).toReal := by
          rw [integral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
        rw [h2] at h1
        exact h1.trans (ENNReal.toReal_mono hrhs_ne (hμk_le k hk))
      have hlim_le : ∫ x, f m x ∂μ ≤
          (ENNReal.ofReal ((1 + ε) ^ n) *
            PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U).toReal :=
        le_of_tendsto hweak_m (eventually_atTop.mpr ⟨k₀, hk_bound⟩)
      calc ENNReal.ofReal (∫ x, f m x ∂μ)
          ≤ ENNReal.ofReal (ENNReal.ofReal ((1 + ε) ^ n) *
              PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U).toReal :=
            ENNReal.ofReal_le_ofReal hlim_le
        _ = ENNReal.ofReal ((1 + ε) ^ n) *
              PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U :=
            ENNReal.ofReal_toReal hrhs_ne
  have h_tend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 + (1 / (k + 1 : ℝ))) ^ n) *
      PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U) atTop
      (𝓝 (PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U)) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hpow : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 + (1 / (k + 1 : ℝ))) ^ n)) atTop
        (𝓝 (ENNReal.ofReal ((1 + 0) ^ n))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (((tendsto_const_nhds.add hinv).pow n))
    simp only [add_zero, one_pow, ENNReal.ofReal_one] at hpow
    have hcap_ne : PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ U ≠ ⊤ :=
      ((PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap_le_univ hσ (hn ▸ hn0) U).trans_lt
        (measure_lt_top _ _)).ne
    simpa only [one_mul] using
      ENNReal.Tendsto.mul_const hpow (Or.inr hcap_ne)
  exact ge_of_tendsto h_tend (Eventually.of_forall fun k : ℕ ↦
    by
      have hk_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := one_div_pos.mpr (by positivity)
      exact h_eps (1 / (k + 1 : ℝ)) hk_pos)

end GlobalBedfordTaylorCap

/-! ### 4. Non-Degenerate Witness on `ℂP¹` (`OnePoint ℂ`) -/

section Witnesses

/-- Non-degenerate witness on `(ℂP¹, ω_FS)` (`OnePoint ℂ`): verifies `bedfordTaylorCap_empty`,
Portmanteau equality on `Set.univ`, and Berman penalized Monge–Ampère existence and zero-obstacle
solution bounds. -/
private theorem bedford_taylor_kahler_cap_witness :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let hσ := OnePoint.isKahler_fubiniStudyForm
    bedfordTaylorCap hσ ∅ = 0 ∧
      bedfordTaylorCap hσ Set.univ =
        PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap hσ Set.univ ∧
      ∃ φ : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯,
        φ ∈ OnePoint.fubiniStudyForm.kahlerPotentials ∧ ∀ x, φ x = 0 := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  let hσ := OnePoint.isKahler_fubiniStudyForm
  obtain ⟨φ, ⟨hφ_mem, hMA⟩, _⟩ :=
    existsUnique_bermanPenalizedSol hσ (Module.finrank_self ℂ) Nat.one_pos 0 zero_lt_one
  have hlo : ∀ x, (0 : ℝ) ≤ φ x :=
    min_le_bermanPenalizedSol hσ (Module.finrank_self ℂ) 0 zero_lt_one hφ_mem hMA fun _ ↦ le_rfl
  have hhi : ∀ x, φ x ≤ 0 :=
    bermanPenalizedSol_le_max hσ (Module.finrank_self ℂ) 0 zero_lt_one hφ_mem hMA fun _ ↦ le_rfl
  exact ⟨bedfordTaylorCap_empty hσ,
    bedfordTaylorCap_eq_kahlerMongeAmpereCap_of_isOpen hσ (Module.finrank_self ℂ) Nat.one_pos
      isOpen_univ,
    φ, hφ_mem, fun x ↦ le_antisymm (hhi x) (hlo x)⟩

end Witnesses

end PaperLib.Geometry.Kahler.KolodziejCapacity

end


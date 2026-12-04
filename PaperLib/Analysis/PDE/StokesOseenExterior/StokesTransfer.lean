/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.StokesWeak
import TauCeti.Analysis.Sobolev.W1p.Localization

/-!
# Smooth-Cutoff Weak-Stokes Transfer and Cutoff Laplacian Helpers

This module develops dimension-independent smooth-cutoff calculus, Sobolev restriction and
integration-by-parts identities, and the unified smooth-cutoff transfer operator for
divergence-free Dirichlet weak Stokes solutions between overlapping open domains
$U, V \subseteq \mathbb{R}^3$.

## Main Results

* `PaperLib.Analysis.StokesOseenExterior.lp_norm_restrictL_grad_le`: monotonicity of the $L^p$
  gradient norm under Sobolev restriction on open domains.
* `PaperLib.Analysis.StokesOseenExterior.smoothLap`: coordinate-sum smooth Laplacian
  $\Delta \psi = \sum_{k=0}^{n-1} \partial_k^2 \psi$ on $\mathbb{R}^n$.
* `PaperLib.Analysis.StokesOseenExterior.tsupport_grad_radial_cutoff_subset`: annular support bound
  for $\nabla \chi$ of a radial smooth cutoff $\chi$ on $\mathbb{R}^n$.
* `PaperLib.Analysis.StokesOseenExterior.setIntegral_w1p_inner_grad_cutoff`: cutoff
  integration-by-parts identity
  $\int_W w \langle \nabla \psi, \nabla \varphi \rangle = -\int_W \varphi \langle \nabla w,
  \nabla \psi \rangle - \int_W w (\Delta \psi) \varphi$ for $w \in W^{1,p}(W)$.
* `PaperLib.Analysis.StokesOseenExterior.exists_transfer_weakStokes`: unified smooth-cutoff
  transfer of divergence-free Dirichlet weak Stokes solutions between overlapping open domains
  $U, V \subseteq \mathbb{R}^3$.

## References

* J. G. Heywood, *On uniqueness questions in the theory of viscous flow*, Acta Math. **136**
  (1976), 61–102.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  Springer Tracts in Natural Philosophy, Springer, 1994.
* H. Sohr, *The Navier–Stokes Equations*, Birkhäuser, 2001.

All results are proved under standard Lean axioms.
-/

namespace PaperLib.Analysis.StokesOseenExterior

open Bornology Filter _root_.MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-- Restriction of a $W^{1,p}$ function does not increase its gradient $L^p$ norm. -/
public theorem lp_norm_restrictL_grad_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A D : Opens E} (hAD : A ≤ D) (u : W1p μ D p) :
    ‖W1p.gradient (W1p.restrictL hAD u)‖ ≤ ‖W1p.gradient u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (W1p.gradient_restrictL_ae hAD u)]
  exact ENNReal.toReal_mono (Lp.memLp (W1p.gradient u)).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hAD le_rfl))

/-- Classical coordinate-sum smooth Laplacian $\Delta \psi(x) = \sum_{k=0}^{n-1}
\partial_k^2 \psi(x)$ for a scalar function $\psi : \mathbb{R}^n \to \mathbb{R}$. -/
public noncomputable def smoothLap {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n,
    fderiv ℝ (fun y ↦ ⟪∇ ψ y, EuclideanSpace.single k (1 : ℝ)⟫_ℝ) x
      (EuclideanSpace.single k (1 : ℝ))

/-- Definitional unfolding of `smoothLap`. -/
public theorem smoothLap_def {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothLap ψ x = ∑ k : Fin n,
      fderiv ℝ (fun y ↦ ⟪∇ ψ y, EuclideanSpace.single k (1 : ℝ)⟫_ℝ) x
        (EuclideanSpace.single k (1 : ℝ)) := by rfl

/-- Smoothness of `smoothLap ψ` when `ψ` is smooth. -/
public theorem contDiff_smoothLap {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (smoothLap ψ) := by
  have hg : ContDiff ℝ ∞ (∇ ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hψ.fderiv_right (m := ∞) (by simp))
  exact ContDiff.sum fun k _ ↦
    ((ContDiff.inner ℝ hg contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const

private lemma tsupport_gradCoord_subset {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (k : Fin n) :
    tsupport (fun x ↦ ⟪∇ ψ x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ) ⊆ tsupport (∇ ψ) :=
  closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0])) (isClosed_tsupport _)

/-- The topological support of `∇ ψ` is contained in `tsupport ψ`. -/
public theorem tsupport_gradient_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} :
    tsupport (∇ ψ) ⊆ tsupport ψ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport ψ)
  by_contra hnx
  have hev : ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx (by simp [gradient, hev.fderiv_eq])

/-- The topological support of `smoothLap ψ` is contained in `tsupport (∇ ψ)`. -/
public theorem tsupport_smoothLap_subset {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} :
    tsupport (smoothLap ψ) ⊆ tsupport (∇ ψ) := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport (∇ ψ))
  by_contra hnx
  have hzero : ∀ k : Fin n,
      fderiv ℝ (fun y ↦ ⟪∇ ψ y, EuclideanSpace.single k (1 : ℝ)⟫_ℝ) x
        (EuclideanSpace.single k (1 : ℝ)) = 0 := fun k ↦ by
    have hev : (fun y ↦ ⟪∇ ψ y, EuclideanSpace.single k (1 : ℝ)⟫_ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport (∇ ψ)).isOpen_compl.mem_nhds hnx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    rw [hev.fderiv_eq]
    simp
  exact hx (Finset.sum_eq_zero fun k _ ↦ hzero k)

/-- Compact support of `smoothLap ψ` from compact support of `∇ ψ`. -/
public theorem hasCompactSupport_smoothLap {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgc : HasCompactSupport (∇ ψ)) : HasCompactSupport (smoothLap ψ) :=
  HasCompactSupport.of_support_subset_isCompact hgc.isCompact
    ((subset_tsupport _).trans tsupport_smoothLap_subset)

private lemma gradient_eq_zero_of_eq_const_on_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {c r : ℝ}
    (hconst : ∀ x, ‖x‖ < r → ψ x = c) {x : E} (hx : ‖x‖ < r) : ∇ ψ x = 0 := by
  have hev : ψ =ᶠ[𝓝 x] fun _ ↦ c := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact hconst y (mem_ball_zero_iff.mp hy)
  simp [gradient, hev.fderiv_eq]

private lemma gradient_eq_zero_of_eq_const_outside_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {c r : ℝ}
    (hconst : ∀ x, r < ‖x‖ → ψ x = c) {x : E} (hx : r < ‖x‖) : ∇ ψ x = 0 := by
  have hev : ψ =ᶠ[𝓝 x] fun _ ↦ c := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
      (show x ∉ closedBall (0 : E) r by rw [mem_closedBall_zero_iff]; linarith)] with y hy
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
    exact hconst y hy
  simp [gradient, hev.fderiv_eq]

/-- If a scalar cutoff `χ` on $\mathbb{R}^n$ equals `1` on `‖x‖ ≤ r₁` and `0` on `‖x‖ ≥ r₂`,
then `tsupport (∇ χ)` lies inside the open spherical shell `{a < ‖x‖ < b}` whenever `a < r₁`
and `r₂ < b`. -/
public theorem tsupport_grad_radial_cutoff_subset {n : ℕ}
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} {r₁ r₂ a b : ℝ}
    (ha : a < r₁) (hb : r₂ < b)
    (h1 : ∀ x, ‖x‖ ≤ r₁ → χ x = 1) (h0 : ∀ x, r₂ ≤ ‖x‖ → χ x = 0) :
    tsupport (∇ χ) ⊆ sphericalShell n a b := by
  have hsub : Function.support (∇ χ) ⊆ closedBall 0 r₂ \ ball 0 r₁ := by
    intro x hx
    rw [Function.mem_support] at hx
    refine ⟨mem_closedBall_zero_iff.mpr ?_, fun hlt ↦ hx ?_⟩
    · by_contra hgt
      exact hx (gradient_eq_zero_of_eq_const_outside_closedBall
        (fun y hy ↦ h0 y hy.le) (lt_of_not_ge hgt))
    · exact gradient_eq_zero_of_eq_const_on_ball (fun y hy ↦ h1 y hy.le) (mem_ball_zero_iff.mp hlt)
  have hcl : IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁) :=
    isClosed_closedBall.sdiff isOpen_ball
  refine (closure_minimal hsub hcl).trans fun x hx ↦ ?_
  rw [sphericalShell_def]
  have hle : ‖x‖ ≤ r₂ := mem_closedBall_zero_iff.mp hx.1
  have hge : r₁ ≤ ‖x‖ := le_of_not_gt (fun h ↦ hx.2 (mem_ball_zero_iff.mpr h))
  exact ⟨ha.trans_le hge, hle.trans_lt hb⟩

private lemma hasCompactSupport_inner_left_of {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f g : E → E}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ ⟪f x, g x⟫_ℝ) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact
    (fun _ hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0]))

private lemma hasCompactSupport_inner_right_of {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f g : E → E}
    (hg : HasCompactSupport g) : HasCompactSupport (fun x ↦ ⟪f x, g x⟫_ℝ) :=
  HasCompactSupport.of_support_subset_isCompact hg.isCompact
    (fun _ hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0]))

private lemma integrable_inner_of_memLp_two {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure E} {f g : E → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (f x) (g x))

private lemma integrable_mul_of_locallyIntegrableOn {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [OpensMeasurableSpace E]
    {μ : Measure E} {W : Set E} {f g : E → ℝ}
    (hf : LocallyIntegrableOn f W μ) (hg : Continuous g) (hg_cs : HasCompactSupport g)
    (hgW : tsupport g ⊆ W) :
    Integrable (fun x ↦ f x * g x) (μ.restrict W) := by
  have hfgK : IntegrableOn (fun x ↦ f x * g x) (tsupport g) μ :=
    ((hf.mono_set hgW).integrableOn_isCompact hg_cs.isCompact).mul_continuousOn
      hg.continuousOn hg_cs.isCompact
  have hsup : Function.support (fun x ↦ f x * g x) ⊆ tsupport g := fun _ hx ↦
    subset_tsupport g fun h0 ↦ hx (by simp [h0])
  exact ((integrableOn_iff_integrable_of_support_subset hsup).mp hfgK).restrict

private lemma tsupport_fderiv_apply_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (v : E) :
    tsupport (fun x ↦ fderiv ℝ f x v) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hnx
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx (by simp [hev.fderiv_eq])

/-- Cutoff integration-by-parts identity for a $W^{1,p}(W)$ function `w`, smooth cutoff `ψ`, and
test function `φ ∈ 𝓓(V, ℝ)` with `V ∩ tsupport ψ ⊆ W`. -/
public theorem setIntegral_w1p_inner_grad_cutoff {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {W : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : W1p μ W p)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVψ : (V : Set (EuclideanSpace ℝ (Fin n))) ∩ tsupport ψ ⊆ W)
    (φ : 𝓓(V, ℝ)) :
    ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value w x * ⟪∇ ψ x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ ∂μ =
      -(∫ x in (W : Set (EuclideanSpace ℝ (Fin n))),
          (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪W1p.gradient w x, ∇ ψ x⟫_ℝ ∂μ) -
        ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value w x * smoothLap ψ x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ∂μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : Fin n → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hgradψ : ContDiff ℝ ∞ (∇ ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hψ.fderiv_right (m := ∞) (by simp))
  have hψi_cd : ∀ i : Fin n, ContDiff ℝ ∞ (fun x ↦ ⟪∇ ψ x, e i⟫_ℝ) := fun i ↦
    ContDiff.inner ℝ hgradψ contDiff_const
  have hφψ_ts : ∀ i : Fin n,
      tsupport (fun x ↦ (φ : E → ℝ) x * ⟪∇ ψ x, e i⟫_ℝ) ⊆ (W : Set E) := fun i x hx ↦
    hVψ ⟨φ.tsupport_subset (tsupport_mul_subset_left (f := φ) hx),
      tsupport_gradient_subset (tsupport_gradCoord_subset i
        (tsupport_mul_subset_right (f := φ) hx))⟩
  have hibp : ∀ i : Fin n,
      ∫ x in (W : Set E), W1p.value w x *
          (⟪∇ (φ : E → ℝ) x, e i⟫_ℝ * ⟪∇ ψ x, e i⟫_ℝ +
            (φ : E → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ ψ y, e i⟫_ℝ) x (e i)) ∂μ =
        -∫ x in (W : Set E), (φ : E → ℝ) x * ⟪∇ ψ x, e i⟫_ℝ *
          ⟪W1p.gradient w x, e i⟫_ℝ ∂μ := fun i ↦ by
    let θ : 𝓓(W, ℝ) := ⟨fun x ↦ (φ : E → ℝ) x * ⟪∇ ψ x, e i⟫_ℝ,
      φ.contDiff.mul (hψi_cd i), φ.hasCompactSupport.mul_right, hφψ_ts i⟩
    have hweak := ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn
      (e i)).integral_lineDeriv_smul_eq_neg_integral_smul θ
    have hθd : Differentiable ℝ (θ : E → ℝ) := θ.contDiff.differentiable (by simp)
    have hderiv : ∀ x : E, lineDeriv ℝ (θ : E → ℝ) x (e i) =
        ⟪∇ (φ : E → ℝ) x, e i⟫_ℝ * ⟪∇ ψ x, e i⟫_ℝ +
          (φ : E → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ ψ y, e i⟫_ℝ) x (e i) := fun x ↦ by
      rw [(hθd x).lineDeriv_eq_fderiv]
      have h1 : (θ : E → ℝ) = fun y ↦ (φ : E → ℝ) y * ⟪∇ ψ y, e i⟫_ℝ := rfl
      rw [h1, fderiv_fun_mul (φ.contDiff.differentiable (by simp) x)
        ((hψi_cd i).differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left]
      ring
    have hL : ∫ x in (W : Set E), W1p.value w x *
          (⟪∇ (φ : E → ℝ) x, e i⟫_ℝ * ⟪∇ ψ x, e i⟫_ℝ +
            (φ : E → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ ψ y, e i⟫_ℝ) x (e i)) ∂μ =
        ∫ x, lineDeriv ℝ (θ : E → ℝ) x (e i) • W1p.value w x ∂μ := by
      symm
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxW ↦ by
        rw [lineDeriv_of_notMem_tsupport (fun hx ↦ hxW (θ.tsupport_subset hx)), zero_smul]]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hderiv x, smul_eq_mul, mul_comm])
    have hR : ∫ x in (W : Set E), (φ : E → ℝ) x * ⟪∇ ψ x, e i⟫_ℝ *
          ⟪W1p.gradient w x, e i⟫_ℝ ∂μ =
        ∫ x, (θ : E → ℝ) x • ((innerSL ℝ) (W1p.gradient w x)) (e i) ∂μ := by
      symm
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxW ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ hxW (θ.tsupport_subset hx)), zero_smul]]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp [θ])
    rw [hL, hR, hweak]
  have hintA : ∀ i : Fin n, Integrable (fun x ↦ W1p.value w x *
      (⟪∇ (φ : E → ℝ) x, e i⟫_ℝ * ⟪∇ ψ x, e i⟫_ℝ)) (μ.restrict (W : Set E)) := fun i ↦
    integrable_mul_of_locallyIntegrableOn (W1p.hasWeakFDerivOn w).locallyIntegrableOn
      (((ContDiff.continuous_gradient φ.contDiff (by simp)).inner continuous_const).mul
        (hψi_cd i).continuous)
      ((hasCompactSupport_inner_left_of
        (HasCompactSupport.gradient φ.hasCompactSupport)).mul_right)
      fun x hx ↦ hVψ ⟨φ.tsupport_subset (tsupport_gradient_subset (tsupport_gradCoord_subset i
        (tsupport_mul_subset_left hx))),
        tsupport_gradient_subset (tsupport_gradCoord_subset i (tsupport_mul_subset_right hx))⟩
  have hintB : ∀ i : Fin n, Integrable (fun x ↦ W1p.value w x *
      ((φ : E → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ ψ y, e i⟫_ℝ) x (e i)))
      (μ.restrict (W : Set E)) := fun i ↦
    integrable_mul_of_locallyIntegrableOn (W1p.hasWeakFDerivOn w).locallyIntegrableOn
      (φ.continuous.mul (((hψi_cd i).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).continuous)
      φ.hasCompactSupport.mul_right
      fun x hx ↦ hVψ ⟨φ.tsupport_subset (tsupport_mul_subset_left hx),
        tsupport_gradient_subset (tsupport_gradCoord_subset i
          (tsupport_fderiv_apply_subset _ (e i) (tsupport_mul_subset_right hx)))⟩
  have hintC : ∀ i : Fin n, Integrable (fun x ↦ (φ : E → ℝ) x * ⟪∇ ψ x, e i⟫_ℝ *
      ⟪W1p.gradient w x, e i⟫_ℝ) (μ.restrict (W : Set E)) := fun i ↦ by
    have hloc : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient w x, e i⟫_ℝ) (W : Set E) μ :=
      ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (e i)).locallyIntegrableOn_deriv
    exact (integrable_mul_of_locallyIntegrableOn hloc (φ.continuous.mul (hψi_cd i).continuous)
      φ.hasCompactSupport.mul_right (hφψ_ts i)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hibp i
  have hLsum : ∑ i : Fin n, ∫ x in (W : Set E), W1p.value w x *
        (⟪∇ (φ : E → ℝ) x, e i⟫_ℝ * ⟪∇ ψ x, e i⟫_ℝ +
          (φ : E → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ ψ y, e i⟫_ℝ) x (e i)) ∂μ =
      (∫ x in (W : Set E), W1p.value w x * ⟪∇ ψ x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
        ∫ x in (W : Set E), W1p.value w x * smoothLap ψ x * (φ : E → ℝ) x ∂μ := by
    have h1 : ∀ i : Fin n, ∫ x in (W : Set E), W1p.value w x *
          (⟪∇ (φ : E → ℝ) x, e i⟫_ℝ * ⟪∇ ψ x, e i⟫_ℝ +
            (φ : E → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ ψ y, e i⟫_ℝ) x (e i)) ∂μ =
        (∫ x in (W : Set E), W1p.value w x *
          (⟪∇ (φ : E → ℝ) x, e i⟫_ℝ * ⟪∇ ψ x, e i⟫_ℝ) ∂μ) +
        ∫ x in (W : Set E), W1p.value w x *
          ((φ : E → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ ψ y, e i⟫_ℝ) x (e i)) ∂μ := fun i ↦ by
      rw [← integral_add (hintA i) (hintB i)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_add ..)
    simp_rw [h1, Finset.sum_add_distrib]
    rw [← integral_finsetSum _ (fun i _ ↦ hintA i), ← integral_finsetSum _ (fun i _ ↦ hintB i)]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct]
      congr 1
      simp only [dotProduct, star_trivial, e, EuclideanSpace.inner_single_right, one_mul,
        conj_trivial, mul_comm]
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [smoothLap, e]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hRsum : ∑ i : Fin n, -∫ x in (W : Set E), (φ : E → ℝ) x * ⟪∇ ψ x, e i⟫_ℝ *
        ⟪W1p.gradient w x, e i⟫_ℝ ∂μ =
      -∫ x in (W : Set E), (φ : E → ℝ) x * ⟪W1p.gradient w x, ∇ ψ x⟫_ℝ ∂μ := by
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ ↦ hintC i)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    simp only [star_trivial, e, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLsum, hRsum] at hsum
  linarith

private lemma setIntegral_indicator_subset {W V : Opens Euclid3} (hWV : W ≤ V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Euclid3 → E) :
    ∫ x in (V : Set Euclid3), (W : Set Euclid3).indicator F x = ∫ x in (W : Set Euclid3), F x := by
  rw [setIntegral_indicator W.isOpen.measurableSet, inter_eq_right.mpr hWV]

private lemma transfer_weakStokes_momentum_eq {W V : Opens Euclid3} (hWV : W ≤ V)
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hVψ : (V : Set Euclid3) ∩ tsupport ψ ⊆ W)
    (j : Fin 3)
    {fj p : Lp ℝ 2 (volume.restrict (W : Set Euclid3))} {uj : W1p volume W 2}
    {uVj : W1p volume V 2} {pV fVj : Lp ℝ 2 (volume.restrict (V : Set Euclid3))}
    (hu_grad : (W1p.gradient uVj : Euclid3 → Euclid3) =ᵐ[volume.restrict (V : Set Euclid3)]
      (W : Set Euclid3).indicator (fun x ↦ ψ x • W1p.gradient uj x + W1p.value uj x • ∇ ψ x))
    (hp_ae : (pV : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
      (W : Set Euclid3).indicator (fun x ↦ ψ x * (p : Euclid3 → ℝ) x))
    (hf_ae : (fVj : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
      (W : Set Euclid3).indicator (fun x ↦ ψ x * (fj : Euclid3 → ℝ) x -
        2 * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ - W1p.value uj x * smoothLap ψ x +
        ⟪∇ ψ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ * (p : Euclid3 → ℝ) x))
    (φ : 𝓓(V, ℝ))
    (htest : ⟪W1p.gradient uj, W1p.gradient (W1p.ofTestFunctionₗ volume W 2
        ⟨fun x ↦ ψ x * (φ : Euclid3 → ℝ) x, hψ.mul φ.contDiff, φ.hasCompactSupport.mul_left,
          fun _ hx ↦ hVψ ⟨φ.tsupport_subset (tsupport_mul_subset_right hx),
            tsupport_mul_subset_left hx⟩⟩)⟫_ℝ -
      ⟪p, w1pPartialDerivL (Ω := W) j (W1p.ofTestFunctionₗ volume W 2
        ⟨fun x ↦ ψ x * (φ : Euclid3 → ℝ) x, hψ.mul φ.contDiff, φ.hasCompactSupport.mul_left,
          fun _ hx ↦ hVψ ⟨φ.tsupport_subset (tsupport_mul_subset_right hx),
            tsupport_mul_subset_left hx⟩⟩)⟫_ℝ =
      ⟪fj, W1p.value (W1p.ofTestFunctionₗ volume W 2
        ⟨fun x ↦ ψ x * (φ : Euclid3 → ℝ) x, hψ.mul φ.contDiff, φ.hasCompactSupport.mul_left,
          fun _ hx ↦ hVψ ⟨φ.tsupport_subset (tsupport_mul_subset_right hx),
            tsupport_mul_subset_left hx⟩⟩)⟫_ℝ) :
    ⟪W1p.gradient uVj, W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ -
      ⟪pV, w1pPartialDerivL (Ω := V) j (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
      ⟪fVj, W1p.value (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ := by
  let ej : Euclid3 := EuclideanSpace.single j (1 : ℝ)
  have hgradψ : ContDiff ℝ ∞ (∇ ψ) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.contDiff.comp (hψ.fderiv_right (m := ∞) (by simp))
  have hψj_cd : ContDiff ℝ ∞ (fun x ↦ ⟪∇ ψ x, ej⟫_ℝ) := ContDiff.inner ℝ hgradψ contDiff_const
  let ψφ : 𝓓(W, ℝ) := ⟨fun x ↦ ψ x * (φ : Euclid3 → ℝ) x, hψ.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, fun x hx ↦ hVψ ⟨φ.tsupport_subset (tsupport_mul_subset_right hx),
      tsupport_mul_subset_left hx⟩⟩
  have hLgrad : ⟪W1p.gradient uVj, W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
      ∫ x in (W : Set Euclid3), (ψ x * ⟪W1p.gradient uj x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ +
        W1p.value uj x * ⟪∇ ψ x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ) := by
    rw [L2.inner_def, ← setIntegral_indicator_subset hWV]
    refine integral_congr_ae ?_
    filter_upwards [hu_grad, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2
    rw [W1p.gradient_ofTestFunctionₗ, h1, h2]
    by_cases hxW : x ∈ (W : Set Euclid3)
    · rw [indicator_of_mem hxW, indicator_of_mem hxW, inner_add_left, inner_smul_left,
        inner_smul_left]; simp
    · rw [indicator_of_notMem hxW, indicator_of_notMem hxW, inner_zero_left]
  have hLp : ⟪pV, w1pPartialDerivL (Ω := V) j (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
      ∫ x in (W : Set Euclid3), ψ x * (p : Euclid3 → ℝ) x * ⟪∇ (φ : Euclid3 → ℝ) x, ej⟫_ℝ := by
    rw [inner_lp_eq_setIntegral_real, ← setIntegral_indicator_subset hWV]
    refine integral_congr_ae ?_
    filter_upwards [hp_ae, w1pPartialDerivL_apply_ae (Ω := V) j (W1p.ofTestFunctionₗ volume V 2 φ),
      gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2 h3
    rw [h1, h2, W1p.gradient_ofTestFunctionₗ, h3]
    by_cases hxW : x ∈ (W : Set Euclid3)
    · rw [indicator_of_mem hxW, indicator_of_mem hxW]
    · rw [indicator_of_notMem hxW, indicator_of_notMem hxW, zero_mul]
  have hRf : ⟪fVj, W1p.value (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
      ∫ x in (W : Set Euclid3), (ψ x * (fj : Euclid3 → ℝ) x - 2 * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ -
        W1p.value uj x * smoothLap ψ x + ⟪∇ ψ x, ej⟫_ℝ * (p : Euclid3 → ℝ) x) *
        (φ : Euclid3 → ℝ) x := by
    rw [inner_lp_eq_setIntegral_real, ← setIntegral_indicator_subset hWV]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, testFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2
    rw [h1, W1p.value_ofTestFunctionₗ, h2]
    by_cases hxW : x ∈ (W : Set Euclid3)
    · rw [indicator_of_mem hxW, indicator_of_mem hxW]
    · rw [indicator_of_notMem hxW, indicator_of_notMem hxW, zero_mul]
  have hgrad_ψφ : ∀ x : Euclid3, ∇ (ψφ : Euclid3 → ℝ) x =
      ψ x • ∇ (φ : Euclid3 → ℝ) x + (φ : Euclid3 → ℝ) x • ∇ ψ x := fun x ↦ by
    have h1 : (ψφ : Euclid3 → ℝ) = fun y ↦ ψ y * (φ : Euclid3 → ℝ) y := rfl
    rw [h1]
    apply (InnerProductSpace.toDual ℝ Euclid3).injective
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, map_add, map_smul, add_apply, smul_apply,
      inner_gradient_left, fderiv_fun_mul (hψ.differentiable (by simp) x)
        (φ.contDiff.differentiable (by simp) x), smul_eq_mul]
  have h1_t : ⟪W1p.gradient uj, W1p.gradient (W1p.ofTestFunctionₗ volume W 2 ψφ)⟫_ℝ =
      ∫ x in (W : Set Euclid3), (ψ x * ⟪W1p.gradient uj x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ +
        (φ : Euclid3 → ℝ) x * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψφ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, hgrad_ψφ x, inner_add_right, inner_smul_right,
      inner_smul_right]
  have h2_t : ⟪p, w1pPartialDerivL (Ω := W) j (W1p.ofTestFunctionₗ volume W 2 ψφ)⟫_ℝ =
      ∫ x in (W : Set Euclid3), (ψ x * (p : Euclid3 → ℝ) x * ⟪∇ (φ : Euclid3 → ℝ) x, ej⟫_ℝ +
        (φ : Euclid3 → ℝ) x * (p : Euclid3 → ℝ) x * ⟪∇ ψ x, ej⟫_ℝ) := by
    rw [inner_lp_eq_setIntegral_real]
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := W) j (W1p.ofTestFunctionₗ volume W 2 ψφ),
      gradientTestFunctionLp_apply_ae (mu := volume) 2 ψφ] with x hx1 hx2
    rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2, hgrad_ψφ x, inner_add_left, inner_smul_left,
      inner_smul_left]
    simp only [conj_trivial]; ring
  have h3_t : ⟪fj, W1p.value (W1p.ofTestFunctionₗ volume W 2 ψφ)⟫_ℝ =
      ∫ x in (W : Set Euclid3), ψ x * (fj : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x := by
    rw [inner_lp_eq_setIntegral_real]
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 ψφ] with x hx
    rw [W1p.value_ofTestFunctionₗ, hx]
    change (fj : Euclid3 → ℝ) x * (ψ x * (φ : Euclid3 → ℝ) x) = _; ring
  have htest_exp :
      (∫ x in (W : Set Euclid3), (ψ x * ⟪W1p.gradient uj x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ +
        (φ : Euclid3 → ℝ) x * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ)) -
      (∫ x in (W : Set Euclid3), (ψ x * (p : Euclid3 → ℝ) x * ⟪∇ (φ : Euclid3 → ℝ) x, ej⟫_ℝ +
        (φ : Euclid3 → ℝ) x * (p : Euclid3 → ℝ) x * ⟪∇ ψ x, ej⟫_ℝ)) =
      ∫ x in (W : Set Euclid3), ψ x * (fj : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x := by
    rw [← h1_t, ← h2_t, ← h3_t]; exact htest
  have hibp := setIntegral_w1p_inner_grad_cutoff uj hψ hVψ φ
  let μW := volume.restrict (W : Set Euclid3)
  have hcs_gφ : HasCompactSupport (∇ (φ : Euclid3 → ℝ)) :=
    HasCompactSupport.gradient φ.hasCompactSupport
  have hI1 : Integrable (fun x ↦ ψ x * ⟪W1p.gradient uj x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ) μW := by
    have hm : MemLp (fun x ↦ ψ x • ∇ (φ : Euclid3 → ℝ) x) 2 μW :=
      ((hψ.continuous.smul (ContDiff.continuous_gradient φ.contDiff (by simp))
        ).memLp_of_hasCompactSupport hcs_gφ.smul_left).restrict _
    exact (integrable_inner_of_memLp_two (Lp.memLp (W1p.gradient uj)) hm).congr
      (Eventually.of_forall fun x ↦ by simp [inner_smul_right])
  have hI2 : Integrable (fun x ↦ W1p.value uj x * ⟪∇ ψ x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ) μW :=
    (Lp.memLp (W1p.value uj)).integrable_mul
      (((hgradψ.continuous.inner (ContDiff.continuous_gradient φ.contDiff (by simp))
        ).memLp_of_hasCompactSupport (p := 2) (hasCompactSupport_inner_right_of hcs_gφ)).restrict _)
  have hI3 : Integrable (fun x ↦ (φ : Euclid3 → ℝ) x * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ) μW := by
    have hm : MemLp (fun x ↦ (φ : Euclid3 → ℝ) x • ∇ ψ x) 2 μW :=
      ((φ.continuous.smul hgradψ.continuous).memLp_of_hasCompactSupport
        φ.hasCompactSupport.smul_right).restrict _
    exact (integrable_inner_of_memLp_two (Lp.memLp (W1p.gradient uj)) hm).congr
      (Eventually.of_forall fun x ↦ by simp [inner_smul_right])
  have hI4 : Integrable (fun x ↦ W1p.value uj x * smoothLap ψ x * (φ : Euclid3 → ℝ) x) μW :=
    ((Lp.memLp (W1p.value uj)).integrable_mul
      ((((contDiff_smoothLap hψ).continuous.mul φ.continuous).memLp_of_hasCompactSupport (p := 2)
        φ.hasCompactSupport.mul_left).restrict _)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  have hI5 : Integrable (fun x ↦ ψ x * (p : Euclid3 → ℝ) x * ⟪∇ (φ : Euclid3 → ℝ) x, ej⟫_ℝ) μW := by
    have hcont : Continuous (fun x ↦ ψ x * ⟪∇ (φ : Euclid3 → ℝ) x, ej⟫_ℝ) :=
      hψ.continuous.mul ((ContDiff.continuous_gradient φ.contDiff (by simp)).inner continuous_const)
    exact ((Lp.memLp p).integrable_mul ((hcont.memLp_of_hasCompactSupport (p := 2)
      (hasCompactSupport_inner_left_of hcs_gφ).mul_left).restrict _)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  have hI6 : Integrable (fun x ↦ (φ : Euclid3 → ℝ) x * (p : Euclid3 → ℝ) x * ⟪∇ ψ x, ej⟫_ℝ) μW :=
    ((Lp.memLp p).integrable_mul
      (((φ.continuous.mul hψj_cd.continuous).memLp_of_hasCompactSupport (p := 2)
        φ.hasCompactSupport.mul_right).restrict _)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  have hI7 : Integrable (fun x ↦ ψ x * (fj : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x) μW :=
    ((Lp.memLp fj).integrable_mul
      (((hψ.continuous.mul φ.continuous).memLp_of_hasCompactSupport (p := 2)
        φ.hasCompactSupport.mul_left).restrict _)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [hLgrad, hLp, hRf, integral_add hI1 hI2, hibp]
  rw [integral_add hI1 hI3, integral_add hI5 hI6] at htest_exp
  have hRf_exp : ∫ x in (W : Set Euclid3), (ψ x * (fj : Euclid3 → ℝ) x -
        2 * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ - W1p.value uj x * smoothLap ψ x +
        ⟪∇ ψ x, ej⟫_ℝ * (p : Euclid3 → ℝ) x) * (φ : Euclid3 → ℝ) x =
      (∫ x in (W : Set Euclid3), ψ x * (fj : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x) -
      2 * (∫ x in (W : Set Euclid3), (φ : Euclid3 → ℝ) x * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ) -
      (∫ x in (W : Set Euclid3), W1p.value uj x * smoothLap ψ x * (φ : Euclid3 → ℝ) x) +
      (∫ x in (W : Set Euclid3), (φ : Euclid3 → ℝ) x * (p : Euclid3 → ℝ) x * ⟪∇ ψ x, ej⟫_ℝ) := by
    have hsplit := integral_congr_ae (μ := μW) (Eventually.of_forall fun x ↦
      show (ψ x * (fj : Euclid3 → ℝ) x - 2 * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ -
          W1p.value uj x * smoothLap ψ x + ⟪∇ ψ x, ej⟫_ℝ * (p : Euclid3 → ℝ) x) *
          (φ : Euclid3 → ℝ) x =
        (((ψ x * (fj : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x -
          2 * ((φ : Euclid3 → ℝ) x * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ)) -
          W1p.value uj x * smoothLap ψ x * (φ : Euclid3 → ℝ) x) +
          (φ : Euclid3 → ℝ) x * (p : Euclid3 → ℝ) x * ⟪∇ ψ x, ej⟫_ℝ) by ring)
    have hI73 : Integrable (fun x ↦ ψ x * (fj : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x -
        2 * ((φ : Euclid3 → ℝ) x * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ)) μW := hI7.sub (hI3.const_mul 2)
    have hI734 : Integrable (fun x ↦ (ψ x * (fj : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x -
        2 * ((φ : Euclid3 → ℝ) x * ⟪W1p.gradient uj x, ∇ ψ x⟫_ℝ)) -
        W1p.value uj x * smoothLap ψ x * (φ : Euclid3 → ℝ) x) μW := hI73.sub hI4
    rw [hsplit, integral_add hI734 hI6, integral_sub hI73 hI4, integral_sub hI7 (hI3.const_mul 2),
      integral_const_mul]
  rw [hRf_exp]; linarith

private lemma norm_extendByZero_mul_le {S T : Opens Euclid3} (hST : S ≤ T)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Lp F 2 (volume.restrict (S : Set Euclid3))} {c : ℝ} (hc : 0 ≤ c)
    {f : Euclid3 → E} (hf : MemLp f 2 (volume.restrict (S : Set Euclid3)))
    (hle : ∀ᵐ x ∂volume.restrict (S : Set Euclid3), ‖f x‖ ≤ c * ‖(g : Euclid3 → F) x‖) :
    ‖extendByZeroLpₗᵢ ℝ volume S.isOpen.measurableSet.nullMeasurableSet hST (hf.toLp f)‖ ≤
      c * ‖g‖ := by
  rw [LinearIsometry.norm_map, Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm (hf.toLp f : Euclid3 → E) 2 (volume.restrict (S : Set Euclid3)) ≤
      ENNReal.ofReal c * eLpNorm (g : Euclid3 → F) 2 (volume.restrict (S : Set Euclid3)) := by
    rw [eLpNorm_congr_ae hf.coeFn_toLp]
    calc eLpNorm f 2 (volume.restrict (S : Set Euclid3))
        ≤ eLpNorm (c • (g : Euclid3 → F)) 2 (volume.restrict (S : Set Euclid3)) :=
          eLpNorm_mono_ae hf.aestronglyMeasurable (hle.mono fun x hx ↦ by
            simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] using hx)
      _ = ENNReal.ofReal c * eLpNorm (g : Euclid3 → F) 2 (volume.restrict (S : Set Euclid3)) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc]
  have hne : ENNReal.ofReal c * eLpNorm (g : Euclid3 → F) 2 (volume.restrict (S : Set Euclid3)) ≠
      ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top
  have h2 := ENNReal.toReal_mono hne h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2

private lemma extendByZero_toLp_ae_indicator {S V : Opens Euclid3} (hSV : S ≤ V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Euclid3 → E} (hF : MemLp F 2 (volume.restrict (S : Set Euclid3))) :
    ((extendByZeroLpₗᵢ ℝ volume S.isOpen.measurableSet.nullMeasurableSet hSV (hF.toLp F) :
        Lp E 2 (volume.restrict (V : Set Euclid3))) : Euclid3 → E) =ᵐ[
      volume.restrict (V : Set Euclid3)] (S : Set Euclid3).indicator F := by
  have h1 := coeFn_extendByZeroLpₗᵢ ℝ S.isOpen.measurableSet.nullMeasurableSet hSV (hF.toLp F)
  have h2 := ae_restrict_of_ae (s := (V : Set Euclid3))
    ((ae_eq_restrict_iff_indicator_ae_eq S.isOpen.measurableSet).mp hF.coeFn_toLp)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]

private lemma transfer_weakStokes_grad_uV_le {A U V W : Opens Euclid3}
    (hAU : A ≤ U) (hAV : A ≤ V) (hWU : W ≤ U) (hWV : W ≤ V) (hAW : A ≤ W)
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    (hψN₀ : ∀ x, |ψ x| ≤ N₀) (hgψN₀ : ∀ x, ‖∇ ψ x‖ ≤ N₀)
    (hgs : tsupport (∇ ψ) ⊆ (A : Set Euclid3))
    {uj : W1p volume U 2} {uVj : W1p volume V 2}
    (hgrad_ae : (W1p.gradient uVj : Euclid3 → Euclid3) =ᵐ[volume.restrict (V : Set Euclid3)]
      (W : Set Euclid3).indicator
        (fun x ↦ ψ x • W1p.gradient (W1p.restrictL hWU uj) x +
          W1p.value (W1p.restrictL hWU uj) x • ∇ ψ x))
    (huA_val_eq : ∀ᵐ x ∂volume.restrict (V : Set Euclid3), x ∈ (A : Set Euclid3) →
      W1p.value (W1p.restrictL hAU uj) x = W1p.value (W1p.restrictL hWU uj) x) :
    ‖W1p.gradient uVj‖ ≤ N₀ * ‖W1p.gradient uj‖ + N₀ * ‖W1p.value (W1p.restrictL hAU uj)‖ := by
  have hgradψ : ContDiff ℝ ∞ (∇ ψ) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.contDiff.comp (hψ.fderiv_right (m := ∞) (by simp))
  have hm1 : MemLp (fun x ↦ ψ x • W1p.gradient (W1p.restrictL hWU uj) x) 2
      (volume.restrict (W : Set Euclid3)) :=
    (Lp.memLp (W1p.gradient (W1p.restrictL hWU uj))).of_le_mul (c := N₀)
      (hψ.continuous.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable (W1p.gradient (W1p.restrictL hWU uj))))
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hψN₀ x) (norm_nonneg _))
  have hm2 : MemLp (fun x ↦ W1p.value (W1p.restrictL hAU uj) x • ∇ ψ x) 2
      (volume.restrict (A : Set Euclid3)) :=
    (Lp.memLp (W1p.value (W1p.restrictL hAU uj))).of_le_mul (c := N₀)
      ((Lp.aestronglyMeasurable (W1p.value (W1p.restrictL hAU uj))).smul
        hgradψ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hgψN₀ x) (norm_nonneg _))
  let g1 : Lp Euclid3 2 (volume.restrict (V : Set Euclid3)) :=
    extendByZeroLpₗᵢ ℝ volume W.isOpen.measurableSet.nullMeasurableSet hWV (hm1.toLp _)
  let g2 : Lp Euclid3 2 (volume.restrict (V : Set Euclid3)) :=
    extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet hAV (hm2.toLp _)
  have hgu_eq : W1p.gradient uVj = g1 + g2 := by
    apply Lp.ext
    filter_upwards [hgrad_ae, Lp.coeFn_add g1 g2,
      extendByZero_toLp_ae_indicator hWV hm1,
      extendByZero_toLp_ae_indicator hAV hm2, huA_val_eq] with x hlg hadd h1 h2 hvA
    rw [hlg, hadd, Pi.add_apply, h1, h2]
    by_cases hxA : x ∈ (A : Set Euclid3)
    · have hxW : x ∈ (W : Set Euclid3) := hAW hxA
      simp only [indicator_of_mem hxA, indicator_of_mem hxW, hvA hxA]
    · have hng : x ∉ tsupport (∇ ψ) := fun hx ↦ hxA (hgs hx)
      have hg0 : ∇ ψ x = 0 := image_eq_zero_of_notMem_tsupport hng
      by_cases hxW : x ∈ (W : Set Euclid3)
      · simp only [indicator_of_notMem hxA, indicator_of_mem hxW, hg0, smul_zero, add_zero]
      · simp only [indicator_of_notMem hxA, indicator_of_notMem hxW, add_zero]
  have hn1 : ‖g1‖ ≤ N₀ * ‖W1p.gradient uj‖ :=
    (norm_extendByZero_mul_le hWV hN₀ hm1 (g := W1p.gradient (W1p.restrictL hWU uj))
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψN₀ x) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (lp_norm_restrictL_grad_le hWU uj) hN₀)
  have hn2 : ‖g2‖ ≤ N₀ * ‖W1p.value (W1p.restrictL hAU uj)‖ :=
    norm_extendByZero_mul_le hAV hN₀ hm2 (g := W1p.value (W1p.restrictL hAU uj))
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hgψN₀ x) (norm_nonneg _))
  rw [hgu_eq]
  exact (norm_add_le g1 g2).trans (add_le_add hn1 hn2)

private lemma transfer_weakStokes_div_eq {A W V : Opens Euclid3} {ψ : Euclid3 → ℝ}
    (hAW : A ≤ W) (hgs : tsupport (∇ ψ) ⊆ (A : Set Euclid3))
    {uW : Fin 3 → W1p volume W 2} {uV hVj : Fin 3 → W1p volume V 2}
    (hdivW : ∑ j : Fin 3, w1pPartialDerivL (Ω := W) j (uW j) = 0)
    (huV_grad : ∀ j : Fin 3,
      (W1p.gradient (uV j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (V : Set Euclid3)]
        (W : Set Euclid3).indicator
          (fun x ↦ ψ x • W1p.gradient (uW j) x + W1p.value (uW j) x • ∇ ψ x))
    (hhVj_val : ∀ j : Fin 3,
      (W1p.value (hVj j) : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
        (A : Set Euclid3).indicator
          (fun x ↦ ⟪∇ ψ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ * W1p.value (uW j) x)) :
    ∑ j : Fin 3, w1pPartialDerivL (Ω := V) j (uV j) = W1p.value (∑ j : Fin 3, hVj j) := by
  let e : Fin 3 → Euclid3 := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hval_hV : W1p.value (∑ j : Fin 3, hVj j) = ∑ j : Fin 3, W1p.value (hVj j) := by
    simp only [← W1p.valueL_apply, map_sum]
  rw [hval_hV]
  apply Lp.ext
  have hdivW_zero : (fun x ↦ ∑ j : Fin 3, ⟪W1p.gradient (uW j) x, e j⟫_ℝ) =ᵐ[
      volume.restrict (W : Set Euclid3)] 0 := by
    have hdiv0 : ((∑ j : Fin 3, w1pPartialDerivL (Ω := W) j (uW j) : Lp ℝ 2 _) : Euclid3 → ℝ)
        =ᵐ[volume.restrict (W : Set Euclid3)] (0 : Euclid3 → ℝ) := by
      rw [hdivW]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [hdiv0,
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := W) j (uW j)),
      ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivL_apply_ae (Ω := W) j (uW j)] with
      x hx1 hx2 hx3
    rw [← hx1, hx2]
    exact (Finset.sum_congr rfl fun j _ ↦ hx3 j).symm
  have hdivW_V : ∀ᵐ x ∂volume.restrict (V : Set Euclid3), x ∈ (W : Set Euclid3) →
      ∑ j : Fin 3, ⟪W1p.gradient (uW j) x, e j⟫_ℝ = 0 :=
    ae_restrict_of_ae ((ae_restrict_iff' W.isOpen.measurableSet).mp hdivW_zero)
  filter_upwards [
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := V) j (uV j)),
    ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivL_apply_ae (Ω := V) j (uV j),
    ae_all_iff.mpr huV_grad,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ W1p.value (hVj j)),
    ae_all_iff.mpr hhVj_val, hdivW_V] with x hLs hLp hLg hRs hRv hdivW_x
  rw [hLs, hRs]
  by_cases hxW : x ∈ (W : Set Euclid3)
  · have hL : ∑ j : Fin 3, (w1pPartialDerivL (Ω := V) j (uV j) : Euclid3 → ℝ) x =
        ψ x * (∑ j : Fin 3, ⟪W1p.gradient (uW j) x, e j⟫_ℝ) +
        ∑ j : Fin 3, ⟪∇ ψ x, e j⟫_ℝ * W1p.value (uW j) x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hLp j, hLg j, indicator_of_mem hxW, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial, e, mul_comm]
    rw [hL, hdivW_x hxW, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hRv j]
    by_cases hxA : x ∈ (A : Set Euclid3)
    · rw [indicator_of_mem hxA]
    · have hng : x ∉ tsupport (∇ ψ) := fun hx ↦ hxA (hgs hx)
      rw [indicator_of_notMem hxA, image_eq_zero_of_notMem_tsupport hng,
        inner_zero_left, zero_mul]
  · have hL0 : ∑ j : Fin 3, (w1pPartialDerivL (Ω := V) j (uV j) : Euclid3 → ℝ) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hLp j, hLg j, indicator_of_notMem hxW, inner_zero_left]
    have hxA : x ∉ (A : Set Euclid3) := fun h ↦ hxW (hAW h)
    have hR0 : ∑ j : Fin 3, (W1p.value (hVj j) : Euclid3 → ℝ) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hRv j, indicator_of_notMem hxA]
    rw [hL0, hR0]

/-- **Unified Smooth-Cutoff Weak-Stokes Transfer**: given a smooth cutoff $\psi$ whose gradient is
compactly supported inside a fixed open set $A$ with bounded $|\psi|, \|\nabla \psi\|$, any
divergence-free Dirichlet weak Stokes solution $(u, p)$ on $U$ transfers via $\psi$ to a Dirichlet
weak Stokes solution $(u_V, p_V)$ on $V$ (whenever $A \le U \sqcap V$ and $U, V$ agree on
$\mathrm{tsupport}\, \psi$) with all norms controlled purely by $\sum \|f_j\|_{L^2(U)}$,
$\sum \|\nabla u_j\|_{L^2(U)}$, $\sum \|u_j|_A\|_{L^2(A)}$, and $\|p|_A\|_{L^2(A)}$. -/
public theorem exists_transfer_weakStokes {A : Opens Euclid3} {ψ : Euclid3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
    {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (hψN₀ : ∀ x, |ψ x| ≤ N₀) (hgψN₀ : ∀ x, ‖∇ ψ x‖ ≤ N₀)
    (hgc : HasCompactSupport (∇ ψ)) (hgs : tsupport (∇ ψ) ⊆ (A : Set Euclid3)) :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧
      ∀ {U V : Opens Euclid3} (hAU : A ≤ U), A ≤ V →
        ((V : Set Euclid3) ∩ tsupport ψ ⊆ U) →
        ((U : Set Euclid3) ∩ tsupport ψ ⊆ V) →
        ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
          {u : Fin 3 → W1p volume U 2}
          {p : Lp ℝ 2 (volume.restrict (U : Set Euclid3))},
          IsWeakStokesOn U f 0 u p →
          (∀ j : Fin 3, u j ∈ w1p0Submodule volume U 2) →
          ∃ (fV : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3)))
            (hV : W1p volume V 2) (uV : Fin 3 → W1p volume V 2)
            (pV : Lp ℝ 2 (volume.restrict (V : Set Euclid3))),
            IsWeakStokesOn V fV (W1p.value hV) uV pV ∧
            (∀ j : Fin 3, uV j ∈ w1p0Submodule volume V 2) ∧
            (∀ j : Fin 3, (W1p.value (uV j) : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
              ((U ⊓ V : Opens Euclid3) : Set Euclid3).indicator
                (fun x ↦ ψ x * W1p.value (u j) x)) ∧
            ((pV : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
              ((U ⊓ V : Opens Euclid3) : Set Euclid3).indicator
                (fun x ↦ ψ x * (p : Euclid3 → ℝ) x)) ∧
            (∑ l : Fin 3, ‖fV l‖ + ‖W1p.gradient hV‖ + ‖W1p.value hV‖ +
                ∑ l : Fin 3, ‖W1p.gradient (uV l)‖) ≤
              C_ψ * (∑ l : Fin 3, ‖f l‖ + ∑ l : Fin 3, ‖W1p.gradient (u l)‖ +
                ∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAU (u l))‖ +
                ‖Wkp.restrictL hAU 0 p‖) := by
  let e : Fin 3 → Euclid3 := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hgradψ : ContDiff ℝ ∞ (∇ ψ) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.contDiff.comp (hψ.fderiv_right (m := ∞) (by simp))
  have hψj_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x ↦ ⟪∇ ψ x, e j⟫_ℝ) := fun j ↦
    ContDiff.inner ℝ hgradψ contDiff_const
  have hψj_cs : ∀ j : Fin 3, HasCompactSupport (fun x ↦ ⟪∇ ψ x, e j⟫_ℝ) := fun j ↦
    HasCompactSupport.of_support_subset_isCompact hgc.isCompact
      ((subset_tsupport _).trans (tsupport_gradCoord_subset j))
  choose N₁ hN₁ hψjN₁ hgψjN₁ using fun j : Fin 3 ↦
    ((hψj_cd j).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hψj_cs j)
  obtain ⟨N₂, hN₂⟩ := (contDiff_smoothLap hψ).continuous.bounded_above_of_compact_support
    (hasCompactSupport_smoothLap hgc)
  have hN₂_nn : 0 ≤ N₂ := (norm_nonneg _).trans (hN₂ 0)
  let Nmax : ℝ := max N₀ (max (∑ j : Fin 3, N₁ j) N₂)
  have hN₀_le : N₀ ≤ Nmax := le_max_left _ _
  have hN₁_le : ∀ j : Fin 3, N₁ j ≤ Nmax := fun j ↦
    (Finset.single_le_sum (fun k _ ↦ hN₁ k) (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hN₂_le : N₂ ≤ Nmax := (le_max_right _ _).trans (le_max_right _ _)
  have hNmax_nn : 0 ≤ Nmax := hN₀.trans hN₀_le
  refine ⟨12 * Nmax + 1, by positivity, fun {U V} hAU hAV hVU hUV {f u p} hs hu0 ↦ ?_⟩
  let W : Opens Euclid3 := U ⊓ V
  have hWU : W ≤ U := inf_le_left
  have hWV : W ≤ V := inf_le_right
  have hAW : A ≤ W := le_inf hAU hAV
  have hVψW : (V : Set Euclid3) ∩ tsupport ψ ⊆ (W : Set Euclid3) := fun _ hx ↦ ⟨hVU hx, hx.1⟩
  have hVψjA : ∀ j : Fin 3,
      (V : Set Euclid3) ∩ tsupport (fun x ↦ ⟪∇ ψ x, e j⟫_ℝ) ⊆ (A : Set Euclid3) :=
    fun j _ hx ↦ hgs (tsupport_gradCoord_subset j hx.2)
  let uW : Fin 3 → W1p volume W 2 := fun j ↦ W1p.restrictL hWU (u j)
  let fW : Fin 3 → Lp ℝ 2 (volume.restrict (W : Set Euclid3)) := fun j ↦ Wkp.restrictL hWU 0 (f j)
  let pW : Lp ℝ 2 (volume.restrict (W : Set Euclid3)) := Wkp.restrictL hWU 0 p
  let uA : Fin 3 → W1p volume A 2 := fun j ↦ W1p.restrictL hAU (u j)
  let pA : Lp ℝ 2 (volume.restrict (A : Set Euclid3)) := Wkp.restrictL hAU 0 p
  have hsW : IsWeakStokesOn W fW 0 uW pW := by
    have h1 := hs.restrict hWU
    have h0 : Wkp.restrictL hWU 0 (0 : Lp ℝ 2 (volume.restrict (U : Set Euclid3))) = 0 :=
      map_zero _
    rwa [h0] at h1
  let uV : Fin 3 → W1p volume V 2 := fun j ↦
    W1p.localizeL hWV ψ hψ hN₀ (fun x _ ↦ hψN₀ x) (fun x _ ↦ hgψN₀ x) hVψW (uW j)
  have huV0 : ∀ j : Fin 3, uV j ∈ w1p0Submodule volume V 2 := fun j ↦
    W1p.localizeL_restrictL_mem_w1p0Submodule hψ hN₀ (fun x _ ↦ hψN₀ x) (fun x _ ↦ hgψN₀ x)
      hVU hUV (hu0 j)
  let hVj : Fin 3 → W1p volume V 2 := fun j ↦
    W1p.localizeL hAV (fun x ↦ ⟪∇ ψ x, e j⟫_ℝ) (hψj_cd j) (hN₁ j)
      (fun x _ ↦ hψjN₁ j x) (fun x _ ↦ hgψjN₁ j x) (hVψjA j) (uA j)
  let hV : W1p volume V 2 := ∑ j : Fin 3, hVj j
  have hpW_mem : MemLp (fun x ↦ ψ x * (pW : Euclid3 → ℝ) x) 2
      (volume.restrict (W : Set Euclid3)) :=
    (Lp.memLp pW).of_le_mul (c := N₀)
      (hψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable pW))
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hψN₀ x) (norm_nonneg _))
  let pV : Lp ℝ 2 (volume.restrict (V : Set Euclid3)) :=
    extendByZeroLpₗᵢ ℝ volume W.isOpen.measurableSet.nullMeasurableSet hWV (hpW_mem.toLp _)
  have hfW_mem : ∀ j : Fin 3, MemLp (fun x ↦ ψ x * (fW j : Euclid3 → ℝ) x) 2
      (volume.restrict (W : Set Euclid3)) := fun j ↦
    (Lp.memLp (fW j)).of_le_mul (c := N₀)
      (hψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (fW j)))
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hψN₀ x) (norm_nonneg _))
  have hfA1_mem : ∀ j : Fin 3, MemLp (fun x ↦ 2 * ⟪W1p.gradient (uA j) x, ∇ ψ x⟫_ℝ) 2
      (volume.restrict (A : Set Euclid3)) := fun j ↦
    (Lp.memLp (W1p.gradient (uA j))).of_le_mul (c := 2 * N₀)
      (aestronglyMeasurable_const.mul
        ((Lp.aestronglyMeasurable _).inner hgradψ.continuous.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hgψN₀ x) (norm_nonneg _))
  have hfA2_mem : ∀ j : Fin 3, MemLp (fun x ↦ W1p.value (uA j) x * smoothLap ψ x) 2
      (volume.restrict (A : Set Euclid3)) := fun j ↦
    (Lp.memLp (W1p.value (uA j))).of_le_mul (c := N₂)
      ((Lp.aestronglyMeasurable _).mul (contDiff_smoothLap hψ).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hN₂ x) (norm_nonneg _))
  have hfA3_mem : ∀ j : Fin 3, MemLp (fun x ↦ ⟪∇ ψ x, e j⟫_ℝ * (pA : Euclid3 → ℝ) x) 2
      (volume.restrict (A : Set Euclid3)) := fun j ↦
    (Lp.memLp pA).of_le_mul (c := N₀)
      ((hψj_cd j).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable pA))
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        have hbj : |⟪∇ ψ x, e j⟫_ℝ| ≤ N₀ := by
          have he : ‖e j‖ = 1 := by simp [e]
          simpa [he] using (abs_real_inner_le_norm (∇ ψ x) (e j)).trans
            (by rw [he, mul_one]; exact hgψN₀ x)
        exact mul_le_mul_of_nonneg_right hbj (norm_nonneg _))
  let fV0 : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3)) := fun j ↦
    extendByZeroLpₗᵢ ℝ volume W.isOpen.measurableSet.nullMeasurableSet hWV ((hfW_mem j).toLp _)
  let fV1 : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3)) := fun j ↦
    extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet hAV ((hfA1_mem j).toLp _)
  let fV2 : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3)) := fun j ↦
    extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet hAV ((hfA2_mem j).toLp _)
  let fV3 : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3)) := fun j ↦
    extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet hAV ((hfA3_mem j).toLp _)
  let fV : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3)) := fun j ↦
    fV0 j - fV1 j - fV2 j + fV3 j
  have huA_val_eq : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (V : Set Euclid3), x ∈ (A : Set Euclid3) →
      W1p.value (uA j) x = W1p.value (uW j) x := fun j ↦ by
    have h1 : W1p.restrictL hAW (uW j) = uA j := W1p.restrictL_restrictL hWU hAW (u j)
    have h2 : (W1p.value (uA j) : Euclid3 → ℝ) =ᵐ[volume.restrict (A : Set Euclid3)]
        W1p.value (uW j) := by rw [← h1]; exact W1p.value_restrictL_ae hAW (uW j)
    exact ae_restrict_of_ae ((ae_restrict_iff' A.isOpen.measurableSet).mp h2)
  have huA_grad_eq : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (V : Set Euclid3), x ∈ (A : Set Euclid3) →
      W1p.gradient (uA j) x = W1p.gradient (uW j) x := fun j ↦ by
    have h1 : W1p.restrictL hAW (uW j) = uA j := W1p.restrictL_restrictL hWU hAW (u j)
    have h2 : (W1p.gradient (uA j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (A : Set Euclid3)]
        W1p.gradient (uW j) := by rw [← h1]; exact W1p.gradient_restrictL_ae hAW (uW j)
    exact ae_restrict_of_ae ((ae_restrict_iff' A.isOpen.measurableSet).mp h2)
  have hpA_eq : ∀ᵐ x ∂volume.restrict (V : Set Euclid3), x ∈ (A : Set Euclid3) →
      (pA : Euclid3 → ℝ) x = (pW : Euclid3 → ℝ) x := by
    have h1 : Wkp.restrictL hAW 0 pW = pA := Wkp.restrictL_restrictL hWU hAW 0 p
    have h2 : (pA : Euclid3 → ℝ) =ᵐ[volume.restrict (A : Set Euclid3)] pW := by
      rw [← h1]
      have h := Wkp.value_restrictL_ae hAW 0 pW
      rwa [Wkp.value_zero, Wkp.value_zero] at h
    exact ae_restrict_of_ae ((ae_restrict_iff' A.isOpen.measurableSet).mp h2)
  have hpV_aeW : (pV : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
      (W : Set Euclid3).indicator (fun x ↦ ψ x * (pW : Euclid3 → ℝ) x) :=
    extendByZero_toLp_ae_indicator hWV hpW_mem
  have hfV_aeW : ∀ j : Fin 3, (fV j : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
      (W : Set Euclid3).indicator (fun x ↦ ψ x * (fW j : Euclid3 → ℝ) x -
        2 * ⟪W1p.gradient (uW j) x, ∇ ψ x⟫_ℝ - W1p.value (uW j) x * smoothLap ψ x +
        ⟪∇ ψ x, e j⟫_ℝ * (pW : Euclid3 → ℝ) x) := fun j ↦ by
    filter_upwards [Lp.coeFn_add (fV0 j - fV1 j - fV2 j) (fV3 j),
      Lp.coeFn_sub (fV0 j - fV1 j) (fV2 j), Lp.coeFn_sub (fV0 j) (fV1 j),
      extendByZero_toLp_ae_indicator hWV (hfW_mem j),
      extendByZero_toLp_ae_indicator hAV (hfA1_mem j),
      extendByZero_toLp_ae_indicator hAV (hfA2_mem j),
      extendByZero_toLp_ae_indicator hAV (hfA3_mem j),
      huA_val_eq j, huA_grad_eq j, hpA_eq] with x ha hb hc h0 h1 h2 h3 hvA hgA hpA
    rw [ha, Pi.add_apply, hb, Pi.sub_apply, hc, Pi.sub_apply, h0, h1, h2, h3]
    by_cases hxA : x ∈ (A : Set Euclid3)
    · have hxW : x ∈ (W : Set Euclid3) := hAW hxA
      simp only [indicator_of_mem hxA, indicator_of_mem hxW, hvA hxA, hgA hxA, hpA hxA]
    · have hng : x ∉ tsupport (∇ ψ) := fun hx ↦ hxA (hgs hx)
      have hg0 : ∇ ψ x = 0 := image_eq_zero_of_notMem_tsupport hng
      have hl0 : smoothLap ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hng (tsupport_smoothLap_subset h)
      by_cases hxW : x ∈ (W : Set Euclid3)
      · simp only [indicator_of_notMem hxA, indicator_of_mem hxW, hg0, hl0,
          inner_zero_right, inner_zero_left, mul_zero, zero_mul, sub_zero, add_zero]
      · simp only [indicator_of_notMem hxA, indicator_of_notMem hxW, sub_zero, add_zero]
  obtain ⟨hsW1, hsW2⟩ := isWeakStokesOn_iff.mp hsW
  have huV_grad : ∀ j : Fin 3,
      (W1p.gradient (uV j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (V : Set Euclid3)]
        (W : Set Euclid3).indicator
          (fun x ↦ ψ x • W1p.gradient (uW j) x + W1p.value (uW j) x • ∇ ψ x) := fun j ↦
    W1p.gradient_localizeL_ae hWV hψ hN₀ (fun x _ ↦ hψN₀ x) (fun x _ ↦ hgψN₀ x) hVψW (uW j)
  have hhVj_val : ∀ j : Fin 3,
      (W1p.value (hVj j) : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
        (A : Set Euclid3).indicator (fun x ↦ ⟪∇ ψ x, e j⟫_ℝ * W1p.value (uW j) x) := fun j ↦ by
    filter_upwards [W1p.value_localizeL_ae hAV (hψj_cd j) (hN₁ j) (fun x _ ↦ hψjN₁ j x)
      (fun x _ ↦ hgψjN₁ j x) (hVψjA j) (uA j), huA_val_eq j] with x h1 hvA
    rw [h1]
    by_cases hxA : x ∈ (A : Set Euclid3)
    · rw [indicator_of_mem hxA, indicator_of_mem hxA, smul_eq_mul, hvA hxA]
    · rw [indicator_of_notMem hxA, indicator_of_notMem hxA]
  refine ⟨fV, hV, uV, pV,
    isWeakStokesOn_iff.mpr ⟨transfer_weakStokes_div_eq hAW hgs hsW1 huV_grad hhVj_val,
      fun j φ ↦ transfer_weakStokes_momentum_eq hWV hψ hVψW j (huV_grad j) hpV_aeW (hfV_aeW j) φ
        (hsW2 j _)⟩,
    huV0, ?_, ?_, ?_⟩
  · intro j
    have huW_ae := ae_restrict_of_ae (s := (V : Set Euclid3))
      ((ae_restrict_iff' W.isOpen.measurableSet).mp (W1p.value_restrictL_ae hWU (u j)))
    filter_upwards [W1p.value_localizeL_ae hWV hψ hN₀ (fun x _ ↦ hψN₀ x) (fun x _ ↦ hgψN₀ x)
      hVψW (uW j), huW_ae] with x h1 h2
    rw [h1]
    by_cases hxW : x ∈ (W : Set Euclid3)
    · rw [indicator_of_mem hxW, indicator_of_mem hxW, smul_eq_mul, h2 hxW]
    · rw [indicator_of_notMem hxW, indicator_of_notMem hxW]
  · have hpW0 : (pW : Euclid3 → ℝ) =ᵐ[volume.restrict (W : Set Euclid3)] (p : Euclid3 → ℝ) := by
      have h := Wkp.value_restrictL_ae hWU 0 p
      rwa [Wkp.value_zero, Wkp.value_zero] at h
    have hpW_ae := ae_restrict_of_ae (s := (V : Set Euclid3))
      ((ae_restrict_iff' W.isOpen.measurableSet).mp hpW0)
    filter_upwards [hpV_aeW, hpW_ae] with x h1 h2
    rw [h1]
    by_cases hxW : x ∈ (W : Set Euclid3)
    · rw [indicator_of_mem hxW, indicator_of_mem hxW, h2 hxW]
    · rw [indicator_of_notMem hxW, indicator_of_notMem hxW]
  · have h_fV_j : ∀ j : Fin 3, ‖fV j‖ ≤ N₀ * ‖f j‖ + 2 * N₀ * ‖W1p.gradient (u j)‖ +
        N₂ * ‖W1p.value (uA j)‖ + N₀ * ‖pA‖ := fun j ↦ by
      have h0 : ‖fV0 j‖ ≤ N₀ * ‖f j‖ :=
        (norm_extendByZero_mul_le hWV hN₀ (hfW_mem j) (g := fW j) (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hψN₀ x)
            (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (Wkp.norm_restrictL_le hWU 0 (f j)) hN₀)
      have h1 : ‖fV1 j‖ ≤ 2 * N₀ * ‖W1p.gradient (u j)‖ :=
        (norm_extendByZero_mul_le hAV (by positivity) (hfA1_mem j) (g := W1p.gradient (uA j))
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              Real.norm_eq_abs, mul_assoc]
            refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hgψN₀ x) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (lp_norm_restrictL_grad_le hAU (u j)) (by positivity))
      have h2 : ‖fV2 j‖ ≤ N₂ * ‖W1p.value (uA j)‖ :=
        norm_extendByZero_mul_le hAV hN₂_nn (hfA2_mem j) (g := W1p.value (uA j))
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hN₂ x) (norm_nonneg _))
      have h3 : ‖fV3 j‖ ≤ N₀ * ‖pA‖ :=
        norm_extendByZero_mul_le hAV hN₀ (hfA3_mem j) (g := pA)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            have hbj : |⟪∇ ψ x, e j⟫_ℝ| ≤ N₀ := by
              have he : ‖e j‖ = 1 := by simp [e]
              simpa [he] using (abs_real_inner_le_norm (∇ ψ x) (e j)).trans
                (by rw [he, mul_one]; exact hgψN₀ x)
            exact mul_le_mul_of_nonneg_right hbj (norm_nonneg _))
      have htri : ‖fV j‖ ≤ ‖fV0 j‖ + ‖fV1 j‖ + ‖fV2 j‖ + ‖fV3 j‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      linarith
    have h_fV_sum : ∑ j : Fin 3, ‖fV j‖ ≤ N₀ * (∑ j : Fin 3, ‖f j‖) +
        2 * N₀ * (∑ j : Fin 3, ‖W1p.gradient (u j)‖) +
        N₂ * (∑ j : Fin 3, ‖W1p.value (uA j)‖) + 3 * N₀ * ‖pA‖ := by
      calc ∑ j : Fin 3, ‖fV j‖
          ≤ ∑ j : Fin 3, (N₀ * ‖f j‖ + 2 * N₀ * ‖W1p.gradient (u j)‖ +
              N₂ * ‖W1p.value (uA j)‖ + N₀ * ‖pA‖) := Finset.sum_le_sum fun j _ ↦ h_fV_j j
        _ = N₀ * (∑ j : Fin 3, ‖f j‖) + 2 * N₀ * (∑ j : Fin 3, ‖W1p.gradient (u j)‖) +
              N₂ * (∑ j : Fin 3, ‖W1p.value (uA j)‖) + 3 * N₀ * ‖pA‖ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
    have h_hV_norm : ‖hV‖ ≤ 2 * Nmax * (∑ j : Fin 3, ‖W1p.value (uA j)‖) +
        2 * Nmax * (∑ j : Fin 3, ‖W1p.gradient (u j)‖) := by
      have h1 : ∀ j : Fin 3, ‖hVj j‖ ≤ 2 * Nmax * (‖W1p.value (uA j)‖ + ‖W1p.gradient (u j)‖) :=
        fun j ↦ (W1p.norm_localizeL_le ..).trans <| by
          have huA_le : ‖uA j‖ ≤ ‖W1p.value (uA j)‖ + ‖W1p.gradient (u j)‖ :=
            (W1p.norm_le_norm_value_add_norm_gradient (uA j)).trans
              (add_le_add le_rfl (lp_norm_restrictL_grad_le hAU (u j)))
          calc 2 * N₁ j * ‖uA j‖ ≤ 2 * Nmax * ‖uA j‖ :=
                mul_le_mul_of_nonneg_right (by linarith [hN₁_le j]) (norm_nonneg _)
            _ ≤ 2 * Nmax * (‖W1p.value (uA j)‖ + ‖W1p.gradient (u j)‖) :=
                mul_le_mul_of_nonneg_left huA_le (by positivity)
      calc ‖hV‖ ≤ ∑ j : Fin 3, ‖hVj j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin 3, 2 * Nmax * (‖W1p.value (uA j)‖ + ‖W1p.gradient (u j)‖) :=
            Finset.sum_le_sum fun j _ ↦ h1 j
        _ = 2 * Nmax * (∑ j : Fin 3, ‖W1p.value (uA j)‖) +
              2 * Nmax * (∑ j : Fin 3, ‖W1p.gradient (u j)‖) := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h_grad_uV_sum : ∑ j : Fin 3, ‖W1p.gradient (uV j)‖ ≤
        N₀ * (∑ j : Fin 3, ‖W1p.gradient (u j)‖) + N₀ * (∑ j : Fin 3, ‖W1p.value (uA j)‖) := by
      calc ∑ j : Fin 3, ‖W1p.gradient (uV j)‖
          ≤ ∑ j : Fin 3, (N₀ * ‖W1p.gradient (u j)‖ + N₀ * ‖W1p.value (uA j)‖) :=
            Finset.sum_le_sum fun j _ ↦
              transfer_weakStokes_grad_uV_le hAU hAV hWU hWV hAW hψ hN₀ hψN₀ hgψN₀ hgs
                (huV_grad j) (huA_val_eq j)
        _ = N₀ * (∑ j : Fin 3, ‖W1p.gradient (u j)‖) +
              N₀ * (∑ j : Fin 3, ‖W1p.value (uA j)‖) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsf_nn : 0 ≤ ∑ l : Fin 3, ‖f l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsg_nn : 0 ≤ ∑ l : Fin 3, ‖W1p.gradient (u l)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsu_nn : 0 ≤ ∑ l : Fin 3, ‖W1p.value (uA l)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsp_nn : 0 ≤ ‖pA‖ := norm_nonneg _
    have h_hVg : ‖W1p.gradient hV‖ ≤ ‖hV‖ := W1p.norm_gradient_le hV
    have h_hVv : ‖W1p.value hV‖ ≤ ‖hV‖ := W1p.norm_value_le hV
    have hm1 : N₀ * (∑ l : Fin 3, ‖f l‖) ≤ Nmax * (∑ l : Fin 3, ‖f l‖) :=
      mul_le_mul_of_nonneg_right hN₀_le hsf_nn
    have hm2 : N₀ * (∑ l : Fin 3, ‖W1p.gradient (u l)‖) ≤
        Nmax * (∑ l : Fin 3, ‖W1p.gradient (u l)‖) := mul_le_mul_of_nonneg_right hN₀_le hsg_nn
    have hm3 : N₀ * (∑ l : Fin 3, ‖W1p.value (uA l)‖) ≤
        Nmax * (∑ l : Fin 3, ‖W1p.value (uA l)‖) := mul_le_mul_of_nonneg_right hN₀_le hsu_nn
    have hm4 : N₂ * (∑ l : Fin 3, ‖W1p.value (uA l)‖) ≤
        Nmax * (∑ l : Fin 3, ‖W1p.value (uA l)‖) := mul_le_mul_of_nonneg_right hN₂_le hsu_nn
    have hm5 : N₀ * ‖pA‖ ≤ Nmax * ‖pA‖ := mul_le_mul_of_nonneg_right hN₀_le hsp_nn
    have hnn1 : 0 ≤ Nmax * (∑ l : Fin 3, ‖f l‖) := mul_nonneg hNmax_nn hsf_nn
    have hnn2 : 0 ≤ Nmax * (∑ l : Fin 3, ‖W1p.gradient (u l)‖) := mul_nonneg hNmax_nn hsg_nn
    have hnn3 : 0 ≤ Nmax * (∑ l : Fin 3, ‖W1p.value (uA l)‖) := mul_nonneg hNmax_nn hsu_nn
    have hnn4 : 0 ≤ Nmax * ‖pA‖ := mul_nonneg hNmax_nn hsp_nn
    linarith [h_fV_sum, h_hV_norm, h_grad_uV_sum, h_hVg, h_hVv,
      hm1, hm2, hm3, hm4, hm5, hnn1, hnn2, hnn3, hnn4, hsf_nn, hsg_nn, hsu_nn, hsp_nn]

end PaperLib.Analysis.StokesOseenExterior

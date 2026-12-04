module

public import PaperLib.Analysis.FourierRestriction.LevelHypersurface
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Local Parametric Graph Integration on Regular Level Hypersurfaces

Volume and `(N - 1)`-dimensional Euclidean Hausdorff surface-measure change-of-variables formulas,
exact Jacobian-gradient identities, compact-support chart weight estimates, and finite smooth
partition-of-unity decompositions around regular level hypersurfaces `M = F ⁻¹' {0}` in
`EuclideanSpace ℝ (Fin N)`.

## Main declarations

* `MeasureTheory.LocalGraphChart`: bundled local parametric graph chart around a regular zero of
  a smooth function `F : EuclideanSpace ℝ (Fin N) → ℝ`, with parameterization
  `LocalGraphChart.Phi` and open chart domain `LocalGraphChart.dom`.
* `MeasureTheory.norm_dropLastCoord_le_norm_sub_chart`: tangential projection distance bound in
  chart coordinates.
* `MeasureTheory.integral_eq_localGraph_iterated`: volume change of variables into local
  parametric graph coordinates `(y, t) ↦ ch.Phi y t`.
* `MeasureTheory.sqrt_one_add_norm_fderiv_div_norm_gradient`: exact Jacobian identity
  `√(1 + ‖D_y ϕ(y, 0)‖²) / ‖∇F(Φ(y, 0))‖ = ∂_t ϕ(y, 0)`.
* `MeasureTheory.surfaceIntegral_eq_localGraph`: surface integral change of variables on
  `F ⁻¹' {0}` with respect to `μHE[N - 1]`.
* `MeasureTheory.exists_smooth_chart_decomposition`: finite smooth partition of unity splitting a
  smooth compactly supported weight into pieces supported either away from `F ⁻¹' {0}` or inside
  a single `LocalGraphChart F`.
* `MeasureTheory.chart_weight_bounds`: compact-support shrinkage and uniform `C¹`/Lipschitz
  estimates for the chart weight `∂_t ϕ(y, t) · ψ(Φ(y, t))` and `F`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real RealInnerProductSpace

namespace MeasureTheory

variable {N : ℕ}

/-- Linear isometry equivalence `WithLp 2 (ℝ × E') ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)` placing the
scalar component in the last coordinate via `EuclideanSpace.appendCoord`. -/
private noncomputable def appendCoordLpEquiv (hN : 1 ≤ N) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun p := EuclideanSpace.appendCoord (N := N) (WithLp.ofLp p).2 (WithLp.ofLp p).1
  invFun x := WithLp.toLp 2 (x ⟨N - 1, by omega⟩, EuclideanSpace.dropLastCoord x)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext
    · exact EuclideanSpace.appendCoord_apply_last hN _ _
    · exact congrFun (congrArg WithLp.ofLp (EuclideanSpace.dropLastCoord_appendCoord _ _)) _
  right_inv x := EuclideanSpace.appendCoord_dropLastCoord hN x
  map_add' p q := by
    ext i
    by_cases hi : i.val < N - 1 <;> simp [EuclideanSpace.appendCoord_def, hi]
  map_smul' c p := by
    ext i
    by_cases hi : i.val < N - 1 <;> simp [EuclideanSpace.appendCoord_def, hi]
  norm_map' p := by
    change ‖EuclideanSpace.appendCoord (N := N) (WithLp.ofLp p).2 (WithLp.ofLp p).1‖ = ‖p‖
    have hsq : ‖EuclideanSpace.appendCoord (N := N) (WithLp.ofLp p).2 (WithLp.ofLp p).1‖ ^ 2 =
        ‖p‖ ^ 2 := by
      rw [EuclideanSpace.appendCoord_eq_add_smul_single hN, norm_add_sq_real,
        inner_smul_right, real_inner_comm,
        EuclideanSpace.inner_single_last_appendCoord_zero hN, mul_zero, mul_zero, add_zero,
        ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_appendCoord_zero hN,
        real_inner_self_eq_norm_sq, norm_smul, PiLp.norm_single, norm_one, mul_one,
        WithLp.prod_norm_sq_eq_of_L2]
      simp [add_comm]
    nlinarith [norm_nonneg
      (EuclideanSpace.appendCoord (N := N) (WithLp.ofLp p).2 (WithLp.ofLp p).1),
      norm_nonneg p]

private noncomputable def chartIsometryEquiv (hN : 1 ≤ N)
    (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) ≃ᵢ EuclideanSpace ℝ (Fin N) :=
  ((appendCoordLpEquiv hN).trans Q).toIsometryEquiv.trans (IsometryEquiv.addLeft ξ₀)

private lemma chartIsometryEquiv_apply (hN : 1 ≤ N) (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (N - 1))) :
    chartIsometryEquiv hN ξ₀ Q (WithLp.toLp 2 (s, y)) =
      ξ₀ + Q (EuclideanSpace.appendCoord (N := N) y s) := by
  simp [chartIsometryEquiv, appendCoordLpEquiv]

private lemma chartIsometryEquiv_symm_snd (hN : 1 ≤ N) (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ξ : EuclideanSpace ℝ (Fin N)) :
    (WithLp.ofLp ((chartIsometryEquiv hN ξ₀ Q).symm ξ)).2 =
      EuclideanSpace.dropLastCoord (Q.symm (ξ - ξ₀)) := by
  have h1 : (chartIsometryEquiv hN ξ₀ Q).symm ξ =
      (appendCoordLpEquiv hN).symm (Q.symm (ξ - ξ₀)) := by
    simp [chartIsometryEquiv, sub_eq_neg_add]
  rw [h1]
  rfl

/-- The tangential chart projection distance `‖dropLastCoord (Q⁻¹ (ξ - ξ₀)) - y‖` is bounded above
by the Euclidean distance `‖ξ - (ξ₀ + Q (appendCoord y s))‖`. -/
lemma norm_dropLastCoord_le_norm_sub_chart (hN : 1 ≤ N)
    (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ξ : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin (N - 1))) (s : ℝ) :
    ‖EuclideanSpace.dropLastCoord (Q.symm (ξ - ξ₀)) - y‖ ≤
      ‖ξ - (ξ₀ + Q (EuclideanSpace.appendCoord (N := N) y s))‖ := by
  let e := chartIsometryEquiv hN ξ₀ Q
  let p := e.symm ξ
  let q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) := WithLp.toLp 2 (s, y)
  have hdist : ‖ξ - (ξ₀ + Q (EuclideanSpace.appendCoord (N := N) y s))‖ = ‖p - q‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    have hp : e p = ξ := e.apply_symm_apply ξ
    have hq : e q = ξ₀ + Q (EuclideanSpace.appendCoord (N := N) y s) :=
      chartIsometryEquiv_apply hN ξ₀ Q s y
    rw [← hp, ← hq, e.dist_eq]
  rw [hdist]
  have hsnd : (p - q).snd = EuclideanSpace.dropLastCoord (Q.symm (ξ - ξ₀)) - y := by
    change (WithLp.ofLp p).2 - (WithLp.ofLp q).2 = _
    rw [chartIsometryEquiv_symm_snd]
  have hsq : ‖(p - q).snd‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖(p - q).fst‖]
  rw [← hsnd]
  nlinarith [norm_nonneg (p - q).snd, norm_nonneg (p - q)]

private noncomputable def chartProdHomeomorph (hN : 1 ≤ N)
    (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    (ℝ × EuclideanSpace ℝ (Fin (N - 1))) ≃ₜ EuclideanSpace ℝ (Fin N) :=
  (WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin (N - 1)))).symm.trans
    (chartIsometryEquiv hN ξ₀ Q).toHomeomorph

private lemma chartProdHomeomorph_apply (hN : 1 ≤ N) (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (p : ℝ × EuclideanSpace ℝ (Fin (N - 1))) :
    chartProdHomeomorph hN ξ₀ Q p = ξ₀ + Q (EuclideanSpace.appendCoord (N := N) p.2 p.1) := by
  change chartIsometryEquiv hN ξ₀ Q (WithLp.toLp 2 p) = _
  exact chartIsometryEquiv_apply hN ξ₀ Q p.1 p.2

private lemma measurePreserving_chartProd (hN : 1 ≤ N) (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    MeasurePreserving (chartProdHomeomorph hN ξ₀ Q) volume volume := by
  have h1 : MeasurePreserving (WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin (N - 1)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) volume volume :=
    WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin (N - 1)))
  have h2 : MeasurePreserving ((appendCoordLpEquiv hN).trans Q) volume volume :=
    ((appendCoordLpEquiv hN).trans Q).measurePreserving
  have h3 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin N) ↦ ξ₀ + x) volume volume :=
    measurePreserving_add_left volume ξ₀
  have hcomp := (h3.comp h2).comp h1
  have heq : (((fun x ↦ ξ₀ + x) ∘ ⇑((appendCoordLpEquiv hN).trans Q)) ∘ WithLp.toLp 2) =
      ⇑(chartProdHomeomorph hN ξ₀ Q) := by
    ext p; simp [chartProdHomeomorph_apply, appendCoordLpEquiv]
  rwa [heq] at hcomp

private lemma integral_homeomorph_measurePreserving
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ₜ Y) (he : MeasurePreserving e μ ν) (g : Y → ℂ) :
    ∫ y, g y ∂ν = ∫ x, g (e x) ∂μ :=
  (he.integral_comp e.toMeasurableEquiv.measurableEmbedding g).symm

private lemma integrable_homeomorph_measurePreserving
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ₜ Y) (he : MeasurePreserving e μ ν) {g : Y → ℂ}
    (hg : Integrable g ν) : Integrable (fun x ↦ g (e x)) μ :=
  (he.integrable_comp_emb e.toMeasurableEquiv.measurableEmbedding).mpr hg

private lemma setIntegral_isometryEquiv_euclideanHausdorffMeasure
    {X Y : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) (d : ℕ) (s : Set X) (f : Y → ℂ) :
    ∫ y in e '' s, f y ∂μHE[d] = ∫ x in s, f (e x) ∂μHE[d] :=
  (e.measurePreserving_euclideanHausdorffMeasure d).setIntegral_image_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding f s

private lemma integrableOn_isometryEquiv_euclideanHausdorffMeasure_iff
    {X Y : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) (d : ℕ) (s : Set X) (f : Y → ℂ) :
    IntegrableOn f (e '' s) μHE[d] ↔ IntegrableOn (fun x ↦ f (e x)) s μHE[d] := by
  have h := (e.measurePreserving_euclideanHausdorffMeasure d).integrableOn_comp_preimage
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (f := f) (s := e '' s)
  rw [preimage_image_eq s e.injective] at h
  exact h.symm

/-- Bundled local parametric graph chart around a regular zero of `F`. -/
structure LocalGraphChart {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ) where
  /-- Base point on the zero level set. -/
  ξ₀ : EuclideanSpace ℝ (Fin N)
  /-- Linear isometry aligning the last coordinate with the unit normal at `ξ₀`. -/
  Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)
  /-- Horizontal ball radius in `ℝ^{N - 1}`. -/
  r : ℝ
  /-- Level-parameter half-width around `0`. -/
  δ : ℝ
  /-- Uniform lower bound on `∂_τ ϕ`. -/
  c₀ : ℝ
  /-- Uniform upper bound on `∂_τ ϕ`. -/
  C₀ : ℝ
  /-- Ambient ball radius around `ξ₀` covered by the chart. -/
  ε₀ : ℝ
  /-- Smooth level-indexed graph height function `ϕ(y, τ)`. -/
  ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ → ℝ
  hr : 0 < r
  hδ : 0 < δ
  hc₀ : 0 < c₀
  hC₀ : c₀ ≤ C₀
  hε₀ : 0 < ε₀
  hϕ_smooth : ContDiffOn ℝ ∞ ϕ.uncurry (ball 0 r ×ˢ Ioo (-δ) δ)
  hsol : ∀ y ∈ ball 0 r, ∀ τ ∈ Ioo (-δ) δ,
    F (ξ₀ + Q (EuclideanSpace.appendCoord (N := N) y (ϕ y τ))) = τ
  hV : ∀ ξ ∈ ball ξ₀ ε₀, ∀ τ ∈ Ioo (-δ) δ, F ξ = τ →
    let y := EuclideanSpace.dropLastCoord (Q.symm (ξ - ξ₀))
    y ∈ ball 0 r ∧ ξ = ξ₀ + Q (EuclideanSpace.appendCoord (N := N) y (ϕ y τ))
  hderiv : ∀ y ∈ ball 0 r, ∀ τ ∈ Ioo (-δ) δ, c₀ ≤ deriv (ϕ y) τ ∧ deriv (ϕ y) τ ≤ C₀

/-- Local parametric graph map `(y, t) ↦ ξ₀ + Q (appendCoord y (ϕ y t))`. -/
noncomputable def LocalGraphChart.Phi {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) (y : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  ch.ξ₀ + ch.Q (EuclideanSpace.appendCoord (N := N) y (ch.ϕ y t))

lemma LocalGraphChart.Phi_def {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) (y : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    ch.Phi y t = ch.ξ₀ + ch.Q (EuclideanSpace.appendCoord (N := N) y (ch.ϕ y t)) := rfl

lemma LocalGraphChart.F_Phi {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) {y : EuclideanSpace ℝ (Fin (N - 1))} (hy : y ∈ ball 0 ch.r)
    {t : ℝ} (ht : t ∈ Ioo (-ch.δ) ch.δ) : F (ch.Phi y t) = t :=
  ch.hsol y hy t ht

/-- Open domain `ball ξ₀ ε₀ ∩ F ⁻¹' Ioo (-δ) δ` covered by a local parametric graph chart. -/
noncomputable def LocalGraphChart.dom {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) : Set (EuclideanSpace ℝ (Fin N)) :=
  ball ch.ξ₀ ch.ε₀ ∩ F ⁻¹' Ioo (-ch.δ) ch.δ

lemma LocalGraphChart.dom_def {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) :
    ch.dom = ball ch.ξ₀ ch.ε₀ ∩ F ⁻¹' Ioo (-ch.δ) ch.δ := rfl

@[simp]
lemma LocalGraphChart.mem_dom_iff {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) {ξ : EuclideanSpace ℝ (Fin N)} :
    ξ ∈ ch.dom ↔ ξ ∈ ball ch.ξ₀ ch.ε₀ ∧ F ξ ∈ Ioo (-ch.δ) ch.δ := Iff.rfl

lemma LocalGraphChart.contDiffAt_phi {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) {y : EuclideanSpace ℝ (Fin (N - 1))} (hy : y ∈ ball 0 ch.r)
    {t : ℝ} (ht : t ∈ Ioo (-ch.δ) ch.δ) : ContDiffAt ℝ ∞ ch.ϕ.uncurry (y, t) :=
  ch.hϕ_smooth.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy, ht⟩)

lemma LocalGraphChart.differentiableAt_phi_t {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) {y : EuclideanSpace ℝ (Fin (N - 1))} (hy : y ∈ ball 0 ch.r)
    {t : ℝ} (ht : t ∈ Ioo (-ch.δ) ch.δ) : DifferentiableAt ℝ (ch.ϕ y) t :=
  ((ch.contDiffAt_phi hy ht).differentiableAt (by simp)).comp t
    ((differentiableAt_const y).prodMk differentiableAt_id)

lemma LocalGraphChart.differentiableAt_phi_zero {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (ch : LocalGraphChart F) {y : EuclideanSpace ℝ (Fin (N - 1))} (hy : y ∈ ball 0 ch.r) :
    DifferentiableAt ℝ (fun y' ↦ ch.ϕ y' 0) y :=
  show DifferentiableAt ℝ (ch.ϕ.uncurry ∘ fun y' ↦ (y', (0 : ℝ))) y from
    ((ch.contDiffAt_phi hy ⟨neg_lt_zero.mpr ch.hδ, ch.hδ⟩).differentiableAt (by simp)).comp y
      (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))

/-- Volume change of variables into local parametric graph coordinates `(y, t) ↦ ch.Phi y t`. -/
lemma integral_eq_localGraph_iterated (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (ch : LocalGraphChart F)
    {g : EuclideanSpace ℝ (Fin N) → ℂ} (hg_int : Integrable g volume)
    (hg_supp : ∀ x, x ∉ ch.dom → g x = 0) :
    ∫ x, g x =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r,
        ∫ t in Ioo (-ch.δ) ch.δ, ((deriv (ch.ϕ y) t : ℝ) : ℂ) * g (ch.Phi y t) := by
  have hcomp_eq : ∫ x, g x = ∫ p, g (chartProdHomeomorph hN ch.ξ₀ ch.Q p) :=
    integral_homeomorph_measurePreserving (chartProdHomeomorph hN ch.ξ₀ ch.Q)
      (measurePreserving_chartProd hN ch.ξ₀ ch.Q) g
  have hcomp_int : Integrable (fun p ↦ g (chartProdHomeomorph hN ch.ξ₀ ch.Q p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_homeomorph_measurePreserving (chartProdHomeomorph hN ch.ξ₀ ch.Q)
      (measurePreserving_chartProd hN ch.ξ₀ ch.Q) hg_int
  rw [hcomp_eq, Measure.volume_eq_prod, integral_prod_symm _ hcomp_int]
  have hy_zero : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r,
      ∫ s : ℝ, g (chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y)) = 0 := by
    intro y hy
    refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ hg_supp _ ?_)
    intro hmem
    obtain ⟨hx1, hx2⟩ : chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y) ∈ ball ch.ξ₀ ch.ε₀ ∧
        F (chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y)) ∈ Ioo (-ch.δ) ch.δ := hmem
    have hdrop : EuclideanSpace.dropLastCoord
        (ch.Q.symm (chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y) - ch.ξ₀)) = y := by
      rw [chartProdHomeomorph_apply]; simp
    have hy' := (ch.hV _ hx1 _ hx2 rfl).1
    rw [hdrop] at hy'; exact hy hy'
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hy_zero]
  refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  have hstrict : StrictMonoOn (ch.ϕ y) (Ioo (-ch.δ) ch.δ) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-ch.δ) ch.δ)
      (fun t ht ↦ (ch.differentiableAt_phi_t hy ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ ch.hc₀.trans_le (ch.hderiv y hy t (by rwa [interior_Ioo] at ht)).1)
  have hs_zero : ∀ s ∉ (ch.ϕ y) '' Ioo (-ch.δ) ch.δ,
      g (chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y)) = 0 := by
    intro s hs
    refine hg_supp _ fun hmem ↦ ?_
    obtain ⟨hx1, hx2⟩ : chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y) ∈ ball ch.ξ₀ ch.ε₀ ∧
        F (chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y)) ∈ Ioo (-ch.δ) ch.δ := hmem
    have hdrop : EuclideanSpace.dropLastCoord
        (ch.Q.symm (chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y) - ch.ξ₀)) = y := by
      rw [chartProdHomeomorph_apply]; simp
    have heq := (ch.hV _ hx1 _ hx2 rfl).2
    rw [hdrop, chartProdHomeomorph_apply] at heq
    have hQeq : EuclideanSpace.appendCoord (N := N) y s =
        EuclideanSpace.appendCoord (N := N) y
          (ch.ϕ y (F (chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y)))) :=
      ch.Q.injective (add_left_cancel heq)
    have hs_eq : s = ch.ϕ y (F (chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y))) := by
      simpa [EuclideanSpace.appendCoord_apply_last hN] using
        congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨N - 1, by omega⟩) hQeq
    exact hs ⟨F (chartProdHomeomorph hN ch.ξ₀ ch.Q (s, y)), hx2, hs_eq.symm⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs_zero,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ (ch.differentiableAt_phi_t hy ht).hasDerivAt.hasDerivWithinAt) hstrict.injOn]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [abs_of_pos (ch.hc₀.trans_le (ch.hderiv y hy t ht).1), chartProdHomeomorph_apply,
    Complex.real_smul, LocalGraphChart.Phi]

/-- Exact Jacobian identity on a local parametric graph:
`√(1 + ‖D_y ϕ(y, 0)‖²) / ‖∇F(Φ(y, 0))‖ = ∂_t ϕ(y, 0)`. -/
lemma sqrt_one_add_norm_fderiv_div_norm_gradient (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F) (ch : LocalGraphChart F)
    {y : EuclideanSpace ℝ (Fin (N - 1))} (hy : y ∈ ball 0 ch.r) :
    Real.sqrt (1 + ‖fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y‖ ^ 2) *
      ‖gradient F (ch.Phi y 0)‖⁻¹ = deriv (ch.ϕ y) 0 := by
  let x := ch.Phi y 0
  let L := (appendCoordLpEquiv hN).trans ch.Q
  have h0δ : (0 : ℝ) ∈ Ioo (-ch.δ) ch.δ := ⟨neg_lt_zero.mpr ch.hδ, ch.hδ⟩
  have hϕt_diff : DifferentiableAt ℝ (ch.ϕ y) 0 := ch.differentiableAt_phi_t hy h0δ
  have hϕy_diff : DifferentiableAt ℝ (fun y' ↦ ch.ϕ y' 0) y := ch.differentiableAt_phi_zero hy
  have hF_diff : DifferentiableAt ℝ F x := (hF.differentiable (by simp)) x
  let a : ℝ := (WithLp.ofLp (L.symm (gradient F x))).1
  let w : EuclideanSpace ℝ (Fin (N - 1)) := (WithLp.ofLp (L.symm (gradient F x))).2
  have ha_mul : a * deriv (ch.ϕ y) 0 = 1 := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ ch.Phi y t)
        (deriv (ch.ϕ y) 0 • L (WithLp.toLp 2 (1, 0))) 0 := by
      have hlin : (fun t : ℝ ↦ ch.Phi y t) =
          fun t ↦ (ch.ξ₀ + ch.Q (EuclideanSpace.appendCoord (N := N) y 0)) +
            (ch.ϕ y t) • L (WithLp.toLp 2 (1, 0)) := by
        ext t
        have hL1 : L (WithLp.toLp 2 (1, 0)) =
            ch.Q (EuclideanSpace.single ⟨N - 1, by omega⟩ 1) := by
          simp [L, appendCoordLpEquiv, EuclideanSpace.appendCoord_zero_one hN]
        rw [LocalGraphChart.Phi, hL1, ← map_smul, add_assoc, ← map_add,
          ← EuclideanSpace.appendCoord_eq_add_smul_single hN]
      rw [hlin]
      exact (hϕt_diff.hasDerivAt.smul_const _).const_add _
    have hcomp := hF_diff.hasFDerivAt.comp_hasDerivAt 0 hcurve
    have hev : id =ᶠ[𝓝 0] (fun t : ℝ ↦ F (ch.Phi y t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0δ] with t ht
      exact (ch.hsol y hy t ht).symm
    have hd1 : deriv (ch.ϕ y) 0 * fderiv ℝ F x (L (WithLp.toLp 2 (1, 0))) = 1 := by
      simpa [map_smul, smul_eq_mul] using ((hcomp.congr_of_eventuallyEq hev).deriv).symm
    have ha_inner : fderiv ℝ F x (L (WithLp.toLp 2 (1, 0))) = a := by
      have hL := L.inner_map_map (L.symm (gradient F x)) (WithLp.toLp 2 (1, 0))
      simpa [a, inner_gradient_left, WithLp.prod_inner_apply] using hL
    rw [ha_inner, mul_comm] at hd1; exact hd1
  have hdt_pos : 0 < deriv (ch.ϕ y) 0 := ch.hc₀.trans_le (ch.hderiv y hy 0 h0δ).1
  have ha_eq : a = (deriv (ch.ϕ y) 0)⁻¹ := eq_inv_of_mul_eq_one_left ha_mul
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have hw_inner : ∀ u : EuclideanSpace ℝ (Fin (N - 1)),
      ⟪w, u⟫ = -(a * fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y u) := by
    intro u
    have hmap : HasFDerivAt (fun y' ↦ ch.Phi y' 0)
        (L.toContinuousLinearMap.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
              (EuclideanSpace ℝ (Fin (N - 1)))).symm.toContinuousLinearMap.comp
            ((fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y).prod (ContinuousLinearMap.id ℝ _)))) y := by
      have hfn : (fun y' ↦ ch.Phi y' 0) =
          fun y' ↦ ch.ξ₀ + L (WithLp.toLp 2 (ch.ϕ y' 0, y')) := by
        ext y'; simp [LocalGraphChart.Phi, L, appendCoordLpEquiv]
      rw [hfn]
      exact (L.hasFDerivAt.comp y
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.hasFDerivAt.comp y
          (hϕy_diff.hasFDerivAt.prodMk (hasFDerivAt_id y)))).const_add ch.ξ₀
    have hcomp := hF_diff.hasFDerivAt.comp y hmap
    have hev : (fun _ : EuclideanSpace ℝ (Fin (N - 1)) ↦ (0 : ℝ)) =ᶠ[𝓝 y]
        F ∘ (fun y' ↦ ch.Phi y' 0) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
      exact (ch.hsol y' hy' 0 h0δ).symm
    have hzero : fderiv ℝ F x (L (WithLp.toLp 2 (fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y u, u))) = 0 := by
      have h0 := (hcomp.congr_of_eventuallyEq hev).fderiv
      simpa using (congrArg (fun f : EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] ℝ ↦ f u) h0).symm
    have hL : fderiv ℝ F x (L (WithLp.toLp 2 (fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y u, u))) =
        fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y u * a + ⟪w, u⟫ := by
      have h1 := L.inner_map_map (L.symm (gradient F x))
        (WithLp.toLp 2 (fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y u, u))
      simpa [a, w, inner_gradient_left, WithLp.prod_inner_apply] using h1
    linarith
  have hw_eq : w = (-a) • gradient (fun y' ↦ ch.ϕ y' 0) y := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_gradient_left, hw_inner u]; ring
  have hnorm_w : ‖w‖ = a * ‖fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y‖ := by
    rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ha_pos,
      gradient, LinearIsometryEquiv.norm_map]
  have hnorm_grad_sq : ‖gradient F x‖ ^ 2 =
      a ^ 2 * (1 + ‖fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y‖ ^ 2) := by
    have h1 : ‖gradient F x‖ = ‖L.symm (gradient F x)‖ := (L.symm.norm_map _).symm
    rw [h1, WithLp.prod_norm_sq_eq_of_L2]
    change ‖a‖ ^ 2 + ‖w‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, hnorm_w]; ring
  have hsqrt_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hnorm_grad : ‖gradient F x‖ =
      a * Real.sqrt (1 + ‖fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y‖ ^ 2) := by
    have h2 : ‖gradient F x‖ ^ 2 =
        (a * Real.sqrt (1 + ‖fderiv ℝ (fun y' ↦ ch.ϕ y' 0) y‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_grad_sq]
    nlinarith [norm_nonneg (gradient F x), mul_nonneg ha_pos.le hsqrt_pos.le]
  rw [hnorm_grad, mul_inv, ← mul_assoc, mul_comm (Real.sqrt _), mul_assoc,
    mul_inv_cancel₀ hsqrt_pos.ne', mul_one, ha_eq, inv_inv]

/-- Surface integral change of variables on `F ⁻¹' {0}` in a single local parametric graph chart. -/
lemma surfaceIntegral_eq_localGraph (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F) (ch : LocalGraphChart F)
    {ψ h : EuclideanSpace ℝ (Fin N) → ℂ} (hψ_supp : ∀ x, x ∉ ch.dom → ψ x = 0) :
    ∫ s in F ⁻¹' {0}, ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * h s ∂μHE[N - 1] =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r,
        ((deriv (ch.ϕ y) 0 : ℝ) : ℂ) * ψ (ch.Phi y 0) * h (ch.Phi y 0) := by
  let φ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ := fun y ↦ ch.ϕ y 0
  let S : Set (EuclideanSpace ℝ (Fin N)) :=
    (chartIsometryEquiv hN ch.ξ₀ ch.Q) ''
      (TauCeti.normalGraphEmbedding φ '' ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r)
  have h0δ : (0 : ℝ) ∈ Ioo (-ch.δ) ch.δ := ⟨neg_lt_zero.mpr ch.hδ, ch.hδ⟩
  have hng_eq : ∀ y : EuclideanSpace ℝ (Fin (N - 1)),
      TauCeti.normalGraphEmbedding φ y = WithLp.toLp 2 (ch.ϕ y 0, y) := fun y ↦
    (WithLp.ext_iff 2).2 <| Prod.ext (TauCeti.normalGraphEmbedding_fst φ y)
      (TauCeti.normalGraphEmbedding_snd φ y)
  have hng_apply : ∀ y : EuclideanSpace ℝ (Fin (N - 1)),
      chartIsometryEquiv hN ch.ξ₀ ch.Q (TauCeti.normalGraphEmbedding φ y) = ch.Phi y 0 := fun y ↦ by
    rw [hng_eq y, LocalGraphChart.Phi]; exact chartIsometryEquiv_apply hN ch.ξ₀ ch.Q (ch.ϕ y 0) y
  have hS_sub : S ⊆ F ⁻¹' {0} := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [mem_preimage, mem_singleton_iff, hng_apply]; exact ch.hsol y hy 0 h0δ
  have hcompl_zero : ∀ s ∈ F ⁻¹' {0} \ S, ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * h s = 0 := by
    rintro s ⟨hs0, hsS⟩
    have hnotV : s ∉ ch.dom := by
      intro hmem
      obtain ⟨hs1, _⟩ : s ∈ ball ch.ξ₀ ch.ε₀ ∧ F s ∈ Ioo (-ch.δ) ch.δ := hmem
      obtain ⟨hy, hseq⟩ := ch.hV s hs1 0 h0δ hs0
      exact hsS ⟨TauCeti.normalGraphEmbedding φ
          (EuclideanSpace.dropLastCoord (ch.Q.symm (s - ch.ξ₀))),
        ⟨_, hy, rfl⟩, (hng_apply _).trans hseq.symm⟩
    rw [hψ_supp s hnotV, mul_zero, zero_mul]
  have hφ_diff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r, DifferentiableAt ℝ φ y :=
    fun y hy ↦ ch.differentiableAt_phi_zero hy
  have hS_meas : MeasurableSet S := by
    have hφ_cont : ContinuousOn φ (ball 0 ch.r) := fun y hy ↦
      (hφ_diff y hy).continuousAt.continuousWithinAt
    let g_emb : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N) :=
      fun y ↦ chartIsometryEquiv hN ch.ξ₀ ch.Q (TauCeti.normalGraphEmbedding φ y)
    have hng_cont : ContinuousOn g_emb (ball 0 ch.r) := by
      have hfn : g_emb = fun y ↦ ch.ξ₀ + ch.Q (EuclideanSpace.appendCoordEquiv hN (y, φ y)) :=
        funext hng_apply
      rw [hfn]
      exact continuousOn_const.add (ch.Q.continuous.comp_continuousOn
        ((EuclideanSpace.appendCoordEquiv hN).continuous.comp_continuousOn
          (continuousOn_id.prodMk hφ_cont)))
    have hball_eq : ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r =
        ⋃ n : ℕ, closedBall 0 ((1 - 1 / ((n : ℝ) + 2)) * ch.r) := by
      ext y
      simp only [mem_ball, dist_zero_right, mem_iUnion, mem_closedBall]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_gt (ch.r / (ch.r - ‖y‖))
        refine ⟨n, ?_⟩
        have hpos : 0 < ch.r - ‖y‖ := sub_pos.mpr hy
        have h1 : ch.r / ((n : ℝ) + 2) < ch.r - ‖y‖ := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : ch.r < (n : ℝ) * (ch.r - ‖y‖) := (div_lt_iff₀ hpos).mp hn
          nlinarith
        have h3 : (1 - 1 / ((n : ℝ) + 2)) * ch.r = ch.r - ch.r / ((n : ℝ) + 2) := by ring
        linarith
      · rintro ⟨n, hn⟩
        have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have h2 : (1 - 1 / ((n : ℝ) + 2)) * ch.r < ch.r := by nlinarith [ch.hr]
        exact lt_of_le_of_lt hn h2
    have hS_eq : S = ⋃ n : ℕ, g_emb '' closedBall 0 ((1 - 1 / ((n : ℝ) + 2)) * ch.r) := by
      rw [show S = g_emb '' ball 0 ch.r from image_image .., hball_eq, image_iUnion]
    rw [hS_eq]
    refine MeasurableSet.iUnion fun n ↦ ?_
    have hsub_b : closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) ((1 - 1 / ((n : ℝ) + 2)) * ch.r) ⊆
        ball 0 ch.r := closedBall_subset_ball (by
      have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith [ch.hr])
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      (hng_cont.mono hsub_b)).isClosed.measurableSet
  have hset_eq : ∫ s in F ⁻¹' {0}, ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * h s ∂μHE[N - 1] =
      ∫ s in S, ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * h s ∂μHE[N - 1] := by
    rw [← MeasureTheory.integral_indicator (measurableSet_preimage hF.continuous.measurable
        (measurableSet_singleton 0)), ← MeasureTheory.integral_indicator hS_meas]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hsS : s ∈ S
    · rw [indicator_of_mem (hS_sub hsS), indicator_of_mem hsS]
    · rw [indicator_of_notMem hsS]
      by_cases hs0 : s ∈ F ⁻¹' {0}
      · rw [indicator_of_mem hs0, hcompl_zero s ⟨hs0, hsS⟩]
      · rw [indicator_of_notMem hs0]
  rw [hset_eq, setIntegral_isometryEquiv_euclideanHausdorffMeasure]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N - 1))) = N - 1 := by
    simp [finrank_euclideanSpace]
  have hsurf :=
    TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
    (φ := φ) (s := ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r) measurableSet_ball hφ_diff
    (fun z ↦ ((‖gradient F (chartIsometryEquiv hN ch.ξ₀ ch.Q z)‖⁻¹ : ℝ) : ℂ) *
      ψ (chartIsometryEquiv hN ch.ξ₀ ch.Q z) * h (chartIsometryEquiv hN ch.ξ₀ ch.Q z))
  rw [hfin] at hsurf
  rw [hsurf]
  refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  rw [hng_apply, Complex.real_smul, ← mul_assoc, ← mul_assoc]
  congr 2
  rw [← Complex.ofReal_mul, sqrt_one_add_norm_fderiv_div_norm_gradient hN hF ch hy]

/-- Surface-measure integrability on `F ⁻¹' {0}` in a single local parametric graph chart. -/
lemma integrableOn_surfaceIntegral_of_localGraph (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F) (ch : LocalGraphChart F)
    {ψ h : EuclideanSpace ℝ (Fin N) → ℂ} (hψ_supp : ∀ x, x ∉ ch.dom → ψ x = 0)
    (hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦
        ((deriv (ch.ϕ y) 0 : ℝ) : ℂ) * ψ (ch.Phi y 0) * h (ch.Phi y 0))
      (ball 0 ch.r) volume) :
    IntegrableOn (fun s ↦ ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * h s)
      (F ⁻¹' {0}) μHE[N - 1] := by
  let φ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ := fun y ↦ ch.ϕ y 0
  let S : Set (EuclideanSpace ℝ (Fin N)) :=
    (chartIsometryEquiv hN ch.ξ₀ ch.Q) ''
      (TauCeti.normalGraphEmbedding φ '' ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r)
  have h0δ : (0 : ℝ) ∈ Ioo (-ch.δ) ch.δ := ⟨neg_lt_zero.mpr ch.hδ, ch.hδ⟩
  have hng_eq : ∀ y : EuclideanSpace ℝ (Fin (N - 1)),
      TauCeti.normalGraphEmbedding φ y = WithLp.toLp 2 (ch.ϕ y 0, y) := fun y ↦
    (WithLp.ext_iff 2).2 <| Prod.ext (TauCeti.normalGraphEmbedding_fst φ y)
      (TauCeti.normalGraphEmbedding_snd φ y)
  have hng_apply : ∀ y : EuclideanSpace ℝ (Fin (N - 1)),
      chartIsometryEquiv hN ch.ξ₀ ch.Q (TauCeti.normalGraphEmbedding φ y) = ch.Phi y 0 := fun y ↦ by
    rw [hng_eq y, LocalGraphChart.Phi]; exact chartIsometryEquiv_apply hN ch.ξ₀ ch.Q (ch.ϕ y 0) y
  have hS_sub : S ⊆ F ⁻¹' {0} := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [mem_preimage, mem_singleton_iff, hng_apply]; exact ch.hsol y hy 0 h0δ
  have hcompl_zero : ∀ s ∈ F ⁻¹' {0} \ S, ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * h s = 0 := by
    rintro s ⟨hs0, hsS⟩
    have hnotV : s ∉ ch.dom := by
      intro hmem
      obtain ⟨hs1, _⟩ : s ∈ ball ch.ξ₀ ch.ε₀ ∧ F s ∈ Ioo (-ch.δ) ch.δ := hmem
      obtain ⟨hy, hseq⟩ := ch.hV s hs1 0 h0δ hs0
      exact hsS ⟨TauCeti.normalGraphEmbedding φ
          (EuclideanSpace.dropLastCoord (ch.Q.symm (s - ch.ξ₀))),
        ⟨_, hy, rfl⟩, (hng_apply _).trans hseq.symm⟩
    rw [hψ_supp s hnotV, mul_zero, zero_mul]
  have hφ_diff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r, DifferentiableAt ℝ φ y :=
    fun y hy ↦ ch.differentiableAt_phi_zero hy
  have hS_int : IntegrableOn (fun s ↦ ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * h s) S μHE[N - 1] := by
    rw [integrableOn_isometryEquiv_euclideanHausdorffMeasure_iff]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N - 1))) = N - 1 := by
      simp [finrank_euclideanSpace]
    have hiff := by
      open TauCeti in
      exact
        integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
          (φ := φ) (s := ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r) measurableSet_ball hφ_diff
        (fun z ↦ ((‖gradient F (chartIsometryEquiv hN ch.ξ₀ ch.Q z)‖⁻¹ : ℝ) : ℂ) *
          ψ (chartIsometryEquiv hN ch.ξ₀ ch.Q z) * h (chartIsometryEquiv hN ch.ξ₀ ch.Q z))
    rw [hfin] at hiff
    rw [hiff]
    refine hint.congr_fun (fun y hy ↦ ?_) measurableSet_ball
    rw [hng_apply, Complex.real_smul, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      sqrt_one_add_norm_fderiv_div_norm_gradient hN hF ch hy]
  have hdiff_int : IntegrableOn (fun s ↦ ((‖gradient F s‖⁻¹ : ℝ) : ℂ) * ψ s * h s)
      (F ⁻¹' {0} \ S) μHE[N - 1] :=
    (integrableOn_zero (μ := μHE[N - 1]) (s := F ⁻¹' {0} \ S)).congr_fun
      (fun s hs ↦ (hcompl_zero s hs).symm)
      ((measurableSet_preimage hF.continuous.measurable (measurableSet_singleton 0)).diff
        (by
          have hφ_cont : ContinuousOn φ (ball 0 ch.r) := fun y hy ↦
            (hφ_diff y hy).continuousAt.continuousWithinAt
          let g_emb : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N) :=
            fun y ↦ chartIsometryEquiv hN ch.ξ₀ ch.Q (TauCeti.normalGraphEmbedding φ y)
          have hng_cont : ContinuousOn g_emb (ball 0 ch.r) := by
            have hfn : g_emb =
                fun y ↦ ch.ξ₀ + ch.Q (EuclideanSpace.appendCoordEquiv hN (y, φ y)) :=
              funext hng_apply
            rw [hfn]
            exact continuousOn_const.add (ch.Q.continuous.comp_continuousOn
              ((EuclideanSpace.appendCoordEquiv hN).continuous.comp_continuousOn
                (continuousOn_id.prodMk hφ_cont)))
          have hball_eq : ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r =
              ⋃ n : ℕ, closedBall 0 ((1 - 1 / ((n : ℝ) + 2)) * ch.r) := by
            ext y
            simp only [mem_ball, dist_zero_right, mem_iUnion, mem_closedBall]
            constructor
            · intro hy
              obtain ⟨n, hn⟩ := exists_nat_gt (ch.r / (ch.r - ‖y‖))
              refine ⟨n, ?_⟩
              have hpos : 0 < ch.r - ‖y‖ := sub_pos.mpr hy
              have h1 : ch.r / ((n : ℝ) + 2) < ch.r - ‖y‖ := by
                rw [div_lt_iff₀ (by positivity)]
                have h2 : ch.r < (n : ℝ) * (ch.r - ‖y‖) := (div_lt_iff₀ hpos).mp hn
                nlinarith
              have h3 : (1 - 1 / ((n : ℝ) + 2)) * ch.r = ch.r - ch.r / ((n : ℝ) + 2) := by ring
              linarith
            · rintro ⟨n, hn⟩
              have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
              have h2 : (1 - 1 / ((n : ℝ) + 2)) * ch.r < ch.r := by nlinarith [ch.hr]
              exact lt_of_le_of_lt hn h2
          rw [show S = ⋃ n : ℕ, g_emb '' closedBall 0 ((1 - 1 / ((n : ℝ) + 2)) * ch.r) by
            rw [show S = g_emb '' ball 0 ch.r from image_image .., hball_eq, image_iUnion]]
          refine MeasurableSet.iUnion fun n ↦ ?_
          have hsub_b : closedBall (0 : EuclideanSpace ℝ (Fin (N - 1)))
              ((1 - 1 / ((n : ℝ) + 2)) * ch.r) ⊆ ball 0 ch.r := closedBall_subset_ball (by
            have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
            nlinarith [ch.hr])
          exact ((isCompact_closedBall _ _).image_of_continuousOn
            (hng_cont.mono hsub_b)).isClosed.measurableSet))
  simpa [union_sdiff_cancel hS_sub] using hS_int.union hdiff_int

/-- Finite smooth partition of unity on the compact support of `ψHat`, splitting `ψHat` into
finitely many smooth compactly supported pieces `ψ_i`, each supported either in `{F ≠ 0}` or
inside a single local parametric graph chart around a regular zero of `F`. -/
lemma exists_smooth_chart_decomposition {N : ℕ} (hN : 2 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {ψHat : EuclideanSpace ℝ (Fin N) → ℂ} (hψ_smooth : ContDiff ℝ ∞ ψHat)
    (hψ_cpt : HasCompactSupport ψHat)
    (hreg : ∀ ξ ∈ tsupport ψHat, F ξ = 0 → gradient F ξ ≠ 0) :
    ∃ (m : ℕ) (ψ : Fin m → EuclideanSpace ℝ (Fin N) → ℂ),
      (∀ ξ, ψHat ξ = ∑ i : Fin m, ψ i ξ) ∧
      ∀ i : Fin m, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
        ((∀ ξ ∈ tsupport (ψ i), F ξ ≠ 0) ∨
          ∃ ch : LocalGraphChart F, tsupport (ψ i) ⊆ ch.dom) := by
  let K : Set (EuclideanSpace ℝ (Fin N)) := tsupport ψHat
  have hgood : ∀ x ∈ K, ∃ (b : ContDiffBump x),
      (∀ ξ ∈ closedBall x b.rOut, F ξ ≠ 0) ∨
        ∃ ch : LocalGraphChart F, closedBall x b.rOut ⊆ ch.dom := by
    intro x hx
    by_cases hFx : F x = 0
    · obtain ⟨Q, r, δ, c₀, C₀, ϕ, hr, hδ, hc₀, hC₀, _, hϕ_sm, _, _, hsol,
        ⟨ε₀, hε₀, hV⟩, hderiv, _, _⟩ :=
        EuclideanSpace.exists_local_parametric_graph hN hF hFx (hreg x hx hFx)
      let ch : LocalGraphChart F :=
        ⟨x, Q, r, δ, c₀, C₀, ε₀, ϕ, hr, hδ, hc₀, hC₀, hε₀, hϕ_sm, hsol, hV, hderiv⟩
      have hopen : IsOpen ch.dom := isOpen_ball.inter (isOpen_Ioo.preimage hF.continuous)
      have hx_mem : x ∈ ch.dom :=
        ⟨mem_ball_self hε₀, by rw [mem_preimage, hFx]; exact ⟨neg_lt_zero.mpr hδ, hδ⟩⟩
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen x hx_mem
      exact ⟨⟨ρ / 4, ρ / 2, by positivity, by linarith⟩, Or.inr
        ⟨ch, (closedBall_subset_ball (by linarith)).trans hρ_sub⟩⟩
    · obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
        Metric.isOpen_iff.mp (isOpen_ne.preimage hF.continuous) x hFx
      exact ⟨⟨ρ / 4, ρ / 2, by positivity, by linarith⟩, Or.inl fun ξ hξ ↦
        hρ_sub (closedBall_subset_ball (by linarith) hξ)⟩
  choose bump hbump using fun x : K ↦ hgood x.1 x.2
  have hcov : K ⊆ ⋃ x : K, ball x.1 (bump x).rIn := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (bump ⟨x, hx⟩).rIn_pos⟩
  obtain ⟨s, hs⟩ := hψ_cpt.elim_finite_subcover (fun x : K ↦ ball x.1 (bump x).rIn)
    (fun _ ↦ isOpen_ball) hcov
  let eFin := s.equivFin
  let m := s.card
  let pts : Fin m → K := fun i ↦ (eFin.symm i).1
  let B : Fin m → EuclideanSpace ℝ (Fin N) → ℝ := fun i ξ ↦ (bump (pts i) : _ → ℝ) ξ
  let S : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ ∑ i : Fin m, B i ξ
  have hS_smooth : ContDiff ℝ ∞ S := ContDiff.sum fun i _ ↦ (bump (pts i)).contDiff
  have hS_pos : ∀ ξ ∈ K, 0 < S ξ := by
    intro ξ hξ
    obtain ⟨x, hxs, hxball⟩ := mem_iUnion₂.mp (hs hξ)
    let i₀ : Fin m := eFin ⟨x, hxs⟩
    have h1 : B i₀ ξ = 1 := by
      change (bump (pts i₀) : _ → ℝ) ξ = 1
      rw [show pts i₀ = x by simp [pts, i₀]]
      exact (bump x).one_of_mem_closedBall (ball_subset_closedBall hxball)
    have hle : B i₀ ξ ≤ S ξ :=
      Finset.single_le_sum (fun j _ ↦ (bump (pts j)).nonneg) (Finset.mem_univ i₀)
    linarith
  let W : Set (EuclideanSpace ℝ (Fin N)) := {ξ | 0 < S ξ}
  have hW_open : IsOpen W := isOpen_lt continuous_const hS_smooth.continuous
  let ψ : Fin m → EuclideanSpace ℝ (Fin N) → ℂ := fun i ξ ↦
    if ξ ∈ W then ((B i ξ / S ξ : ℝ) : ℂ) * ψHat ξ else 0
  refine ⟨m, ψ, fun ξ ↦ ?_, fun i ↦ ?_⟩
  · by_cases hξ : ξ ∈ K
    · simp only [ψ, show ξ ∈ W from hS_pos ξ hξ, ↓reduceIte, ← Finset.sum_mul,
        ← Complex.ofReal_sum, ← Finset.sum_div]
      rw [div_self (hS_pos ξ hξ).ne', Complex.ofReal_one, one_mul]
    · simp [ψ, image_eq_zero_of_notMem_tsupport hξ]
  · have hψi_sm : ContDiff ℝ ∞ (ψ i) := by
      rw [contDiff_iff_contDiffAt]
      intro ξ
      by_cases hξW : ξ ∈ W
      · have hev : ψ i =ᶠ[𝓝 ξ] fun z ↦ ((B i z / S z : ℝ) : ℂ) * ψHat z := by
          filter_upwards [hW_open.mem_nhds hξW] with z hz; simp [ψ, hz]
        exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
          ((bump (pts i)).contDiff.contDiffAt.div hS_smooth.contDiffAt (ne_of_gt hξW))).mul
          hψ_smooth.contDiffAt).congr_of_eventuallyEq hev
      · have hev : ψ i =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℂ) := by
          filter_upwards [(isClosed_tsupport ψHat).isOpen_compl.mem_nhds
            (fun hK ↦ hξW (hS_pos ξ hK))] with z hz
          simp [ψ, image_eq_zero_of_notMem_tsupport hz]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have htsupp_sub : tsupport (ψ i) ⊆ closedBall (pts i).1 (bump (pts i)).rOut := by
      refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_closedBall
      have hne : B i ξ ≠ 0 := fun h0 ↦ hξ (by simp [ψ, h0])
      have hmem : ξ ∈ tsupport (B i) := subset_tsupport (B i) hne
      rwa [(bump (pts i)).tsupport_eq] at hmem
    have hψi_cpt : HasCompactSupport (ψ i) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) htsupp_sub
    refine ⟨hψi_sm, hψi_cpt, ?_⟩
    rcases hbump (pts i) with hne | ⟨ch, hsub⟩
    · exact Or.inl fun ξ hξ ↦ hne ξ (htsupp_sub hξ)
    · exact Or.inr ⟨ch, htsupp_sub.trans hsub⟩

/-- Compact-support shrinkage and uniform `C¹`/Lipschitz bounds for the chart weight
`b(y, t) = ∂_t ϕ(y, t) · ψ(Φ(y, t))` and ambient defining function `F`. -/
lemma chart_weight_bounds (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ ∞ F) (ch : LocalGraphChart F)
    {ψ : EuclideanSpace ℝ (Fin N) → ℂ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_cpt : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ ch.dom) :
    ∃ (r₁ δ₁ B₀ L_b R₀ L_F : ℝ),
      0 < r₁ ∧ r₁ < ch.r ∧ 0 < δ₁ ∧ δ₁ < ch.δ ∧ 0 ≤ B₀ ∧ 0 ≤ L_b ∧ 0 < R₀ ∧ 1 ≤ L_F ∧
      (∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ,
        ψ (ch.Phi y t) ≠ 0 → y ∈ ball 0 r₁ ∧ t ∈ Ioo (-δ₁) δ₁) ∧
      (∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ,
        ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t)‖ ≤ B₀) ∧
      (∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ, ∀ s ∈ Ioo (-ch.δ) ch.δ,
        ‖((deriv (ch.ϕ y) t : ℝ) : ℂ) * ψ (ch.Phi y t) -
          ((deriv (ch.ϕ y) s : ℝ) : ℂ) * ψ (ch.Phi y s)‖ ≤ L_b * |t - s|) ∧
      (∀ y ∈ closedBall 0 r₁, ∀ t ∈ Icc (-δ₁) δ₁, ‖ch.Phi y t‖ < R₀) ∧
      (∀ ξ ∈ closedBall 0 (R₀ + 1), ∀ s ∈ closedBall 0 (R₀ + 1),
        |F ξ - F s| ≤ L_F * ‖ξ - s‖) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
        ((deriv (ch.ϕ p.1) p.2 : ℝ) : ℂ) * ψ (ch.Phi p.1 p.2)) (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦ ch.Phi p.1 p.2)
        (closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁) := by
  let Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N - 1)) × ℝ :=
    fun ξ ↦ (EuclideanSpace.dropLastCoord (ch.Q.symm (ξ - ch.ξ₀)), F ξ)
  have hΨ_cont : Continuous Ψ :=
    ((EuclideanSpace.appendCoordEquiv hN).symm.continuous.fst.comp
      (ch.Q.symm.continuous.comp (continuous_id.sub continuous_const))).prodMk hF.continuous
  let Kc : Set (EuclideanSpace ℝ (Fin (N - 1)) × ℝ) := Ψ '' tsupport ψ
  have hKc_cpt : IsCompact Kc := hψ_cpt.image hΨ_cont
  have hKc_sub : Kc ⊆ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) ch.r ×ˢ Ioo (-ch.δ) ch.δ := by
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨hξ1, hξ2⟩ : ξ ∈ ball ch.ξ₀ ch.ε₀ ∧ F ξ ∈ Ioo (-ch.δ) ch.δ := hsub hξ
    exact ⟨(ch.hV ξ hξ1 (F ξ) hξ2 rfl).1, hξ2⟩
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_cov⟩ :
      ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < ch.r ∧ ∀ p ∈ Kc, ‖p.1‖ < r₁ := by
    by_cases hne : Kc.Nonempty
    · obtain ⟨p₀, hp₀, hmax⟩ := hKc_cpt.exists_isMaxOn hne continuous_fst.norm.continuousOn
      have hlt : ‖p₀.1‖ < ch.r := by simpa [mem_ball, dist_eq_norm] using (hKc_sub hp₀).1
      exact ⟨(‖p₀.1‖ + ch.r) / 2, by linarith [norm_nonneg p₀.1], by linarith,
        fun p hp ↦ by linarith [show ‖p.1‖ ≤ ‖p₀.1‖ from hmax hp]⟩
    · exact ⟨ch.r / 2, half_pos ch.hr, half_lt_self ch.hr, fun p hp ↦ False.elim (hne ⟨p, hp⟩)⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_cov⟩ :
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < ch.δ ∧ ∀ p ∈ Kc, |p.2| < δ₁ := by
    by_cases hne : Kc.Nonempty
    · obtain ⟨p₀, hp₀, hmax⟩ := hKc_cpt.exists_isMaxOn hne continuous_snd.abs.continuousOn
      have hlt : |p₀.2| < ch.δ := abs_lt.mpr (hKc_sub hp₀).2
      exact ⟨(|p₀.2| + ch.δ) / 2, by linarith [abs_nonneg p₀.2], by linarith,
        fun p hp ↦ by linarith [show |p.2| ≤ |p₀.2| from hmax hp]⟩
    · exact ⟨ch.δ / 2, half_pos ch.hδ, half_lt_self ch.hδ, fun p hp ↦ False.elim (hne ⟨p, hp⟩)⟩
  have hsupp_box : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ,
      ψ (ch.Phi y t) ≠ 0 → y ∈ ball 0 r₁ ∧ t ∈ Ioo (-δ₁) δ₁ := by
    intro y hy t ht hne
    have hmem : (y, t) ∈ Kc := by
      refine ⟨ch.Phi y t, subset_tsupport ψ hne, ?_⟩
      ext
      · simp [Ψ, LocalGraphChart.Phi]
      · exact ch.hsol y hy t ht
    exact ⟨by simpa [mem_ball, dist_eq_norm] using hr₁_cov _ hmem, abs_lt.mp (hδ₁_cov _ hmem)⟩
  let boxOpen : Set (EuclideanSpace ℝ (Fin (N - 1)) × ℝ) := ball 0 ch.r ×ˢ Ioo (-ch.δ) ch.δ
  let boxCpt : Set (EuclideanSpace ℝ (Fin (N - 1)) × ℝ) := closedBall 0 r₁ ×ˢ Icc (-δ₁) δ₁
  have hbox_open : IsOpen boxOpen := isOpen_ball.prod isOpen_Ioo
  have hbox_cpt : IsCompact boxCpt := (isCompact_closedBall _ _).prod isCompact_Icc
  have hbox_sub : boxCpt ⊆ boxOpen :=
    Set.prod_mono (closedBall_subset_ball hr₁_lt) (Icc_subset_Ioo (by linarith) hδ₁_lt)
  let PhiU : EuclideanSpace ℝ (Fin (N - 1)) × ℝ → EuclideanSpace ℝ (Fin N) :=
    fun p ↦ ch.Phi p.1 p.2
  have hPhiU_sm : ContDiffOn ℝ ∞ PhiU boxOpen := by
    have hfn : PhiU =
        fun p ↦ ch.ξ₀ + ch.Q (EuclideanSpace.appendCoordEquiv hN (p.1, ch.ϕ.uncurry p)) := rfl
    rw [hfn]
    exact contDiffOn_const.add (ch.Q.contDiff.comp_contDiffOn
      ((EuclideanSpace.appendCoordEquiv hN).contDiff.comp_contDiffOn
        (contDiffOn_fst.prodMk ch.hϕ_smooth)))
  let bU : EuclideanSpace ℝ (Fin (N - 1)) × ℝ → ℂ :=
    fun p ↦ ((deriv (ch.ϕ p.1) p.2 : ℝ) : ℂ) * ψ (PhiU p)
  have hderiv_eq : ∀ p ∈ boxOpen,
      deriv (ch.ϕ p.1) p.2 =
        fderiv ℝ ch.ϕ.uncurry p ((0 : EuclideanSpace ℝ (Fin (N - 1))), (1 : ℝ)) := by
    intro p hp
    have hcd : ContDiffAt ℝ ∞ ch.ϕ.uncurry p := ch.hϕ_smooth.contDiffAt (hbox_open.mem_nhds hp)
    have h1 : HasDerivAt (fun τ : ℝ ↦ (p.1, τ))
        ((0 : EuclideanSpace ℝ (Fin (N - 1))), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2 h1).deriv
  have hbU_sm : ContDiffOn ℝ ∞ bU boxOpen := by
    have hdt_sm : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
        fderiv ℝ ch.ϕ.uncurry p (0, 1)) boxOpen := by
      have hfd := ch.hϕ_smooth.fderiv_of_isOpen hbox_open (m := ∞) (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ
        ((0 : EuclideanSpace ℝ (Fin (N - 1))), (1 : ℝ))).contDiff.comp_contDiffOn hfd
    have hdt_eq : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
        deriv (ch.ϕ p.1) p.2) boxOpen := hdt_sm.congr fun p hp ↦ hderiv_eq p hp
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hdt_eq).mul
      (hψ_smooth.comp_contDiffOn hPhiU_sm)
  obtain ⟨B₀, hB₀_nonneg, hB₀_le⟩ : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ p ∈ boxCpt, ‖bU p‖ ≤ B₀ := by
    obtain ⟨p₀, _, hmax⟩ := hbox_cpt.exists_isMaxOn
      ⟨(0, 0), mem_closedBall_self hr₁_pos.le, ⟨by linarith, hδ₁_pos.le⟩⟩
      (hbU_sm.continuousOn.mono hbox_sub).norm
    exact ⟨‖bU p₀‖, norm_nonneg _, fun p hp ↦ hmax hp⟩
  have hB₀_all : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ, ‖bU (y, t)‖ ≤ B₀ := by
    intro y hy t ht
    by_cases hne : ψ (ch.Phi y t) = 0
    · simp [bU, PhiU, hne, hB₀_nonneg]
    · obtain ⟨hy1, ht1⟩ := hsupp_box y hy t ht hne
      exact hB₀_le (y, t) ⟨ball_subset_closedBall hy1, Ioo_subset_Icc_self ht1⟩
  have hdb_cont : ContinuousOn (fun p ↦ fderiv ℝ bU p (0, 1)) boxCpt := by
    have hfd := (hbU_sm.fderiv_of_isOpen hbox_open (m := 1) (by simp)).continuousOn.mono hbox_sub
    exact (ContinuousLinearMap.apply ℝ ℂ
      ((0 : EuclideanSpace ℝ (Fin (N - 1))), (1 : ℝ))).continuous.comp_continuousOn hfd
  obtain ⟨L_b, hLb_nonneg, hLb_le⟩ :
      ∃ L_b : ℝ, 0 ≤ L_b ∧ ∀ p ∈ boxCpt, ‖fderiv ℝ bU p (0, 1)‖ ≤ L_b := by
    obtain ⟨p₀, _, hmax⟩ := hbox_cpt.exists_isMaxOn
      ⟨(0, 0), mem_closedBall_self hr₁_pos.le, ⟨by linarith, hδ₁_pos.le⟩⟩ hdb_cont.norm
    exact ⟨‖fderiv ℝ bU p₀ (0, 1)‖, norm_nonneg _, fun p hp ↦ hmax hp⟩
  have hb_lip : ∀ y ∈ ball 0 ch.r, ∀ t ∈ Ioo (-ch.δ) ch.δ, ∀ s ∈ Ioo (-ch.δ) ch.δ,
      ‖bU (y, t) - bU (y, s)‖ ≤ L_b * |t - s| := by
    intro y hy t ht s hs
    have hcd_b : ∀ τ ∈ Ioo (-ch.δ) ch.δ, ContDiffAt ℝ ∞ bU (y, τ) := fun τ hτ ↦
      hbU_sm.contDiffAt (hbox_open.mem_nhds ⟨hy, hτ⟩)
    have hdiff : ∀ τ ∈ Ioo (-ch.δ) ch.δ, DifferentiableAt ℝ (fun u ↦ bU (y, u)) τ := fun τ hτ ↦
      ((hcd_b τ hτ).differentiableAt (by simp)).comp τ
        ((differentiableAt_const y).prodMk differentiableAt_id)
    have hdn : ∀ τ ∈ Ioo (-ch.δ) ch.δ, ‖fderiv ℝ (fun u ↦ bU (y, u)) τ‖ ≤ L_b := by
      intro τ hτ
      rw [← norm_deriv_eq_norm_fderiv]
      by_cases hmem : (y, τ) ∈ boxCpt
      · have h1 : HasDerivAt (fun u : ℝ ↦ (y, u)) (0, 1) τ :=
          (hasDerivAt_const τ y).prodMk (hasDerivAt_id τ)
        have h2 := ((hcd_b τ hτ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ h1
        have h2d : deriv (fun u ↦ bU (y, u)) τ = fderiv ℝ bU (y, τ) (0, 1) := h2.deriv
        rw [h2d]; exact hLb_le (y, τ) hmem
      · have hopen_c : IsOpen (boxOpen ∩ boxCptᶜ) :=
          hbox_open.inter hbox_cpt.isClosed.isOpen_compl
        have hev : (fun u ↦ bU (y, u)) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℂ) := by
          have hpre : (fun u ↦ (y, u)) ⁻¹' (boxOpen ∩ boxCptᶜ) ∈ 𝓝 τ :=
            (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
              (hopen_c.mem_nhds ⟨⟨hy, hτ⟩, hmem⟩)
          filter_upwards [hpre] with u ⟨⟨hyu, hτu⟩, hnot⟩
          have h0 : ψ (ch.Phi y u) = 0 := by
            by_contra hne
            obtain ⟨hy1, hu1⟩ := hsupp_box y hyu u hτu hne
            exact hnot ⟨ball_subset_closedBall hy1, Ioo_subset_Icc_self hu1⟩
          simp [bU, PhiU, h0]
        rw [hev.deriv_eq, deriv_const, norm_zero]; exact hLb_nonneg
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun u ↦ bU (y, u))
      hdiff hdn (convex_Ioo (-ch.δ) ch.δ) hs ht
    simpa [Real.norm_eq_abs] using hmv
  obtain ⟨R₀, hR₀_pos, hR₀_lt⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ p ∈ boxCpt, ‖PhiU p‖ < R₀ := by
    obtain ⟨p₀, _, hmax⟩ := hbox_cpt.exists_isMaxOn
      ⟨(0, 0), mem_closedBall_self hr₁_pos.le, ⟨by linarith, hδ₁_pos.le⟩⟩
      (hPhiU_sm.continuousOn.mono hbox_sub).norm
    exact ⟨‖PhiU p₀‖ + 1, by positivity,
      fun p hp ↦ by linarith [show ‖PhiU p‖ ≤ ‖PhiU p₀‖ from hmax hp]⟩
  obtain ⟨L_F, hLF_ge, hLF_le⟩ :
      ∃ L_F : ℝ, 1 ≤ L_F ∧ ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R₀ + 1),
        ‖fderiv ℝ F x‖ ≤ L_F := by
    obtain ⟨x₀, _, hmax⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (R₀ + 1)).exists_isMaxOn
        ⟨0, mem_closedBall_self (by positivity)⟩
        ((hF.continuous_fderiv (by simp)).norm.continuousOn)
    exact ⟨max ‖fderiv ℝ F x₀‖ 1, le_max_right _ _, fun x hx ↦ (hmax hx).trans (le_max_left _ _)⟩
  have hF_lip : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R₀ + 1),
      ∀ s ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R₀ + 1), |F ξ - F s| ≤ L_F * ‖ξ - s‖ := by
    intro ξ hξ s hs
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := F)
      (fun x _ ↦ hF.differentiable (by simp) x) hLF_le
      (convex_closedBall _ _) hs hξ
    simpa [Real.norm_eq_abs] using hmv
  exact ⟨r₁, δ₁, B₀, L_b, R₀, L_F, hr₁_pos, hr₁_lt, hδ₁_pos, hδ₁_lt, hB₀_nonneg, hLb_nonneg,
    hR₀_pos, hLF_ge, hsupp_box, hB₀_all, hb_lip, fun y hy t ht ↦ hR₀_lt (y, t) ⟨hy, ht⟩, hF_lip,
    hbU_sm.continuousOn.mono hbox_sub, hPhiU_sm.continuousOn.mono hbox_sub⟩

end MeasureTheory

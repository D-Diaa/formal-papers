/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Hyperbolic.MeanCurvature.Soliton

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Graph Tangency and Local Graph Extraction for Parabolic Translators in $\mathbb{H}^3$

Vertical and lateral graph tangency principles for parabolic $\xi$-translators in upper half-space
`H³ = UpperHalfSpace (EuclideanSpace ℝ (Fin 2))` without any lower-order monotonicity assumptions,
together with local $C^2$ graph extraction from a nonvanishing Euclidean normal coordinate via the
inverse function theorem.

## Main declarations

* `TauCeti.UpperHalfSpace.tangency_verticalGraph`,
  `TauCeti.UpperHalfSpace.tangency_lateralGraph`: tangency for ordered $C^2$ vertical and lateral
  graph parabolic `ξ`-translators over connected open domains.
* `TauCeti.UpperHalfSpace.exists_local_verticalGraph_of_normal_two_ne_zero`,
  `TauCeti.UpperHalfSpace.exists_local_lateralGraph_of_normal_zero_ne_zero`: local inverse-
  function-theorem graph extraction for $C^2$ immersions into `H³`.
-/

@[expose] public section

open Filter Function Manifold Metric Set TauCeti.PDE WithLp
open scoped ContDiff Gradient Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.UpperHalfSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P₃" => WithLp 2 (ℝ² × ℝ)
local notation "J₃" => 𝓘(ℝ, P₃)
local notation "H³" => UpperHalfSpace ℝ²

/-! ### 1. Vertical and Lateral Graph Tangency Principles -/

section GraphTangency

private lemma contDiff_real_proj (i : Fin 2) : ContDiff ℝ 1 (fun q : ℝ² ↦ q i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff

private lemma contDiffOn_graphEllipticMatrix_jet (i j : Fin 2)
    {G : Set (ℝ² × ℝ × ℝ²)} :
    ContDiffOn ℝ 1 (fun p : ℝ² × ℝ × ℝ² ↦ graphEllipticMatrix p.2.2 i j) G :=
  ((contDiff_graphEllipticMatrix_entry i j).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    (contDiff_snd.comp contDiff_snd) |>.contDiffOn

private lemma graphEllipticMatrix_locElliptic
    {u : ℝ² → ℝ} {Ω : Set ℝ²} (hucd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) :
    ∀ x ∈ Ω, ∃ lam > 0, ∀ᶠ z in 𝓝 x, ∀ ξ : ℝ²,
      lam * ‖ξ‖ ^ 2 ≤ (graphEllipticMatrix (∇ u z)).toQuadraticForm' ξ := by
  intro x hx
  let r := ‖∇ u x‖ + 1
  have hr_pos : 0 < 1 + r ^ 2 := by positivity
  refine ⟨(1 + r ^ 2)⁻¹, inv_pos.mpr hr_pos, ?_⟩
  have hcont : ContinuousAt (fun z ↦ ‖∇ u z‖) x := by
    have hfd : ContinuousAt (fderiv ℝ u) x :=
      ((hucd x hx).fderiv_right (m := 1) le_rfl).continuousAt
    rw [show (fun z ↦ ‖∇ u z‖) = fun z ↦ ‖(InnerProductSpace.toDual ℝ ℝ²).symm (fderiv ℝ u z)‖
      from rfl]
    exact ((InnerProductSpace.toDual ℝ ℝ²).symm.continuous.continuousAt.comp hfd).norm
  filter_upwards [hcont.eventually (gt_mem_nhds (lt_add_one ‖∇ u x‖))] with z hz ξ
  have hnorm_le : ‖∇ u z‖ ^ 2 ≤ r ^ 2 := by
    have hz_nonneg : 0 ≤ ‖∇ u z‖ := norm_nonneg _
    exact sq_le_sq' (by linarith) hz.le
  have hden_le : 1 + ‖∇ u z‖ ^ 2 ≤ 1 + r ^ 2 := by linarith
  have hden_pos : 0 < 1 + ‖∇ u z‖ ^ 2 := by positivity
  have hinv_le : (1 + r ^ 2)⁻¹ ≤ (1 + ‖∇ u z‖ ^ 2)⁻¹ := by
    rw [inv_le_inv₀ hr_pos hden_pos]; exact hden_le
  exact (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)).trans
    (graphEllipticMatrix_uniformlyElliptic (∇ u z) ξ)

/-- **Vertical graph tangency principle:** two ordered `C²` positive vertical graphs `u₁ ≤ u₂`
that are parabolic `v`-translators on a connected open set `Ω ⊆ ℝ²` and agree at an interior
point `p ∈ Ω` coincide on `Ω`. -/
theorem tangency_verticalGraph {u₁ u₂ : ℝ² → ℝ} {Ω : Set ℝ²} {p : ℝ²}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hΩconn : IsPreconnected Ω)
    (hu₁_pos : ∀ q ∈ Ω, 0 < u₁ q) (hu₂_pos : ∀ q ∈ Ω, 0 < u₂ q)
    (hu₁_cd : ∀ q ∈ Ω, ContDiffAt ℝ 2 u₁ q) (hu₂_cd : ∀ q ∈ Ω, ContDiffAt ℝ 2 u₂ q)
    {v : ℝ²}
    (h₁ : IsParamParabolicTranslatorOn (verticalGraphHyp u₁ hu₁_pos) v Ω)
    (h₂ : IsParamParabolicTranslatorOn (verticalGraphHyp u₂ hu₂_pos) v Ω)
    (hle : ∀ q ∈ Ω, u₁ q ≤ u₂ q) (heq : u₁ p = u₂ p) :
    EqOn u₁ u₂ Ω := by
  let G : Set (ℝ² × ℝ × ℝ²) := {p | 0 < p.2.1}
  have hG : IsOpen G := isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  let b : ℝ² × ℝ × ℝ² → ℝ := fun p ↦
    (2 / p.2.1 ^ 2) * (p.2.1 + v 0 * p.2.2 0 + v 1 * p.2.2 1)
  have hb_cd : ContDiffOn ℝ 1 b G := by
    have hz : ContDiffOn ℝ 1 (fun p : ℝ² × ℝ × ℝ² ↦ p.2.1) G :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have hp0 : ContDiffOn ℝ 1 (fun p : ℝ² × ℝ × ℝ² ↦ p.2.2 0) G :=
      ((contDiff_real_proj 0).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hp1 : ContDiffOn ℝ 1 (fun p : ℝ² × ℝ × ℝ² ↦ p.2.2 1) G :=
      ((contDiff_real_proj 1).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hden : ContDiffOn ℝ 1 (fun p : ℝ² × ℝ × ℝ² ↦ (2 : ℝ) / p.2.1 ^ 2) G :=
      contDiffOn_const.div (hz.pow 2) fun q hq ↦ pow_ne_zero 2 (show 0 < q.2.1 from hq).ne'
    exact hden.mul ((hz.add (contDiffOn_const.mul hp0)).add (contDiffOn_const.mul hp1))
  refine eqOn_of_quasilinearElliptic_eq_of_eq hΩ hp hΩconn hG
    (fun i j ↦ contDiffOn_graphEllipticMatrix_jet i j) hb_cd hu₁_cd hu₂_cd ?_
    (graphEllipticMatrix_locElliptic hu₁_cd)
    (fun x _ ↦ Filter.isBoundedUnder_of_eventually_le (a := 2)
      (Eventually.of_forall fun z ↦ graphEllipticMatrix_trace_le (∇ u₁ z)))
    ((verticalGraph_isParamParabolicTranslatorOn_iff hΩ hu₁_pos hu₁_cd v).mp h₁)
    ((verticalGraph_isParamParabolicTranslatorOn_iff hΩ hu₂_pos hu₂_cd v).mp h₂)
    hle heq
  intro x hx t ht
  change 0 < (1 - t) * u₂ x + t * u₁ x
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [hu₂_pos x hx]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1 (hu₂_pos x hx).le)
      (mul_pos ht_pos (hu₁_pos x hx))

/-- **Lateral graph tangency principle:** two ordered `C²` lateral graphs `u₁ ≤ u₂` that are
parabolic `v`-translators on a connected open set `Ω ⊆ {q | 0 < q 1}` and agree at an interior
point `p ∈ Ω` coincide on `Ω`. -/
theorem tangency_lateralGraph {u₁ u₂ : ℝ² → ℝ} {Ω : Set ℝ²} {p : ℝ²}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hΩconn : IsPreconnected Ω)
    (hpos : ∀ q ∈ Ω, 0 < q 1)
    (hu₁_cd : ∀ q ∈ Ω, ContDiffAt ℝ 2 u₁ q) (hu₂_cd : ∀ q ∈ Ω, ContDiffAt ℝ 2 u₂ q)
    {v : ℝ²}
    (h₁ : IsParamParabolicTranslatorOn (lateralGraphHyp u₁ hpos) v Ω)
    (h₂ : IsParamParabolicTranslatorOn (lateralGraphHyp u₂ hpos) v Ω)
    (hle : ∀ q ∈ Ω, u₁ q ≤ u₂ q) (heq : u₁ p = u₂ p) :
    EqOn u₁ u₂ Ω := by
  let G : Set (ℝ² × ℝ × ℝ²) := {p | 0 < p.1 1}
  have hG : IsOpen G := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst)
  let b : ℝ² × ℝ × ℝ² → ℝ := fun p ↦
    (2 / p.1 1) * ((v 1 * p.2.2 0 - v 0) / p.1 1 - p.2.2 1)
  have hb_cd : ContDiffOn ℝ 1 b G := by
    have hz : ContDiffOn ℝ 1 (fun p : ℝ² × ℝ × ℝ² ↦ p.1 1) G :=
      ((contDiff_real_proj 1).comp contDiff_fst).contDiffOn
    have hp0 : ContDiffOn ℝ 1 (fun p : ℝ² × ℝ × ℝ² ↦ p.2.2 0) G :=
      ((contDiff_real_proj 0).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hp1 : ContDiffOn ℝ 1 (fun p : ℝ² × ℝ × ℝ² ↦ p.2.2 1) G :=
      ((contDiff_real_proj 1).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hz_ne : ∀ q ∈ G, q.1 1 ≠ 0 := fun q hq ↦ (show 0 < q.1 1 from hq).ne'
    have hfront : ContDiffOn ℝ 1 (fun p : ℝ² × ℝ × ℝ² ↦ (2 : ℝ) / p.1 1) G :=
      contDiffOn_const.div hz hz_ne
    have hnum : ContDiffOn ℝ 1 (fun p : ℝ² × ℝ × ℝ² ↦ v 1 * p.2.2 0 - v 0) G :=
      (contDiffOn_const.mul hp0).sub contDiffOn_const
    exact hfront.mul ((hnum.div hz hz_ne).sub hp1)
  refine eqOn_of_quasilinearElliptic_eq_of_eq hΩ hp hΩconn hG
    (fun i j ↦ contDiffOn_graphEllipticMatrix_jet i j) hb_cd hu₁_cd hu₂_cd
    (fun x hx _ _ ↦ hpos x hx)
    (graphEllipticMatrix_locElliptic hu₁_cd)
    (fun x _ ↦ Filter.isBoundedUnder_of_eventually_le (a := 2)
      (Eventually.of_forall fun z ↦ graphEllipticMatrix_trace_le (∇ u₁ z)))
    ((lateralGraph_isParamParabolicTranslatorOn_iff hΩ hpos hu₁_cd v).mp h₁)
    ((lateralGraph_isParamParabolicTranslatorOn_iff hΩ hpos hu₂_cd v).mp h₂)
    hle heq

end GraphTangency

/-! ### 2. Local Inverse-Function-Theorem Graph Extraction -/

section GraphExtraction

private noncomputable def linEquivOfInj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (L : E →L[ℝ] F) (hL : Injective L) :
    E ≃L[ℝ] F :=
  have hbij : Bijective (L : E → F) :=
    ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL⟩
  (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv

private lemma inj_xy_proj_of_normalCross_two_ne_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h2 : ParametricSurface.normalCross σ p 2 ≠ 0) :
    let π : ℝ³ →L[ℝ] ℝ² :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 2) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 2) 1)
    Injective (π.comp (fderiv ℝ σ p)) := by
  intro π v₁ v₂ hv
  have hsub : π (fderiv ℝ σ p (v₁ - v₂)) = 0 := by
    rw [map_sub, map_sub]
    change (π.comp (fderiv ℝ σ p)) v₁ - (π.comp (fderiv ℝ σ p)) v₂ = 0
    exact sub_eq_zero.mpr hv
  let c := fderiv ℝ σ p (v₁ - v₂)
  have hc0 : c 0 = 0 := by
    have h0 := congrArg (fun q : ℝ² ↦ q 0) hsub
    simpa [c, π] using h0
  have hc1 : c 1 = 0 := by
    have h1 := congrArg (fun q : ℝ² ↦ q 1) hsub
    simpa [c, π] using h1
  have hcomb : c = (v₁ 0 - v₂ 0) • ParametricSurface.paramTangent σ p 0 +
      (v₁ 1 - v₂ 1) • ParametricSurface.paramTangent σ p 1 := by
    dsimp only [c]
    rw [ParametricSurface.fderiv_eq_sum_paramTangent, Fin.sum_univ_two]
    simp [PiLp.sub_apply]
  have hdet0 : ParametricSurface.paramTangent σ p 0 0 *
        ParametricSurface.paramTangent σ p 1 1 -
      ParametricSurface.paramTangent σ p 0 1 *
        ParametricSurface.paramTangent σ p 1 0 ≠ 0 := by
    simpa [ParametricSurface.normalCross_def, cross_apply] using h2
  have eq0 : (v₁ 0 - v₂ 0) * ParametricSurface.paramTangent σ p 0 0 +
      (v₁ 1 - v₂ 1) * ParametricSurface.paramTangent σ p 1 0 = 0 := by
    have h := congrArg (fun w : ℝ³ ↦ w 0) hcomb
    simpa [hc0] using h.symm
  have eq1 : (v₁ 0 - v₂ 0) * ParametricSurface.paramTangent σ p 0 1 +
      (v₁ 1 - v₂ 1) * ParametricSurface.paramTangent σ p 1 1 = 0 := by
    have h := congrArg (fun w : ℝ³ ↦ w 1) hcomb
    simpa [hc1] using h.symm
  have hv0 : v₁ 0 - v₂ 0 = 0 := by
    by_contra hne
    have h0' := congrArg (· * ParametricSurface.paramTangent σ p 1 1) eq0
    have h1' := congrArg (· * ParametricSurface.paramTangent σ p 1 0) eq1
    have hmul : (v₁ 0 - v₂ 0) * (ParametricSurface.paramTangent σ p 0 0 *
        ParametricSurface.paramTangent σ p 1 1 -
      ParametricSurface.paramTangent σ p 0 1 * ParametricSurface.paramTangent σ p 1 0) = 0 := by
      linarith
    exact absurd (mul_eq_zero.mp hmul) (not_or.mpr ⟨hne, hdet0⟩)
  have hv1 : v₁ 1 - v₂ 1 = 0 := by
    by_contra hne
    have h0' := congrArg (· * ParametricSurface.paramTangent σ p 0 1) eq0
    have h1' := congrArg (· * ParametricSurface.paramTangent σ p 0 0) eq1
    have hmul : (v₁ 1 - v₂ 1) * (ParametricSurface.paramTangent σ p 0 0 *
        ParametricSurface.paramTangent σ p 1 1 -
      ParametricSurface.paramTangent σ p 0 1 * ParametricSurface.paramTangent σ p 1 0) = 0 := by
      linarith
    exact absurd (mul_eq_zero.mp hmul) (not_or.mpr ⟨hne, hdet0⟩)
  ext k; fin_cases k
  · exact sub_eq_zero.mp hv0
  · exact sub_eq_zero.mp hv1

private lemma inj_yz_proj_of_normalCross_zero_ne_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h0 : ParametricSurface.normalCross σ p 0 ≠ 0) :
    let π : ℝ³ →L[ℝ] ℝ² :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (0 : Fin 2) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).smulRight
          (EuclideanSpace.single (1 : Fin 2) 1)
    Injective (π.comp (fderiv ℝ σ p)) := by
  intro π v₁ v₂ hv
  have hsub : π (fderiv ℝ σ p (v₁ - v₂)) = 0 := by
    rw [map_sub, map_sub]
    change (π.comp (fderiv ℝ σ p)) v₁ - (π.comp (fderiv ℝ σ p)) v₂ = 0
    exact sub_eq_zero.mpr hv
  let c := fderiv ℝ σ p (v₁ - v₂)
  have hcy : c 1 = 0 := by
    have h1 := congrArg (fun q : ℝ² ↦ q 0) hsub
    simpa [c, π] using h1
  have hcz : c 2 = 0 := by
    have h2 := congrArg (fun q : ℝ² ↦ q 1) hsub
    simpa [c, π] using h2
  have hcomb : c = (v₁ 0 - v₂ 0) • ParametricSurface.paramTangent σ p 0 +
      (v₁ 1 - v₂ 1) • ParametricSurface.paramTangent σ p 1 := by
    dsimp only [c]
    rw [ParametricSurface.fderiv_eq_sum_paramTangent, Fin.sum_univ_two]
    simp [PiLp.sub_apply]
  have hdet0 : ParametricSurface.paramTangent σ p 0 1 *
        ParametricSurface.paramTangent σ p 1 2 -
      ParametricSurface.paramTangent σ p 0 2 *
        ParametricSurface.paramTangent σ p 1 1 ≠ 0 := by
    simpa [ParametricSurface.normalCross_def, cross_apply] using h0
  have eq1 : (v₁ 0 - v₂ 0) * ParametricSurface.paramTangent σ p 0 1 +
      (v₁ 1 - v₂ 1) * ParametricSurface.paramTangent σ p 1 1 = 0 := by
    have h := congrArg (fun w : ℝ³ ↦ w 1) hcomb
    simpa [hcy] using h.symm
  have eq2 : (v₁ 0 - v₂ 0) * ParametricSurface.paramTangent σ p 0 2 +
      (v₁ 1 - v₂ 1) * ParametricSurface.paramTangent σ p 1 2 = 0 := by
    have h := congrArg (fun w : ℝ³ ↦ w 2) hcomb
    simpa [hcz] using h.symm
  have hv0 : v₁ 0 - v₂ 0 = 0 := by
    by_contra hne
    have h1' := congrArg (· * ParametricSurface.paramTangent σ p 1 2) eq1
    have h2' := congrArg (· * ParametricSurface.paramTangent σ p 1 1) eq2
    have hmul : (v₁ 0 - v₂ 0) * (ParametricSurface.paramTangent σ p 0 1 *
        ParametricSurface.paramTangent σ p 1 2 -
      ParametricSurface.paramTangent σ p 0 2 * ParametricSurface.paramTangent σ p 1 1) = 0 := by
      linarith
    exact absurd (mul_eq_zero.mp hmul) (not_or.mpr ⟨hne, hdet0⟩)
  have hv1 : v₁ 1 - v₂ 1 = 0 := by
    by_contra hne
    have h1' := congrArg (· * ParametricSurface.paramTangent σ p 0 2) eq1
    have h2' := congrArg (· * ParametricSurface.paramTangent σ p 0 1) eq2
    have hmul : (v₁ 1 - v₂ 1) * (ParametricSurface.paramTangent σ p 0 1 *
        ParametricSurface.paramTangent σ p 1 2 -
      ParametricSurface.paramTangent σ p 0 2 * ParametricSurface.paramTangent σ p 1 1) = 0 := by
      linarith
    exact absurd (mul_eq_zero.mp hmul) (not_or.mpr ⟨hne, hdet0⟩)
  ext k; fin_cases k
  · exact sub_eq_zero.mp hv0
  · exact sub_eq_zero.mp hv1

private lemma det_ne_zero_of_fderiv_inj {f : ℝ² → ℝ²} {q : ℝ²}
    (hinj : Injective (fderiv ℝ f q)) :
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ f q)).det ≠ 0 := by
  let L := fderiv ℝ f q
  have hbij : Bijective (L : ℝ² → ℝ²) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let e : ℝ² ≃ₗ[ℝ] ℝ² := LinearEquiv.ofBijective L.toLinearMap hbij
  let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap
  let Minv := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis e.symm.toLinearMap
  have hmul : M * Minv = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : L.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ e.apply_symm_apply v
    rw [hcomp, LinearMap.toMatrix_id]
  have hdet_mul := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
  exact left_ne_zero_of_mul_eq_one hdet_mul

private lemma localInverse_contDiff_of_proj {F : ℝ² → ℝ²} {p : ℝ²} (hF : ContDiffAt ℝ 2 F p)
    (hLinj : Injective (fderiv ℝ F p)) :
    ∃ (r : ℝ) (_ : 0 < r) (ψ : ℝ² → ℝ²),
      (∀ q ∈ ball (F p) r, ContDiffAt ℝ 2 ψ q) ∧
      (∀ q ∈ ball (F p) r, F (ψ q) = q) ∧
      (∀ q ∈ ball (F p) r, ContDiffAt ℝ 2 F (ψ q)) ∧
      (∀ q ∈ ball (F p) r, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ ψ q)).det ≠ 0) ∧
      ψ (F p) = p ∧
      ∀ᶠ x in 𝓝 p, ψ (F x) = x := by
  let L : ℝ² ≃L[ℝ] ℝ² := linEquivOfInj rfl (fderiv ℝ F p) hLinj
  have hL_coe : (L : ℝ² →L[ℝ] ℝ²) = fderiv ℝ F p := by
    ext v; rfl
  have hF' : HasFDerivAt F (L : ℝ² →L[ℝ] ℝ²) p := by
    rw [hL_coe]; exact (hF.differentiableAt (by norm_num)).hasFDerivAt
  have hsF : HasStrictFDerivAt F (L : ℝ² →L[ℝ] ℝ²) p := hF.hasStrictFDerivAt hF' (by norm_num)
  let hph := hsF.toOpenPartialHomeomorph F
  have hmem_s : p ∈ hph.source := hsF.mem_toOpenPartialHomeomorph_source
  have hmem_t : F p ∈ hph.target := hsF.image_mem_toOpenPartialHomeomorph_target
  have hsymm_0 : hph.symm (F p) = p := hsF.localInverse_apply_image
  have hF_ev : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 F x := hF.eventually (by simp)
  have hnhds_s : hph.source ∈ 𝓝 p := hph.open_source.mem_nhds hmem_s
  have hnhds_t : hph.target ∈ 𝓝 (F p) := hph.open_target.mem_nhds hmem_t
  have hpre : hph.symm ⁻¹' {x | ContDiffAt ℝ 2 F x} ∈ 𝓝 (F p) := by
    have hcont : ContinuousAt hph.symm (F p) := hph.continuousAt_symm hmem_t
    have hev : ∀ᶠ y in 𝓝 (hph.symm (F p)), ContDiffAt ℝ 2 F y := by
      rw [hsymm_0]; exact hF_ev
    exact hcont.tendsto.eventually hev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds_t hpre)
  refine ⟨r, hr, hph.symm, fun q hq ↦ ?_, fun q hq ↦ hph.right_inv (hball hq).1,
    fun q hq ↦ (hball hq).2, fun q hq ↦ ?_, hsymm_0, ?_⟩
  · exact hsF.contDiffAt_toOpenPartialHomeomorph_symm (hball hq).1 (hball hq).2
  · have hψ_cd : ContDiffAt ℝ 2 hph.symm q :=
      hsF.contDiffAt_toOpenPartialHomeomorph_symm (hball hq).1 (hball hq).2
    have hF_cd : ContDiffAt ℝ 2 F (hph.symm q) := (hball hq).2
    have hev_id : F ∘ hph.symm =ᶠ[𝓝 q] id := by
      filter_upwards [hph.open_target.mem_nhds (hball hq).1] with z hz
      exact hph.right_inv hz
    have hcomp := fderiv_comp q (hF_cd.differentiableAt (by norm_num))
      (hψ_cd.differentiableAt (by norm_num))
    rw [hev_id.fderiv_eq, fderiv_id] at hcomp
    have hψ_inj : Injective (fderiv ℝ hph.symm q) := fun v₁ v₂ hv ↦ by
      have h1 := congrArg (fderiv ℝ F (hph.symm q)) hv
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at h1
      exact h1
    exact det_ne_zero_of_fderiv_inj hψ_inj
  · filter_upwards [hnhds_s] with x hx
    exact hph.left_inv hx

/-- **Local vertical graph extraction:** if `φ : ℝ² → H³` is `C²` at `p` and its Euclidean
normal has nonzero third component `(normalCross (euclideanParam φ) p) 2 ≠ 0`, then on an open
ball `Ω = ball q₀ r` around `q₀ = (φ p : P₃).fst` there exist a `C²` local reparametrization
`ψ : ℝ² → ℝ²` with `ψ q₀ = p`, `det (Dψ_q) ≠ 0`, and a positive `C²` function `u : ℝ² → ℝ`
such that `(φ (ψ q) : P₃) = toLp 2 (q, u q)` on `ball q₀ r` and `ψ (φ x : P₃).fst = x` near
`p`. -/
theorem exists_local_verticalGraph_of_normal_two_ne_zero {φ : ℝ² → H³} {p : ℝ²}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ p)
    (h2 : ParametricSurface.normalCross (euclideanParam φ) p 2 ≠ 0) :
    let q₀ : ℝ² := (φ p : P₃).fst
    ∃ (r : ℝ) (_ : 0 < r) (u : ℝ² → ℝ) (ψ : ℝ² → ℝ²),
      (∀ q ∈ ball q₀ r, 0 < u q) ∧
      (∀ q ∈ ball q₀ r, ContDiffAt ℝ 2 u q) ∧
      (∀ q ∈ ball q₀ r, ContDiffAt ℝ 2 ψ q) ∧
      (∀ q ∈ ball q₀ r, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ ψ q)).det ≠ 0) ∧
      ψ q₀ = p ∧
      (∀ q ∈ ball q₀ r, ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ (ψ q)) ∧
      (∀ q ∈ ball q₀ r, (φ (ψ q) : P₃) = toLp 2 (q, u q)) ∧
      (∀ᶠ x in 𝓝 p, ψ (φ x : P₃).fst = x) := by
  intro q₀
  let π : ℝ³ →L[ℝ] ℝ² :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).smulRight
        (EuclideanSpace.single (0 : Fin 2) 1) +
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).smulRight
        (EuclideanSpace.single (1 : Fin 2) 1)
  let F : ℝ² → ℝ² := fun x ↦ (φ x : P₃).fst
  have hσ : ContDiffAt ℝ 2 (euclideanParam φ) p := contDiffAt_euclideanParam hφ
  have hF_eq : F = π ∘ euclideanParam φ := by
    funext x; ext i; fin_cases i <;> simp [F, π, euclideanParam_def]
  have hF_cd : ContDiffAt ℝ 2 F p := by
    rw [hF_eq]; exact π.contDiff.contDiffAt.comp p hσ
  have hF_fd : fderiv ℝ F p = π.comp (fderiv ℝ (euclideanParam φ) p) := by
    rw [hF_eq, fderiv_comp p π.differentiableAt (hσ.differentiableAt (by norm_num)), π.fderiv]
  have hLinj : Injective (fderiv ℝ F p) := by
    rw [hF_fd]; exact inj_xy_proj_of_normalCross_two_ne_zero h2
  obtain ⟨r, hr, ψ, hψ_cd, hFψ, _, hdet, hψ0, hψF⟩ :=
    localInverse_contDiff_of_proj hF_cd hLinj
  have hφ_ev : ∀ᶠ x in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ x :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hφ
  have hφ_cont : ContinuousAt ψ q₀ := (hψ_cd q₀ (mem_ball_self hr)).continuousAt
  have hφ_pull : ∀ᶠ q in 𝓝 q₀, ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ (ψ q) := by
    have hψ_ev : ∀ᶠ x in 𝓝 (ψ q₀), ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ x := by
      rw [hψ0]; exact hφ_ev
    exact hφ_cont.tendsto.eventually hψ_ev
  obtain ⟨r', hr', hball_φ⟩ := Metric.mem_nhds_iff.mp hφ_pull
  let r₀ := min r r'
  have hr₀ : 0 < r₀ := lt_min hr hr'
  have hsub : ball q₀ r₀ ⊆ ball q₀ r := Metric.ball_subset_ball (min_le_left r r')
  have hsub' : ball q₀ r₀ ⊆ ball q₀ r' := Metric.ball_subset_ball (min_le_right r r')
  let u : ℝ² → ℝ := fun q ↦ height (φ (ψ q))
  refine ⟨r₀, hr₀, u, ψ, fun q _ ↦ height_pos _, fun q hq ↦ ?_,
    fun q hq ↦ hψ_cd q (hsub hq), fun q hq ↦ hdet q (hsub hq), hψ0,
    fun q hq ↦ hball_φ (hsub' hq), fun q hq ↦ ?_, hψF⟩
  · have hσ_cd := contDiffAt_euclideanParam (hball_φ (hsub' hq))
    have hcomp : u = (fun w : ℝ³ ↦ w 2) ∘ euclideanParam φ ∘ ψ := by
      funext y; simp [u, euclideanParam_def]
    rw [hcomp]
    exact ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt.comp
      _ (hσ_cd.comp q (hψ_cd q (hsub hq))))
  · apply (WithLp.ext_iff 2).mpr
    refine Prod.ext (hFψ q (hsub hq)) ?_
    exact (snd_coe (φ (ψ q))).trans rfl

/-- **Local lateral graph extraction (`x = u(y, z)`):** if `φ : ℝ² → H³` is `C²` at `p` and its
Euclidean normal has nonzero first component `(normalCross (euclideanParam φ) p) 0 ≠ 0`, then on
an open ball `Ω = ball q₀ r ⊆ {q | 0 < q 1}` around `q₀ = ((φ p : P₃).fst 1, height (φ p))`
there exist a `C²` local reparametrization `ψ : ℝ² → ℝ²` with `ψ q₀ = p`, `det (Dψ_q) ≠ 0`, and
a `C²` function `u : ℝ² → ℝ` such that `(φ (ψ q) : P₃) = ((u q, q 0), q 1)` on `ball q₀ r`. -/
theorem exists_local_lateralGraph_of_normal_zero_ne_zero {φ : ℝ² → H³} {p : ℝ²}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ p)
    (h0 : ParametricSurface.normalCross (euclideanParam φ) p 0 ≠ 0) :
    let q₀ : ℝ² := toLp 2 ![(φ p : P₃).fst 1, height (φ p)]
    ∃ (r : ℝ) (_ : 0 < r) (_ : ∀ q ∈ ball q₀ r, 0 < q 1)
      (u : ℝ² → ℝ) (ψ : ℝ² → ℝ²),
      (∀ q ∈ ball q₀ r, ContDiffAt ℝ 2 u q) ∧
      (∀ q ∈ ball q₀ r, ContDiffAt ℝ 2 ψ q) ∧
      (∀ q ∈ ball q₀ r, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ ψ q)).det ≠ 0) ∧
      ψ q₀ = p ∧
      (∀ q ∈ ball q₀ r, ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ (ψ q)) ∧
      (∀ q ∈ ball q₀ r, (φ (ψ q) : P₃) = toLp 2 (toLp 2 ![u q, q 0], q 1)) ∧
      (∀ᶠ x in 𝓝 p, ψ (toLp 2 ![(φ x : P₃).fst 1, height (φ x)]) = x) := by
  intro q₀
  let π : ℝ³ →L[ℝ] ℝ² :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).smulRight
        (EuclideanSpace.single (0 : Fin 2) 1) +
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).smulRight
        (EuclideanSpace.single (1 : Fin 2) 1)
  let F : ℝ² → ℝ² := fun x ↦ toLp 2 ![(φ x : P₃).fst 1, height (φ x)]
  have hσ : ContDiffAt ℝ 2 (euclideanParam φ) p := contDiffAt_euclideanParam hφ
  have hF_eq : F = π ∘ euclideanParam φ := by
    funext x; ext i; fin_cases i <;> simp [F, π, euclideanParam_def]
  have hF_cd : ContDiffAt ℝ 2 F p := by
    rw [hF_eq]; exact π.contDiff.contDiffAt.comp p hσ
  have hF_fd : fderiv ℝ F p = π.comp (fderiv ℝ (euclideanParam φ) p) := by
    rw [hF_eq, fderiv_comp p π.differentiableAt (hσ.differentiableAt (by norm_num)), π.fderiv]
  have hLinj : Injective (fderiv ℝ F p) := by
    rw [hF_fd]; exact inj_yz_proj_of_normalCross_zero_ne_zero h0
  obtain ⟨r, hr, ψ, hψ_cd, hFψ, _, hdet, hψ0, hψF⟩ :=
    localInverse_contDiff_of_proj hF_cd hLinj
  have hφ_ev : ∀ᶠ x in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ x :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hφ
  have hφ_cont : ContinuousAt ψ q₀ := (hψ_cd q₀ (mem_ball_self hr)).continuousAt
  have hφ_pull : ∀ᶠ q in 𝓝 q₀, ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ (ψ q) := by
    have hψ_ev : ∀ᶠ x in 𝓝 (ψ q₀), ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ x := by
      rw [hψ0]; exact hφ_ev
    exact hφ_cont.tendsto.eventually hψ_ev
  have hq0_pos : 0 < q₀ 1 := height_pos (φ p)
  have hpos_ev : ∀ᶠ q : ℝ² in 𝓝 q₀, 0 < q 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.eventually (Ioi_mem_nhds hq0_pos)
  obtain ⟨r', hr', hball_both⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hφ_pull hpos_ev)
  let r₀ := min r r'
  have hr₀ : 0 < r₀ := lt_min hr hr'
  have hsub : ball q₀ r₀ ⊆ ball q₀ r := Metric.ball_subset_ball (min_le_left r r')
  have hsub' : ball q₀ r₀ ⊆ ball q₀ r' := Metric.ball_subset_ball (min_le_right r r')
  let u : ℝ² → ℝ := fun q ↦ (φ (ψ q) : P₃).fst 0
  refine ⟨r₀, hr₀, fun q hq ↦ (hball_both (hsub' hq)).2, u, ψ, fun q hq ↦ ?_,
    fun q hq ↦ hψ_cd q (hsub hq), fun q hq ↦ hdet q (hsub hq), hψ0,
    fun q hq ↦ (hball_both (hsub' hq)).1, fun q hq ↦ ?_, hψF⟩
  · have hσ_cd := contDiffAt_euclideanParam (hball_both (hsub' hq)).1
    have hcomp : u = (fun w : ℝ³ ↦ w 0) ∘ euclideanParam φ ∘ ψ := by
      funext y; simp [u, euclideanParam_def]
    rw [hcomp]
    exact ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).contDiff.contDiffAt.comp
      _ (hσ_cd.comp q (hψ_cd q (hsub hq))))
  · have hF_at := hFψ q (hsub hq)
    have hF0 := congrArg (fun a : ℝ² ↦ a 0) hF_at
    have hF1 := congrArg (fun a : ℝ² ↦ a 1) hF_at
    apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ (by simpa [F] using hF1)
    ext i; fin_cases i
    · rfl
    · simpa [F] using hF0

end GraphExtraction

end TauCeti.UpperHalfSpace

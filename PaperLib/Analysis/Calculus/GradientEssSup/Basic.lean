module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Supremum and Essential Supremum of Everywhere-Defined Derivatives

For a function `f` differentiable at every point of an open set `Ω` (without assuming `C¹`
regularity or integrability of the derivative), the pointwise supremum of `‖∇f x‖` over `Ω`
coincides with its essential supremum with respect to Lebesgue measure and Hausdorff measures.

In dimension one, an everywhere-differentiable function on `(a, b)` need not have a
Lebesgue-integrable derivative, so the standard fundamental theorem of calculus does not apply
directly. Instead, we establish a one-dimensional mean-value upper bound under an almost-everywhere
derivative bound via image nullity on `{deriv g < 0}` and `{deriv g = 0}` together with a
supremum argument on intermediate values, deduce local Lipschitz bounds on balls in
finite-dimensional real inner product spaces via Fubini along orthogonal line coordinates, and
conclude equality of the pointwise supremum and essential supremum.

## Main declarations

* `MeasureTheory.sub_le_mul_of_differentiableOn_of_ae_deriv_le`: one-dimensional mean-value upper
  bound `f b - f a ≤ C * (b - a)` from `ContinuousOn f (Set.Icc a b)`, everywhere
  differentiability on `Set.Ioo a b`, and `deriv f x ≤ C` almost everywhere on `Set.Icc a b`.
* `MeasureTheory.abs_sub_le_mul_of_differentiableOn_of_ae_norm_deriv_le`: two-sided bound
  `|f b - f a| ≤ C * (b - a)` from `‖deriv f x‖ ≤ C` almost everywhere on `Set.Icc a b`.
* `MeasureTheory.iSup_norm_deriv_eq_essSup`: equality of `⨆ x : Ω, (‖deriv f x‖₊ : ℝ≥0∞)` and
  `essSup (fun x ↦ (‖deriv f x‖₊ : ℝ≥0∞)) (volume.restrict Ω)` for open `Ω : Set ℝ`.
* `MeasureTheory.iSup_norm_deriv_eq_essSup_hausdorffMeasure`: one-dimensional `μH[1]` version of
  `MeasureTheory.iSup_norm_deriv_eq_essSup`.
* `MeasureTheory.lipschitzOnWith_ball_of_differentiableOn_of_ae_norm_gradient_le`: local
  `LipschitzOnWith m f (Metric.ball x r)` bound on any ball `Metric.ball x r ⊆ Ω` from
  everywhere differentiability on open `Ω` and `‖gradient f z‖ ≤ m` almost everywhere on `Ω`.
* `MeasureTheory.iSup_norm_gradient_eq_essSup`: equality of `⨆ x : Ω, (‖gradient f x‖₊ : ℝ≥0∞)`
  and `essSup (fun x ↦ (‖gradient f x‖₊ : ℝ≥0∞)) (volume.restrict Ω)` for open `Ω : Set E`.
* `MeasureTheory.iSup_norm_gradient_eq_essSup_euclideanHausdorffMeasure`: `μHE[Module.finrank ℝ E]`
  version of `MeasureTheory.iSup_norm_gradient_eq_essSup`.
* `MeasureTheory.iSup_norm_gradient_eq_essSup_hausdorffMeasure`: `μH[Module.finrank ℝ E]`
  version of `MeasureTheory.iSup_norm_gradient_eq_essSup`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-- One-dimensional mean-value upper bound for everywhere-differentiable functions under an
almost-everywhere upper bound on the derivative, without requiring integrability of `deriv f`. -/
theorem sub_le_mul_of_differentiableOn_of_ae_deriv_le {a b C : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (hle : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), deriv f x ≤ C) :
    f b - f a ≤ C * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  let g : ℝ → ℝ := fun x ↦ C * x - f x
  suffices hga : g a ≤ g b by
    simp only [g] at hga
    linarith
  by_contra! hgb
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn.sub hcont
  have hg_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ g x := fun x hx ↦
    (differentiableAt_id.const_mul C).sub (hdiff x hx)
  have hg_deriv : ∀ x ∈ Set.Ioo a b, deriv g x = C - deriv f x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ C * t) C x := by
      simpa using (hasDerivAt_id x).const_mul C
    exact (h1.sub (hdiff x hx).hasDerivAt).deriv
  let Zneg : Set ℝ := {x ∈ Set.Ioo a b | deriv g x < 0}
  let Zzero : Set ℝ := {x ∈ Set.Ioo a b | deriv g x = 0}
  have hZneg_null : volume Zneg = 0 := by
    have hle' : ∀ᵐ x ∂volume, x ∈ Set.Icc a b → deriv f x ≤ C :=
      (ae_restrict_iff' measurableSet_Icc).1 hle
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hle')
    simp only [Set.mem_ofPred_eq, not_imp, not_le]
    exact ⟨Set.Ioo_subset_Icc_self hx.1, by linarith [hg_deriv x hx.1, hx.2]⟩
  have himg_neg : volume (g '' Zneg) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun x hx ↦ (hg_diff x hx.1).differentiableWithinAt) hZneg_null
  have himg_zero : volume (g '' Zzero) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) ?_ (fun _ _ ↦ by simp)
    intro x hx
    have hdx : HasDerivAt g 0 x := by
      rw [← hx.2]
      exact (hg_diff x hx.1).hasDerivAt
    have hfx : HasFDerivAt g (0 : ℝ →L[ℝ] ℝ) x := by
      convert hdx.hasFDerivAt
      ext
      simp
    exact hfx.hasFDerivWithinAt
  have himg_union : volume (g '' (Zneg ∪ Zzero)) = 0 := by
    rw [Set.image_union]
    exact measure_union_null himg_neg himg_zero
  have hsub : Set.Ioo (g b) (g a) ⊆ g '' (Zneg ∪ Zzero) := by
    intro y hy
    let S : Set ℝ := {x ∈ Set.Icc a b | y ≤ g x}
    have hS_ne : S.Nonempty := ⟨a, Set.left_mem_Icc.2 hab, hy.2.le⟩
    have hS_bdd : BddAbove S := ⟨b, fun x hx ↦ hx.1.2⟩
    have hS_closed : IsClosed S :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set x₀ := sSup S
    have hx₀_mem : x₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hx₀_ne_b : x₀ ≠ b := by
      intro hx₀_eq
      rw [hx₀_eq] at hx₀_mem
      exact hy.1.not_ge hx₀_mem.2
    have hx₀_lt_b : x₀ < b := lt_of_le_of_ne hx₀_mem.1.2 hx₀_ne_b
    have hx₀_ne_a : x₀ ≠ a := by
      intro hx₀_eq
      have hev : ∀ᶠ x in 𝓝[Set.Icc a b] a, y < g x :=
        (hg_cont a (Set.left_mem_Icc.2 hab)).eventually (Ioi_mem_nhds hy.2)
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.1 hev
      let x₁ := min b (a + δ / 2)
      have hx₁_Icc : x₁ ∈ Set.Icc a b := ⟨le_min hab (by linarith), min_le_left _ _⟩
      have hx₁_dist : x₁ ∈ Metric.ball a δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx₁_Icc.1])]
        linarith [min_le_right b (a + δ / 2)]
      have hx₁_mem : x₁ ∈ S := ⟨hx₁_Icc, (hδ_prop ⟨hx₁_dist, hx₁_Icc⟩).le⟩
      have hx₁_le : x₁ ≤ a := by
        rw [← hx₀_eq]
        exact le_csSup hS_bdd hx₁_mem
      linarith [lt_min hab_lt (by linarith : a < a + δ / 2)]
    have hx₀_Ioo : x₀ ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hx₀_mem.1.1 hx₀_ne_a.symm, hx₀_lt_b⟩
    have hgx₀ : g x₀ = y := by
      refine le_antisymm ?_ hx₀_mem.2
      by_contra! hy_lt
      have hev : ∀ᶠ x in 𝓝 x₀, y < g x :=
        (hg_diff x₀ hx₀_Ioo).continuousAt.tendsto.eventually (Ioi_mem_nhds hy_lt)
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.1 hev
      let x₁ := min b (x₀ + δ / 2)
      have hx₁_gt : x₀ < x₁ := lt_min hx₀_lt_b (by linarith)
      have hx₁_Icc : x₁ ∈ Set.Icc a b := ⟨hx₀_Ioo.1.le.trans hx₁_gt.le, min_le_left _ _⟩
      have hx₁_dist : x₁ ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx₁_gt)]
        linarith [min_le_right b (x₀ + δ / 2)]
      have hx₁_mem : x₁ ∈ S := ⟨hx₁_Icc, (hδ_prop hx₁_dist).le⟩
      exact hx₁_gt.not_ge (le_csSup hS_bdd hx₁_mem)
    have hderiv_le : deriv g x₀ ≤ 0 := by
      by_contra! hderiv_pos
      have htend : Tendsto (slope g x₀) (𝓝[≠] x₀) (𝓝 (deriv g x₀)) :=
        hasDerivAt_iff_tendsto_slope.1 (hg_diff x₀ hx₀_Ioo).hasDerivAt
      have hev1 : ∀ᶠ x in 𝓝[>] x₀, 0 < slope g x₀ x :=
        (htend.mono_left (nhdsGT_le_nhdsNE x₀)).eventually (Ioi_mem_nhds hderiv_pos)
      have hev2 : Set.Ioo x₀ b ∈ 𝓝[>] x₀ := Ioo_mem_nhdsGT hx₀_lt_b
      obtain ⟨x₁, hx₁_slope, hx₁_Ioo⟩ := (hev1.and hev2).exists
      have hx₁_sub : 0 < x₁ - x₀ := sub_pos.2 hx₁_Ioo.1
      rw [slope_def_field, div_pos_iff_of_pos_right hx₁_sub, sub_pos, hgx₀] at hx₁_slope
      have hx₁_Icc : x₁ ∈ Set.Icc a b := ⟨hx₀_Ioo.1.le.trans hx₁_Ioo.1.le, hx₁_Ioo.2.le⟩
      exact hx₁_Ioo.1.not_ge (le_csSup hS_bdd ⟨hx₁_Icc, hx₁_slope.le⟩)
    refine ⟨x₀, ?_, hgx₀⟩
    rcases hderiv_le.eq_or_lt with h0 | hlt
    · exact Or.inr ⟨hx₀_Ioo, h0⟩
    · exact Or.inl ⟨hx₀_Ioo, hlt⟩
  have hvol_zero : volume (Set.Ioo (g b) (g a)) = 0 := measure_mono_null hsub himg_union
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol_zero
  exact hgb.not_ge hvol_zero

/-- Two-sided one-dimensional mean-value bound for everywhere-differentiable functions under an
almost-everywhere norm bound on the derivative. -/
theorem abs_sub_le_mul_of_differentiableOn_of_ae_norm_deriv_le {a b C : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (hle : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ‖deriv f x‖ ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  have hpos : f b - f a ≤ C * (b - a) := by
    refine sub_le_mul_of_differentiableOn_of_ae_deriv_le hab hcont hdiff ?_
    filter_upwards [hle] with x hx
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hx)
  have hneg : -(f b - f a) ≤ C * (b - a) := by
    have hsub := sub_le_mul_of_differentiableOn_of_ae_deriv_le hab hcont.neg
      (fun x hx ↦ (hdiff x hx).neg) (by
        filter_upwards [hle] with x hx
        rw [deriv.neg]
        exact (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hx))
    simp only [Pi.neg_apply] at hsub
    linarith
  exact abs_le.2 ⟨by linarith, hpos⟩

/-- Local Lipschitz bound on an open ball contained in an open domain `Ω` for a real-valued
everywhere-differentiable function whose gradient has essential supremum norm at most `m`. -/
theorem lipschitzOnWith_ball_of_differentiableOn_of_ae_norm_gradient_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    {x : E} {r : ℝ} (hball : Metric.ball x r ⊆ Ω) {m : ℝ≥0}
    (hle : ∀ᵐ z ∂(volume.restrict Ω), ‖gradient f z‖ ≤ m) :
    LipschitzOnWith m f (Metric.ball x r) := by
  classical
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy z hz
  rcases eq_or_ne y z with rfl | hyz
  · simp
  let L : ℝ := ‖z - y‖
  have hL : 0 < L := norm_sub_pos_iff.2 hyz.symm
  let w : E := L⁻¹ • (z - y)
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_cancel₀ hL.ne']
  have hLw : L • w = z - y := by
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  let ε : ℝ := min (r - dist y x) (r - dist z x)
  have hε : 0 < ε := lt_min (sub_pos.2 (Metric.mem_ball.1 hy)) (sub_pos.2 (Metric.mem_ball.1 hz))
  have htube : ∀ (t : ℝ) (p : (ℝ ∙ w)ᗮ), t ∈ Set.Icc 0 L → ‖p‖ < ε →
      y + t • w + (p : E) ∈ Metric.ball x r := by
    intro t p ht hp
    have hts0 : 0 ≤ t / L := div_nonneg ht.1 hL.le
    have hts1 : t / L ≤ 1 := (div_le_one hL).2 ht.2
    have h1ts : 0 ≤ 1 - t / L := sub_nonneg.2 hts1
    have hdecomp : y + t • w - x = (1 - t / L) • (y - x) + (t / L) • (z - x) := by
      have htw : t • w = (t / L) • (z - y) := by
        rw [div_eq_mul_inv, mul_smul]
      rw [htw]
      module
    have hyx : ‖y - x‖ ≤ r - ε := by
      rw [← dist_eq_norm]
      linarith [min_le_left (r - dist y x) (r - dist z x)]
    have hzx : ‖z - x‖ ≤ r - ε := by
      rw [← dist_eq_norm]
      linarith [min_le_right (r - dist y x) (r - dist z x)]
    have hseg : ‖y + t • w - x‖ ≤ r - ε := by
      rw [hdecomp]
      calc ‖(1 - t / L) • (y - x) + (t / L) • (z - x)‖
        _ ≤ ‖(1 - t / L) • (y - x)‖ + ‖(t / L) • (z - x)‖ := norm_add_le _ _
        _ = (1 - t / L) * ‖y - x‖ + (t / L) * ‖z - x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1ts, Real.norm_of_nonneg hts0]
        _ ≤ (1 - t / L) * (r - ε) + (t / L) * (r - ε) := by gcongr
        _ = r - ε := by ring
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y + t • w + (p : E) - x‖
      _ = ‖(y + t • w - x) + (p : E)‖ := by abel_nf
      _ ≤ ‖y + t • w - x‖ + ‖(p : E)‖ := norm_add_le _ _
      _ = ‖y + t • w - x‖ + ‖p‖ := rfl
      _ < (r - ε) + ε := add_lt_add_of_le_of_lt hseg hp
      _ = r := sub_add_cancel r ε
  let Φ : (ℝ ∙ w)ᗮ × ℝ → E := fun q ↦ y + q.2 • w + (q.1 : E)
  have hΦ_eq : Φ = (fun v : E ↦ y + v) ∘ TauCeti.orthogonalLineEquiv w hw := by
    ext ⟨p', t'⟩
    simp only [Φ, Function.comp_apply, TauCeti.orthogonalLineEquiv_apply]
    abel
  have hΦ : MeasurePreserving Φ (volume.prod volume) volume := by
    rw [hΦ_eq]
    exact (measurePreserving_add_left volume y).comp
      (TauCeti.measurePreserving_orthogonalLineEquiv w hw)
  have hle_univ : ∀ᵐ v ∂volume, v ∈ Ω → ‖gradient f v‖ ≤ m :=
    (ae_restrict_iff' hΩ.measurableSet).1 hle
  have hle_prod : ∀ᵐ q ∂(volume.prod volume), Φ q ∈ Ω → ‖gradient f (Φ q)‖ ≤ m :=
    hΦ.quasiMeasurePreserving.ae hle_univ
  have hle_ae : ∀ᵐ p : (ℝ ∙ w)ᗮ ∂volume,
      ∀ᵐ t : ℝ ∂volume, y + t • w + (p : E) ∈ Ω → ‖gradient f (y + t • w + (p : E))‖ ≤ m :=
    Measure.ae_ae_of_ae_prod hle_prod
  let G : Set (ℝ ∙ w)ᗮ :=
    {p | ∀ᵐ t : ℝ ∂volume, y + t • w + (p : E) ∈ Ω → ‖gradient f (y + t • w + (p : E))‖ ≤ m}
  have hG_null : volume Gᶜ = 0 := ae_iff.1 hle_ae
  have hex_p : ∀ k : ℕ, ∃ p ∈ Metric.ball (0 : (ℝ ∙ w)ᗮ) (min ε (1 / (k + 1 : ℝ))), p ∈ G := by
    intro k
    have hrk : 0 < min ε (1 / (k + 1 : ℝ)) := lt_min hε (by positivity)
    have hpos : 0 < volume (Metric.ball (0 : (ℝ ∙ w)ᗮ) (min ε (1 / (k + 1 : ℝ)))) :=
      Metric.measure_ball_pos volume (0 : (ℝ ∙ w)ᗮ) hrk
    by_contra! hdisj
    have hsubG : Metric.ball (0 : (ℝ ∙ w)ᗮ) (min ε (1 / (k + 1 : ℝ))) ⊆ Gᶜ :=
      fun p hp ↦ hdisj p hp
    exact hpos.ne' (measure_mono_null hsubG hG_null)
  choose p hp_ball hp_G using hex_p
  have hp_tendsto : Tendsto p atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (mem_ball_zero_iff.1 (hp_ball k)).le.trans (min_le_right _ _)
  have hp_coe_tendsto : Tendsto (fun k ↦ (p k : E)) atTop (𝓝 0) :=
    continuous_subtype_val.continuousAt.tendsto.comp hp_tendsto
  have hbound_k : ∀ k : ℕ, |f (z + (p k : E)) - f (y + (p k : E))| ≤ (m : ℝ) * L := by
    intro k
    have hpk_eps : ‖p k‖ < ε := (mem_ball_zero_iff.1 (hp_ball k)).trans_le (min_le_left _ _)
    let φ : ℝ → ℝ := fun t ↦ f (y + t • w + (p k : E))
    have hφ_deriv : ∀ t ∈ Set.Icc 0 L,
        HasDerivAt φ ⟪gradient f (y + t • w + (p k : E)), w⟫ t := by
      intro t ht
      have hqΩ : y + t • w + (p k : E) ∈ Ω := hball (htube t (p k) ht hpk_eps)
      have hfg : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f (y + t • w + (p k : E))))
          (y + t • w + (p k : E)) :=
        (hf _ hqΩ).hasGradientAt.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • w + (p k : E)) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add y |>.add_const (p k : E)
      have hcomp : HasDerivAt φ
          ((InnerProductSpace.toDual ℝ E (gradient f (y + t • w + (p k : E)))) w) t :=
        hfg.comp_hasDerivAt t hline
      rwa [InnerProductSpace.toDual_apply_apply] at hcomp
    have hφ_cont : ContinuousOn φ (Set.Icc 0 L) := fun t ht ↦
      (hφ_deriv t ht).continuousAt.continuousWithinAt
    have hφ_diff : ∀ t ∈ Set.Ioo 0 L, DifferentiableAt ℝ φ t := fun t ht ↦
      (hφ_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt
    have hφ_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 L)), ‖deriv φ t‖ ≤ (m : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hp_G k] with t ht_ae ht_Icc
      have hqΩ : y + t • w + (p k : E) ∈ Ω := hball (htube t (p k) ht_Icc hpk_eps)
      rw [(hφ_deriv t ht_Icc).deriv, Real.norm_eq_abs]
      calc |⟪gradient f (y + t • w + (p k : E)), w⟫|
        _ ≤ ‖gradient f (y + t • w + (p k : E))‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ = ‖gradient f (y + t • w + (p k : E))‖ := by rw [hw, mul_one]
        _ ≤ m := ht_ae hqΩ
    have hmv := abs_sub_le_mul_of_differentiableOn_of_ae_norm_deriv_le hL.le hφ_cont hφ_diff hφ_ae
    have hφ0 : φ 0 = f (y + (p k : E)) := by simp [φ]
    have hφL : φ L = f (z + (p k : E)) := by
      simp only [φ, hLw]
      congr 1
      abel
    rwa [hφ0, hφL, sub_zero] at hmv
  have hyΩ : y ∈ Ω := hball hy
  have hzΩ : z ∈ Ω := hball hz
  have hlim_y : Tendsto (fun k ↦ f (y + (p k : E))) atTop (𝓝 (f y)) :=
    (hf y hyΩ).continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hp_coe_tendsto)
  have hlim_z : Tendsto (fun k ↦ f (z + (p k : E))) atTop (𝓝 (f z)) :=
    (hf z hzΩ).continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hp_coe_tendsto)
  have hlim_abs : Tendsto (fun k ↦ |f (z + (p k : E)) - f (y + (p k : E))|) atTop
      (𝓝 |f z - f y|) :=
    (hlim_z.sub hlim_y).abs
  have hle_abs : |f z - f y| ≤ (m : ℝ) * L :=
    le_of_tendsto hlim_abs (Eventually.of_forall hbound_k)
  rw [dist_comm y z, dist_comm (f y) (f z), dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  exact hle_abs

/-- On an open subset `Ω` of a finite-dimensional real inner product space, the pointwise supremum
of `‖gradient f x‖₊` over `Ω` equals its essential supremum with respect to `volume.restrict Ω`
whenever `f : E → ℝ` is differentiable at every point of `Ω`. -/
theorem iSup_norm_gradient_eq_essSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x) :
    ⨆ x : Ω, (‖gradient f x‖₊ : ℝ≥0∞) =
      essSup (fun x ↦ (‖gradient f x‖₊ : ℝ≥0∞)) (volume.restrict Ω) := by
  refine le_antisymm ?_ (essSup_le_of_ae_le _ ?_)
  · set S := essSup (fun x ↦ (‖gradient f x‖₊ : ℝ≥0∞)) (volume.restrict Ω)
    by_cases hS : S = ⊤
    · rw [hS]
      exact le_top
    lift S to ℝ≥0 using hS with m hm
    refine iSup_le fun x ↦ ?_
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm,
      ← (InnerProductSpace.toDual ℝ E).norm_map (gradient f x), toDual_gradient]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x x.2
    have hle : ∀ᵐ z ∂(volume.restrict Ω), ‖gradient f z‖ ≤ m := by
      filter_upwards [ENNReal.ae_le_essSup (fun z ↦ (‖gradient f z‖₊ : ℝ≥0∞))
        (μ := volume.restrict Ω)] with z hz
      change (‖gradient f z‖₊ : ℝ≥0∞) ≤ S at hz
      rw [← hm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at hz
      exact hz
    have hlip := lipschitzOnWith_ball_of_differentiableOn_of_ae_norm_gradient_le
      hΩ hf hball hle
    exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.ball_mem_nhds (x : E) hr) hlip
  · change ∀ᵐ x ∂(volume.restrict Ω),
      (‖gradient f x‖₊ : ℝ≥0∞) ≤ ⨆ y : Ω, (‖gradient f y‖₊ : ℝ≥0∞)
    rw [ae_restrict_iff' hΩ.measurableSet]
    exact ae_of_all _ fun x hx ↦ le_iSup (fun y : Ω ↦ (‖gradient f y‖₊ : ℝ≥0∞)) ⟨x, hx⟩

/-- Euclidean Hausdorff measure `μHE[Module.finrank ℝ E]` version of
`MeasureTheory.iSup_norm_gradient_eq_essSup`. -/
theorem iSup_norm_gradient_eq_essSup_euclideanHausdorffMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x) :
    ⨆ x : Ω, (‖gradient f x‖₊ : ℝ≥0∞) =
      essSup (fun x ↦ (‖gradient f x‖₊ : ℝ≥0∞))
        ((μHE[Module.finrank ℝ E] : Measure E).restrict Ω) := by
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact iSup_norm_gradient_eq_essSup hΩ hf

/-- Raw Hausdorff measure `μH[Module.finrank ℝ E]` version of
`MeasureTheory.iSup_norm_gradient_eq_essSup`. -/
theorem iSup_norm_gradient_eq_essSup_hausdorffMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x) :
    ⨆ x : Ω, (‖gradient f x‖₊ : ℝ≥0∞) =
      essSup (fun x ↦ (‖gradient f x‖₊ : ℝ≥0∞))
        ((μH[Module.finrank ℝ E] : Measure E).restrict Ω) := by
  have hE := iSup_norm_gradient_eq_essSup_euclideanHausdorffMeasure hΩ hf
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (Module.finrank ℝ E),
    Measure.restrict_smul,
    essSup_ennreal_smul_measure (EuclideanSpace.volume_ball_div_two_pow_ne_zero _)] at hE
  exact hE

/-- On an open subset `Ω ⊆ ℝ`, the pointwise supremum of `‖deriv f x‖₊` over `Ω` equals its
essential supremum with respect to `volume.restrict Ω` whenever `f : ℝ → ℝ` is differentiable at
every point of `Ω`. -/
theorem iSup_norm_deriv_eq_essSup {Ω : Set ℝ} (hΩ : IsOpen Ω) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x) :
    ⨆ x : Ω, (‖deriv f x‖₊ : ℝ≥0∞) =
      essSup (fun x ↦ (‖deriv f x‖₊ : ℝ≥0∞)) (volume.restrict Ω) := by
  simpa only [← gradient_eq_deriv'] using iSup_norm_gradient_eq_essSup hΩ hf

/-- One-dimensional Hausdorff measure `μH[1]` version of
`MeasureTheory.iSup_norm_deriv_eq_essSup`. -/
theorem iSup_norm_deriv_eq_essSup_hausdorffMeasure {Ω : Set ℝ} (hΩ : IsOpen Ω) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x) :
    ⨆ x : Ω, (‖deriv f x‖₊ : ℝ≥0∞) =
      essSup (fun x ↦ (‖deriv f x‖₊ : ℝ≥0∞)) ((μH[1] : Measure ℝ).restrict Ω) := by
  rw [hausdorffMeasure_real]
  exact iSup_norm_deriv_eq_essSup hΩ hf

end MeasureTheory

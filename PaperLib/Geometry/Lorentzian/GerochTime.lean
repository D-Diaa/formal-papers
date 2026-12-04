/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.CausalPushUp
public import PaperLib.Geometry.Lorentzian.TimeFunction
import PaperLib.Geometry.Lorentzian.FutureTimelikeExtension
import PaperLib.Geometry.Lorentzian.LimitCurve
import PaperLib.Geometry.Lorentzian.UnitSpeedCurve
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Geroch's Volume Cauchy Time Function and Causal Slab Compactness

This module constructs Geroch's continuous Cauchy time function on any Lipschitz globally
hyperbolic Lorentzian manifold `(X, g, τ)` and proves compactness of causal past/future
intersections with time slabs:

* **Time-reversal of Cauchy time functions**:
  `Lorentzian.isCauchyTimeFunction_neg_reverse` shows that if `τ₀` is a Cauchy time function for
  `τ`, then `-τ₀` is a Cauchy time function for `Lorentzian.reverseTimeOrientation τ`.
* **Geroch's volume Cauchy time function**:
  `Lorentzian.exists_isCauchyTimeFunction_of_isLipGloballyHyperbolic` covers `(X, g, τ)` by
  countably many `Lorentzian.FlatConeChart` cylinders, forms the normalized convergent series of
  coordinate Lebesgue volumes of `J^-(p)` and `J^+(p)`, proves that `J^∓(p) \ I^∓(p)` meets every
  vertical coordinate fiber in at most one point (hence has Lebesgue measure zero by Tonelli's
  theorem), deduces continuity of `p ↦ V(J^∓(p))` by dominated convergence on indicator functions,
  strict monotonicity along nontrivial causal pairs, and divergence `τ₀(γ(t)) → ±∞` along every
  inextendible locally Lipschitz future-causal curve `γ`.
* **Causal slab compactness**:
  `Lorentzian.isCompact_lipCausalFuture_inter_le_of_isCauchyTimeFunction` and
  `Lorentzian.isCompact_lipCausalPast_inter_ge_of_isCauchyTimeFunction` prove that for any compact
  `K ⊆ X` and `a, b : ℝ`, `{y | ∃ x ∈ K, LipCausalLe τ x y} ∩ {y | τ₀ y ≤ b}` and
  `{x | ∃ y ∈ K, LipCausalLe τ x y} ∩ {x | a ≤ τ₀ x}` are compact.
* **Non-vacuity witness**: `Lorentzian.gerochTime_minkowski2_witness` on `2`-dimensional Minkowski
  spacetime.

## Main declarations

* `Lorentzian.isCauchyTimeFunction_neg_reverse`
* `Lorentzian.exists_isCauchyTimeFunction_of_isLipGloballyHyperbolic`
* `Lorentzian.isClosed_lipCausalFuture_of_isCompact`
* `Lorentzian.isCompact_lipCausalFuture_inter_le_of_isCauchyTimeFunction`
* `Lorentzian.isCompact_lipCausalPast_inter_ge_of_isCauchyTimeFunction`
* `Lorentzian.gerochTime_minkowski2_witness`

## References

* R. Geroch, *Domain of dependence*, J. Math. Phys. **11** (1970), 437--449.
* S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Proposition 6.6.8.
* A. N. Bernal and M. Sánchez, *Smoothness of time functions and the metric splitting of globally
  hyperbolic spacetimes*, Commun. Math. Phys. **257** (2005), 43--50.
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Lorentzian

private theorem lipschitzOnWith_one_union_set {Y : Type*} [PseudoMetricSpace Y]
    {f : ℝ → Y} {s₁ s₂ : Set ℝ} {b : ℝ} (hb₁ : b ∈ s₁) (hb₂ : b ∈ s₂)
    (hs₁ : ∀ x ∈ s₁, x ≤ b) (hs₂ : ∀ y ∈ s₂, b ≤ y)
    (h₁ : LipschitzOnWith 1 f s₁) (h₂ : LipschitzOnWith 1 f s₂) :
    LipschitzOnWith 1 f (s₁ ∪ s₂) := by
  have hcross : ∀ {u v : ℝ}, u ∈ s₁ → v ∈ s₂ → edist (f u) (f v) ≤ 1 * edist u v :=
    fun {u v} hu hv ↦ by
      have htri := (edist_triangle (f u) (f b) (f v)).trans (add_le_add (h₁ hu hb₁) (h₂ hb₂ hv))
      simp only [ENNReal.coe_one, one_mul, edist_dist] at htri ⊢
      rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg] at htri
      refine htri.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (hs₁ u hu)), abs_of_nonpos (sub_nonpos.mpr (hs₂ v hv)),
        abs_of_nonpos (sub_nonpos.mpr ((hs₁ u hu).trans (hs₂ v hv)))]
      ring
  rintro x (hx | hx) y (hy | hy)
  · exact h₁ hx hy
  · exact hcross hx hy
  · rw [edist_comm (f x) (f y), edist_comm x y]; exact hcross hy hx
  · exact h₂ hx hy

section GeneralManifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-! ### 1. Time-Reversal of Inextendible Curves and Cauchy Time Functions -/

omit [FiniteDimensional ℝ E] in
/-- Reversing parameter `t ↦ -t` turns an inextendible future-causal curve for
`reverseTimeOrientation τ` into an inextendible future-causal curve for `τ`. -/
theorem isInextendibleLipFutureCausalCurve_of_reverse
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} (hγ : IsInextendibleLipFutureCausalCurve (reverseTimeOrientation τ) γ) :
    IsInextendibleLipFutureCausalCurve τ (fun t ↦ γ (-t)) := by
  obtain ⟨hseg, htop, hbot⟩ := (isInextendibleLipFutureCausalCurve_iff _ _).mp hγ
  rw [isInextendibleLipFutureCausalCurve_iff]
  refine ⟨fun a b hab ↦ ?_, fun ⟨w, hw⟩ ↦ hbot ⟨w, ?_⟩, fun ⟨w, hw⟩ ↦ htop ⟨w, ?_⟩⟩
  · have h1 : IsLipPastCausalCurveOn τ γ (-b) (-a) := by
      obtain ⟨hlt, hloc, hae⟩ :=
        (isLipFutureCausalCurveOn_iff _ _ _ _).mp (hseg (-b) (-a) (neg_lt_neg hab))
      exact (isLipPastCausalCurveOn_iff _ _ _ _).mpr ⟨hlt, hloc,
        hae.mono fun s ⟨hmd, hfc⟩ ↦ ⟨hmd, (isFutureCausalVector_reverse_iff τ _ _).mp hfc⟩⟩
    simpa only [sub_neg_eq_add, zero_add, zero_sub] using h1.comp_sub_left 0
  · simpa only [Function.comp_def, neg_neg] using hw.comp tendsto_neg_atBot_atTop
  · simpa only [Function.comp_def, neg_neg] using hw.comp tendsto_neg_atTop_atBot

omit [FiniteDimensional ℝ E] in
/-- If `τ₀` is a Cauchy time function for `τ`, then `-τ₀` is a Cauchy time function for
`reverseTimeOrientation τ`. -/
theorem isCauchyTimeFunction_neg_reverse
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {τ₀ : X → ℝ} (hτ₀ : IsCauchyTimeFunction τ τ₀) :
    IsCauchyTimeFunction (reverseTimeOrientation τ) (fun x ↦ -τ₀ x) := by
  have htf : IsTimeFunction (reverseTimeOrientation τ) (fun x ↦ -τ₀ x) :=
    (isTimeFunction_iff _ _).mpr ⟨hτ₀.isTimeFunction.continuous.neg,
      fun p q hpq hne ↦ neg_lt_neg <|
        hτ₀.isTimeFunction.lt_of_lipCausalLe_ne
          ((lipCausalLe_reverse_iff τ p q).mp hpq) hne.symm⟩
  rw [isCauchyTimeFunction_iff_tendsto htf]
  intro γ hγ
  obtain ⟨htop, hbot⟩ := (isCauchyTimeFunction_iff_tendsto hτ₀.isTimeFunction).mp hτ₀
    (fun s ↦ γ (-s)) (isInextendibleLipFutureCausalCurve_of_reverse hγ)
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun t : ℝ ↦ τ₀ (γ t)) atTop atBot :=
      (hbot.comp tendsto_neg_atTop_atBot).congr fun t ↦ by simp
    exact tendsto_neg_atBot_atTop.comp h1
  · have h1 : Tendsto (fun t : ℝ ↦ τ₀ (γ t)) atBot atTop :=
      (htop.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp
    exact tendsto_neg_atTop_atBot.comp h1

/-! ### 2. Geroch's Volume Cauchy Time Function -/

/-- In a `FlatConeChart` with inner cone slope `1 / 2`, the past horismos
`{x | LipCausalLe τ x p} \ {x | ChronoLt τ x p}` has zero Lebesgue measure in the half-radius
coordinate cylinder. -/
private theorem volume_pastHorismos_eq_zero [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (hclosed_rel : IsClosed {q : X × X | LipCausalLe τ q.1 q.2})
    {x₀ : X} (C : FlatConeChart I n g τ x₀ (1 / 2) 2) (p : X) :
    let W : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      Metric.ball 0 (2 * C.r₀) ×ˢ Ioo (-2 * C.r₀) (2 * C.r₀)
    volume (W ∩ C.invCoord ⁻¹' ({x : X | LipCausalLe τ x p} \ {x : X | ChronoLt τ x p})) = 0 := by
  intro W
  have hW_open : IsOpen W := isOpen_ball.prod isOpen_Ioo
  have hW_sub4 : W ⊆ Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀) := fun z hz ↦ by
    refine ⟨Metric.ball_subset_ball (by linarith [C.r₀_pos]) hz.1, ?_, ?_⟩
    · linarith [hz.2.1, C.r₀_pos]
    · linarith [hz.2.2, C.r₀_pos]
  have hW_sub_cl : W ⊆ Metric.closedBall 0 (4 * C.r₀) ×ˢ Icc (-4 * C.r₀) (4 * C.r₀) :=
    fun z hz ↦ ⟨Metric.ball_subset_closedBall (hW_sub4 hz).1, Ioo_subset_Icc_self (hW_sub4 hz).2⟩
  have hcont_inv : ContinuousOn C.invCoord W :=
    C.contMDiffOn_invCoord.continuousOn.mono hW_sub_cl
  have hJ_closed : IsClosed {x : X | LipCausalLe τ x p} :=
    hclosed_rel.preimage (continuous_id.prodMk continuous_const)
  have hI_open : IsOpen {x : X | ChronoLt τ x p} := isOpen_chronoPast hg τ p
  set B : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    W ∩ C.invCoord ⁻¹' ({x : X | LipCausalLe τ x p} \ {x : X | ChronoLt τ x p})
  have hB_eq : B =
      (W \ (W ∩ C.invCoord ⁻¹' {x : X | LipCausalLe τ x p}ᶜ)) \
        (W ∩ C.invCoord ⁻¹' {x : X | ChronoLt τ x p}) := by
    ext z
    simp only [B, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff]
    tauto
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact (hW_open.measurableSet.diff
      (hcont_inv.isOpen_inter_preimage hW_open hJ_closed.isOpen_compl).measurableSet).diff
      (hcont_inv.isOpen_inter_preimage hW_open hI_open).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hB_meas]
  have hfiber : ∀ u : EuclideanSpace ℝ (Fin n), volume (Prod.mk u ⁻¹' B) = 0 := fun u ↦ by
    refine Set.Subsingleton.measure_zero (fun t₁ ht₁ t₂ ht₂ ↦ ?_) volume
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ ht₂ t₁ ht₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hch : ChronoLt τ (C.invCoord (u, t₁)) (C.invCoord (u, t₂)) :=
      C.chronoLt_of_mem_cone (hW_sub4 ht₁.1) (hW_sub4 ht₂.1) hlt
        (by simp [sub_self]; linarith)
    exact ht₁.2.2 (hch.trans_lipCausalLe hg ht₂.2.1)
  simp [hfiber]

/-- Dual version: in a `FlatConeChart` with inner cone slope `1 / 2`, the future horismos
`{y | LipCausalLe τ p y} \ {y | ChronoLt τ p y}` has zero Lebesgue measure in the half-radius
coordinate cylinder. -/
private theorem volume_futureHorismos_eq_zero [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (hclosed_rel : IsClosed {q : X × X | LipCausalLe τ q.1 q.2})
    {x₀ : X} (C : FlatConeChart I n g τ x₀ (1 / 2) 2) (p : X) :
    let W : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      Metric.ball 0 (2 * C.r₀) ×ˢ Ioo (-2 * C.r₀) (2 * C.r₀)
    volume (W ∩ C.invCoord ⁻¹' ({y : X | LipCausalLe τ p y} \ {y : X | ChronoLt τ p y})) = 0 := by
  intro W
  have hW_open : IsOpen W := isOpen_ball.prod isOpen_Ioo
  have hW_sub4 : W ⊆ Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀) := fun z hz ↦ by
    refine ⟨Metric.ball_subset_ball (by linarith [C.r₀_pos]) hz.1, ?_, ?_⟩
    · linarith [hz.2.1, C.r₀_pos]
    · linarith [hz.2.2, C.r₀_pos]
  have hW_sub_cl : W ⊆ Metric.closedBall 0 (4 * C.r₀) ×ˢ Icc (-4 * C.r₀) (4 * C.r₀) :=
    fun z hz ↦ ⟨Metric.ball_subset_closedBall (hW_sub4 hz).1, Ioo_subset_Icc_self (hW_sub4 hz).2⟩
  have hcont_inv : ContinuousOn C.invCoord W :=
    C.contMDiffOn_invCoord.continuousOn.mono hW_sub_cl
  have hJ_closed : IsClosed {y : X | LipCausalLe τ p y} :=
    hclosed_rel.preimage (continuous_const.prodMk continuous_id)
  have hI_open : IsOpen {y : X | ChronoLt τ p y} := isOpen_chronoFuture hg τ p
  set B : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    W ∩ C.invCoord ⁻¹' ({y : X | LipCausalLe τ p y} \ {y : X | ChronoLt τ p y})
  have hB_eq : B =
      (W \ (W ∩ C.invCoord ⁻¹' {y : X | LipCausalLe τ p y}ᶜ)) \
        (W ∩ C.invCoord ⁻¹' {y : X | ChronoLt τ p y}) := by
    ext z
    simp only [B, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff]
    tauto
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact (hW_open.measurableSet.diff
      (hcont_inv.isOpen_inter_preimage hW_open hJ_closed.isOpen_compl).measurableSet).diff
      (hcont_inv.isOpen_inter_preimage hW_open hI_open).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hB_meas]
  have hfiber : ∀ u : EuclideanSpace ℝ (Fin n), volume (Prod.mk u ⁻¹' B) = 0 := fun u ↦ by
    refine Set.Subsingleton.measure_zero (fun t₁ ht₁ t₂ ht₂ ↦ ?_) volume
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ ht₂ t₁ ht₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hch : ChronoLt τ (C.invCoord (u, t₁)) (C.invCoord (u, t₂)) :=
      C.chronoLt_of_mem_cone (hW_sub4 ht₁.1) (hW_sub4 ht₂.1) hlt
        (by simp [sub_self]; linarith)
    exact ht₂.2.2 (LipCausalLe.trans_chronoLt hg ht₁.2.1 hch)
  simp [hfiber]

/-- Sequential continuity of the Lebesgue volume of `W ∩ C.invCoord ⁻¹' J^-(p)` via dominated
convergence on indicator functions and horismos nullity. -/
private theorem tendsto_volume_past_of_tendsto [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (hclosed_rel : IsClosed {q : X × X | LipCausalLe τ q.1 q.2})
    {x₀ : X} (C : FlatConeChart I n g τ x₀ (1 / 2) 2)
    {p_seq : ℕ → X} {p : X} (hp : Tendsto p_seq atTop (𝓝 p)) :
    let W : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      Metric.ball 0 (2 * C.r₀) ×ˢ Ioo (-2 * C.r₀) (2 * C.r₀)
    Tendsto (fun m ↦ (volume (W ∩ C.invCoord ⁻¹' {x : X | LipCausalLe τ x (p_seq m)})).toReal)
      atTop (𝓝 (volume (W ∩ C.invCoord ⁻¹' {x : X | LipCausalLe τ x p})).toReal) := by
  intro W
  have hW_open : IsOpen W := isOpen_ball.prod isOpen_Ioo
  have hW_sub_cl : W ⊆ Metric.closedBall 0 (4 * C.r₀) ×ˢ Icc (-4 * C.r₀) (4 * C.r₀) := fun z hz ↦
    ⟨Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [C.r₀_pos]) hz.1),
      ⟨by linarith [hz.2.1, C.r₀_pos], by linarith [hz.2.2, C.r₀_pos]⟩⟩
  have hcont_inv : ContinuousOn C.invCoord W :=
    C.contMDiffOn_invCoord.continuousOn.mono hW_sub_cl
  have hW_lt_top : volume W < ⊤ :=
    (measure_mono hW_sub_cl).trans_lt
      ((isCompact_closedBall _ _).prod isCompact_Icc).measure_lt_top
  let μ : Measure (EuclideanSpace ℝ (Fin n) × ℝ) := volume.restrict W
  have _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hW_lt_top⟩
  let A_set : X → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun q ↦ W ∩ C.invCoord ⁻¹' {x : X | LipCausalLe τ x q}
  have hA_meas : ∀ q : X, MeasurableSet (A_set q) := fun q ↦ by
    have hJq : IsClosed {x : X | LipCausalLe τ x q} :=
      hclosed_rel.preimage (continuous_id.prodMk continuous_const)
    have heq : A_set q = W \ (W ∩ C.invCoord ⁻¹' {x : X | LipCausalLe τ x q}ᶜ) := by
      ext z; simp only [A_set, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff]; tauto
    rw [heq]
    exact hW_open.measurableSet.diff
      (hcont_inv.isOpen_inter_preimage hW_open hJq.isOpen_compl).measurableSet
  let one_fn : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := 1
  have hint_eq : ∀ q : X,
      ∫ z, (A_set q).indicator one_fn z ∂μ = (volume (A_set q)).toReal := fun q ↦ by
    rw [integral_indicator_one (hA_meas q), Measure.real_def, Measure.restrict_apply (hA_meas q),
      inter_eq_self_of_subset_left inter_subset_left]
  change Tendsto (fun m ↦ (volume (A_set (p_seq m))).toReal) atTop (𝓝 (volume (A_set p)).toReal)
  simp_rw [← hint_eq]
  set B : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    W ∩ C.invCoord ⁻¹' ({x : X | LipCausalLe τ x p} \ {x : X | ChronoLt τ x p})
  have hμB : μ B = 0 := by
    rw [Measure.restrict_apply' hW_open.measurableSet,
      inter_eq_self_of_subset_left inter_subset_left]
    exact volume_pastHorismos_eq_zero hg τ hclosed_rel C p
  have hae_notB : ∀ᵐ z ∂μ, z ∉ B := ae_iff.mpr (by simpa using hμB)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ (measurable_const.indicator (hA_meas (p_seq m))).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun m ↦ Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ A_set (p_seq m)
      · simp [indicator_of_mem hz, one_fn]
      · simp [indicator_of_notMem hz])
    (hae_notB.mono fun z hzB ↦ ?_)
  by_cases hzW : z ∈ W
  · by_cases hzJ : LipCausalLe τ (C.invCoord z) p
    · have hzI : ChronoLt τ (C.invCoord z) p :=
        by_contra fun hnI ↦ hzB ⟨hzW, hzJ, hnI⟩
      have hev_in : ∀ᶠ m in atTop, z ∈ A_set (p_seq m) := by
        filter_upwards [hp.eventually
          ((isOpen_chronoFuture hg τ (C.invCoord z)).mem_nhds hzI)] with m hm
        exact ⟨hzW, hm.lipCausalLe⟩
      have hzAp : z ∈ A_set p := ⟨hzW, hzJ⟩
      simp only [hzAp, indicator_of_mem]
      exact tendsto_const_nhds.congr' (hev_in.mono fun m hm ↦ (indicator_of_mem hm _).symm)
    · have hev_out : ∀ᶠ m in atTop, z ∉ A_set (p_seq m) := by
        have hpair : Tendsto (fun m ↦ (C.invCoord z, p_seq m)) atTop (𝓝 (C.invCoord z, p)) :=
          tendsto_const_nhds.prodMk_nhds hp
        filter_upwards [hpair.eventually (hclosed_rel.isOpen_compl.mem_nhds hzJ)] with m hm hmem
        exact hm hmem.2
      have hzAp : z ∉ A_set p := fun hm ↦ hzJ hm.2
      simp only [hzAp, not_false_eq_true, indicator_of_notMem]
      exact tendsto_const_nhds.congr' (hev_out.mono fun m hm ↦ (indicator_of_notMem hm _).symm)
  · have h1 : ∀ m, (A_set (p_seq m)).indicator one_fn z = 0 := fun m ↦
      indicator_of_notMem (fun (hm : z ∈ A_set (p_seq m)) ↦ hzW hm.1) _
    have h2 : (A_set p).indicator one_fn z = 0 :=
      indicator_of_notMem (fun (hm : z ∈ A_set p) ↦ hzW hm.1) _
    simp only [h1, h2, tendsto_const_nhds]

/-- **Geroch's volume Cauchy time function**: every Lipschitz globally hyperbolic Lorentzian
manifold `(X, g, τ)` admits a continuous Cauchy time function `τ₀ : X → ℝ`. -/
theorem exists_isCauchyTimeFunction_of_isLipGloballyHyperbolic
    [T2Space X] [SecondCountableTopology X] [I.Boundaryless]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) :
    ∃ τ₀ : X → ℝ, IsCauchyTimeFunction τ τ₀ := by
  by_cases hne_X : Nonempty X
  · have _ : Nonempty X := hne_X
    obtain ⟨hg, hcausal, hcomp_seg⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
    have hclosed_rel : IsClosed {q : X × X | LipCausalLe τ q.1 q.2} :=
      isClosed_lipCausalLe_of_compact_segments hg hcomp_seg
    have hchart_ex : ∀ x : X, ∃ C : FlatConeChart I n g τ x (1 / 2) 2, True := fun x ↦
      ⟨(exists_flatConeChart hg τ x (by norm_num) (by norm_num) (by norm_num)).choose, trivial⟩
    choose C_at _ using hchart_ex
    let W_at : ∀ x : X, Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      fun x ↦ Metric.ball 0 (2 * (C_at x).r₀) ×ˢ Ioo (-2 * (C_at x).r₀) (2 * (C_at x).r₀)
    let U_at : X → Set X := fun x ↦ (C_at x).dom ∩ (C_at x).coord ⁻¹' W_at x
    have hU_open : ∀ x : X, IsOpen (U_at x) := fun x ↦
      (C_at x).contMDiffOn_coord.continuousOn.isOpen_inter_preimage (C_at x).isOpen_dom
        (isOpen_ball.prod isOpen_Ioo)
    have hx_mem : ∀ x : X, x ∈ U_at x := fun x ↦
      ⟨(C_at x).mem_dom_self, by
        rw [mem_preimage, (C_at x).coord_self]
        exact ⟨Metric.mem_ball_self (by linarith [(C_at x).r₀_pos]),
          by linarith [(C_at x).r₀_pos], by linarith [(C_at x).r₀_pos]⟩⟩
    obtain ⟨t_set, ht_cnt, ht_cov⟩ :=
      LindelofSpace.elim_nhds_subcover U_at fun x ↦ (hU_open x).mem_nhds (hx_mem x)
    have ht_ne : t_set.Nonempty := by
      obtain ⟨x₀⟩ := hne_X
      have hx₀ : x₀ ∈ ⋃ x ∈ t_set, U_at x := ht_cov.symm ▸ mem_univ x₀
      obtain ⟨x, hx, -⟩ := mem_iUnion₂.mp hx₀
      exact ⟨x, hx⟩
    obtain ⟨pts, rfl⟩ := ht_cnt.exists_eq_range ht_ne
    let C : ∀ k : ℕ, FlatConeChart I n g τ (pts k) (1 / 2) 2 := fun k ↦ C_at (pts k)
    let W : ℕ → Set (EuclideanSpace ℝ (Fin n) × ℝ) := fun k ↦ W_at (pts k)
    have hU_cover : ∀ y : X, ∃ k : ℕ, y ∈ U_at (pts k) := fun y ↦ by
      have hy : y ∈ ⋃ x ∈ range pts, U_at x := ht_cov.symm ▸ mem_univ y
      obtain ⟨_, ⟨k, rfl⟩, hyk⟩ := mem_iUnion₂.mp hy
      exact ⟨k, hyk⟩
    have hW_open : ∀ k, IsOpen (W k) := fun _ ↦ isOpen_ball.prod isOpen_Ioo
    have hW_pos : ∀ k, 0 < volume (W k) := fun k ↦
      (hW_open k).measure_pos volume ⟨(0, 0), Metric.mem_ball_self (by linarith [(C k).r₀_pos]),
        by linarith [(C k).r₀_pos], by linarith [(C k).r₀_pos]⟩
    have hW_lt_top : ∀ k, volume (W k) < ⊤ := fun k ↦ by
      have hsub : W k ⊆
          Metric.closedBall 0 (2 * (C k).r₀) ×ˢ Icc (-2 * (C k).r₀) (2 * (C k).r₀) :=
        fun _ hz ↦ ⟨Metric.ball_subset_closedBall hz.1, Ioo_subset_Icc_self hz.2⟩
      exact (measure_mono hsub).trans_lt
        ((isCompact_closedBall _ _).prod isCompact_Icc).measure_lt_top
    let c_vol : ℕ → ℝ := fun k ↦ (volume (W k)).toReal
    have hc_pos : ∀ k, 0 < c_vol k := fun k ↦
      ENNReal.toReal_pos (hW_pos k).ne' (hW_lt_top k).ne
    let wt : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    have hwt_pos : ∀ k, 0 < wt k := fun _ ↦ by positivity
    have hwt_sum : Summable wt := by
      have hs : (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) = wt := by
        ext k; dsimp [wt]; ring
      rw [← hs]
      exact summable_geometric_two.mul_left (1 / 2)
    let term : ℕ → Set X → ℝ := fun k S ↦
      wt k * ((volume (W k ∩ (C k).invCoord ⁻¹' S)).toReal / c_vol k)
    let vol : Set X → ℝ := fun S ↦ ∑' k : ℕ, term k S
    have hterm_nonneg : ∀ k S, 0 ≤ term k S := fun k _ ↦
      mul_nonneg (hwt_pos k).le (div_nonneg ENNReal.toReal_nonneg (hc_pos k).le)
    have hterm_le : ∀ k S, term k S ≤ wt k := fun k S ↦ by
      have hle : (volume (W k ∩ (C k).invCoord ⁻¹' S)).toReal ≤ c_vol k :=
        ENNReal.toReal_mono (hW_lt_top k).ne (measure_mono inter_subset_left)
      exact mul_le_of_le_one_right (hwt_pos k).le (div_le_one_of_le₀ hle (hc_pos k).le)
    have hterm_sum : ∀ S, Summable (fun k ↦ term k S) := fun S ↦
      Summable.of_nonneg_of_le (fun k ↦ hterm_nonneg k S) (fun k ↦ hterm_le k S) hwt_sum
    have hterm_mono : ∀ k {S₁ S₂ : Set X}, S₁ ⊆ S₂ → term k S₁ ≤ term k S₂ :=
      fun k {_ _} hsub ↦ by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (hc_pos k).le)
          (hwt_pos k).le
        exact ENNReal.toReal_mono ((measure_mono inter_subset_left).trans_lt (hW_lt_top k)).ne
          (measure_mono (inter_subset_inter_right _ (preimage_mono hsub)))
    have hvol_mono : ∀ {S₁ S₂ : Set X}, S₁ ⊆ S₂ → vol S₁ ≤ vol S₂ := fun hsub ↦
      (hterm_sum _).tsum_le_tsum (fun k ↦ hterm_mono k hsub) (hterm_sum _)
    have hcont_W : ∀ k, ContinuousOn (C k).invCoord (W k) := fun k ↦
      (C k).contMDiffOn_invCoord.continuousOn.mono fun z hz ↦
        ⟨Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith [(C k).r₀_pos]) hz.1),
          ⟨by linarith [hz.2.1, (C k).r₀_pos], by linarith [hz.2.2, (C k).r₀_pos]⟩⟩
    have hvol_strict : ∀ {F₁ F₂ O : Set X}, IsClosed F₁ → F₁ ⊆ F₂ → IsOpen O → O.Nonempty →
        O ⊆ F₂ \ F₁ → vol F₁ < vol F₂ :=
      fun {F₁ F₂ O} hF₁ hsub hO ⟨y, hyO⟩ hO_diff ↦ by
        obtain ⟨k₀, hyU⟩ := hU_cover y
        set z₀ := (C k₀).coord y
        have hz₀_W : z₀ ∈ W k₀ := hyU.2
        have hinv_z₀ : (C k₀).invCoord z₀ = y := (C k₀).left_inv y hyU.1
        let AO : Set (EuclideanSpace ℝ (Fin n) × ℝ) := W k₀ ∩ (C k₀).invCoord ⁻¹' O
        let A₁ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := W k₀ ∩ (C k₀).invCoord ⁻¹' F₁
        let A₂ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := W k₀ ∩ (C k₀).invCoord ⁻¹' F₂
        have hAO_open : IsOpen AO :=
          (hcont_W k₀).isOpen_inter_preimage (hW_open k₀) hO
        have hAO_pos : 0 < volume AO :=
          hAO_open.measure_pos volume ⟨z₀, hz₀_W, by rw [mem_preimage, hinv_z₀]; exact hyO⟩
        have hA₁_meas : MeasurableSet A₁ := by
          have heq : A₁ = W k₀ \ (W k₀ ∩ (C k₀).invCoord ⁻¹' F₁ᶜ) := by
            ext z; simp only [A₁, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff]; tauto
          rw [heq]
          exact (hW_open k₀).measurableSet.diff
            ((hcont_W k₀).isOpen_inter_preimage (hW_open k₀) hF₁.isOpen_compl).measurableSet
        have hdisj : Disjoint A₁ AO := disjoint_left.mpr fun z hz₁ hzO ↦
          (hO_diff hzO.2).2 hz₁.2
        have hunion_sub : A₁ ∪ AO ⊆ A₂ := union_subset
          (inter_subset_inter_right _ (preimage_mono hsub))
          (inter_subset_inter_right _ (preimage_mono fun _ hz ↦ (hO_diff hz).1))
        have hA₂_lt_top : volume A₂ < ⊤ :=
          (measure_mono inter_subset_left).trans_lt (hW_lt_top k₀)
        have hA₁_lt_top : volume A₁ < ⊤ := (measure_mono (subset_union_left.trans hunion_sub)
          ).trans_lt hA₂_lt_top
        have hAO_lt_top : volume AO < ⊤ := (measure_mono (subset_union_right.trans hunion_sub)
          ).trans_lt hA₂_lt_top
        have hsum_le : volume A₁ + volume AO ≤ volume A₂ := by
          rw [← measure_union hdisj hAO_open.measurableSet]
          exact measure_mono hunion_sub
        have hreal_lt : (volume A₁).toReal < (volume A₂).toReal := by
          have hle := ENNReal.toReal_mono hA₂_lt_top.ne hsum_le
          rw [ENNReal.toReal_add hA₁_lt_top.ne hAO_lt_top.ne] at hle
          have hpos_O : 0 < (volume AO).toReal :=
            ENNReal.toReal_pos hAO_pos.ne' hAO_lt_top.ne
          linarith
        have hk₀_lt : term k₀ F₁ < term k₀ F₂ :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hreal_lt (hc_pos k₀)) (hwt_pos k₀)
        exact Summable.tsum_lt_tsum_of_nonneg (fun k ↦ hterm_nonneg k F₁)
          (fun k ↦ hterm_mono k hsub) hk₀_lt (hterm_sum F₂)
    have hvol_pos_open : ∀ {O : Set X}, IsOpen O → O.Nonempty → 0 < vol O :=
      fun {O} hO hne_O ↦ by
        have h0 : vol ∅ = 0 := by
          simp only [vol, term, preimage_empty, inter_empty, measure_empty, ENNReal.toReal_zero,
             zero_div, mul_zero, tsum_zero]
        rw [← h0]
        exact hvol_strict isClosed_empty (empty_subset O) hO hne_O (by simp)
    -- Past and future volume functions:
    let V_past : X → ℝ := fun p ↦ vol {x : X | LipCausalLe τ x p}
    let V_fut : X → ℝ := fun p ↦ vol {y : X | LipCausalLe τ p y}
    have hV_past_pos : ∀ p : X, 0 < V_past p := fun p ↦ by
      obtain ⟨s, hs, -⟩ := exists_chronoLt_past_seq hg τ p
      exact (hvol_pos_open (isOpen_chronoPast hg τ p) ⟨s 0, hs 0⟩).trans_le
        (hvol_mono fun _ hx ↦ hx.lipCausalLe)
    have hV_fut_pos : ∀ p : X, 0 < V_fut p := fun p ↦ by
      obtain ⟨s, hs, -⟩ := exists_chronoLt_future_seq hg τ p
      exact (hvol_pos_open (isOpen_chronoFuture hg τ p) ⟨s 0, hs 0⟩).trans_le
        (hvol_mono fun _ hy ↦ hy.lipCausalLe)
    have hV_past_cont : Continuous V_past := by
      rw [continuous_iff_seqContinuous]
      intro p_seq p hp
      refine tendsto_tsum_of_dominated_convergence hwt_sum (fun k ↦ ?_)
        (Eventually.of_forall fun m k ↦ by
          rw [Real.norm_of_nonneg (hterm_nonneg k _)]
          exact hterm_le k _)
      exact ((tendsto_volume_past_of_tendsto hg τ hclosed_rel (C k) hp).div_const
        (c_vol k)).const_mul (wt k)
    have hV_fut_cont : Continuous V_fut := by
      rw [continuous_iff_seqContinuous]
      intro p_seq p hp
      refine tendsto_tsum_of_dominated_convergence hwt_sum (fun k ↦ ?_)
        (Eventually.of_forall fun m k ↦ by
          rw [Real.norm_of_nonneg (hterm_nonneg k _)]
          exact hterm_le k _)
      let μ : Measure (EuclideanSpace ℝ (Fin n) × ℝ) := volume.restrict (W k)
      have _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hW_lt_top k⟩
      let A_set : X → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
        fun q ↦ W k ∩ (C k).invCoord ⁻¹' {y : X | LipCausalLe τ q y}
      have hA_meas : ∀ q : X, MeasurableSet (A_set q) := fun q ↦ by
        have hJq : IsClosed {y : X | LipCausalLe τ q y} :=
          hclosed_rel.preimage (continuous_const.prodMk continuous_id)
        have heq : A_set q = W k \ (W k ∩ (C k).invCoord ⁻¹' {y : X | LipCausalLe τ q y}ᶜ) := by
          ext z; simp only [A_set, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff]; tauto
        rw [heq]
        exact (hW_open k).measurableSet.diff
          ((hcont_W k).isOpen_inter_preimage (hW_open k) hJq.isOpen_compl).measurableSet
      let one_fn : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := 1
      have hint_eq : ∀ q : X,
          ∫ z, (A_set q).indicator one_fn z ∂μ = (volume (A_set q)).toReal := fun q ↦ by
        rw [integral_indicator_one (hA_meas q), Measure.real_def,
          Measure.restrict_apply (hA_meas q), inter_eq_self_of_subset_left inter_subset_left]
      suffices Tendsto (fun m ↦ (volume (A_set (p_seq m))).toReal) atTop
          (𝓝 (volume (A_set p)).toReal) from (this.div_const (c_vol k)).const_mul (wt k)
      simp_rw [← hint_eq]
      set B : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
        W k ∩ (C k).invCoord ⁻¹' ({y : X | LipCausalLe τ p y} \ {y : X | ChronoLt τ p y})
      have hμB : μ B = 0 := by
        rw [Measure.restrict_apply' (hW_open k).measurableSet,
          inter_eq_self_of_subset_left inter_subset_left]
        exact volume_futureHorismos_eq_zero hg τ hclosed_rel (C k) p
      have hae_notB : ∀ᵐ z ∂μ, z ∉ B := ae_iff.mpr (by simpa using hμB)
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (measurable_const.indicator (hA_meas (p_seq m))).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun m ↦ Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ A_set (p_seq m)
          · simp [indicator_of_mem hz, one_fn]
          · simp [indicator_of_notMem hz])
        (hae_notB.mono fun z hzB ↦ ?_)
      by_cases hzW : z ∈ W k
      · by_cases hzJ : LipCausalLe τ p ((C k).invCoord z)
        · have hzI : ChronoLt τ p ((C k).invCoord z) :=
            by_contra fun hnI ↦ hzB ⟨hzW, hzJ, hnI⟩
          have hev_in : ∀ᶠ m in atTop, z ∈ A_set (p_seq m) := by
            filter_upwards [hp.eventually
              ((isOpen_chronoPast hg τ ((C k).invCoord z)).mem_nhds hzI)] with m hm
            exact ⟨hzW, hm.lipCausalLe⟩
          have hzAp : z ∈ A_set p := ⟨hzW, hzJ⟩
          simp only [hzAp, indicator_of_mem]
          exact tendsto_const_nhds.congr' (hev_in.mono fun m hm ↦ (indicator_of_mem hm _).symm)
        · have hev_out : ∀ᶠ m in atTop, z ∉ A_set (p_seq m) := by
            have hpair : Tendsto (fun m ↦ (p_seq m, (C k).invCoord z)) atTop
                (𝓝 (p, (C k).invCoord z)) := hp.prodMk_nhds tendsto_const_nhds
            filter_upwards [hpair.eventually (hclosed_rel.isOpen_compl.mem_nhds hzJ)] with m hm hmem
            exact hm hmem.2
          have hzAp : z ∉ A_set p := fun hm ↦ hzJ hm.2
          simp only [hzAp, not_false_eq_true, indicator_of_notMem]
          exact tendsto_const_nhds.congr' (hev_out.mono fun m hm ↦ (indicator_of_notMem hm _).symm)
      · have h1 : ∀ m, (A_set (p_seq m)).indicator one_fn z = 0 := fun m ↦
          indicator_of_notMem (fun (hm : z ∈ A_set (p_seq m)) ↦ hzW hm.1) _
        have h2 : (A_set p).indicator one_fn z = 0 :=
          indicator_of_notMem (fun (hm : z ∈ A_set p) ↦ hzW hm.1) _
        simp only [h1, h2, tendsto_const_nhds]
    let τ₀ : X → ℝ := fun p ↦ Real.log (V_past p / V_fut p)
    have htf : IsTimeFunction τ τ₀ := by
      rw [isTimeFunction_iff]
      refine ⟨Real.continuousOn_log.comp_continuous
        (hV_past_cont.div hV_fut_cont fun p ↦ (hV_fut_pos p).ne')
        (fun p ↦ (div_pos (hV_past_pos p) (hV_fut_pos p)).ne'),
        fun p q hpq hne ↦ ?_⟩
      have hJp_closed : IsClosed {x : X | LipCausalLe τ x p} :=
        hclosed_rel.preimage (continuous_id.prodMk continuous_const)
      have hJq_fut_closed : IsClosed {y : X | LipCausalLe τ q y} :=
        hclosed_rel.preimage (continuous_const.prodMk continuous_id)
      have hO_past_ne : ({x : X | ChronoLt τ x q} \ {x : X | LipCausalLe τ x p}).Nonempty := by
        by_contra hempty
        have hsub_qp : {x : X | ChronoLt τ x q} ⊆ {x : X | LipCausalLe τ x p} :=
          fun x hx ↦ by_contra fun hx_not ↦ hempty ⟨x, hx, hx_not⟩
        obtain ⟨s, hs_lt, -, hs_tend⟩ := exists_chronoLt_past_seq hg τ q
        have hqp : LipCausalLe τ q p := hJp_closed.mem_of_tendsto hs_tend
          (Eventually.of_forall fun m ↦ hsub_qp (hs_lt m))
        exact hne ((isLipCausalSpacetime_iff τ).mp hcausal p q hpq hqp)
      have hV_past_lt : V_past p < V_past q :=
        hvol_strict hJp_closed (fun _ hx ↦ hx.trans hpq)
          ((isOpen_chronoPast hg τ q).sdiff hJp_closed) hO_past_ne
          (fun _ hx ↦ ⟨hx.1.lipCausalLe, hx.2⟩)
      have hO_fut_ne : ({y : X | ChronoLt τ p y} \ {y : X | LipCausalLe τ q y}).Nonempty := by
        by_contra hempty
        have hsub_pq : {y : X | ChronoLt τ p y} ⊆ {y : X | LipCausalLe τ q y} :=
          fun y hy ↦ by_contra fun hy_not ↦ hempty ⟨y, hy, hy_not⟩
        obtain ⟨s, hs_lt, -, hs_tend⟩ := exists_chronoLt_future_seq hg τ p
        have hqp : LipCausalLe τ q p := hJq_fut_closed.mem_of_tendsto hs_tend
          (Eventually.of_forall fun m ↦ hsub_pq (hs_lt m))
        exact hne ((isLipCausalSpacetime_iff τ).mp hcausal p q hpq hqp)
      have hV_fut_lt : V_fut q < V_fut p :=
        hvol_strict hJq_fut_closed (fun _ hy ↦ hpq.trans hy)
          ((isOpen_chronoFuture hg τ p).sdiff hJq_fut_closed) hO_fut_ne
          (fun _ hy ↦ ⟨hy.1.lipCausalLe, hy.2⟩)
      have hdiv_lt : V_past p / V_fut p < V_past q / V_fut q := calc
        V_past p / V_fut p < V_past q / V_fut p :=
          div_lt_div_of_pos_right hV_past_lt (hV_fut_pos p)
        _ < V_past q / V_fut q :=
          div_lt_div_of_pos_left (hV_past_pos q) (hV_fut_pos q) hV_fut_lt
      exact Real.log_lt_log (div_pos (hV_past_pos p) (hV_fut_pos p)) hdiv_lt
    refine ⟨τ₀, (isCauchyTimeFunction_iff_tendsto htf).mpr fun γ hγ ↦ ?_⟩
    have hγ_seg := (isInextendibleLipFutureCausalCurve_iff τ γ).mp hγ |>.1
    have hγ_le : ∀ {s t : ℝ}, s ≤ t → LipCausalLe τ (γ s) (γ t) := fun {s t} hst ↦
      hst.eq_or_lt.elim (fun h ↦ h ▸ .refl τ _) fun hlt ↦
        (lipCausalLe_iff τ _ _).mpr (Or.inr ⟨γ, s, t, hγ_seg s t hlt, rfl, rfl⟩)
    -- Show `V_fut (γ t) → 0` as `t → +∞` and `V_past (γ t) → 0` as `t → -∞`:
    have hV_fut_zero_seq : Tendsto (fun m : ℕ ↦ V_fut (γ m)) atTop (𝓝 0) := by
      have hinter_empty : (⋂ m : ℕ, {y : X | LipCausalLe τ (γ m) y}) = ∅ := by
        ext y; simp only [mem_iInter, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
        by_contra hall
        push Not at hall
        have hev := (eventually_notMem_compact_of_isInextendibleLipFutureCausalCurve hgh hγ
          (hcomp_seg (γ 0) y)).1
        obtain ⟨T, hT⟩ := eventually_atTop.mp hev
        obtain ⟨m, hm⟩ := exists_nat_ge (max 0 T)
        exact hT m ((le_max_right 0 T).trans hm)
          ((mem_lipCausalSegment_iff τ (γ 0) y (γ m)).mpr
            ⟨hγ_le ((le_max_left 0 T).trans hm), hall m⟩)
      have h0_eq : (0 : ℝ) = ∑' k : ℕ, (0 : ℝ) := tsum_zero.symm
      rw [h0_eq]
      refine tendsto_tsum_of_dominated_convergence hwt_sum (fun k ↦ ?_)
        (Eventually.of_forall fun m k ↦ by
          rw [Real.norm_of_nonneg (hterm_nonneg k _)]; exact hterm_le k _)
      let S_m : ℕ → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
        fun m ↦ W k ∩ (C k).invCoord ⁻¹' {y : X | LipCausalLe τ (γ m) y}
      have hSm_meas : ∀ m, MeasurableSet (S_m m) := fun m ↦ by
        have hJm : IsClosed {y : X | LipCausalLe τ (γ m) y} :=
          hclosed_rel.preimage (continuous_const.prodMk continuous_id)
        have heq : S_m m = W k \ (W k ∩ (C k).invCoord ⁻¹' {y : X | LipCausalLe τ (γ m) y}ᶜ) := by
          ext z; simp only [S_m, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff]; tauto
        rw [heq]
        exact (hW_open k).measurableSet.diff
          ((hcont_W k).isOpen_inter_preimage (hW_open k) hJm.isOpen_compl).measurableSet
      have hSm_anti : Antitone S_m := fun m₁ m₂ hm z hz ↦
        ⟨hz.1, (hγ_le (by exact_mod_cast hm)).trans hz.2⟩
      have hSm_inter : (⋂ m, S_m m) = ∅ := by
        ext z; simp only [S_m, mem_iInter, mem_inter_iff, mem_preimage, mem_empty_iff_false,
          iff_false]
        intro hall
        have hy : (C k).invCoord z ∈ ⋂ m : ℕ, {y : X | LipCausalLe τ (γ m) y} :=
          mem_iInter.mpr fun m ↦ (hall m).2
        rw [hinter_empty] at hy
        exact hy
      have htend_vol : Tendsto (fun m ↦ volume (S_m m)) atTop (𝓝 0) := by
        have ht := tendsto_measure_iInter_atTop (fun m ↦ (hSm_meas m).nullMeasurableSet) hSm_anti
          ⟨0, ((measure_mono inter_subset_left).trans_lt (hW_lt_top k)).ne⟩
        rwa [hSm_inter, measure_empty] at ht
      have htend_real : Tendsto (fun m ↦ (volume (S_m m)).toReal) atTop (𝓝 0) := by
        have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_vol
        rw [ENNReal.toReal_zero] at ht'
        exact ht'.congr fun _ ↦ rfl
      have hfin := (htend_real.div_const (c_vol k)).const_mul (wt k)
      rw [zero_div, mul_zero] at hfin
      exact hfin
    have hV_past_zero_seq : Tendsto (fun m : ℕ ↦ V_past (γ (-(m : ℝ)))) atTop (𝓝 0) := by
      have hinter_empty : (⋂ m : ℕ, {x : X | LipCausalLe τ x (γ (-(m : ℝ)))}) = ∅ := by
        ext x; simp only [mem_iInter, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
        by_contra hall
        push Not at hall
        have hev := (eventually_notMem_compact_of_isInextendibleLipFutureCausalCurve hgh hγ
          (hcomp_seg x (γ 0))).2
        obtain ⟨T, hT⟩ := eventually_atBot.mp hev
        obtain ⟨m, hm⟩ := exists_nat_ge (max 0 (-T))
        have hneg_le : -(m : ℝ) ≤ T := by linarith [le_max_right (0 : ℝ) (-T)]
        have hneg_le0 : -(m : ℝ) ≤ 0 := by linarith [le_max_left (0 : ℝ) (-T)]
        exact hT (-(m : ℝ)) hneg_le
          ((mem_lipCausalSegment_iff τ x (γ 0) (γ (-(m : ℝ)))).mpr
            ⟨hall m, hγ_le hneg_le0⟩)
      have h0_eq : (0 : ℝ) = ∑' k : ℕ, (0 : ℝ) := tsum_zero.symm
      rw [h0_eq]
      refine tendsto_tsum_of_dominated_convergence hwt_sum (fun k ↦ ?_)
        (Eventually.of_forall fun m k ↦ by
          rw [Real.norm_of_nonneg (hterm_nonneg k _)]; exact hterm_le k _)
      let S_m : ℕ → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
        fun m ↦ W k ∩ (C k).invCoord ⁻¹' {x : X | LipCausalLe τ x (γ (-(m : ℝ)))}
      have hSm_meas : ∀ m, MeasurableSet (S_m m) := fun m ↦ by
        have hJm : IsClosed {x : X | LipCausalLe τ x (γ (-(m : ℝ)))} :=
          hclosed_rel.preimage (continuous_id.prodMk continuous_const)
        have heq : S_m m =
            W k \ (W k ∩ (C k).invCoord ⁻¹' {x : X | LipCausalLe τ x (γ (-(m : ℝ)))}ᶜ) := by
          ext z; simp only [S_m, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff]; tauto
        rw [heq]
        exact (hW_open k).measurableSet.diff
          ((hcont_W k).isOpen_inter_preimage (hW_open k) hJm.isOpen_compl).measurableSet
      have hSm_anti : Antitone S_m := fun m₁ m₂ hm z hz ↦
        ⟨hz.1, hz.2.trans (hγ_le (neg_le_neg (by exact_mod_cast hm)))⟩
      have hSm_inter : (⋂ m, S_m m) = ∅ := by
        ext z; simp only [S_m, mem_iInter, mem_inter_iff, mem_preimage, mem_empty_iff_false,
          iff_false]
        intro hall
        have hx : (C k).invCoord z ∈ ⋂ m : ℕ, {x : X | LipCausalLe τ x (γ (-(m : ℝ)))} :=
          mem_iInter.mpr fun m ↦ (hall m).2
        rw [hinter_empty] at hx
        exact hx
      have htend_vol : Tendsto (fun m ↦ volume (S_m m)) atTop (𝓝 0) := by
        have ht := tendsto_measure_iInter_atTop (fun m ↦ (hSm_meas m).nullMeasurableSet) hSm_anti
          ⟨0, ((measure_mono inter_subset_left).trans_lt (hW_lt_top k)).ne⟩
        rwa [hSm_inter, measure_empty] at ht
      have htend_real : Tendsto (fun m ↦ (volume (S_m m)).toReal) atTop (𝓝 0) := by
        have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_vol
        rw [ENNReal.toReal_zero] at ht'
        exact ht'.congr fun _ ↦ rfl
      have hfin := (htend_real.div_const (c_vol k)).const_mul (wt k)
      rw [zero_div, mul_zero] at hfin
      exact hfin
    refine ⟨?_, ?_⟩
    · -- `τ₀ (γ t) → +∞` as `t → +∞`:
      have hrat_top : Tendsto (fun t : ℝ ↦ V_past (γ t) / V_fut (γ t)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        set v0 : ℝ := V_past (γ 0)
        have hv0 : 0 < v0 := hV_past_pos (γ 0)
        set δ : ℝ := v0 / (max B 1 + 1)
        have hδ_pos : 0 < δ := div_pos hv0 (by positivity)
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hV_fut_zero_seq δ hδ_pos
        refine ⟨M, fun t ht ↦ ?_⟩
        have hVp_ge : v0 ≤ V_past (γ t) :=
          hvol_mono fun _ hx ↦ hx.trans (hγ_le ((Nat.cast_nonneg M).trans ht))
        have hVf_le : V_fut (γ t) ≤ V_fut (γ M) :=
          hvol_mono fun _ hy ↦ (hγ_le ht).trans hy
        have hVf_lt : V_fut (γ M) < δ := by
          have hd := hM M le_rfl
          rwa [Real.dist_eq, sub_zero, abs_of_pos (hV_fut_pos _)] at hd
        have hVf_pos : 0 < V_fut (γ t) := hV_fut_pos (γ t)
        have hgt : max B 1 + 1 < V_past (γ t) / V_fut (γ t) := by
          rw [lt_div_iff₀ hVf_pos]
          have h1 : (max B 1 + 1) * V_fut (γ t) < (max B 1 + 1) * δ :=
            mul_lt_mul_of_pos_left (hVf_le.trans_lt hVf_lt) (by positivity)
          have h2 : (max B 1 + 1) * δ = v0 := by
            dsimp [δ]; exact mul_div_cancel₀ v0 (by positivity)
          linarith
        exact (le_max_left B 1).trans (by linarith)
      exact Real.tendsto_log_atTop.comp hrat_top
    · -- `τ₀ (γ t) → -∞` as `t → -∞`:
      have hrat_zero : Tendsto (fun t : ℝ ↦ V_past (γ t) / V_fut (γ t)) atBot (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun t ↦ div_pos (hV_past_pos (γ t)) (hV_fut_pos (γ t)))
        rw [Metric.tendsto_nhds]
        intro ε hε
        set v0 : ℝ := V_fut (γ 0)
        have hv0 : 0 < v0 := hV_fut_pos (γ 0)
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hV_past_zero_seq (ε * v0) (mul_pos hε hv0)
        refine eventually_atBot.mpr ⟨-(M : ℝ), fun t ht ↦ ?_⟩
        have hVp_le : V_past (γ t) ≤ V_past (γ (-(M : ℝ))) :=
          hvol_mono fun _ hx ↦ hx.trans (hγ_le ht)
        have hVf_ge : v0 ≤ V_fut (γ t) :=
          hvol_mono fun _ hy ↦ (hγ_le (ht.trans (neg_nonpos.mpr (Nat.cast_nonneg M)))).trans hy
        have hVp_lt : V_past (γ (-(M : ℝ))) < ε * v0 := by
          have hd := hM M le_rfl
          rwa [Real.dist_eq, sub_zero, abs_of_pos (hV_past_pos _)] at hd
        rw [Real.dist_eq, sub_zero,
          abs_of_pos (div_pos (hV_past_pos (γ t)) (hV_fut_pos (γ t))),
          div_lt_iff₀ (hV_fut_pos (γ t))]
        calc V_past (γ t) < ε * v0 := hVp_le.trans_lt hVp_lt
          _ ≤ ε * V_fut (γ t) := mul_le_mul_of_nonneg_left hVf_ge hε.le
      exact Real.tendsto_log_nhdsGT_zero.comp hrat_zero
  · have _ : IsEmpty X := not_nonempty_iff.mp hne_X
    exact ⟨isEmptyElim, (isCauchyTimeFunction_iff _ _).mpr
      ⟨(isTimeFunction_iff _ _).mpr ⟨continuous_of_discreteTopology, fun p ↦ isEmptyElim p⟩,
        fun s ↦ (isLipCauchySurface_iff _ _).mpr fun γ _ ↦ isEmptyElim (γ 0)⟩⟩

/-! ### 3. Compactness of Causal Future and Past Slab Intersections -/

/-- On a Lipschitz globally hyperbolic spacetime, the causal future
`{y : X | ∃ x ∈ K, LipCausalLe τ x y}` of any compact set `K ⊆ X` is closed. -/
theorem isClosed_lipCausalFuture_of_isCompact [T2Space X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) {K : Set X} (hK : IsCompact K) :
    IsClosed {y : X | ∃ x ∈ K, LipCausalLe τ x y} := by
  obtain ⟨hg, -, hcomp_seg⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
  have hclosed_rel : IsClosed {q : X × X | LipCausalLe τ q.1 q.2} :=
    isClosed_lipCausalLe_of_compact_segments hg hcomp_seg
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y₀ hy₀
  have hsub : K ×ˢ ({y₀} : Set X) ⊆ {q : X × X | LipCausalLe τ q.1 q.2}ᶜ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hrel
    dsimp only at hx hy
    have hy_eq : y = y₀ := mem_singleton_iff.mp hy
    rw [hy_eq] at hrel
    exact hy₀ ⟨x, hx, hrel⟩
  obtain ⟨U, V, -, hV_open, hKU, hyV, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hclosed_rel.isOpen_compl hsub
  refine Filter.mem_of_superset (hV_open.mem_nhds (hyV (mem_singleton y₀))) fun y hy ⟨x, hx, hxy⟩ ↦
    ?_
  have hmem : (x, y) ∈ U ×ˢ V := ⟨hKU hx, hy⟩
  exact hUV hmem hxy

/-- **Future causal slab compactness**: if `τ₀` is a Cauchy time function on a Lipschitz globally
hyperbolic spacetime `(X, g, τ)` and `K ⊆ X` is compact, then
`{y | ∃ x ∈ K, LipCausalLe τ x y} ∩ {y | τ₀ y ≤ b}` is compact for every `b : ℝ`. -/
theorem isCompact_lipCausalFuture_inter_le_of_isCauchyTimeFunction
    [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) {τ₀ : X → ℝ} (hτ₀ : IsCauchyTimeFunction τ τ₀)
    {K : Set X} (hK : IsCompact K) (b : ℝ) :
    IsCompact ({y : X | ∃ x ∈ K, LipCausalLe τ x y} ∩ {y : X | τ₀ y ≤ b}) := by
  set S : Set X := {y : X | ∃ x ∈ K, LipCausalLe τ x y} ∩ {y : X | τ₀ y ≤ b}
  by_cases hKne : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨hg, -, -⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
    obtain ⟨g_R, hprop_and_comp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    have hprop : ProperSpace (WithMetric g_R) := hprop_and_comp.1
    have hcomp : CompleteSpace (WithMetric g_R) := hprop_and_comp.2
    have hS_closed : IsClosed S :=
      (isClosed_lipCausalFuture_of_isCompact hgh hK).inter
        (isClosed_le hτ₀.isTimeFunction.continuous continuous_const)
    have hSw_closed : IsClosed (WithMetric.toWithMetric g_R '' S) := by
      have heq_pre : WithMetric.toWithMetric g_R '' S =
          (WithMetric.ofWithMetric : WithMetric g_R → X) ⁻¹' S := by
        ext w
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hw; exact ⟨w.ofWithMetric, hw, rfl⟩
      rw [heq_pre]
      exact hS_closed.preimage WithMetric.continuous_ofWithMetric
    suffices hSw_bdd : Bornology.IsBounded (WithMetric.toWithMetric g_R '' S) by
      have hcomp_w : IsCompact (WithMetric.toWithMetric g_R '' S) :=
        Metric.isCompact_of_isClosed_isBounded hSw_closed hSw_bdd
      have himg : WithMetric.ofWithMetric '' (WithMetric.toWithMetric g_R '' S) = S := by
        ext x
        constructor
        · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact hy
        · intro hx; exact ⟨WithMetric.toWithMetric g_R x, ⟨x, hx, rfl⟩, rfl⟩
      rw [← himg]
      exact hcomp_w.image WithMetric.continuous_ofWithMetric
    let p₀_w : WithMetric g_R := WithMetric.toWithMetric g_R x₀
    obtain ⟨R_K, hR_K⟩ :=
      (hK.image WithMetric.continuous_toWithMetric).isBounded.subset_closedBall p₀_w
    have hR_nn : 0 ≤ R_K :=
      (dist_nonneg : 0 ≤ dist p₀_w p₀_w).trans (mem_closedBall.mp (hR_K (mem_image_of_mem _ hx₀)))
    by_contra hnot_bdd
    have hex : ∀ k : ℕ, ∃ (x z : X), x ∈ K ∧ LipCausalLe τ x z ∧ τ₀ z ≤ b ∧
        R_K + ((k : ℝ) + 1) < dist (WithMetric.toWithMetric g_R z) p₀_w := by
      intro k
      by_contra hk
      have hcb : Bornology.IsBounded (closedBall p₀_w (R_K + ((k : ℝ) + 1))) :=
        Metric.isBounded_closedBall
      exact hnot_bdd (hcb.subset fun zw hzw ↦ by
        obtain ⟨z, ⟨⟨x, hxK, hxz⟩, hzb⟩, rfl⟩ := hzw
        exact mem_closedBall.mpr (le_of_not_gt fun hgt ↦ hk ⟨x, z, hxK, hxz, hzb, hgt⟩))
    choose x_k z_k hx_k hxz_k hτz_k hdist_k using hex
    -- Unit-speed curves `β_k` from `x_k` to `z_k` extended by unit-speed timelike rays:
    have hcurve : ∀ k : ℕ, ∃ (β_ext : ℝ → X) (L : ℝ),
        ((k : ℝ) + 1) < L ∧ β_ext 0 = x_k k ∧
        (∀ t ∈ Icc 0 L, LipCausalLe τ (β_ext t) (z_k k)) ∧
        (∀ T > 0, IsLipFutureCausalCurveOn τ β_ext 0 T) ∧
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_ext) (Ici 0) ∧
        (∀ T > 0, Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ β_ext) 0 T =
          ENNReal.ofReal T) := fun k ↦ by
      have hd_xk : dist (WithMetric.toWithMetric g_R (x_k k)) p₀_w ≤ R_K :=
        mem_closedBall.mp (hR_K (mem_image_of_mem _ (hx_k k)))
      have hd_xz : ((k : ℝ) + 1) < dist (WithMetric.toWithMetric g_R (z_k k))
          (WithMetric.toWithMetric g_R (x_k k)) := by
        have htri := dist_triangle (WithMetric.toWithMetric g_R (z_k k))
          (WithMetric.toWithMetric g_R (x_k k)) p₀_w
        linarith [hdist_k k]
      have hne_xz : x_k k ≠ z_k k := fun hEq ↦ by
        rw [hEq, dist_self] at hd_xz; linarith [Nat.cast_nonneg (α := ℝ) k]
      rcases (lipCausalLe_iff τ (x_k k) (z_k k)).mp (hxz_k k) with hEq | ⟨γ, a, c, hγ, ha, hc⟩
      · exact (hne_xz hEq).elim
      obtain ⟨β, L, -, hL, -, -, -, -, hβ0, hβL, hβ_fc, hβ_lip, hβ_len⟩ :=
        exists_unitSpeed_reparam_isLipFutureCausalCurveOn τ g_R hγ
      have hL_gt : ((k : ℝ) + 1) < L := by
        have h1 : edist (WithMetric.toWithMetric g_R (β L)) (WithMetric.toWithMetric g_R (β 0)) ≤
            ENNReal.ofReal L := by
          simpa only [Function.comp_apply, ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq,
            sub_zero, abs_of_pos hL] using
            hβ_lip (right_mem_Icc.mpr hL.le) (left_mem_Icc.mpr hL.le)
        rw [edist_dist, hβ0, hβL, ha, hc, ENNReal.ofReal_le_ofReal_iff hL.le] at h1
        exact hd_xz.trans_le h1
      obtain ⟨γ_ray, hγ0, hγ_sm, -, hγ_fc, hγ_lip, hγ_len, -⟩ :=
        exists_unitSpeed_futureTimelike_curve_of_complete τ g_R hcomp (β L)
      let β_ext : ℝ → X := fun t ↦ if t ≤ L then β t else γ_ray (t - L)
      have heq1 : EqOn β_ext β (Icc 0 L) := fun t ht ↦ by simp only [β_ext, ht.2, ↓reduceIte]
      have heq2 : EqOn β_ext (fun t ↦ γ_ray (t - L)) (Ici L) := fun t ht ↦
        ht.eq_or_lt.elim
          (fun h ↦ by simp only [β_ext, ← h, le_rfl, ↓reduceIte, sub_self, hγ0])
          (fun h ↦ by simp only [β_ext, h.not_ge, ↓reduceIte])
      have hlip_ext : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_ext) (Ici 0) := by
        have h1 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_ext) (Icc 0 L) :=
          fun s₁ hs₁ s₂ hs₂ ↦ by
            simpa only [Function.comp_apply, heq1 hs₁, heq1 hs₂] using hβ_lip hs₁ hs₂
        have h2 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_ext) (Ici L) :=
          fun s₁ hs₁ s₂ hs₂ ↦ by
            have h' := hγ_lip (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hs₂)
            simpa only [Function.comp_apply, heq2 hs₁, heq2 hs₂, edist_dist, Real.dist_eq,
              sub_sub_sub_cancel_right] using h'
        have hun : Icc 0 L ∪ Ici L = Ici 0 := by
          ext t; simp only [mem_union, mem_Icc, mem_Ici]
          exact ⟨fun h ↦ h.elim (·.1) (hL.le.trans ·),
            fun ht ↦ (le_or_gt t L).imp (fun h ↦ ⟨ht, h⟩) (·.le)⟩
        rw [← hun]
        exact lipschitzOnWith_one_union_set (right_mem_Icc.mpr hL.le) self_mem_Ici
          (fun _ h ↦ h.2) (fun _ h ↦ h) h1 h2
      have hfc_ext : ∀ T > 0, IsLipFutureCausalCurveOn τ β_ext 0 T := fun T hT ↦ by
        rcases le_or_gt T L with hTL | hLT
        · exact (hβ_fc.congr heq1).mono le_rfl hT hTL
        · have hray_T : IsLipFutureCausalCurveOn τ (fun t ↦ γ_ray (t - L)) L T := by
            simpa only [← sub_eq_add_neg, sub_neg_eq_add, zero_add, sub_add_cancel] using
              (hγ_fc 0 (T - L) (sub_pos.mpr hLT)).comp_add_const (c := -L)
          exact (hβ_fc.congr heq1).trans (hray_T.congr fun t ht ↦ heq2 ht.1)
      have hlen_ext : ∀ T > 0,
          Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ β_ext) 0 T =
            ENNReal.ofReal T := fun T hT ↦ by
        rcases le_or_gt T L with hTL | hLT
        · rw [Manifold.pathELength_congr (γ := WithMetric.toWithMetric g_R ∘ β_ext)
            (γ' := WithMetric.toWithMetric g_R ∘ β)
            (fun t ht ↦ congrArg (WithMetric.toWithMetric g_R)
              (heq1 ⟨ht.1, ht.2.trans hTL⟩)),
            hβ_len 0 T le_rfl hT.le hTL, sub_zero]
        · rw [← Manifold.pathELength_add hL.le hLT.le,
            Manifold.pathELength_congr (γ := WithMetric.toWithMetric g_R ∘ β_ext)
              (γ' := WithMetric.toWithMetric g_R ∘ β)
              (fun t ht ↦ congrArg (WithMetric.toWithMetric g_R) (heq1 ht)),
            hβ_len 0 L le_rfl hL.le le_rfl, sub_zero,
            Manifold.pathELength_congr (γ := WithMetric.toWithMetric g_R ∘ β_ext)
              (γ' := fun t ↦ WithMetric.toWithMetric g_R (γ_ray (t - L)))
              (fun t ht ↦ congrArg (WithMetric.toWithMetric g_R) (heq2 ht.1))]
          have hsh : Manifold.pathELength I
              (fun t ↦ WithMetric.toWithMetric g_R (γ_ray (t - L))) L T =
              Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ_ray) 0 (T - L) := by
            have h1 := Manifold.pathELength_comp_of_monotoneOn (I := I)
              (γ := WithMetric.toWithMetric g_R ∘ γ_ray) (f := fun t : ℝ ↦ t - L) hLT.le
              (fun _ _ _ _ hst ↦ sub_le_sub_right hst L)
              (differentiable_id.sub_const L).differentiableOn
              (((WithMetric.contMDiff_toWithMetric (g := g_R)).comp hγ_sm).mdifferentiable
                (by simp)).mdifferentiableOn
            simpa only [Function.comp_def, sub_self] using h1
          rw [hsh, hγ_len 0 (T - L) le_rfl (sub_nonneg.mpr hLT.le), sub_zero,
            ← ENNReal.ofReal_add hL.le (sub_nonneg.mpr hLT.le), add_sub_cancel]
      have hle_zk : ∀ t ∈ Icc 0 L, LipCausalLe τ (β_ext t) (z_k k) := fun t ht ↦ by
        rw [heq1 ht, ← hc, ← hβL]
        rcases ht.2.eq_or_lt with rfl | hlt
        · exact .refl τ _
        · exact (lipCausalLe_iff τ _ _).mpr
            (Or.inr ⟨β, t, L, hβ_fc.mono ht.1 hlt le_rfl, rfl, rfl⟩)
      exact ⟨β_ext, L, hL_gt, (heq1 (left_mem_Icc.mpr hL.le)).trans (hβ0.trans ha),
        hle_zk, hfc_ext, hlip_ext, hlen_ext⟩
    choose β_seq L_k hLk_gt hβ0 hβ_le_zk hβ_fc hβ_lip hβ_len using hcurve
    -- Arzelà--Ascoli diagonal subsequence on `[0, ∞)`:
    let K_m : ℕ → Set X := fun m ↦
      WithMetric.ofWithMetric '' closedBall p₀_w (R_K + ((m + 1 : ℕ) : ℝ))
    have hKm_comp : ∀ m, IsCompact (K_m m) := fun m ↦
      (isCompact_closedBall p₀_w _).image WithMetric.continuous_ofWithMetric
    have hKm_maps : ∀ m k, MapsTo (β_seq k) (Icc 0 ((m + 1 : ℕ) : ℝ)) (K_m m) :=
      fun m k t ht ↦ by
        refine ⟨WithMetric.toWithMetric g_R (β_seq k t), mem_closedBall.mpr ?_,
          WithMetric.ofWithMetric_toWithMetric g_R _⟩
        have hd1 : dist (WithMetric.toWithMetric g_R (β_seq k t))
            (WithMetric.toWithMetric g_R (β_seq k 0)) ≤ (m + 1 : ℕ) := by
          have h0n := hβ_lip k ht.1 (self_mem_Ici : (0 : ℝ) ∈ Ici 0)
          rw [Function.comp_apply, Function.comp_apply, edist_dist, edist_dist, ENNReal.coe_one,
            one_mul, Real.dist_eq, sub_zero, abs_of_nonneg ht.1,
            ENNReal.ofReal_le_ofReal_iff ht.1] at h0n
          exact h0n.trans ht.2
        have hd2 : dist (WithMetric.toWithMetric g_R (β_seq k 0)) p₀_w ≤ R_K := by
          rw [hβ0 k]; exact mem_closedBall.mp (hR_K (mem_image_of_mem _ (hx_k k)))
        exact (dist_triangle _ (WithMetric.toWithMetric g_R (β_seq k 0)) _).trans
          (by linarith)
    have hextract_m : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
        ∃ (u : ℝ → X) (ψ' : ℕ → ℕ), StrictMono ψ' ∧
          TendstoUniformlyOn (fun j ↦ WithMetric.toWithMetric g_R ∘ β_seq (ψ (ψ' j)))
            (WithMetric.toWithMetric g_R ∘ u) atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ψ _ ↦ by
      obtain ⟨u, ψ', hψ', _, _, hunif⟩ :=
        exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith_withMetric g_R (hKm_comp m)
          (fun j ↦ hKm_maps m (ψ j)) (fun j ↦ (hβ_lip (ψ j)).mono Icc_subset_Ici_self)
      exact ⟨u, ψ', hψ', hunif⟩
    choose u_step ψ_step hψ_step hu_step using hextract_m
    let θ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun m ↦ Nat.rec
      ⟨ψ_step 0 id strictMono_id, hψ_step 0 id strictMono_id⟩
      (fun m θm ↦ ⟨θm.1 ∘ ψ_step (m + 1) θm.1 θm.2, θm.2.comp (hψ_step (m + 1) θm.1 θm.2)⟩) m
    have hθ_unif : ∀ m, ∃ u : ℝ → X,
        TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq ((θ m).1 k))
          (WithMetric.toWithMetric g_R ∘ u) atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ↦ match m with
      | 0 => ⟨u_step 0 id strictMono_id, hu_step 0 id strictMono_id⟩
      | m + 1 => ⟨u_step (m + 1) (θ m).1 (θ m).2, hu_step (m + 1) (θ m).1 (θ m).2⟩
    have hsub_θ : ∀ m r, m ≤ r → ∀ a, ∃ c, a ≤ c ∧ (θ r).1 a = (θ m).1 c := fun m r hmr a ↦ by
      induction r, hmr using Nat.le_induction generalizing a with
      | base => exact ⟨a, le_rfl, rfl⟩
      | succ r _ ih =>
        obtain ⟨c, hac, hc⟩ := ih (ψ_step (r + 1) (θ r).1 (θ r).2 a)
        exact ⟨c, ((hψ_step _ _ _).id_le a).trans hac, hc⟩
    let φ : ℕ → ℕ := fun k ↦ (θ k).1 k
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      (θ k).2 (((hψ_step (k + 1) (θ k).1 (θ k).2).id_le (k + 1)).trans_lt' k.lt_succ_self)
    have hconv_Icc : ∀ m : ℕ, ∃ u : ℝ → X,
        TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
          (WithMetric.toWithMetric g_R ∘ u) atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ↦ by
      obtain ⟨u, hu⟩ := hθ_unif m
      refine ⟨u, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N', hN'⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
      refine eventually_atTop.mpr ⟨max m N', fun k hk t ht ↦ ?_⟩
      obtain ⟨c, hkc, hck⟩ := hsub_θ m k (le_trans (le_max_left m N') hk) k
      simpa only [φ, hck] using hN' c ((le_max_right m N').trans (hk.trans hkc)) t ht
    choose u_m hu_m using hconv_Icc
    have hpt : ∀ t ∈ Ici (0 : ℝ), ∃ z : WithMetric g_R,
        Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ k) t)) atTop (𝓝 z) :=
      fun t ht ↦ by
        obtain ⟨m, hm⟩ := exists_nat_gt t
        exact ⟨WithMetric.toWithMetric g_R (u_m m t),
          (hu_m m).tendsto_at ⟨ht, hm.le.trans (by exact_mod_cast Nat.le_succ m)⟩⟩
    choose u_w hu_w using fun t : ↥(Ici (0 : ℝ)) ↦ hpt t.1 t.2
    let β : ℝ → X :=
      fun t ↦ if ht : 0 ≤ t then WithMetric.ofWithMetric (u_w ⟨t, ht⟩) else β_seq 0 0
    have hβ_tend : ∀ t ∈ Ici (0 : ℝ),
        Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ k) t)) atTop
          (𝓝 (WithMetric.toWithMetric g_R (β t))) := fun t ht ↦ by
      have hite : β t = WithMetric.ofWithMetric (u_w ⟨t, ht⟩) := by
        dsimp only [β]; split_ifs with h; exacts [rfl, (h ht).elim]
      rw [congrArg (WithMetric.toWithMetric g_R) hite, WithMetric.toWithMetric_ofWithMetric]
      exact hu_w ⟨t, ht⟩
    have hβ_unif : ∀ T > 0,
        TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
          (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T) := fun T _ ↦ by
      obtain ⟨m, hm⟩ := exists_nat_gt T
      refine ((hu_m m).congr_right fun t ht ↦ tendsto_nhds_unique
        ((hu_m m).tendsto_at ht) (hβ_tend t ht.1)).mono ?_
      exact Icc_subset_Icc_right (hm.le.trans (by exact_mod_cast Nat.le_succ m))
    have hβ_lim_lip : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0) :=
      fun t₁ ht₁ t₂ ht₂ ↦ by
        rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
          ENNReal.ofReal_le_ofReal_iff dist_nonneg]
        refine le_of_tendsto (Filter.Tendsto.dist (hβ_tend t₁ ht₁) (hβ_tend t₂ ht₂))
          (Eventually.of_forall fun k ↦ ?_)
        have hk := hβ_lip (φ k) ht₁ ht₂
        rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
          ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hk
    have hβ_loclip : ∀ T > 0, IsLocalLipschitzCurveOn I β (Icc 0 T) := fun T _ ↦
      IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R
        (hβ_lim_lip.mono Icc_subset_Ici_self)
    -- `g_R`-speed `= 1` a.e. for `β_seq (φ k)` from `hβ_len`:
    have hβ_speed : ∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq (φ k)) t‖ :=
      fun k T hT ↦ by
        set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ β_seq (φ k)
        have hloc := IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R
          ((hβ_lip (φ k)).mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
        have hnorm_mf : ∀ t, ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ = ‖curveVelocity I γ_w t‖ :=
          fun _ ↦ by simp only [curveVelocity_apply]; rfl
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        have hf_le : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
            ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ₑ ≤ (1 : ℝ≥0∞) := by
          filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
              hloc.ae_mdifferentiableAt_Icc,
            ae_restrict_mem measurableSet_Ioo] with t hmd ht
          have hmd_w : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t :=
            (WithMetric.hasMFDerivAt_toWithMetric _ (g := g_R)).mdifferentiableAt.comp t hmd
          rw [← ofReal_norm, hnorm_mf]
          refine ENNReal.ofReal_le_one.mpr (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_)
          have hrpos : 0 < r := zero_lt_one.trans hr
          have hev := TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (I := I) (γ_w t) hr
            (F := TangentSpace I (γ_w t))
          have hcomp_t : Tendsto (fun h : ℝ ↦ γ_w (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 (γ_w t)) :=
            (hmd_w.continuousAt.tendsto.comp
              ((continuous_const_add t).tendsto' 0 t (add_zero t))).mono_left nhdsWithin_le_nhds
          have hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h ∈ Ici (0 : ℝ) := by
            filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
            exact (add_pos ht.1 hh).le
          have hchart : HasDerivAt (extChartAt I (γ_w t) ∘ γ_w) (curveVelocity I γ_w t) t :=
            hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hmd_w)
          let L_id : E →L[ℝ] TangentSpace I (γ_w t) :=
            (LinearMap.id : E →ₗ[ℝ] TangentSpace I (γ_w t)).toContinuousLinearMap
          have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L_id (extChartAt I (γ_w t) (γ_w (t + h)) -
              extChartAt I (γ_w t) (γ_w t))‖) (𝓝[>] 0) (𝓝 ‖curveVelocity I γ_w t‖) := by
            have htr : Tendsto (fun h : ℝ ↦ slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))
                (𝓝[>] 0) (𝓝 (curveVelocity I γ_w t)) := by
              refine (hasDerivAt_iff_tendsto_slope.mp hchart).comp ?_
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                ((continuous_const_add t).tendsto' 0 t (add_zero t) |>.mono_left nhdsWithin_le_nhds)
                (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
              simp only [mem_compl_iff, mem_singleton_iff]; linarith
            have hL := (L_id.continuous.continuousAt.tendsto.comp htr).norm
            have hLv : L_id (curveVelocity I γ_w t) = curveVelocity I γ_w t := rfl
            rw [hLv] at hL
            simpa only [Function.comp_apply, slope_def_module, add_sub_cancel_left,
              L_id.map_smul] using hL
          refine le_of_tendsto hslope ?_
          filter_upwards [hcomp_t.eventually hev, hmem, self_mem_nhdsWithin] with
            h hh hth (hpos : 0 < h)
          have hbound := hh (ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t)))
          have hdist : edist (γ_w t) (γ_w (t + h)) ≤ ENNReal.ofReal h := by
            refine (hβ_lip (φ k) ht.1.le hth).trans ?_
            rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq,
              show t - (t + h) = -h by ring, abs_neg, abs_of_pos hpos]
          have hid_le : ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ ≤ 1 := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
          have hle_r : ‖L_id (extChartAt I (γ_w t) (γ_w (t + h)) -
              extChartAt I (γ_w t) (γ_w t))‖ₑ ≤ ENNReal.ofReal (r * h) := by
            calc ‖L_id (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ
                ≤ ENNReal.ofReal r * ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
                    edist (γ_w t) (γ_w (t + h)) := hbound
              _ ≤ ENNReal.ofReal r * 1 * ENNReal.ofReal h := by gcongr
              _ = ENNReal.ofReal (r * h) := by rw [mul_one, ENNReal.ofReal_mul hrpos.le]
          rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_pos hrpos hpos).le] at hle_r
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
          calc h⁻¹ * ‖L_id (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖
              ≤ h⁻¹ * (r * h) := mul_le_mul_of_nonneg_left hle_r (inv_nonneg.mpr hpos.le)
            _ = r := by field_simp [hpos.ne']
        have hint_eq : ∫⁻ t in Ioo 0 T, ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ₑ = ENNReal.ofReal T := by
          rw [← Manifold.pathELength_eq_lintegral_mfderiv_Ioo]; exact hβ_len (φ k) T hT
        have hint_one : ∫⁻ _ in Ioo 0 T, (1 : ℝ≥0∞) = ENNReal.ofReal T := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul]
        have hae_eq := ae_eq_of_ae_le_of_lintegral_le hf_le
          (by rw [hint_eq]; exact ENNReal.ofReal_ne_top) aemeasurable_const
          (by rw [hint_eq, hint_one])
        filter_upwards [hae_eq] with t ht
        rw [← ofReal_norm, hnorm_mf] at ht
        have h1 := ht.ge
        rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h1
    obtain ⟨hβ_fc_lim, hβ_not_top⟩ := isLipFutureCausalCurveOn_and_not_tendsto_of_tendstoUniformlyOn
      hg τ g_R (fun k T hT ↦ hβ_fc (φ k) T hT) hβ_loclip one_pos hβ_speed hβ_unif
    have hτ_le_b : ∀ t ≥ 0, τ₀ (β t) ≤ b := fun t ht ↦ by
      obtain ⟨N_t, hN_t⟩ := exists_nat_gt t
      have htend_t : Tendsto (fun k ↦ τ₀ (β_seq (φ k) t)) atTop (𝓝 (τ₀ (β t))) :=
        (hτ₀.isTimeFunction.continuous.tendsto _).comp <|
          (WithMetric.continuous_ofWithMetric.tendsto _).comp <|
            ((hβ_unif (t + 1) (by linarith)).tendsto_at ⟨ht, by linarith⟩)
      refine le_of_tendsto htend_t ?_
      filter_upwards [eventually_ge_atTop N_t] with k hk
      have ht_le_L : t ≤ L_k (φ k) := by
        have h1 : (N_t : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
        linarith [hLk_gt (φ k)]
      exact (hτ₀.isTimeFunction.mono_of_lipCausalLe (hβ_le_zk (φ k) t ⟨ht, ht_le_L⟩)).trans
        (hτz_k (φ k))
    -- Extend `β` into the past by a unit-speed past-timelike ray to make it inextendible:
    obtain ⟨δ_opp, hδ0, -, -, hδ_fc, -, -, hδ_not⟩ :=
      exists_unitSpeed_futureTimelike_curve_of_complete (reverseTimeOrientation τ) g_R hcomp (β 0)
    let γ_past : ℝ → X := fun t ↦ δ_opp (-t)
    have hγ_past0 : γ_past 0 = β 0 := by simp [γ_past, hδ0]
    have hγ_past_fc : ∀ a c : ℝ, a < c → IsLipFutureCausalCurveOn τ γ_past a c :=
      fun a c hac ↦ by
        have h1 : IsLipPastCausalCurveOn τ δ_opp (-c) (-a) := by
          obtain ⟨hlt, hloc, hae⟩ :=
            (isLipFutureCausalCurveOn_iff _ _ _ _).mp (hδ_fc (-c) (-a) (neg_lt_neg hac))
          exact (isLipPastCausalCurveOn_iff _ _ _ _).mpr ⟨hlt, hloc,
            hae.mono fun s ⟨hmd, hfc⟩ ↦ ⟨hmd, (isFutureCausalVector_reverse_iff τ _ _).mp hfc⟩⟩
        simpa only [sub_neg_eq_add, zero_add, zero_sub] using h1.comp_sub_left 0
    have hγ_past_not : ¬ ∃ w : X, Tendsto γ_past atBot (𝓝 w) := fun ⟨w, hw⟩ ↦
      hδ_not ⟨w, (hw.comp tendsto_neg_atTop_atBot).congr fun s ↦ by
        simp only [γ_past, Function.comp_apply, neg_neg]⟩
    let β_full : ℝ → X := fun t ↦ if 0 ≤ t then β t else γ_past t
    have hfull_pos : ∀ {c : ℝ}, 0 < c → EqOn β_full β (Icc 0 c) := fun {c} _ t ht ↦ by
      simp only [β_full, ht.1, ↓reduceIte]
    have hfull_neg : ∀ {a : ℝ}, a < 0 → EqOn β_full γ_past (Icc a 0) := fun {a} _ t ht ↦
      ht.2.eq_or_lt.elim
        (fun h ↦ by simp only [β_full, h, le_rfl, ↓reduceIte, hγ_past0])
        (fun h ↦ by simp only [β_full, h.not_ge, ↓reduceIte])
    have hfull_inext : IsInextendibleLipFutureCausalCurve τ β_full := by
      rw [isInextendibleLipFutureCausalCurve_iff]
      refine ⟨fun a c hac ↦ ?_, fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · rcases le_or_gt c 0 with hc0 | hc0
        · have ha0 : a < 0 := hac.trans_le hc0
          exact ((hγ_past_fc a 0 ha0).congr (hfull_neg ha0)).mono le_rfl hac hc0
        rcases le_or_gt 0 a with ha0 | ha0
        · exact ((hβ_fc_lim 0 c le_rfl hc0).congr (hfull_pos hc0)).mono ha0 hac le_rfl
        · exact ((hγ_past_fc a 0 ha0).congr (hfull_neg ha0)).trans
            ((hβ_fc_lim 0 c le_rfl hc0).congr (hfull_pos hc0))
      · exact hβ_not_top ⟨w, hw.congr' (eventually_atTop.mpr
          ⟨0, fun t ht ↦ by simp only [β_full, ht, ↓reduceIte]⟩)⟩
      · exact hγ_past_not ⟨w, hw.congr' (eventually_atBot.mpr
          ⟨-1, fun t ht ↦ by simp only [β_full, show ¬ (0 : ℝ) ≤ t by linarith, ↓reduceIte]⟩)⟩
    have htend_top := ((isCauchyTimeFunction_iff_tendsto hτ₀.isTimeFunction).mp hτ₀
      β_full hfull_inext).1
    obtain ⟨T_big, hT_big⟩ := tendsto_atTop_atTop.mp htend_top (b + 1)
    have hge := hT_big (max 0 T_big) (le_max_right 0 T_big)
    have hle := hτ_le_b (max 0 T_big) (le_max_left 0 T_big)
    dsimp only [Function.comp_apply, β_full] at hge
    simp only [le_max_left (0 : ℝ) T_big, ↓reduceIte] at hge
    linarith
  · have hK_eq : K = ∅ := not_nonempty_iff_eq_empty.mp hKne
    have hS_eq : S = ∅ := by
      ext y; simp [S, hK_eq]
    rw [hS_eq]
    exact isCompact_empty

/-- **Past causal slab compactness**: if `τ₀` is a Cauchy time function on a Lipschitz globally
hyperbolic spacetime `(X, g, τ)` and `K ⊆ X` is compact, then
`{x | ∃ y ∈ K, LipCausalLe τ x y} ∩ {x | a ≤ τ₀ x}` is compact for every `a : ℝ`. -/
theorem isCompact_lipCausalPast_inter_ge_of_isCauchyTimeFunction
    [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) {τ₀ : X → ℝ} (hτ₀ : IsCauchyTimeFunction τ τ₀)
    {K : Set X} (hK : IsCompact K) (a : ℝ) :
    IsCompact ({x : X | ∃ y ∈ K, LipCausalLe τ x y} ∩ {x : X | a ≤ τ₀ x}) := by
  obtain ⟨hg, hcausal, hcomp_seg⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
  have hgh_rev : IsLipGloballyHyperbolic n g (reverseTimeOrientation τ) := by
    rw [isLipGloballyHyperbolic_iff]
    refine ⟨hg,
      (isLipCausalSpacetime_iff _).mpr fun x y hxy hyx ↦
        (isLipCausalSpacetime_iff τ).mp hcausal x y
          ((lipCausalLe_reverse_iff τ y x).mp hyx)
          ((lipCausalLe_reverse_iff τ x y).mp hxy),
      fun p q ↦ ?_⟩
    have heq : lipCausalSegment (reverseTimeOrientation τ) p q = lipCausalSegment τ q p := by
      ext z
      simp only [mem_lipCausalSegment_iff, lipCausalLe_reverse_iff, and_comm]
    rw [heq]
    exact hcomp_seg q p
  have hcomp := isCompact_lipCausalFuture_inter_le_of_isCauchyTimeFunction hgh_rev
    (isCauchyTimeFunction_neg_reverse hτ₀) hK (-a)
  have heq_set : ({x : X | ∃ y ∈ K, LipCausalLe τ x y} ∩ {x : X | a ≤ τ₀ x}) =
      ({y : X | ∃ x ∈ K, LipCausalLe (reverseTimeOrientation τ) x y} ∩
        {y : X | -τ₀ y ≤ -a}) := by
    ext x
    simp only [mem_inter_iff, Set.mem_ofPred_eq, lipCausalLe_reverse_iff, neg_le_neg_iff]
  rwa [heq_set]

end GeneralManifold

/-! ### 4. Non-Vacuity Witness on Minkowski Spacetime -/

section Witness

/-- Non-vacuity witness: `2`-dimensional Minkowski spacetime `ℝ × ℝ` admits a Geroch Cauchy time
function whose future slab intersection with `{(0, 0)}` is compact. -/
theorem gerochTime_minkowski2_witness :
    ∃ τ₀ : ℝ × ℝ → ℝ,
      IsCauchyTimeFunction minkowskiTimeOrientation2 τ₀ ∧
      IsCompact ({y : ℝ × ℝ |
          ∃ x ∈ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)),
            LipCausalLe minkowskiTimeOrientation2 x y} ∩
        {y : ℝ × ℝ | τ₀ y ≤ 1}) := by
  have hgh := minkowski2_isLipGloballyHyperbolic
  obtain ⟨τ₀, hτ₀⟩ := exists_isCauchyTimeFunction_of_isLipGloballyHyperbolic hgh
  exact ⟨τ₀, hτ₀,
    isCompact_lipCausalFuture_inter_le_of_isCauchyTimeFunction hgh hτ₀ isCompact_singleton 1⟩

end Witness

end Lorentzian

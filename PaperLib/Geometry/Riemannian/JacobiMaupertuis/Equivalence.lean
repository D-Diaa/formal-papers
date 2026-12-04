module

public import PaperLib.Geometry.Riemannian.JacobiMaupertuis.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

/-!
# The Riemannian Jacobi–Maupertuis Equivalence Theorem

`C²` inverse-integral time-change lemmas, the Jacobi–Maupertuis metric
`g_JM = 2 (E₀ - V) g` on the open energy sublevel `{x : M | V x < E₀}`, and the forward and
backward Riemannian Jacobi–Maupertuis equivalence theorems relating Newtonian curves of total
energy `E₀` to geodesics of `g_JM`.

## Main declarations

* `TauCeti.Manifold.exists_contDiffOn_two_inverse_intervalIntegral_Icc`,
  `TauCeti.Manifold.exists_contDiffOn_two_inverse_intervalIntegral_of_isOpen`,
  `TauCeti.Manifold.exists_orderIso_contDiff_two_inverse_intervalIntegral`: `C²` inverse
  time-changes of accumulated positive `C¹` functions on compact intervals, open intervals, and `ℝ`.
* `TauCeti.Manifold.jacobiSublevel`, `TauCeti.Manifold.jacobiMaupertuisMetric`: the open sublevel
  `{x | V x < E₀}` equipped with `2 (E₀ - V) g`.
* `TauCeti.Manifold.isGeodesicCurveOn_jacobiMaupertuis_of_hasDerivWithinAt`,
  `TauCeti.Manifold.isGeodesicCurveOn_jacobiMaupertuis_Icc`,
  `TauCeti.Manifold.isGeodesicCurveOn_jacobiMaupertuis_of_isOpen`,
  `TauCeti.Manifold.isGeodesicCurve_jacobiMaupertuis_of_uniform_pos`: forward Jacobi–Maupertuis
  theorems.
* `TauCeti.Manifold.isNewtonianCurveOn_of_jacobiMaupertuis_hasDerivWithinAt`,
  `TauCeti.Manifold.isNewtonianCurveOn_of_jacobiMaupertuis_Icc`,
  `TauCeti.Manifold.isNewtonianCurveOn_of_jacobiMaupertuis_Icc_unit`,
  `TauCeti.Manifold.isNewtonianCurveOn_of_jacobiMaupertuis_of_isOpen`: backward Jacobi–Maupertuis
  theorems for nonzero-constant-speed (in particular unit-speed) geodesics of `g_JM`.
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. C² inverse-integral time-change lemmas -/

section TimeChangeLemmas

/-- `C²` inverse of the accumulated integral of a positive `C¹` function on a compact interval
`[a, b]`, mapping `[0, ∫_a^b w]` onto `[a, b]`. -/
theorem exists_contDiffOn_two_inverse_intervalIntegral_Icc
    {w : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hw : ContDiffOn ℝ 1 w (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < w t) :
    let L := ∫ r in a..b, w r
    0 < L ∧ ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ ContDiffOn ℝ 2 φ (Icc 0 L) ∧
      StrictMono φ ∧ MapsTo φ (Icc 0 L) (Icc a b) ∧ φ '' Icc 0 L = Icc a b ∧
      φ 0 = a ∧ φ L = b ∧ (∀ t ∈ Icc a b, φ (∫ r in a..t, w r) = t) ∧
      ∀ τ ∈ Icc 0 L, (∫ r in a..φ τ, w r) = τ ∧ HasDerivAt φ (w (φ τ))⁻¹ τ := by
  intro L
  have hL : 0 < L := intervalIntegral.integral_pos hab hw.continuousOn
    (fun t ht ↦ (hpos t (Ioc_subset_Icc_self ht)).le)
    ⟨a, left_mem_Icc.mpr hab.le, hpos a (left_mem_Icc.mpr hab.le)⟩
  obtain ⟨φ, hmono, hφC1, hleft, hright⟩ :=
    TauCeti.exists_contDiff_inverse_intervalIntegral hab.le hw.continuousOn hpos
  have hmaps : MapsTo φ (Icc 0 L) (Icc a b) := fun τ hτ ↦ (hright τ hτ).1
  have himage : φ '' Icc 0 L = Icc a b := by
    refine subset_antisymm hmaps.image_subset fun t ht ↦ ?_
    refine ⟨∫ r in a..t, w r, ⟨?_, ?_⟩, hleft t ht⟩
    · exact intervalIntegral.integral_nonneg ht.1 fun r hr ↦
        (hpos r ⟨hr.1, hr.2.trans ht.2⟩).le
    · exact intervalIntegral.integral_mono_interval (le_refl a) ht.1 ht.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
          (hpos r (Ioc_subset_Icc_self hr)).le :
          ∀ᵐ r ∂volume.restrict (Ioc a b), 0 ≤ w r)
        (hw.continuousOn.intervalIntegrable_of_Icc hab.le)
  have hφ0 : φ 0 = a := by
    have := hleft a (left_mem_Icc.mpr hab.le)
    simpa only [intervalIntegral.integral_same] using this
  have hφL : φ L = b := hleft b (right_mem_Icc.mpr hab.le)
  have hφC2 : ContDiffOn ℝ 2 φ (Icc 0 L) := by
    have hu : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨(hφC1.differentiable one_ne_zero).differentiableOn, by simp, ?_⟩
    have hderiv : EqOn (derivWithin φ (Icc 0 L)) (fun τ ↦ (w (φ τ))⁻¹) (Icc 0 L) := fun τ hτ ↦
      (hright τ hτ).2.2.hasDerivWithinAt.derivWithin (hu τ hτ)
    have hcomp : ContDiffOn ℝ 1 (fun τ ↦ (w (φ τ))⁻¹) (Icc 0 L) :=
      (hw.comp hφC1.contDiffOn hmaps).inv fun τ hτ ↦ (hpos (φ τ) (hmaps hτ)).ne'
    exact hcomp.congr hderiv
  exact ⟨hL, φ, hφC1, hφC2, hmono, hmaps, himage, hφ0, hφL, hleft,
    fun τ hτ ↦ ⟨(hright τ hτ).2.1, (hright τ hτ).2.2⟩⟩

/-- `C²` inverse of the accumulated integral of a positive `C¹` function on a nonempty open
preconnected set `s ⊆ ℝ` (an open interval). -/
theorem exists_contDiffOn_two_inverse_intervalIntegral_of_isOpen
    {w : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hs_ne : s.Nonempty) (hw : ContDiffOn ℝ 1 w s) (hpos : ∀ t ∈ s, 0 < w t) :
    ∃ (u : Set ℝ) (τ φ : ℝ → ℝ),
      IsOpen u ∧ IsPreconnected u ∧ u.Nonempty ∧
      ContDiffOn ℝ 2 τ s ∧ ContDiffOn ℝ 2 φ u ∧
      StrictMonoOn τ s ∧ StrictMonoOn φ u ∧
      MapsTo τ s u ∧ MapsTo φ u s ∧ τ '' s = u ∧ φ '' u = s ∧
      LeftInvOn φ τ s ∧ LeftInvOn τ φ u ∧
      (∀ t ∈ s, HasDerivAt τ (w t) t) ∧
      ∀ y ∈ u, HasDerivAt φ (w (φ y))⁻¹ y := by
  obtain ⟨t₀, ht₀⟩ := hs_ne
  let τ : ℝ → ℝ := fun t ↦ ∫ r in t₀..t, w r
  have hconv : Convex ℝ s := Real.convex_iff_isPreconnected.2 hs_conn
  have hmeas : ∀ t ∈ s, StronglyMeasurableAtFilter w (𝓝 t) :=
    hw.continuousOn.stronglyMeasurableAtFilter hs_open
  have hτ_deriv : ∀ t ∈ s, HasDerivAt τ (w t) t := fun t ht ↦ by
    have hint : IntervalIntegrable w volume t₀ t :=
      (hw.continuousOn.mono (hconv.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint (hmeas t ht)
      (hw.continuousOn.continuousAt (hs_open.mem_nhds ht))
  have hτ_cont : ContinuousOn τ s := fun t ht ↦ (hτ_deriv t ht).continuousAt.continuousWithinAt
  have hτ_mono : StrictMonoOn τ s :=
    strictMonoOn_of_hasDerivWithinAt_pos hconv hτ_cont
      (fun t ht ↦ (hτ_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hpos t (interior_subset ht))
  let u : Set ℝ := τ '' s
  have hu_ne : u.Nonempty := ⟨τ t₀, t₀, ht₀, rfl⟩
  have hu_conn : IsPreconnected u := hs_conn.image τ hτ_cont
  have hu_open : IsOpen u := by
    rw [Metric.isOpen_iff]
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hs_open t ht
    have hsub2 : Icc (t - δ / 2) (t + δ / 2) ⊆ s := fun r hr ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hr.1, hr.2])
    have himg : τ '' Ioo (t - δ / 2) (t + δ / 2) = Ioo (τ (t - δ / 2)) (τ (t + δ / 2)) :=
      (hτ_cont.mono hsub2).image_Ioo_of_strictMonoOn (by linarith) (hτ_mono.mono hsub2)
    have hy_mem : τ t ∈ Ioo (τ (t - δ / 2)) (τ (t + δ / 2)) := by
      rw [← himg]
      exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
    obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.1 isOpen_Ioo (τ t) hy_mem
    refine ⟨ε, hε, hε_ball.trans ?_⟩
    rw [← himg]
    exact image_mono (Ioo_subset_Icc_self.trans hsub2)
  let φ : ℝ → ℝ := Function.invFunOn τ s
  have hφ_maps : MapsTo φ u s := by
    rintro y ⟨t, ht, rfl⟩
    exact Function.invFunOn_mem ⟨t, ht, rfl⟩
  have hφτ : LeftInvOn φ τ s := hτ_mono.injOn.leftInvOn_invFunOn
  have hτφ : LeftInvOn τ φ u := by
    rintro y ⟨t, ht, rfl⟩
    exact Function.invFunOn_eq ⟨t, ht, rfl⟩
  have hφ_mono : StrictMonoOn φ u := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra! hle
    have hτ_le := hτ_mono.monotoneOn (hφ_maps hy₂) (hφ_maps hy₁) hle
    rw [hτφ hy₁, hτφ hy₂] at hτ_le
    exact hlt.not_ge hτ_le
  have hφ_cont : ∀ y ∈ u, ContinuousAt φ y := by
    rintro y ⟨t, ht, rfl⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hs_open t ht
    let δ := min (δ₀ / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos hε)
    have hsub : Icc (t - δ) (t + δ) ⊆ s := fun r hr ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hr.1, hr.2, min_le_left (δ₀ / 2) (ε / 2)])
    have himg : τ '' Ioo (t - δ) (t + δ) = Ioo (τ (t - δ)) (τ (t + δ)) :=
      (hτ_cont.mono hsub).image_Ioo_of_strictMonoOn (by linarith) (hτ_mono.mono hsub)
    have hy_mem : τ t ∈ Ioo (τ (t - δ)) (τ (t + δ)) := by
      rw [← himg]
      exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
    obtain ⟨η, hη, hη_ball⟩ := Metric.isOpen_iff.1 isOpen_Ioo (τ t) hy_mem
    refine ⟨η, hη, fun y' hy' ↦ ?_⟩
    have hy'_img : y' ∈ τ '' Ioo (t - δ) (t + δ) := himg ▸ hη_ball hy'
    obtain ⟨t', ht', rfl⟩ := hy'_img
    rw [hφτ (hsub (Ioo_subset_Icc_self ht')), hφτ ht, Real.dist_eq, abs_sub_lt_iff]
    have hδε : δ ≤ ε / 2 := min_le_right _ _
    constructor <;> linarith [ht'.1, ht'.2]
  have hφ_deriv : ∀ y ∈ u, HasDerivAt φ (w (φ y))⁻¹ y := fun y hy ↦
    HasDerivAt.of_local_left_inverse (hφ_cont y hy) (hτ_deriv (φ y) (hφ_maps hy))
      (hpos (φ y) (hφ_maps hy)).ne'
      (Filter.eventually_of_mem (hu_open.mem_nhds hy) fun _ hz ↦ hτφ hz)
  have hτ_C2 : ContDiffOn ℝ 2 τ s := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hs_open]
    refine ⟨fun t ht ↦ (hτ_deriv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hw.congr fun t ht ↦ (hτ_deriv t ht).deriv
  have hφ_C1 : ContDiffOn ℝ 1 φ u := by
    rw [contDiffOn_one_iff_derivWithin hu_open.uniqueDiffOn]
    refine ⟨fun y hy ↦ (hφ_deriv y hy).differentiableAt.differentiableWithinAt, ?_⟩
    have hderiv : EqOn (derivWithin φ u) (fun y ↦ (w (φ y))⁻¹) u := fun y hy ↦
      (hφ_deriv y hy).hasDerivWithinAt.derivWithin (hu_open.uniqueDiffOn y hy)
    refine ContinuousOn.congr ?_ hderiv
    exact (hw.continuousOn.comp (fun y hy ↦ (hφ_cont y hy).continuousWithinAt) hφ_maps).inv₀
      fun y hy ↦ (hpos (φ y) (hφ_maps hy)).ne'
  have hφ_C2 : ContDiffOn ℝ 2 φ u := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hu_open]
    refine ⟨fun y hy ↦ (hφ_deriv y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hderiv : EqOn (deriv φ) (fun y ↦ (w (φ y))⁻¹) u := fun y hy ↦ (hφ_deriv y hy).deriv
    exact ((hw.comp hφ_C1 hφ_maps).inv fun y hy ↦ (hpos (φ y) (hφ_maps hy)).ne').congr hderiv
  have hφ_img : φ '' u = s := by
    refine subset_antisymm hφ_maps.image_subset fun t ht ↦ ?_
    exact ⟨τ t, mem_image_of_mem τ ht, hφτ ht⟩
  exact ⟨u, τ, φ, hu_open, hu_conn, hu_ne, hτ_C2, hφ_C2, hτ_mono, hφ_mono,
    mapsTo_image τ s, hφ_maps, rfl, hφ_img, hφτ, hτφ, hτ_deriv, hφ_deriv⟩

/-- Global `C²` order isomorphism inverting the accumulated integral of a `C¹` function uniformly
bounded below by a positive constant. -/
theorem exists_orderIso_contDiff_two_inverse_intervalIntegral
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) {m : ℝ} (hm : 0 < m) (hwm : ∀ t, m ≤ w t) (a : ℝ) :
    ∃ ψ : ℝ ≃o ℝ, ContDiff ℝ 2 ψ ∧ (∀ t, ψ (∫ r in a..t, w r) = t) ∧
      (∀ s, (∫ r in a..ψ s, w r) = s) ∧ ∀ s, HasDerivAt ψ (w (ψ s))⁻¹ s := by
  obtain ⟨ψ, hC1, hleft, hright, hderiv⟩ :=
    TauCeti.exists_orderIso_contDiff_inverse_intervalIntegral hw.continuous hm hwm a
  have hC2 : ContDiff ℝ 2 ψ := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hC1.differentiable one_ne_zero, by simp, ?_⟩
    have heq : deriv ψ = fun s ↦ (w (ψ s))⁻¹ := funext fun s ↦ (hderiv s).deriv
    rw [heq]
    exact (hw.comp hC1).inv fun s ↦ (hm.trans_le (hwm (ψ s))).ne'
  exact ⟨ψ, hC2, hleft, hright, hderiv⟩

end TimeChangeLemmas

/-! ### 2. The Jacobi–Maupertuis metric and equivalence theorems -/

section JacobiMaupertuis

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The open energy sublevel `{x : M | V x < E₀}` for a continuous potential `V`. -/
@[expose] def jacobiSublevel (V : M → ℝ) (E₀ : ℝ) (hV : Continuous V) : Opens M :=
  ⟨{x : M | V x < E₀}, isOpen_lt hV continuous_const⟩

/-- Membership criterion for the open energy sublevel `{x : M | V x < E₀}`. -/
@[simp, grind =]
theorem mem_jacobiSublevel (V : M → ℝ) (E₀ : ℝ) (hV : Continuous V) (x : M) :
    x ∈ jacobiSublevel V E₀ hV ↔ V x < E₀ :=
  Iff.rfl

/-- Coercion of `jacobiSublevel V E₀ hV` to `Set M`. -/
@[simp, grind =]
theorem coe_jacobiSublevel (V : M → ℝ) (E₀ : ℝ) (hV : Continuous V) :
    (jacobiSublevel V E₀ hV : Set M) = {x : M | V x < E₀} :=
  rfl

variable [IsManifold I 1 M] {n : ℕ∞ω}

/-- The **Jacobi–Maupertuis Riemannian metric** `g_JM = 2 (E₀ - V) g` on the open sublevel
`{x : M | V x < E₀}` for a `C^n` metric `g` and `C^n` potential `V`. -/
@[expose] def jacobiMaupertuisMetric
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ) :
    Bundle.ContMDiffRiemannianMetric I n E
      (fun x : jacobiSublevel V E₀ hV.continuous ↦ TangentSpace I x) :=
  (g.restrictOpenTangentSpace (jacobiSublevel V E₀ hV.continuous)).rescale
    (fun x ↦ 2 * (E₀ - V x))
    (contMDiff_const.mul (contMDiff_const.sub (hV.comp contMDiff_subtype_val)))
    (fun x ↦ mul_pos two_pos (sub_pos.mpr x.2))

omit [FiniteDimensional ℝ E] in
/-- The inner product of the Jacobi–Maupertuis metric at `x` with `V x < E₀` is
`2 (E₀ - V x)` times the ambient `g`-inner product. -/
@[simp, grind =]
theorem jacobiMaupertuisMetric_inner
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    (x : jacobiSublevel V E₀ hV.continuous) (v w : TangentSpace I x) :
    (jacobiMaupertuisMetric g hV E₀).inner x v w =
      2 * (E₀ - V x) *
        g.inner x.1 (tangentSpaceOpenEquiv (I := I) x v) (tangentSpaceOpenEquiv (I := I) x w) := by
  simp [jacobiMaupertuisMetric]

private lemma isLocalRiemannianIsometry_toWithMetric_subtypeVal
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (U : Opens M) :
    IsLocalRiemannianIsometry I I
      (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric :
        WithMetric (g.restrictOpenTangentSpace U) → WithMetric g) := by
  refine ⟨WithMetric.contMDiff_toWithMetric.comp
    (contMDiff_subtype_val.comp WithMetric.contMDiff_ofWithMetric), fun x ↦ ?_, fun x v w ↦ ?_⟩
  · have h1 : HasMFDerivAt I I
        (WithMetric.ofWithMetric : WithMetric (g.restrictOpenTangentSpace U) → U)
        x (ContinuousLinearMap.id ℝ _) := WithMetric.hasMFDerivAt_ofWithMetric x
    have h2 : HasMFDerivAt I I (Subtype.val : U → M) x.ofWithMetric
        (tangentSpaceOpenEquiv (I := I) x.ofWithMetric).toContinuousLinearMap := by
      have hm := (contMDiff_subtype_val (I := I) (U := U) x.ofWithMetric).mdifferentiableAt
        one_ne_zero
      simpa only [mfderiv_subtype_val] using hm.hasMFDerivAt
    have h3 : HasMFDerivAt I I (WithMetric.toWithMetric g) (x.ofWithMetric : M)
        (ContinuousLinearMap.id ℝ _) := WithMetric.hasMFDerivAt_toWithMetric _
    have hcomp := (h3.comp x (h2.comp x h1)).mfderiv
    rw [hcomp]
    refine ⟨(tangentSpaceOpenEquiv (I := I) x.ofWithMetric).trans (ContinuousLinearEquiv.refl ℝ _),
      ?_⟩
    ext z
    rfl
  · have h1 : HasMFDerivAt I I
        (WithMetric.ofWithMetric : WithMetric (g.restrictOpenTangentSpace U) → U)
        x (ContinuousLinearMap.id ℝ _) := WithMetric.hasMFDerivAt_ofWithMetric x
    have h2 : HasMFDerivAt I I (Subtype.val : U → M) x.ofWithMetric
        (tangentSpaceOpenEquiv (I := I) x.ofWithMetric).toContinuousLinearMap := by
      have hm := (contMDiff_subtype_val (I := I) (U := U) x.ofWithMetric).mdifferentiableAt
        one_ne_zero
      simpa only [mfderiv_subtype_val] using hm.hasMFDerivAt
    have h3 : HasMFDerivAt I I (WithMetric.toWithMetric g) (x.ofWithMetric : M)
        (ContinuousLinearMap.id ℝ _) := WithMetric.hasMFDerivAt_toWithMetric _
    have hcomp := (h3.comp x (h2.comp x h1)).mfderiv
    rw [WithMetric.inner_def, WithMetric.inner_def]
    dsimp only [Function.comp_apply]
    rw [WithMetric.ofWithMetric_toWithMetric, hcomp, WithMetric.mfderiv_ofWithMetric,
      WithMetric.mfderiv_ofWithMetric]
    change g.inner x.ofWithMetric.1 (tangentSpaceOpenEquiv (I := I) x.ofWithMetric v)
        (tangentSpaceOpenEquiv (I := I) x.ofWithMetric w) =
      (g.restrictOpenTangentSpace U).inner x.ofWithMetric v w
    exact (Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner g U
      x.ofWithMetric v w).symm

private lemma mgradient_two_mul_sub
    {U : Opens M}
    (gU : Bundle.ContMDiffRiemannianMetric I n E (fun x : U ↦ TangentSpace I x))
    (V : M → ℝ) (E₀ : ℝ) (x : U) (hV : MDifferentiableAt I 𝓘(ℝ) (V ∘ Subtype.val) x) :
    let _ : RiemannianBundle (fun y : U ↦ TangentSpace I y) := ⟨gU.toRiemannianMetric⟩;
    mgradient I (fun y : U ↦ 2 * (E₀ - V y)) x = (-2 : ℝ) • mgradient I (V ∘ Subtype.val) x := by
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace I y) := ⟨gU.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left, inner_mgradient, inner_mgradient]
  let ψ : ℝ → ℝ := fun r ↦ 2 * (E₀ - r)
  have hψ : HasDerivAt ψ (-2 : ℝ) (V x.1) := by
    have h := ((hasDerivAt_const (V x.1) E₀).sub (hasDerivAt_id (V x.1))).const_mul 2
    simpa only [ψ, Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using h
  have hcomp : mvfderiv I (ψ ∘ (V ∘ Subtype.val)) x =
      deriv ψ (V x.1) • mvfderiv I (V ∘ Subtype.val) x :=
    mvfderiv_scalar_comp (I := I) hV hψ.differentiableAt
  change mvfderiv I (ψ ∘ (V ∘ Subtype.val)) x v = (-2 : ℝ) * mvfderiv I (V ∘ Subtype.val) x v
  rw [hcomp, smul_apply, hψ.deriv, smul_eq_mul]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
private lemma hasDerivWithinAt_jacobiFactor_comp
    {U : Opens M} {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (hn : 1 ≤ n) (E₀ : ℝ)
    {γ : ℝ → U} {s : Set ℝ} {t : ℝ} (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t) :
    HasDerivWithinAt (fun r ↦ 2 * (E₀ - V (γ r)))
      (mvfderiv I (fun y : U ↦ 2 * (E₀ - V y)) (γ t) (curveVelocityWithin I γ s t)) s t := by
  have hf : MDifferentiableAt I 𝓘(ℝ) (fun y : U ↦ 2 * (E₀ - V y)) (γ t) :=
    (contMDiff_const.mul (contMDiff_const.sub (hV.comp contMDiff_subtype_val))).mdifferentiableAt
      (one_pos.trans_le hn).ne'
  exact hasDerivWithinAt_comp_curve hf (hasMFDerivWithinAt_curveVelocityWithin hγ)

private lemma sub_mul_neg_two_smul_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a : ℝ} (ha : a * (-2 : ℝ) = -1) (v : V) :
    -v - a • ((-2 : ℝ) • v) = 0 := by
  rw [smul_smul, ha, neg_one_smul, sub_self]

private lemma jacobi_cancel_vector {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b c d e : ℝ} {x y : V} (h1 : a - b * c = 0) (h2 : b * d * e = -1) :
    a • x + b • (-(c • x) + d • (e • y)) = -y := by
  rw [smul_add, smul_neg, smul_smul, smul_smul, smul_smul, ← add_assoc, ← sub_eq_add_neg,
    ← sub_smul, h1, zero_smul, zero_add, h2, neg_one_smul]

private lemma eq_neg_add_of_add_sub_eq_zero {V : Type*} [AddCommGroup V]
    {a b c : V} (h : a + b - c = 0) : a = -b + c := by
  have h1 := eq_sub_of_add_eq (sub_eq_zero.mp h)
  rw [h1, sub_eq_add_neg, add_comm]

variable [IsManifold I 2 M]

private lemma norm_sq_curveVelocityWithin_jacobiMaupertuis
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {σ : ℝ → jacobiSublevel V E₀ hV.continuous} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hσ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I σ s t) :
    let U := jacobiSublevel V E₀ hV.continuous
    let gU := g.restrictOpenTangentSpace U
    let gJM := jacobiMaupertuisMetric g hV E₀
    ‖curveVelocityWithin I (WithMetric.toWithMetric gJM ∘ σ) s t‖ ^ 2 =
      2 * (E₀ - V (σ t)) *
        ‖curveVelocityWithin I (WithMetric.toWithMetric gU ∘ σ) s t‖ ^ 2 := by
  intro U gU gJM
  rw [norm_sq_curveVelocityWithin_toWithMetric gJM σ s t hs hσ,
    norm_sq_curveVelocityWithin_toWithMetric gU σ s t hs hσ,
    jacobiMaupertuisMetric_inner, Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner]

private lemma mfderiv_ofWithMetric_accelerationWithin_jacobiMaupertuis_comp
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {γ : ℝ → jacobiSublevel V E₀ hV.continuous} {s u : Set ℝ} {φ : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (hu : UniqueDiffOn ℝ u)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (hφ : ContDiffOn ℝ 2 φ u) (hmaps : MapsTo φ u s)
    {τ : ℝ} (hτ : τ ∈ u) :
    let U := jacobiSublevel V E₀ hV.continuous
    let gU := g.restrictOpenTangentSpace U
    let gJM := jacobiMaupertuisMetric g hV E₀
    let fJM : U → ℝ := fun x ↦ 2 * (E₀ - V x)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric gU ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric gJM ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
    mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gJM (γ (φ τ)))
        (accelerationWithin (leviCivitaConnection I (WithMetric gJM))
          (WithMetric.toWithMetric gJM ∘ (γ ∘ φ)) u τ) =
      (derivWithin (derivWithin φ u) u τ +
          derivWithin φ u τ ^ 2 * (fJM (γ (φ τ)))⁻¹ *
            mvfderiv I fJM (γ (φ τ)) (curveVelocityWithin I γ s (φ τ))) •
          curveVelocityWithin I γ s (φ τ) +
        derivWithin φ u τ ^ 2 •
          (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (γ (φ τ)))
              (accelerationWithin (leviCivitaConnection I (WithMetric gU))
                (WithMetric.toWithMetric gU ∘ γ) s (φ τ)) -
            ((2 * fJM (γ (φ τ)))⁻¹ *
              ‖curveVelocityWithin I (WithMetric.toWithMetric gU ∘ γ) s (φ τ)‖ ^ 2) •
              mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (γ (φ τ)))
                (mgradient I (fJM ∘ WithMetric.ofWithMetric)
                  (WithMetric.toWithMetric gU (γ (φ τ))))) :=
  mfderiv_ofWithMetric_accelerationWithin_rescale_comp (g.restrictOpenTangentSpace _) hn
    (contMDiff_const.mul (contMDiff_const.sub (hV.comp contMDiff_subtype_val)))
    (fun x ↦ mul_pos two_pos (sub_pos.mpr x.2)) hs hu hγ hφ hmaps hτ

/-- **Forward Jacobi–Maupertuis theorem (differential time-change form).** Let `γ` be a
Newtonian curve on `s` with constant total energy `E₀` lying in `{V < E₀}`, and let `φ` be any
`C²` map on `u` into `s` solving `φ'(τ) = (2 (E₀ - V (γ (φ τ))))⁻¹`. Then any lift of `γ ∘ φ`
to `WithMetric (jacobiMaupertuisMetric g hV E₀)` is a unit-speed geodesic on `u`. -/
theorem isGeodesicCurveOn_jacobiMaupertuis_of_hasDerivWithinAt
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {γ : ℝ → M} {s u : Set ℝ} {φ : ℝ → ℝ}
    (hγ : let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
      IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g ∘ γ) s)
    (hE : ∀ t ∈ s, newtonianEnergy I (V ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g ∘ γ) s t = E₀)
    (hsub : ∀ t ∈ s, V (γ t) < E₀)
    (hu : UniqueDiffOn ℝ u) (hφ : ContDiffOn ℝ 2 φ u) (hmaps : MapsTo φ u s)
    (hφ_deriv : ∀ τ ∈ u, HasDerivWithinAt φ (2 * (E₀ - V (γ (φ τ))))⁻¹ u τ)
    (σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀))
    (hσ_eq : ∀ τ ∈ u, (σ τ).ofWithMetric.1 = γ (φ τ)) :
    let _ : IsContMDiffRiemannianBundle I 1 E
        (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
    IsGeodesicCurveOn I σ u ∧ ∀ τ ∈ u, ‖curveVelocityWithin I σ u τ‖ = 1 := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  let U := jacobiSublevel V E₀ hV.continuous
  let gU := g.restrictOpenTangentSpace U
  let gJM := jacobiMaupertuisMetric g hV E₀
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric gU ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric gJM ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · have hu_empty : u = ∅ := eq_empty_of_subset_empty hmaps
    rw [hu_empty]
    exact ⟨⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩, fun _ h ↦ h.elim⟩
  let γU : ℝ → U := fun t ↦ if h : V (γ t) < E₀ then ⟨γ t, h⟩ else ⟨γ t₀, hsub t₀ ht₀⟩
  have hγU_val : EqOn (Subtype.val ∘ γU) γ s := fun t ht ↦ by
    dsimp only [Function.comp_apply, γU]
    split_ifs with h
    · rfl
    · exact absurd (hsub t ht) h
  have hγU_coe : ∀ t ∈ s, (γU t).1 = γ t := hγU_val
  have hγ_M : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s := by
    have h := (WithMetric.contMDiff_ofWithMetric (g := g) (k := 2)).comp_contMDiffOn hγ.contMDiffOn
    simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using h
  have hγU_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γU s :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff U γU s).mp (hγ_M.congr hγU_val)
  have hι := isLocalRiemannianIsometry_toWithMetric_subtypeVal g U
  have hγ_g_eq : EqOn (WithMetric.toWithMetric g ∘ Subtype.val ∘ γU) (WithMetric.toWithMetric g ∘ γ)
      s := fun t ht ↦ congrArg (WithMetric.toWithMetric g) (hγU_val ht)
  have hγ_g' : IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g ∘ Subtype.val ∘ γU) s := hγ.congr hγ_g_eq
  have hγ_gU_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (WithMetric.toWithMetric gU ∘ γU) s :=
    (WithMetric.contMDiff_toWithMetric (g := gU)).comp_contMDiffOn hγU_C2
  have hV_diff : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) (V ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g (γU t).1) := fun t _ ↦
    (hV.comp WithMetric.contMDiff_ofWithMetric).mdifferentiableAt (one_pos.trans_le hn).ne'
  have hγ_gU_newt : IsNewtonianCurveOn I
      ((V ∘ WithMetric.ofWithMetric) ∘ (WithMetric.toWithMetric g ∘ Subtype.val ∘
        WithMetric.ofWithMetric)) (WithMetric.toWithMetric gU ∘ γU) s := by
    refine (hι.isNewtonianCurveOn_comp_iff hγ_gU_C2 fun t ht ↦ hV_diff t ht).mp ?_
    have hfn : (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric) ∘
        (WithMetric.toWithMetric gU ∘ γU) = WithMetric.toWithMetric g ∘ Subtype.val ∘ γU := by
      ext t; simp [WithMetric.ofWithMetric_toWithMetric]
    change IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric)
      ((WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric) ∘
        (WithMetric.toWithMetric gU ∘ γU)) s
    rw [hfn]
    exact hγ_g'
  have hE_gU : ∀ t ∈ s, ‖curveVelocityWithin I (WithMetric.toWithMetric gU ∘ γU) s t‖ ^ 2 =
      2 * (E₀ - V (γU t)) := fun t ht ↦ by
    have hcomp := hι.newtonianEnergy_comp (V := V ∘ WithMetric.ofWithMetric)
      (γ := WithMetric.toWithMetric gU ∘ γU)
      (hγ.uniqueDiffOn t ht) (hγ_gU_C2.mdifferentiableOn two_ne_zero t ht)
    have hlift : curveVelocityLiftWithin I (WithMetric.toWithMetric g ∘ Subtype.val ∘ γU) s t =
        curveVelocityLiftWithin I (WithMetric.toWithMetric g ∘ γ) s t :=
      Filter.EventuallyEq.curveVelocityLiftWithin_eq
        (eventually_mem_nhdsWithin.mono fun r hr ↦ hγ_g_eq hr) (hγ_g_eq ht)
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply] at hlift
    have hnorm_vel : ‖curveVelocityWithin I (WithMetric.toWithMetric g ∘ Subtype.val ∘ γU) s t‖ =
        ‖curveVelocityWithin I (WithMetric.toWithMetric g ∘ γ) s t‖ :=
      congrArg (fun p : TangentBundle I (WithMetric g) ↦ ‖p.2‖) hlift
    have hE' : newtonianEnergy I (V ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric g ∘ Subtype.val ∘ γU) s t = E₀ := by
      have hV_eq :
          (V ∘ WithMetric.ofWithMetric) ((WithMetric.toWithMetric g ∘ Subtype.val ∘ γU) t) =
            (V ∘ WithMetric.ofWithMetric) ((WithMetric.toWithMetric g ∘ γ) t) := by
        dsimp only [Function.comp_apply]
        rw [hγU_coe t ht]
      rw [newtonianEnergy_def, hnorm_vel, hV_eq, ← newtonianEnergy_def]
      exact hE t ht
    have hfn : (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric) ∘
        (WithMetric.toWithMetric gU ∘ γU) = WithMetric.toWithMetric g ∘ Subtype.val ∘ γU := by
      ext r; simp [WithMetric.ofWithMetric_toWithMetric]
    have heq_nrg : newtonianEnergy I
        ((V ∘ WithMetric.ofWithMetric) ∘
          (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric))
        (WithMetric.toWithMetric gU ∘ γU) s t = E₀ := by
      rw [← hcomp, hfn]
      exact hE'
    rw [newtonianEnergy_def] at heq_nrg
    dsimp only [Function.comp_apply] at heq_nrg
    linarith
  let fJM : U → ℝ := fun x ↦ 2 * (E₀ - V x)
  have hfJM_C : ContMDiff I 𝓘(ℝ) n fJM :=
    contMDiff_const.mul (contMDiff_const.sub (hV.comp contMDiff_subtype_val))
  have hfJM_pos : ∀ x : U, 0 < fJM x := fun x ↦ mul_pos two_pos (sub_pos.mpr x.2)
  have hσ_eq_JM : EqOn σ (WithMetric.toWithMetric gJM ∘ (γU ∘ φ)) u := fun τ hτ ↦ by
    apply WithMetric.ofWithMetric_injective
    apply Subtype.ext
    rw [hσ_eq τ hτ]
    dsimp only [Function.comp_apply]
    exact (hγU_val (hmaps hτ)).symm
  have h_geo_JM : IsGeodesicCurveOn I (WithMetric.toWithMetric gJM ∘ (γU ∘ φ)) u := by
    refine ⟨hu, (WithMetric.contMDiff_toWithMetric (g := gJM)).comp_contMDiffOn
        (hγU_C2.comp hφ.contMDiffOn hmaps), fun τ hτ ↦ ?_⟩
    have hinj : Function.Injective (mfderiv I I (WithMetric.ofWithMetric : WithMetric gJM → U)
        ((WithMetric.toWithMetric gJM ∘ (γU ∘ φ)) τ)) := by
      rw [WithMetric.mfderiv_ofWithMetric]
      exact Function.injective_id
    apply hinj
    rw [map_zero]
    have hacc_comp := mfderiv_ofWithMetric_accelerationWithin_jacobiMaupertuis_comp g hn hV E₀
      hγ.uniqueDiffOn hu hγU_C2 hφ hmaps hτ
    dsimp only at hacc_comp
    refine hacc_comp.trans ?_
    have hφ' : derivWithin φ u τ = (fJM (γU (φ τ)))⁻¹ := by
      have h1 := (hφ_deriv τ hτ).derivWithin (hu τ hτ)
      dsimp only [fJM]
      rw [hγU_coe (φ τ) (hmaps hτ)]
      exact h1
    have hderiv_eq : EqOn (derivWithin φ u) (fun r ↦ (fJM (γU (φ r)))⁻¹) u := fun r hr ↦ by
      have h1 := (hφ_deriv r hr).derivWithin (hu r hr)
      dsimp only [fJM]
      rw [hγU_coe (φ r) (hmaps hr)]
      exact h1
    have hcomp_deriv : HasDerivWithinAt (fun r ↦ fJM (γU (φ r)))
        (mvfderiv I fJM (γU (φ τ)) (curveVelocityWithin I γU s (φ τ)) *
          derivWithin φ u τ) u τ := by
      have hf1 : HasDerivWithinAt (fun t ↦ fJM (γU t))
          (mvfderiv I fJM (γU (φ τ)) (curveVelocityWithin I γU s (φ τ))) s (φ τ) :=
        hasDerivWithinAt_jacobiFactor_comp hV hn E₀
          (hγU_C2.mdifferentiableOn two_ne_zero (φ τ) (hmaps hτ))
      have hφw : HasDerivWithinAt φ (derivWithin φ u τ) u τ := by
        refine (hφ_deriv τ hτ).congr_deriv ?_
        rw [hφ']
        dsimp only [fJM]
        rw [hγU_coe (φ τ) (hmaps hτ)]
      exact hf1.comp τ hφw hmaps
    have hinv_deriv : HasDerivWithinAt (fun r ↦ (fJM (γU (φ r)))⁻¹)
        (-(mvfderiv I fJM (γU (φ τ)) (curveVelocityWithin I γU s (φ τ)) *
            derivWithin φ u τ) / (fJM (γU (φ τ))) ^ 2) u τ :=
      hcomp_deriv.inv (hfJM_pos _).ne'
    have hφ'' : derivWithin (derivWithin φ u) u τ =
        -(mvfderiv I fJM (γU (φ τ)) (curveVelocityWithin I γU s (φ τ)) *
            derivWithin φ u τ) / (fJM (γU (φ τ))) ^ 2 := by
      rw [derivWithin_congr hderiv_eq (hderiv_eq hτ)]
      exact hinv_deriv.derivWithin (hu τ hτ)
    have htang : derivWithin (derivWithin φ u) u τ +
        derivWithin φ u τ ^ 2 * (fJM (γU (φ τ)))⁻¹ *
          mvfderiv I fJM (γU (φ τ)) (curveVelocityWithin I γU s (φ τ)) = 0 := by
      rw [hφ'', hφ']
      have hpos : fJM (γU (φ τ)) ≠ 0 := (hfJM_pos _).ne'
      field_simp
      ring
    have hnormal : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (γU (φ τ)))
          (accelerationWithin (leviCivitaConnection I (WithMetric gU))
            (WithMetric.toWithMetric gU ∘ γU) s (φ τ)) -
        ((2 * fJM (γU (φ τ)))⁻¹ *
            ‖curveVelocityWithin I (WithMetric.toWithMetric gU ∘ γU) s (φ τ)‖ ^ 2) •
          mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (γU (φ τ)))
            (mgradient I (fJM ∘ WithMetric.ofWithMetric)
              (WithMetric.toWithMetric gU (γU (φ τ)))) = 0 := by
      have hnewt := hγ_gU_newt.accelerationWithin_eq_neg_mgradient (φ τ) (hmaps hτ)
      have hacc_eq : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (γU (φ τ)))
          (accelerationWithin (leviCivitaConnection I (WithMetric gU))
            (WithMetric.toWithMetric gU ∘ γU) s (φ τ)) =
          -(let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩;
            mgradient I (V ∘ Subtype.val) (γU (φ τ))) := by
        rw [hnewt, map_neg]
        congr 1
        have hfn : ((V ∘ WithMetric.ofWithMetric) ∘
            (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric) :
              WithMetric gU → ℝ) =
            (V ∘ Subtype.val) ∘ WithMetric.ofWithMetric := rfl
        rw [hfn]
        exact mfderiv_ofWithMetric_mgradient gU (V ∘ Subtype.val) (γU (φ τ))
      have hgrad_fJM : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (γU (φ τ)))
          (mgradient I (fJM ∘ WithMetric.ofWithMetric)
            (WithMetric.toWithMetric gU (γU (φ τ)))) =
          (-2 : ℝ) •
            (let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩;
             mgradient I (V ∘ Subtype.val) (γU (φ τ))) := by
        rw [mfderiv_ofWithMetric_mgradient gU fJM (γU (φ τ))]
        exact mgradient_two_mul_sub gU V E₀ (γU (φ τ))
          ((hV.comp contMDiff_subtype_val).mdifferentiableAt (one_pos.trans_le hn).ne')
      rw [hacc_eq, hgrad_fJM, hE_gU (φ τ) (hmaps hτ)]
      refine sub_mul_neg_two_smul_eq_zero ?_ _
      change ((2 * fJM (γU (φ τ)))⁻¹ * fJM (γU (φ τ))) * (-2 : ℝ) = -1
      have hpos : fJM (γU (φ τ)) ≠ 0 := (hfJM_pos _).ne'
      field_simp
    rw [htang, zero_smul, zero_add, hnormal, smul_zero]
  refine ⟨h_geo_JM.congr hσ_eq_JM, fun τ hτ ↦ ?_⟩
  have hlift_σ : curveVelocityLiftWithin I σ u τ =
      curveVelocityLiftWithin I (WithMetric.toWithMetric gJM ∘ (γU ∘ φ)) u τ :=
    Filter.EventuallyEq.curveVelocityLiftWithin_eq
      (eventually_mem_nhdsWithin.mono fun r hr ↦ hσ_eq_JM hr) (hσ_eq_JM hτ)
  rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply] at hlift_σ
  have hnorm_σ : ‖curveVelocityWithin I σ u τ‖ =
      ‖curveVelocityWithin I (WithMetric.toWithMetric gJM ∘ (γU ∘ φ)) u τ‖ :=
    congrArg (fun p : TangentBundle I (WithMetric gJM) ↦ ‖p.2‖) hlift_σ
  rw [hnorm_σ, ← Real.sqrt_sq (norm_nonneg _)]
  suffices hsq : ‖curveVelocityWithin I (WithMetric.toWithMetric gJM ∘ (γU ∘ φ)) u τ‖ ^ 2 = 1 by
    rw [hsq, Real.sqrt_one]
  have hφ' : derivWithin φ u τ = (fJM (γU (φ τ)))⁻¹ := by
    have h1 := (hφ_deriv τ hτ).derivWithin (hu τ hτ)
    dsimp only [fJM]
    rw [hγU_coe (φ τ) (hmaps hτ)]
    exact h1
  have hφw : HasDerivWithinAt φ (derivWithin φ u τ) u τ := by
    refine (hφ_deriv τ hτ).congr_deriv ?_
    rw [hφ']
    dsimp only [fJM]
    rw [hγU_coe (φ τ) (hmaps hτ)]
  have hvel_comp : curveVelocityWithin I (WithMetric.toWithMetric gJM ∘ (γU ∘ φ)) u τ =
      derivWithin φ u τ •
        curveVelocityWithin I (WithMetric.toWithMetric gJM ∘ γU) s (φ τ) := by
    change curveVelocityWithin I ((WithMetric.toWithMetric gJM ∘ γU) ∘ φ) u τ = _
    exact curveVelocityWithin_comp hφw hmaps
      (((WithMetric.contMDiff_toWithMetric (g := gJM)).comp_contMDiffOn
        hγU_C2).mdifferentiableOn two_ne_zero (φ τ) (hmaps hτ)) (hu τ hτ)
  rw [hvel_comp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sq_curveVelocityWithin_jacobiMaupertuis g hV E₀ (hγ.uniqueDiffOn (φ τ) (hmaps hτ))
      (hγU_C2.mdifferentiableOn two_ne_zero (φ τ) (hmaps hτ)),
    hE_gU (φ τ) (hmaps hτ), hφ']
  change (fJM (γU (φ τ)))⁻¹ ^ 2 * (fJM (γU (φ τ)) * fJM (γU (φ τ))) = 1
  have hpos : fJM (γU (φ τ)) ≠ 0 := (hfJM_pos _).ne'
  field_simp

private lemma contDiffOn_jacobiWeight_of_isNewtonianCurveOn
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ) {γ : ℝ → M} {s : Set ℝ}
    (hγ : let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
      IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g ∘ γ) s) :
    ContDiffOn ℝ 1 (fun t ↦ 2 * (E₀ - V (γ t))) s := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  have hγ_M : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s := by
    have h := (WithMetric.contMDiff_ofWithMetric (g := g) (k := 2)).comp_contMDiffOn
      hγ.contMDiffOn
    simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using h
  rw [← contMDiffOn_iff_contDiffOn]
  exact contMDiffOn_const.mul (contMDiffOn_const.sub
    (((hV.of_le hn).contMDiffOn (s := univ)).comp (hγ_M.of_le one_le_two) (mapsTo_univ γ s)))

/-- **Forward Jacobi–Maupertuis theorem on a compact interval `[a, b]`.** Every Newtonian curve
`γ` on `[a, b]` (`a < b`) with constant total energy `E₀` and `V (γ t) < E₀` admits a strictly
increasing `C²` time-change `φ : [0, L] → [a, b]` (with `L = ∫_a^b 2 (E₀ - V (γ t)) dt`) such
that `γ ∘ φ` lifts to a unit-speed geodesic of `jacobiMaupertuisMetric g hV E₀` on `[0, L]`. -/
theorem isGeodesicCurveOn_jacobiMaupertuis_Icc
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
      IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g ∘ γ) (Icc a b))
    (hE : ∀ t ∈ Icc a b, newtonianEnergy I (V ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g ∘ γ) (Icc a b) t = E₀)
    (hsub : ∀ t ∈ Icc a b, V (γ t) < E₀) :
    let L := ∫ t in a..b, 2 * (E₀ - V (γ t))
    let _ : IsContMDiffRiemannianBundle I 1 E
        (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
    0 < L ∧ ∃ (φ : ℝ → ℝ) (σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀)),
      ContDiff ℝ 1 φ ∧ ContDiffOn ℝ 2 φ (Icc 0 L) ∧
      StrictMono φ ∧ MapsTo φ (Icc 0 L) (Icc a b) ∧ φ '' Icc 0 L = Icc a b ∧
      φ 0 = a ∧ φ L = b ∧ (∀ τ ∈ Icc 0 L, HasDerivAt φ (2 * (E₀ - V (γ (φ τ))))⁻¹ τ) ∧
      (∀ τ ∈ Icc 0 L, (σ τ).ofWithMetric.1 = γ (φ τ)) ∧
      IsGeodesicCurveOn I σ (Icc 0 L) ∧
      ∀ τ ∈ Icc 0 L, ‖curveVelocityWithin I σ (Icc 0 L) τ‖ = 1 := by
  intro L
  have hw := contDiffOn_jacobiWeight_of_isNewtonianCurveOn g hn hV E₀ hγ
  have hpos : ∀ t ∈ Icc a b, 0 < 2 * (E₀ - V (γ t)) := fun t ht ↦
    mul_pos two_pos (sub_pos.mpr (hsub t ht))
  obtain ⟨hL, φ, hφC1, hφC2, hmono, hmaps, himage, hφ0, hφL, _, hright⟩ :=
    exists_contDiffOn_two_inverse_intervalIntegral_Icc hab hw hpos
  let σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀) := fun τ ↦
    WithMetric.toWithMetric (jacobiMaupertuisMetric g hV E₀)
      (if h : V (γ (φ τ)) < E₀ then ⟨γ (φ τ), h⟩ else ⟨γ a, hsub a (left_mem_Icc.mpr hab.le)⟩)
  have hσ_eq : ∀ τ ∈ Icc 0 L, (σ τ).ofWithMetric.1 = γ (φ τ) := fun τ hτ ↦ by
    dsimp only [σ]
    split_ifs with h
    · rfl
    · exact absurd (hsub (φ τ) (hmaps hτ)) h
  obtain ⟨hgeo, hunit⟩ := isGeodesicCurveOn_jacobiMaupertuis_of_hasDerivWithinAt g hn hV E₀ hγ hE
    hsub (uniqueDiffOn_Icc hL) hφC2 hmaps (fun τ hτ ↦ (hright τ hτ).2.hasDerivWithinAt) σ hσ_eq
  exact ⟨hL, φ, σ, hφC1, hφC2, hmono, hmaps, himage, hφ0, hφL, fun τ hτ ↦ (hright τ hτ).2,
    hσ_eq, hgeo, hunit⟩

/-- **Forward Jacobi–Maupertuis theorem on an open interval / open preconnected set.** Every
Newtonian curve `γ` on a nonempty open preconnected set `s ⊆ ℝ` with constant total energy `E₀`
and `V (γ t) < E₀` admits a strictly increasing `C²` time-change `φ : u → s` onto a nonempty open
preconnected set `u ⊆ ℝ` lifting `γ ∘ φ` to a unit-speed geodesic of `jacobiMaupertuisMetric`. -/
theorem isGeodesicCurveOn_jacobiMaupertuis_of_isOpen
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {γ : ℝ → M} {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hs_ne : s.Nonempty)
    (hγ : let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
      IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g ∘ γ) s)
    (hE : ∀ t ∈ s, newtonianEnergy I (V ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g ∘ γ) s t = E₀)
    (hsub : ∀ t ∈ s, V (γ t) < E₀) :
    let _ : IsContMDiffRiemannianBundle I 1 E
        (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
    ∃ (u : Set ℝ) (φ : ℝ → ℝ) (σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀)),
      IsOpen u ∧ IsPreconnected u ∧ u.Nonempty ∧
      ContDiffOn ℝ 2 φ u ∧ StrictMonoOn φ u ∧ MapsTo φ u s ∧ φ '' u = s ∧
      (∀ τ ∈ u, HasDerivAt φ (2 * (E₀ - V (γ (φ τ))))⁻¹ τ) ∧
      (∀ τ ∈ u, (σ τ).ofWithMetric.1 = γ (φ τ)) ∧
      IsGeodesicCurveOn I σ u ∧ ∀ τ ∈ u, ‖curveVelocityWithin I σ u τ‖ = 1 := by
  let t₀ := hs_ne.some
  have ht₀ : t₀ ∈ s := hs_ne.some_mem
  have hw := contDiffOn_jacobiWeight_of_isNewtonianCurveOn g hn hV E₀ hγ
  have hpos : ∀ t ∈ s, 0 < 2 * (E₀ - V (γ t)) := fun t ht ↦
    mul_pos two_pos (sub_pos.mpr (hsub t ht))
  obtain ⟨u, _, φ, hu_open, hu_conn, hu_ne, _, hφ_C2, _, hφ_mono, _, hφ_maps, _, hφ_img, _, _,
      _, hφ_deriv⟩ :=
    exists_contDiffOn_two_inverse_intervalIntegral_of_isOpen hs_open hs_conn hs_ne hw hpos
  let σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀) := fun τ ↦
    WithMetric.toWithMetric (jacobiMaupertuisMetric g hV E₀)
      (if h : V (γ (φ τ)) < E₀ then ⟨γ (φ τ), h⟩ else ⟨γ t₀, hsub t₀ ht₀⟩)
  have hσ_eq : ∀ τ ∈ u, (σ τ).ofWithMetric.1 = γ (φ τ) := fun τ hτ ↦ by
    dsimp only [σ]
    split_ifs with h
    · rfl
    · exact absurd (hsub (φ τ) (hφ_maps hτ)) h
  obtain ⟨hgeo, hunit⟩ := isGeodesicCurveOn_jacobiMaupertuis_of_hasDerivWithinAt g hn hV E₀ hγ hE
    hsub hu_open.uniqueDiffOn hφ_C2 hφ_maps (fun τ hτ ↦ (hφ_deriv τ hτ).hasDerivWithinAt) σ
    hσ_eq
  exact ⟨u, φ, σ, hu_open, hu_conn, hu_ne, hφ_C2, hφ_mono, hφ_maps, hφ_img, hφ_deriv, hσ_eq,
    hgeo, hunit⟩

/-- **Global forward Jacobi–Maupertuis theorem** when `2 (E₀ - V (γ t)) ≥ m > 0` for all `t ∈ ℝ`,
yielding a global unit-speed all-time geodesic on `ℝ` via a `C²` order isomorphism of `ℝ`. -/
theorem isGeodesicCurve_jacobiMaupertuis_of_uniform_pos
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {γ : ℝ → M}
    (hγ : let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
      IsNewtonianCurve I (V ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g ∘ γ))
    (hE : ∀ t : ℝ, newtonianEnergy I (V ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g ∘ γ) univ t = E₀)
    {m : ℝ} (hm : 0 < m) (hbound : ∀ t : ℝ, m ≤ 2 * (E₀ - V (γ t))) :
    let _ : IsContMDiffRiemannianBundle I 1 E
        (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
    ∃ (φ : ℝ ≃o ℝ) (σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀)),
      ContDiff ℝ 2 φ ∧ (∀ τ : ℝ, HasDerivAt φ (2 * (E₀ - V (γ (φ τ))))⁻¹ τ) ∧
      (∀ τ : ℝ, (σ τ).ofWithMetric.1 = γ (φ τ)) ∧
      IsGeodesicCurve I σ ∧ ∀ τ : ℝ, ‖curveVelocity I σ τ‖ = 1 := by
  let _ : IsContMDiffRiemannianBundle I 1 E
      (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  have hsub : ∀ t ∈ (univ : Set ℝ), V (γ t) < E₀ := fun t _ ↦ by linarith [hbound t]
  have hw : ContDiff ℝ 1 (fun t ↦ 2 * (E₀ - V (γ t))) :=
    contDiffOn_univ.mp (contDiffOn_jacobiWeight_of_isNewtonianCurveOn g hn hV E₀ hγ)
  obtain ⟨φ, hφC2, _, _, hderiv⟩ :=
    exists_orderIso_contDiff_two_inverse_intervalIntegral hw hm hbound 0
  let σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀) := fun τ ↦
    WithMetric.toWithMetric (jacobiMaupertuisMetric g hV E₀) ⟨γ (φ τ), hsub (φ τ) (mem_univ _)⟩
  have hσ_eq : ∀ τ ∈ (univ : Set ℝ), (σ τ).ofWithMetric.1 = γ (φ τ) := fun _ _ ↦ rfl
  obtain ⟨hgeo, hunit⟩ := isGeodesicCurveOn_jacobiMaupertuis_of_hasDerivWithinAt g hn hV E₀ hγ
    (fun t _ ↦ hE t) hsub uniqueDiffOn_univ hφC2.contDiffOn (mapsTo_univ _ _)
    (fun τ _ ↦ (hderiv τ).hasDerivWithinAt) σ hσ_eq
  exact ⟨φ, σ, hφC2, hderiv, fun τ ↦ hσ_eq τ (mem_univ _),
    (isGeodesicCurveOn_univ (I := I)).mp hgeo,
    fun τ ↦ by simpa only [curveVelocityWithin_univ] using hunit τ (mem_univ _)⟩

/-- **Backward Jacobi–Maupertuis theorem (differential time-change form, general speed `c > 0`).**
Let `σ` be a geodesic of `WithMetric (jacobiMaupertuisMetric g hV E₀)` on `u` with constant
nonzero speed `c > 0`, and let `ψ` be any `C²` map on `s` into `u` solving
`ψ'(t) = 2 (E₀ - V (σ (ψ t))) / c`. Then `toWithMetric g ∘ Subtype.val ∘ ofWithMetric ∘ σ ∘ ψ`
is a Newtonian curve on `s` with constant total energy `E₀`. -/
theorem isNewtonianCurveOn_of_jacobiMaupertuis_hasDerivWithinAt
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀)} {u s : Set ℝ} {c : ℝ} {ψ : ℝ → ℝ}
    (hσ :
      let _ : IsContMDiffRiemannianBundle I 1 E
          (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      IsGeodesicCurveOn I σ u)
    (hc : 0 < c)
    (hspeed : ∀ τ ∈ u, ‖curveVelocityWithin I σ u τ‖ = c)
    (hs : UniqueDiffOn ℝ s) (hψ : ContDiffOn ℝ 2 ψ s) (hmaps : MapsTo ψ s u)
    (hψ_deriv : ∀ t ∈ s,
      HasDerivWithinAt ψ (2 * (E₀ - V (σ (ψ t)).ofWithMetric.1) / c) s t) :
    let γ : ℝ → WithMetric g :=
      fun t ↦ WithMetric.toWithMetric g (σ (ψ t)).ofWithMetric.1
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
    IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric) γ s ∧
      ∀ t ∈ s, newtonianEnergy I (V ∘ WithMetric.ofWithMetric) γ s t = E₀ := by
  let U := jacobiSublevel V E₀ hV.continuous
  let gU := g.restrictOpenTangentSpace U
  let gJM := jacobiMaupertuisMetric g hV E₀
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric gU ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric gJM ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  let σU : ℝ → U := fun τ ↦ (σ τ).ofWithMetric
  have hσU_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 σU u :=
    (WithMetric.contMDiff_ofWithMetric (g := gJM) (k := 2)).comp_contMDiffOn hσ.contMDiffOn
  have hσ_JM_eq : WithMetric.toWithMetric gJM ∘ σU = σ := by
    ext τ; simp [σU, WithMetric.toWithMetric_ofWithMetric]
  have hσ_gU_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (WithMetric.toWithMetric gU ∘ σU) u :=
    (WithMetric.contMDiff_toWithMetric (g := gU)).comp_contMDiffOn hσU_C2
  let fJM : U → ℝ := fun x ↦ 2 * (E₀ - V x)
  have hfJM_C : ContMDiff I 𝓘(ℝ) n fJM :=
    contMDiff_const.mul (contMDiff_const.sub (hV.comp contMDiff_subtype_val))
  have hfJM_pos : ∀ x : U, 0 < fJM x := fun x ↦ mul_pos two_pos (sub_pos.mpr x.2)
  have hspeed_gU : ∀ τ ∈ u,
      ‖curveVelocityWithin I (WithMetric.toWithMetric gU ∘ σU) u τ‖ ^ 2 =
        c ^ 2 / fJM (σU τ) := fun τ hτ ↦ by
    have hJM := norm_sq_curveVelocityWithin_jacobiMaupertuis g hV E₀ (hσ.uniqueDiffOn τ hτ)
      (hσU_C2.mdifferentiableOn two_ne_zero τ hτ)
    dsimp only at hJM
    rw [hσ_JM_eq, hspeed τ hτ] at hJM
    have hpos : fJM (σU τ) ≠ 0 := (hfJM_pos _).ne'
    change c ^ 2 = fJM (σU τ) * ‖curveVelocityWithin I (WithMetric.toWithMetric gU ∘ σU) u τ‖ ^ 2
      at hJM
    field_simp
    linarith
  let γU : ℝ → U := σU ∘ ψ
  have hγU_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γU s := hσU_C2.comp hψ.contMDiffOn hmaps
  have hγ_gU_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (WithMetric.toWithMetric gU ∘ γU) s :=
    (WithMetric.contMDiff_toWithMetric (g := gU)).comp_contMDiffOn hγU_C2
  have hι := isLocalRiemannianIsometry_toWithMetric_subtypeVal g U
  have hV_diff : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) (V ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g (γU t).1) := fun t _ ↦
    (hV.comp WithMetric.contMDiff_ofWithMetric).mdifferentiableAt (one_pos.trans_le hn).ne'
  have hnewt_gU : IsNewtonianCurveOn I
      ((V ∘ WithMetric.ofWithMetric) ∘
        (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric))
      (WithMetric.toWithMetric gU ∘ γU) s := by
    refine ⟨hs, hγ_gU_C2, fun t ht ↦ ?_⟩
    have hacc_JM := mfderiv_ofWithMetric_accelerationWithin_rescale gU hn hfJM_C hfJM_pos
      hσ.uniqueDiffOn hσU_C2 (hmaps ht)
    dsimp only at hacc_JM
    have hzero : accelerationWithin (leviCivitaConnection I (WithMetric gJM))
        (WithMetric.toWithMetric gJM ∘ σU) u (ψ t) = 0 := by
      rw [hσ_JM_eq]
      exact hσ.accelerationWithin_eq_zero (ψ t) (hmaps ht)
    have hacc_JM_zero :
        (0 : TangentSpace I (σU (ψ t))) =
          mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (σU (ψ t)))
            (accelerationWithin (leviCivitaConnection I (WithMetric gU))
              (WithMetric.toWithMetric gU ∘ σU) u (ψ t)) +
          (fJM (σU (ψ t)))⁻¹ • (mvfderiv I fJM (σU (ψ t))
            (curveVelocityWithin I σU u (ψ t)) • curveVelocityWithin I σU u (ψ t)) -
          ((2 * fJM (σU (ψ t)))⁻¹ *
            ‖curveVelocityWithin I (WithMetric.toWithMetric gU ∘ σU) u (ψ t)‖ ^ 2) •
            mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (σU (ψ t)))
              (mgradient I (fJM ∘ WithMetric.ofWithMetric)
                (WithMetric.toWithMetric gU (σU (ψ t)))) :=
      (map_zero _).symm.trans ((congrArg (mfderiv I I WithMetric.ofWithMetric
        (WithMetric.toWithMetric gJM (σU (ψ t)))) hzero).symm.trans hacc_JM)
    have hψd : DifferentiableOn ℝ ψ s := hψ.differentiableOn two_ne_zero
    have hψ' : DifferentiableWithinAt ℝ (derivWithin ψ s) s t :=
      (hψ.derivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero t ht
    have hV_coord : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) (WithMetric.toWithMetric gU ∘ σU)
          (curveVelocityWithin I (WithMetric.toWithMetric gU ∘ σU) u)
          ((WithMetric.toWithMetric gU ∘ σU) (ψ t))) u (ψ t) :=
      differentiableWithinAt_sectionCoord_curveVelocityWithin (WithMetric.toWithMetric gU ∘ σU)
        hσ.uniqueDiffOn hσ_gU_C2 (hmaps ht)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hcomp : accelerationWithin (leviCivitaConnection I (WithMetric gU))
          (WithMetric.toWithMetric gU ∘ γU) s t =
        derivWithin (derivWithin ψ s) s t •
            curveVelocityWithin I (WithMetric.toWithMetric gU ∘ σU) u (ψ t) +
          derivWithin ψ s t ^ 2 •
            accelerationWithin (leviCivitaConnection I (WithMetric gU))
              (WithMetric.toWithMetric gU ∘ σU) u (ψ t) := by
      change accelerationWithin (leviCivitaConnection I (WithMetric gU))
          ((WithMetric.toWithMetric gU ∘ σU) ∘ ψ) s t = _
      exact accelerationWithin_comp (leviCivitaConnection I (WithMetric gU))
        (WithMetric.toWithMetric gU ∘ σU) hs ht hψd hψ' hmaps
        (hσ_gU_C2.mdifferentiableOn two_ne_zero) hV_coord
    have hψ_d : derivWithin ψ s t = fJM (σU (ψ t)) / c := (hψ_deriv t ht).derivWithin (hs t ht)
    have hderiv_eq : EqOn (derivWithin ψ s) (fun r ↦ fJM (σU (ψ r)) / c) s := fun r hr ↦
      (hψ_deriv r hr).derivWithin (hs r hr)
    have hcomp_deriv : HasDerivWithinAt (fun r ↦ fJM (σU (ψ r)) / c)
        (mvfderiv I fJM (σU (ψ t)) (curveVelocityWithin I σU u (ψ t)) *
          derivWithin ψ s t / c) s t := by
      have hf1 : HasDerivWithinAt (fun τ ↦ fJM (σU τ))
          (mvfderiv I fJM (σU (ψ t)) (curveVelocityWithin I σU u (ψ t))) u (ψ t) :=
        hasDerivWithinAt_jacobiFactor_comp hV hn E₀
          (hσU_C2.mdifferentiableOn two_ne_zero (ψ t) (hmaps ht))
      have hψw : HasDerivWithinAt ψ (derivWithin ψ s t) s t :=
        (hψ_deriv t ht).congr_deriv (by simpa only [fJM] using hψ_d.symm)
      exact (hf1.comp t hψw hmaps).div_const c
    have hψ'' : derivWithin (derivWithin ψ s) s t =
        mvfderiv I fJM (σU (ψ t)) (curveVelocityWithin I σU u (ψ t)) *
          derivWithin ψ s t / c := by
      rw [derivWithin_congr hderiv_eq (hderiv_eq ht)]
      exact hcomp_deriv.derivWithin (hs t ht)
    have hinj : Function.Injective (mfderiv I I (WithMetric.ofWithMetric : WithMetric gU → U)
        (WithMetric.toWithMetric gU (γU t))) := by
      rw [WithMetric.mfderiv_ofWithMetric]
      exact Function.injective_id
    apply hinj
    have hacc_gU_eq : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (σU (ψ t)))
        (accelerationWithin (leviCivitaConnection I (WithMetric gU))
          (WithMetric.toWithMetric gU ∘ σU) u (ψ t)) =
        -((fJM (σU (ψ t)))⁻¹ • (mvfderiv I fJM (σU (ψ t)) (curveVelocityWithin I σU u (ψ t)) •
          curveVelocityWithin I σU u (ψ t))) +
        ((2 * fJM (σU (ψ t)))⁻¹ *
          ‖curveVelocityWithin I (WithMetric.toWithMetric gU ∘ σU) u (ψ t)‖ ^ 2) •
          mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (σU (ψ t)))
            (mgradient I (fJM ∘ WithMetric.ofWithMetric)
              (WithMetric.toWithMetric gU (σU (ψ t)))) :=
      eq_neg_add_of_add_sub_eq_zero hacc_JM_zero.symm
    have hvel_gU : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (σU (ψ t)))
        (curveVelocityWithin I (WithMetric.toWithMetric gU ∘ σU) u (ψ t)) =
        curveVelocityWithin I σU u (ψ t) := by
      have hv := curveVelocityWithin_map
        ((WithMetric.contMDiff_toWithMetric (g := gU) (k := 1)).mdifferentiableAt one_ne_zero)
        (hσ.uniqueDiffOn (ψ t) (hmaps ht))
        (hσU_C2.mdifferentiableOn two_ne_zero (ψ t) (hmaps ht))
      rw [hv, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have hgrad_neg : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (γU t))
        (-mgradient I ((V ∘ WithMetric.ofWithMetric) ∘
          (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric))
          (WithMetric.toWithMetric gU (γU t))) =
        -(let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩;
          mgradient I (V ∘ Subtype.val) (γU t)) := by
      have hfn : ((V ∘ WithMetric.ofWithMetric) ∘
          (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric) :
            WithMetric gU → ℝ) =
          (V ∘ Subtype.val) ∘ WithMetric.ofWithMetric := rfl
      rw [map_neg, hfn, mfderiv_ofWithMetric_mgradient gU (V ∘ Subtype.val) (γU t)]
    have hgrad_fJM : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (σU (ψ t)))
        (mgradient I (fJM ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric gU (σU (ψ t)))) =
        (-2 : ℝ) •
          (let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩;
           mgradient I (V ∘ Subtype.val) (γU t)) := by
      change mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (γU t))
          (mgradient I (fJM ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric gU (γU t))) = _
      rw [mfderiv_ofWithMetric_mgradient gU fJM (γU t)]
      exact mgradient_two_mul_sub gU V E₀ (γU t)
        ((hV.comp contMDiff_subtype_val).mdifferentiableAt (one_pos.trans_le hn).ne')
    have hlhs : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gU (γU t))
        (accelerationWithin (leviCivitaConnection I (WithMetric gU))
          (WithMetric.toWithMetric gU ∘ γU) s t) =
        -(let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩;
          mgradient I (V ∘ Subtype.val) (γU t)) := by
      rw [hcomp, map_add, map_smul, map_smul]
      change derivWithin (derivWithin ψ s) s t • mfderiv I I WithMetric.ofWithMetric
            (WithMetric.toWithMetric gU (σU (ψ t)))
            (curveVelocityWithin I (WithMetric.toWithMetric gU ∘ σU) u (ψ t)) +
          derivWithin ψ s t ^ 2 • mfderiv I I WithMetric.ofWithMetric
            (WithMetric.toWithMetric gU (σU (ψ t)))
            (accelerationWithin (leviCivitaConnection I (WithMetric gU))
              (WithMetric.toWithMetric gU ∘ σU) u (ψ t)) = _
      rw [hvel_gU, hacc_gU_eq, hgrad_fJM, hspeed_gU (ψ t) (hmaps ht), hψ'', hψ_d, smul_smul]
      have hpos : fJM (σU (ψ t)) ≠ 0 := (hfJM_pos _).ne'
      have hcne : c ≠ 0 := hc.ne'
      refine jacobi_cancel_vector ?_ ?_
      · field_simp; ring
      · field_simp
    dsimp only [Function.comp_apply]
    exact hlhs.trans hgrad_neg.symm
  have hnewt_g : IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g ∘ Subtype.val ∘ γU) s := by
    have hiff := (hι.isNewtonianCurveOn_comp_iff hγ_gU_C2 hV_diff).mpr hnewt_gU
    have hfn : (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric) ∘
        (WithMetric.toWithMetric gU ∘ γU) = WithMetric.toWithMetric g ∘ Subtype.val ∘ γU := by
      ext t; simp [WithMetric.ofWithMetric_toWithMetric]
    change IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric)
      ((WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric) ∘
        (WithMetric.toWithMetric gU ∘ γU)) s at hiff
    rw [hfn] at hiff
    exact hiff
  refine ⟨hnewt_g, fun t ht ↦ ?_⟩
  have hcomp := hι.newtonianEnergy_comp (V := V ∘ WithMetric.ofWithMetric)
    (γ := WithMetric.toWithMetric gU ∘ γU) (hs t ht)
    (hγ_gU_C2.mdifferentiableOn two_ne_zero t ht)
  have hnorm_γ : ‖curveVelocityWithin I (WithMetric.toWithMetric gU ∘ γU) s t‖ ^ 2 =
      fJM (σU (ψ t)) := by
    have hψ_d : derivWithin ψ s t = fJM (σU (ψ t)) / c := (hψ_deriv t ht).derivWithin (hs t ht)
    have hψw : HasDerivWithinAt ψ (derivWithin ψ s t) s t :=
      (hψ_deriv t ht).congr_deriv (by simpa only [fJM] using hψ_d.symm)
    have hvel := curveVelocityWithin_comp hψw hmaps
      (hσ_gU_C2.mdifferentiableOn two_ne_zero (ψ t) (hmaps ht)) (hs t ht)
    change curveVelocityWithin I (WithMetric.toWithMetric gU ∘ γU) s t =
      derivWithin ψ s t • curveVelocityWithin I (WithMetric.toWithMetric gU ∘ σU) u (ψ t) at hvel
    rw [hvel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hspeed_gU (ψ t) (hmaps ht), hψ_d]
    have hpos : fJM (σU (ψ t)) ≠ 0 := (hfJM_pos _).ne'
    have hcne : c ≠ 0 := hc.ne'
    field_simp
  have hfn : (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric) ∘
      (WithMetric.toWithMetric gU ∘ γU) =
      fun r ↦ WithMetric.toWithMetric g (σ (ψ r)).ofWithMetric.1 := by
    ext r; simp [γU, σU, WithMetric.ofWithMetric_toWithMetric]
  have hcomp' : newtonianEnergy I (V ∘ WithMetric.ofWithMetric)
      (fun r ↦ WithMetric.toWithMetric g (σ (ψ r)).ofWithMetric.1) s t =
      newtonianEnergy I ((V ∘ WithMetric.ofWithMetric) ∘
        (WithMetric.toWithMetric g ∘ Subtype.val ∘ WithMetric.ofWithMetric))
        (WithMetric.toWithMetric gU ∘ γU) s t := by
    rw [← hcomp, hfn]
  rw [hcomp', newtonianEnergy_def, hnorm_γ]
  dsimp only [Function.comp_apply]
  change 2 * (E₀ - V (σ (ψ t)).ofWithMetric.1) / 2 + V (σ (ψ t)).ofWithMetric.1 = E₀
  ring

private lemma contDiffOn_jacobiWeightInv_of_isGeodesicCurveOn
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀)} {u : Set ℝ} (c : ℝ)
    (hσ :
      let _ : IsContMDiffRiemannianBundle I 1 E
          (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      IsGeodesicCurveOn I σ u) :
    ContDiffOn ℝ 1 (fun τ ↦ c / (2 * (E₀ - V (σ τ).ofWithMetric.1))) u := by
  let gJM := jacobiMaupertuisMetric g hV E₀
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric gJM ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  have hσU : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (fun τ ↦ (σ τ).ofWithMetric) u :=
    (WithMetric.contMDiff_ofWithMetric (g := gJM) (k := 2)).comp_contMDiffOn hσ.contMDiffOn
  have hf : ContDiffOn ℝ 1 (fun τ ↦ 2 * (E₀ - V (σ τ).ofWithMetric.1)) u := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_const.mul (contMDiffOn_const.sub
      ((((hV.of_le hn).comp contMDiff_subtype_val).contMDiffOn (s := univ)).comp
        (hσU.of_le one_le_two) (mapsTo_univ _ _)))
  exact contDiffOn_const.div hf fun τ _ ↦ (mul_pos two_pos (sub_pos.mpr (σ τ).ofWithMetric.2)).ne'

/-- **Backward Jacobi–Maupertuis theorem on a compact interval `[a, b]` (nonzero constant speed).**
Every geodesic `σ` of `jacobiMaupertuisMetric g hV E₀` on `[a, b]` (`a < b`) with nonzero velocity
at some `τ₀ ∈ [a, b]` admits a strictly increasing `C²` time-change `ψ : [0, T] → [a, b]` such
that `toWithMetric g ∘ Subtype.val ∘ ofWithMetric ∘ σ ∘ ψ` is a Newtonian curve on `[0, T]` with
constant total energy `E₀`. -/
theorem isNewtonianCurveOn_of_jacobiMaupertuis_Icc
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀)} {a b : ℝ} (hab : a < b)
    (hσ :
      let _ : IsContMDiffRiemannianBundle I 1 E
          (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      IsGeodesicCurveOn I σ (Icc a b))
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc a b) (hvel₀ : curveVelocityWithin I σ (Icc a b) τ₀ ≠ 0) :
    let c := ‖curveVelocityWithin I σ (Icc a b) τ₀‖
    let T := ∫ τ in a..b, c / (2 * (E₀ - V (σ τ).ofWithMetric.1))
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
    0 < c ∧ 0 < T ∧ ∃ ψ : ℝ → ℝ,
      ContDiff ℝ 1 ψ ∧ ContDiffOn ℝ 2 ψ (Icc 0 T) ∧
      StrictMono ψ ∧ MapsTo ψ (Icc 0 T) (Icc a b) ∧ ψ '' Icc 0 T = Icc a b ∧
      ψ 0 = a ∧ ψ T = b ∧
      (∀ t ∈ Icc 0 T, HasDerivAt ψ (2 * (E₀ - V (σ (ψ t)).ofWithMetric.1) / c) t) ∧
      IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric)
        (fun t ↦ WithMetric.toWithMetric g (σ (ψ t)).ofWithMetric.1) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, newtonianEnergy I (V ∘ WithMetric.ofWithMetric)
        (fun t ↦ WithMetric.toWithMetric g (σ (ψ t)).ofWithMetric.1) (Icc 0 T) t = E₀ := by
  intro c T
  let _ : IsContMDiffRiemannianBundle I 1 E
      (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  have hc : 0 < c := norm_pos_iff.mpr hvel₀
  have hspeed : ∀ τ ∈ Icc a b, ‖curveVelocityWithin I σ (Icc a b) τ‖ = c := fun τ hτ ↦
    hσ.norm_curveVelocityWithin_eq isPreconnected_Icc hτ hτ₀
  let w : ℝ → ℝ := fun τ ↦ c / (2 * (E₀ - V (σ τ).ofWithMetric.1))
  have hw := contDiffOn_jacobiWeightInv_of_isGeodesicCurveOn g hn hV E₀ c hσ
  have hpos : ∀ τ ∈ Icc a b, 0 < w τ := fun τ _ ↦
    div_pos hc (mul_pos two_pos (sub_pos.mpr (σ τ).ofWithMetric.2))
  obtain ⟨hT, ψ, hψC1, hψC2, hmono, hmaps, himage, hψ0, hψT, _, hright⟩ :=
    exists_contDiffOn_two_inverse_intervalIntegral_Icc hab hw hpos
  have hψ_deriv : ∀ t ∈ Icc 0 T,
      HasDerivAt ψ (2 * (E₀ - V (σ (ψ t)).ofWithMetric.1) / c) t := fun t ht ↦ by
    have hr := (hright t ht).2
    simpa only [w, inv_div] using hr
  obtain ⟨hnewt, hE⟩ := isNewtonianCurveOn_of_jacobiMaupertuis_hasDerivWithinAt g hn hV E₀ hσ hc
    hspeed (uniqueDiffOn_Icc hT) hψC2 hmaps fun t ht ↦ (hψ_deriv t ht).hasDerivWithinAt
  exact ⟨hc, hT, ψ, hψC1, hψC2, hmono, hmaps, himage, hψ0, hψT, hψ_deriv, hnewt, hE⟩

/-- **Backward Jacobi–Maupertuis theorem on `[a, b]` (unit-speed geodesic specialization).** -/
theorem isNewtonianCurveOn_of_jacobiMaupertuis_Icc_unit
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀)} {a b : ℝ} (hab : a < b)
    (hσ :
      let _ : IsContMDiffRiemannianBundle I 1 E
          (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      IsGeodesicCurveOn I σ (Icc a b))
    (hunit : ∀ τ ∈ Icc a b, ‖curveVelocityWithin I σ (Icc a b) τ‖ = 1) :
    let T := ∫ τ in a..b, (2 * (E₀ - V (σ τ).ofWithMetric.1))⁻¹
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
    0 < T ∧ ∃ ψ : ℝ → ℝ,
      ContDiff ℝ 1 ψ ∧ ContDiffOn ℝ 2 ψ (Icc 0 T) ∧
      StrictMono ψ ∧ MapsTo ψ (Icc 0 T) (Icc a b) ∧ ψ '' Icc 0 T = Icc a b ∧
      ψ 0 = a ∧ ψ T = b ∧
      (∀ t ∈ Icc 0 T, HasDerivAt ψ (2 * (E₀ - V (σ (ψ t)).ofWithMetric.1)) t) ∧
      IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric)
        (fun t ↦ WithMetric.toWithMetric g (σ (ψ t)).ofWithMetric.1) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, newtonianEnergy I (V ∘ WithMetric.ofWithMetric)
        (fun t ↦ WithMetric.toWithMetric g (σ (ψ t)).ofWithMetric.1) (Icc 0 T) t = E₀ := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have h1 : ‖curveVelocityWithin I σ (Icc a b) a‖ = 1 := hunit a ha
  have hvel₀ : curveVelocityWithin I σ (Icc a b) a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    norm_num at h1
  simpa only [h1, one_div, div_one] using
    (isNewtonianCurveOn_of_jacobiMaupertuis_Icc g hn hV E₀ hab hσ ha hvel₀).2

/-- **Backward Jacobi–Maupertuis theorem on an open interval / open preconnected set.**
Every nonzero-constant-speed geodesic `σ` of `jacobiMaupertuisMetric g hV E₀` on a nonempty open
preconnected set `u ⊆ ℝ` admits a strictly increasing `C²` time-change `ψ : s → u` onto a nonempty
open preconnected set `s ⊆ ℝ` such that `toWithMetric g ∘ Subtype.val ∘ ofWithMetric ∘ σ ∘ ψ`
is a Newtonian curve on `s` with constant total energy `E₀`. -/
theorem isNewtonianCurveOn_of_jacobiMaupertuis_of_isOpen
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) n V) (E₀ : ℝ)
    {σ : ℝ → WithMetric (jacobiMaupertuisMetric g hV E₀)} {u : Set ℝ}
    (hu_open : IsOpen u) (hu_conn : IsPreconnected u)
    (hσ :
      let _ : IsContMDiffRiemannianBundle I 1 E
          (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      IsGeodesicCurveOn I σ u)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ u) (hvel₀ : curveVelocityWithin I σ u τ₀ ≠ 0) :
    let c := ‖curveVelocityWithin I σ u τ₀‖
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn;
    0 < c ∧ ∃ (s : Set ℝ) (ψ : ℝ → ℝ),
      IsOpen s ∧ IsPreconnected s ∧ s.Nonempty ∧
      ContDiffOn ℝ 2 ψ s ∧ StrictMonoOn ψ s ∧ MapsTo ψ s u ∧ ψ '' s = u ∧
      (∀ t ∈ s, HasDerivAt ψ (2 * (E₀ - V (σ (ψ t)).ofWithMetric.1) / c) t) ∧
      IsNewtonianCurveOn I (V ∘ WithMetric.ofWithMetric)
        (fun t ↦ WithMetric.toWithMetric g (σ (ψ t)).ofWithMetric.1) s ∧
      ∀ t ∈ s, newtonianEnergy I (V ∘ WithMetric.ofWithMetric)
        (fun t ↦ WithMetric.toWithMetric g (σ (ψ t)).ofWithMetric.1) s t = E₀ := by
  intro c
  let _ : IsContMDiffRiemannianBundle I 1 E
      (fun x : WithMetric (jacobiMaupertuisMetric g hV E₀) ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  have hc : 0 < c := norm_pos_iff.mpr hvel₀
  have hspeed : ∀ τ ∈ u, ‖curveVelocityWithin I σ u τ‖ = c := fun τ hτ ↦
    hσ.norm_curveVelocityWithin_eq hu_conn hτ hτ₀
  let w : ℝ → ℝ := fun τ ↦ c / (2 * (E₀ - V (σ τ).ofWithMetric.1))
  have hw := contDiffOn_jacobiWeightInv_of_isGeodesicCurveOn g hn hV E₀ c hσ
  have hpos : ∀ τ ∈ u, 0 < w τ := fun τ _ ↦
    div_pos hc (mul_pos two_pos (sub_pos.mpr (σ τ).ofWithMetric.2))
  obtain ⟨s, _, ψ, hs_open, hs_conn, hs_ne, _, hψ_C2, _, hψ_mono, _, hψ_maps, _, hψ_img, _, _,
      _, hψ_deriv⟩ :=
    exists_contDiffOn_two_inverse_intervalIntegral_of_isOpen hu_open hu_conn ⟨τ₀, hτ₀⟩ hw hpos
  have hψ_deriv' : ∀ t ∈ s,
      HasDerivAt ψ (2 * (E₀ - V (σ (ψ t)).ofWithMetric.1) / c) t := fun t ht ↦ by
    have hr := hψ_deriv t ht
    simpa only [w, inv_div] using hr
  obtain ⟨hnewt, hE⟩ := isNewtonianCurveOn_of_jacobiMaupertuis_hasDerivWithinAt g hn hV E₀ hσ hc
    hspeed hs_open.uniqueDiffOn hψ_C2 hψ_maps fun t ht ↦ (hψ_deriv' t ht).hasDerivWithinAt
  exact ⟨hc, s, ψ, hs_open, hs_conn, hs_ne, hψ_C2, hψ_mono, hψ_maps, hψ_img, hψ_deriv',
    hnewt, hE⟩

end JacobiMaupertuis

end TauCeti.Manifold

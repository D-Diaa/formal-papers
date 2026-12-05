module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cut Locus of a Riemannian Manifold and Conjugate Cut Points

In a complete connected Riemannian manifold `M`, a point `q'` belongs to the cut locus of `q`
if there is a unit-speed geodesic `γ` with `γ 0 = q` and `γ t₀ = q'` (`t₀ > 0`) that minimizes
distance on `[0, t₀]` but ceases to minimize on `[0, t₀ + ε]` for every `ε > 0`.

A classical misconception is that every cut point is joined to `q` by at least two distinct
minimizing geodesics. By Myers's characterization, a cut point is either reached by multiple
minimizing geodesics OR is a first conjugate point along a unique minimizing geodesic. This file
proves that the "multiple minimizing geodesics" characterization is false by constructing a
complete smooth warped metric on `ℝ²`,
`g = dx² + W(x) dy²` with `W(x) = cos²(x / (1 + x²)) + x⁴ / (1 + x²)²`,
whose equator `γ₀(t) = (0, t)` has `(0, π)` as a conjugate cut point of `(0, 0)` while being
the unique length-minimizing geodesic from `(0, 0)` to `(0, π)`.

## Main declarations

* `TauCeti.Manifold.IsUnitSpeedGeodesic`, `TauCeti.Manifold.IsMinimizingGeodesicFromTo`,
  `TauCeti.Manifold.geodesicCutLocus`: unit-speed geodesics, minimizing geodesics between two
  points, and the cut locus of a point in a Riemannian manifold.
* `TauCeti.Manifold.not_mem_cutLocus_self`: no point lies in its own cut locus.
* `TauCeti.Manifold.cutLocus_real_empty`: every point of `ℝ` has empty cut locus
  (`geodesicCutLocus ℝ q = ∅`).
* `TauCeti.Manifold.WarpedCutLocus.WarpedPlane`, `TauCeti.Manifold.WarpedCutLocus.W`,
  `TauCeti.Manifold.WarpedCutLocus.γ₀`: the complete connected warped plane `(ℝ², dx² + W(x) dy²)`
  and its equator curve `γ₀(t) = (0, t)`.
* `TauCeti.Manifold.WarpedCutLocus.isUnitSpeedGeodesic_γ₀`,
  `TauCeti.Manifold.WarpedCutLocus.γ₀_pi_mem_cutLocus`,
  `TauCeti.Manifold.WarpedCutLocus.unique_minimizing_from_zero_to_pi`: `γ₀` is a unit-speed
  geodesic, `γ₀(π)` lies in `geodesicCutLocus (γ₀(0))`, and `γ₀` is the unique minimizing geodesic
  from `γ₀(0)` to `γ₀(π)`.
* `TauCeti.Manifold.cutLocus_eq_multiple_minimizing_geodesics_false`: complete warped-metric `ℝ²`
  counterexample showing that a cut point need not be joined by two distinct minimizing geodesics.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 13, §2 (The Cut Locus).
* T. Sakai, *Riemannian Geometry*, Translations of Mathematical Monographs 149, AMS, 1996,
  Ch. III, §4, Proposition 4.1.
* P. Petersen, *Riemannian Geometry*, 3rd ed., Springer GTM 171, 2016, Ch. 5.
-/

public section

open Bundle Manifold Bornology MeasureTheory Set Filter
open scoped Bundle Manifold ContDiff Topology ENNReal

noncomputable section

namespace TauCeti.Manifold

/-! ### Unit-speed geodesics, minimizing geodesics, and the cut locus -/

/-- A smooth curve `γ : ℝ → M` in a Riemannian manifold `M` modeled on `E` is a **unit-speed
geodesic** if it is `C^∞`, has unit Riemannian speed everywhere, and is locally
distance-minimizing. -/
@[expose] def IsUnitSpeedGeodesic (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
    (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ ∧
  (∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ = 1) ∧
  (∀ t : ℝ, ∃ ε > 0, ∀ a ∈ Ioo (t - ε) (t + ε), ∀ b ∈ Ioo (t - ε) (t + ε),
    a ≤ b → dist (γ a) (γ b) = b - a)

/-- Defining characterization of `IsUnitSpeedGeodesic`. -/
theorem isUnitSpeedGeodesic_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)] (γ : ℝ → M) :
    IsUnitSpeedGeodesic E γ ↔
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ ∧
      (∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ = 1) ∧
      (∀ t : ℝ, ∃ ε > 0, ∀ a ∈ Ioo (t - ε) (t + ε), ∀ b ∈ Ioo (t - ε) (t + ε),
        a ≤ b → dist (γ a) (γ b) = b - a) :=
  Iff.rfl

/-- A curve `γ : ℝ → M` is a **unit-speed minimizing geodesic** from `q` to `q'` if it is a
unit-speed geodesic with `γ 0 = q`, `γ (dist q q') = q'`, and Riemannian length equal to
`edist q q'` on `[0, dist q q']`. -/
@[expose] def IsMinimizingGeodesicFromTo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
    (q q' : M) (γ : ℝ → M) : Prop :=
  IsUnitSpeedGeodesic E γ ∧
  γ 0 = q ∧
  γ (dist q q') = q' ∧
  pathELength 𝓘(ℝ, E) γ 0 (dist q q') = edist q q'

/-- Defining characterization of `IsMinimizingGeodesicFromTo`. -/
theorem isMinimizingGeodesicFromTo_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)] (q q' : M) (γ : ℝ → M) :
    IsMinimizingGeodesicFromTo E q q' γ ↔
      IsUnitSpeedGeodesic E γ ∧ γ 0 = q ∧ γ (dist q q') = q' ∧
        pathELength 𝓘(ℝ, E) γ 0 (dist q q') = edist q q' :=
  Iff.rfl

/-- The **cut locus** of a point `q` in a Riemannian manifold `M` consists of all points
`q' = γ t₀` (`t₀ > 0`) where a unit-speed geodesic `γ` starting at `q` minimizes distance on
`[0, t₀]` but fails to minimize distance on `[0, t₀ + ε]` for every `ε > 0`. -/
@[expose] def geodesicCutLocus (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
    (q : M) : Set M :=
  {q' : M | ∃ (γ : ℝ → M) (t₀ : ℝ),
    IsUnitSpeedGeodesic E γ ∧
    γ 0 = q ∧
    0 < t₀ ∧
    γ t₀ = q' ∧
    (∀ t ∈ Icc 0 t₀, dist q (γ t) = t) ∧
    (∀ ε > 0, dist q (γ (t₀ + ε)) < t₀ + ε)}

/-- Membership characterization of `geodesicCutLocus`. -/
theorem mem_cutLocus_iff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)] (q q' : M) :
    q' ∈ geodesicCutLocus E q ↔
      ∃ (γ : ℝ → M) (t₀ : ℝ),
        IsUnitSpeedGeodesic E γ ∧ γ 0 = q ∧ 0 < t₀ ∧ γ t₀ = q' ∧
          (∀ t ∈ Icc 0 t₀, dist q (γ t) = t) ∧
          (∀ ε > 0, dist q (γ (t₀ + ε)) < t₀ + ε) :=
  Iff.rfl

/-- No point lies in its own cut locus. -/
@[simp]
theorem not_mem_cutLocus_self (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)] (q : M) :
    q ∉ geodesicCutLocus E q := by
  rintro ⟨γ, t₀, -, -, ht₀, hγt₀, hmin, -⟩
  have h0 : dist q (γ t₀) = t₀ := hmin t₀ ⟨ht₀.le, le_rfl⟩
  rw [hγt₀, dist_self] at h0
  linarith

/-- On the Euclidean line `ℝ`, every point has empty cut locus. -/
theorem cutLocus_real_empty (q : ℝ) : geodesicCutLocus ℝ q = ∅ := by
  ext q'
  simp only [mem_cutLocus_iff, mem_empty_iff_false, iff_false]
  rintro ⟨γ, t₀, ⟨hγ_sm, hγ_unit, -⟩, hγ0, ht₀, -, -, hfail⟩
  have hcd : ContDiff ℝ 1 γ := contMDiff_iff_contDiff.1 (hγ_sm.of_le (by norm_cast))
  have hderiv_abs : ∀ t : ℝ, |deriv γ t| = 1 := fun t ↦ by
    have hnorm : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t 1‖ = |deriv γ t| := by
      rw [norm_tangentSpace_vectorSpace]
      have h1 :
          NormedSpace.fromTangentSpace (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t 1) = deriv γ t := by
        rw [mfderiv_eq_fderiv]; exact fderiv_apply_one_eq_deriv
      rw [h1, Real.norm_eq_abs]
    rw [← hnorm, hγ_unit t]
  have hcont_d : Continuous (deriv γ) := hcd.continuous_deriv le_rfl
  have hconst_d : ∀ t : ℝ, deriv γ t = deriv γ 0 := by
    have hmem : ∀ t : ℝ, deriv γ t = 1 ∨ deriv γ t = -1 :=
      fun t ↦ (abs_eq (by norm_num)).1 (hderiv_abs t)
    have hord : OrdConnected (range (deriv γ)) :=
      (isConnected_range hcont_d).isPreconnected.ordConnected
    rcases hmem 0 with h0 | h0
    · intro t
      rw [h0]
      by_contra hne
      have ht : deriv γ t = -1 := (hmem t).resolve_left hne
      have h0_mem : (0 : ℝ) ∈ range (deriv γ) :=
        hord.out ⟨t, ht⟩ ⟨0, h0⟩ ⟨by norm_num, by norm_num⟩
      obtain ⟨s, hs⟩ := h0_mem
      have := hderiv_abs s
      rw [hs, abs_zero] at this
      norm_num at this
    · intro t
      rw [h0]
      by_contra hne
      have ht : deriv γ t = 1 := (hmem t).resolve_right hne
      have h0_mem : (0 : ℝ) ∈ range (deriv γ) :=
        hord.out ⟨0, h0⟩ ⟨t, ht⟩ ⟨by norm_num, by norm_num⟩
      obtain ⟨s, hs⟩ := h0_mem
      have := hderiv_abs s
      rw [hs, abs_zero] at this
      norm_num at this
  have hformula : ∀ t : ℝ, γ t = q + deriv γ 0 * t := fun t ↦ by
    have hftc : ∫ s in (0 : ℝ)..t, deriv γ s = γ t - γ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hcd.differentiable one_ne_zero s).hasDerivAt) (hcont_d.intervalIntegrable 0 t)
    have hconst_int : ∫ s in (0 : ℝ)..t, deriv γ s = deriv γ 0 * t := by
      simp_rw [hconst_d]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    linarith
  have hlt := hfail 1 zero_lt_one
  rw [hformula (t₀ + 1), Real.dist_eq,
    show q - (q + deriv γ 0 * (t₀ + 1)) = -(deriv γ 0 * (t₀ + 1)) by ring,
    abs_neg, abs_mul, hderiv_abs 0, one_mul, abs_of_pos (by linarith)] at hlt
  linarith

/-! ### Explicit warped-metric counterexample on `ℝ²` -/

namespace WarpedCutLocus

/-- Ambient Euclidean model space `ℝ²` for `WarpedPlane`. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Underlying carrier of the warped plane `(ℝ², dx² + W(x) dy²)`, wrapped in a structure so its
Riemannian metric and distance instances remain completely separate from Euclidean `ℝ²`. -/
structure WarpedPlane where
  /-- Underlying coordinates in `ℝ²`. -/
  toE : E

/-- Canonical constructor embedding `ℝ²` into `WarpedPlane`. -/
@[expose] def ofE (x : E) : WarpedPlane := ⟨x⟩

/-- Coordinate projection of `ofE x` recovers `x`. -/
@[simp] theorem toE_ofE (x : E) : (ofE x).toE = x := rfl

/-- Applying `ofE` to `x.toE` recovers `x`. -/
@[simp] theorem ofE_toE (x : WarpedPlane) : ofE x.toE = x := rfl

/-- Canonical equivalence between `WarpedPlane` and `ℝ²`. -/
@[expose] def equivE : WarpedPlane ≃ E where
  toFun := WarpedPlane.toE
  invFun := ofE
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

/-- Forward evaluation of `equivE`. -/
@[simp] theorem equivE_apply (x : WarpedPlane) : equivE x = x.toE := rfl

/-- Inverse evaluation of `equivE`. -/
@[simp] theorem equivE_symm_apply (x : E) : equivE.symm x = ofE x := rfl

/-- Topology on `WarpedPlane`, induced by the coordinate map `WarpedPlane.toE`. -/
instance : TopologicalSpace WarpedPlane :=
  TopologicalSpace.induced WarpedPlane.toE inferInstance

/-- Canonical homeomorphism between `WarpedPlane` and `ℝ²`. -/
@[expose] def homeoE : WarpedPlane ≃ₜ E where
  toEquiv := equivE
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

/-- Forward evaluation of `homeoE`. -/
@[simp] theorem homeoE_apply (x : WarpedPlane) : homeoE x = x.toE := rfl

/-- Inverse evaluation of `homeoE`. -/
@[simp] theorem homeoE_symm_apply (x : E) : homeoE.symm x = ofE x := rfl

/-- Regularity of `WarpedPlane`, transferred from `ℝ²` via `homeoE`. -/
instance : RegularSpace WarpedPlane := homeoE.isInducing.regularSpace

/-- `T₀` separation of `WarpedPlane`, transferred from `ℝ²` via `homeoE`. -/
instance : T0Space WarpedPlane := homeoE.isEmbedding.t0Space

/-- Connectedness of `WarpedPlane`, transferred from `ℝ²` via `homeoE.symm`. -/
instance : ConnectedSpace WarpedPlane :=
  { isPreconnected_univ := by
      rw [← homeoE.symm.surjective.range_eq, ← image_univ]
      exact isPreconnected_univ.image _ homeoE.symm.continuous.continuousOn
    toNonempty := ⟨ofE 0⟩ }

/-- Single-chart topological manifold structure on `WarpedPlane` modeled on `ℝ²` via `homeoE`. -/
instance : ChartedSpace E WarpedPlane where
  atlas := {homeoE.toOpenPartialHomeomorph}
  chartAt _ := homeoE.toOpenPartialHomeomorph
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl

/-- Smooth manifold structure on `WarpedPlane` modeled on `ℝ²`. -/
instance : IsManifold 𝓘(ℝ, E) ∞ WarpedPlane where
  compatible := by
    rintro e e' he he'
    simp only [atlas] at he he'
    subst he; subst he'
    have htrans : homeoE.toOpenPartialHomeomorph.symm.trans homeoE.toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl E := by
      ext x <;> simp
    rw [htrans]
    exact StructureGroupoid.id_mem _

/-! #### Warping function `W` and analytic inequalities -/

private def θ (x : ℝ) : ℝ := x / (1 + x ^ 2)

private def θ' (x : ℝ) : ℝ := (1 - x ^ 2) / (1 + x ^ 2) ^ 2

/-- Smooth warping factor `W(x) = cos²(x / (1 + x²)) + x⁴ / (1 + x²)²` defining the metric
`dx² + W(x) dy²` on `WarpedPlane`. -/
@[expose] def W (x : ℝ) : ℝ :=
  Real.cos (x / (1 + x ^ 2)) ^ 2 + x ^ 4 / (1 + x ^ 2) ^ 2

/-- Defining formula for the warping function `W`. -/
theorem W_def (x : ℝ) :
    W x = Real.cos (x / (1 + x ^ 2)) ^ 2 + x ^ 4 / (1 + x ^ 2) ^ 2 := rfl

private lemma W_eq_θ (x : ℝ) : W x = Real.cos (θ x) ^ 2 + x ^ 4 / (1 + x ^ 2) ^ 2 := rfl

private lemma hasDerivAt_θ (x : ℝ) : HasDerivAt θ (θ' x) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x) using 1
    norm_num
  have hdiv : HasDerivAt θ ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
    h1.fun_div h2 (by positivity)
  have heq : (1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2 = θ' x := by
    rw [θ']
    ring
  rwa [heq] at hdiv

private lemma continuous_θ : Continuous θ :=
  continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun _ ↦ by positivity

private lemma continuous_θ' : Continuous θ' :=
  (continuous_const.sub (continuous_id.pow 2)).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2) fun _ ↦ by positivity

private lemma θ'_sq_le_one (x : ℝ) : θ' x ^ 2 ≤ 1 := by
  rw [θ', div_pow, div_le_one (by positivity)]
  nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), sq_nonneg (x ^ 3), sq_nonneg (x ^ 4)]

private lemma abs_θ_le_half (x : ℝ) : |θ x| ≤ 1 / 2 := by
  rw [θ, abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (1 - |x|), sq_abs x]

private lemma W_zero : W 0 = 1 := by simp [W]

private lemma W_ge (x : ℝ) : 3 / 4 ≤ W x := by
  rw [W_eq_θ]
  have h1 : |Real.sin (θ x)| ≤ 1 / 2 := Real.abs_sin_le_abs.trans (abs_θ_le_half x)
  have h2 : Real.sin (θ x) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.sin (θ x))]
  have h3 : Real.cos (θ x) ^ 2 = 1 - Real.sin (θ x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ x)]
  have h4 : 0 ≤ x ^ 4 / (1 + x ^ 2) ^ 2 := by positivity
  linarith

private lemma W_le (x : ℝ) : W x ≤ 2 := by
  rw [W_eq_θ]
  have h1 : Real.cos (θ x) ^ 2 ≤ 1 := Real.cos_sq_le_one (θ x)
  have h2 : x ^ 4 / (1 + x ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg x]
  linarith

private lemma sin_sq_ge (u : ℝ) (hu : |u| ≤ 1 / 2) : u ^ 2 - u ^ 4 ≤ Real.sin u ^ 2 := by
  have h1 : |u| ≤ 1 := hu.trans (by norm_num)
  rcases eq_or_ne u 0 with rfl | hne
  · simp
  · have hpos : 0 < |u| := abs_pos.2 hne
    have hsin : |u| - |u| ^ 3 / 4 < Real.sin |u| := by
      linarith [Real.sin_gt_sub_cube hpos, pow_pos hpos 3]
    have hnn : 0 ≤ |u| - |u| ^ 3 / 4 := by
      have : |u| ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hsq : (|u| - |u| ^ 3 / 4) ^ 2 ≤ Real.sin |u| ^ 2 := pow_le_pow_left₀ hnn hsin.le 2
    have hsin_abs : Real.sin |u| ^ 2 = Real.sin u ^ 2 := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, neg_sq]
    rw [← hsin_abs]
    have h2 : |u| ^ 2 = u ^ 2 := sq_abs u
    have h4 : |u| ^ 4 = u ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, ← pow_mul]
    have h6 : 0 ≤ |u| ^ 6 := by positivity
    nlinarith

private lemma W_sub_one_le (x : ℝ) : W x - 1 ≤ -x ^ 2 + 4 * x ^ 4 := by
  rw [W_eq_θ]
  have hcos : Real.cos (θ x) ^ 2 - 1 = -Real.sin (θ x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ x)]
  have hsin : θ x ^ 2 - θ x ^ 4 ≤ Real.sin (θ x) ^ 2 := sin_sq_ge (θ x) (abs_θ_le_half x)
  have h1 : x ^ 2 - 2 * x ^ 4 ≤ θ x ^ 2 := by
    rw [θ, div_pow, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x ^ 3), sq_nonneg (x ^ 4)]
  have h2 : θ x ^ 4 ≤ x ^ 4 := by
    rw [θ, div_pow, div_le_iff₀ (by positivity)]
    have : 1 ≤ (1 + x ^ 2) ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    nlinarith [show 0 ≤ x ^ 4 by positivity]
  have h3 : x ^ 4 / (1 + x ^ 2) ^ 2 ≤ x ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [show 0 ≤ x ^ 4 by positivity]
  linarith

private lemma contDiff_θ {n : WithTop ℕ∞} : ContDiff ℝ n θ :=
  contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun _ ↦ by positivity

private lemma contDiff_W {n : WithTop ℕ∞} : ContDiff ℝ n W :=
  ((Real.contDiff_cos.comp contDiff_θ).pow 2).add
    ((contDiff_id.pow 4).div ((contDiff_const.add (contDiff_id.pow 2)).pow 2) fun _ ↦ by positivity)

/-! #### Smooth Riemannian metric and induced complete metric space -/

private def proj (i : Fin 2) : E →L[ℝ] ℝ := EuclideanSpace.proj i

private def bilForm (i : Fin 2) : E →L[ℝ] E →L[ℝ] ℝ :=
  (proj i).smulRight (proj i)

private lemma bilForm_apply (i : Fin 2) (v w : E) : bilForm i v w = v i * w i := by
  simp [bilForm, proj]

private def innerForm (b : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  bilForm 0 + W (b 0) • bilForm 1

private lemma innerForm_apply (b v w : E) :
    innerForm b v w = v 0 * w 0 + W (b 0) * (v 1 * w 1) := by
  simp [innerForm, bilForm_apply]

private lemma norm_e_sq (v : E) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 2, ‖v i‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp [Real.norm_eq_abs, Fin.sum_univ_two]
  rw [hsum, Real.sq_sqrt (by positivity)]

private lemma contDiff_innerForm : ContDiff ℝ ∞ innerForm := by
  have h1 : ContDiff ℝ ∞ (fun b : E ↦ W (b 0)) := contDiff_W.comp (proj 0).contDiff
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ t • bilForm 1) :=
    ContinuousLinearMap.contDiff (f := (ContinuousLinearMap.id ℝ ℝ).smulRight (bilForm 1))
  exact contDiff_const.add (h2.comp h1)

/-- Normability of tangent spaces of `WarpedPlane`, inherited from its model space `ℝ²`. -/
instance instIsNormableSpaceTangentSpaceWarpedPlane (b : WarpedPlane) :
    IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, E) b) :=
  instIsNormableSpaceTangentSpace 𝓘(ℝ, E) b

private abbrev tangentToE {b : WarpedPlane} (v : TangentSpace 𝓘(ℝ, E) b) : E :=
  tangentSpaceCastModel 𝓘(ℝ, E) b v

private lemma contMDiff_toE {n : WithTop ℕ∞} : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n WarpedPlane.toE := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨homeoE.continuous.continuousAt, ?_⟩
  have hcomp : extChartAt 𝓘(ℝ, E) x.toE ∘ WarpedPlane.toE ∘ (extChartAt 𝓘(ℝ, E) x).symm = id :=
    funext fun _ ↦ rfl
  rw [hcomp]
  exact contDiffWithinAt_id

private lemma contMDiff_ofE {n : WithTop ℕ∞} : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n ofE := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨homeoE.symm.continuous.continuousAt, ?_⟩
  have hcomp : extChartAt 𝓘(ℝ, E) (ofE x) ∘ ofE ∘ (extChartAt 𝓘(ℝ, E) x).symm = id :=
    funext fun _ ↦ rfl
  rw [hcomp]
  exact contDiffWithinAt_id

/-- Smooth warped Riemannian metric `dx² + W(x) dy²` on `WarpedPlane`. -/
def gMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun (x : WarpedPlane) ↦ TangentSpace 𝓘(ℝ, E) x) where
  inner b :=
    (((innerForm b.toE).comp (tangentSpaceCastModel 𝓘(ℝ, E) b).toContinuousLinearMap).flip.comp
      (tangentSpaceCastModel 𝓘(ℝ, E) b).toContinuousLinearMap).flip
  symm b v w := by
    change innerForm b.toE (tangentToE v) (tangentToE w) =
      innerForm b.toE (tangentToE w) (tangentToE v)
    simp only [innerForm_apply]
    ring
  pos b v hv := by
    let v' : E := tangentToE v
    change 0 < innerForm b.toE v' v'
    simp only [innerForm_apply]
    have hW : 3 / 4 ≤ W (b.toE 0) := W_ge _
    have hnorm : 0 < ‖v'‖ ^ 2 := by
      have : v' ≠ 0 := fun h0 ↦ hv ((tangentSpaceCastModel 𝓘(ℝ, E) b).map_eq_zero_iff.1 h0)
      positivity
    rw [norm_e_sq] at hnorm
    nlinarith [sq_nonneg (v' 0), sq_nonneg (v' 1)]
  isVonNBounded b := by
    have hball : IsVonNBounded ℝ
        ((tangentSpaceCastModel 𝓘(ℝ, E) b).symm '' Metric.ball (0 : E) 2) :=
      (NormedSpace.isVonNBounded_ball ℝ E 2).image
        (tangentSpaceCastModel 𝓘(ℝ, E) b).symm.toContinuousLinearMap
    refine hball.subset fun v hv ↦ ?_
    refine ⟨tangentToE v, ?_, (tangentSpaceCastModel 𝓘(ℝ, E) b).symm_apply_apply v⟩
    have hv' : innerForm b.toE (tangentToE v) (tangentToE v) < 1 := hv
    simp only [innerForm_apply] at hv'
    simp only [Metric.mem_ball, dist_zero_right]
    have hW : 3 / 4 ≤ W (b.toE 0) := W_ge _
    have hsq : ‖tangentToE v‖ ^ 2 < 4 := by
      rw [norm_e_sq]
      nlinarith [sq_nonneg ((tangentToE v) 0), sq_nonneg ((tangentToE v) 1)]
    nlinarith [norm_nonneg (tangentToE v)]
  contMDiff := by
    intro x
    rw [contMDiffAt_section_iff]
    have hcd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (innerForm ∘ WarpedPlane.toE) x :=
      contDiff_innerForm.contDiffAt.contMDiffAt.comp x (contMDiff_toE x)
    refine hcd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    have htriv : ∀ v : E,
        tangentSpaceCastModel 𝓘(ℝ, E) y
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y v) = v := fun v ↦ by
      have hsymm := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) (x₀ := x) (x := y) trivial
      have h1 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y v =
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y v :=
        (Trivialization.symmL_apply (R := ℝ) _ trivial v).symm
      rw [h1, hsymm]
      have hmd : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E)
          (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x y) :=
        (contMDiff_ofE (n := 1) y.toE).mdifferentiableAt one_ne_zero |>.mdifferentiableWithinAt
      simp only [mfderivWithin, hmd, ↓reduceIte]
      have hcomp : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x y)
          (extChartAt 𝓘(ℝ, E) x).symm = id := funext fun _ ↦ rfl
      have hset : (extChartAt 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x y)).symm ⁻¹' range 𝓘(ℝ, E) ∩
          range 𝓘(ℝ, E) = univ := by simp [extChartAt]
      rw [hcomp, hset, fderivWithin_univ, fderiv_id]
      rfl
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, htriv]

/-- Fiberwise inner product of `gMetric` on `WarpedPlane`: `g_b(v, w) = v₀ w₀ + W(b₀) v₁ w₁`. -/
@[simp]
theorem gMetric_inner (b : WarpedPlane) (v w : TangentSpace 𝓘(ℝ, E) b) :
    gMetric.inner b v w =
      tangentSpaceCastModel 𝓘(ℝ, E) b v 0 * tangentSpaceCastModel 𝓘(ℝ, E) b w 0 +
        W (b.toE 0) *
          (tangentSpaceCastModel 𝓘(ℝ, E) b v 1 * tangentSpaceCastModel 𝓘(ℝ, E) b w 1) := by
  change innerForm b.toE (tangentToE v) (tangentToE w) = _
  exact innerForm_apply b.toE (tangentToE v) (tangentToE w)

/-- Riemannian bundle instance on `WarpedPlane` induced by the warped metric `gMetric`. -/
instance : RiemannianBundle (fun (x : WarpedPlane) ↦ TangentSpace 𝓘(ℝ, E) x) :=
  ⟨gMetric.toRiemannianMetric⟩

/-- Smoothness of the warped Riemannian bundle on `WarpedPlane`. -/
instance instIsContMDiffRiemannianBundleWarpedPlane :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun (x : WarpedPlane) ↦ TangentSpace 𝓘(ℝ, E) x) :=
  inferInstance

/-- Continuity of the warped Riemannian bundle on `WarpedPlane`. -/
instance instIsContinuousRiemannianBundleWarpedPlane :
    IsContinuousRiemannianBundle E (fun (x : WarpedPlane) ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)

/-- Riemannian distance metric space structure on `WarpedPlane`. -/
instance : MetricSpace WarpedPlane :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) WarpedPlane

/-- `WarpedPlane` equipped with its induced Riemannian distance is a Riemannian manifold. -/
instance : IsRiemannianManifold 𝓘(ℝ, E) WarpedPlane := inferInstance

private lemma contMDiff_iff_toE {n : WithTop ℕ∞} {γ : ℝ → WarpedPlane} :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n γ ↔ ContDiff ℝ n (WarpedPlane.toE ∘ γ) := by
  constructor
  · intro hγ
    exact contMDiff_iff_contDiff.1 (contMDiff_toE.comp hγ)
  · intro hγ
    exact contMDiff_ofE.comp (contMDiff_iff_contDiff.2 hγ)

private lemma contMDiffOn_iff_toE {n : WithTop ℕ∞} {γ : ℝ → WarpedPlane} {s : Set ℝ} :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n γ s ↔ ContDiffOn ℝ n (WarpedPlane.toE ∘ γ) s := by
  constructor
  · intro hγ
    exact contMDiffOn_iff_contDiffOn.1 (contMDiff_toE.comp_contMDiffOn hγ)
  · intro hγ
    exact contMDiff_ofE.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.2 hγ)

private lemma norm_tangent_sq (b : WarpedPlane) (v : TangentSpace 𝓘(ℝ, E) b) :
    ‖v‖ ^ 2 = (tangentToE v) 0 ^ 2 + W (b.toE 0) * (tangentToE v) 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change gMetric.inner b v v = _
  rw [gMetric_inner]
  ring

private lemma norm_tangent_bounds (b : WarpedPlane) (v : TangentSpace 𝓘(ℝ, E) b) :
    ‖tangentToE v‖ / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * ‖tangentToE v‖ := by
  have hsq := norm_tangent_sq b v
  have hEs := norm_e_sq (tangentToE v)
  have hWl : 3 / 4 ≤ W (b.toE 0) := W_ge _
  have hWu : W (b.toE 0) ≤ 2 := W_le _
  have h1 : (‖tangentToE v‖ / 2) ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg ((tangentToE v) 0), sq_nonneg ((tangentToE v) 1)]
  have h2 : ‖v‖ ^ 2 ≤ (2 * ‖tangentToE v‖) ^ 2 := by
    nlinarith [sq_nonneg ((tangentToE v) 0), sq_nonneg ((tangentToE v) 1)]
  exact ⟨by nlinarith [norm_nonneg v, norm_nonneg (tangentToE v)],
    by nlinarith [norm_nonneg v, norm_nonneg (tangentToE v)]⟩

private lemma enorm_tangent_le (b : WarpedPlane) (v : TangentSpace 𝓘(ℝ, E) b) :
    ‖v‖ₑ ≤ 2 * ‖tangentToE v‖ₑ := by
  have h : ‖v‖ ≤ 2 * ‖tangentToE v‖ := (norm_tangent_bounds b v).2
  have hnn : ‖v‖₊ ≤ 2 * ‖tangentToE v‖₊ := by exact_mod_cast h
  simpa [eNorm] using ENNReal.coe_le_coe.2 hnn

private lemma enorm_e_le_tangent (b : WarpedPlane) (v : TangentSpace 𝓘(ℝ, E) b) :
    ‖tangentToE v‖ₑ ≤ 2 * ‖v‖ₑ := by
  have h : ‖tangentToE v‖ ≤ 2 * ‖v‖ := by linarith [(norm_tangent_bounds b v).1]
  have hnn : ‖tangentToE v‖₊ ≤ 2 * ‖v‖₊ := by exact_mod_cast h
  simpa [eNorm] using ENNReal.coe_le_coe.2 hnn

private lemma mfderivWithin_toE (γ : ℝ → WarpedPlane) (s : Set ℝ) (t : ℝ) :
    tangentToE (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s t 1) =
      fderivWithin ℝ (WarpedPlane.toE ∘ γ) s t 1 := by
  by_cases h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s t
  · simp only [mfderivWithin, h, ↓reduceIte, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    have hcomp : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γ = WarpedPlane.toE ∘ γ :=
      funext fun _ ↦ rfl
    have hset : (extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' s ∩ range 𝓘(ℝ, ℝ) = s := by simp [extChartAt]
    rw [hcomp, hset]
    rfl
  · have h' : ¬ DifferentiableWithinAt ℝ (WarpedPlane.toE ∘ γ) s t := by
      intro hd
      apply h
      rw [mdifferentiableWithinAt_iff]
      refine ⟨homeoE.symm.continuous.continuousAt.comp_continuousWithinAt hd.continuousWithinAt, ?_⟩
      have hcomp : extChartAt 𝓘(ℝ, E) (γ t) ∘ γ ∘ (extChartAt 𝓘(ℝ, ℝ) t).symm =
          WarpedPlane.toE ∘ γ := funext fun _ ↦ rfl
      have hset : (extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' s ∩ range 𝓘(ℝ, ℝ) = s := by simp [extChartAt]
      rw [hcomp, hset]
      exact hd
    rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt h,
      fderivWithin_zero_of_not_differentiableWithinAt h']
    simp

private lemma mfderiv_toE (γ : ℝ → WarpedPlane) (t : ℝ) :
    tangentToE (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1) = deriv (WarpedPlane.toE ∘ γ) t := by
  rw [← mfderivWithin_univ, mfderivWithin_toE, fderivWithin_univ, fderiv_apply_one_eq_deriv]

private lemma riemannianEDist_le_two_edist (x y : WarpedPlane) :
    edist x y ≤ 2 * edist x.toE y.toE := by
  let γE : ℝ → E := ContinuousAffineMap.lineMap (R := ℝ) x.toE y.toE
  let γ : ℝ → WarpedPlane := fun t ↦ ofE (γE t)
  have hγ_eq : WarpedPlane.toE ∘ γ = γE := rfl
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) :=
    contMDiffOn_iff_toE.2 (ContinuousAffineMap.lineMap (R := ℝ) x.toE y.toE).contDiff.contDiffOn
  have hle : edist x y ≤ pathELength 𝓘(ℝ, E) γ 0 1 := by
    have h0 : γ 0 = x := by
      change ofE (AffineMap.lineMap x.toE y.toE 0) = x
      rw [AffineMap.lineMap_apply_zero]; cases x; rfl
    have h1 : γ 1 = y := by
      change ofE (AffineMap.lineMap x.toE y.toE 1) = y
      rw [AffineMap.lineMap_apply_one]; cases y; rfl
    rw [← h0, ← h1]
    exact TauCeti.IsRiemannianManifold.edist_le_pathELength hγ zero_le_one
  refine hle.trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_fderiv_lineMap_eq_edist,
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine setLIntegral_mono' measurableSet_Icc fun t _ ↦ ?_
  have h1 := enorm_tangent_le (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)
  rw [mfderivWithin_toE, hγ_eq] at h1
  exact h1

private lemma edist_le_two_riemannianEDist (x y : WarpedPlane) :
    edist x.toE y.toE ≤ 2 * edist x y := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) x y]
  have hne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hnet : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [mul_comm, ← ENNReal.div_le_iff hne0 hnet]
  refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
  rw [ENNReal.div_le_iff hne0 hnet, mul_comm]
  let e : ℝ → E := WarpedPlane.toE ∘ γ
  have he : ContDiffOn ℝ 1 e (Icc 0 1) := contMDiffOn_iff_toE.1 hγ
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hsub : edist x.toE y.toE ≤ ∫⁻ t in Icc 0 1, ‖derivWithin e (Icc 0 1) t‖ₑ := by
    rw [edist_comm, eDist_eq_eNorm_sub,
      show x.toE = e 0 by simp [e, hγ0],
      show y.toE = e 1 by simp [e, hγ1]]
    have hcont_d : ContinuousOn (derivWithin e (Icc 0 1)) (Icc 0 1) :=
      he.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hFTC : ∫ t in (0 : ℝ)..1, derivWithin e (Icc 0 1) t = e 1 - e 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one he.continuousOn
        (fun t ht ↦
          ((he.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
            (Icc_mem_nhds ht.1 ht.2))
        (hcont_d.intervalIntegrable_of_Icc zero_le_one)
    have hnorm_le : ‖e 1 - e 0‖ ≤ ∫ t in (0 : ℝ)..1, ‖derivWithin e (Icc 0 1) t‖ := by
      rw [← hFTC]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
    rw [intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal
        (hcont_d.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun _ ↦ norm_nonneg _),
      restrict_Ioc_eq_restrict_Icc]
    simp_rw [ofReal_norm]
    exact le_rfl
  refine hsub.trans ?_
  rw [← lintegral_const_mul' _ _ hnet]
  refine setLIntegral_mono' measurableSet_Icc fun t _ ↦ ?_
  rw [← fderivWithin_derivWithin]
  have h1 := enorm_e_le_tangent (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)
  rwa [mfderivWithin_toE] at h1

/-- Metric completeness of `WarpedPlane`, by bi-Lipschitz equivalence with `ℝ²`. -/
instance : CompleteSpace WarpedPlane := by
  have hlip : LipschitzWith 2 WarpedPlane.toE := fun x y ↦ edist_le_two_riemannianEDist x y
  have hanti : AntilipschitzWith 2 WarpedPlane.toE := fun x y ↦ riemannianEDist_le_two_edist x y
  have hui : IsUniformInducing WarpedPlane.toE := hanti.isUniformInducing hlip.uniformContinuous
  refine hui.completeSpace ?_
  rw [show range WarpedPlane.toE = univ from Function.Surjective.range_eq fun x ↦ ⟨ofE x, rfl⟩]
  exact completeSpace_iff_isComplete_univ.1 inferInstance

/-! #### Speed, length, and spherical comparison -/

private lemma deriv_coord (γ : ℝ → WarpedPlane) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ)
    (i : Fin 2) (t : ℝ) :
    (tangentToE (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1)) i = deriv (fun s ↦ (γ s).toE i) t := by
  rw [mfderiv_toE]
  have hγE : ContDiff ℝ 1 (WarpedPlane.toE ∘ γ) := contMDiff_iff_toE.1 hγ
  have hdiff : DifferentiableAt ℝ (WarpedPlane.toE ∘ γ) t := hγE.differentiable one_ne_zero t
  have h3 : HasDerivAt (fun s ↦ proj i ((WarpedPlane.toE ∘ γ) s))
      (proj i (deriv (WarpedPlane.toE ∘ γ) t)) t :=
    (proj i).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  exact h3.deriv.symm

private lemma norm_mfderiv_eq (γ : ℝ → WarpedPlane) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ)
    (t : ℝ) :
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ =
      √(deriv (fun s ↦ (γ s).toE 0) t ^ 2 +
        W ((γ t).toE 0) * deriv (fun s ↦ (γ s).toE 1) t ^ 2) := by
  have hsq := norm_tangent_sq (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1)
  rw [deriv_coord γ hγ 0 t, deriv_coord γ hγ 1 t] at hsq
  have hnn : 0 ≤ deriv (fun s ↦ (γ s).toE 0) t ^ 2 +
      W ((γ t).toE 0) * deriv (fun s ↦ (γ s).toE 1) t ^ 2 := by
    have := W_ge ((γ t).toE 0)
    nlinarith [sq_nonneg (deriv (fun s ↦ (γ s).toE 0) t), sq_nonneg (deriv (fun s ↦ (γ s).toE 1) t)]
  exact ((Real.sqrt_eq_iff_eq_sq hnn (norm_nonneg _)).2 hsq.symm).symm

private lemma pathELength_eq_ofReal_integral (γ : ℝ → WarpedPlane)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ) {a b : ℝ} (hab : a ≤ b) :
    pathELength 𝓘(ℝ, E) γ a b = ENNReal.ofReal
      (∫ t in a..b, √(deriv (fun s ↦ (γ s).toE 0) t ^ 2 +
        W ((γ t).toE 0) * deriv (fun s ↦ (γ s).toE 1) t ^ 2)) := by
  let x := fun s ↦ (γ s).toE 0
  let y := fun s ↦ (γ s).toE 1
  have hγE : ContDiff ℝ 1 (WarpedPlane.toE ∘ γ) := contMDiff_iff_toE.1 hγ
  have hx : ContDiff ℝ 1 x := (proj 0).contDiff.comp hγE
  have hy : ContDiff ℝ 1 y := (proj 1).contDiff.comp hγE
  let f : ℝ → ℝ := fun t ↦ √(deriv x t ^ 2 + W (x t) * deriv y t ^ 2)
  have hf : Continuous f := by
    have hcx : Continuous x := hx.continuous
    have hdx : Continuous (deriv x) := hx.continuous_deriv le_rfl
    have hdy : Continuous (deriv y) := hy.continuous_deriv le_rfl
    have hW : Continuous (fun t ↦ W (x t)) := (contDiff_W (n := 1)).continuous.comp hcx
    exact Real.continuous_sqrt.comp ((hdx.pow 2).add (hW.mul (hdy.pow 2)))
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have heq : ∀ t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ₑ = ENNReal.ofReal (f t) := fun t ↦ by
    rw [← ofReal_norm, norm_mfderiv_eq γ hγ t]
  simp_rw [heq]
  rw [← restrict_Ioc_eq_restrict_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Ioc
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _),
    ← intervalIntegral.integral_of_le hab]

private lemma key_cauchy_schwarz (x y a dx dy : ℝ) :
    (-Real.sin (θ x) * Real.cos (y - a) * (θ' x * dx) -
      Real.cos (θ x) * Real.sin (y - a) * dy) ^ 2 ≤
    (1 - (Real.cos (θ x) * Real.cos (y - a)) ^ 2) *
      (θ' x ^ 2 * dx ^ 2 + Real.cos (θ x) ^ 2 * dy ^ 2) := by
  have hx : Real.sin (θ x) ^ 2 + Real.cos (θ x) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ x)
  have hy : Real.sin (y - a) ^ 2 + Real.cos (y - a) ^ 2 = 1 := Real.sin_sq_add_cos_sq (y - a)
  have h1 : 1 - (Real.cos (θ x) * Real.cos (y - a)) ^ 2 =
      (Real.sin (θ x) * Real.cos (y - a)) ^ 2 + Real.sin (y - a) ^ 2 := by nlinarith
  rw [h1]
  nlinarith [sq_nonneg ((Real.sin (θ x) * Real.cos (y - a)) * (Real.cos (θ x) * dy) -
    Real.sin (y - a) * (θ' x * dx))]

private def σ (x dx dy : ℝ) : ℝ := √(θ' x ^ 2 * dx ^ 2 + Real.cos (θ x) ^ 2 * dy ^ 2)

private lemma σ_le_g (x dx dy : ℝ) : σ x dx dy ≤ √(dx ^ 2 + W x * dy ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  have h1 : θ' x ^ 2 * dx ^ 2 ≤ dx ^ 2 := by nlinarith [θ'_sq_le_one x, sq_nonneg dx]
  have h2 : Real.cos (θ x) ^ 2 * dy ^ 2 ≤ W x * dy ^ 2 := by
    have : 0 ≤ (x ^ 4 / (1 + x ^ 2) ^ 2) * dy ^ 2 := by positivity
    rw [W_eq_θ]; nlinarith
  linarith

private lemma σ_lt_g (x dx dy : ℝ) (hx : x ≠ 0) (hdy : dy ≠ 0) :
    σ x dx dy < √(dx ^ 2 + W x * dy ^ 2) := by
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have h1 : θ' x ^ 2 * dx ^ 2 ≤ dx ^ 2 := by nlinarith [θ'_sq_le_one x, sq_nonneg dx]
  have h2 : 0 < (x ^ 4 / (1 + x ^ 2) ^ 2) * dy ^ 2 := by positivity
  rw [W_eq_θ]; linarith

private lemma arccos_rho_le_integral (x y : ℝ → ℝ) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (a b y₀ ρ : ℝ) (hab : a ≤ b) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.arccos (ρ * (Real.cos (θ (x b)) * Real.cos (y b - y₀))) -
    Real.arccos (ρ * (Real.cos (θ (x a)) * Real.cos (y a - y₀))) ≤
      ∫ t in a..b, σ (x t) (deriv x t) (deriv y t) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.cos (θ (x t)) * Real.cos (y t - y₀)
  let ψ' : ℝ → ℝ := fun t ↦
    -Real.sin (θ (x t)) * Real.cos (y t - y₀) * (θ' (x t) * deriv x t) -
    Real.cos (θ (x t)) * Real.sin (y t - y₀) * deriv y t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hxt : HasDerivAt x (deriv x t) t := (hx.differentiable one_ne_zero t).hasDerivAt
    have hyt : HasDerivAt (fun s ↦ y s - y₀) (deriv y t) t :=
      ((hy.differentiable one_ne_zero t).hasDerivAt).sub_const y₀
    have hc1 : HasDerivAt (fun s ↦ Real.cos (θ (x s)))
        (-Real.sin (θ (x t)) * (θ' (x t) * deriv x t)) t :=
      ((hasDerivAt_θ (x t)).comp (h₂ := θ) t hxt).cos
    have hc2 := hyt.cos
    convert hc1.fun_mul hc2 using 1
    dsimp [ψ']; ring
  let F : ℝ → ℝ := fun t ↦ Real.arccos (ρ * ψ t)
  let F' : ℝ → ℝ := fun t ↦ -(1 / √(1 - (ρ * ψ t) ^ 2)) * (ρ * ψ' t)
  have hψ_abs : ∀ t : ℝ, |ψ t| ≤ 1 := fun t ↦ by
    dsimp [ψ]
    rw [abs_mul]
    nlinarith [Real.abs_cos_le_one (θ (x t)), Real.abs_cos_le_one (y t - y₀),
      abs_nonneg (Real.cos (θ (x t))), abs_nonneg (Real.cos (y t - y₀))]
  have hρψ_abs : ∀ t : ℝ, |ρ * ψ t| < 1 := fun t ↦ by
    rw [abs_mul, abs_of_pos hρ0]
    nlinarith [hψ_abs t, abs_nonneg (ψ t)]
  have hden_pos : ∀ t : ℝ, 0 < 1 - (ρ * ψ t) ^ 2 := fun t ↦ by
    have := hρψ_abs t
    rw [← sq_abs]
    nlinarith [abs_nonneg (ρ * ψ t)]
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have h1 : (ρ * ψ t) ^ 2 < 1 := by linarith [hden_pos t]
    have hne1 : ρ * ψ t ≠ -1 := fun h ↦ by rw [h] at h1; norm_num at h1
    have hne2 : ρ * ψ t ≠ 1 := fun h ↦ by rw [h] at h1; norm_num at h1
    exact (Real.hasDerivAt_arccos hne1 hne2).comp (h₂ := Real.arccos) t ((hψ_deriv t).const_mul ρ)
  have hF'_le : ∀ t : ℝ, F' t ≤ σ (x t) (deriv x t) (deriv y t) := fun t ↦ by
    have hd := hden_pos t
    have hcs := key_cauchy_schwarz (x t) (y t) y₀ (deriv x t) (deriv y t)
    have hsq : F' t ^ 2 ≤ σ (x t) (deriv x t) (deriv y t) ^ 2 := by
      dsimp [F', σ, ψ, ψ']
      rw [Real.sq_sqrt (by positivity), mul_pow, neg_sq, one_div, inv_pow, Real.sq_sqrt hd.le,
        inv_mul_le_iff₀ hd]
      have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
      have hden_le : 1 - ψ t ^ 2 ≤ 1 - (ρ * ψ t) ^ 2 := by
        dsimp [ψ]; nlinarith [sq_nonneg (ψ t)]
      have hcs' : (ρ * ψ' t) ^ 2 ≤ (1 - ψ t ^ 2) *
          (θ' (x t) ^ 2 * deriv x t ^ 2 + Real.cos (θ (x t)) ^ 2 * deriv y t ^ 2) := by
        dsimp [ψ, ψ'] at hcs ⊢
        nlinarith [sq_nonneg (ψ' t)]
      nlinarith [show 0 ≤ θ' (x t) ^ 2 * deriv x t ^ 2 +
        Real.cos (θ (x t)) ^ 2 * deriv y t ^ 2 by positivity]
    nlinarith [show 0 ≤ σ (x t) (deriv x t) (deriv y t) by rw [σ]; positivity]
  have hcx : Continuous x := hx.continuous
  have hcy : Continuous y := hy.continuous
  have hdx : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have hdy : Continuous (deriv y) := hy.continuous_deriv le_rfl
  have hθc : Continuous θ := continuous_θ
  have hθ'c : Continuous θ' := continuous_θ'
  have hψ_cont : Continuous ψ := by dsimp [ψ]; fun_prop
  have hψ'_cont : Continuous ψ' := by dsimp [ψ']; fun_prop
  have hF'_cont : Continuous F' :=
    ((continuous_const.div ((continuous_const.sub ((continuous_const.mul hψ_cont).pow 2)).sqrt)
      fun t ↦ (Real.sqrt_pos.2 (hden_pos t)).ne').neg).mul (continuous_const.mul hψ'_cont)
  have hσ_cont : Continuous (fun t ↦ σ (x t) (deriv x t) (deriv y t)) := by dsimp [σ]; fun_prop
  have hFTC : ∫ t in a..b, F' t = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      (hF'_cont.intervalIntegrable a b)
  rw [← hFTC]
  exact intervalIntegral.integral_mono_on hab (hF'_cont.intervalIntegrable a b)
    (hσ_cont.intervalIntegrable a b) fun t _ ↦ hF'_le t

private lemma sub_le_integral_σ (x y : ℝ → ℝ) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (a b y₁ y₂ : ℝ) (hab : a ≤ b) (hy_le : y₁ ≤ y₂) (hy_pi : y₂ - y₁ ≤ Real.pi)
    (hxa : x a = 0) (hya : y a = y₁) (hxb : x b = 0) (hyb : y b = y₂) :
    y₂ - y₁ ≤ ∫ t in a..b, σ (x t) (deriv x t) (deriv y t) := by
  have hlim : Tendsto (fun ρ : ℝ ↦
      Real.arccos (ρ * (Real.cos (θ (x b)) * Real.cos (y b - y₁))) -
      Real.arccos (ρ * (Real.cos (θ (x a)) * Real.cos (y a - y₁))))
      (𝓝[<] (1 : ℝ)) (𝓝 (y₂ - y₁)) := by
    have hc : Continuous (fun ρ : ℝ ↦
        Real.arccos (ρ * (Real.cos (θ (x b)) * Real.cos (y b - y₁))) -
        Real.arccos (ρ * (Real.cos (θ (x a)) * Real.cos (y a - y₁)))) := by fun_prop
    have hval : Real.arccos (1 * (Real.cos (θ (x b)) * Real.cos (y b - y₁))) -
        Real.arccos (1 * (Real.cos (θ (x a)) * Real.cos (y a - y₁))) = y₂ - y₁ := by
      simp only [hxa, hya, hxb, hyb, θ, zero_div, Real.cos_zero, one_mul, sub_self,
        Real.arccos_one, sub_zero]
      exact Real.arccos_cos (by linarith) hy_pi
    rw [← hval]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ρ in 𝓝[<] (1 : ℝ),
      Real.arccos (ρ * (Real.cos (θ (x b)) * Real.cos (y b - y₁))) -
      Real.arccos (ρ * (Real.cos (θ (x a)) * Real.cos (y a - y₁))) ≤
        ∫ t in a..b, σ (x t) (deriv x t) (deriv y t) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    exact arccos_rho_le_integral x y hx hy a b y₁ ρ hab hρ.1 hρ.2
  exact le_of_tendsto hlim hle

private lemma unique_equator_coords (x y : ℝ → ℝ) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hxa : x 0 = 0) (hya : y 0 = 0) (hxb : x Real.pi = 0) (hyb : y Real.pi = Real.pi)
    (hunit : ∀ t : ℝ, √(deriv x t ^ 2 + W (x t) * deriv y t ^ 2) = 1) :
    ∀ t ∈ Icc 0 Real.pi, x t = 0 ∧ y t = t := by
  have hpi : Real.pi ≤ ∫ t in (0 : ℝ)..Real.pi, σ (x t) (deriv x t) (deriv y t) := by
    simpa using sub_le_integral_σ x y hx hy 0 Real.pi 0 Real.pi Real.pi_pos.le Real.pi_pos.le
      (by linarith) hxa hya hxb hyb
  let h : ℝ → ℝ := fun t ↦ 1 - σ (x t) (deriv x t) (deriv y t)
  have hh_nonneg : ∀ t : ℝ, 0 ≤ h t := fun t ↦ by
    have := σ_le_g (x t) (deriv x t) (deriv y t)
    rw [hunit t] at this
    dsimp [h]; linarith
  have hcx : Continuous x := hx.continuous
  have hcy : Continuous y := hy.continuous
  have hdx : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have hdy : Continuous (deriv y) := hy.continuous_deriv le_rfl
  have hθc : Continuous θ := continuous_θ
  have hθ'c : Continuous θ' := continuous_θ'
  have hσ_cont : Continuous (fun t ↦ σ (x t) (deriv x t) (deriv y t)) := by dsimp [σ]; fun_prop
  have hh_cont : Continuous h := continuous_const.sub hσ_cont
  have hint_le : ∫ t in (0 : ℝ)..Real.pi, h t ≤ 0 := by
    have h1 : ∫ t in (0 : ℝ)..Real.pi, h t =
        (∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ)) -
          ∫ t in (0 : ℝ)..Real.pi, σ (x t) (deriv x t) (deriv y t) :=
      intervalIntegral.integral_sub intervalIntegrable_const (hσ_cont.intervalIntegrable 0 Real.pi)
    rw [h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    linarith
  have hx_zero : ∀ t ∈ Icc 0 Real.pi, x t = 0 := by
    intro t₀ ht₀
    by_contra hne
    obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 Real.pi_pos.le) hcx.norm.continuousOn
    have hxt₁_ne : x t₁ ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hne).trans_le (hmax ht₀))
    have ht₁_mem : t₁ ∈ Ioo 0 Real.pi := by
      refine ⟨lt_of_le_of_ne ht₁.1 ?_, lt_of_le_of_ne ht₁.2 ?_⟩
      · rintro rfl; exact hxt₁_ne hxa
      · rintro rfl; exact hxt₁_ne hxb
    have hdx_zero : deriv x t₁ = 0 := by
      rcases lt_trichotomy (x t₁) 0 with hlt | heq | hgt
      · have hmin : IsLocalMin x t₁ :=
          eventually_of_mem (Ioo_mem_nhds ht₁_mem.1 ht₁_mem.2) fun y hy ↦ by
            have hm : ‖x y‖ ≤ ‖x t₁‖ := hmax (Ioo_subset_Icc_self hy)
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hlt] at hm
            nlinarith [le_abs_self (x y), neg_le_abs (x y)]
        exact hmin.deriv_eq_zero
      · exact absurd heq hxt₁_ne
      · have hmx : IsLocalMax x t₁ :=
          eventually_of_mem (Ioo_mem_nhds ht₁_mem.1 ht₁_mem.2) fun y hy ↦ by
            have hm : ‖x y‖ ≤ ‖x t₁‖ := hmax (Ioo_subset_Icc_self hy)
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgt] at hm
            nlinarith [le_abs_self (x y), neg_le_abs (x y)]
        exact hmx.deriv_eq_zero
    have hdy_ne : deriv y t₁ ≠ 0 := fun hdy0 ↦ by
      have := hunit t₁
      simp [hdx_zero, hdy0] at this
    have hht₁_pos : 0 < h t₁ := by
      have hlt := σ_lt_g (x t₁) (deriv x t₁) (deriv y t₁) hxt₁_ne hdy_ne
      rw [hunit t₁] at hlt
      dsimp [h]; linarith
    have hint_pos : 0 < ∫ t in (0 : ℝ)..Real.pi, h t :=
      intervalIntegral.integral_pos Real.pi_pos hh_cont.continuousOn
        (fun t _ ↦ hh_nonneg t) ⟨t₁, ht₁, hht₁_pos⟩
    linarith
  intro t ht
  refine ⟨hx_zero t ht, ?_⟩
  have hdy_le : ∀ s ∈ Icc 0 Real.pi, deriv y s ≤ 1 := fun s hs ↦ by
    have hu := hunit s
    rw [hx_zero s hs, W_zero, one_mul] at hu
    have hsq : deriv x s ^ 2 + deriv y s ^ 2 = 1 := by
      have : √(deriv x s ^ 2 + deriv y s ^ 2) ^ 2 = 1 ^ 2 := by rw [hu]
      rwa [Real.sq_sqrt (by positivity), one_pow] at this
    nlinarith [sq_nonneg (deriv x s)]
  have hFTC1 : y t - y 0 = ∫ s in (0 : ℝ)..t, deriv y s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hy.differentiable one_ne_zero s).hasDerivAt)
      (hdy.intervalIntegrable 0 t)).symm
  have hFTC2 : y Real.pi - y t = ∫ s in t..Real.pi, deriv y s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hy.differentiable one_ne_zero s).hasDerivAt)
      (hdy.intervalIntegrable t Real.pi)).symm
  have hle1 : ∫ s in (0 : ℝ)..t, deriv y s ≤ t := by
    calc ∫ s in (0 : ℝ)..t, deriv y s
        ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
          intervalIntegral.integral_mono_on ht.1 (hdy.intervalIntegrable 0 t)
            intervalIntegrable_const fun s hs ↦ hdy_le s ⟨hs.1, hs.2.trans ht.2⟩
      _ = t := by simp
  have hle2 : ∫ s in t..Real.pi, deriv y s ≤ Real.pi - t := by
    calc ∫ s in t..Real.pi, deriv y s
        ≤ ∫ _ in t..Real.pi, (1 : ℝ) :=
          intervalIntegral.integral_mono_on ht.2 (hdy.intervalIntegrable t Real.pi)
            intervalIntegrable_const fun s hs ↦ hdy_le s ⟨ht.1.trans hs.1, hs.2⟩
      _ = Real.pi - t := by simp
  linarith

/-! #### Conjugate point shortening past `π` -/

private lemma sqrt_le_half_add_one {r : ℝ} (hr : 0 ≤ r) : √r ≤ (r + 1) / 2 := by
  nlinarith [sq_nonneg (√r - 1), Real.sq_sqrt hr]

private lemma short_curve_integral_lt (ε : ℝ) (hε : 0 < ε) :
    let T := Real.pi + ε
    ∃ δ : ℝ,
      ∫ t in (0 : ℝ)..T,
        √((δ * (Real.pi / T) * Real.cos (Real.pi * t / T)) ^ 2 +
          W (δ * Real.sin (Real.pi * t / T))) < T := by
  intro T
  have hpi : 0 < Real.pi := Real.pi_pos
  have hT : 0 < T := by dsimp [T]; linarith
  have hpiT : Real.pi < T := by dsimp [T]; linarith
  have hratio : (Real.pi / T) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]; nlinarith
  let β : ℝ := 1 - (Real.pi / T) ^ 2
  have hβ : 0 < β := by dsimp [β]; linarith
  let δ : ℝ := √(β / 16)
  have hδ_sq : δ ^ 2 = β / 16 := Real.sq_sqrt (by positivity)
  refine ⟨δ, ?_⟩
  let r : ℝ → ℝ := fun t ↦
    (δ * (Real.pi / T) * Real.cos (Real.pi * t / T)) ^ 2 + W (δ * Real.sin (Real.pi * t / T))
  let g : ℝ → ℝ := fun t ↦
    1 + δ ^ 2 / 2 * ((((Real.pi / T) ^ 2 - 1) / 2 + 4 * δ ^ 2) +
      ((Real.pi / T) ^ 2 + 1) / 2 * Real.cos (2 * (Real.pi * t / T)))
  have hr_cont : Continuous r := by
    have hc1 : Continuous (fun t : ℝ ↦ δ * Real.sin (Real.pi * t / T)) := by fun_prop
    have hcW : Continuous (fun t : ℝ ↦ W (δ * Real.sin (Real.pi * t / T))) :=
      (contDiff_W (n := 1)).continuous.comp hc1
    exact ((continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).pow 2).add hcW
  have hsqrt_cont : Continuous (fun t ↦ √(r t)) := Real.continuous_sqrt.comp hr_cont
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hle : ∀ t : ℝ, √(r t) ≤ g t := fun t ↦ by
    have hr0 : 0 ≤ r t := by
      dsimp [r]
      have := W_ge (δ * Real.sin (Real.pi * t / T))
      nlinarith [sq_nonneg (δ * (Real.pi / T) * Real.cos (Real.pi * t / T))]
    have h1 : √(r t) ≤ (r t + 1) / 2 := sqrt_le_half_add_one hr0
    let u := Real.pi * t / T
    have hW := W_sub_one_le (δ * Real.sin u)
    have hsin4 : Real.sin u ^ 4 ≤ 1 := by
      have hsin2 : Real.sin u ^ 2 ≤ 1 := Real.sin_sq_le_one u
      nlinarith [sq_nonneg (Real.sin u)]
    have htrig : (Real.pi / T) ^ 2 * Real.cos u ^ 2 - Real.sin u ^ 2 =
        ((Real.pi / T) ^ 2 - 1) / 2 + ((Real.pi / T) ^ 2 + 1) / 2 * Real.cos (2 * u) := by
      have hsc := Real.sin_sq_add_cos_sq u
      have hc2 := Real.cos_two_mul' u
      nlinarith
    have h4 : (δ * Real.sin u) ^ 4 ≤ δ ^ 4 := by
      rw [mul_pow]; nlinarith [show 0 ≤ δ ^ 4 by positivity]
    have hr_le : r t - 1 ≤ δ ^ 2 * ((((Real.pi / T) ^ 2 - 1) / 2 + 4 * δ ^ 2) +
        ((Real.pi / T) ^ 2 + 1) / 2 * Real.cos (2 * u)) := by
      dsimp [r]
      have hmul : (δ * (Real.pi / T) * Real.cos u) ^ 2 - (δ * Real.sin u) ^ 2 =
          δ ^ 2 * ((Real.pi / T) ^ 2 * Real.cos u ^ 2 - Real.sin u ^ 2) := by ring
      rw [htrig] at hmul
      nlinarith [show 0 ≤ δ ^ 2 by positivity]
    dsimp [g]; linarith
  let G : ℝ → ℝ := fun t ↦
    (1 + δ ^ 2 / 2 * (((Real.pi / T) ^ 2 - 1) / 2 + 4 * δ ^ 2)) * t +
    δ ^ 2 / 2 * ((Real.pi / T) ^ 2 + 1) / 2 * (T / (2 * Real.pi)) *
      Real.sin (2 * (Real.pi * t / T))
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t ↦ by
    have ht1 : HasDerivAt (fun s : ℝ ↦ 2 * (Real.pi * s / T)) (2 * Real.pi / T) t := by
      convert (hasDerivAt_id t).const_mul (2 * Real.pi / T) using 1
      · ext s; simp only [id_eq]; ring
      · ring
    have hfst : HasDerivAt
        (fun s : ℝ ↦ (1 + δ ^ 2 / 2 * (((Real.pi / T) ^ 2 - 1) / 2 + 4 * δ ^ 2)) * s)
        (1 + δ ^ 2 / 2 * (((Real.pi / T) ^ 2 - 1) / 2 + 4 * δ ^ 2)) t := by
      simpa using (hasDerivAt_id t).const_mul
        (1 + δ ^ 2 / 2 * (((Real.pi / T) ^ 2 - 1) / 2 + 4 * δ ^ 2))
    have hsnd := ht1.sin.const_mul (δ ^ 2 / 2 * ((Real.pi / T) ^ 2 + 1) / 2 * (T / (2 * Real.pi)))
    convert hfst.fun_add hsnd using 1
    dsimp [g]; field_simp [hT.ne', hpi.ne']; ring
  have hFTC : ∫ t in (0 : ℝ)..T, g t = G T - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
      (hg_cont.intervalIntegrable 0 T)
  have hGT : G T - G 0 = (1 + δ ^ 2 / 2 * (((Real.pi / T) ^ 2 - 1) / 2 + 4 * δ ^ 2)) * T := by
    dsimp [G]
    have h1 : 2 * (Real.pi * T / T) = 2 * Real.pi := by field_simp [hT.ne']
    have h2 : 2 * (Real.pi * 0 / T) = 0 := by ring
    rw [h1, h2, Real.sin_two_pi, Real.sin_zero]; ring
  have hint_le : ∫ t in (0 : ℝ)..T, √(r t) ≤ ∫ t in (0 : ℝ)..T, g t :=
    intervalIntegral.integral_mono_on hT.le (hsqrt_cont.intervalIntegrable 0 T)
      (hg_cont.intervalIntegrable 0 T) fun t _ ↦ hle t
  have hneg : ((Real.pi / T) ^ 2 - 1) / 2 + 4 * δ ^ 2 = -β / 4 := by
    rw [hδ_sq]; dsimp [β]; ring
  have hδ2_pos : 0 < δ ^ 2 := by rw [hδ_sq]; positivity
  have hprod : 0 < δ ^ 2 * β * T := by positivity
  rw [hFTC, hGT, hneg] at hint_le
  nlinarith

/-! #### The equator geodesic `γ₀(t) = (0, t)` -/

private def mkE (x y : ℝ) : E := !₂[x, y]

private lemma mkE_zero (x y : ℝ) : mkE x y 0 = x := rfl

private lemma mkE_one (x y : ℝ) : mkE x y 1 = y := rfl

/-- The equator curve `γ₀(t) = (0, t)` on `WarpedPlane`. -/
@[expose] def γ₀ (t : ℝ) : WarpedPlane := ⟨!₂[0, t]⟩

/-- Underlying `ℝ²` coordinates of the equator curve `γ₀`. -/
@[simp]
theorem γ₀_toE (t : ℝ) : (γ₀ t).toE = !₂[0, t] := rfl

private lemma contMDiff_γ₀ {n : WithTop ℕ∞} : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n γ₀ := by
  rw [contMDiff_iff_toE]
  have h : (WarpedPlane.toE ∘ γ₀) = fun t : ℝ ↦ t • mkE 0 1 := by
    ext t i
    fin_cases i <;> simp [γ₀, mkE]
  rw [h]
  exact contDiff_id.smul contDiff_const

private lemma norm_mfderiv_γ₀ (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₀ t 1‖ = 1 := by
  rw [norm_mfderiv_eq γ₀ contMDiff_γ₀ t]
  have h0 : (fun s ↦ (γ₀ s).toE 0) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
  have h1 : (fun s ↦ (γ₀ s).toE 1) = id := funext fun _ ↦ rfl
  rw [h0, h1, deriv_const', deriv_id]
  simp [γ₀, W_zero]

private lemma edist_equator (a b : ℝ) (hab : a ≤ b) (hpi : b - a ≤ Real.pi) :
    edist (γ₀ a) (γ₀ b) = ENNReal.ofReal (b - a) := by
  apply le_antisymm
  · calc edist (γ₀ a) (γ₀ b)
        ≤ pathELength 𝓘(ℝ, E) γ₀ a b :=
          TauCeti.IsRiemannianManifold.edist_le_pathELength contMDiff_γ₀.contMDiffOn hab
      _ = ENNReal.ofReal (b - a) := by
          rw [pathELength_eq_ofReal_integral γ₀ contMDiff_γ₀ hab]
          have h0 : (fun s ↦ (γ₀ s).toE 0) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
          have h1 : (fun s ↦ (γ₀ s).toE 1) = id := funext fun _ ↦ rfl
          rw [h0, h1]
          simp [γ₀, W_zero]
  · rcases hab.eq_or_lt with rfl | hlt
    · simp
    · apply le_of_forall_gt
      intro r hr
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (γ₀ a) (γ₀ b)] at hr
      obtain ⟨γ, hγa, hγb, hγ, hlen, -, -⟩ :=
        exists_lt_locally_constant_of_riemannianEDist_lt hr hlt
      let x := fun s ↦ (γ s).toE 0
      let y := fun s ↦ (γ s).toE 1
      have hγE : ContDiff ℝ 1 (WarpedPlane.toE ∘ γ) := contMDiff_iff_toE.1 hγ
      have hx : ContDiff ℝ 1 x := (proj 0).contDiff.comp hγE
      have hy : ContDiff ℝ 1 y := (proj 1).contDiff.comp hγE
      have hxa : x a = 0 := by change (γ a).toE 0 = 0; rw [hγa]; rfl
      have hya : y a = a := by change (γ a).toE 1 = a; rw [hγa]; rfl
      have hxb : x b = 0 := by change (γ b).toE 0 = 0; rw [hγb]; rfl
      have hyb : y b = b := by change (γ b).toE 1 = b; rw [hγb]; rfl
      have hsub := sub_le_integral_σ x y hx hy a b a b hab hab hpi hxa hya hxb hyb
      have hcx : Continuous x := hx.continuous
      have hdx : Continuous (deriv x) := hx.continuous_deriv le_rfl
      have hdy : Continuous (deriv y) := hy.continuous_deriv le_rfl
      have hθc : Continuous θ := continuous_θ
      have hθ'c : Continuous θ' := continuous_θ'
      have hσ_cont : Continuous (fun t ↦ σ (x t) (deriv x t) (deriv y t)) := by dsimp [σ]; fun_prop
      have hW_cont : Continuous (fun t ↦ W (x t)) := (contDiff_W (n := 1)).continuous.comp hcx
      have hf_cont : Continuous (fun t ↦ √(deriv x t ^ 2 + W (x t) * deriv y t ^ 2)) :=
        Real.continuous_sqrt.comp ((hdx.pow 2).add (hW_cont.mul (hdy.pow 2)))
      have hmono : ∫ t in a..b, σ (x t) (deriv x t) (deriv y t) ≤
          ∫ t in a..b, √(deriv x t ^ 2 + W (x t) * deriv y t ^ 2) :=
        intervalIntegral.integral_mono_on hab (hσ_cont.intervalIntegrable a b)
          (hf_cont.intervalIntegrable a b) fun _ _ ↦ σ_le_g _ _ _
      have hof : ENNReal.ofReal (b - a) ≤ pathELength 𝓘(ℝ, E) γ a b := by
        rw [pathELength_eq_ofReal_integral γ hγ hab]
        exact ENNReal.ofReal_le_ofReal (hsub.trans hmono)
      exact hof.trans_lt hlen

private lemma dist_equator (a b : ℝ) (hab : a ≤ b) (hpi : b - a ≤ Real.pi) :
    dist (γ₀ a) (γ₀ b) = b - a := by
  have h := edist_equator a b hab hpi
  rw [edist_dist] at h
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (by linarith)).1 h

/-- The equator `γ₀(t) = (0, t)` is a unit-speed geodesic in `WarpedPlane`. -/
theorem isUnitSpeedGeodesic_γ₀ : IsUnitSpeedGeodesic E γ₀ := by
  refine ⟨contMDiff_γ₀, norm_mfderiv_γ₀, fun t ↦ ⟨1, zero_lt_one, fun a ha b hb hab ↦ ?_⟩⟩
  rw [mem_Ioo] at ha hb
  exact dist_equator a b hab (by linarith [Real.pi_gt_three])

private lemma dist_lt_add_eps (ε : ℝ) (hε : 0 < ε) :
    dist (γ₀ 0) (γ₀ (Real.pi + ε)) < Real.pi + ε := by
  let T := Real.pi + ε
  have hT : 0 < T := by dsimp [T]; linarith [Real.pi_pos]
  obtain ⟨δ, hδ⟩ := short_curve_integral_lt ε hε
  let η : ℝ → WarpedPlane := fun t ↦ ofE (mkE (δ * Real.sin (Real.pi * t / T)) t)
  have hη : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η := by
    rw [contMDiff_iff_toE]
    have h : (WarpedPlane.toE ∘ η) =
        fun t : ℝ ↦ (δ * Real.sin (Real.pi * t / T)) • mkE 1 0 + t • mkE 0 1 := by
      ext t i
      fin_cases i <;> simp [η, ofE, mkE]
    rw [h]
    have hsc : ContDiff ℝ 1 (fun t : ℝ ↦ δ * Real.sin (Real.pi * t / T)) :=
      contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const T))
    exact (hsc.smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hη0 : η 0 = γ₀ 0 := by
    apply equivE.injective
    ext i; fin_cases i <;> simp [equivE, η, γ₀, ofE, mkE]
  have hηT : η T = γ₀ T := by
    apply equivE.injective
    have hpiT : Real.pi * T / T = Real.pi := by field_simp [hT.ne']
    ext i; fin_cases i <;> simp [equivE, η, γ₀, ofE, mkE, hpiT]
  have hle : edist (γ₀ 0) (γ₀ T) ≤ pathELength 𝓘(ℝ, E) η 0 T := by
    rw [← hη0, ← hηT]
    exact TauCeti.IsRiemannianManifold.edist_le_pathELength hη.contMDiffOn hT.le
  have hpath : pathELength 𝓘(ℝ, E) η 0 T = ENNReal.ofReal
      (∫ t in (0 : ℝ)..T,
        √((δ * (Real.pi / T) * Real.cos (Real.pi * t / T)) ^ 2 +
          W (δ * Real.sin (Real.pi * t / T)))) := by
    rw [pathELength_eq_ofReal_integral η hη hT.le]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hdx : deriv (fun s ↦ (η s).toE 0) t = δ * (Real.pi / T) * Real.cos (Real.pi * t / T) := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s / T) (Real.pi / T) t := by
        convert (hasDerivAt_id t).const_mul (Real.pi / T) using 1
        · ext s; simp only [id_eq]; ring
        · ring
      have hd2 := hd1.sin.const_mul δ
      change deriv (fun s : ℝ ↦ δ * Real.sin (Real.pi * s / T)) t = _
      rw [hd2.deriv]; ring
    have hdy : deriv (fun s ↦ (η s).toE 1) t = 1 := by
      change deriv (fun s : ℝ ↦ s) t = 1
      simp
    rw [hdx, hdy]
    simp [η, ofE, mkE_zero]
  rw [hpath] at hle
  have hlt : edist (γ₀ 0) (γ₀ T) < ENNReal.ofReal T :=
    hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hT).2 hδ)
  rw [edist_dist] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff hT).1 hlt

/-- The point `γ₀(π) = (0, π)` lies in the cut locus of `γ₀(0) = (0, 0)` on `WarpedPlane`. -/
theorem γ₀_pi_mem_cutLocus : γ₀ Real.pi ∈ geodesicCutLocus E (γ₀ 0) := by
  refine ⟨γ₀, Real.pi, isUnitSpeedGeodesic_γ₀, rfl, Real.pi_pos, rfl, ?_, dist_lt_add_eps⟩
  intro t ht
  simpa using dist_equator 0 t ht.1 (by linarith [ht.2])

/-- The equator `γ₀` is the unique unit-speed minimizing geodesic from `γ₀(0)` to `γ₀(π)` on
`WarpedPlane`. -/
theorem unique_minimizing_from_zero_to_pi (γ : ℝ → WarpedPlane)
    (hγ : IsMinimizingGeodesicFromTo E (γ₀ 0) (γ₀ Real.pi) γ) :
    ∀ t ∈ Icc 0 (dist (γ₀ 0) (γ₀ Real.pi)), γ t = γ₀ t := by
  obtain ⟨⟨hγ_smooth, hγ_unit, -⟩, hγ0, hγpi, -⟩ := hγ
  have hdist : dist (γ₀ 0) (γ₀ Real.pi) = Real.pi := by
    simpa using dist_equator 0 Real.pi Real.pi_pos.le (by linarith)
  rw [hdist] at hγpi ⊢
  let x := fun s ↦ (γ s).toE 0
  let y := fun s ↦ (γ s).toE 1
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ := hγ_smooth.of_le (by norm_cast)
  have hγE : ContDiff ℝ 1 (WarpedPlane.toE ∘ γ) := contMDiff_iff_toE.1 h1
  have hx : ContDiff ℝ 1 x := (proj 0).contDiff.comp hγE
  have hy : ContDiff ℝ 1 y := (proj 1).contDiff.comp hγE
  have hxa : x 0 = 0 := by change (γ 0).toE 0 = 0; rw [hγ0]; rfl
  have hya : y 0 = 0 := by change (γ 0).toE 1 = 0; rw [hγ0]; rfl
  have hxb : x Real.pi = 0 := by change (γ Real.pi).toE 0 = 0; rw [hγpi]; rfl
  have hyb : y Real.pi = Real.pi := by change (γ Real.pi).toE 1 = Real.pi; rw [hγpi]; rfl
  have hunit : ∀ t : ℝ, √(deriv x t ^ 2 + W (x t) * deriv y t ^ 2) = 1 := fun t ↦ by
    rw [← norm_mfderiv_eq γ h1 t, hγ_unit t]
  have heq := unique_equator_coords x y hx hy hxa hya hxb hyb hunit
  intro t ht
  obtain ⟨hxt, hyt⟩ := heq t ht
  apply equivE.injective
  ext i
  fin_cases i
  · exact hxt
  · exact hyt

private lemma γ₀_pi_not_mem_multiple :
    γ₀ Real.pi ∉ {q' : WarpedPlane | ∃ γ₁ γ₂ : ℝ → WarpedPlane,
      IsMinimizingGeodesicFromTo E (γ₀ 0) q' γ₁ ∧
      IsMinimizingGeodesicFromTo E (γ₀ 0) q' γ₂ ∧
      ¬ EqOn γ₁ γ₂ (Icc 0 (dist (γ₀ 0) q'))} := by
  rintro ⟨γ₁, γ₂, hγ₁, hγ₂, hneq⟩
  apply hneq
  intro t ht
  rw [unique_minimizing_from_zero_to_pi γ₁ hγ₁ t ht,
    unique_minimizing_from_zero_to_pi γ₂ hγ₂ t ht]

end WarpedCutLocus

/-- **Cut locus need not coincide with the set of points with multiple minimizing geodesics.**
There exists a complete connected smooth Riemannian manifold `M` (namely `ℝ²` with the warped
metric `dx² + W(x) dy²`) and a point `q ∈ M` whose cut locus contains a conjugate point `q'`
connected to `q` by a unique length-minimizing geodesic. -/
theorem cutLocus_eq_multiple_minimizing_geodesics_false :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
         [FiniteDimensional ℝ E] [Nontrivial E]
         (M : Type) [MetricSpace M] [CompleteSpace M] [ConnectedSpace M]
         [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
         [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
         [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
         [IsRiemannianManifold 𝓘(ℝ, E) M]
         (q : M),
         geodesicCutLocus E q = {q' : M | ∃ γ₁ γ₂ : ℝ → M,
           IsMinimizingGeodesicFromTo E q q' γ₁ ∧
           IsMinimizingGeodesicFromTo E q q' γ₂ ∧
           ¬ EqOn γ₁ γ₂ (Icc 0 (dist q q'))}) := by
  intro h
  have heq := h WarpedCutLocus.E WarpedCutLocus.WarpedPlane (WarpedCutLocus.γ₀ 0)
  have hmem : WarpedCutLocus.γ₀ Real.pi ∈
      geodesicCutLocus WarpedCutLocus.E (WarpedCutLocus.γ₀ 0) :=
    WarpedCutLocus.γ₀_pi_mem_cutLocus
  rw [heq] at hmem
  exact WarpedCutLocus.γ₀_pi_not_mem_multiple hmem

end TauCeti.Manifold

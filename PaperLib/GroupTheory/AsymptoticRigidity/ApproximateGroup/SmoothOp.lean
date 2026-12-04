module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.GleasonSmoothing
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.SpectralPerturb
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.CompactOpen

/-!
# Left-Regular Representation and Compact Smoothing Operators on `L²(G, ℝ)`

This module constructs the left-regular unitary representation `leftTransIsom` of a locally
compact Hausdorff topological group `G` on `Lp ℝ 2 μ` (with respect to left Haar measure `μ`),
its strong continuity, and the compact smoothing operators
`(smoothOp μ F v₀ g)(x) = F x * ⟪g, leftTransIsom μ x v₀⟫` together with their nonnegative
compact self-adjoint Gram operators `smoothGramOp = B ∘ B†`.

## Main declarations

* `Group.SmoothOp.leftTransIsom`: left-regular unitary rep `G →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ)`.
* `Group.SmoothOp.continuous_leftTransIsom_apply`: strong continuity of `g ↦ leftTransIsom μ g v`.
* `Group.SmoothOp.smoothOp`: compact integral smoothing operator `Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ`.
* `Group.SmoothOp.isCompactOperator_smoothOp`: compactness of `smoothOp`.
* `Group.SmoothOp.conjByIsom_smoothOp`: exact intertwining under left translations.
* `Group.SmoothOp.smoothGramOp`: compact symmetric nonnegative operator `B ∘ B†`.
* `Group.SmoothOp.fixed_of_fixed_pos_eigenvectors_gram`: if a unitary `U` fixes every positive
  eigenvector of `B ∘ B†`, then `U (B g) = B g` for all `g`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Pointwise Topology

namespace Group
namespace SmoothOp

section LeftRegularRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]

/-- Left translation `y ↦ g⁻¹ * y` as a linear isometry equivalence on `Lp ℝ 2 μ`. -/
noncomputable def leftTransEquiv (μ : Measure G) [Measure.IsMulLeftInvariant μ] (g : G) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := Lp.compMeasurePreserving (fun y ↦ g⁻¹ * y) (measurePreserving_mul_left μ g⁻¹)
  invFun := Lp.compMeasurePreserving (fun y ↦ g * y) (measurePreserving_mul_left μ g)
  map_add' u v := map_add _ u v
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • u) (measurePreserving_mul_left μ g⁻¹),
      Lp.coeFn_smul c (Lp.compMeasurePreserving (fun y ↦ g⁻¹ * y)
        (measurePreserving_mul_left μ g⁻¹) u),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u),
      Lp.coeFn_compMeasurePreserving u (measurePreserving_mul_left μ g⁻¹)] with y h1 h2 h3 h4
    change (Lp.compMeasurePreserving (fun x ↦ g⁻¹ * x) (measurePreserving_mul_left μ g⁻¹)
      (c • u)) y = (c • Lp.compMeasurePreserving (fun x ↦ g⁻¹ * x)
      (measurePreserving_mul_left μ g⁻¹) u) y
    rw [h1, h3, h2, Pi.smul_apply, h4]
    rfl
  left_inv u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (fun y ↦ g⁻¹ * y) (measurePreserving_mul_left μ g⁻¹) u)
        (measurePreserving_mul_left μ g),
      (measurePreserving_mul_left μ g).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u (measurePreserving_mul_left μ g⁻¹))] with y h1 h2
    simpa [Function.comp] using h1.trans h2
  right_inv u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (fun y ↦ g * y) (measurePreserving_mul_left μ g) u)
        (measurePreserving_mul_left μ g⁻¹),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u (measurePreserving_mul_left μ g))] with y h1 h2
    simpa [Function.comp] using h1.trans h2
  norm_map' u := Lp.norm_compMeasurePreserving u (measurePreserving_mul_left μ g⁻¹)

/-- The left-regular unitary representation `G →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ)`. -/
noncomputable def leftTransIsom (μ : Measure G) [Measure.IsMulLeftInvariant μ] :
    G →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) where
  toFun := leftTransEquiv μ
  map_one' := by
    ext u
    filter_upwards [Lp.coeFn_compMeasurePreserving u (measurePreserving_mul_left μ (1 : G)⁻¹)]
      with y hy
    simpa [leftTransEquiv, Function.comp] using hy
  map_mul' g h := by
    ext u
    filter_upwards [Lp.coeFn_compMeasurePreserving u (measurePreserving_mul_left μ (g * h)⁻¹),
      Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (fun y ↦ h⁻¹ * y) (measurePreserving_mul_left μ h⁻¹) u)
        (measurePreserving_mul_left μ g⁻¹),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u (measurePreserving_mul_left μ h⁻¹))] with y h1 h2 h3
    change (leftTransEquiv μ (g * h) u) y = (leftTransEquiv μ g (leftTransEquiv μ h u)) y
    have hL : (leftTransEquiv μ (g * h) u) y = u ((g * h)⁻¹ * y) := h1
    have hR : (leftTransEquiv μ g (leftTransEquiv μ h u)) y = u (h⁻¹ * (g⁻¹ * y)) := h2.trans h3
    rw [hL, hR, mul_inv_rev, mul_assoc]

/-- Pointwise a.e. formula for `leftTransIsom μ g u`. -/
theorem coeFn_leftTransIsom (μ : Measure G) [Measure.IsMulLeftInvariant μ] (g : G)
    (u : Lp ℝ 2 μ) :
    (leftTransIsom μ g u : G → ℝ) =ᵐ[μ] fun y ↦ u (g⁻¹ * y) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_mul_left μ g⁻¹)

/-- Action of `leftTransIsom μ g` on `MemLp.toLp f hf`. -/
theorem leftTransIsom_toLp (μ : Measure G) [Measure.IsMulLeftInvariant μ] (g : G)
    {f : G → ℝ} (hf : MemLp f 2 μ) :
    leftTransIsom μ g (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_mul_left μ g⁻¹)).toLp
        (fun y ↦ f (g⁻¹ * y)) := by
  apply Lp.ext
  filter_upwards [coeFn_leftTransIsom μ g (hf.toLp f),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (hf.coeFn_toLp),
    (hf.comp_measurePreserving (measurePreserving_mul_left μ g⁻¹)).coeFn_toLp] with y h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- Inverse of `leftTransIsom μ g` is `leftTransIsom μ g⁻¹`. -/
@[simp] theorem leftTransIsom_symm (μ : Measure G) [Measure.IsMulLeftInvariant μ] (g : G) :
    (leftTransIsom μ g).symm = leftTransIsom μ g⁻¹ := by
  ext u
  simp

/-- Strong continuity of `g ↦ leftTransIsom μ g v` on `Lp ℝ 2 μ` for a regular Haar measure `μ`. -/
theorem continuous_leftTransIsom_apply [LocallyCompactSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [μ.InnerRegularCompactLTTop] (v : Lp ℝ 2 μ) :
    Continuous (fun g : G ↦ leftTransIsom μ g v) := by
  let act : G → C(G, G) := fun g ↦
    ⟨fun y ↦ g⁻¹ * y, continuous_const.mul continuous_id⟩
  have hact_cont : Continuous act := by
    refine ContinuousMap.continuous_of_continuous_uncurry act ?_
    exact (continuous_inv.comp continuous_fst).mul continuous_snd
  have hmp : ∀ g : G, MeasurePreserving (act g) μ μ := fun g ↦
    measurePreserving_mul_left μ g⁻¹
  exact continuous_const.compMeasurePreservingLp hact_cont hmp (by norm_num)

end LeftRegularRep

section CompactSupportL2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- A continuous function vanishing outside a compact set has `HasCompactSupport`. -/
theorem hasCompactSupport_of_vanishing_outside [T2Space G] {K : Set G} (hK : IsCompact K)
    {f : G → ℝ} (hf0 : ∀ x, x ∉ K → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
    by_contra hnot
    exact hx (hf0 x hnot)

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Two continuous functions agreeing `μ`-a.e. for a Haar measure `μ` agree everywhere. -/
theorem eq_of_ae_eq_continuous (μ : Measure G) [Measure.IsOpenPosMeasure μ]
    {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g) (hae : f =ᵐ[μ] g) :
    ∀ x : G, f x = g x := fun x ↦ by
  by_contra hne
  have hopen : IsOpen {y : G | f y ≠ g y} := isOpen_ne_fun hf hg
  have hpos : 0 < μ {y : G | f y ≠ g y} := hopen.measure_pos μ ⟨x, hne⟩
  have hzero : μ {y : G | f y ≠ g y} = 0 := hae
  exact (ne_of_gt hpos) hzero

omit [Group G] [IsTopologicalGroup G] in
/-- `L²`-norm bound `‖hf.toLp f‖ ≤ M * √(μ K).toReal` for continuous `f` bounded by `M` and
vanishing outside compact `K`. -/
theorem norm_toLp_le_of_vanishing_outside [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K : Set G} (hK : IsCompact K) {f : G → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, x ∉ K → f x = 0) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M)
    (hmem : MemLp f 2 μ) :
    ‖hmem.toLp f‖ ≤ M * Real.sqrt (μ K).toReal := by
  have hsq : ‖hmem.toLp f‖ ^ 2 = ∫ x, f x * f x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    simp [hx, sq]
  have hint_le : ∫ x, f x * f x ∂μ ≤ M * M * (μ K).toReal := by
    have habs := abs_integral_mul_le μ hK hf hf hf0 hM hfM hfM
    exact le_trans (le_abs_self _) habs
  have hsq_le : ‖hmem.toLp f‖ ^ 2 ≤ (M * Real.sqrt (μ K).toReal) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    linarith
  have hrhs_nn : 0 ≤ M * Real.sqrt (μ K).toReal := mul_nonneg hM (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (hmem.toLp f)]

end CompactSupportL2

section SmoothOperator

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]

/-- Pointwise evaluation `(smoothApply μ F v₀ g)(x) = F x * ⟪g, leftTransIsom μ x v₀⟫`. -/
noncomputable def smoothApply (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (F : G → ℝ) (v₀ g : Lp ℝ 2 μ) (x : G) : ℝ :=
  F x * ⟪g, leftTransIsom μ x v₀⟫

/-- On continuous compactly supported functions `g₀` and `ψ` (with `v₀ = toLp (fun z ↦ ψ z⁻¹)`),
`smoothApply μ F v₀ (toLp g₀) x = F x * rightConv μ g₀ ψ x`. -/
theorem smoothApply_eq_rightConv (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (F : G → ℝ) {g₀ ψ : G → ℝ} (hg₀ : MemLp g₀ 2 μ) (hψinv : MemLp (fun z ↦ ψ z⁻¹) 2 μ)
    (x : G) :
    smoothApply μ F (hψinv.toLp (fun z ↦ ψ z⁻¹)) (hg₀.toLp g₀) x =
      F x * rightConv μ g₀ ψ x := by
  unfold smoothApply
  change F x * ⟪_, _⟫ = F x * ∫ y, g₀ y * ψ (y⁻¹ * x) ∂μ
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg₀.coeFn_toLp, coeFn_leftTransIsom μ x (hψinv.toLp (fun z ↦ ψ z⁻¹)),
    (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae_eq_comp hψinv.coeFn_toLp]
    with y h1 h2 h3
  have h4 : (leftTransIsom μ x (hψinv.toLp (fun z ↦ ψ z⁻¹))) y = ψ (y⁻¹ * x) := by
    have h23 := h2.trans h3
    simpa [mul_inv_rev] using h23
  rw [h1, h4, real_inner_eq_re_inner]
  simp [mul_comm]

/-- Continuity of `x ↦ smoothApply μ F v₀ g x`. -/
theorem continuous_smoothApply [LocallyCompactSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ]
    [μ.InnerRegularCompactLTTop] {F : G → ℝ} (hFc : Continuous F) (v₀ g : Lp ℝ 2 μ) :
    Continuous (smoothApply μ F v₀ g) :=
  hFc.mul (continuous_const.inner (continuous_leftTransIsom_apply μ v₀))

/-- Support bound for `smoothApply`. -/
theorem smoothApply_eq_zero_of_not_mem (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    {K : Set G} {F : G → ℝ} (hF0 : ∀ x, x ∉ K → F x = 0) (v₀ g : Lp ℝ 2 μ)
    {x : G} (hx : x ∉ K) :
    smoothApply μ F v₀ g x = 0 := by
  simp [smoothApply, hF0 x hx]

/-- Pointwise bound `|smoothApply μ F v₀ g x| ≤ |F x| * ‖v₀‖ * ‖g‖`. -/
theorem abs_smoothApply_le (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (F : G → ℝ) (v₀ g : Lp ℝ 2 μ) (x : G) :
    |smoothApply μ F v₀ g x| ≤ |F x| * ‖v₀‖ * ‖g‖ := by
  unfold smoothApply
  rw [abs_mul]
  have hcs : |⟪g, leftTransIsom μ x v₀⟫| ≤ ‖g‖ * ‖v₀‖ := by
    calc |⟪g, leftTransIsom μ x v₀⟫| ≤ ‖g‖ * ‖leftTransIsom μ x v₀‖ := abs_real_inner_le_norm _ _
      _ = ‖g‖ * ‖v₀‖ := by rw [(leftTransIsom μ x).norm_map]
  calc |F x| * |⟪g, leftTransIsom μ x v₀⟫| ≤ |F x| * (‖g‖ * ‖v₀‖) :=
        mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    _ = |F x| * ‖v₀‖ * ‖g‖ := by ring

/-- Right-increment bound for `smoothApply`. -/
theorem abs_smoothApply_right_sub_le (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (F : G → ℝ) (v₀ g : Lp ℝ 2 μ) (x z : G) :
    |smoothApply μ F v₀ g (x * z) - smoothApply μ F v₀ g x| ≤
      |F (x * z) - F x| * ‖v₀‖ * ‖g‖ + |F x| * ‖leftTransIsom μ z v₀ - v₀‖ * ‖g‖ := by
  unfold smoothApply
  have hsplit : F (x * z) * ⟪g, leftTransIsom μ (x * z) v₀⟫ - F x * ⟪g, leftTransIsom μ x v₀⟫ =
      (F (x * z) - F x) * ⟪g, leftTransIsom μ (x * z) v₀⟫ +
      F x * ⟪g, leftTransIsom μ (x * z) v₀ - leftTransIsom μ x v₀⟫ := by
    rw [inner_sub_right]; ring
  rw [hsplit]
  have h1 : |(F (x * z) - F x) * ⟪g, leftTransIsom μ (x * z) v₀⟫| ≤
      |F (x * z) - F x| * ‖v₀‖ * ‖g‖ := by
    rw [abs_mul]
    have hcs : |⟪g, leftTransIsom μ (x * z) v₀⟫| ≤ ‖g‖ * ‖v₀‖ := by
      calc |⟪g, leftTransIsom μ (x * z) v₀⟫| ≤ ‖g‖ * ‖leftTransIsom μ (x * z) v₀‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖g‖ * ‖v₀‖ := by rw [(leftTransIsom μ (x * z)).norm_map]
    calc |F (x * z) - F x| * |⟪g, leftTransIsom μ (x * z) v₀⟫|
        ≤ |F (x * z) - F x| * (‖g‖ * ‖v₀‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = |F (x * z) - F x| * ‖v₀‖ * ‖g‖ := by ring
  have hnorm_diff : ‖leftTransIsom μ (x * z) v₀ - leftTransIsom μ x v₀‖ =
      ‖leftTransIsom μ z v₀ - v₀‖ := by
    have hmul : leftTransIsom μ (x * z) v₀ = leftTransIsom μ x (leftTransIsom μ z v₀) := by
      rw [map_mul]; rfl
    rw [hmul, ← map_sub, (leftTransIsom μ x).norm_map]
  have h2 : |F x * ⟪g, leftTransIsom μ (x * z) v₀ - leftTransIsom μ x v₀⟫| ≤
      |F x| * ‖leftTransIsom μ z v₀ - v₀‖ * ‖g‖ := by
    rw [abs_mul]
    have hcs : |⟪g, leftTransIsom μ (x * z) v₀ - leftTransIsom μ x v₀⟫| ≤
        ‖g‖ * ‖leftTransIsom μ z v₀ - v₀‖ := by
      rw [← hnorm_diff]; exact abs_real_inner_le_norm _ _
    calc |F x| * |⟪g, leftTransIsom μ (x * z) v₀ - leftTransIsom μ x v₀⟫|
        ≤ |F x| * (‖g‖ * ‖leftTransIsom μ z v₀ - v₀‖) :=
          mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = |F x| * ‖leftTransIsom μ z v₀ - v₀‖ * ‖g‖ := by ring
  exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

/-- `smoothApply μ F v₀ g` lies in `MemLp _ 2 μ` whenever `F` is continuous with compact support. -/
theorem memLp_smoothApply [LocallyCompactSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    {F : G → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F) (v₀ g : Lp ℝ 2 μ) :
    MemLp (smoothApply μ F v₀ g) 2 μ :=
  (continuous_smoothApply μ hFc v₀ g).memLp_of_hasCompactSupport hFs.mul_right

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- A continuous compactly supported function is uniformly bounded. -/
theorem exists_bound_of_hasCompactSupport {F : G → ℝ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : G, |F x| ≤ M := by
  by_cases hne : (tsupport F).Nonempty
  · obtain ⟨x₀, -, hx₀⟩ := hFs.exists_isMaxOn hne hFc.abs.continuousOn
    refine ⟨|F x₀|, abs_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport F
    · exact hx₀ hx
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact abs_nonneg _
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ tsupport F := fun h ↦ hne ⟨x, h⟩
    rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]

omit [MeasurableSpace G] [BorelSpace G] in
/-- Left translation preserves `HasCompactSupport`. -/
theorem hasCompactSupport_left_translate {F : G → ℝ} (hFs : HasCompactSupport F) (h : G) :
    HasCompactSupport (fun x ↦ F (h⁻¹ * x)) :=
  hFs.comp_homeomorph (Homeomorph.mulLeft h⁻¹)

variable [LocallyCompactSpace G] [T2Space G]

/-- Compact smoothing operator `B(F, v₀) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` sending `g` to the `L²` class
of `x ↦ F x * ⟪g, leftTransIsom μ x v₀⟫`. -/
noncomputable def smoothOp (μ : Measure G) [Measure.IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    (F : G → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) (v₀ : Lp ℝ 2 μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  let M : ℝ := Classical.choose (exists_bound_of_hasCompactSupport hFc hFs)
  have hM : 0 ≤ M ∧ ∀ x : G, |F x| ≤ M :=
    Classical.choose_spec (exists_bound_of_hasCompactSupport hFc hFs)
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_smoothApply μ hFc hFs v₀ g).toLp (smoothApply μ F v₀ g)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_smoothApply μ hFc hFs v₀ (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_smoothApply μ hFc hFs v₀ g₁).toLp _)
            ((memLp_smoothApply μ hFc hFs v₀ g₂).toLp _),
          (memLp_smoothApply μ hFc hFs v₀ g₁).coeFn_toLp,
          (memLp_smoothApply μ hFc hFs v₀ g₂).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp [smoothApply, inner_add_left, mul_add]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_smoothApply μ hFc hFs v₀ (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_smoothApply μ hFc hFs v₀ g).toLp _),
          (memLp_smoothApply μ hFc hFs v₀ g).coeFn_toLp] with x h1 h2 h3
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3]
        simp [smoothApply, inner_smul_left, mul_left_comm] }
    (M * ‖v₀‖ * Real.sqrt (μ (tsupport F)).toReal) fun g ↦ by
      have hMnn : 0 ≤ M := hM.1
      change ‖(memLp_smoothApply μ hFc hFs v₀ g).toLp (smoothApply μ F v₀ g)‖ ≤
        M * ‖v₀‖ * Real.sqrt (μ (tsupport F)).toReal * ‖g‖
      have hle := norm_toLp_le_of_vanishing_outside μ hFs (continuous_smoothApply μ hFc v₀ g)
        (fun x hx ↦ smoothApply_eq_zero_of_not_mem μ
          (fun y hy ↦ image_eq_zero_of_notMem_tsupport hy) v₀ g hx)
        (M := M * ‖v₀‖ * ‖g‖) (by positivity)
        (fun x ↦ le_trans (abs_smoothApply_le μ F v₀ g x)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM.2 x) (norm_nonneg _))
            (norm_nonneg _)))
        (memLp_smoothApply μ hFc hFs v₀ g)
      calc ‖(memLp_smoothApply μ hFc hFs v₀ g).toLp (smoothApply μ F v₀ g)‖
          ≤ M * ‖v₀‖ * ‖g‖ * Real.sqrt (μ (tsupport F)).toReal := hle
        _ = M * ‖v₀‖ * Real.sqrt (μ (tsupport F)).toReal * ‖g‖ := by ring

/-- Explicit `toLp` formula for `smoothOp μ F hFc hFs v₀ g`. -/
theorem smoothOp_apply (μ : Measure G) [Measure.IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    (F : G → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) (v₀ g : Lp ℝ 2 μ) :
    smoothOp μ F hFc hFs v₀ g =
      (memLp_smoothApply μ hFc hFs v₀ g).toLp (smoothApply μ F v₀ g) :=
  rfl

/-- Pointwise a.e. evaluation of `smoothOp`. -/
theorem coeFn_smoothOp (μ : Measure G) [Measure.IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    (F : G → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) (v₀ g : Lp ℝ 2 μ) :
    (smoothOp μ F hFc hFs v₀ g : G → ℝ) =ᵐ[μ] smoothApply μ F v₀ g :=
  (memLp_smoothApply μ hFc hFs v₀ g).coeFn_toLp

/-- Operator-norm bound for `smoothOp μ F` when `F` vanishes outside compact `K` and `|F| ≤ M`. -/
theorem norm_smoothOp_le (μ : Measure G) [Measure.IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    {K : Set G} (hK : IsCompact K) {F : G → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F)
    (hF0 : ∀ x, x ∉ K → F x = 0) {M : ℝ} (hM : 0 ≤ M) (hFM : ∀ x, |F x| ≤ M)
    (v₀ : Lp ℝ 2 μ) :
    ‖smoothOp μ F hFc hFs v₀‖ ≤ M * ‖v₀‖ * Real.sqrt (μ K).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  rw [smoothOp_apply]
  have hle := norm_toLp_le_of_vanishing_outside μ hK (continuous_smoothApply μ hFc v₀ g)
    (fun x hx ↦ smoothApply_eq_zero_of_not_mem μ hF0 v₀ g hx) (M := M * ‖v₀‖ * ‖g‖) (by positivity)
    (fun x ↦ le_trans (abs_smoothApply_le μ F v₀ g x)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hFM x) (norm_nonneg _))
        (norm_nonneg _)))
    (memLp_smoothApply μ hFc hFs v₀ g)
  calc ‖(memLp_smoothApply μ hFc hFs v₀ g).toLp (smoothApply μ F v₀ g)‖
      ≤ M * ‖v₀‖ * ‖g‖ * Real.sqrt (μ K).toReal := hle
    _ = M * ‖v₀‖ * Real.sqrt (μ K).toReal * ‖g‖ := by ring

/-- Difference of two `smoothOp`s equals `smoothOp` of the difference. -/
theorem smoothOp_sub (μ : Measure G) [Measure.IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    {F₁ F₂ : G → ℝ} (hF₁c : Continuous F₁) (hF₁s : HasCompactSupport F₁)
    (hF₂c : Continuous F₂) (hF₂s : HasCompactSupport F₂) (v₀ : Lp ℝ 2 μ) :
    smoothOp μ F₁ hF₁c hF₁s v₀ - smoothOp μ F₂ hF₂c hF₂s v₀ =
      smoothOp μ (fun x ↦ F₁ x - F₂ x) (hF₁c.sub hF₂c) (hF₁s.sub hF₂s) v₀ := by
  ext g
  filter_upwards [Lp.coeFn_sub (smoothOp μ F₁ hF₁c hF₁s v₀ g) (smoothOp μ F₂ hF₂c hF₂s v₀ g),
    coeFn_smoothOp μ F₁ hF₁c hF₁s v₀ g, coeFn_smoothOp μ F₂ hF₂c hF₂s v₀ g,
    coeFn_smoothOp μ (fun x ↦ F₁ x - F₂ x) (hF₁c.sub hF₂c) (hF₁s.sub hF₂s) v₀ g]
    with x hsub h1 h2 h3
  change (smoothOp μ F₁ hF₁c hF₁s v₀ g - smoothOp μ F₂ hF₂c hF₂s v₀ g) x = _
  rw [hsub, Pi.sub_apply, h1, h2, h3]
  simp [smoothApply, sub_mul]

/-- Operator-norm Lipschitz bound for `smoothOp` in `F`. -/
theorem norm_smoothOp_sub_le (μ : Measure G) [Measure.IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    {K : Set G} (hK : IsCompact K) {F₁ F₂ : G → ℝ}
    (hF₁c : Continuous F₁) (hF₁s : HasCompactSupport F₁) (hF₁0 : ∀ x, x ∉ K → F₁ x = 0)
    (hF₂c : Continuous F₂) (hF₂s : HasCompactSupport F₂) (hF₂0 : ∀ x, x ∉ K → F₂ x = 0)
    {M : ℝ} (hM : 0 ≤ M) (hdiff : ∀ x, |F₁ x - F₂ x| ≤ M) (v₀ : Lp ℝ 2 μ) :
    ‖smoothOp μ F₁ hF₁c hF₁s v₀ - smoothOp μ F₂ hF₂c hF₂s v₀‖ ≤
      M * ‖v₀‖ * Real.sqrt (μ K).toReal := by
  rw [smoothOp_sub]
  refine norm_smoothOp_le μ hK (hF₁c.sub hF₂c) (hF₁s.sub hF₂s) ?_ hM hdiff v₀
  intro x hx
  simp [hF₁0 x hx, hF₂0 x hx]

/-- Exact intertwining of `smoothOp` under unitary conjugation by `leftTransIsom μ h`. -/
theorem conjByIsom_smoothOp (μ : Measure G) [Measure.IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    (h : G) {F : G → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F)
    (hFc' : Continuous (fun x ↦ F (h⁻¹ * x))) (hFs' : HasCompactSupport (fun x ↦ F (h⁻¹ * x)))
    (v₀ : Lp ℝ 2 μ) :
    SpectralPerturb.conjByIsom (leftTransIsom μ h) (smoothOp μ F hFc hFs v₀) =
      smoothOp μ (fun x ↦ F (h⁻¹ * x)) hFc' hFs' v₀ := by
  ext g
  have h1 := coeFn_leftTransIsom μ h
    (smoothOp μ F hFc hFs v₀ ((leftTransIsom μ h).symm g))
  have h2 := (measurePreserving_mul_left μ h⁻¹).quasiMeasurePreserving.ae_eq_comp
    (coeFn_smoothOp μ F hFc hFs v₀ ((leftTransIsom μ h).symm g))
  have h3 := coeFn_smoothOp μ (fun x ↦ F (h⁻¹ * x)) hFc' hFs' v₀ g
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (leftTransIsom μ h (smoothOp μ F hFc hFs v₀ ((leftTransIsom μ h).symm g))) x = _
  change (smoothOp μ F hFc hFs v₀ ((leftTransIsom μ h).symm g)) (h⁻¹ * x) =
    smoothApply μ F v₀ ((leftTransIsom μ h).symm g) (h⁻¹ * x) at hx2
  rw [hx1, hx2, hx3]
  unfold smoothApply
  congr 1
  have hinner : ⟪(leftTransIsom μ h).symm g, leftTransIsom μ (h⁻¹ * x) v₀⟫ =
      ⟪g, leftTransIsom μ h (leftTransIsom μ (h⁻¹ * x) v₀)⟫ := by
    have := (leftTransIsom μ h).inner_map_map ((leftTransIsom μ h).symm g)
      (leftTransIsom μ (h⁻¹ * x) v₀)
    rw [(leftTransIsom μ h).apply_symm_apply] at this
    exact this.symm
  rw [hinner]
  have hmul : leftTransIsom μ h (leftTransIsom μ (h⁻¹ * x) v₀) = leftTransIsom μ x v₀ := by
    have hcomb := congrArg (fun e : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ ↦ e v₀)
      (map_mul (leftTransIsom μ) h (h⁻¹ * x))
    rw [mul_inv_cancel_left] at hcomb
    exact hcomb.symm
  rw [hmul]

/-- Extracting a convergent subsequence from `Tendsto u Group.ultraFilter (𝓝 L)` in any metric
space. -/
theorem exists_subseq_tendsto_of_tendsto_ultraFilter {X : Type*} [MetricSpace X]
    {u : ℕ → X} {L : X} (hlim : Tendsto u (ultraFilter : Filter ℕ) (𝓝 L)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 L) := by
  have hmem : ∀ k : ℕ, {n : ℕ | dist (u n) L < 1 / ((k + 1 : ℕ) : ℝ)} ∈
      (ultraFilter : Filter ℕ) := fun k ↦
    (Metric.tendsto_nhds.mp hlim) (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
  have hinf : ∀ k N : ℕ, ∃ n : ℕ, N < n ∧ dist (u n) L < 1 / ((k + 1 : ℕ) : ℝ) := fun k N ↦ by
    have hgt : {n : ℕ | N < n} ∈ (ultraFilter : Filter ℕ) := by
      refine Filter.hyperfilter_le_cofinite ?_
      rw [Filter.mem_cofinite]
      exact (Set.finite_le_nat N).subset fun n hn ↦ by simp at hn ⊢; omega
    obtain ⟨n, hn1, hn2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hgt (hmem k))
    exact ⟨n, hn1, hn2⟩
  let next : ℕ → ℕ → ℕ := fun k N ↦ Classical.choose (hinf k N)
  have hnext_gt : ∀ k N, N < next k N := fun k N ↦ (Classical.choose_spec (hinf k N)).1
  have hnext_dist : ∀ k N, dist (u (next k N)) L < 1 / ((k + 1 : ℕ) : ℝ) :=
    fun k N ↦ (Classical.choose_spec (hinf k N)).2
  let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun k prev ↦ next (k + 1) prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (φ k)
  have hφ_dist : ∀ k : ℕ, dist (u (φ k)) L < 1 / ((k + 1 : ℕ) : ℝ) := fun k ↦ by
    cases k with
    | zero => exact hnext_dist 0 0
    | succ k => exact hnext_dist (k + 1) (φ k)
  refine ⟨φ, hφ_mono, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ lt_trans (hφ_dist k) (lt_of_le_of_lt ?_ hK)⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)

/-- Compactness of `smoothOp μ F hFc hFs v₀ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ`. -/
theorem isCompactOperator_smoothOp (μ : Measure G) [Measure.IsHaarMeasure μ]
    [μ.InnerRegularCompactLTTop]
    (F : G → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) (v₀ : Lp ℝ 2 μ) :
    IsCompactOperator (smoothOp μ F hFc hFs v₀) := by
  let B := smoothOp μ F hFc hFs v₀
  change IsCompactOperator B.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall B.toLinearMap zero_lt_one]
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  have happrox : ∀ n : ℕ, ∃ g ∈ Metric.closedBall (0 : Lp ℝ 2 μ) 1,
      dist (B g) (y n) < 1 / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    obtain ⟨z, ⟨g, hg, rfl⟩, hz⟩ :=
      Metric.mem_closure_iff.mp (hy n) (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
    exact ⟨g, hg, by rwa [dist_comm]⟩
  choose g hg_ball hg_dist using happrox
  have hg_norm : ∀ n, ‖g n‖ ≤ 1 := fun n ↦ by simpa [Metric.mem_closedBall] using hg_ball n
  let K : Set G := tsupport F
  have hK : IsCompact K := hFs
  have hF0 : ∀ x, x ∉ K → F x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  obtain ⟨M, hMnn, hFM⟩ := exists_bound_of_hasCompactSupport hFc hFs
  let hseq : ℕ → G → ℝ := fun n ↦ smoothApply μ F v₀ (g n)
  have hh_bdd : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, |hseq n x| ≤ M * ‖v₀‖ :=
    Filter.Eventually.of_forall fun n x ↦ by
      calc |hseq n x| ≤ |F x| * ‖v₀‖ * ‖g n‖ := abs_smoothApply_le μ F v₀ (g n) x
        _ ≤ M * ‖v₀‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hFM x) (norm_nonneg _))
            (hg_norm n) (norm_nonneg _) (mul_nonneg hMnn (norm_nonneg _))
        _ = M * ‖v₀‖ := mul_one _
  have hh_supp : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, x ∉ K → hseq n x = 0 :=
    Filter.Eventually.of_forall fun n x hx ↦ smoothApply_eq_zero_of_not_mem μ hF0 v₀ (g n) hx
  have hh_equi : ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 (1 : G),
      ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, ∀ z ∈ W, |hseq n (x * z) - hseq n x| ≤ ε :=
    fun ε hε ↦ by
      obtain ⟨W₁, hW₁, hW₁bd⟩ := exists_nhds_one_right_unif_cont hK hFc hF0
        (ε := ε / (2 * (‖v₀‖ + 1))) (by positivity)
      have hcont_v : Continuous (fun z : G ↦ leftTransIsom μ z v₀) :=
        continuous_leftTransIsom_apply μ v₀
      have hW₂_mem : (fun z : G ↦ leftTransIsom μ z v₀) ⁻¹'
          Metric.ball v₀ (ε / (2 * (M + 1))) ∈ 𝓝 (1 : G) := by
        refine hcont_v.continuousAt.preimage_mem_nhds ?_
        have h1 : leftTransIsom μ 1 v₀ = v₀ := by rw [map_one]; rfl
        rw [h1]
        exact Metric.ball_mem_nhds v₀ (by positivity)
      refine ⟨W₁ ∩ ((fun z : G ↦ leftTransIsom μ z v₀) ⁻¹' Metric.ball v₀ (ε / (2 * (M + 1)))),
        Filter.inter_mem hW₁ hW₂_mem, Filter.Eventually.of_forall fun n x z hz ↦ ?_⟩
      have hinc := abs_smoothApply_right_sub_le μ F v₀ (g n) x z
      have ht1 : |F (x * z) - F x| * ‖v₀‖ * ‖g n‖ ≤ ε / 2 := by
        have hlt := hW₁bd x z hz.1
        calc |F (x * z) - F x| * ‖v₀‖ * ‖g n‖
            ≤ (ε / (2 * (‖v₀‖ + 1))) * (‖v₀‖ + 1) * 1 := by
              refine mul_le_mul ?_ (hg_norm n) (norm_nonneg _) (by positivity)
              exact mul_le_mul (le_of_lt hlt) (by linarith) (norm_nonneg _) (by positivity)
          _ = ε / 2 := by field_simp [show ‖v₀‖ + 1 ≠ 0 by positivity]
      have ht2 : |F x| * ‖leftTransIsom μ z v₀ - v₀‖ * ‖g n‖ ≤ ε / 2 := by
        have hlt : ‖leftTransIsom μ z v₀ - v₀‖ < ε / (2 * (M + 1)) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz.2
        calc |F x| * ‖leftTransIsom μ z v₀ - v₀‖ * ‖g n‖
            ≤ (M + 1) * (ε / (2 * (M + 1))) * 1 := by
              refine mul_le_mul ?_ (hg_norm n) (norm_nonneg _) (by positivity)
              exact mul_le_mul (by linarith [hFM x]) (le_of_lt hlt) (norm_nonneg _) (by positivity)
          _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
      linarith
  obtain ⟨h_lim, hlim_cont, -, hlim_supp, hlim_unif⟩ :=
    exists_uniform_ultraFilter_limit_of_right_equicont hK hh_bdd hh_supp hh_equi
  have hlim_memLp : MemLp h_lim 2 μ :=
    hlim_cont.memLp_of_hasCompactSupport (hasCompactSupport_of_vanishing_outside hK hlim_supp)
  let L : Lp ℝ 2 μ := hlim_memLp.toLp h_lim
  have hBg_tendsto : Tendsto (fun n ↦ B (g n)) (ultraFilter : Filter ℕ) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := Real.sqrt (μ K).toReal + 1
    have hCpos : 0 < C := by positivity
    refine (hlim_unif (ε / (2 * C)) (by positivity)).mono fun n hn ↦ ?_
    change dist (B (g n)) L < ε
    rw [dist_eq_norm]
    have hdiff_eq : B (g n) - L =
        ((memLp_smoothApply μ hFc hFs v₀ (g n)).sub hlim_memLp).toLp
          (smoothApply μ F v₀ (g n) - h_lim) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (B (g n)) L, coeFn_smoothOp μ F hFc hFs v₀ (g n),
        hlim_memLp.coeFn_toLp,
        ((memLp_smoothApply μ hFc hFs v₀ (g n)).sub hlim_memLp).coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
      rfl
    rw [hdiff_eq]
    have hbd := norm_toLp_le_of_vanishing_outside μ hK
      ((continuous_smoothApply μ hFc v₀ (g n)).sub hlim_cont)
      (fun x hx ↦ by simp [smoothApply_eq_zero_of_not_mem μ hF0 v₀ (g n) hx, hlim_supp x hx])
      (by positivity : 0 ≤ ε / (2 * C)) hn ((memLp_smoothApply μ hFc hFs v₀ (g n)).sub hlim_memLp)
    have hleC : Real.sqrt (μ K).toReal ≤ C := by dsimp [C]; linarith
    calc _ ≤ (ε / (2 * C)) * Real.sqrt (μ K).toReal := hbd
      _ ≤ (ε / (2 * C)) * C := mul_le_mul_of_nonneg_left hleC (by positivity)
      _ = ε / 2 := by field_simp [ne_of_gt hCpos]
      _ < ε := by linarith
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_of_tendsto_ultraFilter hBg_tendsto
  have hL_cl : L ∈ closure (B '' Metric.closedBall 0 1) :=
    isClosed_closure.mem_of_tendsto hφ_lim
      (Filter.Eventually.of_forall fun k ↦ subset_closure ⟨g (φ k), hg_ball (φ k), rfl⟩)
  refine ⟨L, hL_cl, φ, hφ_mono, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 2) (by linarith)
  obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < ε / 2)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have h1 : dist (B (g (φ k))) L < ε / 2 := hK₁ k (le_of_max_le_left hk)
  have h2 : dist (y (φ k)) (B (g (φ k))) < ε / 2 := by
    rw [dist_comm]
    have hφk_ge : K₂ ≤ φ k := le_trans (le_of_max_le_right hk) (hφ_mono.id_le k)
    refine lt_trans (hg_dist (φ k)) (lt_of_le_of_lt ?_ hK₂)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hφk_ge 1)
  exact lt_of_le_of_lt (dist_triangle (y (φ k)) (B (g (φ k))) L) (by linarith)

/-- Compact symmetric nonnegative Gram operator `B ∘ B†` associated to `smoothOp`. -/
noncomputable def smoothGramOp (μ : Measure G) [Measure.IsHaarMeasure μ]
    [μ.InnerRegularCompactLTTop]
    (F : G → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) (v₀ : Lp ℝ 2 μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (smoothOp μ F hFc hFs v₀).comp (ContinuousLinearMap.adjoint (smoothOp μ F hFc hFs v₀))

/-- `smoothGramOp` is compact, symmetric, and nonnegative. -/
theorem smoothGramOp_properties (μ : Measure G) [Measure.IsHaarMeasure μ]
    [μ.InnerRegularCompactLTTop]
    (F : G → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) (v₀ : Lp ℝ 2 μ) :
    IsCompactOperator (smoothGramOp μ F hFc hFs v₀) ∧
    (smoothGramOp μ F hFc hFs v₀).toLinearMap.IsSymmetric ∧
    (∀ x, 0 ≤ ⟪x, smoothGramOp μ F hFc hFs v₀ x⟫) := by
  let B := smoothOp μ F hFc hFs v₀
  have hBc : IsCompactOperator B := isCompactOperator_smoothOp μ F hFc hFs v₀
  refine ⟨hBc.comp_clm (ContinuousLinearMap.adjoint B), ?_, ?_⟩
  · intro x y
    change ⟪B (ContinuousLinearMap.adjoint B x), y⟫ = ⟪x, B (ContinuousLinearMap.adjoint B y)⟫
    rw [← ContinuousLinearMap.adjoint_inner_right B, ← ContinuousLinearMap.adjoint_inner_left B]
  · intro x
    change 0 ≤ ⟪x, B (ContinuousLinearMap.adjoint B x)⟫
    rw [← ContinuousLinearMap.adjoint_inner_left B, real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- Exact intertwining of `smoothGramOp` under unitary conjugation by `leftTransIsom μ h`. -/
theorem conjByIsom_smoothGramOp (μ : Measure G) [Measure.IsHaarMeasure μ]
    [μ.InnerRegularCompactLTTop]
    (h : G) {F : G → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F)
    (hFc' : Continuous (fun x ↦ F (h⁻¹ * x))) (hFs' : HasCompactSupport (fun x ↦ F (h⁻¹ * x)))
    (v₀ : Lp ℝ 2 μ) :
    SpectralPerturb.conjByIsom (leftTransIsom μ h) (smoothGramOp μ F hFc hFs v₀) =
      smoothGramOp μ (fun x ↦ F (h⁻¹ * x)) hFc' hFs' v₀ := by
  let U := leftTransIsom μ h
  let B := smoothOp μ F hFc hFs v₀
  have hBconj := conjByIsom_smoothOp μ h hFc hFs hFc' hFs' v₀
  have hadj_conj : ContinuousLinearMap.adjoint (SpectralPerturb.conjByIsom U B) =
      SpectralPerturb.conjByIsom U (ContinuousLinearMap.adjoint B) := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, SpectralPerturb.conjByIsom_apply,
      SpectralPerturb.conjByIsom_apply]
    have h1 := U.inner_map_map (B (U.symm y)) (U.symm x)
    rw [U.apply_symm_apply] at h1
    rw [h1, ← ContinuousLinearMap.adjoint_inner_right]
    have h2 := U.inner_map_map (U.symm y) (ContinuousLinearMap.adjoint B (U.symm x))
    rw [U.apply_symm_apply] at h2
    exact h2.symm
  change SpectralPerturb.conjByIsom U (B.comp (ContinuousLinearMap.adjoint B)) = _
  unfold smoothGramOp
  rw [← hBconj, hadj_conj]
  apply ContinuousLinearMap.ext
  intro x
  change U (B (ContinuousLinearMap.adjoint B (U.symm x))) =
    U (B (U.symm (U (ContinuousLinearMap.adjoint B (U.symm x)))))
  rw [U.symm_apply_apply]

/-- Operator-norm difference bound for Gram operators `B₁ ∘ B₁† - B₂ ∘ B₂†`. -/
theorem norm_gram_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B₁ B₂ : E →L[ℝ] E) :
    ‖B₁.comp (ContinuousLinearMap.adjoint B₁) - B₂.comp (ContinuousLinearMap.adjoint B₂)‖ ≤
      (‖B₁‖ + ‖B₂‖) * ‖B₁ - B₂‖ := by
  have hsplit : B₁.comp (ContinuousLinearMap.adjoint B₁) -
      B₂.comp (ContinuousLinearMap.adjoint B₂) =
      (B₁ - B₂).comp (ContinuousLinearMap.adjoint B₁) +
      B₂.comp (ContinuousLinearMap.adjoint (B₁ - B₂)) := by
    ext x
    rw [map_sub ContinuousLinearMap.adjoint]
    change B₁ (ContinuousLinearMap.adjoint B₁ x) - B₂ (ContinuousLinearMap.adjoint B₂ x) =
      (B₁ (ContinuousLinearMap.adjoint B₁ x) - B₂ (ContinuousLinearMap.adjoint B₁ x)) +
      B₂ (ContinuousLinearMap.adjoint B₁ x - ContinuousLinearMap.adjoint B₂ x)
    rw [map_sub]
    abel
  rw [hsplit]
  have h1 : ‖(B₁ - B₂).comp (ContinuousLinearMap.adjoint B₁)‖ ≤ ‖B₁ - B₂‖ * ‖B₁‖ := by
    calc _ ≤ ‖B₁ - B₂‖ * ‖ContinuousLinearMap.adjoint B₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖B₁ - B₂‖ * ‖B₁‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
  have h2 : ‖B₂.comp (ContinuousLinearMap.adjoint (B₁ - B₂))‖ ≤ ‖B₂‖ * ‖B₁ - B₂‖ := by
    calc _ ≤ ‖B₂‖ * ‖ContinuousLinearMap.adjoint (B₁ - B₂)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖B₂‖ * ‖B₁ - B₂‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
  have htri := norm_add_le ((B₁ - B₂).comp (ContinuousLinearMap.adjoint B₁))
    (B₂.comp (ContinuousLinearMap.adjoint (B₁ - B₂)))
  linarith

/-- If an isometry `U : E ≃ₗᵢ[ℝ] E` fixes every eigenvector of `T = B ∘ B†` with strictly positive
eigenvalue `μ > 0`, then `U (B g) = B g` for every `g : E`. -/
theorem fixed_of_fixed_pos_eigenvectors_gram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (B : E →L[ℝ] E) (hBc : IsCompactOperator B)
    (U : E ≃ₗᵢ[ℝ] E)
    (hfix : ∀ μ : ℝ, 0 < μ →
      ∀ v ∈ Module.End.eigenspace (B.comp (ContinuousLinearMap.adjoint B)).toLinearMap μ,
        U v = v) :
    ∀ g : E, U (B g) = B g := by
  let T : E →L[ℝ] E := B.comp (ContinuousLinearMap.adjoint B)
  have hTc : IsCompactOperator T := hBc.comp_clm (ContinuousLinearMap.adjoint B)
  have hTs : T.toLinearMap.IsSymmetric := fun x y ↦ by
    change ⟪B (ContinuousLinearMap.adjoint B x), y⟫ = ⟪x, B (ContinuousLinearMap.adjoint B y)⟫
    rw [← ContinuousLinearMap.adjoint_inner_right B, ← ContinuousLinearMap.adjoint_inner_left B]
  have hTnn : ∀ x, 0 ≤ ⟪x, T x⟫ := fun x ↦ by
    change 0 ≤ ⟪x, B (ContinuousLinearMap.adjoint B x)⟫
    rw [← ContinuousLinearMap.adjoint_inner_left B, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  let Kfix : Submodule ℝ E := LinearMap.ker (SpectralPerturb.isomCLM U - 1).toLinearMap
  have hKfix_closed : IsClosed (Kfix : Set E) :=
    isClosed_singleton.preimage (SpectralPerturb.isomCLM U - 1).continuous
  have hKfix_iff : ∀ x : E, x ∈ Kfix ↔ U x = x := fun x ↦ by
    change U x - x = 0 ↔ U x = x
    exact sub_eq_zero
  have hT_eig_mem : ∀ μ : ℝ, ∀ v ∈ Module.End.eigenspace T.toLinearMap μ, T v ∈ Kfix := by
    intro μ v hv
    have hTv : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv
    by_cases hμ : 0 < μ
    · rw [hTv]
      exact Kfix.smul_mem μ ((hKfix_iff v).mpr (hfix μ hμ v hv))
    · have hμ_nonneg : 0 ≤ μ ∨ v = 0 := by
        by_cases hv0 : v = 0
        · exact Or.inr hv0
        · left
          have hnn := hTnn v
          rw [hTv, inner_smul_right, real_inner_self_eq_norm_sq] at hnn
          have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
          nlinarith
      rcases hμ_nonneg with hnn | rfl
      · have hμ0 : μ = 0 := le_antisymm (not_lt.mp hμ) hnn
        rw [hTv, hμ0, zero_smul]
        exact Kfix.zero_mem
      · rw [map_zero]; exact Kfix.zero_mem
  have hT_all_mem : ∀ x : E, T x ∈ Kfix := by
    have hspan_dense :
        (⨆ μ : ℝ, Module.End.eigenspace T.toLinearMap μ).topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal
            (⨆ μ : ℝ, Module.End.eigenspace T.toLinearMap μ).topologicalClosure,
        Submodule.orthogonal_closure,
        ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hTc hTs,
        Submodule.bot_orthogonal_eq_top]
    have hsub : (⨆ μ : ℝ, Module.End.eigenspace T.toLinearMap μ) ≤
        Kfix.comap T.toLinearMap := by
      refine iSup_le fun μ v hv ↦ hT_eig_mem μ v hv
    have hclosed_pre : IsClosed ((Kfix.comap T.toLinearMap : Submodule ℝ E) : Set E) :=
      hKfix_closed.preimage T.continuous
    have htop : (Kfix.comap T.toLinearMap : Submodule ℝ E) = ⊤ := by
      rw [eq_top_iff, ← hspan_dense]
      exact hclosed_pre.closure_subset_iff.mpr hsub
    intro x
    have hx : x ∈ Kfix.comap T.toLinearMap := by rw [htop]; trivial
    exact hx
  have hB_orth : ∀ y ∈ Kfixᗮ, ContinuousLinearMap.adjoint B y = 0 := fun y hy ↦ by
    have hinner : ⟪y, T y⟫ = 0 := by
      rw [real_inner_comm]
      exact hy (T y) (hT_all_mem y)
    have hnorm_sq : ‖ContinuousLinearMap.adjoint B y‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left B]
      exact hinner
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  intro g
  have hBg_mem : B g ∈ Kfixᗮᗮ := fun y hy ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left B, hB_orth y hy, inner_zero_left]
  have _ : CompleteSpace Kfix := hKfix_closed.completeSpace_coe
  have hcl_eq : Kfixᗮᗮ = Kfix := Submodule.orthogonal_orthogonal Kfix
  rw [hcl_eq] at hBg_mem
  exact (hKfix_iff (B g)).mp hBg_mem

end SmoothOperator

end SmoothOp
end Group

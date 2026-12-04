module

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Inner Extended Distance, Lipschitz Normal Embedding, and Arc Tangency Orders

In the Lipschitz geometry of singularities, an embedded subset `X` of a real normed space (or,
more generally, an extended pseudometric space) carries two natural distances: the ambient
(outer) extended distance `edist`, and the inner extended distance `innerEDistOn X` obtained as
the infimum of lengths of continuous paths staying inside `X` (defined directly via
`TauCeti.intrinsicEDist` on the subtype `X`). A subset `X` is *Lipschitz normally embedded* (LNE)
if `innerEDistOn X` is bounded above by a constant multiple of `edist` on `X`.

To measure the contact order of pairs of arcs and subgerms at the origin, this module develops:
- the asymptotic vanishing order `orderAtZero` of an `ℝ≥0∞`-valued function along `𝓝[>] (0 : ℝ)`,
  taking values in `EReal` and obeying the ultrametric sum inequality;
- norm-parametrized arcs `IsNormArcIn`, outer and inner tangency orders `outerTord` and
  `innerTord`, the arc diameter `arcDiam`, the arc-to-set tangency order `arcSetTord`, and the
  Hausdorff arc-distance `hausdorffArcDist`;
- the ultrametric triangle inequality and isosceles equality principle for `hausdorffArcDist`,
  together with tangent-direction and leading-coordinate uniqueness under strict tangency-order
  bounds;
- concrete nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` separating LNE
  from non-LNE subsets and exhibiting exact tangency orders `1` and `2`.

## Main declarations

- `LipschitzSingularity.innerEDistOn`: inner extended distance on a subset `X` via
  `TauCeti.intrinsicEDist`, returning `⊤` outside `X × X`.
- `LipschitzSingularity.IsLipschitzNormallyEmbedded`: Lipschitz normal embedding predicate
  comparing `innerEDistOn X` against `edist` on `X`, together with
  `LipschitzSingularity.isLipschitzNormallyEmbedded_iff_two_sided`,
  `LipschitzSingularity.isLipschitzNormallyEmbedded_iff_biLipschitzWith_id`,
  `Convex.innerEDistOn_eq_edist`, and `Convex.isLipschitzNormallyEmbedded`.
- `LipschitzSingularity.orderAtZero`: asymptotic vanishing order in `EReal` along `𝓝[>] (0 : ℝ)`,
  with `LipschitzSingularity.coe_le_orderAtZero_of_eventually_le`,
  `LipschitzSingularity.orderAtZero_le_coe_of_eventually_ge`,
  `LipschitzSingularity.orderAtZero_anti`, `LipschitzSingularity.orderAtZero_const_mul`,
  `LipschitzSingularity.orderAtZero_eq_of_biLipschitz_eventually`,
  `LipschitzSingularity.min_le_orderAtZero_add`, and `LipschitzSingularity.orderAtZero_ofReal_rpow`.
- `LipschitzSingularity.IsNormArcIn`, `LipschitzSingularity.outerTord`,
  `LipschitzSingularity.innerTord`, `LipschitzSingularity.arcDiam`,
  `LipschitzSingularity.arcSetTord`, and `LipschitzSingularity.hausdorffArcDist`.
- `LipschitzSingularity.innerTord_eq_outerTord_of_isLNE`,
  `LipschitzSingularity.outerTord_comp_of_biLipschitzOnWith`,
  `LipschitzSingularity.hausdorffArcDist_triangle`,
  `LipschitzSingularity.hausdorffArcDist_eq_of_le`,
  `LipschitzSingularity.tendsto_unit_eq_of_one_lt_outerTord`, and
  `LipschitzSingularity.leading_coord_eq_of_lt_outerTord`.
- `LipschitzSingularity.isLipschitzNormallyEmbedded_univ_euclideanTwo`,
  `LipschitzSingularity.not_isLipschitzNormallyEmbedded_pair_euclideanTwo`,
  `LipschitzSingularity.outerTord_orthogonal_rays_euclideanTwo`, and
  `LipschitzSingularity.outerTord_ray_parabolicNormArc_euclideanTwo`.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology unitInterval

namespace LipschitzSingularity

/-! ### Inner Extended Distance and Lipschitz Normal Embedding -/

section InnerEDist

variable {E : Type*} [PseudoEMetricSpace E]

/-- The inner extended distance on a subset `X` of an extended pseudometric space, defined as
`TauCeti.intrinsicEDist` on the subtype `X` for points in `X`, and `⊤` whenever either point lies
outside `X`. -/
noncomputable def innerEDistOn (X : Set E) (x y : E) : ℝ≥0∞ := by
  classical
  exact if h : x ∈ X ∧ y ∈ X then TauCeti.intrinsicEDist (⟨x, h.1⟩ : X) ⟨y, h.2⟩ else ⊤

/-- Definitional unfolding of `innerEDistOn`. -/
theorem innerEDistOn_def (X : Set E) (x y : E) :
    innerEDistOn X x y =
      (by
        classical
        exact if h : x ∈ X ∧ y ∈ X then
          TauCeti.intrinsicEDist (⟨x, h.1⟩ : X) ⟨y, h.2⟩
        else ⊤) :=
  rfl

/-- On points `x, y ∈ X`, `innerEDistOn X x y` coincides with `TauCeti.intrinsicEDist` on `X`. -/
@[simp, grind =]
theorem innerEDistOn_of_mem {X : Set E} {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    innerEDistOn X x y = TauCeti.intrinsicEDist (⟨x, hx⟩ : X) ⟨y, hy⟩ := by
  classical
  exact dite_eq_left ⟨hx, hy⟩

/-- If `x ∉ X`, then `innerEDistOn X x y = ⊤`. -/
@[simp, grind =]
theorem innerEDistOn_of_not_mem_left {X : Set E} {x y : E} (hx : x ∉ X) :
    innerEDistOn X x y = ⊤ := by
  classical
  exact dite_eq_right fun h ↦ hx h.1

/-- If `y ∉ X`, then `innerEDistOn X x y = ⊤`. -/
@[simp, grind =]
theorem innerEDistOn_of_not_mem_right {X : Set E} {x y : E} (hy : y ∉ X) :
    innerEDistOn X x y = ⊤ := by
  classical
  exact dite_eq_right fun h ↦ hy h.2

/-- The ambient extended distance is bounded above by the inner extended distance on any subset. -/
theorem edist_le_innerEDistOn (X : Set E) (x y : E) : edist x y ≤ innerEDistOn X x y := by
  by_cases hx : x ∈ X
  · by_cases hy : y ∈ X
    · rw [innerEDistOn_of_mem hx hy]
      exact TauCeti.edist_le_intrinsicEDist (⟨x, hx⟩ : X) ⟨y, hy⟩
    · simp [hy]
  · simp [hx]

/-- The inner extended distance from a point of `X` to itself is `0`. -/
@[grind =]
theorem innerEDistOn_self_of_mem {X : Set E} {x : E} (hx : x ∈ X) :
    innerEDistOn X x x = 0 := by
  rw [innerEDistOn_of_mem hx hx, TauCeti.intrinsicEDist_self]

/-- Symmetry of the inner extended distance on a subset. -/
theorem innerEDistOn_comm (X : Set E) (x y : E) : innerEDistOn X x y = innerEDistOn X y x := by
  by_cases hx : x ∈ X
  · by_cases hy : y ∈ X
    · rw [innerEDistOn_of_mem hx hy, innerEDistOn_of_mem hy hx, TauCeti.intrinsicEDist_comm]
    · simp [hy]
  · simp [hx]

/-- Triangle inequality for the inner extended distance on any subset `X`. -/
theorem innerEDistOn_triangle (X : Set E) (x y z : E) :
    innerEDistOn X x z ≤ innerEDistOn X x y + innerEDistOn X y z := by
  by_cases hx : x ∈ X
  · by_cases hy : y ∈ X
    · by_cases hz : z ∈ X
      · rw [innerEDistOn_of_mem hx hz, innerEDistOn_of_mem hx hy, innerEDistOn_of_mem hy hz]
        exact TauCeti.intrinsicEDist_triangle (⟨x, hx⟩ : X) ⟨y, hy⟩ ⟨z, hz⟩
      · simp [hz]
    · simp [hy]
  · simp [hx]

/-- Enlarging the subset decreases (or preserves) the inner extended distance. -/
theorem innerEDistOn_mono {X Y : Set E} (hXY : X ⊆ Y) (x y : E) :
    innerEDistOn Y x y ≤ innerEDistOn X x y := by
  by_cases hx : x ∈ X
  · by_cases hy : y ∈ X
    · rw [innerEDistOn_of_mem (hXY hx) (hXY hy), innerEDistOn_of_mem hx hy,
        TauCeti.le_intrinsicEDist_iff]
      intro γ
      let γ' : Path (⟨x, hXY hx⟩ : Y) ⟨y, hXY hy⟩ := γ.map (continuous_inclusion hXY)
      have hlip : LipschitzWith 1 (Set.inclusion hXY) :=
        LipschitzWith.of_edist_le fun _ _ ↦ le_rfl
      have hcoe : ⇑γ' = Set.inclusion hXY ∘ γ := rfl
      have hvar : eVariationOn γ' univ ≤ eVariationOn γ univ := by
        simpa only [hcoe, ENNReal.coe_one, one_mul] using
          hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ γ univ)
      exact γ'.intrinsicEDist_le_eVariationOn.trans hvar
    · simp [hy]
  · simp [hx]

/-- A subset `X` of an extended pseudometric space is *Lipschitz normally embedded* (LNE) if its
inner extended distance is bounded above by a constant multiple of the ambient extended distance
on `X`. -/
def IsLipschitzNormallyEmbedded (X : Set E) : Prop :=
  ∃ C : ℝ≥0, ∀ x ∈ X, ∀ y ∈ X, innerEDistOn X x y ≤ C * edist x y

/-- Definitional unfolding of `IsLipschitzNormallyEmbedded`. -/
theorem isLipschitzNormallyEmbedded_def (X : Set E) :
    IsLipschitzNormallyEmbedded X =
      (∃ C : ℝ≥0, ∀ x ∈ X, ∀ y ∈ X, innerEDistOn X x y ≤ C * edist x y) :=
  rfl

/-- Characterization of `IsLipschitzNormallyEmbedded`. -/
@[grind =]
theorem isLipschitzNormallyEmbedded_iff {X : Set E} :
    IsLipschitzNormallyEmbedded X ↔
      ∃ C : ℝ≥0, ∀ x ∈ X, ∀ y ∈ X, innerEDistOn X x y ≤ C * edist x y :=
  Iff.rfl

/-- Two-sided metric equivalence characterization of `IsLipschitzNormallyEmbedded`: `X` is LNE if
and only if there exists `C : ℝ≥0` such that `edist x y ≤ innerEDistOn X x y ≤ C * edist x y` for
all `x, y ∈ X`. -/
theorem isLipschitzNormallyEmbedded_iff_two_sided {X : Set E} :
    IsLipschitzNormallyEmbedded X ↔
      ∃ C : ℝ≥0, ∀ x ∈ X, ∀ y ∈ X,
        edist x y ≤ innerEDistOn X x y ∧ innerEDistOn X x y ≤ C * edist x y := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x hx y hy ↦ ⟨edist_le_innerEDistOn X x y, hC x hx y hy⟩⟩, ?_⟩
  exact fun ⟨C, hC⟩ ↦ ⟨C, fun x hx y hy ↦ (hC x hx y hy).2⟩

end InnerEDist

section InnerEDistEMetric

/-- On an extended metric space, a subset `X` is Lipschitz normally embedded if and only if the
identity map from `X` (with the ambient extended metric) to `X` (with
`TauCeti.intrinsicEMetricSpace`) is `(1, C)`-bi-Lipschitz for some `C : ℝ≥0`. -/
theorem isLipschitzNormallyEmbedded_iff_biLipschitzWith_id {E : Type*} [EMetricSpace E]
    {X : Set E} :
    IsLipschitzNormallyEmbedded X ↔
      ∃ C : ℝ≥0,
        @BiLipschitzWith X X _ TauCeti.intrinsicEMetricSpace.toPseudoEMetricSpace 1 C id := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_, ?_⟩
    · intro x y
      simpa only [ENNReal.coe_one, one_mul, id_eq, TauCeti.intrinsicEMetricSpace_edist] using
        TauCeti.edist_le_intrinsicEDist x y
    · intro x y
      simpa only [id_eq, TauCeti.intrinsicEMetricSpace_edist,
        ← innerEDistOn_of_mem x.2 y.2, Subtype.edist_eq] using hC x.1 x.2 y.1 y.2
  · rintro ⟨C, hC⟩
    refine ⟨C, fun x hx y hy ↦ ?_⟩
    have hlip := hC.2 ⟨x, hx⟩ ⟨y, hy⟩
    simpa only [id_eq, TauCeti.intrinsicEMetricSpace_edist,
      ← innerEDistOn_of_mem hx hy, Subtype.edist_eq] using hlip

/-- Any two-point subset `{x, y}` with `x ≠ y` in a metric space is not Lipschitz normally embedded,
since no continuous path in `{x, y}` joins `x` to `y`. -/
theorem not_isLipschitzNormallyEmbedded_pair {E : Type*} [MetricSpace E] {x y : E} (hxy : x ≠ y) :
    ¬ IsLipschitzNormallyEmbedded ({x, y} : Set E) := by
  rintro ⟨C, hC⟩
  have hmemx : x ∈ ({x, y} : Set E) := mem_insert x {y}
  have hmemy : y ∈ ({x, y} : Set E) := mem_insert_of_mem x (mem_singleton y)
  have hlt : innerEDistOn ({x, y} : Set E) x y < ⊤ :=
    (hC x hmemx y hmemy).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (edist_lt_top x y))
  rw [innerEDistOn_of_mem hmemx hmemy, TauCeti.intrinsicEDist_lt_iff] at hlt
  obtain ⟨γ, -⟩ := hlt
  let f : I → E := fun t ↦ (γ t).1
  have hf : Continuous f := continuous_subtype_val.comp γ.continuous
  have hclosed_x : IsClosed (f ⁻¹' {x}) := isClosed_singleton.preimage hf
  have hclosed_y : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage hf
  have hcompl : (f ⁻¹' {x})ᶜ = f ⁻¹' {y} := by
    ext t
    simp only [mem_compl_iff, mem_preimage, mem_singleton_iff]
    rcases mem_insert_iff.mp (γ t).2 with htx | hty
    · simp only [f, htx, not_true_eq_false, false_iff]
      exact hxy
    · rw [mem_singleton_iff] at hty
      simp only [f, hty, iff_true]
      exact hxy.symm
  have hclopen : IsClopen (f ⁻¹' {x}) := ⟨hclosed_x, isClosed_compl_iff.mp (hcompl ▸ hclosed_y)⟩
  have hne : (f ⁻¹' {x}).Nonempty := ⟨0, by simp [f]⟩
  have huniv : f ⁻¹' {x} = univ := hclopen.eq_univ hne
  have h1 : (1 : I) ∈ f ⁻¹' {x} := huniv ▸ mem_univ (1 : I)
  simp only [mem_preimage, mem_singleton_iff, f, Path.target] at h1
  exact hxy h1.symm

end InnerEDistEMetric

section ConvexLNE

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a convex subset `X` of a real seminormed space, the inner extended distance between points of
`X` agrees with the ambient extended distance. -/
theorem _root_.Convex.innerEDistOn_eq_edist {X : Set E} (hX : Convex ℝ X) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) : innerEDistOn X x y = edist x y := by
  refine le_antisymm ?_ (edist_le_innerEDistOn X x y)
  rw [innerEDistOn_of_mem hx hy, TauCeti.intrinsicEDist_eq_iInf_isCurveJoining]
  let p : ℝ → ℝ := fun t ↦ (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hmem : ∀ t : ℝ, AffineMap.lineMap x y (p t) ∈ X := fun t ↦ by
    have ht : p t ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
    rw [AffineMap.lineMap_apply_module]
    exact hX hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 _)
  let γ : ℝ → X := fun t ↦ ⟨AffineMap.lineMap x y (p t), hmem t⟩
  have hgeo : TauCeti.IsGeodesicSegment γ ⟨x, hx⟩ ⟨y, hy⟩ := by
    refine ⟨?_, ?_, fun s hs t ht ↦ ?_⟩
    · apply Subtype.ext
      have hp0 : p 0 = 0 := by simp [p, projIcc_left]
      simp [γ, hp0]
    · apply Subtype.ext
      have hp1 : p 1 = 1 := by simp [p, projIcc_right]
      simp [γ, hp1]
    · have hps : p s = s := congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
      have hpt : p t = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
      change dist (AffineMap.lineMap x y (p s)) (AffineMap.lineMap x y (p t)) = |s - t| * dist x y
      rw [hps, hpt]
      exact (TauCeti.isGeodesicSegment_lineMap x y).dist_eq s hs t ht
  exact (iInf₂_le γ hgeo.isCurveJoining).trans_eq hgeo.eVariationOn_eq

/-- Every convex subset of a real seminormed space is Lipschitz normally embedded (with constant
`1`). -/
theorem _root_.Convex.isLipschitzNormallyEmbedded {X : Set E} (hX : Convex ℝ X) :
    IsLipschitzNormallyEmbedded X :=
  ⟨1, fun _ hx _ hy ↦ by simp [hX.innerEDistOn_eq_edist hx hy]⟩

/-- On the whole space `Set.univ`, the inner extended distance equals the ambient extended
distance. -/
@[simp high, grind =]
theorem innerEDistOn_univ (x y : E) : innerEDistOn (univ : Set E) x y = edist x y :=
  convex_univ.innerEDistOn_eq_edist (mem_univ x) (mem_univ y)

end ConvexLNE

/-! ### Asymptotic Vanishing Order at Zero -/

section OrderAtZero

/-- The asymptotic vanishing order at `0⁺` of a function `f : ℝ → ℝ≥0∞`, defined in `EReal` as the
supremum of real exponents `α` for which `f t ≤ C * t ^ α` holds eventually along `𝓝[>] (0 : ℝ)`
for some `C : ℝ≥0`. -/
noncomputable def orderAtZero (f : ℝ → ℝ≥0∞) : EReal :=
  sSup {a : EReal | ∃ α : ℝ, a = (α : EReal) ∧
    ∃ C : ℝ≥0, ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ C * ENNReal.ofReal (t ^ α)}

/-- Definitional unfolding of `orderAtZero`. -/
theorem orderAtZero_def (f : ℝ → ℝ≥0∞) :
    orderAtZero f =
      sSup {a : EReal | ∃ α : ℝ, a = (α : EReal) ∧
        ∃ C : ℝ≥0, ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ C * ENNReal.ofReal (t ^ α)} :=
  rfl

private theorem tendsto_rpow_pos_nhdsGT_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ t ^ δ) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ δ) 0 :=
    Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)
  have hzero : (0 : ℝ) ^ δ = 0 := Real.zero_rpow hδ.ne'
  simpa only [hzero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private theorem ereal_le_of_forall_coe_lt {x y : EReal}
    (h : ∀ α : ℝ, (α : EReal) < x → (α : EReal) ≤ y) : x ≤ y := by
  by_contra hxy
  obtain ⟨α, h1, h2⟩ := EReal.exists_between_coe_real (lt_of_not_ge hxy)
  exact not_le_of_gt h1 (h α h2)

/-- If `f t ≤ C * t ^ α` eventually along `𝓝[>] (0 : ℝ)`, then `α ≤ orderAtZero f`. -/
theorem coe_le_orderAtZero_of_eventually_le {f : ℝ → ℝ≥0∞} {α : ℝ} {C : ℝ≥0}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ C * ENNReal.ofReal (t ^ α)) : (α : EReal) ≤ orderAtZero f :=
  le_sSup ⟨α, rfl, C, h⟩

/-- If `α < orderAtZero f`, then there exist `β > α` and `C : ℝ≥0` such that `f t ≤ C * t ^ β`
eventually along `𝓝[>] (0 : ℝ)`. -/
theorem exists_gt_eventually_le_of_coe_lt_orderAtZero {f : ℝ → ℝ≥0∞} {α : ℝ}
    (h : (α : EReal) < orderAtZero f) :
    ∃ β : ℝ, α < β ∧ ∃ C : ℝ≥0, ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ C * ENNReal.ofReal (t ^ β) := by
  obtain ⟨_, ⟨β, rfl, C, hC⟩, hlt⟩ := lt_sSup_iff.mp h
  exact ⟨β, EReal.coe_lt_coe_iff.mp hlt, C, hC⟩

/-- If `c * t ^ α ≤ f t` eventually along `𝓝[>] (0 : ℝ)` for some `c > 0`, then
`orderAtZero f ≤ α`. -/
theorem orderAtZero_le_coe_of_eventually_ge {f : ℝ → ℝ≥0∞} {α : ℝ} {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), (c : ℝ≥0∞) * ENNReal.ofReal (t ^ α) ≤ f t) :
    orderAtZero f ≤ (α : EReal) := by
  refine sSup_le ?_
  rintro _ ⟨β, rfl, C, hC⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hlt
  have htend : Tendsto (fun t : ℝ ↦ (C : ℝ) * t ^ (β - α)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_pos_nhdsGT_zero (sub_pos.mpr (lt_of_not_ge hlt))).const_mul (C : ℝ)
  have hsmall := htend.eventually (Iio_mem_nhds (NNReal.coe_pos.mpr hc))
  obtain ⟨t, ht, hle, hsm⟩ :=
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < t ∧ (c : ℝ≥0∞) * ENNReal.ofReal (t ^ α) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (t ^ β) ∧
          (C : ℝ) * t ^ (β - α) < (c : ℝ) by
      filter_upwards [self_mem_nhdsWithin, h, hC, hsmall] with t ht hlo hhi hsm
      exact ⟨ht, hlo.trans hhi, hsm⟩).exists
  have hle' : ENNReal.ofReal ((c : ℝ) * t ^ α) ≤ ENNReal.ofReal ((C : ℝ) * t ^ β) := by
    rwa [ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
  have hreal : (c : ℝ) * t ^ α ≤ (C : ℝ) * t ^ β :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg C) (Real.rpow_nonneg ht.le β))).mp
      hle'
  have hpow : t ^ β = t ^ (β - α) * t ^ α := by rw [← Real.rpow_add ht, sub_add_cancel]
  rw [hpow, ← mul_assoc] at hreal
  linarith [le_of_mul_le_mul_right hreal (Real.rpow_pos_of_pos ht α)]

/-- Eventual multiplicative comparison reverses `orderAtZero`: if `f t ≤ C * g t` eventually along
`𝓝[>] (0 : ℝ)`, then `orderAtZero g ≤ orderAtZero f`. -/
theorem orderAtZero_le_of_eventually_le_mul {f g : ℝ → ℝ≥0∞} {C : ℝ≥0}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ C * g t) : orderAtZero g ≤ orderAtZero f := by
  refine sSup_le ?_
  rintro _ ⟨α, rfl, D, hD⟩
  refine coe_le_orderAtZero_of_eventually_le (C := C * D) ?_
  filter_upwards [h, hD] with t hfg hg
  calc f t ≤ C * g t := hfg
    _ ≤ C * (D * ENNReal.ofReal (t ^ α)) := mul_right_mono hg
    _ = ↑(C * D) * ENNReal.ofReal (t ^ α) := by rw [ENNReal.coe_mul, mul_assoc]

/-- Eventual monotonicity (antitonicity) of `orderAtZero`. -/
theorem orderAtZero_anti_of_eventually_le {f g : ℝ → ℝ≥0∞}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t) : orderAtZero g ≤ orderAtZero f :=
  orderAtZero_le_of_eventually_le_mul (C := 1) (by simpa only [ENNReal.coe_one, one_mul] using h)

/-- `orderAtZero` is antitone with respect to the pointwise order on `ℝ → ℝ≥0∞`. -/
theorem orderAtZero_anti : Antitone orderAtZero :=
  fun _ _ h ↦ orderAtZero_anti_of_eventually_le (Eventually.of_forall h)

/-- Two eventually-equal functions near `0⁺` have the same `orderAtZero`. -/
theorem orderAtZero_congr_eventually {f g : ℝ → ℝ≥0∞} (h : f =ᶠ[𝓝[>] (0 : ℝ)] g) :
    orderAtZero f = orderAtZero g :=
  le_antisymm (orderAtZero_anti_of_eventually_le (h.mono fun _ ht ↦ ht.ge))
    (orderAtZero_anti_of_eventually_le (h.mono fun _ ht ↦ ht.le))

/-- The identically zero function has infinite vanishing order at `0⁺`. -/
@[simp, grind =]
theorem orderAtZero_zero : orderAtZero (fun _ ↦ (0 : ℝ≥0∞)) = ⊤ :=
  eq_top_iff.mpr <| ereal_le_of_forall_coe_lt fun _ _ ↦
    coe_le_orderAtZero_of_eventually_le (C := 0) (Eventually.of_forall fun _ ↦ by simp)

/-- The identically infinite function has vanishing order `⊥` at `0⁺`. -/
@[simp, grind =]
theorem orderAtZero_top : orderAtZero (fun _ ↦ (⊤ : ℝ≥0∞)) = ⊥ := by
  refine eq_bot_iff.mpr (sSup_le ?_)
  rintro _ ⟨α, rfl, C, hC⟩
  obtain ⟨_, ht⟩ := hC.exists
  exact absurd (top_le_iff.mp ht) (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)

/-- Eventual two-sided multiplicative equivalence preserves `orderAtZero`. -/
theorem orderAtZero_eq_of_biLipschitz_eventually {f g : ℝ → ℝ≥0∞} {C₁ C₂ : ℝ≥0}
    (h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ C₁ * g t)
    (h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ C₂ * f t) : orderAtZero f = orderAtZero g :=
  le_antisymm (orderAtZero_le_of_eventually_le_mul h₂) (orderAtZero_le_of_eventually_le_mul h₁)

/-- Scaling by a nonzero nonnegative constant preserves `orderAtZero`. -/
@[simp]
theorem orderAtZero_const_mul {c : ℝ≥0} (hc : c ≠ 0) (f : ℝ → ℝ≥0∞) :
    orderAtZero (fun t ↦ (c : ℝ≥0∞) * f t) = orderAtZero f := by
  refine orderAtZero_eq_of_biLipschitz_eventually (C₁ := c) (C₂ := c⁻¹)
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun t ↦ ?_)
  rw [ENNReal.coe_inv hc, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top, one_mul]

/-- Ultrametric sum inequality for `orderAtZero`: the vanishing order of `f + g` is at least the
minimum of the vanishing orders of `f` and `g`. -/
theorem min_le_orderAtZero_add (f g : ℝ → ℝ≥0∞) :
    min (orderAtZero f) (orderAtZero g) ≤ orderAtZero (fun t ↦ f t + g t) := by
  refine ereal_le_of_forall_coe_lt fun α hα ↦ ?_
  obtain ⟨β₁, hαβ₁, C₁, hC₁⟩ :=
    exists_gt_eventually_le_of_coe_lt_orderAtZero (lt_of_lt_of_le hα (min_le_left _ _))
  obtain ⟨β₂, hαβ₂, C₂, hC₂⟩ :=
    exists_gt_eventually_le_of_coe_lt_orderAtZero (lt_of_lt_of_le hα (min_le_right _ _))
  refine coe_le_orderAtZero_of_eventually_le (C := C₁ + C₂) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos, hC₁, hC₂] with t ht hf₁ hg₂
  have h1' := hf₁.trans (mul_right_mono
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hαβ₁.le)))
  have h2' := hg₂.trans (mul_right_mono
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hαβ₂.le)))
  rw [ENNReal.coe_add, add_mul]
  exact add_le_add h1' h2'

/-- The vanishing order at `0⁺` of `t ↦ ENNReal.ofReal (t ^ α)` is `α`. -/
@[simp]
theorem orderAtZero_ofReal_rpow (α : ℝ) :
    orderAtZero (fun t ↦ ENNReal.ofReal (t ^ α)) = (α : EReal) :=
  le_antisymm
    (orderAtZero_le_coe_of_eventually_ge (c := 1) one_pos (Eventually.of_forall fun _ ↦ by simp))
    (coe_le_orderAtZero_of_eventually_le (C := 1) (Eventually.of_forall fun _ ↦ by simp))

end OrderAtZero

/-! ### Norm-Parametrized Arcs, Tangency Orders, and Hausdorff Arc-Distance -/

section NormArcs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A curve `γ : ℝ → E` is a *norm-parametrized arc* in a subset `X` if `γ 0 = 0` and there exists
`ε > 0` such that `γ` is continuous on `[0, ε]` with `γ t ∈ X` and `‖γ t‖ = t` for all
`t ∈ [0, ε]`. -/
def IsNormArcIn (X : Set E) (γ : ℝ → E) : Prop :=
  γ 0 = 0 ∧ ∃ ε > 0, ContinuousOn γ (Icc 0 ε) ∧ ∀ t ∈ Icc 0 ε, γ t ∈ X ∧ ‖γ t‖ = t

/-- Definitional unfolding of `IsNormArcIn`. -/
theorem isNormArcIn_def (X : Set E) (γ : ℝ → E) :
    IsNormArcIn X γ =
      (γ 0 = 0 ∧ ∃ ε > 0, ContinuousOn γ (Icc 0 ε) ∧ ∀ t ∈ Icc 0 ε, γ t ∈ X ∧ ‖γ t‖ = t) := rfl

/-- Characterization of `IsNormArcIn`. -/
@[grind =]
theorem isNormArcIn_iff {X : Set E} {γ : ℝ → E} :
    IsNormArcIn X γ ↔
      γ 0 = 0 ∧ ∃ ε > 0, ContinuousOn γ (Icc 0 ε) ∧ ∀ t ∈ Icc 0 ε, γ t ∈ X ∧ ‖γ t‖ = t := Iff.rfl

/-- A norm-parametrized arc in `X` is also a norm-parametrized arc in any superset `Y ⊇ X`. -/
theorem IsNormArcIn.mono {X Y : Set E} {γ : ℝ → E} (h : IsNormArcIn X γ) (hXY : X ⊆ Y) :
    IsNormArcIn Y γ := by
  obtain ⟨h0, ε, hε, hcont, hmem⟩ := h
  exact ⟨h0, ε, hε, hcont, fun t ht ↦ ⟨hXY (hmem t ht).1, (hmem t ht).2⟩⟩

/-- A norm-parametrized arc in `X` eventually lies in `X` along `𝓝[>] (0 : ℝ)`. -/
theorem IsNormArcIn.eventually_mem {X : Set E} {γ : ℝ → E} (h : IsNormArcIn X γ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ X := by
  obtain ⟨_, ε, hε, _, hmem⟩ := h
  exact eventually_of_mem (Ioo_mem_nhdsGT hε) fun t ht ↦ (hmem t ⟨ht.1.le, ht.2.le⟩).1

/-- Along a norm-parametrized arc `γ`, `‖γ t‖ = t` holds eventually along `𝓝[>] (0 : ℝ)`. -/
theorem IsNormArcIn.eventually_norm {X : Set E} {γ : ℝ → E} (h : IsNormArcIn X γ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖γ t‖ = t := by
  obtain ⟨_, ε, hε, _, hmem⟩ := h
  exact eventually_of_mem (Ioo_mem_nhdsGT hε) fun t ht ↦ (hmem t ⟨ht.1.le, ht.2.le⟩).2

/-- A unit-speed ray `t ↦ t • u` (`‖u‖ = 1`) that stays in `X` on `[0, ε]` (`ε > 0`) is a
norm-parametrized arc in `X`. -/
theorem isNormArcIn_smul_unit [NormedSpace ℝ E] {X : Set E} {u : E} (hu : ‖u‖ = 1) {ε : ℝ}
    (hε : 0 < ε) (hX : ∀ t ∈ Icc (0 : ℝ) ε, t • u ∈ X) : IsNormArcIn X (fun t : ℝ ↦ t • u) :=
  ⟨zero_smul ℝ u, ε, hε, by fun_prop,
    fun t ht ↦ ⟨hX t ht, by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1]⟩⟩

end NormArcs

section TangencyOrders

variable {E : Type*} [PseudoEMetricSpace E]

/-- The outer tangency order of two curves `γ₁, γ₂ : ℝ → E` at `0⁺`: the vanishing order of their
ambient extended distance `t ↦ edist (γ₁ t) (γ₂ t)`. -/
noncomputable def outerTord (γ₁ γ₂ : ℝ → E) : EReal :=
  orderAtZero (fun t ↦ edist (γ₁ t) (γ₂ t))

/-- The inner tangency order of two curves `γ₁, γ₂ : ℝ → E` inside `X` at `0⁺`: the vanishing order
of their inner extended distance `t ↦ innerEDistOn X (γ₁ t) (γ₂ t)`. -/
noncomputable def innerTord (X : Set E) (γ₁ γ₂ : ℝ → E) : EReal :=
  orderAtZero (fun t ↦ innerEDistOn X (γ₁ t) (γ₂ t))

/-- Definitional unfolding of `outerTord`. -/
theorem outerTord_def (γ₁ γ₂ : ℝ → E) :
    outerTord γ₁ γ₂ = orderAtZero (fun t ↦ edist (γ₁ t) (γ₂ t)) := rfl

/-- Definitional unfolding of `innerTord`. -/
theorem innerTord_def (X : Set E) (γ₁ γ₂ : ℝ → E) :
    innerTord X γ₁ γ₂ = orderAtZero (fun t ↦ innerEDistOn X (γ₁ t) (γ₂ t)) := rfl

/-- Every curve has infinite outer tangency order with itself. -/
@[simp, grind =]
theorem outerTord_self (γ : ℝ → E) : outerTord γ γ = ⊤ := by
  simp only [outerTord, edist_self, orderAtZero_zero]

/-- Symmetry of the outer tangency order. -/
theorem outerTord_comm (γ₁ γ₂ : ℝ → E) : outerTord γ₁ γ₂ = outerTord γ₂ γ₁ := by
  simp only [outerTord, edist_comm]

/-- Ultrametric triangle inequality for `outerTord`. -/
theorem outerTord_triangle (γ₁ γ₂ γ₃ : ℝ → E) :
    min (outerTord γ₁ γ₂) (outerTord γ₂ γ₃) ≤ outerTord γ₁ γ₃ :=
  (min_le_orderAtZero_add _ _).trans
    (orderAtZero_anti fun t ↦ edist_triangle (γ₁ t) (γ₂ t) (γ₃ t))

/-- Any curve eventually lying in `X` along `𝓝[>] (0 : ℝ)` has infinite inner tangency order in `X`
with itself. -/
theorem innerTord_self {X : Set E} {γ : ℝ → E} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ X) :
    innerTord X γ γ = ⊤ := by
  rw [innerTord, orderAtZero_congr_eventually (h.mono fun _ ht ↦ innerEDistOn_self_of_mem ht),
    orderAtZero_zero]

/-- Symmetry of the inner tangency order. -/
theorem innerTord_comm (X : Set E) (γ₁ γ₂ : ℝ → E) : innerTord X γ₁ γ₂ = innerTord X γ₂ γ₁ := by
  simp only [innerTord, innerEDistOn_comm]

/-- Ultrametric triangle inequality for `innerTord`. -/
theorem innerTord_triangle (X : Set E) (γ₁ γ₂ γ₃ : ℝ → E) :
    min (innerTord X γ₁ γ₂) (innerTord X γ₂ γ₃) ≤ innerTord X γ₁ γ₃ :=
  (min_le_orderAtZero_add _ _).trans
    (orderAtZero_anti fun t ↦ innerEDistOn_triangle X (γ₁ t) (γ₂ t) (γ₃ t))

/-- The inner tangency order in `X` is bounded above by the outer tangency order. -/
theorem innerTord_le_outerTord (X : Set E) (γ₁ γ₂ : ℝ → E) :
    innerTord X γ₁ γ₂ ≤ outerTord γ₁ γ₂ :=
  orderAtZero_anti fun t ↦ edist_le_innerEDistOn X (γ₁ t) (γ₂ t)

/-- Monotonicity of `innerTord` with respect to the ambient subset `X`. -/
theorem innerTord_mono {X Y : Set E} (hXY : X ⊆ Y) (γ₁ γ₂ : ℝ → E) :
    innerTord X γ₁ γ₂ ≤ innerTord Y γ₁ γ₂ :=
  orderAtZero_anti fun t ↦ innerEDistOn_mono hXY (γ₁ t) (γ₂ t)

/-- On a Lipschitz normally embedded subset `X`, the inner and outer tangency orders coincide for
any two curves eventually staying in `X`. -/
theorem innerTord_eq_outerTord_of_isLNE {X : Set E} (hLNE : IsLipschitzNormallyEmbedded X)
    {γ₁ γ₂ : ℝ → E} (h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ₁ t ∈ X)
    (h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ₂ t ∈ X) : innerTord X γ₁ γ₂ = outerTord γ₁ γ₂ := by
  obtain ⟨C, hC⟩ := hLNE
  refine orderAtZero_eq_of_biLipschitz_eventually (C₁ := C) (C₂ := 1) ?_
    (Eventually.of_forall fun t ↦ by
      simpa only [ENNReal.coe_one, one_mul] using edist_le_innerEDistOn X (γ₁ t) (γ₂ t))
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  exact hC (γ₁ t) ht₁ (γ₂ t) ht₂

/-- Subset bi-Lipschitz invariance of `outerTord`: composing two curves that eventually remain in
`U` with a map `Φ` that is `(K₁, K₂)`-bi-Lipschitz on `U` preserves their outer tangency order. -/
theorem outerTord_comp_of_biLipschitzOnWith {F : Type*} [PseudoEMetricSpace F]
    {K₁ K₂ : ℝ≥0} {Φ : E → F} {U : Set E} (hΦ : BiLipschitzOnWith K₁ K₂ Φ U)
    {γ₁ γ₂ : ℝ → E} (h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ₁ t ∈ U)
    (h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ₂ t ∈ U) : outerTord (Φ ∘ γ₁) (Φ ∘ γ₂) = outerTord γ₁ γ₂ := by
  refine orderAtZero_eq_of_biLipschitz_eventually (C₁ := K₂) (C₂ := K₁) ?_ ?_
  · filter_upwards [h₁, h₂] with t ht₁ ht₂; exact hΦ.lipschitzOnWith ht₁ ht₂
  · filter_upwards [h₁, h₂] with t ht₁ ht₂; exact hΦ.antilipschitzOnWith ht₁ ht₂

/-- Global bi-Lipschitz invariance of `outerTord`. -/
theorem outerTord_comp_of_biLipschitzWith {F : Type*} [PseudoEMetricSpace F]
    {K₁ K₂ : ℝ≥0} {Φ : E → F} (hΦ : BiLipschitzWith K₁ K₂ Φ) (γ₁ γ₂ : ℝ → E) :
    outerTord (Φ ∘ γ₁) (Φ ∘ γ₂) = outerTord γ₁ γ₂ :=
  outerTord_comp_of_biLipschitzOnWith (U := univ) hΦ.biLipschitzOnWith
    (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ mem_univ _)

end TangencyOrders

section HausdorffArcDist

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The inner arc diameter of `Y` relative to `X`: the infimum of `innerTord X γ₁ γ₂` over all
pairs of norm-parametrized arcs `γ₁, γ₂` in `Y`. -/
noncomputable def arcDiam (X Y : Set E) : EReal :=
  ⨅ (γ₁ : ℝ → E) (_ : IsNormArcIn Y γ₁) (γ₂ : ℝ → E) (_ : IsNormArcIn Y γ₂),
    innerTord X γ₁ γ₂

/-- The inner tangency order between a curve `γ` and a subset `Y` relative to `X`: the supremum of
`innerTord X γ γ'` over all norm-parametrized arcs `γ'` in `Y`. -/
noncomputable def arcSetTord (X : Set E) (γ : ℝ → E) (Y : Set E) : EReal :=
  ⨆ (γ' : ℝ → E) (_ : IsNormArcIn Y γ'), innerTord X γ γ'

/-- The Hausdorff arc-distance between two subsets `Y₁, Y₂` relative to `X`: the minimum of the
two directed infima `⨅ γ₁ ∈ Y₁, arcSetTord X γ₁ Y₂` and `⨅ γ₂ ∈ Y₂, arcSetTord X γ₂ Y₁`. -/
noncomputable def hausdorffArcDist (X Y₁ Y₂ : Set E) : EReal :=
  min (⨅ (γ₁ : ℝ → E) (_ : IsNormArcIn Y₁ γ₁), arcSetTord X γ₁ Y₂)
    (⨅ (γ₂ : ℝ → E) (_ : IsNormArcIn Y₂ γ₂), arcSetTord X γ₂ Y₁)

/-- Definitional unfolding of `arcDiam`. -/
theorem arcDiam_def (X Y : Set E) :
    arcDiam X Y =
      ⨅ (γ₁ : ℝ → E) (_ : IsNormArcIn Y γ₁) (γ₂ : ℝ → E) (_ : IsNormArcIn Y γ₂),
        innerTord X γ₁ γ₂ := rfl

/-- Definitional unfolding of `arcSetTord`. -/
theorem arcSetTord_def (X : Set E) (γ : ℝ → E) (Y : Set E) :
    arcSetTord X γ Y = ⨆ (γ' : ℝ → E) (_ : IsNormArcIn Y γ'), innerTord X γ γ' := rfl

/-- Definitional unfolding of `hausdorffArcDist`. -/
theorem hausdorffArcDist_def (X Y₁ Y₂ : Set E) :
    hausdorffArcDist X Y₁ Y₂ =
      min (⨅ (γ₁ : ℝ → E) (_ : IsNormArcIn Y₁ γ₁), arcSetTord X γ₁ Y₂)
        (⨅ (γ₂ : ℝ → E) (_ : IsNormArcIn Y₂ γ₂), arcSetTord X γ₂ Y₁) := rfl

/-- Any norm-parametrized arc in `Y` that eventually lies in `X` has infinite tangency order with
`Y` relative to `X`. -/
theorem arcSetTord_self {X Y : Set E} {γ : ℝ → E} (hγY : IsNormArcIn Y γ)
    (hγX : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ X) : arcSetTord X γ Y = ⊤ :=
  eq_top_iff.mpr <| (innerTord_self hγX).ge.trans (le_iSup₂_of_le γ hγY le_rfl)

/-- Enlarging `Y` increases (or preserves) `arcSetTord X γ Y`. -/
theorem arcSetTord_mono_right {X Y₁ Y₂ : Set E} (hY : Y₁ ⊆ Y₂) (γ : ℝ → E) :
    arcSetTord X γ Y₁ ≤ arcSetTord X γ Y₂ :=
  iSup₂_le fun γ' hγ' ↦ le_iSup₂_of_le γ' (hγ'.mono hY) le_rfl

/-- For any subset `Y ⊆ X`, the Hausdorff arc-distance from `Y` to itself relative to `X` is `⊤`. -/
theorem hausdorffArcDist_self {X Y : Set E} (hYX : Y ⊆ X) : hausdorffArcDist X Y Y = ⊤ := by
  have hdir : (⨅ (γ : ℝ → E) (_ : IsNormArcIn Y γ), arcSetTord X γ Y) = ⊤ :=
    eq_top_iff.mpr <| le_iInf₂ fun γ hγ ↦ (arcSetTord_self hγ (hγ.mono hYX).eventually_mem).ge
  simp only [hausdorffArcDist, hdir, min_self]

/-- Symmetry of the Hausdorff arc-distance. -/
theorem hausdorffArcDist_comm (X Y₁ Y₂ : Set E) :
    hausdorffArcDist X Y₁ Y₂ = hausdorffArcDist X Y₂ Y₁ :=
  min_comm _ _

private theorem hausdorffArcDist_le_directed (X Y₁ Z Y₂ : Set E) :
    min (hausdorffArcDist X Y₁ Z) (hausdorffArcDist X Z Y₂) ≤
      ⨅ (γ₁ : ℝ → E) (_ : IsNormArcIn Y₁ γ₁), arcSetTord X γ₁ Y₂ := by
  refine le_iInf₂ fun γ₁ h₁ ↦ ereal_le_of_forall_coe_lt fun α hα ↦ ?_
  have hα₁ : (α : EReal) < arcSetTord X γ₁ Z :=
    lt_of_lt_of_le hα ((min_le_left _ _).trans ((min_le_left _ _).trans (iInf₂_le γ₁ h₁)))
  obtain ⟨γ, hγ⟩ := lt_iSup_iff.mp hα₁
  obtain ⟨hZ, hαγ⟩ := lt_iSup_iff.mp hγ
  have hα₂ : (α : EReal) < arcSetTord X γ Y₂ :=
    lt_of_lt_of_le hα ((min_le_right _ _).trans ((min_le_left _ _).trans (iInf₂_le γ hZ)))
  obtain ⟨γ₂, hγ₂⟩ := lt_iSup_iff.mp hα₂
  obtain ⟨h₂, hαγ₂⟩ := lt_iSup_iff.mp hγ₂
  exact (le_min hαγ.le hαγ₂.le).trans
    ((innerTord_triangle X γ₁ γ γ₂).trans (le_iSup₂_of_le γ₂ h₂ le_rfl))

/-- Ultrametric triangle inequality for the Hausdorff arc-distance:
`min (hausdorffArcDist X Y₁ Z) (hausdorffArcDist X Z Y₂) ≤ hausdorffArcDist X Y₁ Y₂`. -/
theorem hausdorffArcDist_triangle (X Y₁ Z Y₂ : Set E) :
    min (hausdorffArcDist X Y₁ Z) (hausdorffArcDist X Z Y₂) ≤ hausdorffArcDist X Y₁ Y₂ := by
  refine le_min (hausdorffArcDist_le_directed X Y₁ Z Y₂) ?_
  have hsym := hausdorffArcDist_le_directed X Y₂ Z Y₁
  rwa [hausdorffArcDist_comm X Y₂ Z, hausdorffArcDist_comm X Z Y₁, min_comm] at hsym

/-- Ultrametric equality principle for `hausdorffArcDist`: if `Z` has Hausdorff arc-distance at
most `hausdorffArcDist X Y₁ Y₂` to both `Y₁` and `Y₂`, then `Z` is equidistant from `Y₁` and
`Y₂`. -/
theorem hausdorffArcDist_eq_of_le {X Y₁ Y₂ Z : Set E}
    (h₁ : hausdorffArcDist X Y₁ Z ≤ hausdorffArcDist X Y₁ Y₂)
    (h₂ : hausdorffArcDist X Y₂ Z ≤ hausdorffArcDist X Y₁ Y₂) :
    hausdorffArcDist X Y₁ Z = hausdorffArcDist X Y₂ Z := by
  refine le_antisymm ?_ ?_
  · have htri := hausdorffArcDist_triangle X Y₂ Y₁ Z
    rwa [hausdorffArcDist_comm X Y₂ Y₁, min_eq_right h₁] at htri
  · have htri := hausdorffArcDist_triangle X Y₁ Y₂ Z
    rwa [min_eq_right h₂] at htri

/-- Strict ultrametric isosceles principle for `hausdorffArcDist`: if
`hausdorffArcDist X Y₁ Z < hausdorffArcDist X Y₁ Y₂`, then
`hausdorffArcDist X Y₂ Z = hausdorffArcDist X Y₁ Z`. -/
theorem hausdorffArcDist_eq_of_lt {X Y₁ Y₂ Z : Set E}
    (h : hausdorffArcDist X Y₁ Z < hausdorffArcDist X Y₁ Y₂) :
    hausdorffArcDist X Y₂ Z = hausdorffArcDist X Y₁ Z := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    exact not_lt_of_ge (hausdorffArcDist_triangle X Y₁ Y₂ Z) (lt_min h (lt_of_not_ge hlt))
  · have htri := hausdorffArcDist_triangle X Y₂ Y₁ Z
    rwa [hausdorffArcDist_comm X Y₂ Y₁, min_eq_right h.le] at htri

end HausdorffArcDist

/-! ### Tangent-Direction and Leading-Coordinate Uniqueness -/

section LeadingTerms

/-- If `(α : EReal) < outerTord γ₁ γ₂` in a real normed space and `t ^ (-α) • γ₁ t` and
`t ^ (-α) • γ₂ t` both converge along `𝓝[>] (0 : ℝ)`, then they have the same limit. -/
theorem tendsto_rpow_smul_eq_of_lt_outerTord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ₁ γ₂ : ℝ → E} {α : ℝ} {s₁ s₂ : E}
    (hord : (α : EReal) < outerTord γ₁ γ₂)
    (h₁ : Tendsto (fun t : ℝ ↦ t ^ (-α) • γ₁ t) (𝓝[>] 0) (𝓝 s₁))
    (h₂ : Tendsto (fun t : ℝ ↦ t ^ (-α) • γ₂ t) (𝓝[>] 0) (𝓝 s₂)) :
    s₁ = s₂ := by
  obtain ⟨β, hαβ, C, hC⟩ := exists_gt_eventually_le_of_coe_lt_orderAtZero hord
  have hdiff_norm : Tendsto (fun t : ℝ ↦ ‖t ^ (-α) • γ₁ t - t ^ (-α) • γ₂ t‖) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (g := fun t : ℝ ↦ (C : ℝ) * t ^ (β - α))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hC] with t ht hCt
      have hdist : ‖γ₁ t - γ₂ t‖ ≤ (C : ℝ) * t ^ β := by
        rw [edist_dist, dist_eq_norm] at hCt
        have hCt' : ENNReal.ofReal ‖γ₁ t - γ₂ t‖ ≤ ENNReal.ofReal ((C : ℝ) * t ^ β) := by
          rwa [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (NNReal.coe_nonneg C) (Real.rpow_nonneg ht.le β))).mp hCt'
      have ht_neg_nonneg : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le (-α)
      calc
        ‖t ^ (-α) • γ₁ t - t ^ (-α) • γ₂ t‖ = ‖t ^ (-α) • (γ₁ t - γ₂ t)‖ := by rw [← smul_sub]
        _ = t ^ (-α) * ‖γ₁ t - γ₂ t‖ := by rw [norm_smul, Real.norm_of_nonneg ht_neg_nonneg]
        _ ≤ t ^ (-α) * ((C : ℝ) * t ^ β) := mul_le_mul_of_nonneg_left hdist ht_neg_nonneg
        _ = (C : ℝ) * (t ^ (-α) * t ^ β) := by ring
        _ = (C : ℝ) * t ^ (β - α) := by rw [← Real.rpow_add ht, neg_add_eq_sub]
    · simpa only [mul_zero] using
        (tendsto_rpow_pos_nhdsGT_zero (sub_pos.mpr hαβ)).const_mul (C : ℝ)
  have hdiff_zero : Tendsto (fun t : ℝ ↦ t ^ (-α) • γ₁ t - t ^ (-α) • γ₂ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_norm
  exact sub_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂) hdiff_zero)

/-- If `(1 : EReal) < outerTord γ₁ γ₂` and both curves admit unit tangent directions
`lim_{t → 0⁺} t⁻¹ • γᵢ(t) = sᵢ`, then `s₁ = s₂`. -/
theorem tendsto_unit_eq_of_one_lt_outerTord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ₁ γ₂ : ℝ → E} {s₁ s₂ : E}
    (hord : (1 : EReal) < outerTord γ₁ γ₂)
    (h₁ : Tendsto (fun t : ℝ ↦ t⁻¹ • γ₁ t) (𝓝[>] 0) (𝓝 s₁))
    (h₂ : Tendsto (fun t : ℝ ↦ t⁻¹ • γ₂ t) (𝓝[>] 0) (𝓝 s₂)) :
    s₁ = s₂ := by
  have heq₁ : (fun t : ℝ ↦ t⁻¹ • γ₁ t) =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (-(1 : ℝ)) • γ₁ t :=
    Eventually.of_forall fun t ↦ by dsimp only; rw [Real.rpow_neg_one]
  have heq₂ : (fun t : ℝ ↦ t⁻¹ • γ₂ t) =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (-(1 : ℝ)) • γ₂ t :=
    Eventually.of_forall fun t ↦ by dsimp only; rw [Real.rpow_neg_one]
  exact tendsto_rpow_smul_eq_of_lt_outerTord (α := 1) hord (h₁.congr' heq₁) (h₂.congr' heq₂)

/-- Coordinatewise leading-term uniqueness over `[RCLike 𝕜]`: if `(α : EReal) < outerTord γ₁ γ₂`
for curves in `EuclideanSpace 𝕜 (Fin N)` and their `j`-th coordinates normalized by `t ^ (-α)`
converge to `s₁` and `s₂` along `𝓝[>] (0 : ℝ)`, then `s₁ = s₂`. -/
theorem leading_coord_eq_of_lt_outerTord {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {γ₁ γ₂ : ℝ → EuclideanSpace 𝕜 (Fin N)} (j : Fin N) {α : ℝ} {s₁ s₂ : 𝕜}
    (hord : (α : EReal) < outerTord γ₁ γ₂)
    (h₁ : Tendsto (fun t : ℝ ↦ (t ^ (-α) : ℝ) • γ₁ t j) (𝓝[>] 0) (𝓝 s₁))
    (h₂ : Tendsto (fun t : ℝ ↦ (t ^ (-α) : ℝ) • γ₂ t j) (𝓝[>] 0) (𝓝 s₂)) :
    s₁ = s₂ := by
  have hcoord : outerTord γ₁ γ₂ ≤ outerTord (fun t ↦ γ₁ t j) (fun t ↦ γ₂ t j) := by
    refine orderAtZero_anti fun t ↦ ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (γ₁ t - γ₂ t) j)
  exact tendsto_rpow_smul_eq_of_lt_outerTord (hord.trans_le hcoord) h₁ h₂

end LeadingTerms

/-! ### Concrete Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- The norm-parametrized parabolic arc `t ↦ (√(t^2 - t^4), t^2)` in `EuclideanSpace ℝ (Fin 2)`,
tangent to the first coordinate axis to order `2` at the origin. -/
noncomputable def parabolicNormArc (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt (t ^ 2 - t ^ 4), t ^ 2]

/-- Definitional unfolding of `parabolicNormArc`. -/
theorem parabolicNormArc_def (t : ℝ) :
    parabolicNormArc t = WithLp.toLp 2 ![Real.sqrt (t ^ 2 - t ^ 4), t ^ 2] :=
  rfl

/-- First coordinate of `parabolicNormArc`. -/
@[simp, grind =]
theorem parabolicNormArc_apply_zero (t : ℝ) :
    parabolicNormArc t 0 = Real.sqrt (t ^ 2 - t ^ 4) :=
  rfl

/-- Second coordinate of `parabolicNormArc`. -/
@[simp, grind =]
theorem parabolicNormArc_apply_one (t : ℝ) :
    parabolicNormArc t 1 = t ^ 2 :=
  rfl

/-- Positive LNE witness on `EuclideanSpace ℝ (Fin 2)`: the full space `Set.univ` is Lipschitz
normally embedded. -/
theorem isLipschitzNormallyEmbedded_univ_euclideanTwo :
    IsLipschitzNormallyEmbedded (univ : Set (EuclideanSpace ℝ (Fin 2))) :=
  convex_univ.isLipschitzNormallyEmbedded

/-- Negative LNE witness on `EuclideanSpace ℝ (Fin 2)`: the two-point set `{0, e₀}` is not
Lipschitz normally embedded. -/
theorem not_isLipschitzNormallyEmbedded_pair_euclideanTwo :
    ¬ IsLipschitzNormallyEmbedded
      ({(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  refine not_isLipschitzNormallyEmbedded_pair ?_
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp at h0

/-- Negative norm-arc witness on `EuclideanSpace ℝ (Fin 2)`: the constant zero curve is not a
norm-parametrized arc. -/
theorem not_isNormArcIn_zero_euclideanTwo :
    ¬ IsNormArcIn (univ : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ 0) := by
  rintro ⟨_, ε, hε, _, hmem⟩
  have hε' := (hmem ε ⟨hε.le, le_rfl⟩).2
  rw [norm_zero] at hε'
  linarith

/-- Positive norm-arc witness: `parabolicNormArc` is a norm-parametrized arc in `Set.univ`. -/
theorem isNormArcIn_parabolicNormArc :
    IsNormArcIn (univ : Set (EuclideanSpace ℝ (Fin 2))) parabolicNormArc := by
  refine ⟨?_, 1, one_pos, ?_, fun t ht ↦ ⟨mem_univ _, ?_⟩⟩
  · ext i
    fin_cases i <;> simp [parabolicNormArc]
  · have hcont : Continuous parabolicNormArc := by
      rw [continuous_iff_continuousAt]
      intro x
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop).continuousAt
    exact hcont.continuousOn
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hsub : 0 ≤ t ^ 2 - t ^ 4 := by nlinarith [sq_nonneg t]
    have hsq : ‖parabolicNormArc t‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, parabolicNormArc_apply_zero, parabolicNormArc_apply_one,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsub]
      ring
    nlinarith [norm_nonneg (parabolicNormArc t), ht.1]

/-- Exact tangency order `1`: two orthogonal unit rays in `EuclideanSpace ℝ (Fin 2)` have outer
tangency order `1`. -/
theorem outerTord_orthogonal_rays_euclideanTwo :
    outerTord
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (fun t : ℝ ↦ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = (1 : EReal) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hne : e₀ - e₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀, e₁] at h0
  have hnorm_pos : 0 < ‖e₀ - e₁‖ := norm_pos_iff.mpr hne
  let c : ℝ≥0 := ⟨‖e₀ - e₁‖, norm_nonneg _⟩
  have hc : c ≠ 0 := NNReal.coe_ne_zero.mp hnorm_pos.ne'
  have heq : (fun t : ℝ ↦ edist (t • e₀) (t • e₁)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ (c : ℝ≥0∞) * ENNReal.ofReal (t ^ (1 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [edist_dist, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le,
      Real.rpow_one, mul_comm, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_eq_coe_nnreal]
    rfl
  rw [outerTord, orderAtZero_congr_eventually heq, orderAtZero_const_mul hc,
    orderAtZero_ofReal_rpow]
  norm_cast

/-- Exact tangency order `2`: the unit ray along the first axis and `parabolicNormArc` in
`EuclideanSpace ℝ (Fin 2)` have outer tangency order `2`. -/
theorem outerTord_ray_parabolicNormArc_euclideanTwo :
    outerTord
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      parabolicNormArc = (2 : EReal) := by
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have htwo : ((2 : ℝ) : EReal) = (2 : EReal) := rfl
  rw [← htwo]
  refine le_antisymm ?_ ?_
  · refine orderAtZero_le_coe_of_eventually_ge (α := (2 : ℝ)) (c := 1) one_pos ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm, Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcoord : ‖(γ₀ t - parabolicNormArc t) 1‖ ≤ ‖γ₀ t - parabolicNormArc t‖ :=
      PiLp.norm_apply_le (γ₀ t - parabolicNormArc t) 1
    have hval : ‖(γ₀ t - parabolicNormArc t) 1‖ = t ^ 2 := by
      simp [γ₀, parabolicNormArc_apply_one]
    rwa [hval] at hcoord
  · refine coe_le_orderAtZero_of_eventually_le (α := (2 : ℝ)) (C := 2) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [edist_dist, dist_eq_norm, Real.rpow_two]
    have hbound : ‖γ₀ t - parabolicNormArc t‖ ≤ 2 * t ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hsq_le : (t - t ^ 3) ^ 2 ≤ t ^ 2 - t ^ 4 := by
        have h1 : t ^ 6 ≤ t ^ 4 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
        nlinarith
      have hlo : t - t ^ 3 ≤ Real.sqrt (t ^ 2 - t ^ 4) := Real.le_sqrt_of_sq_le hsq_le
      have hhi : Real.sqrt (t ^ 2 - t ^ 4) ≤ t := by
        calc
          Real.sqrt (t ^ 2 - t ^ 4) ≤ Real.sqrt (t ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (t ^ 2)])
          _ = t := Real.sqrt_sq ht.1.le
      have hd_nonneg : 0 ≤ t - Real.sqrt (t ^ 2 - t ^ 4) := sub_nonneg.mpr hhi
      have hd_le : t - Real.sqrt (t ^ 2 - t ^ 4) ≤ t ^ 2 := by
        have h3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t, ht.1, ht.2]
        linarith
      have hnorm_sq : ‖γ₀ t - parabolicNormArc t‖ ^ 2 ≤ (2 * t ^ 2) ^ 2 := by
        have h0 : (γ₀ t - parabolicNormArc t) 0 = t - Real.sqrt (t ^ 2 - t ^ 4) := by
          simp [γ₀, parabolicNormArc_apply_zero]
        have h1 : (γ₀ t - parabolicNormArc t) 1 = -(t ^ 2) := by
          simp [γ₀, parabolicNormArc_apply_one]
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, h0, h1, Real.norm_eq_abs, sq_abs, neg_sq]
        nlinarith [sq_nonneg (t ^ 2 - (t - Real.sqrt (t ^ 2 - t ^ 4)))]
      nlinarith [norm_nonneg (γ₀ t - parabolicNormArc t), sq_nonneg t]
    calc
      ENNReal.ofReal ‖γ₀ t - parabolicNormArc t‖ ≤ ENNReal.ofReal (2 * t ^ 2) :=
        ENNReal.ofReal_le_ofReal hbound
      _ = (2 : ℝ≥0) * ENNReal.ofReal (t ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num

end Witnesses

end LipschitzSingularity

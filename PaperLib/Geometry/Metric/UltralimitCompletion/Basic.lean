module

public import PaperLib.Geometry.Metric.Alexandrov.Basic
public import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit

/-!
# Metric Ultrapower Embeddings and Lower Curvature Inheritance of Metric Ultralimits

This module builds on `PaperLib.Geometry.Metric.EquivariantGH.Ultralimit` and
`PaperLib.Geometry.Metric.Alexandrov.Basic` to establish diagonal metric ultrapower embeddings,
isometric pullback of Alexandrov lower curvature bounds (`Metric.IsCBB`), full ultralimit
permanence of `Metric.IsCBB k` across all $k \in \mathbb{R}$, and general open-interval,
principal-ultrafilter, and discrete separation results on `Metric.MetricUltralimit`:

- Geodesic structure, incompleteness (`PaperLib.Metric.not_completeSpace_Ioo`), and sharp
  `Metric.IsCBB k` characterization (`PaperLib.Metric.isCBB_Ioo_iff`) on open real intervals
  $(a, b) \subseteq \mathbb{R}$.
- Canonical diagonal isometric embedding of a pointed pseudometric space `(X, p₀)` into its pointed
  metric ultrapower `Metric.MetricUltralimit (fun _ ↦ X) (fun _ ↦ p₀) ω` over an arbitrary index
  type `ι` and ultrafilter `ω : Ultrafilter ι` (`PaperLib.Metric.metricUltrapowerMap`,
  `PaperLib.Metric.isometry_metricUltrapowerMap`), together with the canonical surjective isometric
  equivalence for principal ultrafilters `pure i₀` (`PaperLib.Metric.metricUltrapowerEquivPure`)
  and preservation of incompleteness (`PaperLib.Metric.not_completeSpace_metricUltrapower_pure`).
- Isometric pullback of constant-curvature-$k$ comparison cosines, comparison angles, and
  `Metric.IsCBB k` for all $k \in \mathbb{R}$ (`PaperLib.Isometry.comparisonCosK_eq`,
  `PaperLib.Isometry.comparisonAngleK_eq`, `PaperLib.Metric.IsCBB.of_isometry`).
- Ultralimit convergence of comparison cosines and angles and permanence of `Metric.IsCBB k` under
  `Metric.MetricUltralimit` for all $k \in \mathbb{R}$, plus upgrade of $\mathrm{CBB}(0)$ length
  spaces along free ultrafilters on `ℕ` to complete geodesic `TauCeti.IsCBBZeroSpace` ultralimits.
- Non-geodesicity of metric ultrapowers of `ℤ` along any ultrafilter `ω : Ultrafilter ι`
  (`PaperLib.Metric.not_isGeodesicSpace_metricUltrapower_int`).

## Main declarations

- **Geodesic open real intervals, incompleteness, and curvature bounds**:
  - `PaperLib.Metric.isGeodesicSpace_Ioo`, `PaperLib.Metric.not_completeSpace_Ioo`,
    `PaperLib.Metric.isCBB_Ioo_of_nonpos`, `PaperLib.Metric.isCBB_Ioo_of_pos`,
    `PaperLib.Metric.isCBB_Ioo`, `PaperLib.Metric.not_isCBB_Ioo_of_pos`,
    `PaperLib.Metric.isCBB_Ioo_iff`.
- **Diagonal metric ultrapower embeddings and principal ultrafilters**:
  - `PaperLib.Metric.exists_eventually_dist_const_le`, `PaperLib.Metric.metricUltrapowerMap`,
    `PaperLib.Metric.metricUltrapowerMap_apply`, `PaperLib.Metric.metricUltrapowerMap_basepoint`,
    `PaperLib.Metric.isometry_metricUltrapowerMap`, `PaperLib.Metric.dist_metricUltrapowerMap`,
    `PaperLib.Metric.metricUltrapowerMap_injective`.
  - `PaperLib.Metric.metricUltrapowerEquivPure`,
    `PaperLib.Metric.metricUltrapowerEquivPure_apply`,
    `PaperLib.Metric.completeSpace_metricUltrapower_pure_iff`,
    `PaperLib.Metric.not_completeSpace_metricUltrapower_pure`.
- **Isometric pullback and ultralimit stability of `Metric.IsCBB`**:
  - `PaperLib.Isometry.comparisonCosK_eq`, `PaperLib.Isometry.comparisonAngleK_eq`,
    `PaperLib.Metric.IsCBB.of_isometry`.
  - `PaperLib.Metric.tendsto_comparisonCosK_ultralimitMk`,
    `PaperLib.Metric.tendsto_comparisonAngleK_ultralimitMk`.
  - `PaperLib.Metric.IsCBB.metricUltralimit_of_nonpos`, `PaperLib.Metric.IsCBB.metricUltralimit`,
    `PaperLib.Metric.IsCBB.metricUltralimit_of_forall`,
    `PaperLib.Metric.isCBBZeroSpace_metricUltralimit_of_eventually_isLengthSpace`,
    `PaperLib.Metric.instIsCBBZeroSpaceMetricUltralimit`.
- **Non-geodesicity of ultrapowers of `ℤ`**:
  - `PaperLib.Metric.not_isGeodesicSpace_metricUltrapower_int`.
-/

public section

open Filter Set
open scoped Topology

universe u

namespace PaperLib.Isometry

/-- Any isometry preserves the constant-curvature-$k$ comparison cosine. -/
theorem comparisonCosK_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : Y → X} (hf : Isometry f) (k : ℝ) (p x y : Y) :
    _root_.Metric.comparisonCosK k (f p) (f x) (f y) = _root_.Metric.comparisonCosK k p x y := by
  simpa using _root_.Metric.comparisonCosK_of_dist_eq_mul zero_lt_one
    (fun u v ↦ by simp [hf.dist_eq]) k p x y

/-- Any isometry preserves the constant-curvature-$k$ comparison angle. -/
theorem comparisonAngleK_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : Y → X} (hf : Isometry f) (k : ℝ) (p x y : Y) :
    _root_.Metric.comparisonAngleK k (f p) (f x) (f y) =
      _root_.Metric.comparisonAngleK k p x y := by
  simpa using _root_.Metric.comparisonAngleK_of_dist_eq_mul zero_lt_one
    (fun u v ↦ by simp [hf.dist_eq]) k p x y

end PaperLib.Isometry

namespace PaperLib.Metric

open _root_.Metric

/-! ### Geodesic Structure on Open Real Intervals -/

/-- Every open real interval $(a, b) \subseteq \mathbb{R}$ is a geodesic metric space. -/
theorem isGeodesicSpace_Ioo (a b : ℝ) : TauCeti.IsGeodesicSpace (Ioo a b) where
  exists_isGeodesicSegment x y := by
    classical
    let γ : ℝ → Ioo a b := fun t ↦
      if ht : t ∈ Icc (0 : ℝ) 1 then
        ⟨(1 - t) * (x : ℝ) + t * (y : ℝ),
          (convex_Ioo a b) x.2 y.2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)⟩
      else x
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine ⟨γ, ?_, ?_, fun s hs t ht ↦ ?_⟩
    · simp only [γ, h0, ↓reduceDIte]; ext; ring
    · simp only [γ, h1, ↓reduceDIte]; ext; ring
    · simp only [γ, hs, ht, ↓reduceDIte, Subtype.dist_eq, Real.dist_eq]
      calc |((1 - s) * (x : ℝ) + s * (y : ℝ)) - ((1 - t) * (x : ℝ) + t * (y : ℝ))|
          = |(s - t) * ((y : ℝ) - (x : ℝ))| := by ring_nf
        _ = |s - t| * |(x : ℝ) - (y : ℝ)| := by rw [abs_mul, abs_sub_comm (y : ℝ) (x : ℝ)]

/-! ### Diagonal Embedding into the Pointed Metric Ultrapower -/

section UltrapowerMap

variable {ι : Type*}

/-- Every constant family `fun _ ↦ x` is `ω`-bounded relative to a constant basepoint family
`fun _ ↦ p₀` along any ultrafilter `ω : Ultrafilter ι`. -/
theorem exists_eventually_dist_const_le (ω : Ultrafilter ι) {X : Type u} [PseudoMetricSpace X]
    (p₀ x : X) :
    ∃ M : ℝ, ∀ᶠ _ : ι in (ω : Filter ι), dist x p₀ ≤ M :=
  ⟨dist x p₀, Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Canonical diagonal embedding of a pseudometric space `X` with basepoint `p₀` into its pointed
metric ultrapower `Metric.MetricUltralimit (fun _ ↦ X) (fun _ ↦ p₀) ω`. -/
@[expose]
def metricUltrapowerMap (ω : Ultrafilter ι) {X : Type u} [PseudoMetricSpace X] (p₀ : X) :
    X → MetricUltralimit (fun _ ↦ X) (fun _ ↦ p₀) ω :=
  fun x ↦ ultralimitMk (fun _ ↦ x) (exists_eventually_dist_const_le ω p₀ x)

@[simp, grind =]
theorem metricUltrapowerMap_apply (ω : Ultrafilter ι) {X : Type u} [PseudoMetricSpace X]
    (p₀ x : X) :
    metricUltrapowerMap ω p₀ x =
      ultralimitMk (fun _ ↦ x) (exists_eventually_dist_const_le ω p₀ x) :=
  rfl

/-- `PaperLib.Metric.metricUltrapowerMap` sends `p₀` to `Metric.ultralimitBasepoint`. -/
theorem metricUltrapowerMap_basepoint (ω : Ultrafilter ι) {X : Type u} [PseudoMetricSpace X]
    (p₀ : X) :
    metricUltrapowerMap ω p₀ p₀ = ultralimitBasepoint (fun _ ↦ X) (fun _ ↦ p₀) ω :=
  rfl

/-- The canonical diagonal embedding `PaperLib.Metric.metricUltrapowerMap ω p₀` is an isometry. -/
theorem isometry_metricUltrapowerMap (ω : Ultrafilter ι) {X : Type u} [PseudoMetricSpace X]
    (p₀ : X) :
    Isometry (metricUltrapowerMap ω p₀) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [metricUltrapowerMap_apply, metricUltrapowerMap_apply, dist_ultralimitMk]
  exact (tendsto_const_nhds (x := dist x y) (f := (ω : Filter ι))).limUnder_eq

/-- Pairwise distance preservation for `PaperLib.Metric.metricUltrapowerMap`. -/
theorem dist_metricUltrapowerMap (ω : Ultrafilter ι) {X : Type u} [PseudoMetricSpace X]
    (p₀ x y : X) :
    dist (metricUltrapowerMap ω p₀ x) (metricUltrapowerMap ω p₀ y) = dist x y :=
  (isometry_metricUltrapowerMap ω p₀).dist_eq x y

/-- On a metric space `X`, `PaperLib.Metric.metricUltrapowerMap ω p₀` is injective. -/
theorem metricUltrapowerMap_injective (ω : Ultrafilter ι) {X : Type u} [MetricSpace X] (p₀ : X) :
    Function.Injective (metricUltrapowerMap ω p₀) :=
  (isometry_metricUltrapowerMap ω p₀).injective

/-- For any principal ultrafilter `pure i₀`, `PaperLib.Metric.metricUltrapowerMap (pure i₀) p₀`
defines a canonical surjective isometric equivalence between a metric space `X` and its pointed
metric ultrapower `Metric.MetricUltralimit (fun _ ↦ X) (fun _ ↦ p₀) (pure i₀)`. -/
@[expose]
noncomputable def metricUltrapowerEquivPure {X : Type u} [MetricSpace X] (i₀ : ι) (p₀ : X) :
    X ≃ᵢ MetricUltralimit (fun _ ↦ X) (fun _ ↦ p₀) (pure i₀) :=
  let hsurj : Function.Surjective (metricUltrapowerMap (pure i₀) p₀) := fun u ↦ by
    obtain ⟨y, hy, rfl, -⟩ := exists_rep_forall_dist_le u
    refine ⟨y i₀, ?_⟩
    rw [metricUltrapowerMap_apply]
    exact ultralimitMk_congr _ _ (Filter.mem_pure.2 rfl)
  { Equiv.ofBijective (metricUltrapowerMap (pure i₀) p₀)
      ⟨metricUltrapowerMap_injective (pure i₀) p₀, hsurj⟩ with
    isometry_toFun := isometry_metricUltrapowerMap (pure i₀) p₀ }

@[simp, grind =]
theorem metricUltrapowerEquivPure_apply {X : Type u} [MetricSpace X] (i₀ : ι) (p₀ x : X) :
    metricUltrapowerEquivPure i₀ p₀ x = metricUltrapowerMap (pure i₀) p₀ x :=
  rfl

/-- Along a principal ultrafilter `pure i₀`, the pointed metric ultrapower of a metric space
`(X, p₀)` is complete if and only if `X` is complete. -/
theorem completeSpace_metricUltrapower_pure_iff {X : Type u} [MetricSpace X] (i₀ : ι) (p₀ : X) :
    CompleteSpace (MetricUltralimit (fun _ ↦ X) (fun _ ↦ p₀) (pure i₀)) ↔ CompleteSpace X :=
  (metricUltrapowerEquivPure i₀ p₀).completeSpace_iff.symm

/-- Along any principal ultrafilter `pure i₀`, the pointed metric ultrapower of an incomplete
metric space `(X, p₀)` is not complete. -/
theorem not_completeSpace_metricUltrapower_pure {X : Type u} [MetricSpace X]
    (hX : ¬ CompleteSpace X) (i₀ : ι) (p₀ : X) :
    ¬ CompleteSpace (MetricUltralimit (fun _ ↦ X) (fun _ ↦ p₀) (pure i₀)) :=
  fun hcomp ↦ hX ((metricUltrapowerEquivPure i₀ p₀).completeSpace_iff.2 hcomp)

end UltrapowerMap

/-! ### Isometric Pullback of Constant-Curvature Comparison Angles and `Metric.IsCBB` -/

/-- Alexandrov lower curvature bound `Metric.IsCBB k` pulls back along any isometric embedding
`f : Y → X` for every $k \in \mathbb{R}$. -/
theorem IsCBB.of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y] {k : ℝ} {f : Y → X}
    (hf : Isometry f) (h : IsCBB k X) :
    IsCBB k Y := by
  obtain ⟨hperi, hang⟩ := isCBB_iff.1 h
  refine isCBB_iff.2 ⟨fun hk x y z ↦ ?_, fun p a b c ha hb hc hdom ↦ ?_⟩
  · simpa only [hf.dist_eq] using hperi hk (f x) (f y) (f z)
  · have hsum := hang (f p) (f a) (f b) (f c) (hf.injective.ne ha) (hf.injective.ne hb)
      (hf.injective.ne hc) fun hk ↦ by simpa only [hf.dist_eq] using hdom hk
    simpa only [PaperLib.Isometry.comparisonAngleK_eq hf] using hsum

/-! ### Ultralimit Stability of `Metric.IsCBB` Across All Curvature Bounds -/

section UltralimitCBB

variable {ι : Type*} {X : ι → Type*}

/-- Coordinatewise constant-curvature-$k$ comparison cosines converge along `ω` at nondegenerate
triples in `Metric.MetricUltralimit X x ω` for all $k \in \mathbb{R}$ (subject to the spherical
radius bound `< π / √k` when $k > 0$). -/
theorem tendsto_comparisonCosK_ultralimitMk [∀ j, PseudoMetricSpace (X j)] {x : ∀ j, X j}
    {ω : Ultrafilter ι} {yq yu yv : ∀ j, X j}
    (hyq : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (yq j) (x j) ≤ M)
    (hyu : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (yu j) (x j) ≤ M)
    (hyv : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (yv j) (x j) ≤ M)
    (hu : ultralimitMk yu hyu ≠ ultralimitMk yq hyq)
    (hv : ultralimitMk yv hyv ≠ ultralimitMk yq hyq) {k : ℝ}
    (hdom : 0 < k →
      dist (ultralimitMk yq hyq) (ultralimitMk yu hyu) < Real.pi / Real.sqrt k ∧
      dist (ultralimitMk yq hyq) (ultralimitMk yv hyv) < Real.pi / Real.sqrt k) :
    Tendsto (fun j ↦ comparisonCosK k (yq j) (yu j) (yv j)) (ω : Filter ι)
      (𝓝 (comparisonCosK k (ultralimitMk yq hyq) (ultralimitMk yu hyu)
        (ultralimitMk yv hyv))) := by
  have hdu : 0 < dist (ultralimitMk yq hyq) (ultralimitMk yu hyu) := dist_pos.2 hu.symm
  have hdv : 0 < dist (ultralimitMk yq hyq) (ultralimitMk yv hyv) := dist_pos.2 hv.symm
  have htu := tendsto_dist_ultralimitMk yq yu hyq hyu
  have htv := tendsto_dist_ultralimitMk yq yv hyq hyv
  have htuv := tendsto_dist_ultralimitMk yu yv hyu hyv
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · simp only [comparisonCosK_of_neg hk_neg]
    set r := Real.sqrt (-k)
    have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hk_neg)
    have hcu := Real.continuous_cosh.continuousAt.tendsto.comp (htu.const_mul r)
    have hcv := Real.continuous_cosh.continuousAt.tendsto.comp (htv.const_mul r)
    have hcuv := Real.continuous_cosh.continuousAt.tendsto.comp (htuv.const_mul r)
    have hsu := Real.continuous_sinh.continuousAt.tendsto.comp (htu.const_mul r)
    have hsv := Real.continuous_sinh.continuousAt.tendsto.comp (htv.const_mul r)
    have hden : Real.sinh (r * dist (ultralimitMk yq hyq) (ultralimitMk yu hyu)) *
        Real.sinh (r * dist (ultralimitMk yq hyq) (ultralimitMk yv hyv)) ≠ 0 :=
      (mul_pos (Real.sinh_pos_iff.2 (mul_pos hr hdu))
        (Real.sinh_pos_iff.2 (mul_pos hr hdv))).ne'
    exact ((hcu.mul hcv).sub hcuv).div (hsu.mul hsv) hden
  · simp only [comparisonCosK_zero, comparisonCos_def]
    exact (((htu.pow 2).add (htv.pow 2)).sub (htuv.pow 2)).div
      ((tendsto_const_nhds.mul htu).mul htv) (mul_pos (mul_pos zero_lt_two hdu) hdv).ne'
  · simp only [comparisonCosK_def, not_lt.2 hk_pos.le, hk_pos.ne', ↓reduceIte]
    set r := Real.sqrt k
    have hr : 0 < r := Real.sqrt_pos.2 hk_pos
    obtain ⟨hdu_lt, hdv_lt⟩ := hdom hk_pos
    have hcu := Real.continuous_cos.continuousAt.tendsto.comp (htu.const_mul r)
    have hcv := Real.continuous_cos.continuousAt.tendsto.comp (htv.const_mul r)
    have hcuv := Real.continuous_cos.continuousAt.tendsto.comp (htuv.const_mul r)
    have hsu := Real.continuous_sin.continuousAt.tendsto.comp (htu.const_mul r)
    have hsv := Real.continuous_sin.continuousAt.tendsto.comp (htv.const_mul r)
    have hsu_pos : 0 < Real.sin (r * dist (ultralimitMk yq hyq) (ultralimitMk yu hyu)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hdu)
        (by rw [mul_comm]; exact (lt_div_iff₀ hr).1 hdu_lt)
    have hsv_pos : 0 < Real.sin (r * dist (ultralimitMk yq hyq) (ultralimitMk yv hyv)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hdv)
        (by rw [mul_comm]; exact (lt_div_iff₀ hr).1 hdv_lt)
    exact (hcuv.sub (hcu.mul hcv)).div (hsu.mul hsv) (mul_pos hsu_pos hsv_pos).ne'

/-- Coordinatewise constant-curvature-$k$ comparison angles converge along `ω` at nondegenerate
triples in `Metric.MetricUltralimit X x ω` for all $k \in \mathbb{R}$. -/
theorem tendsto_comparisonAngleK_ultralimitMk [∀ j, PseudoMetricSpace (X j)] {x : ∀ j, X j}
    {ω : Ultrafilter ι} {yq yu yv : ∀ j, X j}
    (hyq : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (yq j) (x j) ≤ M)
    (hyu : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (yu j) (x j) ≤ M)
    (hyv : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (yv j) (x j) ≤ M)
    (hu : ultralimitMk yu hyu ≠ ultralimitMk yq hyq)
    (hv : ultralimitMk yv hyv ≠ ultralimitMk yq hyq) {k : ℝ}
    (hdom : 0 < k →
      dist (ultralimitMk yq hyq) (ultralimitMk yu hyu) < Real.pi / Real.sqrt k ∧
      dist (ultralimitMk yq hyq) (ultralimitMk yv hyv) < Real.pi / Real.sqrt k) :
    Tendsto (fun j ↦ comparisonAngleK k (yq j) (yu j) (yv j)) (ω : Filter ι)
      (𝓝 (comparisonAngleK k (ultralimitMk yq hyq) (ultralimitMk yu hyu)
        (ultralimitMk yv hyv))) := by
  simp only [comparisonAngleK_def]
  exact Real.continuous_arccos.continuousAt.tendsto.comp
    (tendsto_comparisonCosK_ultralimitMk hyq hyu hyv hu hv hdom)

/-- Permanence of `Metric.IsCBB k` ($k \le 0$) under pointed metric ultralimits: if `IsCBB k (X j)`
holds eventually along `ω`, then `Metric.MetricUltralimit X x ω` satisfies `Metric.IsCBB k`. -/
theorem IsCBB.metricUltralimit_of_nonpos [∀ j, MetricSpace (X j)] {x : ∀ j, X j}
    {ω : Ultrafilter ι} {k : ℝ} (hk : k ≤ 0)
    (h : ∀ᶠ j in (ω : Filter ι), IsCBB k (X j)) :
    IsCBB k (MetricUltralimit X x ω) := by
  refine (isCBB_iff_of_nonpos hk).2 fun q a b c ha hb hc ↦ ?_
  obtain ⟨yq, hyq, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) q
  obtain ⟨ya, hya, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) a
  obtain ⟨yb, hyb, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) b
  obtain ⟨yc, hyc, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) c
  have hne {yu : ∀ j, X j} (hyu : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (yu j) (x j) ≤ M)
      (hu : ultralimitMk yu hyu ≠ ultralimitMk yq hyq) :
      ∀ᶠ j in (ω : Filter ι), yu j ≠ yq j :=
    ((tendsto_dist_ultralimitMk yq yu hyq hyu).eventually
      (lt_mem_nhds (dist_pos.2 hu.symm))).mono fun _ hj ↦ (dist_pos.1 hj).symm
  have hdom_vac {u v : MetricUltralimit X x ω} :
      0 < k → dist (ultralimitMk yq hyq) u < Real.pi / Real.sqrt k ∧
        dist (ultralimitMk yq hyq) v < Real.pi / Real.sqrt k :=
    fun hk_pos ↦ absurd hk_pos (not_lt.2 hk)
  have hlim :=
    ((tendsto_comparisonAngleK_ultralimitMk hyq hya hyb ha hb hdom_vac).add
      (tendsto_comparisonAngleK_ultralimitMk hyq hyb hyc hb hc hdom_vac)).add
      (tendsto_comparisonAngleK_ultralimitMk hyq hyc hya hc ha hdom_vac)
  refine le_of_tendsto hlim ?_
  filter_upwards [h, hne hya ha, hne hyb hb, hne hyc hc] with j hj haj hbj hcj
  exact (isCBB_iff_of_nonpos hk).1 hj (yq j) (ya j) (yb j) (yc j) haj hbj hcj

/-- Permanence of `Metric.IsCBB k` under pointed metric ultralimits for all $k \in \mathbb{R}$: if
`IsCBB k (X j)` holds eventually along `ω`, then `Metric.MetricUltralimit X x ω` satisfies
`Metric.IsCBB k`. -/
theorem IsCBB.metricUltralimit [∀ j, MetricSpace (X j)] {x : ∀ j, X j} {ω : Ultrafilter ι}
    {k : ℝ} (h : ∀ᶠ j in (ω : Filter ι), IsCBB k (X j)) :
    IsCBB k (MetricUltralimit X x ω) := by
  rcases le_or_gt k 0 with hk | hk
  · exact IsCBB.metricUltralimit_of_nonpos hk h
  · refine isCBB_iff.2 ⟨fun _ u v w ↦ ?_, fun q a b c ha hb hc hdom ↦ ?_⟩
    · obtain ⟨yu, hyu, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) u
      obtain ⟨yv, hyv, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) v
      obtain ⟨yw, hyw, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) w
      have hlim := ((tendsto_dist_ultralimitMk yu yv hyu hyv).add
        (tendsto_dist_ultralimitMk yv yw hyv hyw)).add
        (tendsto_dist_ultralimitMk yw yu hyw hyu)
      refine le_of_tendsto hlim ?_
      filter_upwards [h] with j hj using (isCBB_iff.1 hj).1 hk (yu j) (yv j) (yw j)
    · obtain ⟨yq, hyq, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) q
      obtain ⟨ya, hya, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) a
      obtain ⟨yb, hyb, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) b
      obtain ⟨yc, hyc, rfl, -⟩ := exists_rep_forall_dist_le (X := X) (x := x) (ω := ω) c
      obtain ⟨hda, hdb, hdc⟩ := hdom hk
      have hev {yu : ∀ j, X j} (hyu : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ι), dist (yu j) (x j) ≤ M)
          (hu : ultralimitMk yu hyu ≠ ultralimitMk yq hyq)
          (hdu : dist (ultralimitMk yq hyq) (ultralimitMk yu hyu) < Real.pi / Real.sqrt k) :
          ∀ᶠ j in (ω : Filter ι), yu j ≠ yq j ∧ dist (yq j) (yu j) < Real.pi / Real.sqrt k := by
        have ht := tendsto_dist_ultralimitMk yq yu hyq hyu
        filter_upwards [ht.eventually (lt_mem_nhds (dist_pos.2 hu.symm)),
          ht.eventually (gt_mem_nhds hdu)] with j hj_pos hj_lt
        exact ⟨(dist_pos.1 hj_pos).symm, hj_lt⟩
      have hlim :=
        ((tendsto_comparisonAngleK_ultralimitMk hyq hya hyb ha hb (fun _ ↦ ⟨hda, hdb⟩)).add
          (tendsto_comparisonAngleK_ultralimitMk hyq hyb hyc hb hc (fun _ ↦ ⟨hdb, hdc⟩))).add
          (tendsto_comparisonAngleK_ultralimitMk hyq hyc hya hc ha (fun _ ↦ ⟨hdc, hda⟩))
      refine le_of_tendsto hlim ?_
      filter_upwards [h, hev hya ha hda, hev hyb hb hdb, hev hyc hc hdc] with j hj ha' hb' hc'
      exact (isCBB_iff.1 hj).2 (yq j) (ya j) (yb j) (yc j) ha'.1 hb'.1 hc'.1
        fun _ ↦ ⟨ha'.2, hb'.2, hc'.2⟩

/-- Pointwise form of `PaperLib.Metric.IsCBB.metricUltralimit`: if every `X j` satisfies
`Metric.IsCBB k`, then `Metric.MetricUltralimit X x ω` satisfies `Metric.IsCBB k`. -/
theorem IsCBB.metricUltralimit_of_forall [∀ j, MetricSpace (X j)] (x : ∀ j, X j)
    (ω : Ultrafilter ι) {k : ℝ} (h : ∀ j, IsCBB k (X j)) :
    IsCBB k (MetricUltralimit X x ω) :=
  IsCBB.metricUltralimit (Eventually.of_forall h)

/-- Along a free ultrafilter on `ℕ`, if `X n` is eventually a length space and eventually satisfies
`Metric.IsCBB 0`, then `Metric.MetricUltralimit X x ω` is a complete geodesic
`TauCeti.IsCBBZeroSpace`. -/
theorem isCBBZeroSpace_metricUltralimit_of_eventually_isLengthSpace {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] {x : ∀ n, X n} {ω : Ultrafilter ℕ} (hω : ω.IsFree)
    (hlen : ∀ᶠ n in (ω : Filter ℕ), TauCeti.IsLengthSpace (X n))
    (hcbb : ∀ᶠ n in (ω : Filter ℕ), IsCBB 0 (X n)) :
    CompleteSpace (MetricUltralimit X x ω) ∧
      TauCeti.IsGeodesicSpace (MetricUltralimit X x ω) ∧
      TauCeti.IsCBBZeroSpace (MetricUltralimit X x ω) := by
  have hgeo : TauCeti.IsGeodesicSpace (MetricUltralimit X x ω) :=
    isGeodesicSpace_metricUltralimit_of_eventually_isLengthSpace hω hlen
  exact ⟨completeSpace_metricUltralimit x hω, hgeo,
    (@isCBB_zero_iff_isCBBZeroSpace (MetricUltralimit X x ω) _ hgeo).1
      (IsCBB.metricUltralimit_of_nonpos le_rfl hcbb)⟩

/-- If every `X j` is a `TauCeti.IsCBBZeroSpace` metric space, then `Metric.MetricUltralimit X x ω`
is a `TauCeti.IsCBBZeroSpace`. -/
instance instIsCBBZeroSpaceMetricUltralimit [∀ j, MetricSpace (X j)]
    [∀ j, TauCeti.IsCBBZeroSpace (X j)] {x : ∀ j, X j} {ω : Ultrafilter ι} :
    TauCeti.IsCBBZeroSpace (MetricUltralimit X x ω) :=
  isCBB_zero_iff_isCBBZeroSpace.1 <|
    IsCBB.metricUltralimit_of_forall x ω fun _ ↦ isCBB_zero_iff_isCBBZeroSpace.2 inferInstance

end UltralimitCBB

/-! ### Open Real Intervals, Non-Geodesic Discrete Ultrapowers, and Separation Examples -/

/-- Every nonempty open real interval `Ioo a b` ($a < b$) is not metrically complete. -/
theorem not_completeSpace_Ioo {a b : ℝ} (hab : a < b) : ¬ CompleteSpace (Ioo a b) := by
  intro hcomp
  have hclosed : IsClosed (Ioo a b) := (completeSpace_coe_iff_isComplete.1 hcomp).isClosed
  have ha : a ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact left_mem_Icc.2 hab.le
  rw [hclosed.closure_eq] at ha
  exact lt_irrefl a ha.1

/-- Every open real interval `Ioo a b` satisfies `Metric.IsCBB k` for $k \le 0$ via isometric
pullback from `ℝ`. -/
theorem isCBB_Ioo_of_nonpos {k : ℝ} (hk : k ≤ 0) (a b : ℝ) : IsCBB k (Ioo a b) :=
  PaperLib.Metric.IsCBB.of_isometry isometry_subtype_coe <|
    (isCBB_zero_iff_isCBBZeroSpace.2
      (inferInstance : TauCeti.IsCBBZeroSpace ℝ)).mono_of_nonpos hk le_rfl

private lemma comparisonAngleK_eq_zero_of_same_side {k a b : ℝ} (hk : 0 < k)
    (h : b - a ≤ Real.pi / Real.sqrt k) {p x y : Ioo a b}
    (hsame : 0 < ((x : ℝ) - p) * ((y : ℝ) - p)) :
    comparisonAngleK k p x y = 0 := by
  set r := Real.sqrt k
  have hr : 0 < r := Real.sqrt_pos.2 hk
  have hd_lt (u v : Ioo a b) : dist u v < b - a := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [u.2.1, v.2.2], by linarith [u.2.2, v.2.1]⟩
  have hpx_pos : 0 < dist p x := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_pos, sub_ne_zero]
    exact fun hx ↦ by simp [hx] at hsame
  have hpy_pos : 0 < dist p y := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_pos, sub_ne_zero]
    exact fun hy ↦ by simp [hy] at hsame
  have hpx_lt : r * dist p x < Real.pi := by
    rw [mul_comm]
    exact (lt_div_iff₀ hr).1 ((hd_lt p x).trans_le h)
  have hpy_lt : r * dist p y < Real.pi := by
    rw [mul_comm]
    exact (lt_div_iff₀ hr).1 ((hd_lt p y).trans_le h)
  have hsin_x : 0 < Real.sin (r * dist p x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hpx_pos) hpx_lt
  have hsin_y : 0 < Real.sin (r * dist p y) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hpy_pos) hpy_lt
  have hdxy : dist x y = |dist p x - dist p y| := by
    simp only [Subtype.dist_eq, Real.dist_eq]
    rcases mul_pos_iff.1 hsame with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_neg (by linarith : (p : ℝ) - x < 0), abs_of_neg (by linarith : (p : ℝ) - y < 0)]
      exact congrArg abs (by ring)
    · rw [abs_of_pos (by linarith : 0 < (p : ℝ) - x), abs_of_pos (by linarith : 0 < (p : ℝ) - y),
        ← abs_neg ((x : ℝ) - y)]
      exact congrArg abs (by ring)
  have hdxy_mul : r * dist x y = |r * dist p x - r * dist p y| := by
    rw [hdxy, ← abs_of_pos hr, ← abs_mul, abs_of_pos hr, mul_sub]
  have hcos : comparisonCosK k p x y = 1 := by
    rw [comparisonCosK_def]
    simp only [not_lt.2 hk.le, hk.ne', ↓reduceIte]
    rw [show Real.sqrt k * dist x y = |r * dist p x - r * dist p y| from hdxy_mul,
      Real.cos_abs, Real.cos_sub]
    change (Real.cos (r * dist p x) * Real.cos (r * dist p y) +
      Real.sin (r * dist p x) * Real.sin (r * dist p y) -
      Real.cos (r * dist p x) * Real.cos (r * dist p y)) /
      (Real.sin (r * dist p x) * Real.sin (r * dist p y)) = 1
    field_simp [hsin_x.ne', hsin_y.ne']
    ring
  rw [comparisonAngleK_def, hcos, Real.arccos_one]

/-- Every open real interval `Ioo a b` of length $b - a \le \pi / \sqrt{k}$ ($k > 0$) satisfies
`Metric.IsCBB k`. -/
theorem isCBB_Ioo_of_pos {k a b : ℝ} (hk : 0 < k) (h : b - a ≤ Real.pi / Real.sqrt k) :
    IsCBB k (Ioo a b) := by
  refine isCBB_iff.2 ⟨fun _ x y z ↦ ?_, fun p u v w hu hv hw _ ↦ ?_⟩
  · have htri : dist x y + dist y z + dist z x ≤ 2 * (b - a) := by
      simp only [Subtype.dist_eq, Real.dist_eq]
      rcases abs_cases ((x : ℝ) - y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases ((y : ℝ) - z) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rcases abs_cases ((z : ℝ) - x) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        linarith [x.2.1, x.2.2, y.2.1, y.2.2, z.2.1, z.2.2]
    calc dist x y + dist y z + dist z x ≤ 2 * (b - a) := htri
      _ ≤ 2 * (Real.pi / Real.sqrt k) := by gcongr
      _ = 2 * Real.pi / Real.sqrt k := (mul_div_assoc 2 Real.pi (Real.sqrt k)).symm
  · have hnz {q : Ioo a b} (hq : q ≠ p) : (q : ℝ) - p ≠ 0 :=
      sub_ne_zero.2 (Subtype.coe_ne_coe.2 hq)
    rcases lt_or_gt_of_ne (hnz hu) with hup | hup <;>
      rcases lt_or_gt_of_ne (hnz hv) with hvp | hvp <;>
      rcases lt_or_gt_of_ne (hnz hw) with hwp | hwp
    · rw [comparisonAngleK_eq_zero_of_same_side hk h (mul_pos_of_neg_of_neg hup hvp)]
      linarith [comparisonAngleK_le_pi k p v w, comparisonAngleK_le_pi k p w u]
    · rw [comparisonAngleK_eq_zero_of_same_side hk h (mul_pos_of_neg_of_neg hup hvp)]
      linarith [comparisonAngleK_le_pi k p v w, comparisonAngleK_le_pi k p w u]
    · rw [comparisonAngleK_eq_zero_of_same_side hk h (mul_pos_of_neg_of_neg hwp hup)]
      linarith [comparisonAngleK_le_pi k p u v, comparisonAngleK_le_pi k p v w]
    · rw [comparisonAngleK_eq_zero_of_same_side hk h (mul_pos hvp hwp)]
      linarith [comparisonAngleK_le_pi k p u v, comparisonAngleK_le_pi k p w u]
    · rw [comparisonAngleK_eq_zero_of_same_side hk h (mul_pos_of_neg_of_neg hvp hwp)]
      linarith [comparisonAngleK_le_pi k p u v, comparisonAngleK_le_pi k p w u]
    · rw [comparisonAngleK_eq_zero_of_same_side hk h (mul_pos hwp hup)]
      linarith [comparisonAngleK_le_pi k p u v, comparisonAngleK_le_pi k p v w]
    · rw [comparisonAngleK_eq_zero_of_same_side hk h (mul_pos hup hvp)]
      linarith [comparisonAngleK_le_pi k p v w, comparisonAngleK_le_pi k p w u]
    · rw [comparisonAngleK_eq_zero_of_same_side hk h (mul_pos hup hvp)]
      linarith [comparisonAngleK_le_pi k p v w, comparisonAngleK_le_pi k p w u]

/-- Unified Alexandrov lower curvature bound on open real intervals `Ioo a b`: `Metric.IsCBB k`
holds whenever `0 < k → b - a ≤ Real.pi / Real.sqrt k`. -/
theorem isCBB_Ioo {k a b : ℝ} (h : 0 < k → b - a ≤ Real.pi / Real.sqrt k) :
    IsCBB k (Ioo a b) := by
  rcases le_or_gt k 0 with hk | hk
  · exact isCBB_Ioo_of_nonpos hk a b
  · exact isCBB_Ioo_of_pos hk (h hk)

/-- An open real interval `Ioo a b` of length $b - a > \pi / \sqrt{k}$ ($k > 0$) fails
`Metric.IsCBB k`. -/
theorem not_isCBB_Ioo_of_pos {k a b : ℝ} (hk : 0 < k) (h : Real.pi / Real.sqrt k < b - a) :
    ¬ IsCBB k (Ioo a b) := by
  intro hcbb
  set ε := (b - a - Real.pi / Real.sqrt k) / 3
  have hpi : 0 < Real.pi / Real.sqrt k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have hε : 0 < ε := by dsimp [ε]; linarith
  let x : Ioo a b := ⟨a + ε, by linarith, by dsimp [ε]; linarith⟩
  let y : Ioo a b := ⟨b - ε, by dsimp [ε]; linarith, by linarith⟩
  have hle : dist x y ≤ Real.pi / Real.sqrt k := hcbb.dist_le_pi_div_sqrt hk x y
  have hdist : (b - ε) - (a + ε) ≤ dist x y := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simpa [x, y] using neg_le_abs ((a + ε) - (b - ε))
  dsimp [ε] at hdist
  linarith

/-- Exact characterization of `Metric.IsCBB k (Ioo a b)` across all $k, a, b \in \mathbb{R}$. -/
theorem isCBB_Ioo_iff {k a b : ℝ} :
    IsCBB k (Ioo a b) ↔ (0 < k → b - a ≤ Real.pi / Real.sqrt k) :=
  ⟨fun hcbb hk ↦ not_lt.1 fun hlt ↦ not_isCBB_Ioo_of_pos hk hlt hcbb, isCBB_Ioo⟩

/-- Along any ultrafilter `ω : Ultrafilter ι`, the pointed metric ultrapower of `ℤ` is not a
geodesic space because `metricUltrapowerMap ω p₀ 0` and `metricUltrapowerMap ω p₀ 1` admit no exact
metric midpoint. -/
theorem not_isGeodesicSpace_metricUltrapower_int {ι : Type*} (ω : Ultrafilter ι) (p₀ : ℤ) :
    ¬ TauCeti.IsGeodesicSpace (MetricUltralimit (fun _ : ι ↦ ℤ) (fun _ ↦ p₀) ω) := by
  intro hG
  let u₀ := metricUltrapowerMap ω p₀ 0
  let u₁ := metricUltrapowerMap ω p₀ 1
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment u₀ u₁
  have hm : IsMetricMidpoint u₀ (γ (1 / 2)) u₁ := hγ.isMetricMidpoint_apply_half
  obtain ⟨y, hy, hy_eq, -⟩ := exists_rep_forall_dist_le (γ (1 / 2))
  rw [← hy_eq] at hm
  have hd01 : dist u₀ u₁ = 1 := by rw [dist_metricUltrapowerMap, Int.dist_eq]; norm_num
  have hleft : dist u₀ (ultralimitMk y hy) < 1 := by linarith [hm.dist_left, hd01]
  have hright : dist (ultralimitMk y hy) u₁ < 1 := by linarith [hm.dist_right, hd01]
  have hev0 : ∀ᶠ j in (ω : Filter ι), dist (0 : ℤ) (y j) < 1 :=
    (tendsto_dist_ultralimitMk (fun _ ↦ 0) y (exists_eventually_dist_const_le ω p₀ 0)
      hy).eventually (gt_mem_nhds hleft)
  have hev1 : ∀ᶠ j in (ω : Filter ι), dist (y j) (1 : ℤ) < 1 :=
    (tendsto_dist_ultralimitMk y (fun _ ↦ 1) hy
      (exists_eventually_dist_const_le ω p₀ 1)).eventually (gt_mem_nhds hright)
  obtain ⟨j, hj0, hj1⟩ := (hev0.and hev1).exists
  rw [Int.dist_eq, Int.cast_zero, zero_sub, abs_neg, ← Int.cast_abs] at hj0
  have hy0_int : |y j| < 1 := by exact_mod_cast hj0
  obtain ⟨hneg1, hpos1⟩ := abs_lt.1 hy0_int
  have hy_eq0 : y j = 0 := by omega
  rw [hy_eq0, Int.dist_eq] at hj1
  norm_num at hj1

/-! ### Non-Vacuity and Hypothesis-Sharpness Examples -/

example : ¬ CompleteSpace (Ioo (0 : ℝ) 1) :=
  not_completeSpace_Ioo zero_lt_one

example (p₀ : Ioo (0 : ℝ) 1) :
    CompleteSpace
      (MetricUltralimit (fun _ : ℕ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ p₀) (Filter.hyperfilter ℕ)) ∧
    TauCeti.IsGeodesicSpace
      (MetricUltralimit (fun _ : ℕ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ p₀) (Filter.hyperfilter ℕ)) ∧
    IsCBB 1
      (MetricUltralimit (fun _ : ℕ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ p₀) (Filter.hyperfilter ℕ)) :=
  ⟨completeSpace_metricUltralimit (fun _ ↦ p₀) (Ultrafilter.isFree_hyperfilter ℕ),
    isGeodesicSpace_metricUltralimit_of_eventually_isLengthSpace
      (Ultrafilter.isFree_hyperfilter ℕ)
      (Eventually.of_forall fun _ ↦ (isGeodesicSpace_Ioo 0 1).toIsLengthSpace),
    IsCBB.metricUltralimit_of_forall (fun _ ↦ p₀) (Filter.hyperfilter ℕ) fun _ ↦
      isCBB_Ioo_of_pos zero_lt_one <| by
        rw [sub_zero, Real.sqrt_one, div_one]; linarith [Real.two_le_pi]⟩

example (p₀ : ℤ) :
    CompleteSpace (MetricUltralimit (fun _ : ℕ ↦ ℤ) (fun _ ↦ p₀) (Filter.hyperfilter ℕ)) ∧
    ¬ TauCeti.IsGeodesicSpace
      (MetricUltralimit (fun _ : ℕ ↦ ℤ) (fun _ ↦ p₀) (Filter.hyperfilter ℕ)) :=
  ⟨completeSpace_metricUltralimit (fun _ ↦ p₀) (Ultrafilter.isFree_hyperfilter ℕ),
    not_isGeodesicSpace_metricUltrapower_int (Filter.hyperfilter ℕ) p₀⟩

example (n₀ : ℕ) (p₀ : Ioo (0 : ℝ) 1) :
    ¬ CompleteSpace (MetricUltralimit (fun _ : ℕ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ p₀) (pure n₀)) :=
  not_completeSpace_metricUltrapower_pure (not_completeSpace_Ioo zero_lt_one) n₀ p₀

end PaperLib.Metric

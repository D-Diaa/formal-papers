module

public import PaperLib.Geometry.Metric.TreeOfSpaces.Basic
public import PaperLib.Geometry.Metric.ReshetnyakGluing.Gluing
public import PaperLib.Geometry.Metric.CatZeroIsometry

/-!
# Trees of Metric Spaces: Rescaling, Properness, Completeness, and the $\mathrm{CAT}(0)$ Theorem

Metric geometry of Bridson–Haefliger trees of spaces (under standard Lean axioms) over
`PaperLib.Geometry.Metric.TreeOfSpaces.Basic`: geodesic convexity persistence across metric
gluings, bilipschitz cylinder-width rescaling, metric local finiteness and properness,
completeness, the Bridson–Haefliger $\mathrm{CAT}(0)$ theorem, and benchmark witnesses.

## Main declarations
- `PaperLib.Metric.MetricGlue.{isGeodesicallyConvex_range_inl, isGeodesicallyConvex_range_inr}`.
- `PaperLib.Metric.TreeOfSpaces.{rescale, rescaleHomeomorph, dist_rescale_le,
  min_mul_dist_le_dist_rescale, properSpace, edgeCoordProj, completeSpace, isCATZeroSpace,
  isGeodesicallyConvex_range_inV, segmentRealDiagram, segmentRealIso, starOriginDiagram,
  not_properSpace_starOriginDiagram}`.
- `PaperLib.Metric.TreeOfSpacesDiagram.IsMetricallyLocallyFinite`,
  `PaperLib.Metric.finite_cosets_meeting_closedBall`.

## References
- M. R. Bridson & A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999, II.11.
- M. Bestvina & M. Feighn, *A combination theorem for negatively curved groups*, JDG 35 (1992).
- J.-P. Serre, *Trees*, Springer, 1980.
-/

public section

open Filter Function Set
open scoped Topology ENNReal

universe u v w

/-! ### 1. Geodesic Convexity Persistence Across Metric Gluings and Isometries -/

namespace PaperLib.Metric
open _root_.Metric
open SerreGraph
open scoped PaperLib.Metric PaperLib.WithLp

/-- Pushing a geodesically convex range `Set.range f` forward along an isometric embedding `g`
whose own range `Set.range g` is geodesically convex yields a geodesically convex range
`Set.range (g ∘ f)`. -/
theorem IsGeodesicallyConvex.range_comp_isometry {B X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : B → X} {g : X → Y}
    (hf : IsGeodesicallyConvex (Set.range f)) (hg_iso : Isometry g)
    (hg_conv : IsGeodesicallyConvex (Set.range g)) :
    IsGeodesicallyConvex (Set.range (g ∘ f)) := by
  classical
  rw [isGeodesicallyConvex_iff]
  rintro γ _ _ hγ ⟨b₀, rfl⟩ ⟨b₁, rfl⟩ t ht
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∃ x : X, g x = γ s := fun s hs ↦
    isGeodesicallyConvex_iff.1 hg_conv hγ ⟨f b₀, rfl⟩ ⟨f b₁, rfl⟩ s hs
  let σ : ℝ → X := fun s ↦ if s = 0 then f b₀ else if s = 1 then f b₁ else
    if hs : s ∈ Icc (0 : ℝ) 1 then (hmem s hs).choose else f b₀
  have hσ : ∀ s ∈ Icc (0 : ℝ) 1, g (σ s) = γ s := fun s hs ↦ by
    by_cases h0 : s = 0
    · subst h0; simp [σ, hγ.source]
    · by_cases h1 : s = 1
      · subst h1; simp [σ, hγ.target]
      · simp only [σ, h0, h1, hs, ite_false, dite_true]; exact (hmem s hs).choose_spec
  have hσ_geo : TauCeti.IsGeodesicSegment σ (f b₀) (f b₁) :=
    ⟨by simp [σ], by simp [σ], fun s₁ hs₁ s₂ hs₂ ↦ by
      rw [← hg_iso.dist_eq (σ s₁) (σ s₂), hσ s₁ hs₁, hσ s₂ hs₂, ← hg_iso.dist_eq (f b₀) (f b₁)]
      exact hγ.dist_eq s₁ hs₁ s₂ hs₂⟩
  obtain ⟨b, hb⟩ := isGeodesicallyConvex_iff.1 hf hσ_geo ⟨b₀, rfl⟩ ⟨b₁, rfl⟩ t ht
  exact ⟨b, by simp only [Function.comp_apply, hb, hσ t ht]⟩

/-- Transporting geodesic convexity of `Set.range f` across an `IsometryEquiv` `e : X ≃ᵢ Y`. -/
theorem IsGeodesicallyConvex.range_isometryEquiv_comp {B X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : B → X} (e : X ≃ᵢ Y)
    (hf : IsGeodesicallyConvex (Set.range f)) :
    IsGeodesicallyConvex (Set.range (e ∘ f)) :=
  IsGeodesicallyConvex.range_comp_isometry hf e.isometry <| by
    rw [e.surjective.range_eq]; exact isGeodesicallyConvex_iff.2 fun _ _ _ _ _ _ _ _ ↦ trivial

namespace MetricGlue

section ConvexPieces
variable {X₁ X₂ A : Type*} [MetricSpace X₁] [MetricSpace X₂] [MetricSpace A]
variable {i₁ : A → X₁} {i₂ : A → X₂} [CompleteSpace A] [Nonempty A]
variable [TauCeti.IsCATZeroSpace X₁] [TauCeti.IsCATZeroSpace X₂]

/-- In a metric gluing of $\mathrm{CAT}(0)$ spaces along complete nonempty geodesically convex
seams, `Set.range (inl hi₁ hi₂)` is geodesically convex. -/
theorem isGeodesicallyConvex_range_inl (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (Set.range i₁))
    (hconv₂ : IsGeodesicallyConvex (Set.range i₂)) :
    IsGeodesicallyConvex (Set.range (inl hi₁ hi₂)) := by
  rw [isGeodesicallyConvex_iff]
  rintro γ _ _ hγ ⟨x, rfl⟩ ⟨x', rfl⟩ t ht
  have hadd : dist (inl hi₁ hi₂ x) (γ t) + dist (γ t) (inl hi₁ hi₂ x') =
      dist (inl hi₁ hi₂ x) (inl hi₁ hi₂ x') := by
    rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring
  generalize hm : γ t = m at hadd ⊢
  induction m using ind with
  | hl w => exact ⟨w, rfl⟩
  | hr y =>
    obtain ⟨a, ha⟩ := exists_seamMinimizer_of_isCATZeroSpace hi₁ hi₂ hconv₁ x y
    obtain ⟨b, hb⟩ := exists_seamMinimizer_of_isCATZeroSpace hi₁ hi₂ hconv₁ x' y
    simp only [dist_inl_inr, dist_inr_inl, dist_inl_inl] at hadd
    rw [← ha, ← hb] at hadd
    have htri1 := dist_triangle4 x (i₁ a) (i₁ b) x'
    rw [hi₁.dist_eq a b, ← hi₂.dist_eq a b, dist_comm (i₁ b) x'] at htri1
    have htri2 := dist_triangle (i₂ a) y (i₂ b)
    have heq : dist (i₂ a) y + dist y (i₂ b) = dist (i₂ a) (i₂ b) := by
      rw [dist_comm y (i₂ b)] at htri2 ⊢; linarith
    rcases (dist_nonneg (x := i₂ a) (y := i₂ b)).eq_or_lt with h0 | hpos
    · have hy : i₂ a = y := dist_eq_zero.1 (by
        linarith [dist_nonneg (x := i₂ a) (y := y), dist_nonneg (x := y) (y := i₂ b)])
      exact ⟨i₁ a, by rw [← hy, ← inl_map_eq_inr_map hi₁ hi₂ a]⟩
    · obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (i₂ a) y
      obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y (i₂ b)
      obtain ⟨σ, hσ, hgm⟩ := IsGeodesicSegment.exists_concat hγ₁ hγ₂ heq
      obtain ⟨c, hc⟩ := isGeodesicallyConvex_iff.1 hconv₂ hσ ⟨a, rfl⟩ ⟨b, rfl⟩
        (dist (i₂ a) y / dist (i₂ a) (i₂ b)) ⟨div_nonneg dist_nonneg hpos.le,
          (div_le_one hpos).2 (by linarith [dist_nonneg (x := y) (y := i₂ b)])⟩
      rw [dist_eq_zero.1 hgm] at hc
      exact ⟨i₁ c, by rw [← hc, ← inl_map_eq_inr_map hi₁ hi₂ c]⟩

/-- Symmetrically, `Set.range (inr hi₁ hi₂)` is geodesically convex in `MetricGlue hi₁ hi₂`. -/
theorem isGeodesicallyConvex_range_inr (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    (hconv₁ : IsGeodesicallyConvex (Set.range i₁))
    (hconv₂ : IsGeodesicallyConvex (Set.range i₂)) :
    IsGeodesicallyConvex (Set.range (inr hi₁ hi₂)) := by
  have h := IsGeodesicallyConvex.range_isometryEquiv_comp (swapIsometryEquiv hi₂ hi₁)
    (isGeodesicallyConvex_range_inl hi₂ hi₁ hconv₂ hconv₁)
  have hfun : (swapIsometryEquiv hi₂ hi₁ ∘ inl hi₂ hi₁) = inr hi₁ hi₂ :=
    funext fun y ↦ swapIsometryEquiv_inl hi₂ hi₁ y
  rwa [hfun] at h

end ConvexPieces
end MetricGlue

/-! ### 2. Bilipschitz Cylinder-Width Rescaling -/

/-- Linearly rescale the `[0, ε]` coordinate of `EdgeCylinder Z ε` onto `[0, ε']`. -/
noncomputable def scaleCylinder {Z : Type w} {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (c : EdgeCylinder Z ε) : EdgeCylinder Z ε' :=
  WithLp.toLp 2 (c.fst, ⟨(ε' / ε) * (c.snd : ℝ),
    mul_nonneg (div_nonneg hε'.le hε.le) c.snd.2.1,
    by
      have hle := mul_le_mul_of_nonneg_left c.snd.2.2 (div_nonneg hε'.le hε.le)
      rwa [div_mul_cancel₀ ε' hε.ne'] at hle⟩)

@[simp, grind =] theorem scaleCylinder_fst {Z : Type w} {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (c : EdgeCylinder Z ε) : (scaleCylinder hε hε' c).fst = c.fst := by rfl

@[simp, grind =] theorem scaleCylinder_snd_coe {Z : Type w} {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (c : EdgeCylinder Z ε) : ((scaleCylinder hε hε' c).snd : ℝ) = (ε' / ε) * (c.snd : ℝ) := by rfl

@[simp, grind =] theorem scaleCylinder_sliceZero {Z : Type w} {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (z : Z) : scaleCylinder hε hε' (sliceZero ε hε.le z) = sliceZero ε' hε'.le z :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (Subtype.ext (by simp)))

theorem scaleCylinder_flipCylinder {Z₁ Z₂ : Type w} [PseudoMetricSpace Z₁] [PseudoMetricSpace Z₂]
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (σ : Z₁ ≃ᵢ Z₂) (c : EdgeCylinder Z₁ ε) :
    scaleCylinder hε hε' (flipCylinder σ c) = flipCylinder σ (scaleCylinder hε hε' c) :=
  WithLp.ofLp_injective 2 <| Prod.ext (by
    change (scaleCylinder hε hε' (flipCylinder σ c)).fst =
      (flipCylinder σ (scaleCylinder hε hε' c)).fst
    simp only [scaleCylinder_fst, flipCylinder_fst]) <| Subtype.ext <| by
    change ((scaleCylinder hε hε' (flipCylinder σ c)).snd : ℝ) =
      ((flipCylinder σ (scaleCylinder hε hε' c)).snd : ℝ)
    simp only [scaleCylinder_snd_coe, flipCylinder_snd_coe]
    field_simp [hε.ne']

@[simp, grind =] theorem scaleCylinder_self {Z : Type w} {ε : ℝ} (hε : 0 < ε)
    (c : EdgeCylinder Z ε) : scaleCylinder hε hε c = c :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (Subtype.ext (by simp [div_self hε.ne'])))

@[simp, grind =] theorem scaleCylinder_comp {Z : Type w} {ε ε' ε'' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') (hε'' : 0 < ε'') (c : EdgeCylinder Z ε) :
    scaleCylinder hε' hε'' (scaleCylinder hε hε' c) = scaleCylinder hε hε'' c :=
  WithLp.ofLp_injective 2 <| Prod.ext rfl <| Subtype.ext <| by
    change ε'' / ε' * (ε' / ε * (c.snd : ℝ)) = ε'' / ε * (c.snd : ℝ)
    field_simp [hε.ne', hε'.ne']

theorem dist_scaleCylinder_le {Z : Type w} [PseudoMetricSpace Z] {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') (c₁ c₂ : EdgeCylinder Z ε) :
    dist (scaleCylinder hε hε' c₁) (scaleCylinder hε hε' c₂) ≤
      max 1 (ε' / ε) * dist c₁ c₂ := by
  set M := max 1 (ε' / ε)
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left 1 _)
  have hM2 : 1 ≤ M ^ 2 := by nlinarith [le_max_left 1 (ε' / ε)]
  have hMr : ε' / ε ≤ M := le_max_right 1 _
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (mul_nonneg hM0 dist_nonneg), mul_pow,
    dist_edgeCylinder_sq, dist_edgeCylinder_sq]
  refine Real.sqrt_le_sqrt ?_
  simp only [scaleCylinder_fst, scaleCylinder_snd_coe]
  have h1 : dist c₁.fst c₂.fst ^ 2 ≤ M ^ 2 * dist c₁.fst c₂.fst ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hM2
  have h2 : (ε' / ε * (c₁.snd : ℝ) - ε' / ε * (c₂.snd : ℝ)) ^ 2 ≤
      M ^ 2 * ((c₁.snd : ℝ) - (c₂.snd : ℝ)) ^ 2 := by
    rw [show ε' / ε * (c₁.snd : ℝ) - ε' / ε * (c₂.snd : ℝ) =
      (ε' / ε) * ((c₁.snd : ℝ) - (c₂.snd : ℝ)) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hε'.le hε.le) hMr 2)
      (sq_nonneg _)
  linarith

namespace TreeOfSpaces

section Rescaling
variable {Γ : TauCeti.SerreGraph.{u, v}} (D : TreeOfSpacesDiagram.{u, v, w} Γ)

/-- Canonical cylinder-width rescaling map $I_{\varepsilon, \varepsilon'} : X(\mathcal{D}) \to
X(\mathcal{D}(\varepsilon'))$ for $\varepsilon' > 0$. -/
noncomputable def rescale (ε' : ℝ) (hε' : 0 < ε') :
    TreeOfSpaces D → TreeOfSpaces (D.withWidth ε' hε') :=
  lift D (fun v y ↦ inV (D.withWidth ε' hε') v y)
    (fun e c ↦ inE (D.withWidth ε' hε') e (scaleCylinder D.ε_pos hε' c))
    (fun e z ↦ by rw [scaleCylinder_sliceZero]; exact inE_sliceZero (D.withWidth ε' hε') e z)
    (fun e c ↦ by
      rw [scaleCylinder_flipCylinder]
      exact inE_rev (D.withWidth ε' hε') e (scaleCylinder D.ε_pos hε' c))

theorem rescale_def (ε' : ℝ) (hε' : 0 < ε') :
    rescale D ε' hε' = lift D (fun v y ↦ inV (D.withWidth ε' hε') v y)
      (fun e c ↦ inE (D.withWidth ε' hε') e (scaleCylinder D.ε_pos hε' c))
      (fun e z ↦ by rw [scaleCylinder_sliceZero]; exact inE_sliceZero (D.withWidth ε' hε') e z)
      (fun e c ↦ by
        rw [scaleCylinder_flipCylinder]
        exact inE_rev (D.withWidth ε' hε') e (scaleCylinder D.ε_pos hε' c)) := by rfl

@[simp, grind =] theorem rescale_inV (ε' : ℝ) (hε' : 0 < ε') (v : Γ.V) (y : D.Y v) :
    rescale D ε' hε' (inV D v y) = inV (D.withWidth ε' hε') v y := by rfl

@[simp, grind =] theorem rescale_inE (ε' : ℝ) (hε' : 0 < ε') (e : Γ.E)
    (c : EdgeCylinder (D.Z e) D.ε) :
    rescale D ε' hε' (inE D e c) =
      inE (D.withWidth ε' hε') e (scaleCylinder D.ε_pos hε' c) := by rfl

@[simp, grind =] theorem rescale_self (p : TreeOfSpaces D) :
    rescale D D.ε D.ε_pos p = p := by
  induction p using ind with
  | hV _ _ => rfl
  | hE _ _ => simp only [rescale_inE, scaleCylinder_self]

@[simp, grind =] theorem rescale_comp (ε' ε'' : ℝ) (hε' : 0 < ε') (hε'' : 0 < ε'')
    (p : TreeOfSpaces D) :
    rescale (D.withWidth ε' hε') ε'' hε'' (rescale D ε' hε' p) = rescale D ε'' hε'' p := by
  induction p using ind with
  | hV _ _ => rfl
  | hE _ _ => simp only [rescale_inE, scaleCylinder_comp]

/-- Upper bilipschitz bound for `rescale D ε' hε'`. -/
theorem dist_rescale_le (ε' : ℝ) (hε' : 0 < ε') (p q : TreeOfSpaces D) :
    dist (rescale D ε' hε' p) (rescale D ε' hε' q) ≤ max 1 (ε' / D.ε) * dist p q := by
  refine dist_map_le_mul D (le_trans zero_le_one (le_max_left 1 _)) (fun v y₁ y₂ ↦ ?_)
    (fun e c₁ c₂ ↦ ?_) p q
  · simp only [rescale_inV]
    exact (dist_inV_le (D.withWidth ε' hε') v y₁ y₂).trans
      (le_mul_of_one_le_left dist_nonneg (le_max_left 1 _))
  · simp only [rescale_inE]
    exact (dist_inE_le (D.withWidth ε' hε') e _ _).trans (dist_scaleCylinder_le D.ε_pos hε' c₁ c₂)

/-- Lower bilipschitz bound for `rescale D ε' hε'`. -/
theorem min_mul_dist_le_dist_rescale (ε' : ℝ) (hε' : 0 < ε') (p q : TreeOfSpaces D) :
    min 1 (ε' / D.ε) * dist p q ≤ dist (rescale D ε' hε' p) (rescale D ε' hε' q) := by
  have hinv := dist_rescale_le (D.withWidth ε' hε') D.ε D.ε_pos
    (rescale D ε' hε' p) (rescale D ε' hε' q)
  rw [rescale_comp, rescale_comp, rescale_self, rescale_self] at hinv
  change dist p q ≤ max 1 (D.ε / ε') * dist (rescale D ε' hε' p) (rescale D ε' hε' q) at hinv
  have hpos : 0 < min 1 (ε' / D.ε) := lt_min zero_lt_one (div_pos hε' D.ε_pos)
  have hrec : max 1 (D.ε / ε') = (min 1 (ε' / D.ε))⁻¹ := by
    by_cases hle : ε' ≤ D.ε
    · rw [min_eq_right ((div_le_one D.ε_pos).2 hle), max_eq_right ((one_le_div hε').2 hle), inv_div]
    · push Not at hle
      rw [min_eq_left ((one_le_div D.ε_pos).2 hle.le), max_eq_left ((div_le_one hε').2 hle.le),
        inv_one]
  rw [hrec] at hinv
  rw [mul_comm]; exact (le_inv_mul_iff₀' hpos).1 hinv

/-- Canonical bilipschitz homeomorphism $I_{\varepsilon, \varepsilon'} : X(\mathcal{D}) \simeq_t
X(\mathcal{D}(\varepsilon'))$. -/
noncomputable def rescaleHomeomorph (ε' : ℝ) (hε' : 0 < ε') :
    TreeOfSpaces D ≃ₜ TreeOfSpaces (D.withWidth ε' hε') where
  toFun := rescale D ε' hε'
  invFun := rescale (D.withWidth ε' hε') D.ε D.ε_pos
  left_inv p := (rescale_comp D ε' D.ε hε' D.ε_pos p).trans (rescale_self D p)
  right_inv q := (rescale_comp (D.withWidth ε' hε') D.ε ε' D.ε_pos hε' q).trans
    (rescale_self (D.withWidth ε' hε') q)
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max 1 (ε' / D.ε))) fun p q ↦ by
      rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left 1 _))]
      exact dist_rescale_le D ε' hε' p q).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max 1 (D.ε / ε'))) fun p q ↦ by
      rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left 1 _))]
      exact dist_rescale_le (D.withWidth ε' hε') D.ε D.ε_pos p q).continuous

@[simp, grind =] theorem rescaleHomeomorph_apply (ε' : ℝ) (hε' : 0 < ε') (p : TreeOfSpaces D) :
    rescaleHomeomorph D ε' hε' p = rescale D ε' hε' p := by rfl

@[simp, grind =] theorem rescaleHomeomorph_symm_apply (ε' : ℝ) (hε' : 0 < ε')
    (q : TreeOfSpaces (D.withWidth ε' hε')) :
    (rescaleHomeomorph D ε' hε').symm q = rescale (D.withWidth ε' hε') D.ε D.ε_pos q := by rfl

/-- Upper rescaling bound on minimal displacement `IsometryEquiv.translationLength` for isometries
intertwined by `rescale D ε' hε'`. -/
theorem translationLength_intertwined_rescale_le [Nonempty (TreeOfSpaces D)] (ε' : ℝ) (hε' : 0 < ε')
    (T : TreeOfSpaces D ≃ᵢ TreeOfSpaces D)
    (T' : TreeOfSpaces (D.withWidth ε' hε') ≃ᵢ TreeOfSpaces (D.withWidth ε' hε'))
    (hinter : ∀ p : TreeOfSpaces D, rescale D ε' hε' (T p) = T' (rescale D ε' hε' p)) :
    T'.translationLength ≤ max 1 (ε' / D.ε) * T.translationLength := by
  have : Nonempty (TreeOfSpaces (D.withWidth ε' hε')) :=
    ⟨rescale D ε' hε' (Classical.arbitrary _)⟩
  have hM : 0 < max 1 (ε' / D.ε) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [← div_le_iff₀' hM]
  refine IsometryEquiv.le_translationLength fun p ↦ (div_le_iff₀' hM).2 ?_
  calc T'.translationLength
      ≤ dist (rescale D ε' hε' p) (T' (rescale D ε' hε' p)) := T'.translationLength_le_dist _
    _ = dist (rescale D ε' hε' p) (rescale D ε' hε' (T p)) := by rw [← hinter p]
    _ ≤ max 1 (ε' / D.ε) * dist p (T p) := dist_rescale_le D ε' hε' p (T p)

/-- Lower rescaling bound on minimal displacement `IsometryEquiv.translationLength` for isometries
intertwined by `rescale D ε' hε'`. -/
theorem min_mul_translationLength_le_intertwined_rescale [Nonempty (TreeOfSpaces D)]
    (ε' : ℝ) (hε' : 0 < ε') (T : TreeOfSpaces D ≃ᵢ TreeOfSpaces D)
    (T' : TreeOfSpaces (D.withWidth ε' hε') ≃ᵢ TreeOfSpaces (D.withWidth ε' hε'))
    (hinter : ∀ p : TreeOfSpaces D, rescale D ε' hε' (T p) = T' (rescale D ε' hε' p)) :
    min 1 (ε' / D.ε) * T.translationLength ≤ T'.translationLength := by
  have : Nonempty (TreeOfSpaces (D.withWidth ε' hε')) :=
    ⟨rescale D ε' hε' (Classical.arbitrary _)⟩
  have hinv := translationLength_intertwined_rescale_le (D.withWidth ε' hε') D.ε D.ε_pos T' T
    (fun q ↦ by
      obtain ⟨p, rfl⟩ := (rescaleHomeomorph D ε' hε').surjective q
      change rescale (D.withWidth ε' hε') D.ε D.ε_pos (T' (rescale D ε' hε' p)) =
        T (rescale (D.withWidth ε' hε') D.ε D.ε_pos (rescale D ε' hε' p))
      rw [← hinter p, rescale_comp, rescale_comp, rescale_self, rescale_self])
  change T.translationLength ≤ max 1 (D.ε / ε') * T'.translationLength at hinv
  have hpos : 0 < min 1 (ε' / D.ε) := lt_min zero_lt_one (div_pos hε' D.ε_pos)
  have hprod : min 1 (ε' / D.ε) * max 1 (D.ε / ε') = 1 := by
    by_cases hle : ε' ≤ D.ε
    · rw [min_eq_right ((div_le_one D.ε_pos).2 hle), max_eq_right ((one_le_div hε').2 hle),
        div_mul_div_cancel₀ D.ε_pos.ne', div_self hε'.ne']
    · push Not at hle
      rw [min_eq_left ((one_le_div D.ε_pos).2 hle.le), max_eq_left ((div_le_one hε').2 hle.le),
        mul_one]
  calc min 1 (ε' / D.ε) * T.translationLength
      ≤ min 1 (ε' / D.ε) * (max 1 (D.ε / ε') * T'.translationLength) :=
        mul_le_mul_of_nonneg_left hinv hpos.le
    _ = (min 1 (ε' / D.ε) * max 1 (D.ε / ε')) * T'.translationLength := (mul_assoc _ _ _).symm
    _ = 1 * T'.translationLength := by rw [hprod]
    _ = T'.translationLength := one_mul _

end Rescaling
end TreeOfSpaces

/-! ### 3. Metric Local Finiteness, Properness, and Equivariant Coset Criterion -/

namespace TreeOfSpacesDiagram

/-- A tree-of-spaces diagram `D` is **metrically locally finite** if at every vertex `v`, every
basepoint `y : D.Y v`, and every radius `R : ℝ`, only finitely many outgoing darts `e` from `v` have
attaching image meeting the closed ball `closedBall y R`. -/
def IsMetricallyLocallyFinite {Γ : TauCeti.SerreGraph.{u, v}}
    (D : TreeOfSpacesDiagram.{u, v, w} Γ) : Prop :=
  ∀ (v : Γ.V) (y : D.Y v) (R : ℝ),
    {e : Γ.E | ∃ (h : Γ.src e = v) (z : D.Z e), dist (h ▸ D.attach e z) y ≤ R}.Finite

theorem isMetricallyLocallyFinite_def {Γ : TauCeti.SerreGraph.{u, v}}
    (D : TreeOfSpacesDiagram.{u, v, w} Γ) :
    D.IsMetricallyLocallyFinite = ∀ (v : Γ.V) (y : D.Y v) (R : ℝ),
      {e : Γ.E | ∃ (h : Γ.src e = v) (z : D.Z e), dist (h ▸ D.attach e z) y ≤ R}.Finite := by rfl

@[grind =] theorem isMetricallyLocallyFinite_iff {Γ : TauCeti.SerreGraph.{u, v}}
    {D : TreeOfSpacesDiagram.{u, v, w} Γ} :
    D.IsMetricallyLocallyFinite ↔ ∀ (v : Γ.V) (y : D.Y v) (R : ℝ),
      {e : Γ.E | ∃ (h : Γ.src e = v) (z : D.Z e), dist (h ▸ D.attach e z) y ≤ R}.Finite := Iff.rfl

/-- Every diagram over a combinatorially locally finite Serre tree is metrically locally finite. -/
theorem isMetricallyLocallyFinite_of_locallyFinite {Γ : TauCeti.SerreGraph.{u, v}}
    (D : TreeOfSpacesDiagram.{u, v, w} Γ) (hlf : ∀ v : Γ.V, {e : Γ.E | Γ.src e = v}.Finite) :
    D.IsMetricallyLocallyFinite := fun v _ _ ↦
  (hlf v).subset fun _ ⟨h, _, _⟩ ↦ h

end TreeOfSpacesDiagram

/-- **Equivariant coset local finiteness.** Let `B` act properly discontinuously and by isometries
on a proper metric space `Y`, let `H ≤ B` act cocompactly on `Z` (`H · K = Z` for compact `K ⊆ Z`),
and let `ι : Z → Y` be a continuous `H`-equivariant map. Then for every `y₀ : Y` and `R : ℝ`, only
finitely many left cosets `bH ∈ B ⧸ H` satisfy `∃ z : Z, dist (b • ι z) y₀ ≤ R`. -/
theorem finite_cosets_meeting_closedBall {B Y Z : Type*} [Group B] [PseudoMetricSpace Y]
    [ProperSpace Y] [TopologicalSpace Z] [MulAction B Y]
    [ProperlyDiscontinuousSMul B Y] (H : Subgroup B) [MulAction H Z]
    {K : Set Z} (hK : IsCompact K) (hcocmp : ∀ z : Z, ∃ h : H, h • z ∈ K)
    {ι : Z → Y} (hι_cont : Continuous ι) (hι_equiv : ∀ (h : H) (z : Z), ι (h • z) = (h : B) • ι z)
    (y₀ : Y) (R : ℝ) :
    {q : B ⧸ H | ∃ (b : B) (z : Z), (b : B ⧸ H) = q ∧ dist (b • ι z) y₀ ≤ R}.Finite := by
  have hK' : IsCompact (ι '' K) := hK.image hι_cont
  have hB_ball : IsCompact (closedBall y₀ R) := isCompact_closedBall y₀ R
  have hS_fin : {g : B | ((g • ·) '' (ι '' K) ∩ closedBall y₀ R).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK' hB_ball
  refine (hS_fin.image (fun g : B ↦ (g : B ⧸ H))).subset ?_
  rintro _ ⟨b, z, rfl, hdist⟩
  obtain ⟨h, hhz⟩ := hcocmp z
  refine ⟨b * (h : B)⁻¹, ?_, QuotientGroup.eq.2 (by simp [h.2])⟩
  refine ⟨b • ι z, ⟨ι (h • z), ⟨h • z, hhz, rfl⟩, ?_⟩, hdist⟩
  dsimp only
  rw [hι_equiv h z, mul_smul, inv_smul_smul]

namespace TreeOfSpaces

section Properness
local instance instProperSpaceEdgeCylinder {Z : Type w} [PseudoMetricSpace Z] [ProperSpace Z]
    (ε : ℝ) : ProperSpace (EdgeCylinder Z ε) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : CompactSpace (Icc (0 : ℝ) ε) := isCompact_iff_compactSpace.1 isCompact_Icc
  have : ProperSpace (Icc (0 : ℝ) ε) := ⟨fun _ _ ↦ isClosed_closedBall.isCompact⟩
  exact PaperLib.WithLp.instProdProperSpace 2

variable {Γ : TauCeti.SerreGraph.{u, v}} (D : TreeOfSpacesDiagram.{u, v, w} Γ)

private lemma leaf_seam_decomp [∀ e : Γ.E, ProperSpace (D.Z e)] {v₀ : Γ.V} {e : Γ.E}
    {p' : Γ.Path v₀ (Γ.src e)}
    (hp : TauCeti.SerreGraph.Path.IsReduced Γ
      (p'.cons (⟨e, rfl, rfl⟩ : Quiver.Hom (Γ.src e) (Γ.tgt e))))
    (x₀ : D.Y v₀) (y : D.Y (Γ.tgt e)) :
    ∃ z₁ z₂ : D.Z e,
      dist (inV D v₀ x₀) (inV D (Γ.src e) (D.attach e z₁)) +
        dist (sliceZero D.ε D.ε_pos.le z₁) (sliceTop D.ε D.ε_pos.le z₂) +
        dist (D.attach (Γ.rev e) (D.revEquiv e z₂)) y =
      dist (inV D v₀ x₀) (inV D (Γ.tgt e) y) := by
  let f : Quiver.Hom (Γ.src e) (Γ.tgt e) := ⟨e, rfl, rfl⟩
  obtain ⟨he, herase⟩ := IsTree.isLeafDart_cons_reducedPath D.isTree hp
  have hconvF : Γ.IsConvex (TauCeti.SerreGraph.Path.vertexSet Γ (p'.cons f)) :=
    D.isTree.eq_reducedPath_of_isReduced hp ▸ D.isTree.isConvex_vertexSet v₀ (Γ.tgt e)
  have hv₀_erase : v₀ ∈ TauCeti.SerreGraph.Path.vertexSet Γ (p'.cons f) \ {Γ.tgt e} := by
    rw [herase]; exact TauCeti.SerreGraph.Path.start_mem_vertexSet p'
  let D' := D.restrict he.erase_nonempty he.isConvex_erase
  let u_src := subV Γ (TauCeti.SerreGraph.Path.vertexSet Γ (p'.cons f) \ {Γ.tgt e})
    (Γ.src e) he.src_mem_erase
  let i₀ : D.Z e → TreeOfSpaces D' := inV D' u_src ∘ D.attach e
  let hi₀ := leafHi₀ D he (isometry_inV D' u_src)
  let hj₀ := leafHj₀ D e
  let i₁ : D.Z e → MetricGlue hi₀ hj₀ :=
    MetricGlue.inr hi₀ hj₀ ∘ sliceTop D.ε D.ε_pos.le
  let hi₁ := leafHi₁ D he (isometry_inV D' u_src)
  let j₁ : D.Z e → D.Y (Γ.src (Γ.rev e)) := D.attach (Γ.rev e) ∘ D.revEquiv e
  let hj₁ := leafHj₁ D e
  let x₀' : TreeOfSpaces D' := inV D' (subV Γ _ v₀ hv₀_erase) x₀
  let y_rev : D.Y (Γ.src (Γ.rev e)) := y
  obtain ⟨z₂, hz₂⟩ := MetricGlue.exists_seamMinimizer_of_properSpace hi₁ hj₁
    (MetricGlue.inl hi₀ hj₀ x₀') y_rev
  obtain ⟨z₁, hz₁⟩ := MetricGlue.exists_seamMinimizer_of_properSpace hi₀ hj₀ x₀'
    (sliceTop D.ε D.ε_pos.le z₂)
  refine ⟨z₁, z₂, ?_⟩
  have h1 : dist (MetricGlue.inl hi₀ hj₀ x₀') (i₁ z₂) =
      dist x₀' (i₀ z₁) + dist (sliceZero D.ε D.ε_pos.le z₁) (sliceTop D.ε D.ε_pos.le z₂) := by
    change dist (MetricGlue.inl hi₀ hj₀ x₀')
      (MetricGlue.inr hi₀ hj₀ (sliceTop D.ε D.ε_pos.le z₂)) = _
    rw [MetricGlue.dist_inl_inr, ← hz₁]
  have h2 :
      dist
        (MetricGlue.inl hi₁ hj₁ (MetricGlue.inl hi₀ hj₀ x₀'))
      (MetricGlue.inr hi₁ hj₁ y_rev) = dist x₀' (i₀ z₁) +
        dist (sliceZero D.ε D.ε_pos.le z₁) (sliceTop D.ε D.ε_pos.le z₂) + dist (j₁ z₂) y_rev := by
    rw [MetricGlue.dist_inl_inr, ← hz₂, h1, add_assoc]
  have hiso := (isometry_restrictIncl D he.nonempty hconvF).comp
    (leafPeelIsometryEquiv D hconvF he).isometry
  have hlhs : dist (inV D v₀ x₀) (inV D (Γ.src e) (D.attach e z₁)) = dist x₀' (i₀ z₁) := by
    have hh := (isometry_restrictIncl D he.erase_nonempty he.isConvex_erase).dist_eq x₀' (i₀ z₁)
    dsimp only [x₀', i₀, Function.comp_apply] at hh
    rw [restrictIncl_inV, restrictIncl_inV] at hh; exact hh
  have hrhs : dist (inV D v₀ x₀) (inV D (Γ.tgt e) y) =
      dist
        (MetricGlue.inl hi₁ hj₁ (MetricGlue.inl hi₀ hj₀ x₀'))
        (MetricGlue.inr hi₁ hj₁ y_rev) := by
    have hh := hiso.dist_eq
      (MetricGlue.inl hi₁ hj₁ (MetricGlue.inl hi₀ hj₀ x₀'))
      (MetricGlue.inr hi₁ hj₁ y_rev)
    dsimp only [Function.comp_apply] at hh
    rw [leafPeelIsometryEquiv_inl_inl, leafPeelIsometryEquiv_inr, restrictIncl_subRestrictIncl,
      restrictIncl_inV, restrictIncl_inV] at hh
    exact hh
  rw [hlhs, hrhs, h2]; rfl

private lemma exists_finite_ball_cover_vertices [∀ e : Γ.E, ProperSpace (D.Z e)]
    (hmlf : D.IsMetricallyLocallyFinite) (v₀ : Γ.V) (x₀ : D.Y v₀) (R : ℝ) :
    ∀ n : ℕ, ∃ B : Finset (Σ v : Γ.V, D.Y v × ℝ),
      ∀ (v : Γ.V) (y : D.Y v), Γ.dist v₀ v ≤ n → dist (inV D v₀ x₀) (inV D v y) ≤ R →
        ∃ b ∈ B, inV D v y ∈ inV D b.1 '' closedBall b.2.1 b.2.2 := by
  classical
  intro n; induction n with
  | zero =>
    refine ⟨{⟨v₀, (x₀, R)⟩}, fun v y hdist hR ↦ ?_⟩
    have hv : v₀ = v :=
      (Γ.dist_eq_zero_iff (D.isTree.nonempty_path v₀ v)).1 (Nat.eq_zero_of_le_zero hdist)
    subst hv
    refine ⟨⟨v₀, (x₀, R)⟩, Finset.mem_singleton_self _, y, ?_, rfl⟩
    rw [mem_closedBall, dist_comm, ← dist_inV_inV D v₀ x₀ y]; exact hR
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    let outSet (b : Σ v : Γ.V, D.Y v × ℝ) : Set Γ.E :=
      {d : Γ.E | ∃ (h : Γ.src d = b.1) (z : D.Z d), dist (h ▸ D.attach d z) b.2.1 ≤ b.2.2}
    have hout_fin : ∀ b, (outSet b).Finite := fun b ↦ hmlf b.1 b.2.1 b.2.2
    let step (b : Σ v : Γ.V, D.Y v × ℝ) : Finset (Σ v : Γ.V, D.Y v × ℝ) :=
      (hout_fin b).toFinset.image fun d ↦
        if hd : d ∈ outSet b then
          ⟨Γ.tgt d, (D.attach (Γ.rev d) (D.revEquiv d hd.choose_spec.choose),
            2 * R + 2 * b.2.2)⟩
        else b
    refine ⟨B ∪ B.biUnion step, fun v y hdist hR ↦ ?_⟩
    rcases Nat.of_le_succ hdist with hle | heq
    · obtain ⟨b, hb, hmem⟩ := hB v y hle hR
      exact ⟨b, Finset.mem_union_left _ hb, hmem⟩
    · set p := D.isTree.reducedPath v₀ v
      have hp_red : TauCeti.SerreGraph.Path.IsReduced Γ p := D.isTree.reducedPath_isReduced v₀ v
      have hplen : p.length = n + 1 := (D.isTree.length_reducedPath_eq_dist v₀ v).trans heq
      cases hp_eq : p with
      | nil => simp [hp_eq] at hplen
      | @cons u _ p' f =>
        rcases f with ⟨e, hse, hte⟩; subst hse; subst hte
        rw [hp_eq, Quiver.Path.length_cons, Nat.add_right_cancel_iff] at hplen
        have hp'_red : TauCeti.SerreGraph.Path.IsReduced Γ p' := (hp_eq ▸ hp_red).of_cons Γ
        have hu_dist : Γ.dist v₀ (Γ.src e) ≤ n :=
          (D.isTree.isAcyclic.dist_eq_length hp'_red).trans_le hplen.le
        obtain ⟨z₁, z₂, hdecomp⟩ := leaf_seam_decomp D (hp_eq ▸ hp_red) x₀ y
        have hcyl_ge : dist z₁ z₂ ≤
            dist (sliceZero D.ε D.ε_pos.le z₁) (sliceTop D.ε D.ε_pos.le z₂) := by
          rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (dist_nonneg (x := sliceZero _ _ z₁)),
            dist_edgeCylinder_sq]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        have hu_R : dist (inV D v₀ x₀) (inV D (Γ.src e) (D.attach e z₁)) ≤ R := by
          linarith [dist_nonneg (x := sliceZero D.ε D.ε_pos.le z₁)
            (y := sliceTop D.ε D.ε_pos.le z₂),
            dist_nonneg (x := D.attach (Γ.rev e) (D.revEquiv e z₂)) (y := y)]
        have hz₁₂_R : dist z₁ z₂ ≤ R := by
          linarith [dist_nonneg (x := inV D v₀ x₀) (y := inV D (Γ.src e) (D.attach e z₁)),
            dist_nonneg (x := D.attach (Γ.rev e) (D.revEquiv e z₂)) (y := y)]
        have hy_R : dist (D.attach (Γ.rev e) (D.revEquiv e z₂)) y ≤ R := by
          linarith [dist_nonneg (x := inV D v₀ x₀) (y := inV D (Γ.src e) (D.attach e z₁)),
            dist_nonneg (x := sliceZero D.ε D.ε_pos.le z₁) (y := sliceTop D.ε D.ε_pos.le z₂)]
        obtain ⟨⟨ub, yb, rb⟩, hbB, y', hy'_ball, hy'_eq⟩ :=
          hB (Γ.src e) (D.attach e z₁) hu_dist hu_R
        have hub_eq : ub = Γ.src e := (Sigma.mk.inj_iff.1 ((inV_eq_inV_iff D).1 hy'_eq)).1
        subst hub_eq
        have hy'_eq' : y' = D.attach e z₁ :=
          eq_of_heq (Sigma.mk.inj_iff.1 ((inV_eq_inV_iff D).1 hy'_eq)).2
        subst hy'_eq'
        let b₀ : Σ x : Γ.V, D.Y x × ℝ := ⟨Γ.src e, (yb, rb)⟩
        have hd_mem : e ∈ outSet b₀ := ⟨rfl, z₁, mem_closedBall.1 hy'_ball⟩
        let z₀ : D.Z e := hd_mem.choose_spec.choose
        have hz₀_dist : dist (D.attach e z₀) yb ≤ rb := by
          have hh := hd_mem.choose_spec.choose_spec
          have hproof : hd_mem.choose = rfl := Subsingleton.elim _ _
          rwa [hproof] at hh
        have hz₁₀ : dist z₁ z₀ ≤ 2 * rb := by
          rw [← (D.isometry_attach e).dist_eq z₁ z₀]
          linarith [mem_closedBall.1 hy'_ball,
            dist_triangle_right (D.attach e z₁) (D.attach e z₀) yb]
        have hz₂₀ : dist z₂ z₀ ≤ R + 2 * rb := by linarith [dist_triangle z₂ z₁ z₀, dist_comm z₁ z₂]
        let b_next : Σ x : Γ.V, D.Y x × ℝ :=
          ⟨Γ.tgt e, (D.attach (Γ.rev e) (D.revEquiv e z₀), 2 * R + 2 * rb)⟩
        have hb_step : b_next ∈ step b₀ :=
          Finset.mem_image.2 ⟨e, (hout_fin b₀).mem_toFinset.2 hd_mem, dite_eq_left hd_mem⟩
        refine ⟨b_next, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b₀, hbB, hb_step⟩),
          y, mem_closedBall.2 ?_, rfl⟩
        let y₂ : D.Y (Γ.tgt e) := D.attach (Γ.rev e) (D.revEquiv e z₂)
        let y₀' : D.Y (Γ.tgt e) := D.attach (Γ.rev e) (D.revEquiv e z₀)
        have hiso_end : dist y₂ y₀' = dist z₂ z₀ :=
          ((D.isometry_attach (Γ.rev e)).comp (D.revEquiv e).isometry).dist_eq z₂ z₀
        have hy_R' : dist y₂ y ≤ R := hy_R
        have htri := dist_triangle y y₂ y₀'
        rw [dist_comm y y₂, hiso_end] at htri
        change dist y y₀' ≤ 2 * R + 2 * rb; linarith

/-- **Properness of metrically locally finite trees of proper spaces.** If every `D.Y v` and
every `D.Z e` is a proper metric space and `D.IsMetricallyLocallyFinite` holds, then
`TreeOfSpaces D` is a proper metric space. -/
theorem properSpace [∀ v : Γ.V, ProperSpace (D.Y v)] [∀ e : Γ.E, ProperSpace (D.Z e)]
    (hmlf : D.IsMetricallyLocallyFinite) : ProperSpace (TreeOfSpaces D) where
  isCompact_closedBall p₀ r₀ := by
    classical
    obtain ⟨v₀, ⟨x₀⟩⟩ : ∃ v₀ : Γ.V, Nonempty (D.Y v₀) := by
      induction p₀ using ind with
      | hV v y => exact ⟨v, ⟨y⟩⟩
      | hE e c => exact ⟨Γ.src e, ⟨D.attach e c.fst⟩⟩
    let R : ℝ := max r₀ 0 + dist p₀ (inV D v₀ x₀)
    set N := ⌊(R + D.ε) / D.ε⌋₊
    obtain ⟨B, hB⟩ := exists_finite_ball_cover_vertices D hmlf v₀ x₀ (R + D.ε) N
    let outSet (b : Σ v : Γ.V, D.Y v × ℝ) : Set Γ.E :=
      {d : Γ.E | ∃ (h : Γ.src d = b.1) (z : D.Z d), dist (h ▸ D.attach d z) b.2.1 ≤ b.2.2}
    have hout_fin : ∀ b, (outSet b).Finite := fun b ↦ hmlf b.1 b.2.1 b.2.2
    let KV : Set (TreeOfSpaces D) := ⋃ b ∈ B, inV D b.1 '' closedBall b.2.1 b.2.2
    let KE (b : Σ v : Γ.V, D.Y v × ℝ) : Set (TreeOfSpaces D) :=
      ⋃ d ∈ (hout_fin b).toFinset,
        if hd : d ∈ outSet b then
          inE D d '' closedBall (sliceZero D.ε D.ε_pos.le hd.choose_spec.choose)
            (2 * b.2.2 + D.ε)
        else ∅
    have hKV_comp : IsCompact KV := B.isCompact_biUnion fun b _ ↦
      (isCompact_closedBall b.2.1 b.2.2).image (isometry_inV D b.1).continuous
    have hKE_comp : IsCompact (⋃ b ∈ B, KE b) := B.isCompact_biUnion fun b _ ↦
      (hout_fin b).toFinset.isCompact_biUnion fun d _ ↦ by
        by_cases hd : d ∈ outSet b
        · rw [dite_eq_left hd]
          exact (isCompact_closedBall _ _).image (isometry_inE D d).continuous
        · rw [dite_eq_right hd]; exact isCompact_empty
    refine (hKV_comp.union hKE_comp).of_isClosed_subset isClosed_closedBall fun q hq ↦ ?_
    have hqR : dist (inV D v₀ x₀) q ≤ R := by
      rw [mem_closedBall, dist_comm] at hq
      have htri := dist_triangle (inV D v₀ x₀) p₀ q
      rw [dist_comm (inV D v₀ x₀) p₀] at htri
      dsimp only [R]; linarith [le_max_left r₀ 0]
    induction q using ind with
    | hV v y =>
      have hqR' : dist (inV D v₀ x₀) (inV D v y) ≤ R + D.ε := by linarith [D.ε_pos]
      have hv_le : Γ.dist v₀ v ≤ N := Nat.le_floor <| (le_div_iff₀ D.ε_pos).2 <|
        (dist_inV_ge_tree_dist D v₀ v x₀ y).trans hqR'
      obtain ⟨b, hbB, hmem⟩ := hB v y hv_le hqR'
      exact Or.inl (mem_biUnion hbB hmem)
    | hE e c =>
      have hc_zero : dist (inE D e (sliceZero D.ε D.ε_pos.le c.fst)) (inE D e c) ≤ D.ε := by
        rw [dist_inE_inE, ← Real.sqrt_sq dist_nonneg, dist_edgeCylinder_sq]
        simp only [sliceZero_fst, sliceZero_snd_coe, dist_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add, zero_sub, even_two, Even.neg_pow,
          Real.sqrt_sq c.snd.2.1]
        exact c.snd.2.2
      have hsrc_R : dist (inV D v₀ x₀) (inV D (Γ.src e) (D.attach e c.fst)) ≤ R + D.ε := by
        rw [← inE_sliceZero D e c.fst]
        linarith [dist_triangle (inV D v₀ x₀) (inE D e c)
          (inE D e (sliceZero D.ε D.ε_pos.le c.fst)), dist_comm (inE D e c)
          (inE D e (sliceZero D.ε D.ε_pos.le c.fst))]
      have hsrc_le : Γ.dist v₀ (Γ.src e) ≤ N := Nat.le_floor <| (le_div_iff₀ D.ε_pos).2 <|
        (dist_inV_ge_tree_dist D v₀ (Γ.src e) x₀ (D.attach e c.fst)).trans hsrc_R
      obtain ⟨⟨ub, yb, rb⟩, hbB, y', hy'_ball, hy'_eq⟩ :=
        hB (Γ.src e) (D.attach e c.fst) hsrc_le hsrc_R
      have hub_eq : ub = Γ.src e := (Sigma.mk.inj_iff.1 ((inV_eq_inV_iff D).1 hy'_eq)).1
      subst hub_eq
      have hy'_eq' : y' = D.attach e c.fst :=
        eq_of_heq (Sigma.mk.inj_iff.1 ((inV_eq_inV_iff D).1 hy'_eq)).2
      subst hy'_eq'
      let b₀ : Σ x : Γ.V, D.Y x × ℝ := ⟨Γ.src e, (yb, rb)⟩
      have he_mem : e ∈ outSet b₀ := ⟨rfl, c.fst, mem_closedBall.1 hy'_ball⟩
      let z₀ : D.Z e := he_mem.choose_spec.choose
      have hz₀_dist : dist (D.attach e z₀) yb ≤ rb := by
        have hh := he_mem.choose_spec.choose_spec
        have hproof : he_mem.choose = rfl := Subsingleton.elim _ _
        rwa [hproof] at hh
      have hcfst_z₀ : dist c.fst z₀ ≤ 2 * rb := by
        rw [← (D.isometry_attach e).dist_eq c.fst z₀]
        linarith [mem_closedBall.1 hy'_ball, dist_triangle_right (D.attach e c.fst)
          (D.attach e z₀) yb]
      refine Or.inr (mem_biUnion hbB (mem_biUnion ((hout_fin b₀).mem_toFinset.2 he_mem) ?_))
      rw [dite_eq_left he_mem]
      refine ⟨c, mem_closedBall.2 ?_, rfl⟩
      calc dist c (sliceZero D.ε D.ε_pos.le z₀)
          ≤ dist c (sliceZero D.ε D.ε_pos.le c.fst) +
              dist (sliceZero D.ε D.ε_pos.le c.fst) (sliceZero D.ε D.ε_pos.le z₀) :=
            dist_triangle _ _ _
        _ ≤ D.ε + 2 * rb := by
            rw [dist_comm c, ← dist_inE_inE D e (sliceZero _ _ c.fst) c,
              (isometry_sliceZero (Z := D.Z e) D.ε D.ε_pos.le).dist_eq c.fst z₀]
            linarith
        _ = 2 * rb + D.ε := add_comm _ _

end Properness

/-! ### 4. Completeness and the Bridson–Haefliger $\mathrm{CAT}(0)$ Theorem -/

section CompleteAndCATZero
variable {Γ : TauCeti.SerreGraph.{u, v}} (D : TreeOfSpacesDiagram.{u, v, w} Γ)

/-- $1$-Lipschitz coordinate projection $\psi_e : X(\mathcal{D}) \to \mathbb{R}$ onto the dart `e`,
mapping the `src e`-component to `0`, `inE D e (z, t)` to `t`, and the `tgt e`-component to `ε`. -/
noncomputable def edgeCoordProj (e : Γ.E) (p : TreeOfSpaces D) : ℝ :=
  (radialProj D (Γ.src e) p - radialProj D (Γ.tgt e) p + D.ε) / 2

theorem dist_edgeCoordProj_le (e : Γ.E) (p q : TreeOfSpaces D) :
    dist (edgeCoordProj D e p) (edgeCoordProj D e q) ≤ dist p q := by
  have h1 := dist_radialProj_le D (Γ.src e) p q
  have h2 := dist_radialProj_le D (Γ.tgt e) p q
  rw [Real.dist_eq] at h1 h2 ⊢
  dsimp only [edgeCoordProj]
  have heq : (radialProj D (Γ.src e) p - radialProj D (Γ.tgt e) p + D.ε) / 2 -
      (radialProj D (Γ.src e) q - radialProj D (Γ.tgt e) q + D.ε) / 2 =
      ((radialProj D (Γ.src e) p - radialProj D (Γ.src e) q) -
        (radialProj D (Γ.tgt e) p - radialProj D (Γ.tgt e) q)) / 2 := by ring
  rw [heq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith [abs_sub (radialProj D (Γ.src e) p - radialProj D (Γ.src e) q)
    (radialProj D (Γ.tgt e) p - radialProj D (Γ.tgt e) q)]

private lemma path_length_cast {V : Type*} [Quiver V] {a b b' : V} (h : b = b')
    (q : Quiver.Path a b) : (h ▸ q).length = q.length := by subst h; rfl

private lemma path_eq_nil_or_cons {V : Type*} [Quiver V] {a b : V} (q : Quiver.Path a b) :
    (∃ h : a = b, q = Eq.rec (motive := fun x _ ↦ Quiver.Path a x) Quiver.Path.nil h ∧
      q.length = 0) ∨ ∃ (w : V) (q' : Quiver.Path a w) (g : w ⟶ b), q = q'.cons g := by
  cases q with
  | nil => exact Or.inl ⟨rfl, rfl, rfl⟩
  | cons q' g => exact Or.inr ⟨_, q', g, rfl⟩

private lemma isReduced_cast_nil_cons {a b c : Γ.V} (h : a = b) (f : b ⟶ c) :
    TauCeti.SerreGraph.Path.IsReduced Γ
      ((Eq.rec (motive := fun x _ ↦ Γ.Path a x) Quiver.Path.nil h).cons f) := by
  subst h; exact TauCeti.SerreGraph.Path.isReduced_toPath Γ f

private lemma not_opposite_sides (hT : Γ.IsTree) {e d : Γ.E} (hne : d ≠ e)
    (ha1 : Γ.dist (Γ.tgt e) (Γ.src d) = Γ.dist (Γ.src e) (Γ.src d) + 1)
    (hb2 : Γ.dist (Γ.src e) (Γ.tgt d) = Γ.dist (Γ.tgt e) (Γ.tgt d) + 1) : False := by
  let x := Γ.dist (Γ.src e) (Γ.src d)
  let y := Γ.dist (Γ.tgt e) (Γ.tgt d)
  have hd_a := IsTree.dist_tgt_or_src_eq_add_one hT (Γ.src e) d
  have hd_b := IsTree.dist_tgt_or_src_eq_add_one hT (Γ.tgt e) d
  have hxy : x = y := by rcases hd_a with h1 | h2 <;> rcases hd_b with h3 | h4 <;> omega
  let p := hT.reducedPath (Γ.src e) (Γ.src d)
  have hp_red : TauCeti.SerreGraph.Path.IsReduced Γ p :=
    hT.reducedPath_isReduced (Γ.src e) (Γ.src d)
  have hp_len : p.length = x := hT.length_reducedPath_eq_dist (Γ.src e) (Γ.src d)
  let fd : Quiver.Hom (Γ.src d) (Γ.tgt d) := ⟨d, rfl, rfl⟩
  have hpd_red : TauCeti.SerreGraph.Path.IsReduced Γ (p.cons fd) := by
    rcases path_eq_nil_or_cons p with ⟨hse, hp_nil, _⟩ | ⟨w, p₀, g, hp_eq⟩
    · rw [hp_nil]; exact isReduced_cast_nil_cons hse fd
    · rw [hp_eq]
      refine (TauCeti.SerreGraph.Path.isReduced_cons_cons Γ p₀ g fd).2
        ⟨hp_eq ▸ hp_red, fun hrev ↦ ?_⟩
      have hlen₀ : p₀.length + 1 = x := by rw [← hp_len, hp_eq, Quiver.Path.length_cons]
      have hw : w = Γ.tgt d := by change w = Γ.tgt fd.1; rw [hrev, Γ.tgt_rev, g.2.1]
      have hd_le : Γ.dist (Γ.src e) (Γ.tgt d) ≤ p₀.length :=
        path_length_cast hw p₀ ▸ Γ.dist_le_length (hw ▸ p₀)
      omega
  let s := hT.reducedPath (Γ.tgt e) (Γ.tgt d)
  have hs_red : TauCeti.SerreGraph.Path.IsReduced Γ s :=
    hT.reducedPath_isReduced (Γ.tgt e) (Γ.tgt d)
  have hs_len : s.length = y := hT.length_reducedPath_eq_dist (Γ.tgt e) (Γ.tgt d)
  let fe : Quiver.Hom (Γ.src e) (Γ.tgt e) := ⟨e, rfl, rfl⟩
  have hes_red : TauCeti.SerreGraph.Path.IsReduced Γ (fe.toPath.comp s) := by
    have hno_start : ∀ {z : Γ.V} (q : Γ.Path (Γ.tgt e) z),
        TauCeti.SerreGraph.Path.IsReduced Γ q →
        (∀ (q' : Γ.Path (Γ.src e) z), q'.length + 1 ≠ q.length) →
        TauCeti.SerreGraph.Path.IsReduced Γ (fe.toPath.comp q) := by
      intro z q hq hno
      induction q with
      | nil => exact TauCeti.SerreGraph.Path.isReduced_toPath Γ fe
      | @cons u v q₀ g ih =>
        rw [Quiver.Path.comp_cons]
        cases q₀ with
        | nil =>
          rw [Quiver.Path.comp_nil]
          refine (TauCeti.SerreGraph.Path.isReduced_cons_cons Γ .nil fe g).2
            ⟨TauCeti.SerreGraph.Path.isReduced_toPath Γ fe, fun hrev ↦ ?_⟩
          have hv : v = Γ.src e := by rw [← g.2.2, hrev, Γ.tgt_rev, fe.2.1]
          exact hno (hv.symm ▸ .nil) (by rw [path_length_cast hv.symm .nil]; rfl)
        | cons q₁ g₁ =>
          rw [Quiver.Path.comp_cons]
          have h_ih := ih (hq.of_cons Γ) fun r hr ↦ hno (r.cons g) (by simp [hr])
          exact (TauCeti.SerreGraph.Path.isReduced_cons_cons Γ (fe.toPath.comp q₁) g₁ g).2
            ⟨h_ih, ((TauCeti.SerreGraph.Path.isReduced_cons_cons Γ q₁ g₁ g).1 hq).2⟩
    refine hno_start s hs_red fun q' hq' ↦ ?_
    have hd_le : Γ.dist (Γ.src e) (Γ.tgt d) ≤ q'.length := Γ.dist_le_length q'
    omega
  have heq_paths : p.cons fd = fe.toPath.comp s := hT.isAcyclic.eq_of_isReduced hpd_red hes_red
  rcases path_eq_nil_or_cons s with ⟨htgt, _, hs0⟩ | ⟨w, s', g, hs_eq⟩
  · have hy0 : y = 0 := hs_len.symm.trans hs0
    have hx0 : x = 0 := hxy.trans hy0
    have hsrc : Γ.src d = Γ.src e :=
      ((Γ.dist_eq_zero_iff (hT.nonempty_path _ _)).1 hx0).symm
    exact hne (IsTree.dart_eq_of_endpoints hT hsrc htgt.symm)
  · rw [hs_eq, Quiver.Path.comp_cons] at heq_paths
    have hw_eq : w = Γ.src d := (Quiver.Path.cons.inj heq_paths).1.symm
    have hs'_len : s'.length + 1 = y := by rw [← hs_len, hs_eq, Quiver.Path.length_cons]
    have hd_le : Γ.dist (Γ.tgt e) (Γ.src d) ≤ s'.length :=
      path_length_cast hw_eq s' ▸ Γ.dist_le_length (hw_eq ▸ s')
    omega

private lemma tree_dart_same_side_of_ne (hT : Γ.IsTree) (e d : Γ.E)
    (hne₁ : d ≠ e) (hne₂ : d ≠ Γ.rev e) :
    (Γ.dist (Γ.tgt e) (Γ.src d) = Γ.dist (Γ.src e) (Γ.src d) + 1 ∧
      Γ.dist (Γ.tgt e) (Γ.tgt d) = Γ.dist (Γ.src e) (Γ.tgt d) + 1) ∨
    (Γ.dist (Γ.src e) (Γ.src d) = Γ.dist (Γ.tgt e) (Γ.src d) + 1 ∧
      Γ.dist (Γ.src e) (Γ.tgt d) = Γ.dist (Γ.tgt e) (Γ.tgt d) + 1) := by
  have ha := IsTree.dist_tgt_or_src_eq_add_one hT (Γ.src d) e
  have hb := IsTree.dist_tgt_or_src_eq_add_one hT (Γ.tgt d) e
  simp only [Γ.dist_comm (Γ.src d), Γ.dist_comm (Γ.tgt d)] at ha hb
  rcases ha with ha1 | ha2
  · rcases hb with hb1 | hb2
    · exact Or.inl ⟨ha1, hb1⟩
    · exact (not_opposite_sides hT hne₁ ha1 hb2).elim
  · rcases hb with hb1 | hb2
    · refine (not_opposite_sides hT (e := Γ.rev e) hne₂ ?_ ?_).elim
      · simpa only [Γ.src_rev, Γ.tgt_rev] using ha2
      · simpa only [Γ.src_rev, Γ.tgt_rev] using hb1
    · exact Or.inr ⟨ha2, hb2⟩

@[simp, grind =] theorem edgeCoordProj_inE_self (e : Γ.E) (c : EdgeCylinder (D.Z e) D.ε) :
    edgeCoordProj D e (inE D e c) = (c.snd : ℝ) := by
  have hd_ab : Γ.dist (Γ.src e) (Γ.tgt e) = 1 :=
    D.isTree.isAcyclic.dist_eq_length (TauCeti.SerreGraph.Path.isReduced_toPath Γ (Γ.dart e))
  have hd_ba : Γ.dist (Γ.tgt e) (Γ.src e) = 1 := Γ.dist_comm _ _ ▸ hd_ab
  dsimp only [edgeCoordProj]
  rw [radialProj_inE, radialProj_inE, Γ.dist_self, Γ.dist_self, ite_eq_left (by omega),
    ite_eq_right (by omega)]
  push_cast; ring

theorem mem_range_inE_of_edgeCoordProj_mem_Ioo {e : Γ.E} {p : TreeOfSpaces D}
    (hp : edgeCoordProj D e p ∈ Ioo 0 D.ε) : p ∈ Set.range (inE D e) := by
  induction p using ind with
  | hV v y =>
    exfalso
    have hside := IsTree.dist_tgt_or_src_eq_add_one D.isTree v e
    rw [Γ.dist_comm v (Γ.tgt e), Γ.dist_comm v (Γ.src e)] at hside
    dsimp only [edgeCoordProj] at hp; rw [radialProj_inV, radialProj_inV] at hp
    rcases hside with h1 | h2
    · rw [h1] at hp; push_cast at hp; exact hp.1.ne' (by ring)
    · rw [h2] at hp; push_cast at hp; exact hp.2.ne (by ring)
  | hE d c =>
    by_cases hd₁ : d = e
    · subst hd₁; exact ⟨c, rfl⟩
    · by_cases hd₂ : d = Γ.rev e
      · subst hd₂
        refine ⟨flipCylinder (D.revEquiv e).symm c, ?_⟩
        rw [← inE_rev D e (flipCylinder (D.revEquiv e).symm c),
          flipCylinder_flipCylinder _ _ (D.revEquiv e).apply_symm_apply]
      · exfalso
        have hsame := tree_dart_same_side_of_ne D.isTree e d hd₁ hd₂
        have hd_a := IsTree.dist_tgt_or_src_eq_add_one D.isTree (Γ.src e) d
        dsimp only [edgeCoordProj] at hp; rw [radialProj_inE, radialProj_inE] at hp
        rcases hsame with ⟨hs1, ht1⟩ | ⟨hs2, ht2⟩ <;> rcases hd_a with ha1 | ha2
        · rw [ite_eq_left ha1, ite_eq_left (by omega), hs1] at hp
          push_cast at hp; exact hp.1.ne' (by ring)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ht1] at hp
          push_cast at hp; exact hp.1.ne' (by ring)
        · rw [ite_eq_left ha1, ite_eq_left (by omega), hs2] at hp
          push_cast at hp; exact hp.2.ne (by ring)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ht2] at hp
          push_cast at hp; exact hp.2.ne (by ring)

/-- **Completeness of `TreeOfSpaces D`.** Whenever every vertex space `D.Y v` and every edge fiber
`D.Z e` is complete, `TreeOfSpaces D` is a complete metric space. -/
theorem completeSpace [∀ v : Γ.V, CompleteSpace (D.Y v)] [∀ e : Γ.E, CompleteSpace (D.Z e)] :
    CompleteSpace (TreeOfSpaces D) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcomp_cyl : ∀ e : Γ.E, CompleteSpace (EdgeCylinder (D.Z e) D.ε) := fun e ↦ by
    have : CompleteSpace (Icc (0 : ℝ) D.ε) := isClosed_Icc.completeSpace_coe
    refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
    have hs₁ : CauchySeq (fun n ↦ (s n).fst) := Metric.cauchySeq_iff.2 fun r hr ↦ by
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hs r hr
      exact ⟨K, fun m hm n hn ↦ (WithLp.dist_fst_le (s m) (s n)).trans_lt (hK m hm n hn)⟩
    have hs₂ : CauchySeq (fun n ↦ (s n).snd) := Metric.cauchySeq_iff.2 fun r hr ↦ by
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hs r hr
      exact ⟨K, fun m hm n hn ↦ (WithLp.dist_snd_le (s m) (s n)).trans_lt (hK m hm n hn)⟩
    obtain ⟨z_lim, hz_lim⟩ := cauchySeq_tendsto_of_complete hs₁
    obtain ⟨t_lim, ht_lim⟩ := cauchySeq_tendsto_of_complete hs₂
    exact ⟨WithLp.toLp 2 (z_lim, t_lim),
      (WithLp.homeomorphProd 2 (D.Z e) (Icc (0 : ℝ) D.ε)).symm.continuous.tendsto _ |>.comp
        (hz_lim.prodMk_nhds ht_lim)⟩
  have htrap_edge : ∀ (e : Γ.E) (M : ℕ) (c : EdgeCylinder (D.Z e) D.ε) (δ : ℝ),
      u M = inE D e c → δ < (c.snd : ℝ) → (c.snd : ℝ) < D.ε - δ →
      (∀ m n, M ≤ m → M ≤ n → dist (u m) (u n) < δ) → ∃ x, Tendsto u atTop (𝓝 x) := by
    intro e M c δ huM hlo hhi htail
    have hmem : ∀ n ≥ M, ∃ c' : EdgeCylinder (D.Z e) D.ε, inE D e c' = u n := fun n hn ↦ by
      refine mem_range_inE_of_edgeCoordProj_mem_Ioo D ⟨?_, ?_⟩
      · have hlip := (dist_edgeCoordProj_le D e (u n) (u M)).trans_lt (htail n M hn le_rfl)
        rw [huM, edgeCoordProj_inE_self, Real.dist_eq] at hlip; linarith [(abs_lt.1 hlip).1]
      · have hlip := (dist_edgeCoordProj_le D e (u n) (u M)).trans_lt (htail n M hn le_rfl)
        rw [huM, edgeCoordProj_inE_self, Real.dist_eq] at hlip; linarith [(abs_lt.1 hlip).2]
    let cseq : ℕ → EdgeCylinder (D.Z e) D.ε := fun n ↦
      if hn : M ≤ n then (hmem n hn).choose else c
    have hc_eq : ∀ n ≥ M, inE D e (cseq n) = u n := fun n hn ↦ by
      simp only [cseq, hn, dite_true]; exact (hmem n hn).choose_spec
    have hc_cau : CauchySeq cseq := Metric.cauchySeq_iff.2 fun r hr ↦ by
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hu r hr
      refine ⟨max M K, fun a ha b hb ↦ ?_⟩
      rw [← dist_inE_inE D e, hc_eq a ((le_max_left _ _).trans ha),
        hc_eq b ((le_max_left _ _).trans hb)]
      exact hK a ((le_max_right _ _).trans ha) b ((le_max_right _ _).trans hb)
    have := hcomp_cyl e
    obtain ⟨c_lim, hc_lim⟩ := cauchySeq_tendsto_of_complete hc_cau
    exact ⟨inE D e c_lim, (((isometry_inE D e).continuous.tendsto c_lim).comp hc_lim).congr'
      (eventually_atTop.2 ⟨M, fun n hn ↦ hc_eq n hn⟩)⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (D.ε / 4) (by linarith [D.ε_pos])
  by_cases hmid : ∃ m ≥ N, ∃ (e : Γ.E) (c : EdgeCylinder (D.Z e) D.ε),
      u m = inE D e c ∧ D.ε / 4 < (c.snd : ℝ) ∧ (c.snd : ℝ) < 3 * D.ε / 4
  · obtain ⟨m, hmN, e, c, hum, hlo, hhi⟩ := hmid
    exact htrap_edge e m c (D.ε / 4) hum hlo (by linarith)
      (fun a b ha hb ↦ hN a (hmN.trans ha) b (hmN.trans hb))
  · push Not at hmid
    have hnear_pt : ∀ p : TreeOfSpaces D,
        (∀ (e : Γ.E) (c : EdgeCylinder (D.Z e) D.ε),
          p = inE D e c → D.ε / 4 < (c.snd : ℝ) → 3 * D.ε / 4 ≤ (c.snd : ℝ)) →
        ∃ (v : Γ.V) (y : D.Y v), dist p (inV D v y) ≤ D.ε / 4 := fun p hp_no ↦ by
      induction p using ind with
      | hV v y => exact ⟨v, y, by rw [dist_self]; linarith [D.ε_pos]⟩
      | hE e c =>
        have hor : (c.snd : ℝ) ≤ D.ε / 4 ∨ 3 * D.ε / 4 ≤ (c.snd : ℝ) := by
          by_contra! h; exact h.2.not_ge (hp_no e c rfl h.1)
        rcases hor with h0 | h1
        · refine ⟨Γ.src e, D.attach e c.fst, ?_⟩
          rw [← inE_sliceZero D e c.fst, dist_inE_inE, ← Real.sqrt_sq dist_nonneg,
            dist_edgeCylinder_sq]
          simp only [sliceZero_fst, sliceZero_snd_coe, dist_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_add, sub_zero, Real.sqrt_sq c.snd.2.1]; exact h0
        · refine ⟨Γ.tgt e, D.attach (Γ.rev e) (D.revEquiv e c.fst), ?_⟩
          rw [← inE_sliceTop D e c.fst, dist_inE_inE, ← Real.sqrt_sq dist_nonneg,
            dist_edgeCylinder_sq]
          simp only [sliceTop_fst, sliceTop_snd_coe, dist_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_add,
            Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 c.snd.2.2)]; linarith
    have hnear_vert : ∀ n ≥ N, ∃ (v : Γ.V) (y : D.Y v), dist (u n) (inV D v y) ≤ D.ε / 4 :=
      fun n hn ↦ hnear_pt (u n) (hmid n hn)
    obtain ⟨v₀, y₀, hv₀⟩ := hnear_vert N le_rfl
    have hsame_v : ∀ n ≥ N, ∀ (v : Γ.V) (y : D.Y v), dist (u n) (inV D v y) ≤ D.ε / 4 → v = v₀ := by
      intro n hn v y hvy
      have hd : dist (inV D v₀ y₀) (inV D v y) < D.ε := by
        have htri := dist_triangle4 (inV D v₀ y₀) (u N) (u n) (inV D v y)
        rw [dist_comm (inV D v₀ y₀) (u N)] at htri
        have hNn : dist (u N) (u n) < D.ε / 4 := hN N le_rfl n hn
        linarith [D.ε_pos]
      have htree := (dist_inV_ge_tree_dist D v₀ v y₀ y).trans_lt hd
      have hlt1 : (Γ.dist v₀ v : ℝ) < 1 := (mul_lt_iff_lt_one_left D.ε_pos).1 htree
      have h0 : Γ.dist v₀ v = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hlt1)
      exact ((Γ.dist_eq_zero_iff (D.isTree.nonempty_path v₀ v)).1 h0).symm
    by_cases hlim_v : ∀ δ > 0, ∀ M ≥ N, ∃ n ≥ M, ∃ y : D.Y v₀, dist (u n) (inV D v₀ y) < δ
    · let Mraw : ℕ → ℕ := fun k ↦
        (Metric.cauchySeq_iff.1 hu (1 / (k + 1 : ℝ)) (by positivity)).choose
      have hM_spec : ∀ k a b, Mraw k ≤ a → Mraw k ≤ b → dist (u a) (u b) < 1 / (k + 1 : ℝ) :=
        fun k a b ha hb ↦
          (Metric.cauchySeq_iff.1 hu (1 / (k + 1 : ℝ)) (by positivity)).choose_spec a ha b hb
      let Mmon : ℕ → ℕ := fun k ↦ max N ((Finset.range (k + 1)).sup Mraw)
      have hMmon_N : ∀ k, N ≤ Mmon k := fun _ ↦ le_max_left _ _
      have hMmon_le : ∀ {j k}, j ≤ k → Mraw j ≤ Mmon k := fun {j k} hjk ↦
        (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hjk))).trans (le_max_right _ _)
      let nseq : ℕ → ℕ := fun k ↦
        (hlim_v (1 / (k + 1 : ℝ)) (by positivity) (Mmon k) (hMmon_N k)).choose
      let yseq : ℕ → D.Y v₀ := fun k ↦
        (hlim_v (1 / (k + 1 : ℝ)) (by positivity) (Mmon k) (hMmon_N k)).choose_spec.2.choose
      have hn_ge : ∀ k, Mmon k ≤ nseq k := fun k ↦
        (hlim_v (1 / (k + 1 : ℝ)) (by positivity) (Mmon k) (hMmon_N k)).choose_spec.1
      have hy_dist : ∀ k, dist (u (nseq k)) (inV D v₀ (yseq k)) < 1 / (k + 1 : ℝ) := fun k ↦
        (hlim_v (1 / (k + 1 : ℝ)) (by positivity) (Mmon k) (hMmon_N k)).choose_spec.2.choose_spec
      have hcau_y : CauchySeq yseq := Metric.cauchySeq_iff.2 fun ε hε ↦ by
        obtain ⟨K, hK⟩ := exists_nat_gt (3 / ε)
        refine ⟨K, fun j hj k hk ↦ ?_⟩
        wlog hjk : j ≤ k generalizing j k
        · rw [dist_comm]; exact this k hk j hj (le_of_not_ge hjk)
        have h1 := hy_dist j; have h2 := hy_dist k
        have h3 := hM_spec j (nseq j) (nseq k) ((hMmon_le le_rfl).trans (hn_ge j))
          ((hMmon_le hjk).trans (hn_ge k))
        have hle_jk : 1 / (k + 1 : ℝ) ≤ 1 / (j + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
        have htri := dist_triangle4 (inV D v₀ (yseq j)) (u (nseq j)) (u (nseq k))
          (inV D v₀ (yseq k))
        rw [dist_inV_inV, dist_comm (inV D v₀ (yseq j))] at htri
        have hsum3 : 1 / (j + 1 : ℝ) + 1 / (j + 1 : ℝ) + 1 / (j + 1 : ℝ) = 3 / (j + 1 : ℝ) := by
          ring
        have h3ε : 3 / (j + 1 : ℝ) < ε := by
          rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hK
          have hKj : (K : ℝ) ≤ j := by exact_mod_cast hj
          nlinarith
        linarith
      obtain ⟨y_inf, hy_inf⟩ := cauchySeq_tendsto_of_complete hcau_y
      refine ⟨inV D v₀ y_inf, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hy_inf (ε / 3) (by positivity)
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt (3 / ε)
      let K := max K₁ K₂
      refine ⟨Mmon K, fun n hn ↦ ?_⟩
      have hd1 : dist (u n) (u (nseq K)) < 1 / (K + 1 : ℝ) :=
        hM_spec K n (nseq K) ((hMmon_le le_rfl).trans hn) ((hMmon_le le_rfl).trans (hn_ge K))
      have hd2 := hy_dist K
      have hd3 : dist (inV D v₀ (yseq K)) (inV D v₀ y_inf) < ε / 3 := by
        rw [dist_inV_inV]; exact hK₁ K (le_max_left _ _)
      have hinvK : 1 / (K + 1 : ℝ) < ε / 3 := by
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hK₂
        have hKK₂ : (K₂ : ℝ) ≤ K := by exact_mod_cast le_max_right K₁ K₂
        nlinarith
      linarith [dist_triangle4 (u n) (u (nseq K)) (inV D v₀ (yseq K)) (inV D v₀ y_inf)]
    · push Not at hlim_v
      obtain ⟨δ₀, hδ₀_pos, M₀, hM₀_N, haway⟩ := hlim_v
      set δ := min (δ₀ / 2) (D.ε / 4)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by linarith [D.ε_pos])
      obtain ⟨M₁', hM₁'⟩ := Metric.cauchySeq_iff.1 hu δ hδ_pos
      set M₁ := max M₀ M₁'
      have hM₁_N : N ≤ M₁ := hM₀_N.trans (le_max_left _ _)
      have htail : ∀ a b, M₁ ≤ a → M₁ ≤ b → dist (u a) (u b) < δ := fun a b ha hb ↦
        hM₁' a ((le_max_right _ _).trans ha) b ((le_max_right _ _).trans hb)
      obtain ⟨q₁, hq₁⟩ : ∃ q₁, u M₁ = q₁ := ⟨u M₁, rfl⟩
      induction q₁ using ind with
      | hV v y =>
        exfalso
        have hv : v = v₀ := hsame_v M₁ hM₁_N v y (by rw [hq₁, dist_self]; linarith [D.ε_pos])
        subst hv
        have := haway M₁ (le_max_left _ _) y; rw [hq₁, dist_self] at this; linarith
      | hE d c =>
        have hor : (c.snd : ℝ) ≤ D.ε / 4 ∨ 3 * D.ε / 4 ≤ (c.snd : ℝ) := by
          by_contra! h; exact h.2.not_ge (hmid M₁ hM₁_N d c hq₁ h.1)
        have hlow_case : ∀ (e : Γ.E) (c' : EdgeCylinder (D.Z e) D.ε),
            u M₁ = inE D e c' → (c'.snd : ℝ) ≤ D.ε / 4 → ∃ x, Tendsto u atTop (𝓝 x) := by
          intro e c' hu_eq hc'_le
          have hdist_src : dist (u M₁) (inV D (Γ.src e) (D.attach e c'.fst)) = (c'.snd : ℝ) := by
            rw [hu_eq, ← inE_sliceZero D e c'.fst, dist_inE_inE, ← Real.sqrt_sq dist_nonneg,
              dist_edgeCylinder_sq]; simp [Real.sqrt_sq c'.snd.2.1]
          have hv : Γ.src e = v₀ := hsame_v M₁ hM₁_N (Γ.src e) (D.attach e c'.fst)
            (hdist_src.trans_le hc'_le)
          have hge_δ₀ : δ₀ ≤ (c'.snd : ℝ) := by
            rw [← hdist_src]; cases hv.symm; exact haway M₁ (le_max_left _ _) (D.attach e c'.fst)
          exact htrap_edge e M₁ c' δ hu_eq (lt_of_le_of_lt (min_le_left _ _) (by linarith))
            (by have := min_le_right (δ₀ / 2) (D.ε / 4); linarith) htail
        rcases hor with h0 | h1
        · exact hlow_case d c hq₁ h0
        · exact hlow_case (Γ.rev d) (flipCylinder (D.revEquiv d) c)
            (hq₁.trans (inE_rev D d c).symm) (by simp only [flipCylinder_snd_coe]; linarith)

private lemma isCATZeroSpace_and_convex_inV_of_finite
    [∀ v : Γ.V, TauCeti.IsCATZeroSpace (D.Y v)] [∀ e : Γ.E, CompleteSpace (D.Z e)]
    (hconv_attach : ∀ e : Γ.E, IsGeodesicallyConvex (Set.range (D.attach e))) :
    ∀ n : ℕ, ∀ {F : Set Γ.V}, F.Finite → ∀ (hF_ne : F.Nonempty) (hF_conv : Γ.IsConvex F),
      F.ncard = n →
      TauCeti.IsCATZeroSpace (TreeOfSpaces (D.restrict hF_ne hF_conv)) ∧
        ∀ u : (Γ.inducedSubgraph F).V,
          IsGeodesicallyConvex (Set.range (inV (D.restrict hF_ne hF_conv) u)) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F hF_fin hF_ne hF_conv hcard
    have ⟨v₀, hv₀⟩ := hF_ne
    by_cases hsing : F = {v₀}
    · subst hsing
      have hne_eq : hF_ne = singleton_nonempty v₀ := Subsingleton.elim _ _
      have hconv_eq : hF_conv = D.isTree.isAcyclic.isConvex_singleton v₀ := Subsingleton.elim _ _
      subst hne_eq; subst hconv_eq
      let iso := singletonIsometryEquiv D v₀
      have hgeo : TauCeti.IsGeodesicSpace (TreeOfSpaces (D.restrict (singleton_nonempty v₀)
          (D.isTree.isAcyclic.isConvex_singleton v₀))) :=
        IsGeodesicSpace.of_isometry_isGeodesicallyConvex iso.symm.isometry <| by
          rw [iso.symm.surjective.range_eq]
          exact isGeodesicallyConvex_iff.2 fun _ _ _ _ _ _ _ _ ↦ trivial
      have := hgeo
      refine ⟨TauCeti.IsCATZeroSpace.of_isometry iso.symm.isometry, fun u ↦ ?_⟩
      have hu_eq : u = ⟨v₀, rfl⟩ := Subtype.ext (mem_singleton_iff.1 u.2)
      subst hu_eq
      have hrng : Set.range (inV (D.restrict (singleton_nonempty v₀)
          (D.isTree.isAcyclic.isConvex_singleton v₀)) ⟨v₀, rfl⟩) = Set.range iso :=
        congrArg Set.range (funext fun y ↦ (singletonIsometryEquiv_apply D v₀ y).symm)
      rw [hrng, iso.surjective.range_eq]
      exact isGeodesicallyConvex_iff.2 fun _ _ _ _ _ _ _ _ ↦ trivial
    · have hss : ({v₀} : Set Γ.V) ⊂ F :=
        ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 hv₀, Ne.symm hsing⟩
      obtain ⟨e, he, _⟩ := IsTree.exists_isLeafDart_of_ssubset D.isTree hF_fin
        (singleton_nonempty v₀)
        (D.isTree.isAcyclic.isConvex_singleton v₀) hF_conv hss
      have hcard_lt : (F \ {Γ.tgt e}).ncard < n :=
        hcard ▸ Set.ncard_lt_ncard (ssubset_iff_subset_ne.2
          ⟨Set.sdiff_subset, fun h ↦ (h ▸ he.tgt_mem).2 rfl⟩) hF_fin
      obtain ⟨hcat', hconv'⟩ :=
        ih _ hcard_lt hF_fin.sdiff he.erase_nonempty he.isConvex_erase rfl
      let D' := D.restrict he.erase_nonempty he.isConvex_erase
      have : TauCeti.IsCATZeroSpace (TreeOfSpaces D') := hcat'
      have : TauCeti.IsCATZeroSpace (D.Z e) :=
        IsCATZeroSpace.of_isometry_isGeodesicallyConvex
          (D.isometry_attach e) (hconv_attach e)
      let hi₀ := leafHi₀ D he (isometry_inV D' (subV Γ _ (Γ.src e) he.src_mem_erase))
      let hj₀ := leafHj₀ D e
      let hi₁ := leafHi₁ D he (isometry_inV D' (subV Γ _ (Γ.src e) he.src_mem_erase))
      let hj₁ := leafHj₁ D e
      have hconv_hi₀ : IsGeodesicallyConvex
          (Set.range (inV D' (subV Γ _ (Γ.src e) he.src_mem_erase) ∘ D.attach e)) :=
        IsGeodesicallyConvex.range_comp_isometry (hconv_attach e)
          (isometry_inV D' (subV Γ _ (Γ.src e) he.src_mem_erase))
          (hconv' (subV Γ _ (Γ.src e) he.src_mem_erase))
      have hconv_hj₀ :
          IsGeodesicallyConvex (Set.range (sliceZero (Z := D.Z e) D.ε D.ε_pos.le)) :=
        isGeodesicallyConvex_range_sliceZero (Z := D.Z e) D.ε D.ε_pos.le
      have hcat_G₁ : TauCeti.IsCATZeroSpace (MetricGlue hi₀ hj₀) :=
        MetricGlue.isCATZeroSpace hi₀ hj₀ hconv_hi₀ hconv_hj₀
      have hconv_inl₀ : IsGeodesicallyConvex (Set.range (MetricGlue.inl hi₀ hj₀)) :=
        MetricGlue.isGeodesicallyConvex_range_inl hi₀ hj₀ hconv_hi₀ hconv_hj₀
      have hconv_inr₀ : IsGeodesicallyConvex (Set.range (MetricGlue.inr hi₀ hj₀)) :=
        MetricGlue.isGeodesicallyConvex_range_inr hi₀ hj₀ hconv_hi₀ hconv_hj₀
      have hconv_hi₁ : IsGeodesicallyConvex
          (Set.range
            (MetricGlue.inr hi₀ hj₀ ∘ sliceTop (Z := D.Z e) D.ε D.ε_pos.le)) :=
        IsGeodesicallyConvex.range_comp_isometry
          (isGeodesicallyConvex_range_sliceTop (Z := D.Z e) D.ε D.ε_pos.le)
          (MetricGlue.isometry_inr hi₀ hj₀) hconv_inr₀
      have hconv_hj₁ : IsGeodesicallyConvex (Set.range (D.attach (Γ.rev e) ∘ D.revEquiv e)) := by
        have hrng : Set.range (D.attach (Γ.rev e) ∘ D.revEquiv e) =
            Set.range (D.attach (Γ.rev e)) := by
          ext y; exact ⟨fun ⟨z, hz⟩ ↦ ⟨D.revEquiv e z, hz⟩,
            fun ⟨z', hz'⟩ ↦ ⟨(D.revEquiv e).symm z', by
              dsimp only [Function.comp_apply]; rwa [(D.revEquiv e).apply_symm_apply]⟩⟩
        rw [hrng]; exact hconv_attach (Γ.rev e)
      have hcat_G₂ : TauCeti.IsCATZeroSpace (MetricGlue hi₁ hj₁) :=
        MetricGlue.isCATZeroSpace hi₁ hj₁ hconv_hi₁ hconv_hj₁
      have hconv_inl₁ : IsGeodesicallyConvex (Set.range (MetricGlue.inl hi₁ hj₁)) :=
        MetricGlue.isGeodesicallyConvex_range_inl hi₁ hj₁ hconv_hi₁ hconv_hj₁
      have hconv_inr₁ : IsGeodesicallyConvex (Set.range (MetricGlue.inr hi₁ hj₁)) :=
        MetricGlue.isGeodesicallyConvex_range_inr hi₁ hj₁ hconv_hi₁ hconv_hj₁
      let iso := leafPeelIsometryEquiv D hF_conv he
      have hgeo_F : TauCeti.IsGeodesicSpace (TreeOfSpaces (D.restrict he.nonempty hF_conv)) :=
        IsGeodesicSpace.of_isometry_isGeodesicallyConvex iso.symm.isometry <| by
          rw [iso.symm.surjective.range_eq]
          exact isGeodesicallyConvex_iff.2 fun _ _ _ _ _ _ _ _ ↦ trivial
      refine ⟨TauCeti.IsCATZeroSpace.of_isometry iso.symm.isometry, fun u ↦ ?_⟩
      by_cases hu : u.1 = Γ.tgt e
      · cases (Subtype.ext hu : u = subV Γ F (Γ.tgt e) he.tgt_mem)
        have hfn : inV (D.restrict he.nonempty hF_conv) (subV Γ F (Γ.tgt e) he.tgt_mem) =
            iso ∘ MetricGlue.inr hi₁ hj₁ :=
          funext fun y ↦ (leafPeelIsometryEquiv_inr D hF_conv he y).symm
        rw [hfn]; exact IsGeodesicallyConvex.range_isometryEquiv_comp iso hconv_inr₁
      · let u' : (Γ.inducedSubgraph (F \ {Γ.tgt e})).V :=
          subV Γ _ u.1 ⟨u.2, mem_singleton_iff.not.2 hu⟩
        have hfn : inV (D.restrict he.nonempty hF_conv) u =
            iso ∘ MetricGlue.inl hi₁ hj₁ ∘
              MetricGlue.inl hi₀ hj₀ ∘ inV D' u' :=
          funext fun y ↦ ((leafPeelIsometryEquiv_inl_inl D hF_conv he (inV D' u' y)).trans
            (subRestrictIncl_inV D Set.sdiff_subset he.erase_nonempty
              he.isConvex_erase hF_conv u' y)).symm
        rw [hfn]
        exact IsGeodesicallyConvex.range_isometryEquiv_comp iso
          (IsGeodesicallyConvex.range_comp_isometry
            (IsGeodesicallyConvex.range_comp_isometry (hconv' u')
              (MetricGlue.isometry_inl hi₀ hj₀) hconv_inl₀)
            (MetricGlue.isometry_inl hi₁ hj₁) hconv_inl₁)

/-- **Bridson–Haefliger $\mathrm{CAT}(0)$ Theorem for Trees of Metric Spaces.**
If every vertex space `D.Y v` is $\mathrm{CAT}(0)$, every edge fiber `D.Z e` is complete, and every
attaching image `Set.range (D.attach e)` is geodesically convex in `D.Y (Γ.src e)`, then
`TreeOfSpaces D` is a $\mathrm{CAT}(0)$ metric space. -/
theorem isCATZeroSpace [∀ v : Γ.V, TauCeti.IsCATZeroSpace (D.Y v)]
    [∀ e : Γ.E, CompleteSpace (D.Z e)]
    (hconv_attach : ∀ e : Γ.E, IsGeodesicallyConvex (Set.range (D.attach e))) :
    TauCeti.IsCATZeroSpace (TreeOfSpaces D) where
  exists_isGeodesicSegment p q := by
    obtain ⟨F, hfin, hne, hconv, hmem⟩ := exists_finite_convex_mem_range_restrictIncl D [p, q]
    obtain ⟨p₀, rfl⟩ := hmem p (by simp); obtain ⟨q₀, rfl⟩ := hmem q (by simp)
    have : TauCeti.IsCATZeroSpace (TreeOfSpaces (D.restrict hne hconv)) :=
      (isCATZeroSpace_and_convex_inV_of_finite D hconv_attach _ hfin hne hconv rfl).1
    obtain ⟨γ₀, hγ₀⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p₀ q₀
    exact ⟨restrictIncl D hne hconv ∘ γ₀, hγ₀.comp_isometry (isometry_restrictIncl D hne hconv)⟩
  dist_sq_le_of_dist_eq_half {p q m} hp hq z := by
    obtain ⟨F, hfin, hne, hconv, hmem⟩ :=
      exists_finite_convex_mem_range_restrictIncl D [p, q, m, z]
    obtain ⟨p₀, rfl⟩ := hmem p (by simp); obtain ⟨q₀, rfl⟩ := hmem q (by simp)
    obtain ⟨m₀, rfl⟩ := hmem m (by simp); obtain ⟨z₀, rfl⟩ := hmem z (by simp)
    have : TauCeti.IsCATZeroSpace (TreeOfSpaces (D.restrict hne hconv)) :=
      (isCATZeroSpace_and_convex_inV_of_finite D hconv_attach _ hfin hne hconv rfl).1
    simp only [(isometry_restrictIncl D hne hconv).dist_eq] at hp hq ⊢
    exact TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hp hq z₀

/-- Under the hypotheses of `isCATZeroSpace`, every vertex space `Set.range (inV D v)` is
geodesically convex in `TreeOfSpaces D`. -/
theorem isGeodesicallyConvex_range_inV [∀ v : Γ.V, TauCeti.IsCATZeroSpace (D.Y v)]
    [∀ e : Γ.E, CompleteSpace (D.Z e)]
    (hconv_attach : ∀ e : Γ.E, IsGeodesicallyConvex (Set.range (D.attach e))) (v : Γ.V) :
    IsGeodesicallyConvex (Set.range (inV D v)) := by
  have : TauCeti.IsCATZeroSpace (TreeOfSpaces D) := isCATZeroSpace D hconv_attach
  rw [isGeodesicallyConvex_iff]
  rintro γ _ _ hγ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩ t ht
  obtain ⟨F, hfin, hne, hconv, hmem⟩ :=
    exists_finite_convex_mem_range_restrictIncl D [inV D v y₁, inV D v y₂, γ t]
  have ⟨v₁, _⟩ := hne
  let F' := IsTree.starHull D.isTree v₁ (insert v F)
  have hfin' : F'.Finite := IsTree.finite_starHull D.isTree v₁ (hfin.insert v)
  have hne' : F'.Nonempty := IsTree.starHull_nonempty D.isTree v₁ (insert v F)
  have hconv' : Γ.IsConvex F' := IsTree.isConvex_starHull D.isTree v₁ (insert v F)
  have hvF' : v ∈ F' := IsTree.subset_starHull D.isTree v₁ (insert v F) (mem_insert v F)
  have hsub : F ⊆ F' := (subset_insert v F).trans (IsTree.subset_starHull D.isTree v₁ (insert v F))
  obtain ⟨m₀, hm₀⟩ := hmem (γ t) (by simp)
  let m' := subRestrictIncl D hsub hne hconv hconv' m₀
  have hm'_eq : restrictIncl D hne' hconv' m' = γ t :=
    (restrictIncl_subRestrictIncl D hsub hne hconv hconv' m₀).trans hm₀
  obtain ⟨hcat_F', hconv_inV_F'⟩ :=
    isCATZeroSpace_and_convex_inV_of_finite D hconv_attach _ hfin' hne' hconv' rfl
  have := hcat_F'
  have hiso := isometry_restrictIncl D hne' hconv'
  let p₁ : TreeOfSpaces (D.restrict hne' hconv') := inV _ (subV Γ F' v hvF') y₁
  let p₂ : TreeOfSpaces (D.restrict hne' hconv') := inV _ (subV Γ F' v hvF') y₂
  have hadd : dist p₁ m' + dist m' p₂ = dist p₁ p₂ := by
    rw [← hiso.dist_eq p₁ m', ← hiso.dist_eq m' p₂, ← hiso.dist_eq p₁ p₂,
      restrictIncl_inV, restrictIncl_inV, hm'_eq, hγ.dist_source_apply ht, hγ.dist_apply_target ht]
    ring
  rcases (dist_nonneg (x := p₁) (y := p₂)).eq_or_lt with h0 | hpos
  · have hm'_p₁ : p₁ = m' := dist_eq_zero.1 (by
      linarith [dist_nonneg (x := p₁) (y := m'), dist_nonneg (x := m') (y := p₂)])
    exact ⟨y₁, by rw [← hm'_eq, ← hm'_p₁, restrictIncl_inV]⟩
  · obtain ⟨σ₁, hσ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p₁ m'
    obtain ⟨σ₂, hσ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment m' p₂
    obtain ⟨σ, hσ, hgm⟩ := IsGeodesicSegment.exists_concat hσ₁ hσ₂ hadd
    obtain ⟨y, hy⟩ := isGeodesicallyConvex_iff.1 (hconv_inV_F' (subV Γ F' v hvF')) hσ
      ⟨y₁, rfl⟩ ⟨y₂, rfl⟩ (dist p₁ m' / dist p₁ p₂) ⟨div_nonneg dist_nonneg hpos.le,
        (div_le_one hpos).2 (by linarith [dist_nonneg (x := m') (y := p₂)])⟩
    rw [dist_eq_zero.1 hgm] at hy
    exact ⟨y, by rw [← hm'_eq, ← hy, restrictIncl_inV]⟩

end CompleteAndCATZero

/-! ### 5. Benchmark Witnesses and Sharpness of Metric Local Finiteness -/

section Witnesses

/-- Two-vertex Euclidean bridge diagram $Y_0 = Y_1 = Z_e = \mathbb{R}$ of width $\varepsilon$
over the canonical segment tree `TauCeti.SerreGraph.segment`. -/
noncomputable abbrev segmentRealDiagram (ε : ℝ) (hε : 0 < ε) :
    TreeOfSpacesDiagram.{0, 0, 0} TauCeti.SerreGraph.segment where
  isTree := TauCeti.SerreGraph.segment_isTree
  Y _ := ℝ
  instMetricY _ := inferInstance
  Z _ := ℝ
  instMetricZ _ := inferInstance
  instNonemptyZ _ := inferInstance
  revEquiv _ := IsometryEquiv.refl ℝ
  revEquiv_rev := by intro _ _; exact HEq.rfl
  attach _ := id
  isometry_attach := by intro _; exact isometry_id
  ε := ε
  ε_pos := hε

/-- Explicit `IsometryEquiv` identifying `TreeOfSpaces (segmentRealDiagram ε hε)` with the
Euclidean strip `EdgeCylinder ℝ ε` ($\mathbb{R} \times_2 [0, \varepsilon]$). -/
noncomputable def segmentRealIso (ε : ℝ) (hε : 0 < ε) :
    TreeOfSpaces (segmentRealDiagram ε hε) ≃ᵢ EdgeCylinder ℝ ε := by
  let D := segmentRealDiagram ε hε
  let fV : ∀ b : TauCeti.SerreGraph.segment.V, D.Y b → EdgeCylinder ℝ ε
    | false, x => sliceZero ε hε.le x
    | true, x => sliceTop ε hε.le x
  let fE : ∀ b : TauCeti.SerreGraph.segment.E, EdgeCylinder (D.Z b) D.ε → EdgeCylinder ℝ ε
    | false, c => c
    | true, c => flipCylinder (IsometryEquiv.refl ℝ) c
  let toStrip : TreeOfSpaces D → EdgeCylinder ℝ ε :=
    lift D fV fE
      (fun b z ↦ by
        rcases b with (_ | _)
        · rfl
        · exact flipCylinder_sliceZero hε.le (IsometryEquiv.refl ℝ) z)
      (fun b c ↦ by
        rcases b with (_ | _)
        · exact flipCylinder_flipCylinder (IsometryEquiv.refl ℝ) (IsometryEquiv.refl ℝ)
            (fun _ ↦ rfl) c
        · rfl)
  let e0 : TauCeti.SerreGraph.segment.E := false
  let e1 : TauCeti.SerreGraph.segment.E := true
  let fromStrip : EdgeCylinder ℝ ε → TreeOfSpaces D := inE D e0
  have hleft : Function.LeftInverse fromStrip toStrip := fun p ↦ by
    induction p using ind with
    | hV b x =>
      rcases b with (_ | _)
      · exact inE_sliceZero D e0 x
      · exact inE_sliceTop D e0 x
    | hE b c =>
      rcases b with (_ | _)
      · rfl
      · change inE D (TauCeti.SerreGraph.segment.rev e1) (flipCylinder (D.revEquiv e1) c) =
          inE D e1 c
        exact inE_rev D e1 c
  have hright : Function.RightInverse fromStrip toStrip := fun _ ↦ rfl
  refine { Equiv.mk toStrip fromStrip hleft hright with isometry_toFun := ?_ }
  refine Isometry.of_dist_eq fun p q ↦ le_antisymm ?_ ?_
  · refine dist_map_le D (fun b x₁ x₂ ↦ ?_) (fun b c₁ c₂ ↦ ?_) p q
    · rcases b with (_ | _)
      · exact ((isometry_sliceZero ε hε.le).dist_eq x₁ x₂).le
      · exact ((isometry_sliceTop ε hε.le).dist_eq x₁ x₂).le
    · rcases b with (_ | _)
      · exact le_rfl
      · exact ((flipCylinder (IsometryEquiv.refl ℝ)).isometry.dist_eq c₁ c₂).le
  · have h := (isometry_inE D e0).dist_eq (toStrip p) (toStrip q)
    change dist (fromStrip (toStrip p)) (fromStrip (toStrip q)) = _ at h
    rw [hleft p, hleft q] at h; exact h.le

@[simp, grind =] theorem segmentRealIso_inV_false (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    segmentRealIso ε hε (inV (segmentRealDiagram ε hε)
      (false : TauCeti.SerreGraph.segment.V) x) = sliceZero ε hε.le x := by rfl

@[simp, grind =] theorem segmentRealIso_inV_true (ε : ℝ) (hε : 0 < ε) (y : ℝ) :
    segmentRealIso ε hε (inV (segmentRealDiagram ε hε)
      (true : TauCeti.SerreGraph.segment.V) y) = sliceTop ε hε.le y := by rfl

/-- Positive benchmark witness: `TreeOfSpaces (segmentRealDiagram ε hε)` is a nonempty proper
$\mathrm{CAT}(0)$ metric space with exact bridge distance $\sqrt{(x - y)^2 + \varepsilon^2}$. -/
theorem segmentRealDiagram_proper_catZero_and_dist (ε : ℝ) (hε : 0 < ε) :
    ProperSpace (TreeOfSpaces (segmentRealDiagram ε hε)) ∧
      TauCeti.IsCATZeroSpace (TreeOfSpaces (segmentRealDiagram ε hε)) ∧
      ∀ x y : ℝ, dist (inV (segmentRealDiagram ε hε) (false : TauCeti.SerreGraph.segment.V) x)
        (inV (segmentRealDiagram ε hε) (true : TauCeti.SerreGraph.segment.V) y) =
          Real.sqrt ((x - y) ^ 2 + ε ^ 2) := by
  let D := segmentRealDiagram ε hε
  have : ∀ v : TauCeti.SerreGraph.segment.V, ProperSpace (D.Y v) :=
    fun _ ↦ inferInstanceAs (ProperSpace ℝ)
  have : ∀ e : TauCeti.SerreGraph.segment.E, ProperSpace (D.Z e) :=
    fun _ ↦ inferInstanceAs (ProperSpace ℝ)
  have : ∀ v : TauCeti.SerreGraph.segment.V, TauCeti.IsCATZeroSpace (D.Y v) :=
    fun _ ↦ inferInstanceAs (TauCeti.IsCATZeroSpace ℝ)
  have : Finite TauCeti.SerreGraph.segment.E := inferInstanceAs (Finite Bool)
  have hmlf : D.IsMetricallyLocallyFinite :=
    D.isMetricallyLocallyFinite_of_locallyFinite fun _ ↦ Set.toFinite _
  have hcat : TauCeti.IsCATZeroSpace (TreeOfSpaces D) :=
    isCATZeroSpace D fun _ ↦ by
      change IsGeodesicallyConvex (Set.range (id : ℝ → ℝ))
      rw [Set.range_id]; exact isGeodesicallyConvex_iff.2 fun _ _ _ _ _ _ _ _ ↦ trivial
  refine ⟨properSpace D hmlf, hcat, fun x y ↦ ?_⟩
  rw [← (segmentRealIso ε hε).isometry.dist_eq, segmentRealIso_inV_false, segmentRealIso_inV_true,
    ← Real.sqrt_sq dist_nonneg, dist_edgeCylinder_sq]
  simp only [sliceZero_fst, sliceTop_fst, sliceZero_snd_coe, sliceTop_snd_coe, Real.dist_eq,
    sq_abs, zero_sub, even_two, Even.neg_pow]

/-- Countably infinite star Serre tree (`Option ℕ` vertices: center `none`, leaves `some n`;
`ℕ ⊕ ℕ` darts: `inl n` outgoing, `inr n` incoming). -/
@[expose] def starSerreGraph : TauCeti.SerreGraph.{0, 0} where
  V := Option ℕ
  E := ℕ ⊕ ℕ
  src
    | Sum.inl _ => none
    | Sum.inr n => some n
  rev
    | Sum.inl n => Sum.inr n
    | Sum.inr n => Sum.inl n
  rev_rev := by intro e; cases e <;> rfl
  rev_ne := by intro e; cases e <;> rintro ⟨⟩

theorem starSerreGraph_isTree : starSerreGraph.IsTree := by
  let v0 : starSerreGraph.V := none
  let vn (n : ℕ) : starSerreGraph.V := some n
  refine (TauCeti.SerreGraph.isTree_iff starSerreGraph).2
    ⟨starSerreGraph.connected_iff.2 ⟨⟨v0⟩, starSerreGraph.preconnected_iff.2 fun u v ↦ ?_⟩,
     (TauCeti.SerreGraph.isAcyclic_iff starSerreGraph).2 fun u p hp ↦ ?_⟩
  · have hnone_to : ∀ x : starSerreGraph.V, Nonempty (starSerreGraph.Path v0 x) := fun x ↦ by
      rcases hx : (x : Option ℕ) with (_ | n)
      · have hx' : x = v0 := hx; subst hx'; exact ⟨.nil⟩
      · have hx' : x = vn n := hx; subst hx'
        exact ⟨Quiver.Path.nil.cons ⟨(Sum.inl n : starSerreGraph.E), rfl, rfl⟩⟩
    obtain ⟨p₁⟩ := hnone_to u; obtain ⟨p₂⟩ := hnone_to v
    exact ⟨p₁.reverse.comp p₂⟩
  · have hno_cons_inr : ∀ {a b c d : starSerreGraph.V} (q₀ : starSerreGraph.Path a b)
        (g : Quiver.Hom b c) (f : Quiver.Hom c d) (m : ℕ),
        f.1 = (Sum.inr m : starSerreGraph.E) →
        ¬ TauCeti.SerreGraph.Path.IsReduced starSerreGraph ((q₀.cons g).cons f) := by
      intro a b c d q₀ g f m hf hred
      have hne := ((TauCeti.SerreGraph.Path.isReduced_cons_cons starSerreGraph q₀ g f).1 hred).2
      have hfc : (some m : Option ℕ) = c := by rw [← f.2.1, hf]; rfl
      rcases g with ⟨k | k, _, hgt⟩
      · cases Option.some.inj (hgt.trans hfc.symm)
        exact hne hf
      · exact nomatch (hgt.trans hfc.symm : (none : Option ℕ) = some m)
    cases p with
    | nil => rfl
    | @cons w _ p' f =>
      exfalso
      cases p' with
      | nil =>
        rcases f with ⟨n | n, hs, ht⟩
        · exact nomatch (hs.trans ht.symm : (none : Option ℕ) = some n)
        · exact nomatch (hs.trans ht.symm : (some n : Option ℕ) = none)
      | @cons x _ q g =>
        rcases f with ⟨n | n, hs, ht⟩
        · rcases g with ⟨m | m, hgs, hgt⟩
          · exact nomatch (hgt.trans hs.symm : (some m : Option ℕ) = none)
          · cases q with
            | nil =>
              cases Option.some.inj (hgs.trans ht.symm)
              exact ((TauCeti.SerreGraph.Path.isReduced_cons_cons starSerreGraph .nil
                ⟨(Sum.inr n : starSerreGraph.E), hgs, hgt⟩
                ⟨(Sum.inl n : starSerreGraph.E), hs, ht⟩).1 hp).2 rfl
            | @cons y _ q₀ h =>
              exact hno_cons_inr q₀ h ⟨(Sum.inr m : starSerreGraph.E), hgs, hgt⟩ m rfl
                (hp.of_cons starSerreGraph)
        · exact hno_cons_inr q g ⟨(Sum.inr n : starSerreGraph.E), hs, ht⟩ n rfl hp

/-- Vertex fiber of `starOriginDiagram`: `ℝ` at the center `none` and `Unit` at every leaf. -/
abbrev StarOriginY : starSerreGraph.V → Type
  | none => ℝ
  | some _ => Unit

private instance instMetricStarOriginY : ∀ v : starSerreGraph.V, MetricSpace (StarOriginY v)
  | none => inferInstanceAs (MetricSpace ℝ)
  | some _ => inferInstanceAs (MetricSpace Unit)

/-- Infinite star diagram attaching countably many unit cylinders to the same point `0 : ℝ`. -/
noncomputable def starOriginDiagram : TreeOfSpacesDiagram.{0, 0, 0} starSerreGraph where
  isTree := starSerreGraph_isTree
  Y := StarOriginY
  instMetricY := instMetricStarOriginY
  Z _ := Unit
  instMetricZ _ := inferInstanceAs (MetricSpace Unit)
  instNonemptyZ _ := inferInstanceAs (Nonempty Unit)
  revEquiv _ := IsometryEquiv.refl Unit
  revEquiv_rev _ _ := HEq.rfl
  attach
    | Sum.inl _ => fun _ ↦ (0 : ℝ)
    | Sum.inr _ => fun _ ↦ ()
  isometry_attach
    | Sum.inl _ => Isometry.of_dist_eq fun _ _ ↦ by
        let _ : MetricSpace (StarOriginY (starSerreGraph.src (Sum.inl 0))) :=
          inferInstanceAs (MetricSpace ℝ)
        change @dist ℝ _ 0 0 = dist () (); simp
    | Sum.inr _ => isometry_id
  ε := 1
  ε_pos := zero_lt_one

/-- **Sharpness counterexample for metric local finiteness.** Every vertex and edge space of
`starOriginDiagram` is a proper $\mathrm{CAT}(0)$ metric space and `TreeOfSpaces starOriginDiagram`
is a complete $\mathrm{CAT}(0)$ metric space, yet `starOriginDiagram` is NOT metrically locally
finite and `TreeOfSpaces starOriginDiagram` is NOT proper. -/
theorem not_properSpace_starOriginDiagram :
    CompleteSpace (TreeOfSpaces starOriginDiagram) ∧
      TauCeti.IsCATZeroSpace (TreeOfSpaces starOriginDiagram) ∧
      ¬ starOriginDiagram.IsMetricallyLocallyFinite ∧
      ¬ ProperSpace (TreeOfSpaces starOriginDiagram) := by
  let D := starOriginDiagram
  have : ∀ v : starSerreGraph.V, CompleteSpace (D.Y v)
    | none => inferInstanceAs (CompleteSpace ℝ)
    | some _ => inferInstanceAs (CompleteSpace Unit)
  have : ∀ e : starSerreGraph.E, CompleteSpace (D.Z e) :=
    fun _ ↦ inferInstanceAs (CompleteSpace Unit)
  have : ∀ v : starSerreGraph.V, TauCeti.IsCATZeroSpace (D.Y v)
    | none => inferInstanceAs (TauCeti.IsCATZeroSpace ℝ)
    | some _ =>
      @TauCeti.IsCATZeroSpace.mk Unit (inferInstanceAs (PseudoMetricSpace Unit))
        { exists_isGeodesicSegment := fun _ _ ↦ ⟨fun _ ↦ (), rfl, rfl, fun _ _ _ _ ↦ by simp⟩ }
        (fun _ _ _ ↦ by simp)
  have hconv : ∀ e : starSerreGraph.E, IsGeodesicallyConvex (Set.range (D.attach e)) := fun e ↦ by
    rcases e with (n | n)
    · refine @isGeodesicallyConvex_iff ℝ (inferInstanceAs (PseudoMetricSpace ℝ)) _ |>.2
        fun γ x y hγ ⟨_, hx⟩ ⟨_, hy⟩ t ht ↦ ⟨(), ?_⟩
      change (0 : ℝ) = γ t
      have h0 : x = (0 : ℝ) := hx.symm; have h1 : y = (0 : ℝ) := hy.symm
      subst h0; subst h1
      have hd := hγ.dist_source_apply ht
      change @dist ℝ _ 0 (γ t) = t * @dist ℝ _ 0 0 at hd
      rw [dist_self, mul_zero] at hd; exact (@dist_eq_zero ℝ _ 0 (γ t)).1 hd
    · exact @isGeodesicallyConvex_iff Unit (inferInstanceAs (PseudoMetricSpace Unit)) _ |>.2
        fun _ _ _ _ _ _ _ _ ↦ ⟨(), rfl⟩
  refine ⟨completeSpace D, isCATZeroSpace D hconv, ?_, ?_⟩
  · intro hmlf
    have hfin := hmlf (none : starSerreGraph.V) (0 : ℝ) 0
    refine Set.infinite_range_of_injective (Sum.inl_injective : Injective (Sum.inl : ℕ → _))
      (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩; exact ⟨rfl, (), by change @dist ℝ _ 0 0 ≤ 0; simp⟩
  · intro hprop
    have := hprop
    let v0 : starSerreGraph.V := none
    let vn (n : ℕ) : starSerreGraph.V := some n
    let seq : ℕ → TreeOfSpaces D := fun n ↦ inV D (vn n) ()
    have hball : ∀ n : ℕ, seq n ∈ closedBall (inV D v0 (0 : ℝ)) 1 := fun n ↦ by
      rw [mem_closedBall, dist_comm]
      let en : starSerreGraph.E := Sum.inl n
      let z0 : D.Z en := ()
      have h0 : inV D v0 (0 : ℝ) = inE D en (sliceZero D.ε D.ε_pos.le z0) :=
        (inE_sliceZero D en z0).symm
      have h1 : seq n = inE D en (sliceTop D.ε D.ε_pos.le z0) := (inE_sliceTop D en z0).symm
      rw [h0, h1, dist_inE_inE, ← Real.sqrt_sq dist_nonneg, dist_edgeCylinder_sq]
      have hε1 : D.ε = 1 := rfl; have hz0 : dist z0 z0 = 0 := dist_self z0
      simp only [sliceZero_fst, sliceTop_fst, sliceZero_snd_coe, sliceTop_snd_coe, hz0, hε1]
      norm_num
    have hsep : ∀ {m n : ℕ}, m ≠ n → 2 ≤ dist (seq m) (seq n) := fun {m n} hmn ↦ by
      have hpath_len : ∀ {a : starSerreGraph.V}, a ≠ v0 → a ≠ vn n →
          ∀ p : starSerreGraph.Path a (vn n), 2 ≤ p.length := by
        intro a ha0 han p
        cases p with
        | nil => exact (han rfl).elim
        | @cons w _ p' f =>
          rcases f with ⟨k | k, hs, ht⟩
          · have hw : w = v0 := hs.symm; subst hw
            cases p' with
            | nil => exact (ha0 rfl).elim
            | cons q g => rw [Quiver.Path.length_cons, Quiver.Path.length_cons]; omega
          · cases (ht : (none : Option ℕ) = some n)
      obtain ⟨p₀, hp₀⟩ := starSerreGraph.exists_length_eq_dist
        (starSerreGraph_isTree.nonempty_path (vn m) (vn n))
      have hd_ge : 2 ≤ starSerreGraph.dist (vn m) (vn n) :=
        hp₀ ▸ hpath_len (fun h ↦ nomatch (h : (some m : Option ℕ) = none))
          (fun h ↦ hmn (Option.some.inj h)) p₀
      have h := dist_inV_ge_tree_dist D (vn m) (vn n) () ()
      have hε1 : D.ε = 1 := rfl; rw [hε1, mul_one] at h
      exact (by exact_mod_cast hd_ge : (2 : ℝ) ≤ _).trans h
    obtain ⟨x, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (inV D v0 (0 : ℝ)) 1).tendsto_subseq hball
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hφ_lim.cauchySeq 1 zero_lt_one
    have hlt : dist (seq (φ N)) (seq (φ (N + 1))) < 1 :=
      hN N le_rfl (N + 1) (Nat.le_succ N)
    have hge : 2 ≤ dist (seq (φ N)) (seq (φ (N + 1))) :=
      hsep (hφ_mono (Nat.lt_succ_self N)).ne
    linarith

end Witnesses

end TreeOfSpaces
end PaperLib.Metric


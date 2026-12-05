module

public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric

import PaperLib.GroupTheory.Amenable.Growth
import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric

/-!
# Expansive Group Actions and Meyerovitch–Tsukamoto Compatible Hyperbolic Metrics

Continuous and expansive group actions on topological, uniform, and pseudometric spaces, Frink's
metrization lemma for $2$-quasi-ultrametrics, and the Meyerovitch–Tsukamoto compatible hyperbolic
metric theorem for expansive actions of finitely generated groups on compact metric spaces, with
multiparameter full-shift positive realizations and non-discrete trivial-action negative witnesses.

## Main declarations

- `MulAction.toHomeomorphHom`, `Homeomorph.mulActionOfHom`,
  `Homeomorph.continuousConstSMul_of_hom`, `Homeomorph.zpowHom`: canonical bridge between
  continuous group actions and homomorphisms `G →* (X ≃ₜ X)`, and the `ℤ`-action homomorphism.
- `MulAction.IsExpansiveWith`, `MulAction.IsExpansive`, `Homeomorph.IsExpansiveActionWith`,
  `Homeomorph.IsExpansiveAction`, `MulAction.IsUniformExpansiveWith`,
  `MulAction.IsUniformExpansive`: metric, homomorphism-form, and uniform expansivity predicates,
  with bounded/compact `sSup`/`iSup` characterizations and `Homeomorph.zpowHom` bridge.
- `MulAction.isExpansive_iff_isUniformExpansive`,
  `MulAction.isUniformExpansive_iff_of_uniformEquiv`,
  `MulAction.isExpansive_iff_of_homeomorph_compactSpace`,
  `MulAction.isExpansive_iff_of_metricSpace_eq_topologicalSpace`: metric-uniform equivalence,
  equivariant conjugacy invariance, and compatible-metric invariance on compact spaces.
- `Metric.exists_dist_quarter_le_and_le_of_quasiUltrametric`: Frink's metrization lemma.
- `MulAction.exists_wordLength_le_dist_ge_of_isExpansiveWith`, `MulAction.separationWordTime`,
  `MulAction.separationPremetric`: uniform finite-word-ball separation, minimal positive separation
  word-time $n(x, y)$, and separation premetric $\rho(x, y) = \alpha^{-n(x, y)}$.
- `MulAction.exists_compatible_metricSpace_of_isExpansive`,
  `MulAction.exists_compatible_metricSpace_le_sSup_of_isExpansive`,
  `Homeomorph.exists_compatible_metricSpace_of_isExpansiveAction`,
  `Homeomorph.exists_compatible_metricSpace_le_sSup_of_isExpansiveAction`: Meyerovitch–Tsukamoto
  compatible hyperbolic metric theorem on compact metric spaces.
- `Dynamics.fullShiftMulAction`, `Dynamics.continuousConstSMul_fullShift`,
  `Dynamics.fullShiftMetricSpace`, `Dynamics.isExpansive_fullShift`,
  `Dynamics.isExpansive_fullShift_fin_zpow_bool`,
  `MulAction.not_isExpansive_of_forall_smul_eq_of_not_discreteTopology`,
  `MulAction.not_isExpansive_of_forall_smul_eq_of_preconnectedSpace`,
  `MulAction.not_isExpansive_trivial_unitInterval`,
  `MulAction.isExpansive_of_forall_smul_eq_twoPoint`: shift and trivial-action witnesses.
-/

@[expose] public section

open Filter Topology TopologicalSpace

/-! ### 1. Continuous Group Actions and `G →* (X ≃ₜ X)` Equivalence -/

namespace MulAction
section ToHomeomorphHom
variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Canonical group homomorphism `G →* (X ≃ₜ X)` sending `g : G` to `Homeomorph.smul g`. -/
def toHomeomorphHom : G →* (X ≃ₜ X) where
  toFun g := Homeomorph.smul g
  map_one' := Homeomorph.ext fun x ↦ one_smul G x
  map_mul' g h := Homeomorph.ext fun x ↦ mul_smul g h x

variable {G X}

theorem toHomeomorphHom_def (g : G) : toHomeomorphHom G X g = Homeomorph.smul g := rfl

@[simp, grind =] theorem toHomeomorphHom_apply (g : G) (x : X) :
    toHomeomorphHom G X g x = g • x := rfl

@[simp, grind =] theorem toHomeomorphHom_symm_apply (g : G) (x : X) :
    (toHomeomorphHom G X g).symm x = g⁻¹ • x := rfl
end ToHomeomorphHom
end MulAction

namespace Homeomorph
section MulActionBridge
variable {G X : Type*} [Group G] [TopologicalSpace X]

/-- The `MulAction G X` induced by `φ : G →* (X ≃ₜ X)`, acting by `g • x = φ g x`. -/
@[instance_reducible]
def mulActionOfHom (φ : G →* (X ≃ₜ X)) : MulAction G X where
  smul g x := φ g x
  one_smul x := by change (φ 1) x = x; rw [map_one, Homeomorph.one_apply]
  mul_smul g h x := by change (φ (g * h)) x = (φ g) ((φ h) x); rw [map_mul, Homeomorph.mul_apply]

theorem mulActionOfHom_smul (φ : G →* (X ≃ₜ X)) (g : G) (x : X) :
    @SMul.smul G X (mulActionOfHom φ).toSMul g x = φ g x := rfl

/-- Every group homomorphism `φ : G →* (X ≃ₜ X)` acts continuously on `X`. -/
theorem continuousConstSMul_of_hom (φ : G →* (X ≃ₜ X)) :
    @ContinuousConstSMul G X _ (mulActionOfHom φ).toSMul :=
  let _ : MulAction G X := mulActionOfHom φ
  ⟨fun g ↦ (φ g).continuous⟩

@[simp] theorem toHomeomorphHom_mulActionOfHom (φ : G →* (X ≃ₜ X)) :
    @MulAction.toHomeomorphHom G X _ _ (mulActionOfHom φ) (continuousConstSMul_of_hom φ) = φ := by
  ext g x; rfl

@[simp] theorem mulActionOfHom_toHomeomorphHom [MulAction G X] [ContinuousConstSMul G X] :
    mulActionOfHom (MulAction.toHomeomorphHom G X) = ‹MulAction G X› := by ext g x; rfl
end MulActionBridge

section ZpowHom
variable {X : Type*} [TopologicalSpace X]

/-- Canonical group homomorphism `Multiplicative ℤ →* (X ≃ₜ X)` sending `g` to
`f ^ Multiplicative.toAdd g`. -/
def zpowHom (f : X ≃ₜ X) : Multiplicative ℤ →* (X ≃ₜ X) where
  toFun g := f ^ Multiplicative.toAdd g
  map_one' := by simp
  map_mul' g h := by rw [toAdd_mul, zpow_add]

theorem zpowHom_def (f : X ≃ₜ X) (g : Multiplicative ℤ) :
    zpowHom f g = f ^ Multiplicative.toAdd g := rfl

@[simp, grind =] theorem zpowHom_apply (f : X ≃ₜ X) (g : Multiplicative ℤ) :
    zpowHom f g = f ^ Multiplicative.toAdd g := rfl
end ZpowHom
end Homeomorph

/-! ### 2. Metric and Uniform Expansive Group Actions -/

namespace MulAction
section MetricExpansivity

/-- Metric expansivity of an action of `G` on `X` with constant `c : ℝ`: `0 < c` and every pair of
distinct points is separated strictly beyond `c` by some `g : G`. -/
def IsExpansiveWith (G : Type*) {X : Type*} [PseudoMetricSpace X] [SMul G X] (c : ℝ) : Prop :=
  0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, c < dist (g • x) (g • y)

theorem isExpansiveWith_def (G : Type*) {X : Type*} [PseudoMetricSpace X] [SMul G X] (c : ℝ) :
    IsExpansiveWith G (X := X) c =
      (0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, c < dist (g • x) (g • y)) := rfl

@[simp, grind =] theorem isExpansiveWith_iff {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    {c : ℝ} : IsExpansiveWith G (X := X) c ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, c < dist (g • x) (g • y) := Iff.rfl

/-- Contrapositive characterization of `MulAction.IsExpansiveWith`. -/
theorem isExpansiveWith_iff_forall_le {G X : Type*} [PseudoMetricSpace X] [SMul G X] {c : ℝ} :
    IsExpansiveWith G (X := X) c ↔
      0 < c ∧ ∀ ⦃x y : X⦄, (∀ g : G, dist (g • x) (g • y) ≤ c) → x = y := by
  refine and_congr_right' ⟨fun h x y hle ↦ ?_, fun h x y hne ↦ ?_⟩
  · by_contra hne; obtain ⟨g, hg⟩ := h hne; exact (hle g).not_gt hg
  · by_contra! hle; exact hne (h hle)

/-- Monotonicity of `MulAction.IsExpansiveWith` in the positive threshold `c`. -/
theorem IsExpansiveWith.mono {G X : Type*} [PseudoMetricSpace X] [SMul G X] {c c' : ℝ}
    (h : IsExpansiveWith G (X := X) c) (hc' : 0 < c') (hle : c' ≤ c) :
    IsExpansiveWith G (X := X) c' :=
  ⟨hc', fun _ _ hne ↦ let ⟨g, hg⟩ := h.2 hne; ⟨g, lt_of_le_of_lt hle hg⟩⟩

/-- Metric expansivity of an action of `G` on `X`: existence of an expansivity constant `c > 0`. -/
def IsExpansive (G X : Type*) [PseudoMetricSpace X] [SMul G X] : Prop :=
  ∃ c : ℝ, IsExpansiveWith G (X := X) c

theorem isExpansive_def (G X : Type*) [PseudoMetricSpace X] [SMul G X] :
    IsExpansive G X = ∃ c : ℝ, IsExpansiveWith G (X := X) c := rfl

@[simp, grind =] theorem isExpansive_iff {G X : Type*} [PseudoMetricSpace X] [SMul G X] :
    IsExpansive G X ↔ ∃ c : ℝ, IsExpansiveWith G (X := X) c := Iff.rfl

/-- Non-strict separation characterization of `MulAction.IsExpansive`. -/
theorem isExpansive_iff_exists_le {G X : Type*} [PseudoMetricSpace X] [SMul G X] :
    IsExpansive G X ↔ ∃ c > 0, ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, c ≤ dist (g • x) (g • y) := by
  refine ⟨fun ⟨c, hc, hexp⟩ ↦ ⟨c, hc, fun _ _ hne ↦ let ⟨g, hg⟩ := hexp hne; ⟨g, hg.le⟩⟩,
    fun ⟨c, hc, hexp⟩ ↦ ⟨c / 2, half_pos hc, fun _ _ hne ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := hexp hne; exact ⟨g, lt_of_lt_of_le (half_lt_self hc) hg⟩

private lemma bddAbove_range_dist_smul {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) (x y : X) :
    BddAbove (Set.range fun g : G ↦ dist (g • x) (g • y)) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
  exact ⟨C, fun _ ⟨_, h⟩ ↦ h ▸ hC (Set.mem_univ _) (Set.mem_univ _)⟩

/-- Bounded-space `sSup` characterization of `MulAction.IsExpansiveWith`. -/
theorem isExpansiveWith_iff_lt_sSup {G X : Type*} [Nonempty G] [PseudoMetricSpace X] [SMul G X]
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) {c : ℝ} :
    IsExpansiveWith G (X := X) c ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → c < sSup (Set.range fun g : G ↦ dist (g • x) (g • y)) := by
  refine and_congr_right' (forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_)
  rw [lt_csSup_iff (bddAbove_range_dist_smul hbdd x y) (Set.range_nonempty _)]
  simp only [Set.mem_range, exists_exists_eq_and]

/-- Bounded-space `⨆` characterization of `MulAction.IsExpansiveWith`. -/
theorem isExpansiveWith_iff_lt_iSup {G X : Type*} [Nonempty G] [PseudoMetricSpace X] [SMul G X]
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) {c : ℝ} :
    IsExpansiveWith G (X := X) c ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → c < ⨆ g : G, dist (g • x) (g • y) :=
  isExpansiveWith_iff_lt_sSup hbdd

/-- Compact-space `sSup` characterization of `MulAction.IsExpansiveWith`. -/
theorem isExpansiveWith_iff_lt_sSup_of_compactSpace {G X : Type*} [Nonempty G]
    [PseudoMetricSpace X] [CompactSpace X] [SMul G X] {c : ℝ} :
    IsExpansiveWith G (X := X) c ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → c < sSup (Set.range fun g : G ↦ dist (g • x) (g • y)) :=
  isExpansiveWith_iff_lt_sSup isCompact_univ.isBounded

/-- Compact-space `⨆` characterization of `MulAction.IsExpansiveWith`. -/
theorem isExpansiveWith_iff_lt_iSup_of_compactSpace {G X : Type*} [Nonempty G]
    [PseudoMetricSpace X] [CompactSpace X] [SMul G X] {c : ℝ} :
    IsExpansiveWith G (X := X) c ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → c < ⨆ g : G, dist (g • x) (g • y) :=
  isExpansiveWith_iff_lt_iSup isCompact_univ.isBounded
end MetricExpansivity
end MulAction

namespace Homeomorph
section HomExpansivity
variable {G X : Type*} [Group G] [PseudoMetricSpace X]

/-- Metric expansivity with constant `c : ℝ` for `φ : G →* (X ≃ₜ X)`. -/
def IsExpansiveActionWith (φ : G →* (X ≃ₜ X)) (c : ℝ) : Prop :=
  0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, c < dist (φ g x) (φ g y)

theorem isExpansiveActionWith_def (φ : G →* (X ≃ₜ X)) (c : ℝ) :
    IsExpansiveActionWith φ c =
      (0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, c < dist (φ g x) (φ g y)) := rfl

@[simp, grind =] theorem isExpansiveActionWith_iff {φ : G →* (X ≃ₜ X)} {c : ℝ} :
    IsExpansiveActionWith φ c ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, c < dist (φ g x) (φ g y) := Iff.rfl

/-- Metric expansivity for a continuous group action `φ : G →* (X ≃ₜ X)`. -/
def IsExpansiveAction (φ : G →* (X ≃ₜ X)) : Prop := ∃ c : ℝ, IsExpansiveActionWith φ c

theorem isExpansiveAction_def (φ : G →* (X ≃ₜ X)) :
    IsExpansiveAction φ = ∃ c : ℝ, IsExpansiveActionWith φ c := rfl

@[simp, grind =] theorem isExpansiveAction_iff {φ : G →* (X ≃ₜ X)} :
    IsExpansiveAction φ ↔ ∃ c : ℝ, IsExpansiveActionWith φ c := Iff.rfl

/-- Equivalence between `MulAction.IsExpansiveWith` under `Homeomorph.mulActionOfHom φ` and
`Homeomorph.IsExpansiveActionWith φ`. -/
@[simp high] theorem isExpansiveWith_mulActionOfHom_iff (φ : G →* (X ≃ₜ X)) {c : ℝ} :
    @MulAction.IsExpansiveWith G X _ (mulActionOfHom φ).toSMul c ↔ IsExpansiveActionWith φ c :=
  Iff.rfl

/-- Equivalence between `MulAction.IsExpansive` under `Homeomorph.mulActionOfHom φ` and
`Homeomorph.IsExpansiveAction φ`. -/
@[simp high] theorem isExpansive_mulActionOfHom_iff (φ : G →* (X ≃ₜ X)) :
    @MulAction.IsExpansive G X _ (mulActionOfHom φ).toSMul ↔ IsExpansiveAction φ := Iff.rfl

/-- Equivalence between `Homeomorph.IsExpansiveActionWith (MulAction.toHomeomorphHom G X)` and
`MulAction.IsExpansiveWith`. -/
@[simp high] theorem isExpansiveActionWith_toHomeomorphHom_iff [MulAction G X]
    [ContinuousConstSMul G X] {c : ℝ} :
    IsExpansiveActionWith (MulAction.toHomeomorphHom G X) c ↔
      MulAction.IsExpansiveWith G (X := X) c := Iff.rfl

/-- Equivalence between `Homeomorph.IsExpansiveAction (MulAction.toHomeomorphHom G X)` and
`MulAction.IsExpansive`. -/
@[simp high] theorem isExpansiveAction_toHomeomorphHom_iff [MulAction G X]
    [ContinuousConstSMul G X] :
    IsExpansiveAction (MulAction.toHomeomorphHom G X) ↔ MulAction.IsExpansive G X := Iff.rfl

/-- Supremum (`sSup`) characterization of `Homeomorph.IsExpansiveActionWith` on compact spaces. -/
theorem isExpansiveActionWith_iff_lt_sSup_of_compactSpace [CompactSpace X] (φ : G →* (X ≃ₜ X))
    {c : ℝ} : IsExpansiveActionWith φ c ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → c < sSup (Set.range fun g : G ↦ dist (φ g x) (φ g y)) := by
  let _ : MulAction G X := mulActionOfHom φ
  exact MulAction.isExpansiveWith_iff_lt_sSup_of_compactSpace

/-- Indexed supremum (`⨆`) characterization of `Homeomorph.IsExpansiveActionWith` on compact
spaces. -/
theorem isExpansiveActionWith_iff_lt_iSup_of_compactSpace [CompactSpace X] (φ : G →* (X ≃ₜ X))
    {c : ℝ} : IsExpansiveActionWith φ c ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → c < ⨆ g : G, dist (φ g x) (φ g y) :=
  isExpansiveActionWith_iff_lt_sSup_of_compactSpace φ
end HomExpansivity

section ZpowExpansivity
variable {X : Type*} [PseudoMetricSpace X]

/-- `Homeomorph.zpowHom f` is expansive with constant `c` iff `f` is two-sided expansive with `c`.
-/
@[simp high] theorem isExpansiveActionWith_zpowHom_iff (f : X ≃ₜ X) {c : ℝ} :
    IsExpansiveActionWith (zpowHom f) c ↔ Dynamics.IsTwoSidedExpansiveWith c f := by
  rw [isExpansiveActionWith_iff, Dynamics.isTwoSidedExpansiveWith_iff_exists_gt]
  refine and_congr_right' (forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_)
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨Multiplicative.toAdd g, by simpa only [zpowHom_apply] using hg⟩,
    fun ⟨n, hn⟩ ↦ ⟨Multiplicative.ofAdd n, by simpa only [zpowHom_apply, toAdd_ofAdd] using hn⟩⟩

/-- `Homeomorph.zpowHom f` is expansive iff `f` is two-sided expansive. -/
@[simp high] theorem isExpansiveAction_zpowHom_iff (f : X ≃ₜ X) :
    IsExpansiveAction (zpowHom f) ↔ Dynamics.IsTwoSidedExpansive f :=
  exists_congr fun _ ↦ isExpansiveActionWith_zpowHom_iff f
end ZpowExpansivity
end Homeomorph

namespace MulAction
section UniformExpansivityAndInvariance

/-- Uniform expansivity of an action of `G` on `X` with entourage `V ∈ uniformity X`. -/
def IsUniformExpansiveWith (G : Type*) {X : Type*} [UniformSpace X] [SMul G X]
    (V : Set (X × X)) : Prop :=
  V ∈ uniformity X ∧ ∀ ⦃x y : X⦄, (∀ g : G, (g • x, g • y) ∈ V) → x = y

theorem isUniformExpansiveWith_def (G : Type*) {X : Type*} [UniformSpace X] [SMul G X]
    (V : Set (X × X)) : IsUniformExpansiveWith G (X := X) V =
      (V ∈ uniformity X ∧ ∀ ⦃x y : X⦄, (∀ g : G, (g • x, g • y) ∈ V) → x = y) := rfl

@[simp, grind =] theorem isUniformExpansiveWith_iff {G X : Type*} [UniformSpace X] [SMul G X]
    {V : Set (X × X)} : IsUniformExpansiveWith G (X := X) V ↔
      V ∈ uniformity X ∧ ∀ ⦃x y : X⦄, (∀ g : G, (g • x, g • y) ∈ V) → x = y := Iff.rfl

/-- Uniform expansivity of an action of `G` on `X`: existence of an expansive entourage. -/
def IsUniformExpansive (G X : Type*) [UniformSpace X] [SMul G X] : Prop :=
  ∃ V : Set (X × X), IsUniformExpansiveWith G (X := X) V

theorem isUniformExpansive_def (G X : Type*) [UniformSpace X] [SMul G X] :
    IsUniformExpansive G X = ∃ V : Set (X × X), IsUniformExpansiveWith G (X := X) V := rfl

@[simp, grind =] theorem isUniformExpansive_iff {G X : Type*} [UniformSpace X] [SMul G X] :
    IsUniformExpansive G X ↔ ∃ V : Set (X × X), IsUniformExpansiveWith G (X := X) V := Iff.rfl

/-- Metric expansivity on a pseudometric space is equivalent to uniform expansivity. -/
theorem isExpansive_iff_isUniformExpansive {G X : Type*} [PseudoMetricSpace X] [SMul G X] :
    IsExpansive G X ↔ IsUniformExpansive G X := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨V, hV, hexp⟩ ↦ ?_⟩
  · obtain ⟨hc_pos, hforall⟩ := isExpansiveWith_iff_forall_le.mp hc
    exact ⟨{p : X × X | dist p.1 p.2 ≤ c},
      Metric.mem_uniformity_dist.mpr ⟨c, hc_pos, fun {_ _} hlt ↦ hlt.le⟩, fun _ _ hxy ↦ hforall hxy⟩
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hV
    exact ⟨ε / 2, isExpansiveWith_iff_forall_le.mpr ⟨half_pos hε,
      fun _ _ hle ↦ hexp fun g ↦ hsub (lt_of_le_of_lt (hle g) (half_lt_self hε))⟩⟩

private lemma isUniformExpansive_of_uniformEquiv_right {G X Y : Type*}
    [UniformSpace X] [UniformSpace Y] [SMul G X] [SMul G Y] {e : X ≃ᵤ Y}
    (hequiv : ∀ (g : G) (x : X), e (g • x) = g • e x) (hY : IsUniformExpansive G Y) :
    IsUniformExpansive G X := by
  obtain ⟨W, hW, hexp⟩ := hY
  refine ⟨Prod.map e e ⁻¹' W, e.uniformContinuous hW, fun x y hxy ↦ e.injective (hexp fun g ↦ ?_)⟩
  have hg := hxy g; simp only [Set.mem_preimage, Prod.map_apply] at hg
  rwa [hequiv g x, hequiv g y] at hg

/-- Uniform expansivity of a `G`-action is invariant under `G`-equivariant uniform isomorphisms. -/
theorem isUniformExpansive_iff_of_uniformEquiv {G X Y : Type*}
    [UniformSpace X] [UniformSpace Y] [SMul G X] [SMul G Y] (e : X ≃ᵤ Y)
    (hequiv : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsUniformExpansive G X ↔ IsUniformExpansive G Y := by
  refine ⟨isUniformExpansive_of_uniformEquiv_right (e := e.symm) fun g y ↦ e.injective ?_,
    isUniformExpansive_of_uniformEquiv_right hequiv⟩
  rw [e.apply_symm_apply, hequiv, e.apply_symm_apply]

/-- On compact pseudometric spaces, metric expansivity is invariant under `G`-equivariant
homeomorphisms. -/
theorem isExpansive_iff_of_homeomorph_compactSpace {G X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    [SMul G X] [SMul G Y] (h : X ≃ₜ Y) (hequiv : ∀ (g : G) (x : X), h (g • x) = g • h x) :
    IsExpansive G X ↔ IsExpansive G Y := by
  let uEquiv : X ≃ᵤ Y :=
    { toEquiv := h.toEquiv
      uniformContinuous_toFun := CompactSpace.uniformContinuous_of_continuous h.continuous
      uniformContinuous_invFun := CompactSpace.uniformContinuous_of_continuous h.symm.continuous }
  rw [isExpansive_iff_isUniformExpansive, isExpansive_iff_isUniformExpansive]
  exact isUniformExpansive_iff_of_uniformEquiv uEquiv hequiv

private lemma isUniformExpansive_of_uniformSpace_eq_topologicalSpace {G X : Type*} [SMul G X]
    (u₁ u₂ : UniformSpace X) (htop : u₁.toTopologicalSpace = u₂.toTopologicalSpace)
    (hcomp : @CompactSpace X u₂.toTopologicalSpace) (h₁ : @IsUniformExpansive G X u₁ _) :
    @IsUniformExpansive G X u₂ _ := by
  obtain ⟨V, hV, hexp⟩ := h₁
  have hcont₂₁ : @Continuous X X u₂.toTopologicalSpace u₁.toTopologicalSpace id :=
    @continuous_def X X u₂.toTopologicalSpace u₁.toTopologicalSpace id |>.mpr fun s hs ↦
      htop.symm ▸ hs
  have huc₂₁ : @UniformContinuous X X u₂ u₁ id :=
    @CompactSpace.uniformContinuous_of_continuous X X u₂ u₁ hcomp id hcont₂₁
  exact ⟨V, huc₂₁ hV, hexp⟩

/-- Compatible-pseudometric invariance of `MulAction.IsExpansive` on compact spaces. -/
theorem isExpansive_iff_of_pseudoMetricSpace_eq_topologicalSpace {G X : Type*} [SMul G X]
    (m₁ m₂ : PseudoMetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) :
    @IsExpansive G X m₁ _ ↔ @IsExpansive G X m₂ _ := by
  rw [@isExpansive_iff_isUniformExpansive G X m₁ _, @isExpansive_iff_isUniformExpansive G X m₂ _]
  exact ⟨isUniformExpansive_of_uniformSpace_eq_topologicalSpace m₁.toUniformSpace
      m₂.toUniformSpace htop (htop ▸ hcomp),
    isUniformExpansive_of_uniformSpace_eq_topologicalSpace m₂.toUniformSpace
      m₁.toUniformSpace htop.symm hcomp⟩

/-- Compatible-metric invariance: if `m₁ m₂ : MetricSpace X` induce the same compact topology on
`X`, then `MulAction.IsExpansive G X` holds for `m₁` if and only if it holds for `m₂`. -/
theorem isExpansive_iff_of_metricSpace_eq_topologicalSpace {G X : Type*} [SMul G X]
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) :
    @IsExpansive G X m₁.toPseudoMetricSpace _ ↔ @IsExpansive G X m₂.toPseudoMetricSpace _ :=
  isExpansive_iff_of_pseudoMetricSpace_eq_topologicalSpace m₁.toPseudoMetricSpace
    m₂.toPseudoMetricSpace htop hcomp
end UniformExpansivityAndInvariance
end MulAction

/-! ### 3. Frink's Metrization Lemma and Meyerovitch–Tsukamoto's Compatible Hyperbolic Metric -/

namespace Metric

/-- **Frink's Metrization Lemma**: for any symmetric nonnegative point-separating
$2$-quasi-ultrametric `ρ : X → X → ℝ`, `D := Metric.chainInfDist ρ` is a genuine metric on `X`
satisfying `(1 / 4) * ρ x y ≤ D x y ≤ ρ x y` for all `x, y : X`. -/
theorem exists_dist_quarter_le_and_le_of_quasiUltrametric {X : Type*} {ρ : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ ρ x y) (hcomm : ∀ x y, ρ x y = ρ y x)
    (hzero : ∀ x y, ρ x y = 0 ↔ x = y)
    (hquasi : ∀ x y z, ρ x z ≤ 2 * max (ρ x y) (ρ y z)) :
    ∃ D : X → X → ℝ,
      (∀ x, D x x = 0) ∧ (∀ x y, D x y = D y x) ∧ (∀ x y z, D x z ≤ D x y + D y z) ∧
      (∀ x y, D x y = 0 ↔ x = y) ∧ ∀ x y, (1 / 4 : ℝ) * ρ x y ≤ D x y ∧ D x y ≤ ρ x y := by
  have hself : ∀ x, ρ x x = 0 := fun x ↦ (hzero x x).mpr rfl
  refine ⟨chainInfDist ρ, chainInfDist_self hnonneg, chainInfDist_comm hcomm,
    chainInfDist_triangle hnonneg,
    fun x y ↦ ⟨fun hD0 ↦ ?_, fun hxy ↦ hxy ▸ chainInfDist_self hnonneg x⟩,
    fun x y ↦ ⟨quarter_mul_le_chainInfDist hnonneg hself hquasi x y, chainInfDist_le hnonneg x y⟩⟩
  have hle0 : (1 / 4 : ℝ) * ρ x y ≤ 0 :=
    hD0 ▸ quarter_mul_le_chainInfDist hnonneg hself hquasi x y
  exact (hzero x y).mp (le_antisymm (by linarith) (hnonneg x y))

end Metric

namespace MulAction
section SeparationWordTimeAndPremetric
variable {G X : Type*} [Group G] [PseudoMetricSpace X] [SMul G X]

/-- Minimal positive word-length radius `n ≥ 1` at which some `g ∈ Subgroup.closure (S : Set G)`
with `Group.wordLength (S : Set G) g ≤ n` separates `g • x` and `g • y` by at least `c` (defaulting
to `0` when no such radius exists). -/
noncomputable def separationWordTime (S : Finset G) (c : ℝ) (x y : X) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ ∃ g : G, g ∈ Subgroup.closure (S : Set G) ∧
      Group.wordLength (S : Set G) g ≤ n ∧ c ≤ dist (g • x) (g • y)
    then Nat.find h else 0

theorem separationWordTime_def (S : Finset G) (c : ℝ) (x y : X) :
    separationWordTime S c x y = by
      classical
      exact if h : ∃ n : ℕ, 1 ≤ n ∧ ∃ g : G, g ∈ Subgroup.closure (S : Set G) ∧
          Group.wordLength (S : Set G) g ≤ n ∧ c ≤ dist (g • x) (g • y)
        then Nat.find h else 0 := rfl

theorem separationWordTime_comm (S : Finset G) (c : ℝ) (x y : X) :
    separationWordTime S c x y = separationWordTime S c y x := by
  classical
  have hiff : ∀ n : ℕ,
      (1 ≤ n ∧ ∃ g : G, g ∈ Subgroup.closure (S : Set G) ∧
          Group.wordLength (S : Set G) g ≤ n ∧ c ≤ dist (g • x) (g • y)) ↔
        (1 ≤ n ∧ ∃ g : G, g ∈ Subgroup.closure (S : Set G) ∧
          Group.wordLength (S : Set G) g ≤ n ∧ c ≤ dist (g • y) (g • x)) := fun _ ↦
    and_congr_right' (exists_congr fun g ↦ by rw [dist_comm (g • x) (g • y)])
  simp_rw [separationWordTime_def, hiff]

private lemma separationWordTime_exists {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {c : ℝ} (hexp : IsExpansiveWith G (X := X) c) {x y : X} (hne : x ≠ y) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ g : G, g ∈ Subgroup.closure (S : Set G) ∧
      Group.wordLength (S : Set G) g ≤ n ∧ c ≤ dist (g • x) (g • y) := by
  obtain ⟨g, hg⟩ := hexp.2 hne
  exact ⟨max (Group.wordLength (S : Set G) g) 1, le_max_right _ _, g,
    hS ▸ Subgroup.mem_top g, le_max_left _ _, hg.le⟩

/-- For `x ≠ y` under an expansive action, `1 ≤ separationWordTime S c x y` and some `g` of word
length at most `separationWordTime S c x y` separates `g • x` and `g • y` by at least `c`. -/
theorem separationWordTime_spec_of_ne {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {c : ℝ} (hexp : IsExpansiveWith G (X := X) c) {x y : X} (hne : x ≠ y) :
    1 ≤ separationWordTime S c x y ∧ ∃ g : G, g ∈ Subgroup.closure (S : Set G) ∧
      Group.wordLength (S : Set G) g ≤ separationWordTime S c x y ∧ c ≤ dist (g • x) (g • y) := by
  classical
  have hex := separationWordTime_exists hS hexp hne
  have hdef : separationWordTime S c x y = Nat.find hex := dite_eq_left hex
  exact hdef ▸ Nat.find_spec hex

/-- Minimality of `MulAction.separationWordTime`. -/
theorem separationWordTime_le {S : Finset G} {c : ℝ} {x y : X} {n : ℕ} (hn : 1 ≤ n) {g : G}
    (hg_cl : g ∈ Subgroup.closure (S : Set G)) (hg_len : Group.wordLength (S : Set G) g ≤ n)
    (hdist : c ≤ dist (g • x) (g • y)) : separationWordTime S c x y ≤ n := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ h : G, h ∈ Subgroup.closure (S : Set G) ∧
      Group.wordLength (S : Set G) h ≤ m ∧ c ≤ dist (h • x) (h • y) :=
    ⟨n, hn, g, hg_cl, hg_len, hdist⟩
  rw [separationWordTime_def, dite_eq_left hex]
  exact Nat.find_min' hex ⟨hn, g, hg_cl, hg_len, hdist⟩

/-- The separation premetric $\rho(x, y) = \alpha^{-n(x, y)}$ ($x \neq y$, and $0$ on the diagonal)
associated with `S : Finset G`, expansivity threshold `c : ℝ`, and base `α : ℝ`. -/
noncomputable def separationPremetric (S : Finset G) (c α : ℝ) (x y : X) : ℝ := by
  classical exact if x = y then 0 else α ^ (-(separationWordTime S c x y : ℤ))

theorem separationPremetric_def (S : Finset G) (c α : ℝ) (x y : X) :
    separationPremetric S c α x y = by
      classical exact if x = y then 0 else α ^ (-(separationWordTime S c x y : ℤ)) := rfl

@[simp, grind =] theorem separationPremetric_self (S : Finset G) (c α : ℝ) (x : X) :
    separationPremetric S c α x x = 0 := by classical simp [separationPremetric_def]

theorem separationPremetric_of_ne (S : Finset G) (c α : ℝ) {x y : X} (hne : x ≠ y) :
    separationPremetric S c α x y = α ^ (-(separationWordTime S c x y : ℤ)) := by
  classical rw [separationPremetric_def, ite_eq_right hne]

/-- Property 1 (Symmetry): `MulAction.separationPremetric` is symmetric. -/
theorem separationPremetric_comm (S : Finset G) (c α : ℝ) (x y : X) :
    separationPremetric S c α x y = separationPremetric S c α y x := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · rw [separationPremetric_of_ne S c α hne, separationPremetric_of_ne S c α hne.symm,
      separationWordTime_comm]

/-- Property 2a (Nonnegativity): `0 ≤ MulAction.separationPremetric S c α x y` for `0 ≤ α`. -/
theorem separationPremetric_nonneg (S : Finset G) (c : ℝ) {α : ℝ} (hα : 0 ≤ α) (x y : X) :
    0 ≤ separationPremetric S c α x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · rw [separationPremetric_of_ne S c α hne]; exact zpow_nonneg hα _

theorem separationPremetric_pos_of_ne (S : Finset G) (c : ℝ) {α : ℝ} (hα : 0 < α) {x y : X}
    (hne : x ≠ y) : 0 < separationPremetric S c α x y := by
  rw [separationPremetric_of_ne S c α hne]; exact zpow_pos hα _

/-- Property 2b (Zero-diagonal characterization): for `0 < α`,
`MulAction.separationPremetric S c α x y = 0` iff `x = y`. -/
@[simp, grind =] theorem separationPremetric_eq_zero_iff (S : Finset G) (c : ℝ) {α : ℝ}
    (hα : 0 < α) (x y : X) : separationPremetric S c α x y = 0 ↔ x = y :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (separationPremetric_pos_of_ne S c hα hne).ne' h0,
    fun hxy ↦ hxy ▸ separationPremetric_self S c α x⟩

theorem separationPremetric_le_one (S : Finset G) (c : ℝ) {α : ℝ} (hα : 1 ≤ α) (x y : X) :
    separationPremetric S c α x y ≤ 1 := by
  rcases eq_or_ne x y with rfl | hne
  · rw [separationPremetric_self]; exact zero_le_one
  · rw [separationPremetric_of_ne S c α hne]
    exact zpow_le_one_of_nonpos₀ hα (neg_nonpos.mpr (Nat.cast_nonneg _))

/-- Explicit `Filter.IsBoundedUnder` upper bound for `MulAction.separationPremetric` (`1 ≤ α`). -/
theorem isBoundedUnder_separationPremetric {ι : Type*} (S : Finset G) (c : ℝ) {α : ℝ} (hα : 1 ≤ α)
    (F : Filter ι) (xk yk : ι → X) :
    IsBoundedUnder (· ≤ ·) F (fun k ↦ separationPremetric S c α (xk k) (yk k)) :=
  isBoundedUnder_of ⟨1, fun k ↦ separationPremetric_le_one S c hα (xk k) (yk k)⟩

/-- Explicit `Filter.IsCoboundedUnder` lower bound for `MulAction.separationPremetric` (`0 ≤ α`). -/
theorem isCoboundedUnder_separationPremetric {ι : Type*} (S : Finset G) (c : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (F : Filter ι) [NeBot F] (xk yk : ι → X) :
    IsCoboundedUnder (· ≤ ·) F (fun k ↦ separationPremetric S c α (xk k) (yk k)) :=
  isCoboundedUnder_le_of_le F fun k ↦ separationPremetric_nonneg S c hα (xk k) (yk k)
end SeparationWordTimeAndPremetric

section SeparationMulActionProperties
variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]

theorem separationWordTime_eq_one_of_le_dist (S : Finset G) {c : ℝ} {x y : X}
    (hdist : c ≤ dist x y) : separationWordTime S c x y = 1 := by
  classical
  have h1 : c ≤ dist ((1 : G) • x) ((1 : G) • y) := by simpa only [one_smul] using hdist
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ h : G, h ∈ Subgroup.closure (S : Set G) ∧
      Group.wordLength (S : Set G) h ≤ m ∧ c ≤ dist (h • x) (h • y) :=
    ⟨1, le_rfl, 1, Subgroup.one_mem _, by simp, h1⟩
  refine le_antisymm (separationWordTime_le le_rfl (Subgroup.one_mem _) (by simp) h1) ?_
  rw [separationWordTime_def, dite_eq_left hex]; exact (Nat.find_spec hex).1

/-- Property 3 ($2$-quasi-ultrametric inequality): `ρ x z ≤ 2 * max (ρ x y) (ρ y z)`. -/
theorem separationPremetric_quasiUltrametric {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {c : ℝ} (hexp : IsExpansiveWith G (X := X) c) {l : ℕ}
    (hl : ∀ ⦃x y : X⦄, c / 2 ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ l ∧ c ≤ dist (g • x) (g • y))
    {α : ℝ} (hα : 1 < α) (hαl : α ^ l < 2) (x y z : X) :
    separationPremetric S c α x z ≤
      2 * max (separationPremetric S c α x y) (separationPremetric S c α y z) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hnonneg := separationPremetric_nonneg (X := X) S c hα_pos.le
  rcases eq_or_ne x z with rfl | hxz
  · rw [separationPremetric_self]; exact mul_nonneg zero_le_two (le_max_of_le_left (hnonneg x y))
  · rcases eq_or_ne x y with rfl | hxy
    · linarith [le_max_right (separationPremetric S c α x x) (separationPremetric S c α x z),
        hnonneg x z]
    · rcases eq_or_ne y z with rfl | hyz
      · linarith [le_max_left (separationPremetric S c α x y) (separationPremetric S c α y y),
          hnonneg x y]
      · obtain ⟨hm1, g, _, hg_len, hg_dist⟩ := separationWordTime_spec_of_ne hS hexp hxz
        set m := separationWordTime S c x z
        have htri : c ≤ dist (g • x) (g • y) + dist (g • y) (g • z) :=
          hg_dist.trans (dist_triangle (g • x) (g • y) (g • z))
        have hhalf : c / 2 ≤ dist (g • x) (g • y) ∨ c / 2 ≤ dist (g • y) (g • z) := by
          by_contra! hlt; linarith
        have hstep : ∀ {u v : X}, u ≠ v → c / 2 ≤ dist (g • u) (g • v) →
            separationPremetric S c α x z ≤ 2 * separationPremetric S c α u v := by
          intro u v huv hguv
          obtain ⟨h, hh_len, hh_dist⟩ := hl hguv
          rw [← mul_smul, ← mul_smul] at hh_dist
          have hmul_len : Group.wordLength (S : Set G) (h * g) ≤ m + l :=
            (Group.wordLength_mul_le hS h g).trans ((Nat.add_le_add hh_len hg_len).trans_eq
              (Nat.add_comm l m))
          have htime_le : separationWordTime S c u v ≤ m + l :=
            separationWordTime_le (hm1.trans (Nat.le_add_right m l))
              (hS ▸ Subgroup.mem_top (h * g)) hmul_len hh_dist
          have hzpow_le : α ^ (-((m + l : ℕ) : ℤ)) ≤ α ^ (-(separationWordTime S c u v : ℤ)) :=
            zpow_le_zpow_right₀ hα.le (by omega)
          rw [separationPremetric_of_ne S c α hxz, separationPremetric_of_ne S c α huv]
          have hsplit : α ^ (-((m + l : ℕ) : ℤ)) * α ^ l = α ^ (-(m : ℤ)) := by
            rw [← zpow_natCast α l, ← zpow_add₀ hα_pos.ne']; congr 1; omega
          calc α ^ (-(m : ℤ)) = α ^ (-((m + l : ℕ) : ℤ)) * α ^ l := hsplit.symm
            _ ≤ α ^ (-((m + l : ℕ) : ℤ)) * 2 :=
                mul_le_mul_of_nonneg_left hαl.le (zpow_nonneg hα_pos.le _)
            _ ≤ α ^ (-(separationWordTime S c u v : ℤ)) * 2 :=
                mul_le_mul_of_nonneg_right hzpow_le zero_le_two
            _ = 2 * α ^ (-(separationWordTime S c u v : ℤ)) := mul_comm _ _
        rcases hhalf with hxy_half | hyz_half
        · exact (hstep hxy hxy_half).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
        · exact (hstep hyz hyz_half).trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
end SeparationMulActionProperties

section SeparationContinuousProperties
variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [ContinuousConstSMul G X]

private lemma eventually_separationPremetric_le_zpow_neg {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {c : ℝ} (hexp : IsExpansiveWith G (X := X) c)
    {α : ℝ} (hα : 1 < α) {xk yk : ℕ → X} {x y : X} (hx : Tendsto xk atTop (𝓝 x))
    (hy : Tendsto yk atTop (𝓝 y)) (m : ℕ)
    (hball : ∀ g : G, Group.wordLength (S : Set G) g ≤ m → dist (g • x) (g • y) < c) :
    ∀ᶠ k in atTop, separationPremetric S c α (xk k) (yk k) ≤ α ^ (-((m + 1 : ℕ) : ℤ)) := by
  classical
  have hall : ∀ᶠ k in atTop, ∀ g ∈ Group.wordBall S m, dist (g • xk k) (g • yk k) < c :=
    (eventually_all_finset (Group.wordBall S m)).mpr fun g hg ↦
      ((hx.const_smul g).dist (hy.const_smul g)).eventually
        (gt_mem_nhds (hball g (Group.mem_wordBall_iff.mp hg).2))
  filter_upwards [hall] with k hk
  rcases eq_or_ne (xk k) (yk k) with heq | hne
  · rw [heq, separationPremetric_self]; exact zpow_nonneg (zero_lt_one.trans hα).le _
  · obtain ⟨_, g, hg_cl, hg_len, hg_dist⟩ := separationWordTime_spec_of_ne hS hexp hne
    have hgt_m : m < separationWordTime S c (xk k) (yk k) := by
      by_contra! hle_m
      exact (hk g (Group.mem_wordBall_iff.mpr ⟨hg_cl, hg_len.trans hle_m⟩)).not_ge hg_dist
    rw [separationPremetric_of_ne S c α hne]; exact zpow_le_zpow_right₀ hα.le (by omega)

/-- Property 4 (Sequential upper semicontinuity): if `xk → x` and `yk → y`, then
`limsup (fun k ↦ separationPremetric S c α (xk k) (yk k)) atTop ≤ separationPremetric S c α x y`.
-/
theorem limsup_separationPremetric_le {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {c : ℝ} (hexp : IsExpansiveWith G (X := X) c) {α : ℝ} (hα : 1 < α) {xk yk : ℕ → X} {x y : X}
    (hx : Tendsto xk atTop (𝓝 x)) (hy : Tendsto yk atTop (𝓝 y)) :
    limsup (fun k ↦ separationPremetric S c α (xk k) (yk k)) atTop ≤
      separationPremetric S c α x y := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hcobdd := isCoboundedUnder_separationPremetric S c hα_pos.le atTop xk yk
  rcases eq_or_ne x y with rfl | hne
  · rw [separationPremetric_self]
    by_contra! hpos
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ hα)
    have hev := eventually_separationPremetric_le_zpow_neg hS hexp hα hx hy m
      (fun g _ ↦ by simpa only [dist_self] using hexp.1)
    have hle := limsup_le_of_le hcobdd hev
    have hzpow : α ^ (-((m + 1 : ℕ) : ℤ)) ≤ α⁻¹ ^ m := by
      rw [← zpow_natCast α⁻¹ m, inv_zpow, ← zpow_neg]; exact zpow_le_zpow_right₀ hα.le (by omega)
    linarith
  · set m₀ := separationWordTime S c x y
    obtain ⟨hm₀, _⟩ := separationWordTime_spec_of_ne hS hexp hne
    rw [separationPremetric_of_ne S c α hne]
    rcases eq_or_lt_of_le hm₀ with hm1 | hgt1
    · refine limsup_le_of_le hcobdd (Eventually.of_forall fun k ↦ ?_)
      rcases eq_or_ne (xk k) (yk k) with heq | hnek
      · rw [heq, separationPremetric_self]; exact zpow_nonneg hα_pos.le _
      · obtain ⟨hmk, _⟩ := separationWordTime_spec_of_ne hS hexp hnek
        rw [separationPremetric_of_ne S c α hnek]; exact zpow_le_zpow_right₀ hα.le (by omega)
    · have hball : ∀ g : G, Group.wordLength (S : Set G) g ≤ m₀ - 1 → dist (g • x) (g • y) < c := by
        intro g hlen; by_contra! hge
        have := separationWordTime_le (by omega : 1 ≤ m₀ - 1) (hS ▸ Subgroup.mem_top g) hlen hge
        omega
      have hev := eventually_separationPremetric_le_zpow_neg hS hexp hα hx hy (m₀ - 1) hball
      rw [show m₀ - 1 + 1 = m₀ by omega] at hev
      exact limsup_le_of_le hcobdd hev

/-- Property 5a (Openness of $\rho$-balls): `{y : X | separationPremetric S c α x y < r}` is open.
-/
theorem isOpen_separationPremetric_lt {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {c : ℝ} (hexp : IsExpansiveWith G (X := X) c) {α : ℝ} (hα : 1 < α) (x : X) (r : ℝ) :
    IsOpen {y : X | separationPremetric S c α x y < r} := by
  classical
  have hα_pos : 0 < α := zero_lt_one.trans hα
  rcases le_or_gt r 0 with hr0 | hr
  · suffices {y : X | separationPremetric S c α x y < r} = ∅ by rw [this]; exact isOpen_empty
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hr0.trans (separationPremetric_nonneg S c hα_pos.le x y)
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ hα)
    have hN_zpow : α ^ (-((N + 1 : ℕ) : ℤ)) < r := by
      have hle : α ^ (-((N + 1 : ℕ) : ℤ)) ≤ α⁻¹ ^ N := by
        rw [← zpow_natCast α⁻¹ N, inv_zpow, ← zpow_neg]; exact zpow_le_zpow_right₀ hα.le (by omega)
      exact lt_of_le_of_lt hle hN
    let F : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦ r ≤ α ^ (-(n : ℤ))
    have heq : {y : X | separationPremetric S c α x y < r} =
        ⋂ n ∈ F, ⋂ g ∈ Group.wordBall S n, {y : X | dist (g • x) (g • y) < c} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_Icc, and_imp, F]
      rcases eq_or_ne x y with rfl | hne
      · simp only [separationPremetric_self, hr, dist_self, hexp.1, implies_true]
      · rw [separationPremetric_of_ne S c α hne]
        refine ⟨fun hlt n hn1 _ hnr g hg_ball ↦ ?_, fun hall ↦ ?_⟩
        · by_contra! hge
          have hm_le := separationWordTime_le hn1 (Group.mem_wordBall_iff.mp hg_ball).1
            (Group.mem_wordBall_iff.mp hg_ball).2 hge
          have hzpow := zpow_le_zpow_right₀ hα.le
            (by omega : -(n : ℤ) ≤ -(separationWordTime S c x y : ℤ))
          linarith
        · by_contra! hge
          obtain ⟨hm1, g, hg_cl, hg_len, hg_dist⟩ := separationWordTime_spec_of_ne hS hexp hne
          set m := separationWordTime S c x y
          have hm_lt : m < N + 1 := by
            by_contra! hgeN
            linarith [zpow_le_zpow_right₀ hα.le (by omega : -(m : ℤ) ≤ -((N + 1 : ℕ) : ℤ))]
          exact (hall m hm1 (by omega) hge g (Group.mem_wordBall_iff.mpr ⟨hg_cl, hg_len⟩)).not_ge
            hg_dist
    rw [heq]
    exact isOpen_biInter_finset fun _ _ ↦ isOpen_biInter_finset fun g _ ↦
      isOpen_lt (continuous_const.dist (continuous_id.const_smul g)) continuous_const
end SeparationContinuousProperties

section CompactMetricHyperbolic
variable {G X : Type*} [Group G] [m₀ : MetricSpace X] [CompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- Uniform finite-word-ball separation: for every `ε > 0` there exists `n > 0` such that
`ε ≤ dist x y` implies `c ≤ dist (g • x) (g • y)` for some `g` with `|g|_S ≤ n`. -/
theorem exists_wordLength_le_dist_ge_of_isExpansiveWith {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {c : ℝ} (hexp : IsExpansiveWith G (X := X) c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ ⦃x y : X⦄, ε ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧ c ≤ dist (g • x) (g • y) := by
  classical
  let K : Set (X × X) := {p : X × X | ε ≤ dist p.1 p.2}
  have hK_compact : IsCompact K := (isClosed_Ici.preimage continuous_dist).isCompact
  let W : ℕ → Set (X × X) := fun m ↦
    ⋃ g ∈ Group.wordBall S m, {p : X × X | c < dist (g • p.1) (g • p.2)}
  have hW_open : ∀ m : ℕ, IsOpen (W m) := fun m ↦ isOpen_biUnion fun g _ ↦
    isOpen_lt continuous_const ((continuous_fst.const_smul g).dist (continuous_snd.const_smul g))
  have hW_cover : K ⊆ ⋃ m : ℕ, W m := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := fun heq ↦ by
      linarith [dist_eq_zero.mpr heq, show ε ≤ dist p.1 p.2 from hp]
    obtain ⟨g, hg⟩ := hexp.2 hne
    exact Set.mem_iUnion.mpr ⟨Group.wordLength (S : Set G) g,
      Set.mem_biUnion (Group.mem_wordBall_iff.mpr ⟨hS ▸ Subgroup.mem_top g, le_rfl⟩) hg⟩
  obtain ⟨F, hF⟩ := hK_compact.elim_finite_subcover W hW_open hW_cover
  let n : ℕ := max (F.sup id) 1
  refine ⟨n, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x y hxy ↦ ?_⟩
  have hmem := hF (show (x, y) ∈ K from hxy)
  simp only [Set.mem_iUnion, W, Set.mem_ofPred_eq] at hmem
  obtain ⟨m, hmF, g, hg_ball, hgt⟩ := hmem
  exact ⟨g, (Group.mem_wordBall_iff.mp hg_ball).2.trans
    ((Finset.le_sup (f := id) hmF).trans (le_max_left _ _)), hgt.le⟩

private lemma exists_separationPremetric_ball_subset {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {c : ℝ} (hexp : IsExpansiveWith G (X := X) c)
    {α : ℝ} (hα : 1 < α) {x : X} {u : Set X} (hx : x ∈ u) (hu : IsOpen u) :
    ∃ r > 0, {y : X | separationPremetric S c α x y < r} ⊆ u := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hu x hx
  obtain ⟨n, hn_pos, hn_sep⟩ := exists_wordLength_le_dist_ge_of_isExpansiveWith hS hexp hR
  refine ⟨α ^ (-(n : ℤ)), zpow_pos (zero_lt_one.trans hα) _, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_comm]; by_contra! hge
  have hne : x ≠ y := fun heq ↦ by rw [heq, dist_self] at hge; linarith
  obtain ⟨g, hg_len, hg_dist⟩ := hn_sep hge
  have hm_le := separationWordTime_le hn_pos (hS ▸ Subgroup.mem_top g) hg_len hg_dist
  have hzpow : α ^ (-(n : ℤ)) ≤ separationPremetric S c α x y := by
    rw [separationPremetric_of_ne S c α hne]; exact zpow_le_zpow_right₀ hα.le (by omega)
  exact hy.not_ge hzpow

/-- Property 5b (Topological compatibility): positive-radius $\rho$-balls form a topological basis
of `X`. -/
theorem isTopologicalBasis_separationPremetric {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {c : ℝ} (hexp : IsExpansiveWith G (X := X) c)
    {α : ℝ} (hα : 1 < α) :
    IsTopologicalBasis
      {B : Set X | ∃ (x : X) (r : ℝ), 0 < r ∧ B = {y : X | separationPremetric S c α x y < r}} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ ⟨x, r, _, hB⟩ ↦ hB ▸
    isOpen_separationPremetric_lt hS hexp hα x r) fun x u hx hu ↦ ?_
  obtain ⟨r, hr, hsub⟩ := exists_separationPremetric_ball_subset hS hexp hα hx hu
  exact ⟨{y : X | separationPremetric S c α x y < r}, ⟨x, r, hr, rfl⟩,
    by simpa only [Set.mem_ofPred_eq, separationPremetric_self] using hr, hsub⟩

/-- **Meyerovitch–Tsukamoto Compatible Hyperbolic Metric Theorem** (`MulAction` form). -/
theorem exists_compatible_metricSpace_of_isExpansive {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hexp : IsExpansive G X) :
    ∃ (α : ℝ) (mD : MetricSpace X), 1 < α ∧
      mD.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ @dist X mD.toDist x y →
        ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧
          1 / (4 * α) ≤ @dist X mD.toDist (g • x) (g • y) := by
  obtain ⟨c, hexpc⟩ := hexp
  obtain ⟨l, hl_pos, hl⟩ :=
    exists_wordLength_le_dist_ge_of_isExpansiveWith hS hexpc (half_pos hexpc.1)
  have hl_cast : (0 : ℝ) < l := Nat.cast_pos.mpr hl_pos
  let α : ℝ := (3 / 2 : ℝ) ^ (l : ℝ)⁻¹
  have hα : 1 < α := Real.one_lt_rpow (by norm_num) (inv_pos.mpr hl_cast)
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hαl : α ^ l < 2 := by
    rw [← Real.rpow_natCast α l, ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hl_cast.ne',
      Real.rpow_one]; norm_num
  let ρ : X → X → ℝ := separationPremetric S c α
  have hnonneg : ∀ x y, 0 ≤ ρ x y := separationPremetric_nonneg S c hα_pos.le
  have hself : ∀ x, ρ x x = 0 := separationPremetric_self S c α
  have hD_lower : ∀ x y, (1 / 4 : ℝ) * ρ x y ≤ Metric.chainInfDist ρ x y :=
    Metric.quarter_mul_le_chainInfDist hnonneg hself
      (separationPremetric_quasiUltrametric hS hexpc hl hα hαl)
  have hD_upper : ∀ x y, Metric.chainInfDist ρ x y ≤ ρ x y := Metric.chainInfDist_le hnonneg
  have hD_open : ∀ s : Set X,
      IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, Metric.chainInfDist ρ x y < ε → y ∈ s := fun s ↦ by
    refine ⟨fun hs x hx ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_⟩
    · obtain ⟨r, hr, hsub⟩ := exists_separationPremetric_ball_subset hS hexpc hα hx hs
      exact ⟨r / 4, by linarith, fun y hy ↦ hsub (show ρ x y < r by linarith [hD_lower x y])⟩
    · obtain ⟨ε, hε, hsub⟩ := h x hx
      refine mem_of_superset ((isOpen_separationPremetric_lt hS hexpc hα x ε).mem_nhds
        (by simpa only [Set.mem_ofPred_eq, separationPremetric_self] using hε))
        fun y hy ↦ hsub y (lt_of_le_of_lt (hD_upper x y) hy)
  have hD_eq : ∀ x y, Metric.chainInfDist ρ x y = 0 → x = y := fun x y h0 ↦
    (separationPremetric_eq_zero_iff S c hα_pos x y).mp
      (le_antisymm (by linarith [hD_lower x y]) (hnonneg x y))
  have hD_exp : ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ Metric.chainInfDist ρ x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧
        1 / (4 * α) ≤ Metric.chainInfDist ρ (g • x) (g • y) := by
    rintro n - x y hDxy
    have hρ_ge : α ^ (-(n : ℤ)) ≤ ρ x y := hDxy.trans (hD_upper x y)
    have hne : x ≠ y := fun heq ↦ by
      linarith [show ρ x y = 0 from heq ▸ hself x, zpow_pos hα_pos (-(n : ℤ))]
    obtain ⟨_, g, _, hg_len, hg_dist⟩ := separationWordTime_spec_of_ne hS hexpc hne
    dsimp only [ρ] at hρ_ge; rw [separationPremetric_of_ne S c α hne] at hρ_ge
    have hm_le_n : separationWordTime S c x y ≤ n := by
      have := (zpow_le_zpow_iff_right₀ hα).mp hρ_ge; omega
    have hgx_ne : g • x ≠ g • y := fun heq ↦ by rw [heq, dist_self] at hg_dist; linarith [hexpc.1]
    have hρ_gx : ρ (g • x) (g • y) = α⁻¹ := by
      dsimp only [ρ]
      rw [separationPremetric_of_ne S c α hgx_ne, separationWordTime_eq_one_of_le_dist S hg_dist]
      simp
    refine ⟨g, hg_len.trans hm_le_n, ?_⟩
    exact (show 1 / (4 * α) = (1 / 4 : ℝ) * ρ (g • x) (g • y) by rw [hρ_gx]; ring).le.trans
      (hD_lower (g • x) (g • y))
  exact ⟨α, MetricSpace.ofDistTopology (Metric.chainInfDist ρ) (Metric.chainInfDist_self hnonneg)
    (Metric.chainInfDist_comm (separationPremetric_comm S c α))
    (Metric.chainInfDist_triangle hnonneg) hD_open hD_eq, hα, rfl, hD_exp⟩

/-- Finite-ball maximum (`sSup`) version of Meyerovitch–Tsukamoto's theorem (`MulAction` form). -/
theorem exists_compatible_metricSpace_le_sSup_of_isExpansive {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hexp : IsExpansive G X) :
    ∃ (α : ℝ) (mD : MetricSpace X), 1 < α ∧
      mD.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ @dist X mD.toDist x y →
        1 / (4 * α) ≤ sSup ((fun g : G ↦ @dist X mD.toDist (g • x) (g • y)) ''
          {g : G | Group.wordLength (S : Set G) g ≤ n}) := by
  obtain ⟨α, mD, hα, htop, hsep⟩ := exists_compatible_metricSpace_of_isExpansive hS hexp
  refine ⟨α, mD, hα, htop, fun n hn x y hxy ↦ ?_⟩
  obtain ⟨g, hg_len, hg_dist⟩ := hsep hn hxy
  have hfin := Group.finite_setOf_wordLength_le hS S.finite_toSet n
  exact hg_dist.trans (le_csSup (hfin.image _).bddAbove ⟨g, hg_len, rfl⟩)
end CompactMetricHyperbolic
end MulAction

namespace Homeomorph
section MeyerovitchTsukamotoHom
variable {G X : Type*} [Group G] [m₀ : MetricSpace X] [CompactSpace X]

/-- **Meyerovitch–Tsukamoto Compatible Hyperbolic Metric Theorem** (`Homeomorph.IsExpansiveAction`
form). -/
theorem exists_compatible_metricSpace_of_isExpansiveAction {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {φ : G →* (X ≃ₜ X)} (hexp : IsExpansiveAction φ) :
    ∃ (α : ℝ) (mD : MetricSpace X), 1 < α ∧
      mD.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ @dist X mD.toDist x y →
        ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧
          1 / (4 * α) ≤ @dist X mD.toDist (φ g x) (φ g y) :=
  @MulAction.exists_compatible_metricSpace_of_isExpansive G X _ m₀ _ (mulActionOfHom φ)
    (continuousConstSMul_of_hom φ) S hS ((isExpansive_mulActionOfHom_iff φ).mpr hexp)

/-- Finite-ball maximum (`sSup`) version of Meyerovitch–Tsukamoto's theorem for
`Homeomorph.IsExpansiveAction φ`. -/
theorem exists_compatible_metricSpace_le_sSup_of_isExpansiveAction {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {φ : G →* (X ≃ₜ X)} (hexp : IsExpansiveAction φ) :
    ∃ (α : ℝ) (mD : MetricSpace X), 1 < α ∧
      mD.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace ∧
      ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ @dist X mD.toDist x y →
        1 / (4 * α) ≤ sSup ((fun g : G ↦ @dist X mD.toDist (φ g x) (φ g y)) ''
          {g : G | Group.wordLength (S : Set G) g ≤ n}) :=
  @MulAction.exists_compatible_metricSpace_le_sSup_of_isExpansive G X _ m₀ _ (mulActionOfHom φ)
    (continuousConstSMul_of_hom φ) S hS ((isExpansive_mulActionOfHom_iff φ).mpr hexp)
end MeyerovitchTsukamotoHom
end Homeomorph

/-! ### 4. Multiparameter Symbolic Shift and Trivial-Action Benchmarks -/

namespace Dynamics
section GroupFullShift

/-- The right-translation shift action of `G` on `G → A`, given by `(g • u) h = u (h * g)`. -/
@[instance_reducible]
def fullShiftMulAction (G A : Type*) [Group G] : MulAction G (G → A) where
  smul g u h := u (h * g)
  one_smul u := funext fun h ↦ congrArg u (mul_one h)
  mul_smul g₁ g₂ u := funext fun h ↦ congrArg u (mul_assoc h g₁ g₂).symm

theorem fullShiftMulAction_smul {G A : Type*} [Group G] (g : G) (u : G → A) (h : G) :
    @SMul.smul G (G → A) (fullShiftMulAction G A).toSMul g u h = u (h * g) := rfl

/-- For the product topology on `G → A`, `Dynamics.fullShiftMulAction G A` acts continuously. -/
theorem continuousConstSMul_fullShift (G A : Type*) [Group G] [TopologicalSpace A] :
    @ContinuousConstSMul G (G → A) _ (fullShiftMulAction G A).toSMul :=
  let _ : MulAction G (G → A) := fullShiftMulAction G A
  ⟨fun g ↦ continuous_pi fun h ↦ continuous_apply (h * g)⟩

/-- Bundled group homomorphism `G →* ((G → A) ≃ₜ (G → A))` of the full symbolic shift action. -/
def fullShiftHomeomorphHom (G A : Type*) [Group G] [TopologicalSpace A] :
    G →* ((G → A) ≃ₜ (G → A)) :=
  @MulAction.toHomeomorphHom G (G → A) _ _ (fullShiftMulAction G A)
    (continuousConstSMul_fullShift G A)

@[simp, grind =] theorem fullShiftHomeomorphHom_apply {G A : Type*} [Group G] [TopologicalSpace A]
    (g : G) (u : G → A) (h : G) : fullShiftHomeomorphHom G A g u h = u (h * g) := rfl

/-- Selected injection `G → ℕ` witnessing countability of `G`. -/
noncomputable def countableNatInj (G : Type*) [Countable G] : G → ℕ :=
  Classical.choose (exists_injective_nat G)

theorem countableNatInj_injective (G : Type*) [Countable G] :
    Function.Injective (countableNatInj G) := Classical.choose_spec (exists_injective_nat G)

/-- Canonical coordinate extension `(G → A) → (ℕ → A)` along `Dynamics.countableNatInj G`. -/
noncomputable def fullShiftToPiNat (G A : Type*) [Countable G] [Nonempty A] (u : G → A) :
    ℕ → A := fun n ↦ by
  classical
  exact if h : ∃ g : G, countableNatInj G g = n then u (Classical.choose h)
    else Classical.arbitrary A

theorem fullShiftToPiNat_apply_inj {G A : Type*} [Countable G] [Nonempty A] (u : G → A) (g : G) :
    fullShiftToPiNat G A u (countableNatInj G g) = u g := by
  classical
  have hex : ∃ g' : G, countableNatInj G g' = countableNatInj G g := ⟨g, rfl⟩
  dsimp only [fullShiftToPiNat]
  rw [dite_eq_left hex, countableNatInj_injective G (Classical.choose_spec hex)]

theorem isEmbedding_fullShiftToPiNat (G A : Type*) [Countable G] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] : Topology.IsEmbedding (fullShiftToPiNat G A) := by
  classical
  have hcont : Continuous (fullShiftToPiNat G A) := continuous_pi fun n ↦ by
    dsimp only [fullShiftToPiNat]
    by_cases h : ∃ g : G, countableNatInj G g = n
    · simp_rw [dite_eq_left h]; exact continuous_apply (Classical.choose h)
    · simp_rw [dite_eq_right h]; exact continuous_const
  have hinj : Function.Injective (fullShiftToPiNat G A) := fun u v huv ↦ funext fun g ↦ by
    have hval := congrFun huv (countableNatInj G g)
    rwa [fullShiftToPiNat_apply_inj, fullShiftToPiNat_apply_inj] at hval
  refine ⟨Topology.isInducing_iff_nhds.mpr fun u ↦
    le_antisymm (tendsto_iff_comap.mp hcont.continuousAt) ?_, hinj⟩
  refine le_trans ?_ (le_of_eq (nhds_pi (a := u)).symm); rw [Filter.pi]
  refine le_iInf fun g ↦ ?_
  rw [nhds_discrete A, Filter.comap_pure]
  have hmem : ((fun w : ℕ → A ↦ w (countableNatInj G g)) ⁻¹' {u g}) ∈
      𝓝 (fullShiftToPiNat G A u) :=
    ((isOpen_discrete _).preimage (continuous_apply (countableNatInj G g))).mem_nhds
      (fullShiftToPiNat_apply_inj u g)
  refine Filter.le_principal_iff.mpr
    (Filter.mem_of_superset (Filter.mem_comap.mpr ⟨_, hmem, Set.Subset.rfl⟩) fun v hv ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_singleton_iff, fullShiftToPiNat_apply_inj] at hv
  exact Set.mem_singleton_iff.mpr hv

/-- Compatible combinatorial `MetricSpace` on `G → A` for countable `G` and nonempty discrete `A`,
with underlying topology definitionally equal to `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def fullShiftMetricSpace (G A : Type*) [Countable G] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] : MetricSpace (G → A) :=
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  (isEmbedding_fullShiftToPiNat G A).comapMetricSpace (fullShiftToPiNat G A)

section CountableFullShiftExpansive
variable (G A : Type*) [Group G] [Countable G] [Nonempty A]
  [TopologicalSpace A] [DiscreteTopology A]
attribute [local instance] fullShiftMulAction fullShiftMetricSpace

/-- Over any countable group `G` and nonempty discrete alphabet `A`, the full symbolic shift action
`G ↷ (G → A)` is metrically expansive with respect to `Dynamics.fullShiftMetricSpace G A`. -/
theorem isExpansive_fullShift : MulAction.IsExpansive G (G → A) := by
  let N₀ : ℕ := countableNatInj G 1
  refine ⟨(1 / 2 : ℝ) ^ (N₀ + 1), by positivity, fun u v huv ↦ ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : G, u g ≠ v g := by by_contra! hall; exact huv (funext hall)
  refine ⟨g, ?_⟩
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let Φ := fullShiftToPiNat G A
  have hΦ_ne_at : Φ (g • u) N₀ ≠ Φ (g • v) N₀ := by
    dsimp only [Φ, N₀]; rw [fullShiftToPiNat_apply_inj, fullShiftToPiNat_apply_inj]
    intro h1; change u (1 * g) = v (1 * g) at h1; rw [one_mul] at h1; exact hg h1
  have hΦ_ne : Φ (g • u) ≠ Φ (g • v) := fun heq ↦ hΦ_ne_at (congrFun heq N₀)
  have hfd_le : PiNat.firstDiff (Φ (g • u)) (Φ (g • v)) ≤ N₀ := by
    by_contra! hlt; exact hΦ_ne_at (PiNat.apply_eq_of_lt_firstDiff hlt)
  have hdist_eq : dist (g • u) (g • v) = (1 / 2 : ℝ) ^ PiNat.firstDiff (Φ (g • u)) (Φ (g • v)) :=
    PiNat.dist_eq_of_ne hΦ_ne
  rw [hdist_eq]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_of_le hfd_le)
end CountableFullShiftExpansive

section MultiparameterBoolShift
/-- Compatible combinatorial `MetricSpace` on `(Fin d → Multiplicative ℤ) → A` over a nonempty
discrete alphabet `A`, specializing `Dynamics.fullShiftMetricSpace`. -/
@[instance_reducible]
noncomputable def finZpowFullShiftMetricSpace (d : ℕ) (A : Type*) [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] : MetricSpace ((Fin d → Multiplicative ℤ) → A) :=
  let _ : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  fullShiftMetricSpace (Fin d → Multiplicative ℤ) A

attribute [local instance] fullShiftMulAction finZpowFullShiftMetricSpace

/-- Multiparameter positive witness: for every `d : ℕ`, the $\mathbb{Z}^d$-shift action of
`Fin d → Multiplicative ℤ` on `(Fin d → Multiplicative ℤ) → Bool` is expansive. -/
theorem isExpansive_fullShift_fin_zpow_bool (d : ℕ) :
    MulAction.IsExpansive (Fin d → Multiplicative ℤ) ((Fin d → Multiplicative ℤ) → Bool) :=
  let _ : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  isExpansive_fullShift (Fin d → Multiplicative ℤ) Bool

/-- Compatible-metric multiparameter positive witness on `(Fin d → Multiplicative ℤ) → Bool`. -/
theorem isExpansive_fullShift_fin_zpow_bool_of_metricSpace (d : ℕ)
    (m : MetricSpace ((Fin d → Multiplicative ℤ) → Bool))
    (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) :
    @MulAction.IsExpansive (Fin d → Multiplicative ℤ) ((Fin d → Multiplicative ℤ) → Bool)
      m.toPseudoMetricSpace (fullShiftMulAction (Fin d → Multiplicative ℤ) Bool).toSMul :=
  (@MulAction.isExpansive_iff_of_metricSpace_eq_topologicalSpace
    (Fin d → Multiplicative ℤ) ((Fin d → Multiplicative ℤ) → Bool)
    (fullShiftMulAction (Fin d → Multiplicative ℤ) Bool).toSMul
    (finZpowFullShiftMetricSpace d Bool) m hm.symm Pi.compactSpace).mp
    (isExpansive_fullShift_fin_zpow_bool d)

/-- Homomorphism-form multiparameter positive witness on `(Fin d → Multiplicative ℤ) → Bool`. -/
theorem isExpansiveAction_fullShiftHomeomorphHom_fin_zpow_bool (d : ℕ) :
    Homeomorph.IsExpansiveAction (fullShiftHomeomorphHom (Fin d → Multiplicative ℤ) Bool) :=
  isExpansive_fullShift_fin_zpow_bool d
end MultiparameterBoolShift
end GroupFullShift
end Dynamics

/-! ### Negative and Sharpness Witnesses for Trivial Group Actions -/

namespace MulAction
section TrivialActionWitnesses

/-- Negative witness on non-discrete spaces: no trivial action is expansive. -/
theorem not_isExpansive_of_forall_smul_eq_of_not_discreteTopology {G X : Type*}
    [PseudoMetricSpace X] [SMul G X] (hndisc : ¬ DiscreteTopology X)
    (htriv : ∀ (g : G) (x : X), g • x = x) : ¬ IsExpansive G X := by
  rintro ⟨c, hc, hexp⟩
  refine hndisc (discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_)
  have hball : Metric.ball x c = {x} := Set.ext fun y ↦ by
    rw [Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun hlt ↦ by_contra fun hyx ↦ ?_, fun hyx ↦ hyx ▸ by simpa only [dist_self] using hc⟩
    obtain ⟨g, hg⟩ := hexp hyx; rw [htriv g y, htriv g x] at hg; exact hlt.not_ge hg.le
  exact hball ▸ Metric.isOpen_ball

/-- Negative witness on nontrivial preconnected spaces: no trivial action is expansive. -/
theorem not_isExpansive_of_forall_smul_eq_of_preconnectedSpace {G X : Type*}
    [PseudoMetricSpace X] [PreconnectedSpace X] [Nontrivial X] [SMul G X]
    (htriv : ∀ (g : G) (x : X), g • x = x) : ¬ IsExpansive G X := by
  refine not_isExpansive_of_forall_smul_eq_of_not_discreteTopology (fun hdisc ↦ ?_) htriv
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_discrete {x}, isOpen_discrete {x}⟩
  have _ : ConnectedSpace X := ⟨inferInstance⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact Set.singleton_ne_empty x hempty
  · exact hxy (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y)).symm

/-- Concrete negative witness: the trivial action of `G` on `unitInterval` is not expansive. -/
theorem not_isExpansive_trivial_unitInterval (G : Type*) :
    ¬ @IsExpansive G unitInterval _ ⟨fun _ x ↦ x⟩ :=
  @not_isExpansive_of_forall_smul_eq_of_preconnectedSpace G unitInterval _ _ _
    ⟨fun _ x ↦ x⟩ (fun _ _ ↦ rfl)

/-- Sharpness benchmark on `{0, 1} ⊆ ℝ`: on a finite discrete space, the trivial action of any
nonempty `G` is expansive. -/
theorem isExpansive_of_forall_smul_eq_twoPoint {G : Type*} [Nonempty G]
    [SMul G ↥({0, 1} : Set ℝ)] (htriv : ∀ (g : G) (x : ↥({0, 1} : Set ℝ)), g • x = x) :
    IsExpansive G ↥({0, 1} : Set ℝ) := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  refine ⟨1 / 2, by norm_num, fun x y hxy ↦ ⟨g₀, ?_⟩⟩
  rw [htriv g₀ x, htriv g₀ y, Subtype.dist_eq, Real.dist_eq]
  rcases x.2 with hx0 | hx1 <;> rcases y.2 with hy0 | hy1
  · exact absurd (Subtype.ext (hx0.trans hy0.symm)) hxy
  · rw [hx0, Set.mem_singleton_iff.mp hy1]; norm_num
  · rw [Set.mem_singleton_iff.mp hx1, hy0]; norm_num
  · exact absurd (Subtype.ext ((Set.mem_singleton_iff.mp hx1).trans
      (Set.mem_singleton_iff.mp hy1).symm)) hxy
end TrivialActionWitnesses
end MulAction

namespace Homeomorph
section TrivialActionHomWitnesses

/-- Homomorphism-form negative witness on nontrivial preconnected spaces. -/
theorem not_isExpansiveAction_one_of_preconnectedSpace (G X : Type*) [Group G]
    [PseudoMetricSpace X] [PreconnectedSpace X] [Nontrivial X] :
    ¬ IsExpansiveAction (1 : G →* (X ≃ₜ X)) := by
  rw [← isExpansive_mulActionOfHom_iff]
  exact @MulAction.not_isExpansive_of_forall_smul_eq_of_preconnectedSpace G X _ _ _
    (mulActionOfHom (1 : G →* (X ≃ₜ X))).toSMul fun _ _ ↦ rfl

/-- Homomorphism-form negative witness on `unitInterval`. -/
theorem not_isExpansiveAction_one_unitInterval (G : Type*) [Group G] :
    ¬ IsExpansiveAction (1 : G →* (unitInterval ≃ₜ unitInterval)) :=
  not_isExpansiveAction_one_of_preconnectedSpace G unitInterval
end TrivialActionHomWitnesses
end Homeomorph

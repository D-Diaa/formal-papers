module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real

/-!
# Level-Set Chord-Distance Sets and Endpoint-Pinned Continuous Function Classes

This module develops positive level-set chord-distance sets `PaperLib.Function.levelSetDistSet`
on pseudo-metric spaces and real intervals, endpoint-pinned and equal-endpoint continuous
interval classes `PaperLib.Function.pinnedEndpointContinuousOn` and
`PaperLib.Function.equalEndpointContinuousOn`, and topological boundary-pinned continuous classes
`PaperLib.Function.boundaryPinnedContinuousOn` and `PaperLib.Function.boundaryPinnedMapsTo`.

## Main definitions

- `PaperLib.Function.levelSetDistSet`: positive chord distances between equal-value points in
  a subset of a pseudo-metric space.
- `PaperLib.Function.pinnedEndpointContinuousOn`, `PaperLib.Function.equalEndpointContinuousOn`:
  continuous functions on `[a, b]` with endpoint values pinned to `lam` or equal to each other.
- `PaperLib.Function.boundaryPinnedContinuousOn`, `PaperLib.Function.boundaryPinnedMapsTo`:
  topological boundary-pinned continuous function classes on `closure X` and `frontier X`.

## Main results

- `PaperLib.Function.levelSetDistSet_mono`,
  `PaperLib.Function.levelSetDistSet_eq_union_trichotomy`: monotonicity, invariance, and
  threshold-trichotomy splitting for `levelSetDistSet`.
- `PaperLib.Function.mem_levelSetDistSet_real_iff_exists_add`: characterization on `ℝ` via
  translated pairs `(x, x + d)`.
- `PaperLib.Function.iUnion_pinnedEndpointContinuousOn`,
  `PaperLib.Function.boundaryPinnedContinuousOn_Icc_eq`,
  `PaperLib.Function.boundaryPinnedContinuousOn_Ioo_eq`: union and real-interval identifications.

## References

- R. P. Boas and Harold P. Boas, *A Primer of Real Functions*, American Mathematical Society,
  1996, DOI: 10.5948/upo9781614440130.
- Heinz Hopf, *Über die Drehung der Tangenten und Sehnen ebener Kurven* (1937), in *Springer
  Collected Works in Mathematics*, 2001, DOI: 10.1007/978-3-642-40036-0_27.
- P. K. Sahoo and T. Riedel, *Mean Value Theorems and Functional Equations*, World Scientific,
  1998, DOI: 10.1142/3857.
-/

public section

namespace PaperLib.Function

section PseudoMetric

variable {α β γ : Type*} [PseudoMetricSpace α]

/-- The set $D_f(X)$ of strictly positive distances $d > 0$ realized between pairs of points in
$X \subseteq \alpha$ sharing the same value under $f : \alpha \to \beta$. -/
def levelSetDistSet (f : α → β) (X : Set α) : Set ℝ :=
  {d : ℝ | 0 < d ∧ ∃ x ∈ X, ∃ y ∈ X, dist x y = d ∧ f x = f y}

lemma levelSetDistSet_def (f : α → β) (X : Set α) :
    levelSetDistSet f X = {d : ℝ | 0 < d ∧ ∃ x ∈ X, ∃ y ∈ X, dist x y = d ∧ f x = f y} := by
  unfold levelSetDistSet; rfl

@[grind =]
lemma mem_levelSetDistSet_iff {f : α → β} {X : Set α} {d : ℝ} :
    d ∈ levelSetDistSet f X ↔ 0 < d ∧ ∃ x ∈ X, ∃ y ∈ X, dist x y = d ∧ f x = f y :=
  Iff.rfl

/-- If $A \subseteq B$, every positive chord distance between equal-value points of $f$ in $A$ is
also realized in $B$. -/
theorem levelSetDistSet_mono {f : α → β} {A B : Set α} (hAB : A ⊆ B) :
    levelSetDistSet f A ⊆ levelSetDistSet f B := by
  rintro d ⟨hd, x, hx, y, hy, hdist, hfx⟩
  exact ⟨hd, x, hAB hx, y, hAB hy, hdist, hfx⟩

@[simp]
lemma levelSetDistSet_empty (f : α → β) : levelSetDistSet f ∅ = ∅ := by
  ext d
  simp [mem_levelSetDistSet_iff]

@[simp]
lemma levelSetDistSet_singleton (f : α → β) (x : α) : levelSetDistSet f {x} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun d ⟨hd, u, hu, v, hv, hdist, _⟩ ↦ ?_
  rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, dist_self] at hdist
  rw [← hdist] at hd
  exact lt_irrefl 0 hd

/-- Every element of `PaperLib.Function.levelSetDistSet` is strictly positive. -/
theorem levelSetDistSet_subset_Ioi_zero (f : α → β) (X : Set α) :
    levelSetDistSet f X ⊆ Set.Ioi 0 := fun _ hd ↦ hd.1

/-- Two functions agreeing on $X$ have identical level-set distance sets on $X$. -/
theorem levelSetDistSet_congr {f g : α → β} {X : Set α} (hfg : Set.EqOn f g X) :
    levelSetDistSet f X = levelSetDistSet g X := by
  ext d
  simp only [mem_levelSetDistSet_iff]
  refine ⟨fun ⟨hd, x, hx, y, hy, hdist, heq⟩ ↦ ⟨hd, x, hx, y, hy, hdist, ?_⟩,
    fun ⟨hd, x, hx, y, hy, hdist, heq⟩ ↦ ⟨hd, x, hx, y, hy, hdist, ?_⟩⟩
  · rw [← hfg hx, ← hfg hy, heq]
  · rw [hfg hx, hfg hy, heq]

/-- Post-composing $f$ with an injective map preserves `PaperLib.Function.levelSetDistSet`. -/
theorem levelSetDistSet_comp_injective {f : α → β} {g : β → γ}
    (hg : _root_.Function.Injective g) (X : Set α) :
    levelSetDistSet (g ∘ f) X = levelSetDistSet f X := by
  ext d
  simp [mem_levelSetDistSet_iff, hg.eq_iff]

/-- Reflecting a real-valued function vertically across $y = \lambda$ via
$x \mapsto 2\lambda - f(x)$ preserves `PaperLib.Function.levelSetDistSet`. -/
theorem levelSetDistSet_two_mul_sub (lam : ℝ) (f : α → ℝ) (X : Set α) :
    levelSetDistSet (fun x ↦ 2 * lam - f x) X = levelSetDistSet f X :=
  levelSetDistSet_comp_injective (fun _ _ h ↦ by linarith) X

end PseudoMetric

/-- For a function $f$ injective on a subset $X$ of a metric space $\alpha$,
`PaperLib.Function.levelSetDistSet` on $X$ is empty. -/
theorem levelSetDistSet_eq_empty_of_injOn {α β : Type*} [MetricSpace α] {f : α → β} {X : Set α}
    (hf : Set.InjOn f X) : levelSetDistSet f X = ∅ := by
  ext d
  simp only [mem_levelSetDistSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hd ⟨x, hx, y, hy, rfl, hfeq⟩
  rw [hf hx hy hfeq, dist_self] at hd
  exact lt_irrefl 0 hd

section PseudoMetric

variable {α β γ : Type*} [PseudoMetricSpace α]

/-- For any real-valued function $f : \alpha \to \mathbb{R}$ and threshold $\lambda \in \mathbb{R}$,
`PaperLib.Function.levelSetDistSet` on $X$ splits into the union of
`PaperLib.Function.levelSetDistSet` on the strict super-level, strict sub-level, and exact level
subsets of $X$, with no cross-interactions. -/
theorem levelSetDistSet_eq_union_trichotomy (f : α → ℝ) (X : Set α) (lam : ℝ) :
    levelSetDistSet f X =
      levelSetDistSet f {x ∈ X | lam < f x} ∪
        levelSetDistSet f {x ∈ X | f x < lam} ∪
        levelSetDistSet f {x ∈ X | f x = lam} := by
  refine Set.Subset.antisymm (fun d ⟨hd, x, hx, y, hy, hdist, hfeq⟩ ↦ ?_) ?_
  · rcases lt_trichotomy lam (f x) with hgt | rfl | hlt
    · exact Or.inl (Or.inl ⟨hd, x, ⟨hx, hgt⟩, y, ⟨hy, hfeq ▸ hgt⟩, hdist, hfeq⟩)
    · exact Or.inr ⟨hd, x, ⟨hx, rfl⟩, y, ⟨hy, hfeq.symm⟩, hdist, hfeq⟩
    · exact Or.inl (Or.inr ⟨hd, x, ⟨hx, hlt⟩, y, ⟨hy, hfeq ▸ hlt⟩, hdist, hfeq⟩)
  · refine Set.union_subset (Set.union_subset ?_ ?_) ?_ <;>
      exact levelSetDistSet_mono fun _ h ↦ h.1

end PseudoMetric

section RealDomain

variable {β : Type*}

/-- Characterization of `PaperLib.Function.levelSetDistSet` on $\mathbb{R}$ via $|x - y| = d$. -/
theorem mem_levelSetDistSet_real_iff {f : ℝ → β} {X : Set ℝ} {d : ℝ} :
    d ∈ levelSetDistSet f X ↔ 0 < d ∧ ∃ x ∈ X, ∃ y ∈ X, |x - y| = d ∧ f x = f y := by
  simp [mem_levelSetDistSet_iff, Real.dist_eq]

/-- Characterization of `PaperLib.Function.levelSetDistSet` on $\mathbb{R}$ via ordered pairs
$(x, x + d)$ in $X$. -/
theorem mem_levelSetDistSet_real_iff_exists_add {f : ℝ → β} {X : Set ℝ} {d : ℝ} :
    d ∈ levelSetDistSet f X ↔ 0 < d ∧ ∃ x ∈ X, x + d ∈ X ∧ f (x + d) = f x := by
  rw [mem_levelSetDistSet_real_iff]
  refine ⟨fun ⟨hd, x, hx, y, hy, habs, hfeq⟩ ↦ ⟨hd, ?_⟩,
    fun ⟨hd, x, hx, hxd, hfeq⟩ ↦ ⟨hd, x, hx, x + d, hxd, ?_, hfeq.symm⟩⟩
  · rcases le_or_gt x y with hxy | hyx
    · have hy_eq : y = x + d := by
        rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at habs
        linarith
      exact ⟨x, hx, hy_eq ▸ hy, hy_eq ▸ hfeq.symm⟩
    · have hx_eq : x = y + d := by
        rw [abs_of_pos (sub_pos.mpr hyx)] at habs
        linarith
      exact ⟨y, hy, hx_eq ▸ hx, hx_eq ▸ hfeq⟩
  · rw [show x - (x + d) = -d by ring, abs_neg, abs_of_pos hd]

/-- Every positive level-set chord distance in $[a, b]$ lies in $(0, b - a]$. -/
theorem levelSetDistSet_Icc_subset_Ioc (f : ℝ → β) (a b : ℝ) :
    levelSetDistSet f (Set.Icc a b) ⊆ Set.Ioc 0 (b - a) := by
  rintro d hd
  rw [mem_levelSetDistSet_real_iff_exists_add] at hd
  rcases hd with ⟨hd_pos, x, ⟨hax, _⟩, ⟨_, hxdb⟩, -⟩
  exact ⟨hd_pos, by linarith⟩

/-- When $a < b$ and $f(a) = f(b)$, the full interval length $b - a$ belongs to
`PaperLib.Function.levelSetDistSet` on $[a, b]$. -/
theorem sub_mem_levelSetDistSet_Icc {f : ℝ → β} {a b : ℝ} (hab : a < b) (hfab : f a = f b) :
    b - a ∈ levelSetDistSet f (Set.Icc a b) := by
  rw [mem_levelSetDistSet_real_iff_exists_add]
  refine ⟨sub_pos.mpr hab, a, ⟨le_rfl, hab.le⟩, ?_, ?_⟩
  · rw [add_sub_cancel]
    exact ⟨hab.le, le_rfl⟩
  · rw [add_sub_cancel]
    exact hfab.symm

/-- Horizontal reflection $x \mapsto -x$ preserves `PaperLib.Function.levelSetDistSet` when the
domain set is negated. -/
theorem levelSetDistSet_comp_neg (f : ℝ → β) (X : Set ℝ) :
    levelSetDistSet (fun x ↦ f (-x)) ((fun x ↦ -x) ⁻¹' X) = levelSetDistSet f X := by
  ext d
  simp only [mem_levelSetDistSet_real_iff_exists_add, Set.mem_preimage]
  refine ⟨fun ⟨hd, x, hx, hxd, hfeq⟩ ↦ ?_, fun ⟨hd, x, hx, hxd, hfeq⟩ ↦ ?_⟩
  · have h1 : -(x + d) + d = -x := by ring
    exact ⟨hd, -(x + d), hxd, by rwa [h1], by rw [h1, hfeq]⟩
  · have h1 : -(-(x + d) + d) = x := by ring
    exact ⟨hd, -(x + d), by rwa [neg_neg], by rwa [h1], by rw [h1, neg_neg, hfeq.symm]⟩

/-- Rescaling $[0, 1]$ to $[a, b]$ ($a < b$) via $t \mapsto a + (b - a) t$ scales
`PaperLib.Function.levelSetDistSet` by $b - a$. -/
theorem mem_levelSetDistSet_Icc_iff_div {f : ℝ → β} {a b d : ℝ} (hab : a < b) :
    d ∈ levelSetDistSet f (Set.Icc a b) ↔
      d / (b - a) ∈ levelSetDistSet (fun t ↦ f (a + (b - a) * t)) (Set.Icc 0 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  simp only [mem_levelSetDistSet_real_iff_exists_add, Set.mem_Icc]
  refine ⟨fun ⟨hd, x, ⟨hax, hxb⟩, ⟨_, hxdb⟩, hfeq⟩ ↦ ?_,
    fun ⟨hd, t, ⟨ht0, ht1⟩, ⟨_, htd1⟩, hfeq⟩ ↦ ?_⟩
  · refine ⟨div_pos hd hba, (x - a) / (b - a), ⟨div_nonneg (by linarith) hba.le,
      (div_le_one hba).mpr (by linarith)⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [← add_div]
      exact div_nonneg (by linarith) hba.le
    · rw [← add_div, div_le_one hba]
      linarith
    · have h1 : a + (b - a) * ((x - a) / (b - a) + d / (b - a)) = x + d := by
        field_simp [hba.ne']
        ring
      have h2 : a + (b - a) * ((x - a) / (b - a)) = x := by
        field_simp [hba.ne']
        ring
      rw [h1, h2]
      exact hfeq
  · have h1 : a + (b - a) * t + d = a + (b - a) * (t + d / (b - a)) := by
      field_simp [hba.ne']
      ring
    refine ⟨(div_pos_iff_of_pos_right hba).mp hd, a + (b - a) * t,
      ⟨by nlinarith, by nlinarith⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]
      nlinarith
    · rw [h1]
      nlinarith
    · rw [h1]
      exact hfeq

end RealDomain

section FunctionClasses

/-- The class $C_\lambda([a, b])$ of functions $f : \mathbb{R} \to \mathbb{R}$ continuous on
$[a, b]$ satisfying $f(a) = \lambda$ and $f(b) = \lambda$. -/
def pinnedEndpointContinuousOn (lam a b : ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ContinuousOn f (Set.Icc a b) ∧ f a = lam ∧ f b = lam}

lemma pinnedEndpointContinuousOn_def (lam a b : ℝ) :
    pinnedEndpointContinuousOn lam a b =
      {f : ℝ → ℝ | ContinuousOn f (Set.Icc a b) ∧ f a = lam ∧ f b = lam} := by
  unfold pinnedEndpointContinuousOn; rfl

@[grind =]
lemma mem_pinnedEndpointContinuousOn_iff {lam a b : ℝ} {f : ℝ → ℝ} :
    f ∈ pinnedEndpointContinuousOn lam a b ↔
      ContinuousOn f (Set.Icc a b) ∧ f a = lam ∧ f b = lam :=
  Iff.rfl

/-- The class $C_{\mathbb{R}}([a, b])$ of functions $f : \mathbb{R} \to \mathbb{R}$ continuous on
$[a, b]$ satisfying $f(a) = f(b)$. -/
def equalEndpointContinuousOn (a b : ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ContinuousOn f (Set.Icc a b) ∧ f a = f b}

lemma equalEndpointContinuousOn_def (a b : ℝ) :
    equalEndpointContinuousOn a b = {f : ℝ → ℝ | ContinuousOn f (Set.Icc a b) ∧ f a = f b} := by
  unfold equalEndpointContinuousOn; rfl

@[simp, grind =]
lemma mem_equalEndpointContinuousOn_iff {a b : ℝ} {f : ℝ → ℝ} :
    f ∈ equalEndpointContinuousOn a b ↔ ContinuousOn f (Set.Icc a b) ∧ f a = f b :=
  Iff.rfl

/-- Every function in $C_\lambda([a, b])$ belongs to $C_{\mathbb{R}}([a, b])$. -/
theorem pinnedEndpointContinuousOn_subset_equalEndpointContinuousOn (lam a b : ℝ) :
    pinnedEndpointContinuousOn lam a b ⊆ equalEndpointContinuousOn a b := by
  rintro f ⟨hcont, hfa, hfb⟩
  exact ⟨hcont, hfa.trans hfb.symm⟩

/-- Every function $f \in C_{\mathbb{R}}([a, b])$ lies in $C_{f(a)}([a, b])$. -/
theorem mem_pinnedEndpointContinuousOn_self {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ equalEndpointContinuousOn a b) :
    f ∈ pinnedEndpointContinuousOn (f a) a b :=
  ⟨hf.1, rfl, hf.2.symm⟩

/-- The union of $C_\lambda([a, b])$ over all $\lambda \in \mathbb{R}$ equals
$C_{\mathbb{R}}([a, b])$. -/
theorem iUnion_pinnedEndpointContinuousOn (a b : ℝ) :
    (⋃ lam : ℝ, pinnedEndpointContinuousOn lam a b) = equalEndpointContinuousOn a b := by
  ext f
  simp only [Set.mem_iUnion, mem_pinnedEndpointContinuousOn_iff, mem_equalEndpointContinuousOn_iff]
  exact ⟨fun ⟨lam, hcont, hfa, hfb⟩ ↦ ⟨hcont, hfa.trans hfb.symm⟩,
    fun ⟨hcont, hfab⟩ ↦ ⟨f a, hcont, rfl, hfab.symm⟩⟩

/-- Reflecting $f \in C_\lambda([a, b])$ across $y = \lambda$ via $x \mapsto 2\lambda - f(x)$
preserves membership in $C_\lambda([a, b])$. -/
theorem two_mul_sub_mem_pinnedEndpointContinuousOn {lam a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ pinnedEndpointContinuousOn lam a b) :
    (fun x ↦ 2 * lam - f x) ∈ pinnedEndpointContinuousOn lam a b :=
  ⟨continuousOn_const.sub hf.1, by linarith [hf.2.1], by linarith [hf.2.2]⟩

/-- The generalized class $C_\lambda(X)$ of functions $f : \alpha \to \beta$ continuous on the
topological closure $\overline{X}$ and equal to $\lambda$ on the topological boundary
$\partial X$. -/
def boundaryPinnedContinuousOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (lam : β) (X : Set α) : Set (α → β) :=
  {f : α → β | ContinuousOn f (closure X) ∧ ∀ x ∈ frontier X, f x = lam}

lemma boundaryPinnedContinuousOn_def {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (lam : β) (X : Set α) :
    boundaryPinnedContinuousOn lam X =
      {f : α → β | ContinuousOn f (closure X) ∧ ∀ x ∈ frontier X, f x = lam} := by
  unfold boundaryPinnedContinuousOn; rfl

@[grind =]
lemma mem_boundaryPinnedContinuousOn_iff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {lam : β} {X : Set α} {f : α → β} :
    f ∈ boundaryPinnedContinuousOn lam X ↔
      ContinuousOn f (closure X) ∧ ∀ x ∈ frontier X, f x = lam :=
  Iff.rfl

/-- The generalized class $C_\lambda(X, Y)$ of functions $f : \alpha \to \beta$ continuous on
$\overline{X}$, mapping $\overline{X}$ into $Y \subseteq \beta$, and equal to $\lambda$ on
$\partial X$. -/
def boundaryPinnedMapsTo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (lam : β) (X : Set α) (Y : Set β) : Set (α → β) :=
  {f : α → β | ContinuousOn f (closure X) ∧ Set.MapsTo f (closure X) Y ∧
    ∀ x ∈ frontier X, f x = lam}

lemma boundaryPinnedMapsTo_def {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (lam : β) (X : Set α) (Y : Set β) :
    boundaryPinnedMapsTo lam X Y =
      {f : α → β | ContinuousOn f (closure X) ∧ Set.MapsTo f (closure X) Y ∧
        ∀ x ∈ frontier X, f x = lam} := by
  unfold boundaryPinnedMapsTo; rfl

@[grind =]
lemma mem_boundaryPinnedMapsTo_iff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {lam : β} {X : Set α} {Y : Set β} {f : α → β} :
    f ∈ boundaryPinnedMapsTo lam X Y ↔
      ContinuousOn f (closure X) ∧ Set.MapsTo f (closure X) Y ∧ ∀ x ∈ frontier X, f x = lam :=
  Iff.rfl

@[simp]
lemma boundaryPinnedMapsTo_univ {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (lam : β) (X : Set α) :
    boundaryPinnedMapsTo lam X Set.univ = boundaryPinnedContinuousOn lam X := by
  ext f
  simp [mem_boundaryPinnedMapsTo_iff, mem_boundaryPinnedContinuousOn_iff, Set.mapsTo_univ]

/-- On a nondegenerate closed real interval $[a, b]$ ($a < b$),
`PaperLib.Function.boundaryPinnedContinuousOn` coincides with
`PaperLib.Function.pinnedEndpointContinuousOn`. -/
theorem boundaryPinnedContinuousOn_Icc_eq {lam a b : ℝ} (hab : a < b) :
    boundaryPinnedContinuousOn lam (Set.Icc a b) = pinnedEndpointContinuousOn lam a b := by
  ext f
  rw [mem_boundaryPinnedContinuousOn_iff, mem_pinnedEndpointContinuousOn_iff,
    isClosed_Icc.closure_eq, frontier_Icc hab.le]
  simp

/-- On a nondegenerate open real interval $(a, b)$ ($a < b$),
`PaperLib.Function.boundaryPinnedContinuousOn` coincides with
`PaperLib.Function.pinnedEndpointContinuousOn`. -/
theorem boundaryPinnedContinuousOn_Ioo_eq {lam a b : ℝ} (hab : a < b) :
    boundaryPinnedContinuousOn lam (Set.Ioo a b) = pinnedEndpointContinuousOn lam a b := by
  ext f
  rw [mem_boundaryPinnedContinuousOn_iff, mem_pinnedEndpointContinuousOn_iff,
    closure_Ioo hab.ne, frontier_Ioo hab]
  simp

end FunctionClasses

section Examples

/-- Both membership and non-membership are realized for `PaperLib.Function.levelSetDistSet` on
$[0, 1] \subseteq \mathbb{R}$. -/
theorem exists_mem_and_notMem_levelSetDistSet :
    (∃ d : ℝ, d ∈ levelSetDistSet (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1)) ∧
      (∃ d : ℝ, d ∉ levelSetDistSet (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1)) := by
  refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩⟩
  · simpa using sub_mem_levelSetDistSet_Icc (f := fun _ : ℝ ↦ (0 : ℝ)) zero_lt_one rfl
  · intro h2
    have hle := (levelSetDistSet_Icc_subset_Ioc (fun _ : ℝ ↦ (0 : ℝ)) 0 1 h2).2
    norm_num at hle

/-- Both membership and non-membership are realized for
`PaperLib.Function.pinnedEndpointContinuousOn` and `PaperLib.Function.equalEndpointContinuousOn`
on $[0, 1]$. -/
theorem exists_mem_and_notMem_pinnedAndEqualEndpointContinuousOn :
    (∃ f : ℝ → ℝ, f ∈ pinnedEndpointContinuousOn 0 0 1) ∧
      (∃ f : ℝ → ℝ, f ∉ pinnedEndpointContinuousOn 0 0 1) ∧
      (∃ f : ℝ → ℝ, f ∈ equalEndpointContinuousOn 0 1) ∧
      (∃ f : ℝ → ℝ, f ∉ equalEndpointContinuousOn 0 1) := by
  refine ⟨⟨fun x ↦ x * (1 - x), ?_⟩, ⟨id, ?_⟩, ⟨fun x ↦ x * (1 - x), ?_⟩, ⟨id, ?_⟩⟩
  · refine ⟨(continuous_id.mul (continuous_const.sub continuous_id)).continuousOn, ?_, ?_⟩ <;>
      norm_num
  · simp [mem_pinnedEndpointContinuousOn_iff]
  · refine ⟨(continuous_id.mul (continuous_const.sub continuous_id)).continuousOn, ?_⟩
    norm_num
  · simp

/-- Both membership and non-membership are realized for
`PaperLib.Function.boundaryPinnedMapsTo` and `PaperLib.Function.boundaryPinnedContinuousOn` on
$(0, 1) \subseteq \mathbb{R}$. -/
theorem exists_mem_and_notMem_boundaryPinned :
    (∃ f : ℝ → ℝ, f ∈ boundaryPinnedMapsTo 0 (Set.Ioo (0 : ℝ) 1) (Set.Icc 0 1)) ∧
      (∃ f : ℝ → ℝ, f ∉ boundaryPinnedContinuousOn (0 : ℝ) (Set.Ioo (0 : ℝ) 1)) := by
  refine ⟨⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ rfl⟩,
    ⟨id, ?_⟩⟩
  rw [boundaryPinnedContinuousOn_Ioo_eq zero_lt_one]
  simp [mem_pinnedEndpointContinuousOn_iff]

end Examples

end PaperLib.Function

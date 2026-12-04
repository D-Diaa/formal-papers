module

public import PaperLib.AlgebraicTopology.EquivariantOperad.Defs
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Step-Function Topological Envelopes of Discrete $G$-Operads

This module constructs the space `StepFun S` of right-continuous (half-open interval) step
functions `[0, 1) → S` with finitely many breakpoints on any type `S : Type u`, equips `StepFun S`
with the $L^1$ disagreement-measure metric `dist f g := volume.real {t ∈ [0, 1) | f t ≠ g t}`,
proves continuity of postcomposition `StepFun.map`, finite tupling `StepFun.ofPi`, and pairing
`StepFun.ofPair`, and establishes `ContractibleSpace (StepFun Y)` whenever `Nonempty Y` via the
interval-truncation homotopy `H(r, f)(t) = if t < r then y₀ else f(t)`.

Applying this construction levelwise converts any discrete symmetric $G$-operad
(`TopGOperad.ofDiscreteOperad`) into a topological $G$-operad `TopGOperad.stepFun O` whose
$\Gamma$-fixed points identify homeomorphically with `StepFun (MulAction.fixedPoints Γ (O.Op I))`,
yielding an $N_\infty$-operad `NInftyOperad.ofStepFun` whenever `O` is $\Sigma$-free with nonempty
$G$-fixed operations in every finite arity.

## Main declarations

- `CategoryTheory.StepFun`, `CategoryTheory.StepFun.instMetricSpace`, `CategoryTheory.StepFun.map`,
  `CategoryTheory.StepFun.ofPair`, `CategoryTheory.StepFun.ofPi`,
  `CategoryTheory.StepFun.contractibleSpace`: step functions on `[0, 1)`, $L^1$ metric space
  structure, functorial operations, and contractibility when nonempty.
- `CategoryTheory.TopGOperad.ofDiscreteOperad`, `CategoryTheory.TopGOperad.stepFun`,
  `CategoryTheory.TopGOperad.stepFunFixedPointsHomeomorph`,
  `CategoryTheory.TopGOperad.nonempty_fixedPoints_stepFun_iff`: discrete $G$-operad constructor,
  step-function topological $G$-operad envelope, and homeomorphic $\Gamma$-fixed-point reduction.
- `CategoryTheory.NInftyOperad.ofStepFun`,
  `CategoryTheory.NInftyOperad.nonempty_fixedPoints_ofStepFun_iff`:
  $N_\infty$-operad realization preserving nonempty $\Gamma$-fixed points.

## Source correspondence

- J. Rubin, *Combinatorial models for $N_\infty$ operads*, Homology Homotopy Appl. 23 (2021),
  Section 4 (replacing discrete equivariant operads by spaces of `[0, 1)`-step functions to obtain
  contractible nonempty fixed-point spaces while preserving $\Sigma$-freeness and graph-subgroup
  obstructions).
-/

public section

namespace CategoryTheory

open PaperLib.CategoryTheory

universe u v

section StepFunctions

/-- A step function on `Set.Ico (0 : ℝ) 1` into a type `S : Type u`: a function `toFun` that is
constant on every interval `[x, y]` containing no point of some finite breakpoint set
`B : Finset ℝ` in `(x, y]`. -/
structure StepFun (S : Type u) : Type u where
  /-- Underlying function on `[0, 1)`. -/
  toFun : Set.Ico (0 : ℝ) 1 → S
  /-- Finite breakpoint set outside which `toFun` is locally constant on `[x, y]`. -/
  exists_breakpoints :
    ∃ B : Finset ℝ, ∀ ⦃x y : Set.Ico (0 : ℝ) 1⦄, x ≤ y →
      (∀ b ∈ B, ¬ (x.1 < b ∧ b ≤ y.1)) → toFun x = toFun y

namespace StepFun

/-- Pointwise extensionality for `StepFun S`. -/
@[ext]
lemma ext {S : Type u} {f g : StepFun S}
    (h : ∀ x : Set.Ico (0 : ℝ) 1, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [mk.injEq]
  exact funext h

/-- Constant step function on `[0, 1)`. -/
@[expose]
def const {S : Type u} (s : S) : StepFun S where
  toFun := fun _ ↦ s
  exists_breakpoints := ⟨∅, fun _ _ _ _ ↦ rfl⟩

/-- Evaluation of `StepFun.const s`. -/
@[simp, grind =]
lemma const_toFun {S : Type u} (s : S) (x : Set.Ico (0 : ℝ) 1) :
    (const s).toFun x = s := rfl

/-- Postcomposition of `f : StepFun S` by an arbitrary function `φ : S → T`. -/
@[expose]
def map {S : Type u} {T : Type v} (φ : S → T) (f : StepFun S) : StepFun T where
  toFun := fun x ↦ φ (f.toFun x)
  exists_breakpoints :=
    let ⟨B, hB⟩ := f.exists_breakpoints
    ⟨B, fun _ _ hle hno ↦ congrArg φ (hB hle hno)⟩

/-- Evaluation of `StepFun.map φ f`. -/
@[simp, grind =]
lemma map_toFun {S : Type u} {T : Type v} (φ : S → T) (f : StepFun S) (x : Set.Ico (0 : ℝ) 1) :
    (f.map φ).toFun x = φ (f.toFun x) := rfl

/-- Pointwise pair of two step functions on `[0, 1)`. -/
@[expose]
def ofPair {S₁ : Type u} {S₂ : Type v} (f₁ : StepFun S₁) (f₂ : StepFun S₂) :
    StepFun (S₁ × S₂) where
  toFun := fun x ↦ (f₁.toFun x, f₂.toFun x)
  exists_breakpoints := by
    classical
    obtain ⟨B₁, hB₁⟩ := f₁.exists_breakpoints
    obtain ⟨B₂, hB₂⟩ := f₂.exists_breakpoints
    refine ⟨B₁ ∪ B₂, fun x y hle hno ↦ ?_⟩
    exact _root_.Prod.ext
      (hB₁ hle fun b hb ↦ hno b (Finset.mem_union_left B₂ hb))
      (hB₂ hle fun b hb ↦ hno b (Finset.mem_union_right B₁ hb))

/-- Evaluation of `StepFun.ofPair f₁ f₂`. -/
@[simp, grind =]
lemma ofPair_toFun {S₁ : Type u} {S₂ : Type v} (f₁ : StepFun S₁) (f₂ : StepFun S₂)
    (x : Set.Ico (0 : ℝ) 1) :
    (ofPair f₁ f₂).toFun x = (f₁.toFun x, f₂.toFun x) := rfl

/-- Pointwise dependent tuple of a finite family of step functions on `[0, 1)`. -/
@[expose]
def ofPi {ι : Type*} [Finite ι] {S : ι → Type u} (f : ∀ i, StepFun (S i)) :
    StepFun (∀ i, S i) where
  toFun := fun x i ↦ (f i).toFun x
  exists_breakpoints := by
    classical
    let _ : Fintype ι := Fintype.ofFinite ι
    let B : ι → Finset ℝ := fun i ↦ Classical.choose (f i).exists_breakpoints
    have hB : ∀ i, ∀ ⦃x y : Set.Ico (0 : ℝ) 1⦄, x ≤ y →
        (∀ b ∈ B i, ¬ (x.1 < b ∧ b ≤ y.1)) → (f i).toFun x = (f i).toFun y :=
      fun i ↦ Classical.choose_spec (f i).exists_breakpoints
    refine ⟨Finset.univ.biUnion B, fun x y hle hno ↦ funext fun i ↦ hB i hle fun b hb ↦ ?_⟩
    exact hno b (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hb⟩)

/-- Evaluation of `StepFun.ofPi f`. -/
@[simp, grind =]
lemma ofPi_toFun {ι : Type*} [Finite ι] {S : ι → Type u} (f : ∀ i, StepFun (S i))
    (x : Set.Ico (0 : ℝ) 1) (i : ι) :
    (ofPi f).toFun x i = (f i).toFun x := rfl

private def disagreeSet {S : Type u} (f g : StepFun S) : Set ℝ :=
  {x : ℝ | ∃ hx : x ∈ Set.Ico (0 : ℝ) 1, f.toFun ⟨x, hx⟩ ≠ g.toFun ⟨x, hx⟩}

private lemma disagreeSet_subset_Ico {S : Type u} (f g : StepFun S) :
    disagreeSet f g ⊆ Set.Ico (0 : ℝ) 1 := by
  rintro x ⟨hx, _⟩
  exact hx

private lemma volume_disagreeSet_lt_top {S : Type u} (f g : StepFun S) :
    MeasureTheory.volume (disagreeSet f g) < ⊤ := by
  have hle : MeasureTheory.volume (disagreeSet f g) ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1) :=
    MeasureTheory.measure_mono (disagreeSet_subset_Ico f g)
  have h1 : MeasureTheory.volume (Set.Ico (0 : ℝ) 1) = ENNReal.ofReal (1 - 0) :=
    Real.volume_Ico
  rw [h1, sub_zero, ENNReal.ofReal_one] at hle
  exact lt_of_le_of_lt hle ENNReal.one_lt_top

private lemma volume_disagreeSet_ne_top {S : Type u} (f g : StepFun S) :
    MeasureTheory.volume (disagreeSet f g) ≠ ⊤ :=
  (volume_disagreeSet_lt_top f g).ne

private lemma disagreeSet_eq_empty_self {S : Type u} (f : StepFun S) :
    disagreeSet f f = ∅ := by
  ext x
  simp [disagreeSet]

private lemma disagreeSet_comm {S : Type u} (f g : StepFun S) :
    disagreeSet f g = disagreeSet g f := by
  ext x
  simp [disagreeSet, ne_comm]

private lemma disagreeSet_triangle {S : Type u} (f g h : StepFun S) :
    disagreeSet f h ⊆ disagreeSet f g ∪ disagreeSet g h := by
  classical
  rintro x ⟨hx, hne⟩
  by_cases hfg : f.toFun ⟨x, hx⟩ = g.toFun ⟨x, hx⟩
  · exact Or.inr ⟨hx, fun hgh ↦ hne (hfg.trans hgh)⟩
  · exact Or.inl ⟨hx, hfg⟩

/-- Outer-measure disagreement distance `(volume {x ∈ [0, 1) | f x ≠ g x}).toReal` between two
step functions. -/
noncomputable def stepDist {S : Type u} (f g : StepFun S) : ℝ :=
  (MeasureTheory.volume (disagreeSet f g)).toReal

/-- Disagreement distance from a step function to itself is `0`. -/
lemma stepDist_self {S : Type u} (f : StepFun S) : stepDist f f = 0 := by
  simp [stepDist, disagreeSet_eq_empty_self]

/-- Symmetry of `stepDist`. -/
lemma stepDist_comm {S : Type u} (f g : StepFun S) : stepDist f g = stepDist g f := by
  simp only [stepDist, disagreeSet_comm]

/-- Triangle inequality for `stepDist`. -/
lemma stepDist_triangle {S : Type u} (f g h : StepFun S) :
    stepDist f h ≤ stepDist f g + stepDist g h := by
  dsimp only [stepDist]
  have hle : MeasureTheory.volume (disagreeSet f h) ≤
      MeasureTheory.volume (disagreeSet f g) + MeasureTheory.volume (disagreeSet g h) :=
    (MeasureTheory.measure_mono (disagreeSet_triangle f g h)).trans
      (MeasureTheory.measure_union_le _ _)
  have hto : (MeasureTheory.volume (disagreeSet f h)).toReal ≤
      (MeasureTheory.volume (disagreeSet f g) + MeasureTheory.volume (disagreeSet g h)).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨volume_disagreeSet_ne_top f g, volume_disagreeSet_ne_top g h⟩) hle
  rwa [ENNReal.toReal_add (volume_disagreeSet_ne_top f g)
    (volume_disagreeSet_ne_top g h)] at hto

/-- Definiteness of `stepDist`: `stepDist f g = 0` implies `f = g`. -/
lemma eq_of_stepDist_eq_zero {S : Type u} {f g : StepFun S} (h0 : stepDist f g = 0) :
    f = g := by
  classical
  have hvol0 : MeasureTheory.volume (disagreeSet f g) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (volume_disagreeSet_ne_top f g)
  by_contra hne
  have hex : ∃ x₀ : Set.Ico (0 : ℝ) 1, f.toFun x₀ ≠ g.toFun x₀ := by
    by_contra hall
    push Not at hall
    exact hne (ext hall)
  rcases hex with ⟨x₀, hx₀⟩
  obtain ⟨Bf, hBf⟩ := f.exists_breakpoints
  obtain ⟨Bg, hBg⟩ := g.exists_breakpoints
  let B : Finset ℝ := (Bf ∪ Bg).filter (x₀.1 < ·)
  let S_hi : Finset ℝ := insert 1 B
  have hSne : S_hi.Nonempty := ⟨1, Finset.mem_insert_self 1 B⟩
  let u : ℝ := S_hi.min' hSne
  have hu_mem : u ∈ S_hi := Finset.min'_mem S_hi hSne
  have hu_le_one : u ≤ 1 := Finset.min'_le S_hi 1 (Finset.mem_insert_self 1 B)
  have hlt_u : x₀.1 < u := by
    rcases Finset.mem_insert.mp hu_mem with hu1 | hb
    · rw [hu1]; exact x₀.2.2
    · exact (Finset.mem_filter.mp hb).2
  have hsub : Set.Ico x₀.1 u ⊆ disagreeSet f g := by
    intro y hy
    have hy01 : y ∈ Set.Ico (0 : ℝ) 1 := ⟨x₀.2.1.trans hy.1, lt_of_lt_of_le hy.2 hu_le_one⟩
    have hno_B : ∀ b ∈ Bf ∪ Bg, ¬ (x₀.1 < b ∧ b ≤ y) := by
      rintro b hb ⟨hxb, hby⟩
      have hb_in : b ∈ S_hi :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hb, hxb⟩)
      have hub : u ≤ b := Finset.min'_le S_hi b hb_in
      linarith [hy.2]
    have hfx : f.toFun x₀ = f.toFun ⟨y, hy01⟩ :=
      hBf hy.1 fun b hb ↦ hno_B b (Finset.mem_union_left Bg hb)
    have hgx : g.toFun x₀ = g.toFun ⟨y, hy01⟩ :=
      hBg hy.1 fun b hb ↦ hno_B b (Finset.mem_union_right Bf hb)
    refine ⟨hy01, fun heq ↦ hx₀ ?_⟩
    exact hfx.trans (heq.trans hgx.symm)
  have hmono : MeasureTheory.volume (Set.Ico x₀.1 u) ≤ MeasureTheory.volume (disagreeSet f g) :=
    MeasureTheory.measure_mono hsub
  rw [hvol0, Real.volume_Ico, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hmono
  linarith

/-- Genuine $L^1$ metric space structure on `StepFun S` with
`dist f g = stepDist f g`. -/
noncomputable instance instMetricSpace (S : Type u) : MetricSpace (StepFun S) where
  dist := stepDist
  dist_self := stepDist_self
  dist_comm := stepDist_comm
  dist_triangle := stepDist_triangle
  eq_of_dist_eq_zero := eq_of_stepDist_eq_zero

/-- Definitional formula for distance on `StepFun S`. -/
lemma dist_def {S : Type u} (f g : StepFun S) : dist f g = stepDist f g := rfl

/-- Postcomposition `StepFun.map φ` is `1`-Lipschitz. -/
theorem lipschitzWith_map {S : Type u} {T : Type v} (φ : S → T) :
    LipschitzWith 1 (StepFun.map (S := S) (T := T) φ) := by
  refine LipschitzWith.mk_one fun f g ↦ ?_
  rw [dist_def, dist_def]
  dsimp only [stepDist]
  have hsub : disagreeSet (f.map φ) (g.map φ) ⊆ disagreeSet f g := by
    rintro x ⟨hx, hne⟩
    exact ⟨hx, fun heq ↦ hne (congrArg φ heq)⟩
  exact ENNReal.toReal_mono (volume_disagreeSet_ne_top f g) (MeasureTheory.measure_mono hsub)

/-- Postcomposition `StepFun.map φ : StepFun S → StepFun T` is continuous. -/
theorem continuous_map {S : Type u} {T : Type v} (φ : S → T) :
    Continuous (StepFun.map (S := S) (T := T) φ) :=
  (lipschitzWith_map φ).continuous

/-- Distance bound for `StepFun.ofPair`:
`dist (ofPair f₁ g₁) (ofPair f₂ g₂) ≤ dist f₁ f₂ + dist g₁ g₂`. -/
theorem dist_ofPair_le {S₁ : Type u} {S₂ : Type v} (f₁ f₂ : StepFun S₁) (g₁ g₂ : StepFun S₂) :
    dist (ofPair f₁ g₁) (ofPair f₂ g₂) ≤ dist f₁ f₂ + dist g₁ g₂ := by
  rw [dist_def, dist_def, dist_def]
  dsimp only [stepDist]
  have hsub : disagreeSet (ofPair f₁ g₁) (ofPair f₂ g₂) ⊆
      disagreeSet f₁ f₂ ∪ disagreeSet g₁ g₂ := by
    classical
    rintro x ⟨hx, hne⟩
    by_cases hf : f₁.toFun ⟨x, hx⟩ = f₂.toFun ⟨x, hx⟩
    · exact Or.inr ⟨hx, fun hg ↦ hne (_root_.Prod.ext hf hg)⟩
    · exact Or.inl ⟨hx, hf⟩
  have hle : MeasureTheory.volume (disagreeSet (ofPair f₁ g₁) (ofPair f₂ g₂)) ≤
      MeasureTheory.volume (disagreeSet f₁ f₂) + MeasureTheory.volume (disagreeSet g₁ g₂) :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
  have hto : (MeasureTheory.volume (disagreeSet (ofPair f₁ g₁) (ofPair f₂ g₂))).toReal ≤
      (MeasureTheory.volume (disagreeSet f₁ f₂) +
        MeasureTheory.volume (disagreeSet g₁ g₂)).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨volume_disagreeSet_ne_top f₁ f₂, volume_disagreeSet_ne_top g₁ g₂⟩) hle
  rwa [ENNReal.toReal_add (volume_disagreeSet_ne_top f₁ f₂)
    (volume_disagreeSet_ne_top g₁ g₂)] at hto

/-- `StepFun.ofPair` is jointly continuous on `StepFun S₁ × StepFun S₂`. -/
theorem continuous_ofPair {S₁ : Type u} {S₂ : Type v} :
    Continuous (fun p : StepFun S₁ × StepFun S₂ ↦ ofPair p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨f₀, g₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hf : ∀ᶠ p : StepFun S₁ × StepFun S₂ in nhds (f₀, g₀), dist p.1 f₀ < ε / 2 :=
    (Metric.tendsto_nhds.mp continuous_fst.continuousAt) (ε / 2) (half_pos hε)
  have hg : ∀ᶠ p : StepFun S₁ × StepFun S₂ in nhds (f₀, g₀), dist p.2 g₀ < ε / 2 :=
    (Metric.tendsto_nhds.mp continuous_snd.continuousAt) (ε / 2) (half_pos hε)
  filter_upwards [hf, hg] with ⟨f, g⟩ h1 h2
  exact (dist_ofPair_le f f₀ g g₀).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- Distance bound for `StepFun.ofPi`: `dist (ofPi f) (ofPi g) ≤ ∑ i, dist (f i) (g i)`. -/
theorem dist_ofPi_le {ι : Type*} [Finite ι] {S : ι → Type u}
    (f g : ∀ i, StepFun (S i)) :
    let _ : Fintype ι := Fintype.ofFinite ι
    dist (ofPi f) (ofPi g) ≤ ∑ i : ι, dist (f i) (g i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  simp only [dist_def]
  dsimp only [stepDist]
  have hsub : disagreeSet (ofPi f) (ofPi g) ⊆
      ⋃ i ∈ (Finset.univ : Finset ι), disagreeSet (f i) (g i) := by
    rintro x ⟨hx, hne⟩
    have hex : ∃ i, (f i).toFun ⟨x, hx⟩ ≠ (g i).toFun ⟨x, hx⟩ := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i ↦ hall i)
    rcases hex with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_univ i, hx, hi⟩⟩
  have hle : MeasureTheory.volume (disagreeSet (ofPi f) (ofPi g)) ≤
      ∑ i : ι, MeasureTheory.volume (disagreeSet (f i) (g i)) :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  have hne_top : ∀ i ∈ (Finset.univ : Finset ι),
      MeasureTheory.volume (disagreeSet (f i) (g i)) ≠ ⊤ :=
    fun i _ ↦ volume_disagreeSet_ne_top (f i) (g i)
  have hsum_ne_top : ∑ i : ι, MeasureTheory.volume (disagreeSet (f i) (g i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hne_top
  have hto := ENNReal.toReal_mono hsum_ne_top hle
  rwa [ENNReal.toReal_sum hne_top] at hto

/-- `StepFun.ofPi` is continuous with respect to the product topology on `∀ i, StepFun (S i)`. -/
theorem continuous_ofPi {ι : Type*} [Finite ι] {S : ι → Type u} :
    Continuous (StepFun.ofPi (ι := ι) (S := S)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let N : ℝ := (Fintype.card ι : ℝ) + 1
  have hNpos : 0 < N := by positivity
  have hcont_i : ∀ i : ι, Continuous (fun f : ∀ j, StepFun (S j) ↦ f i) :=
    fun i ↦ continuous_apply i
  have hfam : ∀ i : ι, ∀ᶠ f : ∀ j, StepFun (S j) in nhds f₀,
      dist (f i) (f₀ i) < ε / N := fun i ↦
    (Metric.tendsto_nhds.mp (hcont_i i).continuousAt) (ε / N) (div_pos hε hNpos)
  have hall : ∀ᶠ f : ∀ j, StepFun (S j) in nhds f₀,
      ∀ i : ι, dist (f i) (f₀ i) < ε / N :=
    Filter.eventually_all.mpr hfam
  filter_upwards [hall] with f hf
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hle0 : dist (ofPi f) (ofPi f₀) ≤ 0 := by
      simpa using dist_ofPi_le f f₀
    exact lt_of_le_of_lt hle0 hε
  · have hpos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hcard
    have : Nonempty ι := Fintype.card_pos_iff.mp hpos
    have hlt : ∑ i : ι, dist (f i) (f₀ i) < ∑ _i : ι, (ε / N) :=
      Finset.sum_lt_sum (fun i _ ↦ le_of_lt (hf i)) ⟨Classical.arbitrary ι, Finset.mem_univ _,
        hf _⟩
    have hsum_eq : ∑ _i : ι, (ε / N) = (Fintype.card ι : ℝ) * (ε / N) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hbound : (Fintype.card ι : ℝ) * (ε / N) ≤ ε := by
      have hcard_le : (Fintype.card ι : ℝ) ≤ N := by dsimp [N]; linarith
      calc
        (Fintype.card ι : ℝ) * (ε / N) ≤ N * (ε / N) :=
          mul_le_mul_of_nonneg_right hcard_le (le_of_lt (div_pos hε hNpos))
        _ = ε := mul_div_cancel₀ ε hNpos.ne'
    exact (dist_ofPi_le f f₀).trans_lt (hlt.trans_le (hsum_eq ▸ hbound))

private noncomputable def trunc {Y : Type u} (y₀ : Y) (r : unitInterval) (f : StepFun Y) :
    StepFun Y where
  toFun := fun t ↦ if t.1 < r.1 then y₀ else f.toFun t
  exists_breakpoints := by
    classical
    obtain ⟨B, hB⟩ := f.exists_breakpoints
    refine ⟨insert r.1 B, fun x y hle hno ↦ ?_⟩
    have hr : ¬ (x.1 < r.1 ∧ r.1 ≤ y.1) := hno r.1 (Finset.mem_insert_self r.1 B)
    by_cases hx : x.1 < r.1
    · have hy : y.1 < r.1 := lt_of_not_ge fun hry ↦ hr ⟨hx, hry⟩
      simp only [hx, hy, ↓reduceIte]
    · have hy : ¬ (y.1 < r.1) := fun hlt ↦ hx (lt_of_le_of_lt hle hlt)
      simp only [hx, hy, ↓reduceIte]
      exact hB hle fun b hb ↦ hno b (Finset.mem_insert_of_mem hb)

private lemma dist_trunc_le {Y : Type u} (y₀ : Y) (r₁ r₂ : unitInterval) (f₁ f₂ : StepFun Y) :
    dist (trunc y₀ r₁ f₁) (trunc y₀ r₂ f₂) ≤ dist r₁ r₂ + dist f₁ f₂ := by
  rw [dist_def, dist_def]
  dsimp only [stepDist]
  have hsub : disagreeSet (trunc y₀ r₁ f₁) (trunc y₀ r₂ f₂) ⊆
      Set.Ico (min r₁.1 r₂.1) (max r₁.1 r₂.1) ∪ disagreeSet f₁ f₂ := by
    classical
    rintro x ⟨hx, hne⟩
    dsimp only [trunc] at hne
    by_cases h1 : x < r₁.1 <;> by_cases h2 : x < r₂.1
    · simp [h1, h2] at hne
    · refine Or.inl ⟨?_, ?_⟩
      · exact le_trans (min_le_right r₁.1 r₂.1) (not_lt.mp h2)
      · exact lt_of_lt_of_le h1 (le_max_left r₁.1 r₂.1)
    · refine Or.inl ⟨?_, ?_⟩
      · exact le_trans (min_le_left r₁.1 r₂.1) (not_lt.mp h1)
      · exact lt_of_lt_of_le h2 (le_max_right r₁.1 r₂.1)
    · simp only [h1, h2, ↓reduceIte] at hne
      exact Or.inr ⟨hx, hne⟩
  have hvol_ico : MeasureTheory.volume (Set.Ico (min r₁.1 r₂.1) (max r₁.1 r₂.1)) =
      ENNReal.ofReal (dist r₁ r₂) := by
    have habs : max r₁.1 r₂.1 - min r₁.1 r₂.1 = |r₁.1 - r₂.1| := by
      rcases le_total r₁.1 r₂.1 with hr | hr
      · rw [max_eq_right hr, min_eq_left hr, abs_of_nonpos (sub_nonpos.mpr hr)]
        ring
      · rw [max_eq_left hr, min_eq_right hr, abs_of_nonneg (sub_nonneg.mpr hr)]
    rw [Real.volume_Ico, habs]
    rfl
  have hle : MeasureTheory.volume (disagreeSet (trunc y₀ r₁ f₁) (trunc y₀ r₂ f₂)) ≤
      ENNReal.ofReal (dist r₁ r₂) + MeasureTheory.volume (disagreeSet f₁ f₂) := by
    rw [← hvol_ico]
    exact (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, volume_disagreeSet_ne_top f₁ f₂⟩) hle
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (volume_disagreeSet_ne_top f₁ f₂),
    ENNReal.toReal_ofReal dist_nonneg] at hto

/-- Whenever `Y : Type u` is nonempty, `StepFun Y` is a contractible topological space, witnessed
by the continuous interval-truncation homotopy `H(r, f)(t) = if t < r then y₀ else f(t)`. -/
theorem contractibleSpace (Y : Type u) [Nonempty Y] : ContractibleSpace (StepFun Y) := by
  let y₀ : Y := Classical.arbitrary Y
  have hc : Continuous (fun p : unitInterval × StepFun Y ↦ trunc y₀ p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨r₀, f₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hr : ∀ᶠ p : unitInterval × StepFun Y in nhds (r₀, f₀), dist p.1 r₀ < ε / 2 :=
      (Metric.tendsto_nhds.mp continuous_fst.continuousAt) (ε / 2) (half_pos hε)
    have hf : ∀ᶠ p : unitInterval × StepFun Y in nhds (r₀, f₀), dist p.2 f₀ < ε / 2 :=
      (Metric.tendsto_nhds.mp continuous_snd.continuousAt) (ε / 2) (half_pos hε)
    filter_upwards [hr, hf] with ⟨r, f⟩ h1 h2
    exact (dist_trunc_le y₀ r r₀ f f₀).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  let H : ContinuousMap.Homotopy (ContinuousMap.id (StepFun Y))
      (ContinuousMap.const (StepFun Y) (const y₀)) :=
    { toFun := fun p ↦ trunc y₀ p.1 p.2
      continuous_toFun := hc
      map_zero_left := fun f ↦ ext fun t ↦ by
        have hnt : ¬ (t.1 < (0 : ℝ)) := not_lt.mpr t.2.1
        change (if t.1 < (0 : ℝ) then y₀ else f.toFun t) = f.toFun t
        simp [hnt]
      map_one_left := fun f ↦ ext fun t ↦ by
        change (if t.1 < (1 : ℝ) then y₀ else f.toFun t) = y₀
        simp [t.2.2] }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨const y₀, ⟨H⟩⟩

end StepFun

end StepFunctions

section TopGOperadStepFun

/-- Equip a discrete symmetric operad `O : Operad.{u}` together with a levelwise `G`-action
preserving `unit`, `reindex`, and `comp` with the discrete topology as a `TopGOperad G`. -/
@[expose]
def TopGOperad.ofDiscreteOperad {G : Type u} [Group G] (O : Operad.{u})
    (smul : ∀ {I : Type} [Finite I], G → O.Op I → O.Op I)
    (one_smul : ∀ {I : Type} [Finite I] (θ : O.Op I), smul 1 θ = θ)
    (mul_smul : ∀ {I : Type} [Finite I] (g₁ g₂ : G) (θ : O.Op I),
      smul (g₁ * g₂) θ = smul g₁ (smul g₂ θ))
    (smul_unit : ∀ g : G, smul g O.unit = O.unit)
    (smul_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (g : G) (e : I' ≃ I) (θ : O.Op I),
      smul g (O.reindex e θ) = O.reindex e (smul g θ))
    (smul_comp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (g : G) (θ : O.Op I) (φ : ∀ i, O.Op (J i)),
      smul g (O.comp θ φ) = O.comp (smul g θ) (fun i ↦ smul g (φ i))) :
    TopGOperad G where
  toTopOperad := TopOperad.discrete O
  mulActionOp {_} _ :=
    { smul := smul
      one_smul := one_smul
      mul_smul := mul_smul }
  continuousConstSMulOp {I} _ := by
    let _ : TopologicalSpace ((TopOperad.discrete O).Op I) := ⊥
    let _ : SMul G ((TopOperad.discrete O).Op I) := ⟨smul⟩
    have : DiscreteTopology ((TopOperad.discrete O).Op I) := ⟨rfl⟩
    exact @ContinuousConstSMul.mk G ((TopOperad.discrete O).Op I) _ _
      fun _ ↦ continuous_of_discreteTopology
  smul_unit := smul_unit
  smul_reindex := smul_reindex
  smul_comp := smul_comp

/-- Underlying `Operad` of `TopGOperad.ofDiscreteOperad`. -/
@[simp, grind =]
lemma TopGOperad.ofDiscreteOperad_toOperad {G : Type u} [Group G] (O : Operad.{u})
    (smul : ∀ {I : Type} [Finite I], G → O.Op I → O.Op I)
    (h1 : ∀ {I : Type} [Finite I] (θ : O.Op I), smul 1 θ = θ)
    (hm : ∀ {I : Type} [Finite I] (g₁ g₂ : G) (θ : O.Op I),
      smul (g₁ * g₂) θ = smul g₁ (smul g₂ θ))
    (hu : ∀ g : G, smul g O.unit = O.unit)
    (hr : ∀ {I I' : Type} [Finite I] [Finite I'] (g : G) (e : I' ≃ I) (θ : O.Op I),
      smul g (O.reindex e θ) = O.reindex e (smul g θ))
    (hc : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (g : G) (θ : O.Op I) (φ : ∀ i, O.Op (J i)),
      smul g (O.comp θ φ) = O.comp (smul g θ) (fun i ↦ smul g (φ i))) :
    (TopGOperad.ofDiscreteOperad O smul h1 hm hu hr hc).toTopOperad.toOperad = O := rfl

/-- Step-function topological envelope of `O : TopGOperad G`, with `I`-ary operation space
`StepFun (O.Op I)` and pointwise operadic structure and `G`-action on `[0, 1)`. -/
@[expose]
noncomputable def TopGOperad.stepFun {G : Type u} [Group G] (O : TopGOperad G) :
    TopGOperad G where
  Op I := StepFun (O.Op I)
  unit := StepFun.const O.unit
  reindex e θ := θ.map (O.reindex e)
  comp {I} _ {J} _ θ φ :=
    StepFun.map (fun p : O.Op I × (∀ i, O.Op (J i)) ↦ O.comp p.1 p.2)
      (StepFun.ofPair θ (StepFun.ofPi φ))
  reindex_refl θ := StepFun.ext fun t ↦ O.reindex_refl (θ.toFun t)
  reindex_trans e₁ e₂ θ := StepFun.ext fun t ↦ O.reindex_trans e₁ e₂ (θ.toFun t)
  comp_assoc θ φ ψ := StepFun.ext fun t ↦ O.comp_assoc (θ.toFun t)
    (fun i ↦ (φ i).toFun t) (fun i j ↦ (ψ i j).toFun t)
  unit_comp φ := StepFun.ext fun t ↦ O.unit_comp (φ.toFun t)
  comp_unit θ := StepFun.ext fun t ↦ O.comp_unit (θ.toFun t)
  reindex_comp := fun {_ _ _ _} σ {_ _} θ φ ↦
    StepFun.ext fun t ↦ O.reindex_comp σ (θ.toFun t) (fun i ↦ (φ i).toFun t)
  comp_reindex τ θ φ := StepFun.ext fun t ↦ O.comp_reindex τ (θ.toFun t) (fun i ↦ (φ i).toFun t)
  topOp _ _ := inferInstanceAs (TopologicalSpace (StepFun _))
  continuous_reindex e := StepFun.continuous_map (O.reindex e)
  continuous_comp {I} _ {J} _ := by
    let _ := StepFun.instMetricSpace (O.Op I)
    let _ : ∀ i, MetricSpace (StepFun (O.Op (J i))) := fun i ↦ StepFun.instMetricSpace (O.Op (J i))
    let _ := StepFun.instMetricSpace (O.Op (Σ i, J i))
    have hc_pi : Continuous (fun p : StepFun (O.Op I) × (∀ i, StepFun (O.Op (J i))) ↦
        (p.1, StepFun.ofPi p.2)) :=
      continuous_fst.prodMk (StepFun.continuous_ofPi.comp continuous_snd)
    have hc_pair : Continuous (fun p : StepFun (O.Op I) × StepFun (∀ i, O.Op (J i)) ↦
        StepFun.ofPair p.1 p.2) := StepFun.continuous_ofPair
    exact (StepFun.continuous_map _).comp (hc_pair.comp hc_pi)
  mulActionOp {_} _ :=
    { smul := fun g θ ↦ θ.map (fun x ↦ g • x)
      one_smul := fun θ ↦ StepFun.ext fun t ↦ one_smul G (θ.toFun t)
      mul_smul := fun g₁ g₂ θ ↦ StepFun.ext fun t ↦ mul_smul g₁ g₂ (θ.toFun t) }
  continuousConstSMulOp {_} _ :=
    @ContinuousConstSMul.mk G (StepFun _) _ ⟨fun g θ ↦ θ.map (fun x ↦ g • x)⟩
      fun g ↦ StepFun.continuous_map (fun x ↦ g • x)
  smul_unit g := StepFun.ext fun _ ↦ O.smul_unit g
  smul_reindex g e θ := StepFun.ext fun t ↦ O.smul_reindex g e (θ.toFun t)
  smul_comp g θ φ := StepFun.ext fun t ↦ O.smul_comp g (θ.toFun t) (fun i ↦ (φ i).toFun t)

/-- Operation space of `TopGOperad.stepFun O` at input set `I`. -/
lemma TopGOperad.stepFun_op {G : Type u} [Group G] (O : TopGOperad G) (I : Type) [Finite I] :
    (TopGOperad.stepFun O).Op I = StepFun (O.Op I) := rfl

/-- Evaluation of `((TopGOperad.stepFun O).reindex e θ).toFun t`. -/
@[simp, grind =]
lemma TopGOperad.stepFun_reindex_toFun {G : Type u} [Group G] (O : TopGOperad G)
    {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ : (TopGOperad.stepFun O).Op I)
    (t : Set.Ico (0 : ℝ) 1) :
    ((TopGOperad.stepFun O).reindex e θ).toFun t = O.reindex e (θ.toFun t) := rfl

/-- Evaluation of `(g • θ).toFun t` in `TopGOperad.stepFun O`. -/
@[simp, grind =]
lemma TopGOperad.stepFun_smul_toFun {G : Type u} [Group G] (O : TopGOperad G)
    {I : Type} [Finite I] (g : G) (θ : (TopGOperad.stepFun O).Op I)
    (t : Set.Ico (0 : ℝ) 1) :
    (g • θ).toFun t = g • θ.toFun t := rfl

/-- Evaluation of `((g, σ) • θ).toFun t` in `TopGOperad.stepFun O`. -/
@[simp, grind =]
lemma TopGOperad.stepFun_prod_smul_toFun {G : Type u} [Group G] (O : TopGOperad G)
    {I : Type} [Finite I] (p : G × Equiv.Perm I) (θ : (TopGOperad.stepFun O).Op I)
    (t : Set.Ico (0 : ℝ) 1) :
    (p • θ).toFun t = p • θ.toFun t := rfl

private lemma stepFun_fixedPoints_forall {G : Type u} [Group G] (O : TopGOperad G)
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I))
    (θ : MulAction.fixedPoints Γ ((TopGOperad.stepFun O).Op I)) (t : Set.Ico (0 : ℝ) 1) :
    θ.1.toFun t ∈ MulAction.fixedPoints Γ (O.Op I) := fun γ ↦ by
  have h := congrArg (fun f : (TopGOperad.stepFun O).Op I ↦ f.toFun t) (θ.2 γ)
  simpa only [Subgroup.smul_def, TopGOperad.stepFun_prod_smul_toFun] using h

/-- Canonical homeomorphism identifying `MulAction.fixedPoints Γ ((TopGOperad.stepFun O).Op I)`
with `StepFun (MulAction.fixedPoints Γ (O.Op I))`. -/
noncomputable def TopGOperad.stepFunFixedPointsHomeomorph {G : Type u} [Group G]
    (O : TopGOperad G) (I : Type) [Finite I] (Γ : Subgroup (G × Equiv.Perm I)) :
    MulAction.fixedPoints Γ ((TopGOperad.stepFun O).Op I) ≃ₜ
      StepFun (MulAction.fixedPoints Γ (O.Op I)) where
  toFun θ :=
    { toFun := fun t ↦ ⟨θ.1.toFun t, stepFun_fixedPoints_forall O Γ θ t⟩
      exists_breakpoints :=
        let ⟨B, hB⟩ := θ.1.exists_breakpoints
        ⟨B, fun _ _ hle hno ↦ Subtype.ext (hB hle hno)⟩ }
  invFun f :=
    ⟨f.map Subtype.val, fun γ ↦ StepFun.ext fun t ↦ by
      change (γ : G × Equiv.Perm I) • (f.toFun t).1 = (f.toFun t).1
      exact (f.toFun t).2 γ⟩
  left_inv _ := Subtype.ext (StepFun.ext fun _ ↦ rfl)
  right_inv _ := StepFun.ext fun _ ↦ Subtype.ext rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let valMap : MulAction.fixedPoints Γ ((TopGOperad.stepFun O).Op I) → StepFun (O.Op I) :=
      Subtype.val
    have hc_val : Continuous valMap := continuous_subtype_val
    have hc : ∀ᶠ θ in nhds θ₀, dist (valMap θ) (valMap θ₀) < ε :=
      (Metric.tendsto_nhds.mp hc_val.continuousAt) ε hε
    filter_upwards [hc] with θ hθ
    let hbp : ∀ θ' : MulAction.fixedPoints Γ ((TopGOperad.stepFun O).Op I),
        ∃ B : Finset ℝ, ∀ ⦃x y : Set.Ico (0 : ℝ) 1⦄, x ≤ y →
          (∀ b ∈ B, ¬ (x.1 < b ∧ b ≤ y.1)) →
          (⟨θ'.1.toFun x, stepFun_fixedPoints_forall O Γ θ' x⟩ :
            MulAction.fixedPoints Γ (O.Op I)) =
          ⟨θ'.1.toFun y, stepFun_fixedPoints_forall O Γ θ' y⟩ := fun θ' ↦
      let ⟨B, hB⟩ := θ'.1.exists_breakpoints
      ⟨B, fun _ _ hle hno ↦ Subtype.ext (hB hle hno)⟩
    have hdist : dist
        ({ toFun := fun t ↦ ⟨θ.1.toFun t, stepFun_fixedPoints_forall O Γ θ t⟩
           exists_breakpoints := hbp θ } : StepFun (MulAction.fixedPoints Γ (O.Op I)))
        { toFun := fun t ↦ ⟨θ₀.1.toFun t, stepFun_fixedPoints_forall O Γ θ₀ t⟩
          exists_breakpoints := hbp θ₀ } = dist (valMap θ) (valMap θ₀) := by
      rw [StepFun.dist_def, StepFun.dist_def]
      dsimp only [StepFun.stepDist]
      congr 2
      ext x
      simp [StepFun.disagreeSet, Subtype.ext_iff, valMap]
    exact hdist ▸ hθ
  continuous_invFun := (StepFun.continuous_map Subtype.val).subtype_mk _

/-- Fixed-point nonemptiness in `TopGOperad.stepFun O` is equivalent to fixed-point nonemptiness
in `O` for every finite `I` and subgroup `Γ ≤ G × Equiv.Perm I`. -/
theorem TopGOperad.nonempty_fixedPoints_stepFun_iff {G : Type u} [Group G]
    (O : TopGOperad G) {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I)) :
    Nonempty (MulAction.fixedPoints Γ ((TopGOperad.stepFun O).Op I)) ↔
      Nonempty (MulAction.fixedPoints Γ (O.Op I)) := by
  refine ⟨fun ⟨θ⟩ ↦ ?_, fun ⟨⟨θ₀, hθ₀⟩⟩ ↦ ?_⟩
  · let t₀ : Set.Ico (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_lt_one⟩⟩
    exact ⟨⟨θ.1.toFun t₀, stepFun_fixedPoints_forall O Γ θ t₀⟩⟩
  · refine ⟨⟨StepFun.const θ₀, fun γ ↦ StepFun.ext fun t ↦ ?_⟩⟩
    change (γ : G × Equiv.Perm I) • θ₀ = θ₀
    exact hθ₀ γ

/-- Convert any `Σ`-free topological `G`-operad `O` with nonempty `G`-fixed points in every finite
arity into an `N_∞`-operad `NInftyOperad.ofStepFun O hfree hfix` via step functions on `[0, 1)`.
-/
@[expose]
noncomputable def NInftyOperad.ofStepFun {G : Type u} [Group G] (O : TopGOperad G)
    (hfree : O.toTopOperad.IsFreeSymmetric)
    (hfix : ∀ {I : Type} [Finite I], Nonempty (MulAction.fixedPoints G (O.Op I))) :
    NInftyOperad G where
  toTopGOperad := TopGOperad.stepFun O
  isFreeSymmetric := ⟨fun σ θ hσ ↦ by
    let t₀ : Set.Ico (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_lt_one⟩⟩
    have h0 := congrArg (fun f : StepFun (O.Op _) ↦ f.toFun t₀) hσ
    exact hfree.eq_one_of_reindex_eq σ (θ.toFun t₀) h0⟩
  empty_or_contractible_fixedPoints {I} _ Γ := by
    by_cases hne : Nonempty (MulAction.fixedPoints Γ (O.Op I))
    · have : Nonempty (MulAction.fixedPoints Γ (O.Op I)) := hne
      have : ContractibleSpace (StepFun (MulAction.fixedPoints Γ (O.Op I))) :=
        StepFun.contractibleSpace _
      exact Or.inr (TopGOperad.stepFunFixedPointsHomeomorph O I Γ).contractibleSpace
    · exact Or.inl ⟨fun x ↦ hne
        ((TopGOperad.nonempty_fixedPoints_stepFun_iff O Γ).mp ⟨x⟩)⟩
  nonempty_fixedPoints_group {I} _ := by
    obtain ⟨θ₀, hθ₀⟩ := hfix (I := I)
    exact ⟨⟨StepFun.const θ₀, fun g ↦ StepFun.ext fun _ ↦ hθ₀ g⟩⟩

/-- Underlying topological `G`-operad of `NInftyOperad.ofStepFun O hfree hfix` is
`TopGOperad.stepFun O`. -/
@[simp, grind =]
lemma NInftyOperad.ofStepFun_toTopGOperad {G : Type u} [Group G] (O : TopGOperad G)
    (hfree : O.toTopOperad.IsFreeSymmetric)
    (hfix : ∀ {I : Type} [Finite I], Nonempty (MulAction.fixedPoints G (O.Op I))) :
    (NInftyOperad.ofStepFun O hfree hfix).toTopGOperad = TopGOperad.stepFun O := rfl

/-- Fixed-point nonemptiness in `NInftyOperad.ofStepFun O hfree hfix` coincides with fixed-point
nonemptiness in `O` for every finite `I` and subgroup `Γ ≤ G × Equiv.Perm I`. -/
theorem NInftyOperad.nonempty_fixedPoints_ofStepFun_iff {G : Type u} [Group G] (O : TopGOperad G)
    (hfree : O.toTopOperad.IsFreeSymmetric)
    (hfix : ∀ {I : Type} [Finite I], Nonempty (MulAction.fixedPoints G (O.Op I)))
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I)) :
    Nonempty (MulAction.fixedPoints Γ ((NInftyOperad.ofStepFun O hfree hfix).Op I)) ↔
      Nonempty (MulAction.fixedPoints Γ (O.Op I)) :=
  TopGOperad.nonempty_fixedPoints_stepFun_iff O Γ

end TopGOperadStepFun

end CategoryTheory
